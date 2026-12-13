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

section Prof_pk2_21_20_20_0
def pk2_21_20_20_0 : Profile := ⟨HS264, ML528, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_21_20_20_0_seedTab (i : ℕ) : Mass := ML529.getD i (fun _ => 0)
private theorem pk2_21_20_20_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_20_0.cutWeight 0) i k = pk2_21_20_20_0_seedTab i k := running_eq_table_fast 25 (pk2_21_20_20_0.cutWeight 0) pk2_21_20_20_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_20_20_0_seedLimit_eq : pk2_21_20_20_0.seedLimit = (62903181216230 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_20_0.cutWeight 0) pk2_21_20_20_0.history pk2_21_20_20_0_seedTab pk2_21_20_20_0_seedRun]; decide +kernel
private def pk2_21_20_20_0_pointTab (i : ℕ) : Mass := ML530.getD i (fun _ => 0)
private theorem pk2_21_20_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_20_0.cutWeight 2) i k = pk2_21_20_20_0_pointTab i k := running_eq_table_fast 25 (pk2_21_20_20_0.cutWeight 2) pk2_21_20_20_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_20_20_0_pointLimit_eq : pk2_21_20_20_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_20_0.cutWeight 2) (fun _ => pk2_21_20_20_0.initialMass) pk2_21_20_20_0_pointTab pk2_21_20_20_0_pointRun]; decide +kernel
theorem pk2_21_20_20_0_valid : pk2_21_20_20_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_20_20_0 W171 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_20_20_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_20_20_0

section Prof_pk2_21_21_17_0
def pk2_21_21_17_0 : Profile := ⟨HS265, ML531, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_21_21_17_0_seedTab (i : ℕ) : Mass := ML508.getD i (fun _ => 0)
private theorem pk2_21_21_17_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_17_0.cutWeight 0) i k = pk2_21_21_17_0_seedTab i k := running_eq_table_fast 25 (pk2_21_21_17_0.cutWeight 0) pk2_21_21_17_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_21_17_0_seedLimit_eq : pk2_21_21_17_0.seedLimit = (68672922199096 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_17_0.cutWeight 0) pk2_21_21_17_0.history pk2_21_21_17_0_seedTab pk2_21_21_17_0_seedRun]; decide +kernel
private def pk2_21_21_17_0_pointTab (i : ℕ) : Mass := ML509.getD i (fun _ => 0)
private theorem pk2_21_21_17_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_17_0.cutWeight 2) i k = pk2_21_21_17_0_pointTab i k := running_eq_table_fast 25 (pk2_21_21_17_0.cutWeight 2) pk2_21_21_17_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_21_17_0_pointLimit_eq : pk2_21_21_17_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_17_0.cutWeight 2) (fun _ => pk2_21_21_17_0.initialMass) pk2_21_21_17_0_pointTab pk2_21_21_17_0_pointRun]; decide +kernel
theorem pk2_21_21_17_0_valid : pk2_21_21_17_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_21_17_0 W170 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_21_17_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_21_17_0

section Prof_pk2_21_21_21_0
def pk2_21_21_21_0 : Profile := ⟨HS266, ML532, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_21_21_21_0_seedTab (i : ℕ) : Mass := ML529.getD i (fun _ => 0)
private theorem pk2_21_21_21_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_21_0.cutWeight 0) i k = pk2_21_21_21_0_seedTab i k := running_eq_table_fast 25 (pk2_21_21_21_0.cutWeight 0) pk2_21_21_21_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_21_21_0_seedLimit_eq : pk2_21_21_21_0.seedLimit = (62305831077614 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_21_0.cutWeight 0) pk2_21_21_21_0.history pk2_21_21_21_0_seedTab pk2_21_21_21_0_seedRun]; decide +kernel
private def pk2_21_21_21_0_pointTab (i : ℕ) : Mass := ML530.getD i (fun _ => 0)
private theorem pk2_21_21_21_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_21_0.cutWeight 2) i k = pk2_21_21_21_0_pointTab i k := running_eq_table_fast 25 (pk2_21_21_21_0.cutWeight 2) pk2_21_21_21_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_21_21_0_pointLimit_eq : pk2_21_21_21_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_21_0.cutWeight 2) (fun _ => pk2_21_21_21_0.initialMass) pk2_21_21_21_0_pointTab pk2_21_21_21_0_pointRun]; decide +kernel
theorem pk2_21_21_21_0_valid : pk2_21_21_21_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_21_21_0 W171 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_21_21_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_21_21_0

section Prof_pk2_21_21_4_0
def pk2_21_21_4_0 : Profile := ⟨HS267, ML533, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_21_21_4_0_seedTab (i : ℕ) : Mass := ML511.getD i (fun _ => 0)
private theorem pk2_21_21_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_4_0.cutWeight 0) i k = pk2_21_21_4_0_seedTab i k := running_eq_table_fast 25 (pk2_21_21_4_0.cutWeight 0) pk2_21_21_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_21_4_0_seedLimit_eq : pk2_21_21_4_0.seedLimit = (62475944795894 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_4_0.cutWeight 0) pk2_21_21_4_0.history pk2_21_21_4_0_seedTab pk2_21_21_4_0_seedRun]; decide +kernel
private def pk2_21_21_4_0_pointTab (i : ℕ) : Mass := ML512.getD i (fun _ => 0)
private theorem pk2_21_21_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_4_0.cutWeight 2) i k = pk2_21_21_4_0_pointTab i k := running_eq_table_fast 25 (pk2_21_21_4_0.cutWeight 2) pk2_21_21_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_21_4_0_pointLimit_eq : pk2_21_21_4_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_4_0.cutWeight 2) (fun _ => pk2_21_21_4_0.initialMass) pk2_21_21_4_0_pointTab pk2_21_21_4_0_pointRun]; decide +kernel
theorem pk2_21_21_4_0_valid : pk2_21_21_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_21_4_0 W32 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_21_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_21_4_0

section Prof_pk2_21_5_0_0
def pk2_21_5_0_0 : Profile := ⟨HS268, ML534, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_21_5_0_0_seedTab (i : ℕ) : Mass := ML514.getD i (fun _ => 0)
private theorem pk2_21_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_0_0.cutWeight 0) i k = pk2_21_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_5_0_0.cutWeight 0) pk2_21_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_5_0_0_seedLimit_eq : pk2_21_5_0_0.seedLimit = (68896140055848 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_0_0.cutWeight 0) pk2_21_5_0_0.history pk2_21_5_0_0_seedTab pk2_21_5_0_0_seedRun]; decide +kernel
private def pk2_21_5_0_0_pointTab (i : ℕ) : Mass := ML515.getD i (fun _ => 0)
private theorem pk2_21_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_0_0.cutWeight 2) i k = pk2_21_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_5_0_0.cutWeight 2) pk2_21_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_5_0_0_pointLimit_eq : pk2_21_5_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_0_0.cutWeight 2) (fun _ => pk2_21_5_0_0.initialMass) pk2_21_5_0_0_pointTab pk2_21_5_0_0_pointRun]; decide +kernel
theorem pk2_21_5_0_0_valid : pk2_21_5_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_5_0_0 W172 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_5_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_5_0_0

section Prof_pk2_21_5_4_0
def pk2_21_5_4_0 : Profile := ⟨HS269, ML535, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_21_5_4_0_seedTab (i : ℕ) : Mass := ML517.getD i (fun _ => 0)
private theorem pk2_21_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_4_0.cutWeight 0) i k = pk2_21_5_4_0_seedTab i k := running_eq_table_fast 25 (pk2_21_5_4_0.cutWeight 0) pk2_21_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_5_4_0_seedLimit_eq : pk2_21_5_4_0.seedLimit = (62529048934366 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_4_0.cutWeight 0) pk2_21_5_4_0.history pk2_21_5_4_0_seedTab pk2_21_5_4_0_seedRun]; decide +kernel
private def pk2_21_5_4_0_pointTab (i : ℕ) : Mass := ML518.getD i (fun _ => 0)
private theorem pk2_21_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_4_0.cutWeight 2) i k = pk2_21_5_4_0_pointTab i k := running_eq_table_fast 25 (pk2_21_5_4_0.cutWeight 2) pk2_21_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_5_4_0_pointLimit_eq : pk2_21_5_4_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_4_0.cutWeight 2) (fun _ => pk2_21_5_4_0.initialMass) pk2_21_5_4_0_pointTab pk2_21_5_4_0_pointRun]; decide +kernel
theorem pk2_21_5_4_0_valid : pk2_21_5_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_5_4_0 W167 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_5_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_5_4_0

section Prof_pk2_24_16_0_0
def pk2_24_16_0_0 : Profile := ⟨HS270, ML536, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_24_16_0_0_seedTab (i : ℕ) : Mass := ML537.getD i (fun _ => 0)
private theorem pk2_24_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_16_0_0.cutWeight 0) i k = pk2_24_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_24_16_0_0.cutWeight 0) pk2_24_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_16_0_0_seedLimit_eq : pk2_24_16_0_0.seedLimit = (79975263172276 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_16_0_0.cutWeight 0) pk2_24_16_0_0.history pk2_24_16_0_0_seedTab pk2_24_16_0_0_seedRun]; decide +kernel
private def pk2_24_16_0_0_pointTab (i : ℕ) : Mass := ML538.getD i (fun _ => 0)
private theorem pk2_24_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_16_0_0.cutWeight 2) i k = pk2_24_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_24_16_0_0.cutWeight 2) pk2_24_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_16_0_0_pointLimit_eq : pk2_24_16_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_16_0_0.cutWeight 2) (fun _ => pk2_24_16_0_0.initialMass) pk2_24_16_0_0_pointTab pk2_24_16_0_0_pointRun]; decide +kernel
theorem pk2_24_16_0_0_valid : pk2_24_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_24_16_0_0 W173 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_24_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_24_16_0_0

section Prof_pk2_24_24_8_0
def pk2_24_24_8_0 : Profile := ⟨HS271, ML539, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_24_24_8_0_seedTab (i : ℕ) : Mass := ML540.getD i (fun _ => 0)
private theorem pk2_24_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_24_8_0.cutWeight 0) i k = pk2_24_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_24_24_8_0.cutWeight 0) pk2_24_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_24_8_0_seedLimit_eq : pk2_24_24_8_0.seedLimit = (77335784136172 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_24_8_0.cutWeight 0) pk2_24_24_8_0.history pk2_24_24_8_0_seedTab pk2_24_24_8_0_seedRun]; decide +kernel
private def pk2_24_24_8_0_pointTab (i : ℕ) : Mass := ML541.getD i (fun _ => 0)
private theorem pk2_24_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_24_8_0.cutWeight 2) i k = pk2_24_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_24_24_8_0.cutWeight 2) pk2_24_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_24_8_0_pointLimit_eq : pk2_24_24_8_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_24_8_0.cutWeight 2) (fun _ => pk2_24_24_8_0.initialMass) pk2_24_24_8_0_pointTab pk2_24_24_8_0_pointRun]; decide +kernel
theorem pk2_24_24_8_0_valid : pk2_24_24_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_24_24_8_0 W174 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_24_24_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_24_24_8_0

section Prof_pk2_24_8_0_0
def pk2_24_8_0_0 : Profile := ⟨HS272, ML542, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_24_8_0_0_seedTab (i : ℕ) : Mass := ML543.getD i (fun _ => 0)
private theorem pk2_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_0_0.cutWeight 0) i k = pk2_24_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_24_8_0_0.cutWeight 0) pk2_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_8_0_0_seedLimit_eq : pk2_24_8_0_0.seedLimit = (79037019533246 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_0_0.cutWeight 0) pk2_24_8_0_0.history pk2_24_8_0_0_seedTab pk2_24_8_0_0_seedRun]; decide +kernel
private def pk2_24_8_0_0_pointTab (i : ℕ) : Mass := ML544.getD i (fun _ => 0)
private theorem pk2_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_0_0.cutWeight 2) i k = pk2_24_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_24_8_0_0.cutWeight 2) pk2_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_8_0_0_pointLimit_eq : pk2_24_8_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_0_0.cutWeight 2) (fun _ => pk2_24_8_0_0.initialMass) pk2_24_8_0_0_pointTab pk2_24_8_0_0_pointRun]; decide +kernel
theorem pk2_24_8_0_0_valid : pk2_24_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_24_8_0_0 W175 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_24_8_0_0

section Prof_pk2_24_8_8_0
def pk2_24_8_8_0 : Profile := ⟨HS273, ML545, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_24_8_8_0_seedTab (i : ℕ) : Mass := ML543.getD i (fun _ => 0)
private theorem pk2_24_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_8_0.cutWeight 0) i k = pk2_24_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_24_8_8_0.cutWeight 0) pk2_24_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_8_8_0_seedLimit_eq : pk2_24_8_8_0.seedLimit = (77388888274644 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_8_0.cutWeight 0) pk2_24_8_8_0.history pk2_24_8_8_0_seedTab pk2_24_8_8_0_seedRun]; decide +kernel
private def pk2_24_8_8_0_pointTab (i : ℕ) : Mass := ML544.getD i (fun _ => 0)
private theorem pk2_24_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_8_0.cutWeight 2) i k = pk2_24_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_24_8_8_0.cutWeight 2) pk2_24_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_8_8_0_pointLimit_eq : pk2_24_8_8_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_8_0.cutWeight 2) (fun _ => pk2_24_8_8_0.initialMass) pk2_24_8_8_0_pointTab pk2_24_8_8_0_pointRun]; decide +kernel
theorem pk2_24_8_8_0_valid : pk2_24_8_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_24_8_8_0 W176 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_24_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_24_8_8_0

section Prof_pk2_25_16_16_0
def pk2_25_16_16_0 : Profile := ⟨HS274, ML546, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_25_16_16_0_seedTab (i : ℕ) : Mass := ML547.getD i (fun _ => 0)
private theorem pk2_25_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_16_16_0.cutWeight 0) i k = pk2_25_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_25_16_16_0.cutWeight 0) pk2_25_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_16_16_0_seedLimit_eq : pk2_25_16_16_0.seedLimit = (78988045856356 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_16_16_0.cutWeight 0) pk2_25_16_16_0.history pk2_25_16_16_0_seedTab pk2_25_16_16_0_seedRun]; decide +kernel
private def pk2_25_16_16_0_pointTab (i : ℕ) : Mass := ML548.getD i (fun _ => 0)
private theorem pk2_25_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_16_16_0.cutWeight 2) i k = pk2_25_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_25_16_16_0.cutWeight 2) pk2_25_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_16_16_0_pointLimit_eq : pk2_25_16_16_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_16_16_0.cutWeight 2) (fun _ => pk2_25_16_16_0.initialMass) pk2_25_16_16_0_pointTab pk2_25_16_16_0_pointRun]; decide +kernel
theorem pk2_25_16_16_0_valid : pk2_25_16_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_25_16_16_0 W177 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_16_16_0

section Prof_pk2_25_24_0_0
def pk2_25_24_0_0 : Profile := ⟨HS275, ML549, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_25_24_0_0_seedTab (i : ℕ) : Mass := ML540.getD i (fun _ => 0)
private theorem pk2_25_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_0_0.cutWeight 0) i k = pk2_25_24_0_0_seedTab i k := running_eq_table_fast 25 (pk2_25_24_0_0.cutWeight 0) pk2_25_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_24_0_0_seedLimit_eq : pk2_25_24_0_0.seedLimit = (77996698078854 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_0_0.cutWeight 0) pk2_25_24_0_0.history pk2_25_24_0_0_seedTab pk2_25_24_0_0_seedRun]; decide +kernel
private def pk2_25_24_0_0_pointTab (i : ℕ) : Mass := ML541.getD i (fun _ => 0)
private theorem pk2_25_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_0_0.cutWeight 2) i k = pk2_25_24_0_0_pointTab i k := running_eq_table_fast 25 (pk2_25_24_0_0.cutWeight 2) pk2_25_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_24_0_0_pointLimit_eq : pk2_25_24_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_0_0.cutWeight 2) (fun _ => pk2_25_24_0_0.initialMass) pk2_25_24_0_0_pointTab pk2_25_24_0_0_pointRun]; decide +kernel
theorem pk2_25_24_0_0_valid : pk2_25_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_25_24_0_0 W178 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_24_0_0

section Prof_pk2_25_24_24_0
def pk2_25_24_24_0 : Profile := ⟨HS276, ML550, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_25_24_24_0_seedTab (i : ℕ) : Mass := ML551.getD i (fun _ => 0)
private theorem pk2_25_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_24_0.cutWeight 0) i k = pk2_25_24_24_0_seedTab i k := running_eq_table_fast 25 (pk2_25_24_24_0.cutWeight 0) pk2_25_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_24_24_0_seedLimit_eq : pk2_25_24_24_0.seedLimit = (76348566820252 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_24_0.cutWeight 0) pk2_25_24_24_0.history pk2_25_24_24_0_seedTab pk2_25_24_24_0_seedRun]; decide +kernel
private def pk2_25_24_24_0_pointTab (i : ℕ) : Mass := ML552.getD i (fun _ => 0)
private theorem pk2_25_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_24_0.cutWeight 2) i k = pk2_25_24_24_0_pointTab i k := running_eq_table_fast 25 (pk2_25_24_24_0.cutWeight 2) pk2_25_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_24_24_0_pointLimit_eq : pk2_25_24_24_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_24_0.cutWeight 2) (fun _ => pk2_25_24_24_0.initialMass) pk2_25_24_24_0_pointTab pk2_25_24_24_0_pointRun]; decide +kernel
theorem pk2_25_24_24_0_valid : pk2_25_24_24_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_25_24_24_0 W179 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_24_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_24_24_0

section Prof_pk2_25_24_8_0
def pk2_25_24_8_0 : Profile := ⟨HS277, ML553, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_25_24_8_0_seedTab (i : ℕ) : Mass := ML540.getD i (fun _ => 0)
private theorem pk2_25_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_8_0.cutWeight 0) i k = pk2_25_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_25_24_8_0.cutWeight 0) pk2_25_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_24_8_0_seedLimit_eq : pk2_25_24_8_0.seedLimit = (76348566820252 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_8_0.cutWeight 0) pk2_25_24_8_0.history pk2_25_24_8_0_seedTab pk2_25_24_8_0_seedRun]; decide +kernel
private def pk2_25_24_8_0_pointTab (i : ℕ) : Mass := ML541.getD i (fun _ => 0)
private theorem pk2_25_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_8_0.cutWeight 2) i k = pk2_25_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_25_24_8_0.cutWeight 2) pk2_25_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_24_8_0_pointLimit_eq : pk2_25_24_8_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_8_0.cutWeight 2) (fun _ => pk2_25_24_8_0.initialMass) pk2_25_24_8_0_pointTab pk2_25_24_8_0_pointRun]; decide +kernel
theorem pk2_25_24_8_0_valid : pk2_25_24_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_25_24_8_0 W180 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_24_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_24_8_0

section Prof_pk2_25_25_24_0
def pk2_25_25_24_0 : Profile := ⟨HS278, ML554, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_25_25_24_0_seedTab (i : ℕ) : Mass := ML551.getD i (fun _ => 0)
private theorem pk2_25_25_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_24_0.cutWeight 0) i k = pk2_25_25_24_0_seedTab i k := running_eq_table_fast 25 (pk2_25_25_24_0.cutWeight 0) pk2_25_25_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_25_24_0_seedLimit_eq : pk2_25_25_24_0.seedLimit = (75494093979580 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_24_0.cutWeight 0) pk2_25_25_24_0.history pk2_25_25_24_0_seedTab pk2_25_25_24_0_seedRun]; decide +kernel
private def pk2_25_25_24_0_pointTab (i : ℕ) : Mass := ML552.getD i (fun _ => 0)
private theorem pk2_25_25_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_24_0.cutWeight 2) i k = pk2_25_25_24_0_pointTab i k := running_eq_table_fast 25 (pk2_25_25_24_0.cutWeight 2) pk2_25_25_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_25_24_0_pointLimit_eq : pk2_25_25_24_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_24_0.cutWeight 2) (fun _ => pk2_25_25_24_0.initialMass) pk2_25_25_24_0_pointTab pk2_25_25_24_0_pointRun]; decide +kernel
theorem pk2_25_25_24_0_valid : pk2_25_25_24_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_25_25_24_0 W179 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_25_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_25_24_0

section Prof_pk2_25_25_8_0
def pk2_25_25_8_0 : Profile := ⟨HS279, ML555, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_25_25_8_0_seedTab (i : ℕ) : Mass := ML540.getD i (fun _ => 0)
private theorem pk2_25_25_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_8_0.cutWeight 0) i k = pk2_25_25_8_0_seedTab i k := running_eq_table_fast 25 (pk2_25_25_8_0.cutWeight 0) pk2_25_25_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_25_8_0_seedLimit_eq : pk2_25_25_8_0.seedLimit = (75494093979580 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_8_0.cutWeight 0) pk2_25_25_8_0.history pk2_25_25_8_0_seedTab pk2_25_25_8_0_seedRun]; decide +kernel
private def pk2_25_25_8_0_pointTab (i : ℕ) : Mass := ML541.getD i (fun _ => 0)
private theorem pk2_25_25_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_8_0.cutWeight 2) i k = pk2_25_25_8_0_pointTab i k := running_eq_table_fast 25 (pk2_25_25_8_0.cutWeight 2) pk2_25_25_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_25_8_0_pointLimit_eq : pk2_25_25_8_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_8_0.cutWeight 2) (fun _ => pk2_25_25_8_0.initialMass) pk2_25_25_8_0_pointTab pk2_25_25_8_0_pointRun]; decide +kernel
theorem pk2_25_25_8_0_valid : pk2_25_25_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_25_25_8_0 W180 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_25_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_25_8_0

section Prof_pk2_28_0_0_0
def pk2_28_0_0_0 : Profile := ⟨HS280, ML556, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_28_0_0_0_seedTab (i : ℕ) : Mass := ML557.getD i (fun _ => 0)
private theorem pk2_28_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_0_0_0.cutWeight 0) i k = pk2_28_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_0_0_0.cutWeight 0) pk2_28_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_0_0_0_seedLimit_eq : pk2_28_0_0_0.seedLimit = (73700102723947 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_0_0_0.cutWeight 0) pk2_28_0_0_0.history pk2_28_0_0_0_seedTab pk2_28_0_0_0_seedRun]; decide +kernel
private def pk2_28_0_0_0_pointTab (i : ℕ) : Mass := ML558.getD i (fun _ => 0)
private theorem pk2_28_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_0_0_0.cutWeight 2) i k = pk2_28_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_0_0_0.cutWeight 2) pk2_28_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_0_0_0_pointLimit_eq : pk2_28_0_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_0_0_0.cutWeight 2) (fun _ => pk2_28_0_0_0.initialMass) pk2_28_0_0_0_pointTab pk2_28_0_0_0_pointRun]; decide +kernel
theorem pk2_28_0_0_0_valid : pk2_28_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_28_0_0_0 W181 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_0_0_0

section Prof_pk2_28_12_0_0
def pk2_28_12_0_0 : Profile := ⟨HS281, ML559, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_28_12_0_0_seedTab (i : ℕ) : Mass := ML560.getD i (fun _ => 0)
private theorem pk2_28_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_0_0.cutWeight 0) i k = pk2_28_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_12_0_0.cutWeight 0) pk2_28_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_12_0_0_seedLimit_eq : pk2_28_12_0_0.seedLimit = (67276363608547 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_0_0.cutWeight 0) pk2_28_12_0_0.history pk2_28_12_0_0_seedTab pk2_28_12_0_0_seedRun]; decide +kernel
private def pk2_28_12_0_0_pointTab (i : ℕ) : Mass := ML561.getD i (fun _ => 0)
private theorem pk2_28_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_0_0.cutWeight 2) i k = pk2_28_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_12_0_0.cutWeight 2) pk2_28_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_12_0_0_pointLimit_eq : pk2_28_12_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_0_0.cutWeight 2) (fun _ => pk2_28_12_0_0.initialMass) pk2_28_12_0_0_pointTab pk2_28_12_0_0_pointRun]; decide +kernel
theorem pk2_28_12_0_0_valid : pk2_28_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_28_12_0_0 W182 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_12_0_0

section Prof_pk2_28_12_12_0
def pk2_28_12_12_0 : Profile := ⟨HS282, ML562, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_28_12_12_0_seedTab (i : ℕ) : Mass := ML563.getD i (fun _ => 0)
private theorem pk2_28_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_12_0.cutWeight 0) i k = pk2_28_12_12_0_seedTab i k := running_eq_table_fast 25 (pk2_28_12_12_0.cutWeight 0) pk2_28_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_12_12_0_seedLimit_eq : pk2_28_12_12_0.seedLimit = (59125604036002 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_12_0.cutWeight 0) pk2_28_12_12_0.history pk2_28_12_12_0_seedTab pk2_28_12_12_0_seedRun]; decide +kernel
private def pk2_28_12_12_0_pointTab (i : ℕ) : Mass := ML564.getD i (fun _ => 0)
private theorem pk2_28_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_12_0.cutWeight 2) i k = pk2_28_12_12_0_pointTab i k := running_eq_table_fast 25 (pk2_28_12_12_0.cutWeight 2) pk2_28_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_12_12_0_pointLimit_eq : pk2_28_12_12_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_12_0.cutWeight 2) (fun _ => pk2_28_12_12_0.initialMass) pk2_28_12_12_0_pointTab pk2_28_12_12_0_pointRun]; decide +kernel
theorem pk2_28_12_12_0_valid : pk2_28_12_12_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_28_12_12_0 W80 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_12_12_0

section Prof_pk2_28_16_0_0
def pk2_28_16_0_0 : Profile := ⟨HS283, ML565, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_28_16_0_0_seedTab (i : ℕ) : Mass := ML566.getD i (fun _ => 0)
private theorem pk2_28_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_16_0_0.cutWeight 0) i k = pk2_28_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_16_0_0.cutWeight 0) pk2_28_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_16_0_0_seedLimit_eq : pk2_28_16_0_0.seedLimit = (73646998585475 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_16_0_0.cutWeight 0) pk2_28_16_0_0.history pk2_28_16_0_0_seedTab pk2_28_16_0_0_seedRun]; decide +kernel
private def pk2_28_16_0_0_pointTab (i : ℕ) : Mass := ML567.getD i (fun _ => 0)
private theorem pk2_28_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_16_0_0.cutWeight 2) i k = pk2_28_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_16_0_0.cutWeight 2) pk2_28_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_16_0_0_pointLimit_eq : pk2_28_16_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_16_0_0.cutWeight 2) (fun _ => pk2_28_16_0_0.initialMass) pk2_28_16_0_0_pointTab pk2_28_16_0_0_pointRun]; decide +kernel
theorem pk2_28_16_0_0_valid : pk2_28_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_28_16_0_0 W183 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_16_0_0

section Prof_pk2_28_20_20_0
def pk2_28_20_20_0 : Profile := ⟨HS284, ML568, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_28_20_20_0_seedTab (i : ℕ) : Mass := ML569.getD i (fun _ => 0)
private theorem pk2_28_20_20_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_20_0.cutWeight 0) i k = pk2_28_20_20_0_seedTab i k := running_eq_table_fast 25 (pk2_28_20_20_0.cutWeight 0) pk2_28_20_20_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_20_20_0_seedLimit_eq : pk2_28_20_20_0.seedLimit = (61814247870057 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_20_0.cutWeight 0) pk2_28_20_20_0.history pk2_28_20_20_0_seedTab pk2_28_20_20_0_seedRun]; decide +kernel
private def pk2_28_20_20_0_pointTab (i : ℕ) : Mass := ML570.getD i (fun _ => 0)
private theorem pk2_28_20_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_20_0.cutWeight 2) i k = pk2_28_20_20_0_pointTab i k := running_eq_table_fast 25 (pk2_28_20_20_0.cutWeight 2) pk2_28_20_20_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_20_20_0_pointLimit_eq : pk2_28_20_20_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_20_0.cutWeight 2) (fun _ => pk2_28_20_20_0.initialMass) pk2_28_20_20_0_pointTab pk2_28_20_20_0_pointRun]; decide +kernel
theorem pk2_28_20_20_0_valid : pk2_28_20_20_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_28_20_20_0 W184 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_20_20_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_20_20_0

section Prof_pk2_28_20_4_0
def pk2_28_20_4_0 : Profile := ⟨HS285, ML571, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_28_20_4_0_seedTab (i : ℕ) : Mass := ML572.getD i (fun _ => 0)
private theorem pk2_28_20_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_4_0.cutWeight 0) i k = pk2_28_20_4_0_seedTab i k := running_eq_table_fast 25 (pk2_28_20_4_0.cutWeight 0) pk2_28_20_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_20_4_0_seedLimit_eq : pk2_28_20_4_0.seedLimit = (61814247870057 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_4_0.cutWeight 0) pk2_28_20_4_0.history pk2_28_20_4_0_seedTab pk2_28_20_4_0_seedRun]; decide +kernel
private def pk2_28_20_4_0_pointTab (i : ℕ) : Mass := ML573.getD i (fun _ => 0)
private theorem pk2_28_20_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_4_0.cutWeight 2) i k = pk2_28_20_4_0_pointTab i k := running_eq_table_fast 25 (pk2_28_20_4_0.cutWeight 2) pk2_28_20_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_20_4_0_pointLimit_eq : pk2_28_20_4_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_4_0.cutWeight 2) (fun _ => pk2_28_20_4_0.initialMass) pk2_28_20_4_0_pointTab pk2_28_20_4_0_pointRun]; decide +kernel
theorem pk2_28_20_4_0_valid : pk2_28_20_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_28_20_4_0 W185 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_20_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_20_4_0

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

section Prof_pk2_28_24_0_0
def pk2_28_24_0_0 : Profile := ⟨HS286, ML574, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_28_24_0_0_seedTab (i : ℕ) : Mass := ML575.getD i (fun _ => 0)
private theorem pk2_28_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_0_0.cutWeight 0) i k = pk2_28_24_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_24_0_0.cutWeight 0) pk2_28_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_24_0_0_seedLimit_eq : pk2_28_24_0_0.seedLimit = (72577842327147 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_0_0.cutWeight 0) pk2_28_24_0_0.history pk2_28_24_0_0_seedTab pk2_28_24_0_0_seedRun]; decide +kernel
private def pk2_28_24_0_0_pointTab (i : ℕ) : Mass := ML576.getD i (fun _ => 0)
private theorem pk2_28_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_0_0.cutWeight 2) i k = pk2_28_24_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_24_0_0.cutWeight 2) pk2_28_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_24_0_0_pointLimit_eq : pk2_28_24_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_0_0.cutWeight 2) (fun _ => pk2_28_24_0_0.initialMass) pk2_28_24_0_0_pointTab pk2_28_24_0_0_pointRun]; decide +kernel
theorem pk2_28_24_0_0_valid : pk2_28_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_28_24_0_0 W186 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_24_0_0

section Prof_pk2_28_24_24_0
def pk2_28_24_24_0 : Profile := ⟨HS287, ML577, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_28_24_24_0_seedTab (i : ℕ) : Mass := ML578.getD i (fun _ => 0)
private theorem pk2_28_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_24_0.cutWeight 0) i k = pk2_28_24_24_0_seedTab i k := running_eq_table_fast 25 (pk2_28_24_24_0.cutWeight 0) pk2_28_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_24_24_0_seedLimit_eq : pk2_28_24_24_0.seedLimit = (71000671087626 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_24_0.cutWeight 0) pk2_28_24_24_0.history pk2_28_24_24_0_seedTab pk2_28_24_24_0_seedRun]; decide +kernel
private def pk2_28_24_24_0_pointTab (i : ℕ) : Mass := ML579.getD i (fun _ => 0)
private theorem pk2_28_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_24_0.cutWeight 2) i k = pk2_28_24_24_0_pointTab i k := running_eq_table_fast 25 (pk2_28_24_24_0.cutWeight 2) pk2_28_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_24_24_0_pointLimit_eq : pk2_28_24_24_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_24_0.cutWeight 2) (fun _ => pk2_28_24_24_0.initialMass) pk2_28_24_24_0_pointTab pk2_28_24_24_0_pointRun]; decide +kernel
theorem pk2_28_24_24_0_valid : pk2_28_24_24_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_28_24_24_0 W187 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_24_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_24_24_0

section Prof_pk2_28_24_8_0
def pk2_28_24_8_0 : Profile := ⟨HS288, ML580, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_28_24_8_0_seedTab (i : ℕ) : Mass := ML581.getD i (fun _ => 0)
private theorem pk2_28_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_8_0.cutWeight 0) i k = pk2_28_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_28_24_8_0.cutWeight 0) pk2_28_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_24_8_0_seedLimit_eq : pk2_28_24_8_0.seedLimit = (71000671087626 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_8_0.cutWeight 0) pk2_28_24_8_0.history pk2_28_24_8_0_seedTab pk2_28_24_8_0_seedRun]; decide +kernel
private def pk2_28_24_8_0_pointTab (i : ℕ) : Mass := ML582.getD i (fun _ => 0)
private theorem pk2_28_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_8_0.cutWeight 2) i k = pk2_28_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_28_24_8_0.cutWeight 2) pk2_28_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_24_8_0_pointLimit_eq : pk2_28_24_8_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_8_0.cutWeight 2) (fun _ => pk2_28_24_8_0.initialMass) pk2_28_24_8_0_pointTab pk2_28_24_8_0_pointRun]; decide +kernel
theorem pk2_28_24_8_0_valid : pk2_28_24_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_28_24_8_0 W188 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_24_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_24_8_0

section Prof_pk2_28_28_12_0
def pk2_28_28_12_0 : Profile := ⟨HS289, ML583, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_28_28_12_0_seedTab (i : ℕ) : Mass := ML584.getD i (fun _ => 0)
private theorem pk2_28_28_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_12_0.cutWeight 0) i k = pk2_28_28_12_0_seedTab i k := running_eq_table_fast 25 (pk2_28_28_12_0.cutWeight 0) pk2_28_28_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_28_12_0_seedLimit_eq : pk2_28_28_12_0.seedLimit = (59072499897530 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_12_0.cutWeight 0) pk2_28_28_12_0.history pk2_28_28_12_0_seedTab pk2_28_28_12_0_seedRun]; decide +kernel
private def pk2_28_28_12_0_pointTab (i : ℕ) : Mass := ML585.getD i (fun _ => 0)
private theorem pk2_28_28_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_12_0.cutWeight 2) i k = pk2_28_28_12_0_pointTab i k := running_eq_table_fast 25 (pk2_28_28_12_0.cutWeight 2) pk2_28_28_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_28_12_0_pointLimit_eq : pk2_28_28_12_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_12_0.cutWeight 2) (fun _ => pk2_28_28_12_0.initialMass) pk2_28_28_12_0_pointTab pk2_28_28_12_0_pointRun]; decide +kernel
theorem pk2_28_28_12_0_valid : pk2_28_28_12_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_28_28_12_0 W97 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_28_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_28_12_0

section Prof_pk2_28_28_24_0
def pk2_28_28_24_0 : Profile := ⟨HS290, ML586, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_28_28_24_0_seedTab (i : ℕ) : Mass := ML587.getD i (fun _ => 0)
private theorem pk2_28_28_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_24_0.cutWeight 0) i k = pk2_28_28_24_0_seedTab i k := running_eq_table_fast 25 (pk2_28_28_24_0.cutWeight 0) pk2_28_28_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_28_24_0_seedLimit_eq : pk2_28_28_24_0.seedLimit = (65579708469696 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_24_0.cutWeight 0) pk2_28_28_24_0.history pk2_28_28_24_0_seedTab pk2_28_28_24_0_seedRun]; decide +kernel
private def pk2_28_28_24_0_pointTab (i : ℕ) : Mass := ML588.getD i (fun _ => 0)
private theorem pk2_28_28_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_24_0.cutWeight 2) i k = pk2_28_28_24_0_pointTab i k := running_eq_table_fast 25 (pk2_28_28_24_0.cutWeight 2) pk2_28_28_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_28_24_0_pointLimit_eq : pk2_28_28_24_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_24_0.cutWeight 2) (fun _ => pk2_28_28_24_0.initialMass) pk2_28_28_24_0_pointTab pk2_28_28_24_0_pointRun]; decide +kernel
theorem pk2_28_28_24_0_valid : pk2_28_28_24_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_28_28_24_0 W189 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_28_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_28_24_0

section Prof_pk2_28_28_28_0
def pk2_28_28_28_0 : Profile := ⟨HS291, ML589, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_28_28_28_0_seedTab (i : ℕ) : Mass := ML590.getD i (fun _ => 0)
private theorem pk2_28_28_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_28_0.cutWeight 0) i k = pk2_28_28_28_0_seedTab i k := running_eq_table_fast 25 (pk2_28_28_28_0.cutWeight 0) pk2_28_28_28_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_28_28_0_seedLimit_eq : pk2_28_28_28_0.seedLimit = (59072499897530 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_28_0.cutWeight 0) pk2_28_28_28_0.history pk2_28_28_28_0_seedTab pk2_28_28_28_0_seedRun]; decide +kernel
private def pk2_28_28_28_0_pointTab (i : ℕ) : Mass := ML591.getD i (fun _ => 0)
private theorem pk2_28_28_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_28_0.cutWeight 2) i k = pk2_28_28_28_0_pointTab i k := running_eq_table_fast 25 (pk2_28_28_28_0.cutWeight 2) pk2_28_28_28_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_28_28_0_pointLimit_eq : pk2_28_28_28_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_28_0.cutWeight 2) (fun _ => pk2_28_28_28_0.initialMass) pk2_28_28_28_0_pointTab pk2_28_28_28_0_pointRun]; decide +kernel
theorem pk2_28_28_28_0_valid : pk2_28_28_28_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_28_28_28_0 W101 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_28_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_28_28_0

section Prof_pk2_28_8_0_0
def pk2_28_8_0_0 : Profile := ⟨HS292, ML592, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_28_8_0_0_seedTab (i : ℕ) : Mass := ML593.getD i (fun _ => 0)
private theorem pk2_28_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_0_0.cutWeight 0) i k = pk2_28_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_8_0_0.cutWeight 0) pk2_28_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_8_0_0_seedLimit_eq : pk2_28_8_0_0.seedLimit = (72630946465619 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_0_0.cutWeight 0) pk2_28_8_0_0.history pk2_28_8_0_0_seedTab pk2_28_8_0_0_seedRun]; decide +kernel
private def pk2_28_8_0_0_pointTab (i : ℕ) : Mass := ML594.getD i (fun _ => 0)
private theorem pk2_28_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_0_0.cutWeight 2) i k = pk2_28_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_8_0_0.cutWeight 2) pk2_28_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_8_0_0_pointLimit_eq : pk2_28_8_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_0_0.cutWeight 2) (fun _ => pk2_28_8_0_0.initialMass) pk2_28_8_0_0_pointTab pk2_28_8_0_0_pointRun]; decide +kernel
theorem pk2_28_8_0_0_valid : pk2_28_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_28_8_0_0 W190 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_8_0_0

section Prof_pk2_28_8_8_0
def pk2_28_8_8_0 : Profile := ⟨HS293, ML595, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_28_8_8_0_seedTab (i : ℕ) : Mass := ML596.getD i (fun _ => 0)
private theorem pk2_28_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_8_0.cutWeight 0) i k = pk2_28_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_28_8_8_0.cutWeight 0) pk2_28_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_8_8_0_seedLimit_eq : pk2_28_8_8_0.seedLimit = (71053775226098 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_8_0.cutWeight 0) pk2_28_8_8_0.history pk2_28_8_8_0_seedTab pk2_28_8_8_0_seedRun]; decide +kernel
private def pk2_28_8_8_0_pointTab (i : ℕ) : Mass := ML597.getD i (fun _ => 0)
private theorem pk2_28_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_8_0.cutWeight 2) i k = pk2_28_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_28_8_8_0.cutWeight 2) pk2_28_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_8_8_0_pointLimit_eq : pk2_28_8_8_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_8_0.cutWeight 2) (fun _ => pk2_28_8_8_0.initialMass) pk2_28_8_8_0_pointTab pk2_28_8_8_0_pointRun]; decide +kernel
theorem pk2_28_8_8_0_valid : pk2_28_8_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_28_8_8_0 W191 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_8_8_0

section Prof_pk2_29_0_0_0
def pk2_29_0_0_0 : Profile := ⟨HS294, ML598, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_29_0_0_0_seedTab (i : ℕ) : Mass := ML557.getD i (fun _ => 0)
private theorem pk2_29_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_0_0_0.cutWeight 0) i k = pk2_29_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_0_0_0.cutWeight 0) pk2_29_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_0_0_0_seedLimit_eq : pk2_29_0_0_0.seedLimit = (73206494065987 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_0_0_0.cutWeight 0) pk2_29_0_0_0.history pk2_29_0_0_0_seedTab pk2_29_0_0_0_seedRun]; decide +kernel
private def pk2_29_0_0_0_pointTab (i : ℕ) : Mass := ML558.getD i (fun _ => 0)
private theorem pk2_29_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_0_0_0.cutWeight 2) i k = pk2_29_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_0_0_0.cutWeight 2) pk2_29_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_0_0_0_pointLimit_eq : pk2_29_0_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_0_0_0.cutWeight 2) (fun _ => pk2_29_0_0_0.initialMass) pk2_29_0_0_0_pointTab pk2_29_0_0_0_pointRun]; decide +kernel
theorem pk2_29_0_0_0_valid : pk2_29_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_0_0_0 W181 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_0_0_0

section Prof_pk2_29_12_0_0
def pk2_29_12_0_0 : Profile := ⟨HS295, ML599, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_29_12_0_0_seedTab (i : ℕ) : Mass := ML560.getD i (fun _ => 0)
private theorem pk2_29_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_0_0.cutWeight 0) i k = pk2_29_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_12_0_0.cutWeight 0) pk2_29_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_12_0_0_seedLimit_eq : pk2_29_12_0_0.seedLimit = (66782754950587 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_0_0.cutWeight 0) pk2_29_12_0_0.history pk2_29_12_0_0_seedTab pk2_29_12_0_0_seedRun]; decide +kernel
private def pk2_29_12_0_0_pointTab (i : ℕ) : Mass := ML561.getD i (fun _ => 0)
private theorem pk2_29_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_0_0.cutWeight 2) i k = pk2_29_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_12_0_0.cutWeight 2) pk2_29_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_12_0_0_pointLimit_eq : pk2_29_12_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_0_0.cutWeight 2) (fun _ => pk2_29_12_0_0.initialMass) pk2_29_12_0_0_pointTab pk2_29_12_0_0_pointRun]; decide +kernel
theorem pk2_29_12_0_0_valid : pk2_29_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_12_0_0 W192 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_12_0_0

section Prof_pk2_29_12_4_0
def pk2_29_12_4_0 : Profile := ⟨HS296, ML600, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_29_12_4_0_seedTab (i : ℕ) : Mass := ML601.getD i (fun _ => 0)
private theorem pk2_29_12_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_4_0.cutWeight 0) i k = pk2_29_12_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_12_4_0.cutWeight 0) pk2_29_12_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_12_4_0_seedLimit_eq : pk2_29_12_4_0.seedLimit = (60304587092241 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_4_0.cutWeight 0) pk2_29_12_4_0.history pk2_29_12_4_0_seedTab pk2_29_12_4_0_seedRun]; decide +kernel
private def pk2_29_12_4_0_pointTab (i : ℕ) : Mass := ML602.getD i (fun _ => 0)
private theorem pk2_29_12_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_4_0.cutWeight 2) i k = pk2_29_12_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_12_4_0.cutWeight 2) pk2_29_12_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_12_4_0_pointLimit_eq : pk2_29_12_4_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_4_0.cutWeight 2) (fun _ => pk2_29_12_4_0.initialMass) pk2_29_12_4_0_pointTab pk2_29_12_4_0_pointRun]; decide +kernel
theorem pk2_29_12_4_0_valid : pk2_29_12_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_12_4_0 W81 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_12_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_12_4_0

section Prof_pk2_29_12_8_0
def pk2_29_12_8_0 : Profile := ⟨HS297, ML603, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_29_12_8_0_seedTab (i : ℕ) : Mass := ML604.getD i (fun _ => 0)
private theorem pk2_29_12_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_8_0.cutWeight 0) i k = pk2_29_12_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_12_8_0.cutWeight 0) pk2_29_12_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_12_8_0_seedLimit_eq : pk2_29_12_8_0.seedLimit = (65139203950208 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_8_0.cutWeight 0) pk2_29_12_8_0.history pk2_29_12_8_0_seedTab pk2_29_12_8_0_seedRun]; decide +kernel
private def pk2_29_12_8_0_pointTab (i : ℕ) : Mass := ML605.getD i (fun _ => 0)
private theorem pk2_29_12_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_8_0.cutWeight 2) i k = pk2_29_12_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_12_8_0.cutWeight 2) pk2_29_12_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_12_8_0_pointLimit_eq : pk2_29_12_8_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_8_0.cutWeight 2) (fun _ => pk2_29_12_8_0.initialMass) pk2_29_12_8_0_pointTab pk2_29_12_8_0_pointRun]; decide +kernel
theorem pk2_29_12_8_0_valid : pk2_29_12_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_12_8_0 W193 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_12_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_12_8_0

section Prof_pk2_29_13_12_0
def pk2_29_13_12_0 : Profile := ⟨HS298, ML606, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_29_13_12_0_seedTab (i : ℕ) : Mass := ML563.getD i (fun _ => 0)
private theorem pk2_29_13_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_12_0.cutWeight 0) i k = pk2_29_13_12_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_12_0.cutWeight 0) pk2_29_13_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_12_0_seedLimit_eq : pk2_29_13_12_0.seedLimit = (58204758957706 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_12_0.cutWeight 0) pk2_29_13_12_0.history pk2_29_13_12_0_seedTab pk2_29_13_12_0_seedRun]; decide +kernel
private def pk2_29_13_12_0_pointTab (i : ℕ) : Mass := ML564.getD i (fun _ => 0)
private theorem pk2_29_13_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_12_0.cutWeight 2) i k = pk2_29_13_12_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_12_0.cutWeight 2) pk2_29_13_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_12_0_pointLimit_eq : pk2_29_13_12_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_12_0.cutWeight 2) (fun _ => pk2_29_13_12_0.initialMass) pk2_29_13_12_0_pointTab pk2_29_13_12_0_pointRun]; decide +kernel
theorem pk2_29_13_12_0_valid : pk2_29_13_12_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_13_12_0 W80 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_13_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_13_12_0

section Prof_pk2_29_13_13_0
def pk2_29_13_13_0 : Profile := ⟨HS299, ML607, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_29_13_13_0_seedTab (i : ℕ) : Mass := ML563.getD i (fun _ => 0)
private theorem pk2_29_13_13_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_13_0.cutWeight 0) i k = pk2_29_13_13_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_13_0.cutWeight 0) pk2_29_13_13_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_13_0_seedLimit_eq : pk2_29_13_13_0.seedLimit = (58034645239426 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_13_0.cutWeight 0) pk2_29_13_13_0.history pk2_29_13_13_0_seedTab pk2_29_13_13_0_seedRun]; decide +kernel
private def pk2_29_13_13_0_pointTab (i : ℕ) : Mass := ML564.getD i (fun _ => 0)
private theorem pk2_29_13_13_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_13_0.cutWeight 2) i k = pk2_29_13_13_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_13_0.cutWeight 2) pk2_29_13_13_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_13_0_pointLimit_eq : pk2_29_13_13_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_13_0.cutWeight 2) (fun _ => pk2_29_13_13_0.initialMass) pk2_29_13_13_0_pointTab pk2_29_13_13_0_pointRun]; decide +kernel
theorem pk2_29_13_13_0_valid : pk2_29_13_13_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_13_13_0 W80 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_13_13_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_13_13_0

section Prof_pk2_29_13_5_0
def pk2_29_13_5_0 : Profile := ⟨HS300, ML608, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_29_13_5_0_seedTab (i : ℕ) : Mass := ML601.getD i (fun _ => 0)
private theorem pk2_29_13_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_5_0.cutWeight 0) i k = pk2_29_13_5_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_5_0.cutWeight 0) pk2_29_13_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_5_0_seedLimit_eq : pk2_29_13_5_0.seedLimit = (59707236953625 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_5_0.cutWeight 0) pk2_29_13_5_0.history pk2_29_13_5_0_seedTab pk2_29_13_5_0_seedRun]; decide +kernel
private def pk2_29_13_5_0_pointTab (i : ℕ) : Mass := ML602.getD i (fun _ => 0)
private theorem pk2_29_13_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_5_0.cutWeight 2) i k = pk2_29_13_5_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_5_0.cutWeight 2) pk2_29_13_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_5_0_pointLimit_eq : pk2_29_13_5_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_5_0.cutWeight 2) (fun _ => pk2_29_13_5_0.initialMass) pk2_29_13_5_0_pointTab pk2_29_13_5_0_pointRun]; decide +kernel
theorem pk2_29_13_5_0_valid : pk2_29_13_5_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_13_5_0 W81 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_13_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_13_5_0

section Prof_pk2_29_13_8_0
def pk2_29_13_8_0 : Profile := ⟨HS301, ML609, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_29_13_8_0_seedTab (i : ℕ) : Mass := ML604.getD i (fun _ => 0)
private theorem pk2_29_13_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_8_0.cutWeight 0) i k = pk2_29_13_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_8_0.cutWeight 0) pk2_29_13_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_8_0_seedLimit_eq : pk2_29_13_8_0.seedLimit = (64711967529872 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_8_0.cutWeight 0) pk2_29_13_8_0.history pk2_29_13_8_0_seedTab pk2_29_13_8_0_seedRun]; decide +kernel
private def pk2_29_13_8_0_pointTab (i : ℕ) : Mass := ML605.getD i (fun _ => 0)
private theorem pk2_29_13_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_8_0.cutWeight 2) i k = pk2_29_13_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_8_0.cutWeight 2) pk2_29_13_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_8_0_pointLimit_eq : pk2_29_13_8_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_8_0.cutWeight 2) (fun _ => pk2_29_13_8_0.initialMass) pk2_29_13_8_0_pointTab pk2_29_13_8_0_pointRun]; decide +kernel
theorem pk2_29_13_8_0_valid : pk2_29_13_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_13_8_0 W193 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_13_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_13_8_0

section Prof_pk2_29_16_0_0
def pk2_29_16_0_0 : Profile := ⟨HS302, ML610, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_29_16_0_0_seedTab (i : ℕ) : Mass := ML566.getD i (fun _ => 0)
private theorem pk2_29_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_0_0.cutWeight 0) i k = pk2_29_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_16_0_0.cutWeight 0) pk2_29_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_16_0_0_seedLimit_eq : pk2_29_16_0_0.seedLimit = (73153389927515 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_0_0.cutWeight 0) pk2_29_16_0_0.history pk2_29_16_0_0_seedTab pk2_29_16_0_0_seedRun]; decide +kernel
private def pk2_29_16_0_0_pointTab (i : ℕ) : Mass := ML567.getD i (fun _ => 0)
private theorem pk2_29_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_0_0.cutWeight 2) i k = pk2_29_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_16_0_0.cutWeight 2) pk2_29_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_16_0_0_pointLimit_eq : pk2_29_16_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_0_0.cutWeight 2) (fun _ => pk2_29_16_0_0.initialMass) pk2_29_16_0_0_pointTab pk2_29_16_0_0_pointRun]; decide +kernel
theorem pk2_29_16_0_0_valid : pk2_29_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_16_0_0 W183 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_16_0_0

section Prof_pk2_29_16_16_0
def pk2_29_16_16_0 : Profile := ⟨HS303, ML611, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_29_16_16_0_seedTab (i : ℕ) : Mass := ML612.getD i (fun _ => 0)
private theorem pk2_29_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_16_0.cutWeight 0) i k = pk2_29_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_16_16_0.cutWeight 0) pk2_29_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_16_16_0_seedLimit_eq : pk2_29_16_16_0.seedLimit = (73153389927515 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_16_0.cutWeight 0) pk2_29_16_16_0.history pk2_29_16_16_0_seedTab pk2_29_16_16_0_seedRun]; decide +kernel
private def pk2_29_16_16_0_pointTab (i : ℕ) : Mass := ML613.getD i (fun _ => 0)
private theorem pk2_29_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_16_0.cutWeight 2) i k = pk2_29_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_16_16_0.cutWeight 2) pk2_29_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_16_16_0_pointLimit_eq : pk2_29_16_16_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_16_0.cutWeight 2) (fun _ => pk2_29_16_16_0.initialMass) pk2_29_16_16_0_pointTab pk2_29_16_16_0_pointRun]; decide +kernel
theorem pk2_29_16_16_0_valid : pk2_29_16_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_16_16_0 W194 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_16_16_0

section Prof_pk2_29_17_0_0
def pk2_29_17_0_0 : Profile := ⟨HS304, ML614, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_29_17_0_0_seedTab (i : ℕ) : Mass := ML566.getD i (fun _ => 0)
private theorem pk2_29_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_0_0.cutWeight 0) i k = pk2_29_17_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_17_0_0.cutWeight 0) pk2_29_17_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_17_0_0_seedLimit_eq : pk2_29_17_0_0.seedLimit = (72726153507179 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_0_0.cutWeight 0) pk2_29_17_0_0.history pk2_29_17_0_0_seedTab pk2_29_17_0_0_seedRun]; decide +kernel
private def pk2_29_17_0_0_pointTab (i : ℕ) : Mass := ML567.getD i (fun _ => 0)
private theorem pk2_29_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_0_0.cutWeight 2) i k = pk2_29_17_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_17_0_0.cutWeight 2) pk2_29_17_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_17_0_0_pointLimit_eq : pk2_29_17_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_0_0.cutWeight 2) (fun _ => pk2_29_17_0_0.initialMass) pk2_29_17_0_0_pointTab pk2_29_17_0_0_pointRun]; decide +kernel
theorem pk2_29_17_0_0_valid : pk2_29_17_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_17_0_0 W183 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_17_0_0

section Prof_pk2_29_17_16_0
def pk2_29_17_16_0 : Profile := ⟨HS305, ML615, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_29_17_16_0_seedTab (i : ℕ) : Mass := ML612.getD i (fun _ => 0)
private theorem pk2_29_17_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_16_0.cutWeight 0) i k = pk2_29_17_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_17_16_0.cutWeight 0) pk2_29_17_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_17_16_0_seedLimit_eq : pk2_29_17_16_0.seedLimit = (72726153507179 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_16_0.cutWeight 0) pk2_29_17_16_0.history pk2_29_17_16_0_seedTab pk2_29_17_16_0_seedRun]; decide +kernel
private def pk2_29_17_16_0_pointTab (i : ℕ) : Mass := ML613.getD i (fun _ => 0)
private theorem pk2_29_17_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_16_0.cutWeight 2) i k = pk2_29_17_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_17_16_0.cutWeight 2) pk2_29_17_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_17_16_0_pointLimit_eq : pk2_29_17_16_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_16_0.cutWeight 2) (fun _ => pk2_29_17_16_0.initialMass) pk2_29_17_16_0_pointTab pk2_29_17_16_0_pointRun]; decide +kernel
theorem pk2_29_17_16_0_valid : pk2_29_17_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_17_16_0 W194 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_17_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_17_16_0

section Prof_pk2_29_17_1_0
def pk2_29_17_1_0 : Profile := ⟨HS306, ML616, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_29_17_1_0_seedTab (i : ℕ) : Mass := ML566.getD i (fun _ => 0)
private theorem pk2_29_17_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_1_0.cutWeight 0) i k = pk2_29_17_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_17_1_0.cutWeight 0) pk2_29_17_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_17_1_0_seedLimit_eq : pk2_29_17_1_0.seedLimit = (72556039788899 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_1_0.cutWeight 0) pk2_29_17_1_0.history pk2_29_17_1_0_seedTab pk2_29_17_1_0_seedRun]; decide +kernel
private def pk2_29_17_1_0_pointTab (i : ℕ) : Mass := ML567.getD i (fun _ => 0)
private theorem pk2_29_17_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_1_0.cutWeight 2) i k = pk2_29_17_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_17_1_0.cutWeight 2) pk2_29_17_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_17_1_0_pointLimit_eq : pk2_29_17_1_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_1_0.cutWeight 2) (fun _ => pk2_29_17_1_0.initialMass) pk2_29_17_1_0_pointTab pk2_29_17_1_0_pointRun]; decide +kernel
theorem pk2_29_17_1_0_valid : pk2_29_17_1_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_17_1_0 W183 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_17_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_17_1_0

section Prof_pk2_29_1_0_0
def pk2_29_1_0_0 : Profile := ⟨HS307, ML617, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_29_1_0_0_seedTab (i : ℕ) : Mass := ML557.getD i (fun _ => 0)
private theorem pk2_29_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_0_0.cutWeight 0) i k = pk2_29_1_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_1_0_0.cutWeight 0) pk2_29_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_1_0_0_seedLimit_eq : pk2_29_1_0_0.seedLimit = (72779257645651 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_0_0.cutWeight 0) pk2_29_1_0_0.history pk2_29_1_0_0_seedTab pk2_29_1_0_0_seedRun]; decide +kernel
private def pk2_29_1_0_0_pointTab (i : ℕ) : Mass := ML558.getD i (fun _ => 0)
private theorem pk2_29_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_0_0.cutWeight 2) i k = pk2_29_1_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_1_0_0.cutWeight 2) pk2_29_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_1_0_0_pointLimit_eq : pk2_29_1_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_0_0.cutWeight 2) (fun _ => pk2_29_1_0_0.initialMass) pk2_29_1_0_0_pointTab pk2_29_1_0_0_pointRun]; decide +kernel
theorem pk2_29_1_0_0_valid : pk2_29_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_1_0_0 W181 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_1_0_0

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

namespace pk2_21_20_20_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166028648799,0,0,511370068],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112529034165,18312363418,0,192317659],
![0,0,0,0],
![0,0,0,0],
![2358571557545,121248275343,9062505479,394445561],
![0,0,94600393,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1439844634903,376090727627,82917860420,339269212],
![4975917666356,0,0,1068699257],
![39529346870543,0,0,0],
![0,695669835201,36843609258,0],
![16137207159945,186697967642,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1038089660963,116166553342,19052146062,525407811]
  | some i => match i.val with
    | 1 => ![440573480004,126153992518,17721881555,407732388]
    | 3 => ![440573480004,126153992518,17721881555,407732388]
    | 4 => ![440573480004,126153992518,17721881555,407732240]
    | 5 => ![973087204962,92339210966,17691867416,561149459]
    | 7 => ![1040460629859,93079125282,19554063479,524100758]
    | 9 => ![917969373917,92339210966,17716115449,597924739]
    | 10 => ![1065086355020,95671334748,19728368401,510562553]
    | 12 => ![849808484323,94645664244,21177058504,648210777]
    | 13 => ![1234324776236,92339210966,17691867416,554681011]
    | 15 => ![995723898065,92339210966,17691867416,554681011]
    | 16 => ![937591704566,92339210966,17691867416,584805831]
    | 17 => ![1076814983356,93910452978,17691867416,554681011]
    | 18 => ![1044333559139,93167687902,20882959201,521970970]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126122942821,17716553611,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179727, 129410489, 148042798, 162860960],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 2568674, 4278642, 2098179, 2098179, 2098179, 2098179, 4278642, 4278642, 4278642, 4278642, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨66736,126122942821,17716553611,135946601,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 148042798, 162860960],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 2568674, 4278642, 2098179, 2098179, 2098179, 2098179, 4278642, 4278642, 4278642, 4278642, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨66736,126122942821,17716553611,135946601,2862858,100334165,3946129,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336739, 133179726, 129410489, 148042798, 162860960],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 2568674, 4278642, 2098179, 2098179, 2098179, 2098179, 4278642, 4278642, 4278642, 4278642, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨53888,92316274869,16891577625,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 167985210, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76042796, 133179726, 129410489, 149149538, 162860960],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3379230, 3379230, 2271062, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5266635, 2923607, 3006364, 2584673, 2356380]⟩,
⟨49888,93056011649,14537052863,0,0,0,0,[111204868, 111204868, 111204868, 111204868, 111204868, 111204868, 111204868, 86539968, 123232025, 123232025, 171271246, 103252615, 193947479, 193947479, 193947479, 193947479, 103252615, 103252615, 103252615, 103252615, 77091777, 133694984, 131606359, 149352997, 163945346],[3541200, 3541200, 3541200, 3541200, 3541200, 3541200, 3541200, 4600143, 3177651, 3177651, 2220077, 3822781, 1946245, 1946245, 1946245, 1946245, 3822781, 3822781, 3822781, 3822781, 5194087, 2912295, 2958152, 2581285, 2338325]⟩,
⟨53272,92316274869,17710831899,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 165296916, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 75184628, 133179726, 129410489, 148983089, 162860960],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 2315822, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5325987, 2923607, 3006364, 2587444, 2356380]⟩,
⟨58946,95647599134,19722588372,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 172472330, 103782462, 194942732, 194942732, 194942732, 194942732, 103782462, 103782462, 103782462, 103782462, 77475191, 135500133, 131780058, 149427364, 164006895],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 2205573, 3800387, 1934227, 1934227, 1934227, 1934227, 3800387, 3800387, 3800387, 3800387, 5167569, 2872661, 2954338, 2580047, 2337300]⟩,
⟨51784,94622174731,14773192841,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 161972462, 100166280, 202924354, 204911031, 204911031, 202924354, 100166280, 100166280, 100166280, 100166280, 74123383, 134785882, 133519809, 148777251, 163468830],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 2371173, 3953225, 1837843, 1821486, 1821486, 1837843, 3953225, 3953225, 3953225, 3953225, 5406039, 2888343, 2916141, 2590872, 2346259]⟩,
⟨46746,92316274869,12628979700,0,0,0,0,[107746534, 107746534, 107746534, 107746534, 107746534, 107746534, 107746534, 101090861, 119508248, 119508248, 180726701, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 80110183, 133179726, 129410489, 149938443, 162860960],[3661424, 3661424, 3661424, 3661424, 3661424, 3661424, 3661424, 3914147, 3281893, 3281893, 2105896, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 4985331, 2923607, 3006364, 2571538, 2356380]⟩,
⟨49416,92316274869,14508414291,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 118450550, 118450550, 169089281, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 76395242, 133179726, 129410489, 149217898, 162860960],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3311502, 3311502, 2252680, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5242259, 2923607, 3006364, 2583535, 2356380]⟩,
⟨48940,92316274869,15000174719,0,0,0,0,[100210199, 100210199, 100210199, 100210199, 100210199, 100210199, 100210199, 78818937, 112237357, 112237357, 166253970, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75490143, 133179726, 129410489, 149042346, 162860960],[3951368, 3951368, 3951368, 3951368, 3951368, 3951368, 3951368, 5074635, 3505308, 3505308, 2299887, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5304857, 2923607, 3006364, 2586458, 2356380]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 119508248, 119508248, 173044389, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 77657806, 133179726, 129410489, 149462783, 162860960],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3281893, 3281893, 2198665, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5154939, 2923607, 3006364, 2579458, 2356380]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 171460142, 106033609, 202924354, 202924354, 202924354, 202924354, 106033609, 106033609, 106033609, 106033609, 77152077, 133756657, 133173077, 149364693, 163955026],[3526811, 3526811, 3526811, 3526811, 3526811, 3526811, 3526811, 4582858, 3166063, 3166063, 2217796, 3720971, 1837843, 1837843, 1837843, 1837843, 3720971, 3720971, 3720971, 3720971, 5189916, 2910940, 2923753, 2581091, 2338164]⟩,
⟨57995,116137900055,19046487375,0,0,0,0,[110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 86362010, 122978615, 122978615, 171155606, 101350268, 190374152, 190374152, 190374152, 190374152, 101350268, 101350268, 101350268, 101350268, 77054862, 134797742, 130982712, 149345837, 163939420],[3550010, 3550010, 3550010, 3550010, 3550010, 3550010, 3550010, 4610725, 3184745, 3184745, 2221473, 3903183, 1989396, 1989396, 1989396, 1989396, 3903183, 3903183, 3903183, 3903183, 5196640, 2888083, 2971845, 2581405, 2338424]⟩]
private theorem success : checkAll pk2_21_20_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_20_0 lg mn ≤ 105778073359206365 := by decide +kernel
theorem cert : Cert pk2_21_20_20_0 ![5000000000000,1490000000000,0,0] 105778073359206365 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_20_0 105778073359206365 ≤ 108224936756995625 := by decide +kernel
end pk2_21_20_20_0_v

namespace pk2_21_21_17_0_v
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
![1347164212362,193034597017,80109103476,1527199039],
![4975917666356,186508278714,0,0],
![0,0,0,0],
![39529346870543,882367802841,14608814327,0],
![16137207159945,0,22234794933,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1281519813267,106286510445,18836491163,560066727]
  | some i => match i.val with
    | 1 => ![440573157249,121082151245,18866505302,406453803]
    | 3 => ![415824991449,121082151245,18866505302,430989624]
    | 4 => ![415824991449,121082151245,18866505302,430989624]
    | 5 => ![1429690480114,106286510445,18836491163,499165210]
    | 7 => ![1449139955968,106286510445,18836491163,492612270]
    | 9 => ![1330170159628,106286510445,18836491163,539711695]
    | 10 => ![1564668551098,106286510445,18836491163,458212962]
    | 12 => ![1401768093603,106286510445,21483026111,509755375]
    | 13 => ![1850920727897,106286510445,18836491163,458212962]
    | 15 => ![1485833518911,106286510445,18836491163,480249528]
    | 16 => ![1651897637316,108116103781,19886586825,428949534]
    | 17 => ![1604993389297,107028750909,19321936242,441344332]
    | 18 => ![1736811684771,109914493087,22760351907,406507706]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 155837848, 96372540, 200339273, 200339273, 200339273, 200339273, 96372540, 96372540, 96372540, 96372540, 70722064, 133179726, 129410489, 148117535, 162860960],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 2473314, 4113567, 1869060, 1869060, 1869060, 1869060, 4113567, 4113567, 4113567, 4113567, 5676750, 2923607, 3006364, 2601856, 2356380]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336739, 133179726, 129410489, 148042798, 162860960],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 2493411, 4145116, 1869060, 1869060, 1869060, 1869060, 4145116, 4145116, 4145116, 4145116, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 148042798, 162860960],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 2493411, 4145116, 1869060, 1869060, 1869060, 1869060, 4145116, 4145116, 4145116, 4145116, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 170456466, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 78533092, 133179726, 129410489, 149632553, 162860960],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3676658, 3372718, 3372718, 2229916, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5094404, 2923607, 3006364, 2576631, 2356380]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 170456466, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 78835914, 133179726, 129410489, 149691288, 162860960],[3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3625909, 3328442, 3328442, 2229916, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5073461, 2923607, 3006364, 2575653, 2356380]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 175452703, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 76983593, 133179726, 129410489, 149332014, 162860960],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 2169583, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5201569, 2923607, 3006364, 2581635, 2356380]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 110767627, 127240336, 127240336, 186890028, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80634660, 133179726, 129410489, 150040170, 162860960],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3556400, 3065443, 3065443, 2031469, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 4951294, 2923607, 3006364, 2569844, 2356380]⟩,
⟨51784,106260227800,12176495281,0,0,0,0,[113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 105212537, 113993085, 113993085, 178944779, 110662224, 218219330, 218219330, 218219330, 218219330, 110662224, 110662224, 110662224, 110662224, 78098347, 133179726, 132531065, 149548230, 164106931],[3444273, 3444273, 3444273, 3444273, 3444273, 3444273, 3444273, 3749514, 3444273, 3444273, 2127414, 3560065, 1711913, 1711913, 1711913, 1711913, 3560065, 3560065, 3560065, 3560065, 5124471, 2923607, 2937849, 2578035, 2335635]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 110767627, 127240336, 127240336, 200339273, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 85091513, 133179726, 129410489, 150904616, 162860960],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3556400, 3065443, 3065443, 1869060, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 4686274, 2923607, 3006364, 2555451, 2356380]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 110767627, 120829392, 120829392, 183044962, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79407223, 133179726, 129410489, 149802098, 162860960],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3556400, 3244909, 3244909, 2077901, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5033948, 2923607, 3006364, 2573808, 2356380]⟩,
⟨48940,108089382139,11719194637,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 191144490, 110431857, 207432812, 207432812, 202924354, 207432812, 110431857, 110431857, 110431857, 110431857, 81992786, 134453809, 130648512, 150303591, 164027453],[2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 3156529, 2898267, 2898267, 1980094, 3568073, 1800723, 1800723, 1837843, 1800723, 3568073, 3568073, 3568073, 3568073, 4870535, 2895634, 2979182, 2565458, 2336958]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 117621765, 130519585, 130519585, 188856808, 108401227, 202924354, 203618521, 203618521, 203618521, 108401227, 108401227, 108401227, 108401227, 81262503, 133696604, 129982811, 150161946, 163400214],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3334703, 2982013, 2982013, 2007719, 3638664, 1837843, 1832128, 1832128, 1832128, 3638664, 3638664, 3638664, 3638664, 4913961, 2912259, 2993798, 2567817, 2347402]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 195286040, 120767914, 226847837, 226847837, 226847837, 226847837, 120767914, 120767914, 120767914, 120767914, 83314867, 135706161, 134036984, 150560020, 164944339],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 1930081, 3246630, 1640871, 1640871, 1640871, 1640871, 3246630, 3246630, 3246630, 3246630, 4791919, 2868137, 2904786, 2561189, 2321692]⟩,
⟨45067,106260227800,11520359996,0,0,0,0,[104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 96187069, 104214393, 104214393, 170456466, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 76226123, 133179726, 129410489, 149185096, 162860960],[3784213, 3784213, 3784213, 3784213, 3784213, 3784213, 3784213, 4121406, 3784213, 3784213, 2229916, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5253956, 2923607, 3006364, 2584081, 2356380]⟩]
private theorem success : checkAll pk2_21_21_17_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_17_0 lg mn ≤ 108927332532099563 := by decide +kernel
theorem cert : Cert pk2_21_21_17_0 ![5000000000000,1490000000000,0,0] 108927332532099563 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_17_0 108927332532099563 ≤ 111273764190030989 := by decide +kernel
end pk2_21_21_17_0_v

namespace pk2_21_21_21_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166028648799,0,0,511370068],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,637331068],
![112529034166,15411819789,0,0],
![0,0,0,0],
![0,0,0,0],
![2358571557545,122577576960,9679256271,0],
![0,0,89321636,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1439844634903,185147380155,0,1267623546],
![4975917666356,190943347472,82917860420,0],
![39529346870543,0,0,140344923],
![0,882367802841,36843609258,0],
![16137207159945,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036282520718,93910452978,17080395382,526398269]
  | some i => match i.val with
    | 1 => ![440573480003,128863432287,17110409519,407732388]
    | 3 => ![440573480003,128863432287,17110409519,407732388]
    | 4 => ![440573480003,128863432287,17110409519,407732388]
    | 5 => ![973087204961,93910452978,17080395382,561149459]
    | 7 => ![1014590022402,93910452978,19232293660,538326971]
    | 9 => ![917969373916,95239754594,17104643415,597924739]
    | 10 => ![1065086355019,99442754131,18893720690,510559060]
    | 12 => ![849808484322,97546207873,20535142749,648210777]
    | 13 => ![1235055932150,93910452978,17080395382,504113161]
    | 15 => ![995723898064,93910452978,17080395382,548701448]
    | 16 => ![966603825584,93921492850,17080395382,565409477]
    | 17 => ![1076814983355,93910452978,17105172986,504113161]
    | 18 => ![1025337801250,93910452978,20271487167,532416653]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 148042798, 162860960],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 2568674, 4278642, 2098179, 2098179, 2098179, 2098179, 4278642, 4278642, 4278642, 4278642, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨66736,128831732481,17105228294,135946601,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 148042798, 162860960],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 2568674, 4278642, 2098179, 2098179, 2098179, 2098179, 4278642, 4278642, 4278642, 4278642, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨66736,128831732481,17105228294,135946601,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 148042798, 162860960],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 2568674, 4278642, 2098179, 2098179, 2098179, 2098179, 4278642, 4278642, 4278642, 4278642, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 167985210, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76042796, 133179726, 129410489, 149149538, 162860960],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3397523, 3397523, 2271062, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5266635, 2923607, 3006364, 2584673, 2356380]⟩,
⟨49888,93887139874,14356990481,0,0,0,0,[108439813, 108439813, 108439813, 108439813, 108439813, 108439813, 108439813, 84598202, 120466971, 120466971, 170009449, 104294460, 195904458, 195904458, 195904458, 195904458, 104294460, 104294460, 104294460, 104294460, 76688981, 133179726, 131947907, 149274871, 163880685],[3637323, 3637323, 3637323, 3637323, 3637323, 3637323, 3637323, 4715608, 3255055, 3255055, 2237359, 3781430, 1922614, 1922614, 1922614, 1922614, 3781430, 3781430, 3781430, 3781430, 5221944, 2923607, 2950653, 2582586, 2339402]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 165296916, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75184628, 133179726, 129410489, 148983089, 162860960],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 2315822, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5325987, 2923607, 3006364, 2587444, 2356380]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 172472330, 102979864, 193435150, 193435150, 193435150, 193435150, 102979864, 102979864, 102979864, 102979864, 77475191, 135347533, 131516943, 149427364, 164006895],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 2205573, 3834309, 1952432, 1952432, 1952432, 1952432, 3834309, 3834309, 3834309, 3834309, 5167569, 2876011, 2960115, 2580047, 2337300]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 161972462, 100166280, 204705382, 204705382, 204705382, 204705382, 100166280, 100166280, 100166280, 100166280, 74123383, 135711574, 133483917, 148777251, 163468830],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 2371173, 3953225, 1823179, 1823179, 1823179, 1823179, 3953225, 3953225, 3953225, 3953225, 5406039, 2868019, 2916929, 2590872, 2346259]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 101145736, 115377671, 115377671, 180762359, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 80121566, 133179726, 129410489, 149940651, 162860960],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3911828, 3397523, 3397523, 2105465, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 4984544, 2923607, 3006364, 2571501, 2356380]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 169089281, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76395242, 133179726, 129410489, 149217898, 162860960],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3397523, 3397523, 2252680, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5242259, 2923607, 3006364, 2583535, 2356380]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 167668988, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75941850, 133179726, 129410489, 149129959, 162860960],[3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 4929779, 3398629, 3398629, 2276327, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5273616, 2923607, 3006364, 2584999, 2356380]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 173044389, 96554422, 181365739, 181365739, 181365739, 181365739, 96554423, 96554422, 96554422, 96554422, 77657806, 133179726, 129410489, 149462783, 162860960],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3397523, 3397523, 2198665, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5154939, 2923607, 3006364, 2579458, 2356380]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 170533660, 105460658, 202924354, 202924354, 202924354, 202924354, 105460658, 105460658, 105460658, 105460658, 76856322, 133179726, 133173077, 149307328, 163907548],[3597389, 3597389, 3597389, 3597389, 3597389, 3597389, 3597389, 4667638, 3222898, 3222898, 2228984, 3740889, 1837843, 1837843, 1837843, 1837843, 3740889, 3740889, 3740889, 3740889, 5210371, 2923607, 2923753, 2582046, 2338955]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 171067474, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 77026728, 133179726, 129410489, 149340380, 162860960],[3556724, 3556724, 3556724, 3556724, 3556724, 3556724, 3556724, 4618790, 3397523, 3397523, 2222538, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5198585, 2923607, 3006364, 2581496, 2356380]⟩]
private theorem success : checkAll pk2_21_21_21_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_21_0 lg mn ≤ 102459306045781200 := by decide +kernel
theorem cert : Cert pk2_21_21_21_0 ![5000000000000,1490000000000,0,0] 102459306045781200 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_21_0 102459306045781200 ≤ 104805737703712626 := by decide +kernel
end pk2_21_21_21_0_v

namespace pk2_21_21_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166028648800,0,0,511370068],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112529034166,15411819789,0,192317659],
![0,0,0,0],
![0,0,0,0],
![2358571557545,122577576960,8536722474,445013411],
![0,0,1231855432,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1439844634903,376090727627,82917860420,1407968468],
![4975917666356,0,0,0],
![41617322543063,0,0,0],
![0,679454492285,19011235450,0],
![16794677047302,202913310557,24009626318,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960515148455,102989229388,17104314037,569480010]
  | some i => match i.val with
    | 1 => ![440573468957,128863432287,17110409519,407732240]
    | 3 => ![440573468957,128863432287,17110409519,407732388]
    | 4 => ![440573468957,128863432287,17110409519,407732388]
    | 5 => ![973087188980,93910452978,17080395357,561149459]
    | 7 => ![1018438534781,94432493454,19132879141,536210655]
    | 9 => ![917969357935,95239754594,17104643415,597924739]
    | 10 => ![1065086339039,99442754131,18893720690,510559060]
    | 12 => ![849808473277,97546207873,20535158887,648210777]
    | 13 => ![1235055916169,93910452978,17080395357,504113161]
    | 15 => ![995723882083,93910452978,17080395357,548701448]
    | 16 => ![966603809603,93921492850,17080395357,565409477]
    | 17 => ![1076814967374,93910452978,17105172986,504113161]
    | 18 => ![1025337790205,93910452978,21048163403,532416653]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336739, 133179726, 129410489, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500917, 5210047, 5210047, 2568674, 4278642, 2098179, 2098179, 2098179, 2098179, 4278642, 4278642, 4278642, 4278642, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 2568674, 4278642, 2098179, 2098179, 2098179, 2098179, 4278642, 4278642, 4278642, 4278642, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 2568674, 4278642, 2098179, 2098179, 2098179, 2098179, 4278642, 4278642, 4278642, 4278642, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 167985210, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76042796, 133179726, 129410489, 155454965, 169722927],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3397523, 3397523, 2271062, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5266635, 2923607, 3006364, 2479689, 2242129]⟩,
⟨49888,94409055090,14243918521,0,0,0,0,[108851148, 108851148, 108851148, 108851148, 108851148, 108851148, 108851148, 84887062, 120878305, 120878305, 170197156, 103936882, 195232791, 195232791, 195232791, 195232791, 103936882, 103936882, 103936882, 103936882, 76748902, 133543262, 131830682, 155591920, 170752271],[3623024, 3623024, 3623024, 3623024, 3623024, 3623024, 3623024, 4698431, 3243540, 3243540, 2234234, 3793860, 1930724, 1930724, 1930724, 1930724, 3793860, 3793860, 3793860, 3793860, 5217800, 2915626, 2953227, 2477408, 2226344]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 165296916, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75184628, 133179726, 129410489, 155288516, 169722927],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 2315822, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5325987, 2923607, 3006364, 2482460, 2242129]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 172472330, 102979864, 193435150, 193435150, 193435150, 193435150, 102979864, 102979864, 102979864, 102979864, 77475191, 135347533, 131516943, 155732791, 170868862],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 2205573, 3834309, 1952432, 1952432, 1952432, 1952432, 3834309, 3834309, 3834309, 3834309, 5167569, 2876011, 2960115, 2475063, 2224936]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 161972462, 100166280, 204705382, 204705382, 202924354, 204705382, 100166280, 100166280, 100166280, 100166280, 74123383, 135711574, 133483917, 155082678, 170330797],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 2371173, 3953225, 1823179, 1823179, 1837843, 1823179, 3953225, 3953225, 3953225, 3953225, 5406039, 2868019, 2916929, 2485887, 2232008]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 101145736, 115377671, 115377671, 173044389, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 80121566, 133179726, 129410489, 156246078, 169722927],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3911828, 3397523, 3397523, 2198665, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 4984544, 2923607, 3006364, 2466517, 2242129]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 169089281, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76395242, 133179726, 129410489, 155523325, 169722927],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3397523, 3397523, 2252680, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5242259, 2923607, 3006364, 2478550, 2242129]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 167668988, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 75941850, 133179727, 129410489, 155435386, 169722927],[3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 4929779, 3398629, 3398629, 2276327, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5273616, 2923607, 3006364, 2480015, 2242129]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 173044389, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 77657806, 133179726, 129410489, 155768210, 169722927],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3397523, 3397523, 2198665, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5154939, 2923607, 3006364, 2474473, 2242129]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 170533660, 105460658, 170456466, 208170795, 208170795, 208170795, 105460658, 105460658, 105460658, 105460658, 76856322, 133179726, 134088730, 155612755, 170769515],[3597389, 3597389, 3597389, 3597389, 3597389, 3597389, 3597389, 4667638, 3222898, 3222898, 2228984, 3740889, 2229916, 1794647, 1794647, 1794647, 3740889, 3740889, 3740889, 3740889, 5210371, 2923607, 2903650, 2477061, 2226136]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660273, 102660274, 102660274, 102660274, 102660274, 102660274, 102660274, 80539507, 114687431, 114687431, 167372030, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75847054, 133179726, 129410489, 155416999, 169722927],[3847816, 3847816, 3847816, 3847816, 3847816, 3847816, 3847816, 4956953, 3420135, 3420135, 2281271, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5280173, 2923607, 3006364, 2480321, 2242129]⟩]
private theorem success : checkAll pk2_21_21_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_4_0 lg mn ≤ 105303801652762991 := by decide +kernel
theorem cert : Cert pk2_21_21_4_0 ![5000000000000,1490000000000,0,0] 105303801652762991 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_4_0 105303801652762991 ≤ 107678834319710887 := by decide +kernel
end pk2_21_21_4_0_v

namespace pk2_21_5_0_0_v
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
![2267123062666,33733025781,8830273034,502075379],
![0,88144027193,1990966035,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1347164212362,190485338372,83393996397,355439360],
![6702797411715,224605412769,0,959309184],
![41627048231650,0,0,140344923],
![0,846819927431,44873306738,0],
![17341332898281,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394656706502,103737251800,18836490613,512730741]
  | some i => match i.val with
    | 1 => ![440573275634,121082151245,18866505302,406453803]
    | 3 => ![415824746646,121082151245,18866505302,430989624]
    | 4 => ![415824746646,121082151245,18866505302,430989624]
    | 5 => ![1429690267359,104146371613,18836490613,499165210]
    | 7 => ![1449139743213,104190400524,18836490613,498229626]
    | 9 => ![1330169946873,103834964826,18836490613,539711695]
    | 10 => ![1564668669483,106286510445,18836490613,458212962]
    | 12 => ![1446596261064,104414422482,20940913083,493469248]
    | 13 => ![1589603139260,103933758200,18836490613,503683106]
    | 15 => ![1485833637295,105036546413,18836490613,480249528]
    | 16 => ![1651897424561,108055570230,19886586275,428949949]
    | 17 => ![1604993507682,107028750909,19321935691,441344235]
    | 18 => ![1736811514853,109914493087,24997996053,406508383]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 155837848, 96372540, 200339273, 200339273, 200339273, 200339273, 96372540, 96372540, 96372540, 96372540, 70722064, 137165291, 133283254, 159667295, 175429710],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 2473314, 4113567, 1869060, 1869060, 1869060, 1869060, 4113567, 4113567, 4113567, 4113567, 5676750, 2836101, 2921334, 2409554, 2169861]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626069, 200339273, 200339273, 200339273, 200339273, 95626069, 95626069, 95626069, 95626069, 70336739, 137165290, 133283254, 159592557, 175429710],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 2493411, 4145116, 1869060, 1869060, 1869060, 1869060, 4145116, 4145116, 4145116, 4145116, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626069, 95626069, 95626069, 95626069, 70336738, 137165291, 133283254, 159592557, 175429710],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 2493411, 4145116, 1869060, 1869060, 1869060, 1869060, 4145116, 4145116, 4145116, 4145116, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 170456466, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 78533092, 137165291, 133283254, 161182312, 175429710],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3676658, 3372718, 3372718, 2229916, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5094404, 2836101, 2921334, 2384329, 2169861]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 181255279, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 78835914, 137165290, 133283254, 161241047, 175429710],[3366396, 3366396, 3366396, 3366396, 3366396, 3366396, 3366396, 3625909, 3328442, 3328442, 2099513, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5073461, 2836101, 2921334, 2383351, 2169861]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 175452703, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 76983593, 137165291, 133283254, 160881773, 175429710],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 2169583, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5201569, 2836101, 2921334, 2389333, 2169861]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 186890028, 106655440, 200339273, 200339273, 200339273, 170456466, 106655440, 106655440, 106655440, 106655440, 80634660, 137165290, 133283254, 161589930, 175429710],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3339808, 3065443, 3065443, 2031469, 3699354, 1869060, 1869060, 1869060, 2229916, 3699354, 3699354, 3699354, 3699354, 4951294, 2836101, 2921334, 2377542, 2169861]⟩,
⟨51784,104388589030,12594097761,0,0,0,0,[117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 108577229, 117638579, 117638579, 181131222, 112014354, 214557080, 214557080, 214557080, 214557080, 112014354, 112014354, 112014354, 112014354, 78796312, 137727202, 135764664, 161233366, 176787725],[3334232, 3334232, 3334232, 3334232, 3334232, 3334232, 3334232, 3632546, 3334232, 3334232, 2101011, 3513060, 1742066, 1742066, 1742066, 1742066, 3513060, 3513060, 3513060, 3513060, 5076199, 2823764, 2866853, 2383479, 2153462]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240336, 127240336, 170456466, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 81022884, 137165291, 133283254, 161665229, 175429710],[3403244, 3403244, 3403244, 3403244, 3403244, 3403244, 3403244, 3704069, 3065443, 3065443, 2229916, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 4928209, 2836101, 2921334, 2376289, 2169861]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 170456466, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79407223, 137165291, 133283254, 161351858, 175429710],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3530167, 3244909, 3244909, 2229916, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5033948, 2836101, 2921334, 2381506, 2169861]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 191144490, 110431857, 207432812, 207432812, 207432812, 207432812, 110431857, 110431857, 110431857, 110431857, 81992786, 138439373, 134521277, 161853350, 176596203],[2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 3156529, 2898267, 2898267, 1980094, 3568073, 1800723, 1800723, 1800723, 1800723, 3568073, 3568073, 3568073, 3568073, 4870535, 2808128, 2894153, 2373157, 2155774]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519584, 130519584, 130519584, 130519584, 130519584, 130519585, 120466049, 130519585, 130519585, 188856808, 108401227, 203618521, 203618521, 203618521, 203618521, 108401227, 108401227, 108401227, 108401227, 81262503, 137754282, 133855576, 161711706, 175968964],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3255081, 2982013, 2982013, 2007719, 3638664, 1832128, 1832128, 1832128, 1832128, 3638664, 3638664, 3638664, 3638664, 4913961, 2823169, 2908769, 2375515, 2163349]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 170456466, 120767914, 241963226, 241963226, 241963226, 241963226, 120767914, 120767914, 120767914, 120767914, 83314867, 142291121, 140547812, 162109780, 177513089],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 2229916, 3246630, 1516419, 1516419, 1516419, 1516419, 3246630, 3246630, 3246630, 3246630, 4791919, 2723559, 2761835, 2368887, 2144702]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 170456466, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 77987628, 137165290, 133283254, 161076515, 175429710],[3464376, 3464376, 3464376, 3464376, 3464376, 3464376, 3464376, 3793860, 3464376, 3464376, 2229916, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5132129, 2836101, 2921334, 2386091, 2169861]⟩]
private theorem success : checkAll pk2_21_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_5_0_0 lg mn ≤ 113247934437051357 := by decide +kernel
theorem cert : Cert pk2_21_5_0_0 ![5000000000000,1490000000000,0,0] 113247934437051357 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_5_0_0 113247934437051357 ≤ 115622967103999253 := by decide +kernel
end pk2_21_5_0_0_v

namespace pk2_21_5_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166028648799,0,0,511370068],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112529034166,15411819789,0,192317659],
![0,0,0,0],
![0,0,0,445013411],
![2358571557545,122577576960,8536722474,0],
![0,0,1231855432,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1439844634903,411638603038,86202753341,1335862896],
![6702797411715,0,0,0],
![41627048231650,0,0,0],
![0,630735996284,20048709706,0],
![17341332898281,216083931149,24824597032,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960515282821,102989229388,17104314037,569480010]
  | some i => match i.val with
    | 1 => ![440573235201,128863432287,17110409519,407732388]
    | 3 => ![440573235201,128863432287,17110409519,407732388]
    | 4 => ![440573235201,128863432287,17110409519,407732388]
    | 5 => ![973086992207,93910452978,17080394831,561149459]
    | 7 => ![1018438701120,94432493454,19132892826,536210655]
    | 9 => ![917969161162,95239754594,17104643415,597924739]
    | 10 => ![1065086293856,99442754131,18893720690,510559060]
    | 12 => ![849808239520,97546207873,20535172572,648210777]
    | 13 => ![1235056050535,93910452978,17080394831,504112952]
    | 15 => ![995723685310,93910452978,17080394831,548701448]
    | 16 => ![966603612830,93921492850,17080394831,565409477]
    | 17 => ![1076815101740,93910452978,17105172986,504112952]
    | 18 => ![1025337956544,93910452978,20271516990,532416653]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 137165290, 133283254, 159592557, 175429710],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 2568674, 4278642, 2098179, 2098179, 2098179, 2098179, 4278642, 4278642, 4278642, 4278642, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,128831732481,17105228294,135946601,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 137165290, 133283254, 159592557, 175429710],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 2568674, 4278642, 2098179, 2098179, 2098179, 2098179, 4278642, 4278642, 4278642, 4278642, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,128831732481,17105228294,135946601,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 137165290, 133283254, 159592557, 175429710],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 2568674, 4278642, 2098179, 2098179, 2098179, 2098179, 4278642, 4278642, 4278642, 4278642, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 167985210, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76042796, 137165290, 133283254, 160699297, 175429710],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3397523, 3397523, 2271062, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5266635, 2836101, 2921334, 2392371, 2169861]⟩,
⟨49888,94409055090,14243918521,0,0,0,0,[108851148, 108851148, 108851148, 108851148, 108851148, 108851148, 108851148, 84887062, 120878305, 120878305, 170197156, 103936882, 195232791, 195232791, 195232791, 195232791, 103936882, 103936882, 103936882, 103936882, 76748902, 137598476, 135703447, 160836253, 176459055],[3623024, 3623024, 3623024, 3623024, 3623024, 3623024, 3623024, 4698431, 3243540, 3243540, 2234234, 3793860, 1930724, 1930724, 1930724, 1930724, 3793860, 3793860, 3793860, 3793860, 5217800, 2826590, 2868197, 2390091, 2157431]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 165296916, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75184628, 137165291, 133283254, 160532848, 175429710],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 2315822, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5325987, 2836101, 2921334, 2395143, 2169861]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 172472330, 102979864, 193435150, 193435150, 193435150, 193435150, 102979864, 102979864, 102979864, 102979864, 77475191, 139333097, 135389708, 160977123, 176575646],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 2205573, 3834309, 1952432, 1952432, 1952432, 1952432, 3834309, 3834309, 3834309, 3834309, 5167569, 2788505, 2875085, 2387746, 2156023]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 161972462, 100166280, 204705382, 204705382, 202924354, 204705382, 100166280, 100166280, 100166280, 100166280, 74123383, 140138415, 137356682, 160327010, 176037580],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 2371173, 3953225, 1823179, 1823179, 1837843, 1823179, 3953225, 3953225, 3953225, 3953225, 5406039, 2770824, 2831899, 2398570, 2162520]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 101145736, 115377671, 115377671, 173044389, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 80121566, 137165290, 133283254, 161490411, 175429710],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3911828, 3397523, 3397523, 2198665, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 4984544, 2836101, 2921334, 2379199, 2169861]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 169089281, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76395242, 137165290, 133283254, 160767657, 175429710],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3397523, 3397523, 2252680, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5242259, 2836101, 2921334, 2391233, 2169861]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 167668988, 96554422, 170456466, 170456466, 170456466, 181365739, 96554422, 96554422, 96554422, 96554422, 75941850, 137165290, 133283254, 160679718, 175429710],[3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 4929779, 3398629, 3398629, 2276327, 4105880, 2229916, 2229916, 2229916, 2098179, 4105880, 4105880, 4105880, 4105880, 5273616, 2836101, 2921334, 2392697, 2169861]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 173044389, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 77657806, 137165291, 133283254, 161012543, 175429710],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3397523, 3397523, 2198665, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5154939, 2836101, 2921334, 2387156, 2169861]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 170533660, 105460658, 202924354, 202924354, 202924354, 202924354, 105460658, 105460658, 105460658, 105460658, 76856322, 137165290, 137045842, 160857088, 176476299],[3597389, 3597389, 3597389, 3597389, 3597389, 3597389, 3597389, 4667638, 3222898, 3222898, 2228984, 3740889, 1837843, 1837843, 1837843, 1837843, 3740889, 3740889, 3740889, 3740889, 5210371, 2836101, 2838724, 2389744, 2157222]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274, 102660274, 102660274, 102660273, 102660273, 102660274, 102660274, 80539507, 114687431, 114687431, 167372030, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75847054, 137165290, 133283254, 160661332, 175429710],[3847816, 3847816, 3847816, 3847816, 3847816, 3847816, 3847816, 4956953, 3420135, 3420135, 2281271, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5280173, 2836101, 2921334, 2393003, 2169861]⟩]
private theorem success : checkAll pk2_21_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_5_4_0 lg mn ≤ 107379763677546506 := by decide +kernel
theorem cert : Cert pk2_21_5_4_0 ![5000000000000,1490000000000,0,0] 107379763677546506 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_5_4_0 107379763677546506 ≤ 109754796344494402 := by decide +kernel
end pk2_21_5_4_0_v

namespace pk2_24_16_0_0_v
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
![922915339631,79424495980,3993941180,0],
![0,0,4910839324,573622959],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755083141503,390193323862,75391670600,1667623657],
![4479647004648,0,0,0],
![42327724823549,0,0,0],
![0,692485418013,25660924413,0],
![16794677047302,201646239218,25573832890,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2742114787563,127697172816,22531321815,392984112]
  | some i => match i.val with
    | 1 => ![440573468958,128083167946,17286501208,406453886]
    | 3 => ![440573468958,128083167946,17286501208,406453886]
    | 4 => ![440573468958,128083167946,17286501208,406453886]
    | 5 => ![2524228525858,126608903121,20895249188,449846254]
    | 7 => ![2563940836075,126640362699,21067312361,443866151]
    | 9 => ![2301261008043,126608903121,20895249188,451651582]
    | 10 => ![2762059573163,127962010495,22695202369,387288471]
    | 12 => ![2706189367531,132062963249,27003071978,379926744]
    | 13 => ![2703821015534,126608903121,20895249188,449846254]
    | 15 => ![2681686688299,126894775203,22034800439,410240933]
    | 16 => ![3260247109483,140670223135,26788684375,311256471]
    | 17 => ![2892118499186,129689007839,23763863314,354500047]
    | 18 => ![3532561649291,140303926173,33263469617,284242949]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 154348225, 169722927],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,128051655358,17281277731,135946601,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 154348225, 169722927],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,128051655358,17281277731,135946601,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 154348225, 169722927],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨53888,126577744272,9291206872,0,0,0,0,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 168129387, 107168382, 191334453, 191334453, 191334453, 170456466, 107168382, 107168382, 107168382, 107168382, 80996982, 123213799, 124016971, 157062524, 171969416],[2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2268662, 3681522, 1977800, 1977800, 1977800, 2229916, 3681522, 3681522, 3681522, 3681522, 4929749, 3178161, 3155677, 2452923, 2211646]⟩,
⟨49888,126609196301,7267817889,0,0,0,0,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 169291694, 107787165, 193538701, 170456466, 193538701, 170456466, 107787165, 107787165, 107787165, 107787165, 81615292, 123245079, 124219827, 157182450, 172068673],[2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2249309, 3660011, 1951182, 2229916, 1951182, 2229916, 3660011, 3660011, 3660011, 3660011, 4892982, 3177285, 3149999, 2450926, 2210448]⟩,
⟨53272,126577744272,10488071932,0,0,0,0,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 157254466, 107168383, 178958585, 170456466, 170456466, 170456466, 107168382, 107168383, 107168383, 107168383, 77525448, 123213798, 124016971, 156389189, 171412131],[3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 2449727, 3681522, 2127247, 2229916, 2229916, 2229916, 3681522, 3681522, 3681522, 3681522, 5164093, 3178161, 3155677, 2464134, 2218376]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 179729250, 113641480, 202924354, 204535319, 204535319, 204535319, 113641480, 113641480, 113641480, 113641480, 84699935, 124559219, 126139048, 157780744, 172563851],[2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2117941, 3456495, 1837843, 1824580, 1824580, 1824580, 3456495, 3456495, 3456495, 3456495, 4709558, 3140498, 3096273, 2440965, 2204468]⟩,
⟨51784,132030495739,6426599530,0,0,0,0,[150207608, 150207608, 150207608, 150207608, 150207608, 150207608, 150207608, 150207608, 150207608, 150207608, 177004260, 129133696, 201434229, 170456466, 170456466, 201434229, 129133696, 129133696, 129133696, 129133696, 83830053, 128636875, 131217864, 157612023, 172424209],[2567056, 2567056, 2567056, 2567056, 2567056, 2567056, 2567056, 2567056, 2567056, 2567056, 2150847, 3012441, 1855838, 2229916, 2229916, 1855838, 3012441, 3012441, 3012441, 3012441, 4761285, 3026349, 2966682, 2443774, 2206154]⟩,
⟨46746,126577744272,5242541377,0,0,0,0,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 168129387, 107168382, 201302772, 201302772, 201302772, 201302772, 107168382, 107168382, 107168382, 107168382, 83793178, 123213798, 124016971, 157604871, 172418289],[2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2268662, 3681522, 1857425, 1857425, 1857425, 1857425, 3681522, 3681522, 3681522, 3681522, 4763477, 3178161, 3155677, 2443893, 2206226]⟩,
⟨49416,126863547761,7066962792,0,0,0,0,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 175809188, 111266502, 200074213, 200074213, 200074213, 200074213, 111266502, 111266502, 111266502, 111266502, 83448558, 123498047, 125360459, 157538028, 172362967],[2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2165278, 3539058, 1872261, 1872261, 1872261, 1872261, 3539058, 3539058, 3539058, 3539058, 4783970, 3170204, 3118068, 2445006, 2206894]⟩,
⟨48940,140635690379,4949203965,0,0,0,0,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 204027618, 128362692, 232187326, 232187326, 232187326, 170456466, 128362692, 128362692, 128362692, 128362692, 92456553, 134779623, 130965106, 159285208, 173809021],[2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 1828760, 3034025, 1596908, 1596908, 1596908, 2229916, 3034025, 3034025, 3034025, 3034025, 4297531, 2888480, 2972231, 2415916, 2189432]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 186072685, 117484662, 211754269, 170456466, 211754269, 211754269, 117484662, 117484662, 117484662, 117484662, 86724910, 126276406, 127398959, 158173506, 172888920],[2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2041339, 3338541, 1765143, 2229916, 1765143, 1765143, 3338541, 3338541, 3338541, 3338541, 4589146, 3092427, 3061003, 2434425, 2200542]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 217309356, 151647709, 247302197, 247302197, 247302197, 247302197, 151647709, 151647709, 151647709, 151647709, 96696400, 134524543, 138598637, 160107564, 174489644],[1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1719405, 2543079, 1472461, 1472461, 1472461, 1472461, 2543079, 2543079, 2543079, 2543079, 4099879, 2894081, 2804631, 2402224, 2181213]⟩,
⟨65075,127665752845,21991140892,0,0,0,0,[152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201662, 152201661, 152201661, 152201661, 170456466, 113052122, 203428282, 203428282, 203428282, 203428282, 113052122, 113052122, 113052122, 113052122, 84389402, 124295886, 125945839, 157720513, 172514001],[2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2229916, 3476984, 1833694, 1833694, 1833694, 1833694, 3476984, 3476984, 3476984, 3476984, 4728024, 3147869, 3101681, 2441968, 2205070]⟩]
private theorem success : checkAll pk2_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_16_0_0 lg mn ≤ 125967691093851504 := by decide +kernel
theorem cert : Cert pk2_24_16_0_0 ![5000000000000,1490000000000,0,0] 125967691093851504 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_16_0_0 125967691093851504 ≤ 128497544304688554 := by decide +kernel
end pk2_24_16_0_0_v

namespace pk2_24_24_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1184843775501,0,0,249619962],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,18028840196,5654944117,691309362],
![0,20689607394,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250932570971,322519809267,62276572536,511819879],
![3491344688469,94735867063,0,1460284392],
![0,0,0,76415367],
![43743093049890,908097669792,42802109630,0],
![16794677047302,0,24797582123,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2742114787564,127697172816,22531321208,402878057]
  | some i => match i.val with
    | 1 => ![440573468959,128083167946,17286501208,406454543]
    | 3 => ![440573468959,128083167946,17286501208,406454543]
    | 4 => ![440573468959,128083167946,17286501208,406454543]
    | 5 => ![2524228525859,126286586484,20895249429,462745100]
    | 7 => ![2563940836076,126457901348,21067311754,455472153]
    | 9 => ![2301261008044,126286586484,20895249429,462745100]
    | 10 => ![2762059573164,127962010495,22695202610,391641312]
    | 12 => ![2701963553580,132239437741,27054180728,380504823]
    | 13 => ![3399378446083,126286586484,20895581418,462745100]
    | 15 => ![2681686688300,127421183727,22034799832,414593699]
    | 16 => ![3260247109484,135442670620,26788684376,311256471]
    | 17 => ![2892118499187,129689007839,23763863555,354499328]
    | 18 => ![3532561649292,140303926173,30200032311,284242949]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2862858,100334165,3946129,[90219103, 90219102, 90219103, 90219103, 90219103, 90219103, 90219103, 90219103, 90219103, 90219103, 79277319, 82394001, 90219103, 90219103, 90219103, 90219103, 82394001, 82394001, 82394001, 82394001, 60353501, 103358206, 100432974, 154348225, 169722927],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 5042933, 4846678, 4410519, 4410519, 4410519, 4410519, 4846678, 4846678, 4846678, 4846678, 6687748, 3818318, 3941953, 2498116, 2242129]⟩,
⟨66736,128051655358,17281277731,135946600,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394001, 90219102, 90219102, 90219102, 90219102, 82394001, 82394001, 82394001, 82394001, 60353500, 103358206, 100432974, 154348225, 169722927],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 5042933, 4846678, 4410519, 4410519, 4410519, 4410519, 4846678, 4846678, 4846678, 4846678, 6687748, 3818318, 3941953, 2498116, 2242129]⟩,
⟨66736,128051655358,17281277731,135946600,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 103358206, 100432974, 154348225, 169722927],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 5042933, 4846678, 4410519, 4410519, 4410519, 4410519, 4846678, 4846678, 4846678, 4846678, 6687748, 3818318, 3941953, 2498116, 2242129]⟩,
⟨53888,126255504972,9362690618,0,0,0,0,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 123115537, 95481128, 140107832, 140107832, 140107832, 140107832, 95481128, 95481128, 95481128, 95481128, 74347704, 103936882, 104723330, 157062524, 171969416],[2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 3180912, 4151242, 2771495, 2771495, 2771495, 2771495, 4151242, 4151242, 4151242, 4151242, 5388186, 3793860, 3766521, 2452923, 2211646]⟩,
⟨49888,126426778730,7307338316,0,0,0,0,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 125052454, 96099911, 142312080, 142312080, 142312080, 142312080, 96099911, 96099911, 96099911, 96099911, 74966014, 104264280, 104926185, 157182450, 172068673],[2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 3126690, 4125090, 2723099, 2723099, 2723099, 2723099, 4125090, 4125090, 4125090, 4125090, 5341106, 3782479, 3759469, 2450926, 2210448]⟩,
⟨53272,126255504972,10556004136,0,0,0,0,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 112240616, 95481128, 127731964, 127731964, 127731964, 127731964, 95481128, 95481128, 95481128, 95481128, 70876170, 103936882, 104723330, 156389189, 171412131],[3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3505194, 4151242, 3051681, 3051681, 3051681, 3051681, 4151242, 4151242, 4151242, 4151242, 5664485, 3793860, 3766521, 2464134, 2218376]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 134715400, 101532693, 153308698, 153308698, 153308698, 153308698, 101532693, 101532693, 101532693, 101532693, 78050657, 107138773, 106845407, 157780744, 172563851],[2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2889890, 3895473, 2515424, 2515424, 2515424, 2515424, 3895473, 3895473, 3895473, 3895473, 5127770, 3682552, 3692750, 2440965, 2204468]⟩,
⟨51784,132206927888,6387233759,0,0,0,0,[149973054, 149973054, 149973054, 149973054, 149973054, 149973054, 149973054, 149973054, 149973054, 149973054, 131784303, 112880760, 149973054, 149973054, 149973054, 149973054, 112880760, 112880760, 112880760, 112880760, 77114981, 115246158, 111984474, 157599261, 172413647],[2570962, 2570962, 2570962, 2570962, 2570962, 2570962, 2570962, 2570962, 2570962, 2570962, 2954245, 3482941, 2570962, 2570962, 2570962, 2570962, 3482941, 3482941, 3482941, 3482941, 5192482, 3401205, 3514099, 2443986, 2206282]⟩,
⟨46746,126255504972,5312013025,0,0,0,0,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 165799705, 95481128, 179349687, 179349687, 179349687, 179349687, 95481128, 95481128, 95481128, 95481128, 87973507, 103936882, 104723330, 159705368, 173765395],[2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2307450, 4151242, 2122524, 2122524, 2122524, 2122524, 4151242, 4151242, 4151242, 4151242, 4523918, 3793860, 3766521, 2408920, 2189958]⟩,
⟨49416,127389829977,6953602076,0,0,0,0,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 130795338, 99579248, 148847592, 148847592, 148847592, 148847592, 99579248, 99579248, 99579248, 99579248, 76799280, 106105203, 106066817, 157538028, 172362967],[2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2975959, 3978035, 2589700, 2589700, 2589700, 2589700, 3978035, 3978035, 3978035, 3978035, 5214316, 3718482, 3719816, 2445006, 2206894]⟩,
⟨48940,135409392175,6036331569,0,0,0,0,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 159013768, 116675438, 180960705, 180960705, 180960705, 180960705, 116675438, 116675438, 116675438, 116675438, 85807275, 114924031, 111671464, 159285208, 173809021],[2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2420435, 3361194, 2103070, 2103070, 2103070, 2103070, 3361194, 3361194, 3361194, 3361194, 4643712, 3411910, 3524980, 2415916, 2189432]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 141058835, 105797408, 160527648, 160527648, 160527648, 160527648, 105797408, 105797408, 105797408, 105797408, 80075632, 110439226, 108105318, 158173506, 172888920],[2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2750615, 3729182, 2395229, 2395229, 2395229, 2395229, 3729182, 3729182, 3729182, 3729182, 4987721, 3567817, 3648951, 2434425, 2200542]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 172295506, 128943529, 170456466, 196075576, 170456466, 196075576, 128943529, 128943529, 128943529, 128943529, 90047122, 119063023, 115693315, 160107564, 174489644],[1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 2207708, 3017765, 2229916, 1920547, 2229916, 1920547, 3017765, 3017765, 3017765, 3017765, 4419204, 3294357, 3388687, 2402224, 2181213]⟩,
⟨65075,127665752845,21991140892,0,0,0,0,[152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201662, 152201662, 152201662, 152201661, 133742625, 100576110, 152201661, 152201661, 152201661, 152201661, 100576110, 100576110, 100576110, 100576110, 77740124, 106632644, 106652197, 157720513, 172514001],[2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2911249, 3935903, 2533856, 2533856, 2533856, 2533856, 3935903, 3935903, 3935903, 3935903, 5149246, 3700146, 3699467, 2441968, 2205070]⟩]
private theorem success : checkAll pk2_24_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_24_8_0 lg mn ≤ 121843130252688408 := by decide +kernel
theorem cert : Cert pk2_24_24_8_0 ![5000000000000,1490000000000,0,0] 121843130252688408 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_24_8_0 121843130252688408 ≤ 124372983463525458 := by decide +kernel
end pk2_24_24_8_0_v

namespace pk2_24_8_0_0_v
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
![360444920457,14504176448,7403083406,621464800],
![0,46592090722,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151093324621,439852328713,73790820289,460461421],
![5634206682069,0,0,1246151675],
![43076230816130,0,0,0],
![0,862537603212,33862089765,0],
![17341332898281,0,25612552837,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2742114953902,127697172816,22531270196,400479627]
  | some i => match i.val with
    | 1 => ![440573235201,128083167946,17286501208,410253805]
    | 3 => ![440573235201,128083167946,17286501208,410253805]
    | 4 => ![440573235201,128083167946,17286501208,410253805]
    | 5 => ![2524228673742,126872181101,20895263337,458719457]
    | 7 => ![2563941002414,126900648621,21067325662,451448846]
    | 9 => ![2301260875696,126872181101,21137249016,458719457]
    | 10 => ![2762059739502,127962010495,22695155769,391641346]
    | 12 => ![2689107435150,132776320190,27209668639,382263189]
    | 13 => ![3399378580449,126872181101,20895581792,458719457]
    | 15 => ![2681686854638,127384707387,22034753426,414590824]
    | 16 => ![3260247275822,135442670620,26788695054,311256471]
    | 17 => ![2892118546126,129689007839,23763876615,354499362]
    | 18 => ![3532561544450,140303926173,31739918550,284242949]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,128051655358,17281277731,135946601,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449475, 116068829, 159592557, 175429710],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,128051655358,17281277731,135946601,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨53888,126840959080,9232816787,0,0,0,0,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140695712, 101767890, 160114408, 160114408, 160114408, 160114408, 101767890, 101767890, 101767890, 101767890, 78405250, 120644477, 120359185, 162306856, 177676200],[2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2758588, 3885533, 2402110, 2402110, 2402110, 2402110, 3885533, 3885533, 3885533, 3885533, 5103246, 3250086, 3258072, 2365606, 2142733]⟩,
⟨49888,126869419770,7211440959,0,0,0,0,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142632629, 102386673, 162318656, 162318656, 162318656, 162318656, 102386673, 102386673, 102386673, 102386673, 79023560, 120684497, 120562040, 162426783, 177775457],[2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2716061, 3859380, 2365409, 2365409, 2365409, 2365409, 3859380, 3859380, 3859380, 3859380, 5060483, 3248966, 3252394, 2363609, 2141534]⟩,
⟨53272,126840959080,10432582854,0,0,0,0,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 129820791, 101767890, 147738540, 147738540, 147738540, 147738540, 101767890, 101767890, 101767890, 101767890, 74933716, 120644477, 120644477, 161633522, 177118914],[3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 2997356, 3885533, 2608166, 2608166, 2608166, 2608166, 3885533, 3885533, 3885533, 3885533, 5343340, 3250086, 3250086, 2376817, 2149462]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 152295576, 108240988, 173315274, 173315274, 173315274, 173315274, 108240988, 108240988, 108240988, 108240988, 82108203, 122176577, 122176577, 163025077, 178270635],[2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2532292, 3644235, 2195394, 2195394, 2195394, 2195394, 3644235, 3644235, 3644235, 3644235, 4863672, 3207197, 3207197, 2353648, 2135554]⟩,
⟨51784,132743681516,6267472590,0,0,0,0,[149259477, 149259477, 149259477, 149259477, 149259477, 149259477, 149259477, 149259477, 149259477, 149259477, 148737444, 124476130, 169266052, 169266052, 169266052, 169266052, 124476130, 124476130, 124476130, 124476130, 80972363, 128944614, 127803631, 162804770, 178088298],[2582843, 2582843, 2582843, 2582843, 2582843, 2582843, 2582843, 2582843, 2582843, 2582843, 2591534, 3142824, 2249736, 2249736, 2249736, 2249736, 3142824, 3142824, 3142824, 3142824, 4931213, 3017734, 3049675, 2357316, 2137756]⟩,
⟨46746,126840959080,5185794834,0,0,0,0,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 183379880, 101767890, 191158605, 170456466, 191158605, 191158605, 101767890, 101767890, 101767890, 101767890, 92031053, 120644477, 120359185, 164949701, 179472179],[2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2073857, 3885533, 1979923, 2229916, 1979923, 1979923, 3885533, 3885533, 3885533, 3885533, 4319018, 3250086, 3258072, 2321603, 2121045]⟩,
⟨49416,127353362389,6961457161,0,0,0,0,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148375513, 105866010, 168854168, 168854168, 168854168, 168854168, 105866010, 105866010, 105866010, 105866010, 80856826, 121364995, 121364995, 162782361, 178069751],[2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2597560, 3726797, 2256594, 2256594, 2256594, 2256594, 3726797, 3726797, 3726797, 3726797, 4938084, 3229916, 3229916, 2357689, 2137980]⟩,
⟨48940,135409392175,6036331569,0,0,0,0,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 176593944, 122962200, 200967281, 200967281, 200967281, 200967281, 122962200, 122962200, 122962200, 122962200, 89864821, 131015299, 127307319, 164529541, 179515805],[2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2155802, 3185204, 1861476, 1861476, 1861476, 1861476, 3185204, 3185204, 3185204, 3185204, 4428409, 2971129, 3063568, 2328598, 2120518]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648, 160527649, 160527649, 160527649, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 158639011, 112084170, 180534224, 170456466, 180534224, 180534224, 112084170, 112084170, 112084170, 112084170, 84133178, 124604419, 123741172, 163417838, 178595704],[2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2426675, 3510633, 2108220, 2229916, 2108220, 2108220, 3510633, 3510633, 3510633, 3510633, 4743260, 3139233, 3163398, 2347108, 2131629]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 189875681, 140768083, 216082152, 216082152, 216082152, 216082152, 140768083, 140768083, 140768083, 140768083, 94104668, 135268442, 133144625, 165351897, 180196427],[1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1995415, 2756999, 1729509, 1729509, 1729509, 1729509, 2756999, 2756999, 2756999, 2756999, 4214304, 2877748, 2924378, 2314906, 2112299]⟩,
⟨65075,127665752845,21991140892,0,0,0,0,[152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 151322800, 107326459, 170456466, 172208237, 172208237, 172208237, 107326459, 107326459, 107326459, 107326459, 81797670, 121804264, 121804264, 162964846, 178220785],[2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2548489, 3676027, 2229916, 2208762, 2208762, 2208762, 3676027, 3676027, 3676027, 3676027, 4882138, 3217619, 3217619, 2354650, 2136156]⟩]
private theorem success : checkAll pk2_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_8_0_0 lg mn ≤ 126108356073057936 := by decide +kernel
theorem cert : Cert pk2_24_8_0_0 ![5000000000000,1490000000000,0,0] 126108356073057936 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_8_0_0 126108356073057936 ≤ 128638209283894986 := by decide +kernel
end pk2_24_8_0_0_v

namespace pk2_24_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1184843775500,0,0,247340026],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,18028840196,5654944117,693589298],
![0,20806312094,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250932570971,322403104568,73870587022,511819879],
![4904546064762,138527920159,0,1169361616],
![552824407200,0,0,0],
![43513672700343,864422321397,35530462319,0],
![17341332898281,0,25612552837,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2742114953902,127697172816,22531270344,395645197]
  | some i => match i.val with
    | 1 => ![440573235202,128083167946,17286501208,406457130]
    | 3 => ![440573235202,128083167946,17286501208,406457130]
    | 4 => ![440573235202,128083167946,17286501208,406457130]
    | 5 => ![2524228673742,126169881784,20895197177,460462549]
    | 7 => ![2563941002414,126341196647,21067260930,453192217]
    | 9 => ![2301260875696,126169881784,20895197177,460462549]
    | 10 => ![2762059739502,127962010495,22695216008,384408573]
    | 12 => ![2786879694862,128693246267,23372067998,368890400]
    | 13 => ![3399378580449,126169881784,20895581793,460462549]
    | 15 => ![2681686854638,127304479026,22034748847,412310847]
    | 16 => ![3260247275822,135442670620,26788695392,311256471]
    | 17 => ![2892118546126,129689007839,23763876953,354500069]
    | 18 => ![3532561544450,140303926173,30261040427,284242949]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 107343770, 114101881, 159592557, 175429710],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 5042933, 4846678, 4410519, 4410519, 4410519, 4410519, 4846678, 4846678, 4846678, 4846678, 6687748, 3675425, 3440490, 2410798, 2169861]⟩,
⟨66736,128051655358,17281277731,135946601,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 107343770, 114101881, 159592557, 175429710],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 5042933, 4846678, 4410519, 4410519, 4410519, 4410519, 4846678, 4846678, 4846678, 4846678, 6687748, 3675425, 3440490, 2410798, 2169861]⟩,
⟨66736,128051655358,17281277731,135946601,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219103, 90219102, 90219102, 90219102, 79277319, 82394001, 90219102, 90219102, 90219102, 90219102, 82394001, 82394001, 82394001, 82394001, 60353500, 107343770, 114101881, 159592557, 175429710],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 5042933, 4846678, 4410519, 4410519, 4410519, 4410519, 4846678, 4846678, 4846678, 4846678, 6687748, 3675425, 3440490, 2410798, 2169861]⟩,
⟨53888,126138828275,9388573517,0,0,0,0,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 123115537, 95481128, 140107832, 140107832, 140107832, 140107832, 95481128, 95481128, 95481128, 95481128, 74347704, 117994909, 117994909, 162306856, 177676200],[2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 3180912, 4151242, 2771495, 2771495, 2771495, 2771495, 4151242, 4151242, 4151242, 4151242, 5388186, 3324257, 3324257, 2365606, 2142733]⟩,
⟨49888,126310102032,7332616106,0,0,0,0,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 125052454, 96099911, 142312080, 142312080, 142312080, 142312080, 96099911, 96099911, 96099911, 96099911, 74966014, 118235746, 118235746, 162426783, 177775457],[2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 3126690, 4125090, 2723099, 2723099, 2723099, 2723099, 4125090, 4125090, 4125090, 4125090, 5341106, 3317515, 3317515, 2363609, 2141534]⟩,
⟨53272,126138828275,10580601090,0,0,0,0,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 112240616, 95481128, 127731964, 127731964, 127731964, 127731964, 95481128, 95481128, 95481128, 95481128, 70876170, 115605756, 117994909, 161633522, 177118914],[3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3505194, 4151242, 3051681, 3051681, 3051681, 3051681, 4151242, 4151242, 4151242, 4151242, 5664485, 3391138, 3324257, 2376817, 2149462]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 134715400, 101954226, 153308698, 153308698, 153308698, 153308698, 101954226, 101954226, 101954226, 101954226, 78050657, 120514313, 120514313, 163025077, 178270635],[2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2889890, 3877657, 2515424, 2515424, 2515424, 2515424, 3877657, 3877657, 3877657, 3877657, 5127770, 3253730, 3253730, 2353648, 2135554]⟩,
⟨51784,128661587295,7178274770,0,0,0,0,[154686337, 154686337, 154686337, 154686337, 154686337, 154686337, 154686337, 154686337, 154686337, 154686337, 135925959, 104388362, 154686337, 154686337, 154686337, 154686337, 104388362, 104388362, 104388362, 104388362, 78437096, 121542296, 121312296, 163100030, 178332670],[2492486, 2492486, 2492486, 2492486, 2492486, 2492486, 2492486, 2492486, 2492486, 2492486, 2863312, 3778165, 2492486, 2492486, 2492486, 2492486, 3778165, 3778165, 3778165, 3778165, 5101043, 3224953, 3231391, 2352400, 2134805]⟩,
⟨46746,126138828275,5337167381,0,0,0,0,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 165799705, 95481128, 179349687, 179349687, 170456466, 179349687, 95481128, 95481128, 95481128, 95481129, 87973507, 117994909, 117994909, 164949701, 179472179],[2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2307450, 4151242, 2122524, 2122524, 2229916, 2122524, 4151242, 4151242, 4151242, 4151242, 4523918, 3324257, 3324257, 2321603, 2121045]⟩,
⟨49416,127273153279,6978734132,0,0,0,0,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 130795338, 99579248, 148847592, 148847592, 148847592, 148847592, 99579248, 99579248, 99579248, 99579248, 76799280, 119589944, 119589944, 162782361, 178069751],[2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2975959, 3978035, 2589700, 2589700, 2589700, 2589700, 3978035, 3978035, 3978035, 3978035, 5214316, 3279606, 3279606, 2357689, 2137980]⟩,
⟨48940,135409392175,6036331569,0,0,0,0,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 159013768, 116675438, 180960705, 180960705, 180960705, 180960705, 116675438, 116675438, 116675438, 116675438, 85807275, 127329070, 125340371, 164529541, 179515805],[2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2420435, 3361194, 2103070, 2103070, 2103070, 2103070, 3361194, 3361194, 3361194, 3361194, 4643712, 3062960, 3118631, 2328598, 2120518]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648, 160527648, 160527649, 160527649, 160527648, 160527649, 160527648, 160527648, 160527648, 160527648, 141058835, 105797408, 160527648, 160527648, 160527648, 160527648, 105797408, 105797408, 105797408, 105797408, 80075632, 122828810, 121774224, 163417838, 178595704],[2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2750615, 3729182, 2395229, 2395229, 2395229, 2395229, 3729182, 3729182, 3729182, 3729182, 4987721, 3188938, 3218460, 2347108, 2131629]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 172295506, 129162892, 170456466, 170456466, 196075576, 170456466, 129162892, 129162892, 129133696, 129162892, 90047122, 130658030, 129434135, 165351897, 180196427],[1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 2207708, 3011800, 2229916, 2229916, 1920547, 2229916, 3011800, 3011800, 3012441, 3011800, 4419204, 2978973, 3005845, 2314906, 2112299]⟩,
⟨65075,127665752845,21991140892,0,0,0,0,[152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201662, 152201662, 152201661, 133742625, 100997642, 152201661, 152201661, 152201661, 152201661, 100997642, 100997642, 100997642, 100997642, 77740124, 120142000, 120142000, 162964846, 178220785],[2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2911249, 3918087, 2533856, 2533856, 2533856, 2533856, 3918087, 3918087, 3918087, 3918087, 5149246, 3264152, 3264152, 2354650, 2136156]⟩]
private theorem success : checkAll pk2_24_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_8_8_0 lg mn ≤ 123779602284317415 := by decide +kernel
theorem cert : Cert pk2_24_8_8_0 ![5000000000000,1490000000000,0,0] 123779602284317415 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_8_8_0 123779602284317415 ≤ 126309455495154465 := by decide +kernel
end pk2_24_8_8_0_v

namespace pk2_25_16_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1184843775500,0,0,246306615],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![922915339631,80254598074,4103039040,573622959],
![0,0,4801741465,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755083141503,390193323862,0,442916920],
![4479647004648,0,75391670600,1224706738],
![40239749151029,0,0,0],
![0,707490769873,45057504792,0],
![16137207159945,186640887359,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2569532188719,125818660444,21113237471,442269492]
  | some i => match i.val with
    | 1 => ![440573480004,128083167946,17286501208,406454644]
    | 3 => ![440573480004,128083167946,17286501208,406454366]
    | 4 => ![440573480004,128083167946,17286501208,406454644]
    | 5 => ![2524228541839,125778801027,20895233050,449846254]
    | 7 => ![2563940847119,125810260603,21067296223,443866151]
    | 9 => ![2301261019087,125778801027,20895233050,451651582]
    | 10 => ![2762059584207,127962010495,22695186231,387288471]
    | 12 => ![2788785997007,128613630542,26004153697,368629561]
    | 13 => ![2620460008463,125778801027,20895233050,449846254]
    | 15 => ![2681686699343,126894775203,22034784301,410240933]
    | 16 => ![3260247120527,139840121040,26788684375,311256471]
    | 17 => ![2892118515167,129689007839,23763847176,354500047]
    | 18 => ![3532561660335,140303926173,33263453479,284242949]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002778, 123213799, 119726616, 148042798, 162860960],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,128051655358,17281277731,135946601,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,128051655358,17281277731,135946601,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 123213798, 119726616, 148042798, 162860960],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨53888,125747841354,9475307846,0,0,0,0,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 168129387, 107168382, 170456466, 191334453, 191334453, 191334453, 107168382, 107168382, 107168382, 107168382, 80996982, 123213798, 124016971, 150757097, 165107449],[2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2268662, 3681522, 2229916, 1977800, 1977800, 1977800, 3681522, 3681522, 3681522, 3681522, 4929749, 3178161, 3155677, 2557907, 2318976]⟩,
⟨49888,125779293382,7447614811,0,0,0,0,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 170028665, 107787165, 193538701, 193538701, 193538701, 193538701, 107787165, 107787165, 107787165, 107787165, 81615292, 123245079, 124219827, 150877023, 165206706],[2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2237039, 3660011, 1951182, 1951182, 1951182, 1951182, 3660011, 3660011, 3660011, 3660011, 4892982, 3177285, 3149999, 2555911, 2317324]⟩,
⟨53272,125747841354,10663026179,0,0,0,0,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 157254466, 107168382, 170456466, 178958585, 178958585, 178958585, 107168383, 107168383, 107168383, 107168383, 77525448, 123213798, 124016971, 150083762, 164550164],[3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 2449727, 3681522, 2229916, 2127247, 2127247, 2127247, 3681522, 3681522, 3681522, 3681522, 5164093, 3178161, 3155677, 2569118, 2328255]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 179729250, 113641480, 170456466, 204535319, 204535319, 204535319, 113641480, 113641480, 113641480, 113641480, 84699935, 125384606, 126139048, 151475317, 165701884],[2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2117941, 3456495, 2229916, 1824580, 1824580, 1824580, 3456495, 3456495, 3456495, 3456495, 4709558, 3117392, 3096273, 2545949, 2309079]⟩,
⟨51784,128581990674,7196034472,0,0,0,0,[154792156, 154792156, 154792156, 154792156, 154792156, 154792156, 154792156, 154792156, 154792156, 154792156, 181032793, 125541386, 206018776, 170456466, 170456466, 170456466, 125541386, 125541386, 125541386, 125541386, 85116057, 126032524, 130040196, 151556027, 165768684],[2490724, 2490724, 2490724, 2490724, 2490724, 2490724, 2490724, 2490724, 2490724, 2490724, 2102199, 3113003, 1812366, 2229916, 2229916, 2229916, 3113003, 3113003, 3113003, 3113003, 4684814, 3099255, 2992538, 2544605, 2307967]⟩,
⟨46746,125747841354,5421460344,0,0,0,0,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 168866358, 107168382, 196675807, 196675807, 196675807, 196675807, 107168382, 107168382, 107168382, 107168382, 82495276, 123213798, 124016971, 151047704, 165347970],[2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2256391, 3681522, 1913299, 1913299, 1913299, 1913299, 3681522, 3681522, 3681522, 3681522, 4840655, 3178161, 3155677, 2553069, 2314972]⟩,
⟨49416,126863547761,7066962792,0,0,0,0,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847593, 148847592, 148847592, 148847592, 175809188, 111266502, 200074213, 200074213, 170456466, 170456466, 111266502, 111266502, 111266502, 111266502, 83448558, 124323433, 125360459, 151232601, 165501000],[2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2165278, 3539058, 1872261, 1872261, 2229916, 2229916, 3539058, 3539058, 3539058, 3539058, 4783970, 3147098, 3118068, 2549990, 2312424]⟩,
⟨48940,139805787460,5121832915,0,0,0,0,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 170456466, 128362692, 170456466, 170456466, 170456466, 170456466, 128362692, 128362692, 128362692, 128362692, 92456553, 134779623, 130965106, 152979781, 166947054],[2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2229916, 3034025, 2229916, 2229916, 2229916, 2229916, 3034025, 3034025, 3034025, 3034025, 4297531, 2888480, 2972231, 2520900, 2288347]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648, 160527648, 160527648, 160527648, 160527648, 160527649, 160527648, 160527648, 160527648, 160527648, 186072685, 117484662, 211754269, 211754269, 211754269, 170456466, 117484662, 117484662, 117484662, 117484662, 86724910, 127101792, 127398959, 151868079, 166026953],[2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2041339, 3338541, 1765143, 1765143, 1765143, 2229916, 3338541, 3338541, 3338541, 3338541, 4589146, 3069322, 3061003, 2539410, 2303667]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 217309356, 151647709, 247302197, 247302197, 170456466, 170456466, 151647709, 151647709, 151647709, 151647709, 96696400, 135102605, 138598637, 153802137, 167627677],[1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1719405, 2543079, 1472461, 1472461, 2229916, 2229916, 2543079, 2543079, 2543079, 2543079, 4099879, 2881389, 2804631, 2507208, 2277015]⟩,
⟨57995,125787691207,17225129140,0,0,0,0,[142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 170339006, 107952382, 193849042, 170456466, 193849042, 193849042, 107952382, 107952382, 107952382, 107952382, 81702345, 123253431, 124273990, 150893908, 165220681],[2716285, 2716285, 2716285, 2716285, 2716285, 2716285, 2716285, 2716285, 2716285, 2716285, 2231872, 3654268, 1947434, 2229916, 1947434, 1947434, 3654268, 3654268, 3654268, 3654268, 4887806, 3177052, 3148482, 2555630, 2317091]⟩]
private theorem success : checkAll pk2_25_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_16_16_0 lg mn ≤ 122099908749875782 := by decide +kernel
theorem cert : Cert pk2_25_16_16_0 ![5000000000000,1490000000000,0,0] 122099908749875782 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_16_16_0 122099908749875782 ≤ 124546772147665042 := by decide +kernel
end pk2_25_16_16_0_v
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

namespace pk2_25_24_0_0_v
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
![360444920457,11825293537,7403083406,11080534],
![0,50360562758,0,610384268],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151093324622,400464109828,70505927367,1736019131],
![4093671169651,0,0,0],
![42880160894602,0,0,62528565],
![0,901925822097,32824615510,0],
![16794677047302,0,24797582123,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2569532177674,125818660444,21113253225,449507661]
  | some i => match i.val with
    | 1 => ![440573468957,128083167946,17286501208,406453886]
    | 3 => ![440573468957,128083167946,17286501208,406453886]
    | 4 => ![440573468957,128083167946,17286501208,406453886]
    | 5 => ![2524228525857,125782591974,20895249653,458719456]
    | 7 => ![2563940836074,125811059495,21067311978,451448845]
    | 9 => ![2301261008042,125782591974,26380325660,458719456]
    | 10 => ![2762059573162,127962010495,22695201986,391638362]
    | 12 => ![2731234977034,131017035881,26700178966,376501202]
    | 13 => ![3399378446081,125782591974,20895581418,458719456]
    | 15 => ![2681686688298,126894775203,22034800056,414593672]
    | 16 => ![3260247109482,137414494865,26788684376,311256471]
    | 17 => ![2892118499185,129689007839,23763862931,354499844]
    | 18 => ![3532561649290,140303926173,32345028525,284243022]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 115463911, 112196064, 154348225, 169722927],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4093070, 4488202, 3575240, 3575240, 3575240, 3575240, 4488202, 4488202, 4488202, 4488202, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,128051655358,17281277731,135946601,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 154348225, 169722927],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,128051655358,17281277731,135946601,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 154348225, 169722927],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,125751631392,9474467085,0,0,0,0,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140695712, 101767890, 160114408, 160114408, 160114408, 160114408, 101767891, 101767891, 101767891, 101767891, 78405250, 115463910, 116486420, 157062524, 171969416],[2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2758588, 3885533, 2402110, 2402110, 2402110, 2402110, 3885533, 3885533, 3885533, 3885533, 5103246, 3395109, 3366485, 2452923, 2211646]⟩,
⟨49888,125780092082,7447441774,0,0,0,0,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142632629, 102386673, 162318656, 162318656, 162318656, 162318656, 102386673, 102386673, 102386673, 102386673, 79023560, 115492216, 116689275, 157182450, 172068673],[2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2716061, 3859380, 2365409, 2365409, 2365409, 2365409, 3859380, 3859380, 3859380, 3859380, 5060483, 3394317, 3360807, 2450926, 2210448]⟩,
⟨53272,125751631392,10662227190,0,0,0,0,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 129820791, 101767890, 147738540, 147738540, 147738540, 147738540, 101767891, 101767891, 101767891, 101767891, 74933716, 115463911, 122953118, 156389189, 171412131],[3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 2997356, 3885533, 2608166, 2608166, 2608166, 2608166, 3885533, 3885533, 3885533, 3885533, 5343340, 3395109, 3185459, 2464134, 2218376]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 152295576, 108240988, 173315274, 173315274, 173315274, 170456466, 108240988, 108240988, 108240988, 108240988, 82108203, 117630948, 118608496, 157780744, 172563851],[2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2532292, 3644235, 2195394, 2195394, 2195394, 2229916, 3644235, 3644235, 3644235, 3644235, 4863672, 3334446, 3307080, 2440965, 2204468]⟩,
⟨51784,130984819334,6659912211,0,0,0,0,[151597762, 151597762, 151597762, 151597762, 151597762, 151597762, 151597762, 151597762, 151597762, 151597762, 150792142, 122643922, 171604337, 171604337, 171604337, 171604337, 122643922, 122643922, 122643922, 122643922, 81628271, 120668619, 123330213, 157687657, 172486808],[2543910, 2543910, 2543910, 2543910, 2543910, 2543910, 2543910, 2543910, 2543910, 2543910, 2557324, 3194114, 2216055, 2216055, 2216055, 2216055, 3194114, 3194114, 3194114, 3194114, 4892211, 3249410, 3174902, 2442515, 2205398]⟩,
⟨46746,125751631392,5420643249,0,0,0,0,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 170456466, 101767890, 191158605, 170456466, 191158605, 191158605, 101767890, 101767890, 101767890, 101767890, 92031053, 115463910, 116486420, 159705368, 173765395],[2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2229916, 3885533, 1979923, 2229916, 1979923, 1979923, 3885533, 3885533, 3885533, 3885533, 4319018, 3395109, 3366485, 2408920, 2189958]⟩,
⟨49416,126863547761,7066962792,0,0,0,0,[148847592, 148847592, 148847592, 148847592, 148847593, 148847593, 148847593, 148847592, 148847592, 148847592, 148375513, 105866010, 168854168, 168854168, 168854168, 168854168, 105866010, 105866010, 105866010, 105866010, 80856826, 116569776, 117829907, 157538028, 172362967],[2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2597560, 3726797, 2256594, 2256594, 2256594, 2256594, 3726797, 3726797, 3726797, 3726797, 4938084, 3364152, 3328876, 2445006, 2206894]⟩,
⟨48940,137380743296,5626268818,0,0,0,0,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 176593944, 122962200, 170456466, 200967281, 200967281, 200967281, 122962200, 122962200, 122962200, 122962200, 89864821, 127029735, 123434554, 159285208, 173809021],[2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2155802, 3185204, 2229916, 1861476, 1861476, 1861476, 3185204, 3185204, 3185204, 3185204, 4428409, 3071339, 3171981, 2415916, 2189432]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 158639011, 112084170, 180534224, 170456466, 180534224, 180534224, 112084170, 112084170, 112084170, 112084170, 84133178, 119348135, 119868407, 158173506, 172888920],[2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2426675, 3510633, 2108220, 2229916, 2108220, 2108220, 3510633, 3510633, 3510633, 3510633, 4743260, 3286375, 3271811, 2434425, 2200542]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 189875681, 142944264, 170456466, 216082152, 170456466, 216082152, 142944264, 142944264, 142944264, 142944264, 94104668, 129672307, 129985278, 160107564, 174489644],[1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1995415, 2709219, 2229916, 1729509, 2229916, 1729509, 2709219, 2709219, 2709219, 2709219, 4214304, 3000616, 2993744, 2402224, 2181213]⟩,
⟨57995,125787691207,17225129140,0,0,0,0,[142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142905332, 102551890, 162628997, 162628997, 162628997, 162628997, 102551890, 102551890, 102551890, 102551890, 79110613, 115499774, 116743438, 157199335, 172082648],[2716285, 2716285, 2716285, 2716285, 2716285, 2716285, 2716285, 2716285, 2716285, 2716285, 2710074, 3852397, 2360242, 2360242, 2360242, 2360242, 3852397, 3852397, 3852397, 3852397, 5054462, 3394105, 3359290, 2450645, 2210279]⟩]
private theorem success : checkAll pk2_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_0_0 lg mn ≤ 122226437783332709 := by decide +kernel
theorem cert : Cert pk2_25_24_0_0 ![5000000000000,1490000000000,0,0] 122226437783332709 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_0_0 122226437783332709 ≤ 124673301181121969 := by decide +kernel
end pk2_25_24_0_0_v

namespace pk2_25_24_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1184843775501,0,0,254572850],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,18028840196,857934313,85331443],
![0,21157533435,4797009806,601025031],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250932570971,322051883226,0,2053472525],
![3491344688469,95203793104,62276572536,0],
![41655117377370,0,0,0],
![0,908097669792,61422439242,0],
![16137207159945,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2569532188720,125818660444,21113237711,467695373]
  | some i => match i.val with
    | 1 => ![440573480004,128083167946,17286501208,406454528]
    | 3 => ![440573480004,128083167946,17286501208,406454528]
    | 4 => ![440573480004,128083167946,17286501208,406454528]
    | 5 => ![2524228541840,125818660444,20895233290,467695373]
    | 7 => ![2563940847120,125989975306,21067295615,460425041]
    | 9 => ![2301261019088,125818660444,20895233290,467695373]
    | 10 => ![2762059584208,127962010495,22695186471,391641312]
    | 12 => ![2706929156080,132032076365,26994130502,379825636]
    | 13 => ![3070999386156,125818660444,20895233290,467695373]
    | 15 => ![2681686699344,126953257686,22034783693,419543672]
    | 16 => ![3260247120528,135442670620,26788684375,311256471]
    | 17 => ![2892118515168,129689007839,23763866233,354499328]
    | 18 => ![3532561660336,140303926173,33263473184,284242949]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394001, 90219102, 90219102, 90219102, 90219102, 82394001, 82394001, 82394001, 82394001, 60353500, 103358207, 100432974, 148042798, 162860960],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 5042933, 4846678, 4410519, 4410519, 4410519, 4410519, 4846678, 4846678, 4846678, 4846678, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,128051655358,17281277731,135946601,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 103358207, 100432974, 148042798, 162860960],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 5042933, 4846678, 4410519, 4410519, 4410519, 4410519, 4846678, 4846678, 4846678, 4846678, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,128051655358,17281277731,135946601,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 103358206, 100432974, 148042798, 162860960],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 5042933, 4846678, 4410519, 4410519, 4410519, 4410519, 4846678, 4846678, 4846678, 4846678, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,125787691207,9466467780,0,0,0,0,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 123115537, 95481128, 140107832, 140107832, 140107832, 140107832, 95481128, 95481128, 95481128, 95481128, 74347704, 103936882, 104723330, 150757097, 165107449],[2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 3180912, 4151242, 2771495, 2771495, 2771495, 2771495, 4151242, 4151242, 4151242, 4151242, 5388186, 3793860, 3766521, 2557907, 2318976]⟩,
⟨49888,125958964964,7408689297,0,0,0,0,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 125052454, 96099911, 142312080, 142312080, 142312080, 142312080, 96099911, 96099911, 96099911, 96099911, 74966014, 104264280, 104926185, 150877023, 165206706],[2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 3126690, 4125090, 2723099, 2723099, 2723099, 2723099, 4125090, 4125090, 4125090, 4125090, 5341106, 3782479, 3759469, 2555911, 2317324]⟩,
⟨53272,125787691207,10654625316,0,0,0,0,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 112240616, 95481128, 127731964, 127731964, 127731964, 127731964, 95481128, 95481128, 95481128, 95481128, 70876170, 103936882, 104723330, 150083762, 164550164],[3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3505194, 4151242, 3051681, 3051681, 3051681, 3051681, 4151242, 4151242, 4151242, 4151242, 5664485, 3793860, 3766521, 2569118, 2328255]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 134715400, 101954226, 153308698, 153308698, 153308698, 153308698, 101954226, 101954226, 101954226, 101954226, 78050657, 108033023, 106845407, 151475317, 165701884],[2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2889890, 3877657, 2515424, 2515424, 2515424, 2515424, 3877657, 3877657, 3877657, 3877657, 5127770, 3651464, 3692750, 2545949, 2309079]⟩,
⟨51784,131999616266,6433489398,0,0,0,0,[150248660, 150248660, 150248660, 150248660, 150248660, 150248660, 150248660, 150248660, 150248660, 150248660, 132026484, 113525994, 150248660, 150248660, 150248660, 150248660, 113525994, 113525994, 113525994, 113525994, 77192291, 115173299, 111913677, 151308829, 165564091],[2566373, 2566373, 2566373, 2566373, 2566373, 2566373, 2566373, 2566373, 2566373, 2566373, 2948928, 3460510, 2566373, 2566373, 2566373, 2566373, 3460510, 3460510, 3460510, 3460510, 5187135, 3403244, 3516560, 2548721, 2311373]⟩,
⟨46746,125787691207,5412869105,0,0,0,0,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 146945236, 95481128, 170456466, 170456466, 170456466, 170456466, 95481128, 95481128, 95481128, 95481128, 82860748, 103936882, 104723330, 152408277, 166474048],[2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2621374, 4151242, 2229916, 2229916, 2229916, 2229916, 4151242, 4151242, 4151242, 4151242, 4818923, 3793860, 3766521, 2530416, 2296223]⟩,
⟨49416,126922016211,7054368740,0,0,0,0,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 130795338, 99579248, 148847592, 148847592, 148847592, 148847592, 99579248, 99579248, 99579248, 99579248, 76799280, 106105203, 106066817, 151232601, 165501000],[2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2975959, 3978035, 2589700, 2589700, 2589700, 2589700, 3978035, 3978035, 3978035, 3978035, 5214316, 3718482, 3719816, 2549990, 2312424]⟩,
⟨48940,135409392175,6036331569,0,0,0,0,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 159013768, 116675438, 180960705, 180960705, 180960705, 180960705, 116675438, 116675438, 116675438, 116675438, 85807275, 114924031, 111671464, 152979781, 166947054],[2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2420435, 3361194, 2103070, 2103070, 2103070, 2103070, 3361194, 3361194, 3361194, 3361194, 4643712, 3411910, 3524980, 2520900, 2288347]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 141058835, 105797408, 160527648, 160527648, 160527648, 160527648, 105797408, 105797408, 105797408, 105797408, 80075632, 111254016, 108105318, 151868079, 166026953],[2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2750615, 3729182, 2395229, 2395229, 2395229, 2395229, 3729182, 3729182, 3729182, 3729182, 4987721, 3539492, 3648951, 2539410, 2303667]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 170456466, 129728819, 196075576, 170456466, 196075576, 196075576, 129728819, 129728819, 129133696, 129728819, 90047122, 122779899, 119304996, 153802137, 167627677],[1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 2229916, 2999375, 1920547, 2229916, 1920547, 1920547, 2999375, 2999375, 3012441, 2999375, 4419204, 3190308, 3287583, 2507208, 2277015]⟩,
⟨57995,125787691207,17225129140,0,0,0,0,[142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 125325156, 95481128, 142622421, 142622421, 142622421, 142622421, 95481128, 95481128, 95481128, 95481128, 75053067, 103936882, 104980349, 150893908, 165220681],[2716285, 2716285, 2716285, 2716285, 2716285, 2716285, 2716285, 2716285, 2716285, 2716285, 3119056, 4151242, 2716285, 2716285, 2716285, 2716285, 4151242, 4151242, 4151242, 4151242, 5335085, 3793860, 3757586, 2555630, 2317091]⟩]
private theorem success : checkAll pk2_25_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_24_0 lg mn ≤ 117882449706123100 := by decide +kernel
theorem cert : Cert pk2_25_24_24_0 ![5000000000000,1490000000000,0,0] 117882449706123100 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_24_0 117882449706123100 ≤ 120329313103912360 := by decide +kernel
end pk2_25_24_24_0_v

namespace pk2_25_24_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1184843775501,0,0,254572850],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,18028840196,3649065431,85331443],
![0,21157533435,2005878688,601025031],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250932570971,417255676329,62276572536,2053472525],
![3491344688469,0,0,0],
![43743093049890,0,0,0],
![0,908097669792,42802109630,0],
![16794677047302,0,24797582123,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2569532177676,125818660444,21113253849,467695373]
  | some i => match i.val with
    | 1 => ![440573468959,128083167946,17286501208,406454528]
    | 3 => ![440573468959,128083167946,17286501208,406454528]
    | 4 => ![440573468959,128083167946,17286501208,406454528]
    | 5 => ![2524228525859,125818660444,20895249428,467695373]
    | 7 => ![2563940836076,125989975306,21067311753,460425041]
    | 9 => ![2301261008044,125818660444,20895249428,467695373]
    | 10 => ![2762059573164,127962010495,22695202609,391641312]
    | 12 => ![2716723895212,131623031523,26875674328,378485914]
    | 13 => ![3399378446083,125818660444,20895581417,467695373]
    | 15 => ![2681686688300,126953257686,22034799831,419543672]
    | 16 => ![3260247109484,135442670620,26788684375,311256471]
    | 17 => ![2892118499187,129689007839,23763866233,354499328]
    | 18 => ![3532561649292,140303926173,30418395265,284242949]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2862858,100334165,3946129,[90219103, 90219103, 90219103, 90219103, 90219103, 90219103, 90219103, 90219103, 90219103, 90219103, 79277319, 82394001, 90219103, 90219103, 90219103, 90219103, 82394001, 82394001, 82394001, 82394001, 60353501, 103358206, 100432974, 154348225, 169722927],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 5042933, 4846678, 4410519, 4410519, 4410519, 4410519, 4846678, 4846678, 4846678, 4846678, 6687748, 3818318, 3941953, 2498116, 2242129]⟩,
⟨66736,128051655358,17281277731,135946600,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394001, 82394001, 82394001, 82394001, 60353501, 103358206, 100432974, 154348225, 169722927],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 5042933, 4846678, 4410519, 4410519, 4410519, 4410519, 4846678, 4846678, 4846678, 4846678, 6687748, 3818318, 3941953, 2498116, 2242129]⟩,
⟨66736,128051655358,17281277731,135946600,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394001, 90219102, 90219102, 90219102, 90219102, 82394001, 82394001, 82394001, 82394001, 60353500, 103358206, 100432974, 154348225, 169722927],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 5042933, 4846678, 4410519, 4410519, 4410519, 4410519, 4846678, 4846678, 4846678, 4846678, 6687748, 3818318, 3941953, 2498116, 2242129]⟩,
⟨53888,125787691207,9466467780,0,0,0,0,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 123115537, 95481128, 140107832, 140107832, 140107832, 140107832, 95481128, 95481128, 95481128, 95481128, 74347704, 103936882, 104723330, 157062524, 171969416],[2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 3180912, 4151242, 2771495, 2771495, 2771495, 2771495, 4151242, 4151242, 4151242, 4151242, 5388186, 3793860, 3766521, 2452923, 2211646]⟩,
⟨49888,125958964964,7408689297,0,0,0,0,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 125052454, 96099911, 142312080, 142312080, 142312080, 142312080, 96099911, 96099911, 96099911, 96099911, 74966014, 104264280, 104926185, 157182450, 172068673],[2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 3126690, 4125090, 2723099, 2723099, 2723099, 2723099, 4125090, 4125090, 4125090, 4125090, 5341106, 3782479, 3759469, 2450926, 2210448]⟩,
⟨53272,125787691207,10654625316,0,0,0,0,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 112240616, 95481128, 127731964, 127731964, 127731964, 127731964, 95481128, 95481128, 95481128, 95481128, 70876170, 103936882, 104723330, 156389189, 171412131],[3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3505194, 4151242, 3051681, 3051681, 3051681, 3051681, 4151242, 4151242, 4151242, 4151242, 5664485, 3793860, 3766521, 2464134, 2218376]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 134715400, 101954226, 153308698, 153308698, 153308698, 153308698, 101954226, 101954226, 101954226, 101954226, 78050657, 108033023, 106845407, 157780744, 172563851],[2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2889890, 3877657, 2515424, 2515424, 2515424, 2515424, 3877657, 3877657, 3877657, 3877657, 5127770, 3651464, 3692750, 2440965, 2204468]⟩,
⟨51784,131590669572,6524734117,0,0,0,0,[150792326, 150792326, 150792326, 150792326, 150792326, 150792326, 150792326, 150792326, 150792326, 150792326, 132504214, 112513081, 150792326, 150792326, 150792326, 150792326, 112513081, 112513081, 112513081, 112513081, 77344793, 115029576, 111774022, 157643836, 172450539],[2557321, 2557321, 2557321, 2557321, 2557321, 2557321, 2557321, 2557321, 2557321, 2557321, 2938439, 3495722, 2557321, 2557321, 2557321, 2557321, 3495722, 3495722, 3495722, 3495722, 5176588, 3408241, 3521415, 2443244, 2205836]⟩,
⟨46746,125787691207,5412869105,0,0,0,0,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 165799705, 95481128, 179349687, 179349687, 179349687, 179349687, 95481128, 95481128, 95481128, 95481128, 87973507, 103936882, 104723330, 159705368, 173765395],[2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2307450, 4151242, 2122524, 2122524, 2122524, 2122524, 4151242, 4151242, 4151242, 4151242, 4523918, 3793860, 3766521, 2408920, 2189958]⟩,
⟨49416,126922016211,7054368740,0,0,0,0,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 130795338, 99579248, 148847592, 148847592, 148847592, 148847592, 99579248, 99579248, 99579248, 99579248, 76799280, 106105203, 106066817, 157538028, 172362967],[2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2975959, 3978035, 2589700, 2589700, 2589700, 2589700, 3978035, 3978035, 3978035, 3978035, 5214316, 3718482, 3719816, 2445006, 2206894]⟩,
⟨48940,135409392175,6036331569,0,0,0,0,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 159013768, 116675438, 170456466, 170456466, 180960705, 180960705, 116675438, 116675438, 116675438, 116675438, 85807275, 114924031, 111671464, 159285208, 173809021],[2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2420435, 3361194, 2229916, 2229916, 2103070, 2103070, 3361194, 3361194, 3361194, 3361194, 4643712, 3411910, 3524980, 2415916, 2189432]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 141058835, 105797408, 160527648, 160527648, 160527648, 160527648, 105797408, 105797408, 105797408, 105797408, 80075632, 111254016, 108105318, 158173506, 172888920],[2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2750615, 3729182, 2395229, 2395229, 2395229, 2395229, 3729182, 3729182, 3729182, 3729182, 4987721, 3539492, 3648951, 2434425, 2200542]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 172295506, 129728819, 196075576, 170456466, 196075576, 196075576, 129728819, 129728819, 129728819, 129133696, 90047122, 119327963, 115950757, 160107564, 174489644],[1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 2207708, 2999375, 1920547, 2229916, 1920547, 1920547, 2999375, 2999375, 2999375, 3012441, 4419204, 3286940, 3381480, 2402224, 2181213]⟩,
⟨57995,125787691207,17225129140,0,0,0,0,[142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 125325156, 95481128, 142622421, 142622421, 142622421, 142622421, 95481128, 95481128, 95481128, 95481128, 75053067, 103936882, 104980349, 157199335, 172082648],[2716285, 2716285, 2716285, 2716285, 2716285, 2716285, 2716285, 2716285, 2716285, 2716285, 3119056, 4151242, 2716285, 2716285, 2716285, 2716285, 4151242, 4151242, 4151242, 4151242, 5335085, 3793860, 3757586, 2450645, 2210279]⟩]
private theorem success : checkAll pk2_25_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_8_0 lg mn ≤ 119978360172916205 := by decide +kernel
theorem cert : Cert pk2_25_24_8_0 ![5000000000000,1490000000000,0,0] 119978360172916205 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_8_0 119978360172916205 ≤ 122425223570705465 := by decide +kernel
end pk2_25_24_8_0_v

namespace pk2_25_25_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1184843775500,0,0,246306615],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,38640375356,0,93597678],
![0,0,5654944117,601025031],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250932570971,322597881499,0,2045206290],
![3491344688469,94657794831,62276572536,0],
![0,0,0,0],
![41655117377370,908097669792,37605190781,0],
![16137207159945,0,23817248463,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2420155546928,126364658716,20895233291,459429139]
  | some i => match i.val with
    | 1 => ![440573480005,128083167946,17286501208,406454529]
    | 3 => ![440573480005,128083167946,17286501208,406454529]
    | 4 => ![440573480005,128083167946,17286501208,406454529]
    | 5 => ![2524228541840,126364658716,20895233291,459429139]
    | 7 => ![2563940847120,126535973579,21067295616,452158807]
    | 9 => ![2301261019088,126364658716,20895233291,459429139]
    | 10 => ![2762059584208,127962010495,22695186472,391641312]
    | 12 => ![2699072470928,132360174956,27089145670,380900226]
    | 13 => ![3399378462064,126364658716,20895581443,459429139]
    | 15 => ![2681686699344,127421183727,22034783694,414593699]
    | 16 => ![3260247120528,135442670620,26788684376,311256471]
    | 17 => ![2892118515168,129689007839,23763847417,354499328]
    | 18 => ![3532561660336,140303926173,30158156471,284242949]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394001, 90219102, 90219102, 90219102, 90219102, 82394001, 82394001, 82394001, 82394001, 60353500, 103358206, 100432974, 148042798, 162860960],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 5042933, 4846678, 4410519, 4410519, 4410519, 4410519, 4846678, 4846678, 4846678, 4846678, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,128051655358,17281277731,135946601,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 103358206, 100432974, 148042798, 162860960],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 5042933, 4846678, 4410519, 4410519, 4410519, 4410519, 4846678, 4846678, 4846678, 4846678, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,128051655358,17281277731,135946601,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219103, 90219102, 90219102, 90219102, 79277319, 82394001, 90219102, 90219102, 90219102, 90219102, 82394001, 82394001, 82394001, 82394001, 60353500, 103358206, 100432974, 148042798, 162860960],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 5042933, 4846678, 4410519, 4410519, 4410519, 4410519, 4846678, 4846678, 4846678, 4846678, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,126333558471,9345375670,0,0,0,0,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 123115537, 95481128, 140107832, 140107832, 140107832, 140107832, 95481128, 95481128, 95481128, 95481128, 74347704, 103936882, 104723330, 150757097, 165107449],[2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 3180912, 4151242, 2771495, 2771495, 2771495, 2771495, 4151242, 4151242, 4151242, 4151242, 5388186, 3793860, 3766521, 2557907, 2318976]⟩,
⟨49888,126504832229,7290428171,0,0,0,0,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 125052454, 96099911, 142312080, 142312080, 142312080, 142312080, 96099911, 96099911, 96099911, 96099911, 74966014, 104264280, 104926185, 150877023, 165206706],[2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 3126690, 4125090, 2723099, 2723099, 2723099, 2723099, 4125090, 4125090, 4125090, 4125090, 5341106, 3782479, 3759469, 2555911, 2317324]⟩,
⟨53272,126333558471,10539549451,0,0,0,0,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 112240616, 95481128, 127731964, 127731964, 127731964, 127731964, 95481128, 95481128, 95481128, 95481128, 70876170, 103936882, 104723330, 150083762, 164550164],[3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3505194, 4151242, 3051681, 3051681, 3051681, 3051681, 4151242, 4151242, 4151242, 4151242, 5664485, 3793860, 3766521, 2569118, 2328255]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 134715400, 101250699, 153308698, 153308698, 153308698, 153308698, 101250699, 101250699, 101250699, 101250699, 78050657, 106989570, 106845407, 151475317, 165701884],[2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2889890, 3907392, 2515424, 2515424, 2515424, 2515424, 3907392, 3907392, 3907392, 3907392, 5127770, 3687738, 3692750, 2545949, 2309079]⟩,
⟨51784,132327636133,6360301178,0,0,0,0,[149812580, 149812580, 149812580, 149812580, 149812580, 149812580, 149812580, 149812580, 149812580, 149812580, 131643292, 112986411, 149812580, 149812580, 149812580, 149812580, 112986411, 112986411, 112986411, 112986411, 77069967, 115288581, 112025696, 151285103, 165544454],[2573633, 2573633, 2573633, 2573633, 2573633, 2573633, 2573633, 2573633, 2573633, 2573633, 2957341, 3479268, 2573633, 2573633, 2573633, 2573633, 3479268, 3479268, 3479268, 3479268, 5195595, 3400017, 3512666, 2549116, 2311700]⟩,
⟨46746,126333558471,5295185452,0,0,0,0,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 95481128, 170456466, 179349687, 179349687, 179349687, 95481128, 95481128, 95481128, 95481128, 87973507, 103936882, 104723330, 153399941, 166903428],[2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 4151242, 2229916, 2122524, 2122524, 2122524, 4151242, 4151242, 4151242, 4151242, 4523918, 3793860, 3766521, 2513904, 2289074]⟩,
⟨49416,127389829977,6953602076,0,0,0,0,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 130795338, 99297254, 148847592, 148847592, 148847592, 148847592, 99297254, 99297254, 99297254, 99297254, 76799280, 105955999, 106066817, 151232601, 165501000],[2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2975959, 3989954, 2589700, 2589700, 2589700, 2589700, 3989954, 3989954, 3989954, 3989954, 5214316, 3723669, 3719816, 2549990, 2312424]⟩,
⟨48940,135409392175,6036331569,0,0,0,0,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 159013768, 116675438, 170456466, 180960705, 180960705, 180960705, 116675438, 116675438, 116675438, 116675438, 85807275, 114924031, 111671464, 152979781, 166947054],[2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2420435, 3361194, 2229916, 2103070, 2103070, 2103070, 3361194, 3361194, 3361194, 3361194, 4643712, 3411910, 3524980, 2520900, 2288347]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 141058835, 105797408, 160527648, 160527648, 160527648, 160527648, 105797408, 105797408, 105797408, 105797408, 80075632, 110290023, 108105318, 151868079, 166026953],[2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2750615, 3729182, 2395229, 2395229, 2395229, 2395229, 3729182, 3729182, 3729182, 3729182, 4987721, 3573004, 3648951, 2539410, 2303667]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 172295506, 128792931, 170456466, 196075576, 170456466, 196075576, 128792931, 128792931, 128792931, 128792931, 90047122, 119012215, 115643944, 153802137, 167627677],[1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 2207708, 3021981, 2229916, 1920547, 2229916, 1920547, 3021981, 3021981, 3021981, 3021981, 4419204, 3295779, 3390069, 2507208, 2277015]⟩,
⟨51867,126333558471,12668252587,0,0,0,0,[134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 118039528, 95481128, 134331237, 134331237, 134331237, 134331237, 95481128, 95481128, 95481128, 95481128, 72727321, 103936882, 104723330, 150442809, 164847329],[2898325, 2898325, 2898325, 2898325, 2898325, 2898325, 2898325, 2898325, 2898325, 2898325, 3323008, 4151242, 2898325, 2898325, 2898325, 2898325, 4151242, 4151242, 4151242, 4151242, 5517152, 3793860, 3766521, 2563140, 2323307]⟩]
private theorem success : checkAll pk2_25_25_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_25_24_0 lg mn ≤ 117213443749692493 := by decide +kernel
theorem cert : Cert pk2_25_25_24_0 ![5000000000000,1490000000000,0,0] 117213443749692493 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_25_24_0 117213443749692493 ≤ 119588476416640389 := by decide +kernel
end pk2_25_25_24_0_v

namespace pk2_25_25_8_0_v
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
![0,18028840196,3649065431,694622708],
![0,20611535162,2005878688,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250932570971,322597881499,0,2045206290],
![3491344688469,94657794831,62276572537,0],
![43743093049890,0,0,0],
![0,706207186170,42802109630,0],
![16794677047302,201890483623,24797582123,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2420155535884,126364658716,20895249427,459429139]
  | some i => match i.val with
    | 1 => ![440573468959,128083167946,17286501208,406454529]
    | 3 => ![440573468959,128083167946,17286501208,406454529]
    | 4 => ![440573468959,128083167946,17286501208,406454529]
    | 5 => ![2524228525859,126364658716,20895249427,459429139]
    | 7 => ![2563940836076,126535973579,21067311752,452158807]
    | 9 => ![2301261008044,126364658716,20895249427,459429139]
    | 10 => ![2762059573164,127962010495,22695202608,391641312]
    | 12 => ![2677925385804,133243306330,27344894232,383792544]
    | 13 => ![3399378446083,126364658716,20895581416,459429139]
    | 15 => ![2681686688300,127421183727,22034799830,414593699]
    | 16 => ![3260247109484,135442670620,26788684374,311256471]
    | 17 => ![2892118499187,129689007839,23763863553,354499328]
    | 18 => ![3532561649292,140303926173,30158156469,284242949]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 103358206, 100432974, 154348225, 169722927],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 5042933, 4846678, 4410519, 4410519, 4410519, 4410519, 4846678, 4846678, 4846678, 4846678, 6687748, 3818318, 3941953, 2498116, 2242129]⟩,
⟨66736,128051655358,17281277731,135946601,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 103358206, 100432974, 154348225, 169722927],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 5042933, 4846678, 4410519, 4410519, 4410519, 4410519, 4846678, 4846678, 4846678, 4846678, 6687748, 3818318, 3941953, 2498116, 2242129]⟩,
⟨66736,128051655358,17281277731,135946601,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 103358206, 100432974, 154348225, 169722927],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 5042933, 4846678, 4410519, 4410519, 4410519, 4410519, 4846678, 4846678, 4846678, 4846678, 6687748, 3818318, 3941953, 2498116, 2242129]⟩,
⟨53888,126333558471,9345375670,0,0,0,0,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 123115537, 95481128, 140107832, 140107832, 140107832, 140107832, 95481128, 95481129, 95481129, 95481129, 74347704, 103936882, 104723330, 157062524, 171969416],[2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 3180912, 4151242, 2771495, 2771495, 2771495, 2771495, 4151242, 4151242, 4151242, 4151242, 5388186, 3793860, 3766521, 2452923, 2211646]⟩,
⟨49888,126504832229,7290428171,0,0,0,0,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 125052454, 96099911, 142312080, 142312080, 142312080, 142312080, 96099911, 96099911, 96099911, 96099911, 74966014, 104264280, 104926185, 157182450, 172068673],[2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 3126690, 4125090, 2723099, 2723099, 2723099, 2723099, 4125090, 4125090, 4125090, 4125090, 5341106, 3782479, 3759469, 2450926, 2210448]⟩,
⟨53272,126333558471,10539549451,0,0,0,0,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 112240616, 95481128, 127731964, 127731964, 127731964, 127731964, 95481128, 95481128, 95481128, 95481128, 70876170, 103936882, 104723330, 156389189, 171412131],[3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3505194, 4151242, 3051681, 3051681, 3051681, 3051681, 4151242, 4151242, 4151242, 4151242, 5664485, 3793860, 3766521, 2464134, 2218376]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 134715400, 101250699, 153308698, 153308698, 153308698, 153308698, 101250699, 101250699, 101250699, 101250699, 78050657, 106989570, 106845407, 157780744, 172563851],[2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2889890, 3907392, 2515424, 2515424, 2515424, 2515424, 3907392, 3907392, 3907392, 3907392, 5127770, 3687738, 3692750, 2440965, 2204468]⟩,
⟨51784,133210555606,6163303035,0,0,0,0,[148638800, 148638800, 148638800, 148638800, 148638800, 148638800, 148638800, 148638800, 148638800, 148638800, 130611868, 115173299, 148638800, 148638800, 148638800, 148638800, 115173299, 115173299, 115173299, 115173299, 76740712, 115598881, 112327214, 157526669, 172353566],[2593177, 2593177, 2593177, 2593177, 2593177, 2593177, 2593177, 2593177, 2593177, 2593177, 2979987, 3403244, 2593177, 2593177, 2593177, 2593177, 3403244, 3403244, 3403244, 3403244, 5218366, 3391331, 3502184, 2445195, 2207007]⟩,
⟨46746,126333558471,5295185452,0,0,0,0,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 165799705, 95481128, 179349687, 179349687, 179349687, 179349687, 95481128, 95481128, 95481128, 95481128, 87973507, 103936882, 104723330, 159705368, 173765395],[2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2748618, 2307450, 4151242, 2122524, 2122524, 2122524, 2122524, 4151242, 4151242, 4151242, 4151242, 4523918, 3793860, 3766521, 2408920, 2189958]⟩,
⟨49416,127389829977,6953602076,0,0,0,0,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 130795338, 99297254, 148847592, 148847592, 148847592, 148847592, 99297254, 99297254, 99297254, 99297254, 76799280, 105955999, 106066817, 157538028, 172362967],[2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2975959, 3989954, 2589700, 2589700, 2589700, 2589700, 3989954, 3989954, 3989954, 3989954, 5214316, 3723669, 3719816, 2445006, 2206894]⟩,
⟨48940,135409392175,6036331569,0,0,0,0,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 159013768, 116675438, 170456466, 170456466, 180960705, 180960705, 116675438, 116675438, 116675438, 116675438, 85807275, 114924031, 111671464, 159285208, 173809021],[2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2420435, 3361194, 2229916, 2229916, 2103070, 2103070, 3361194, 3361194, 3361194, 3361194, 4643712, 3411910, 3524980, 2415916, 2189432]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 141058835, 105797408, 160527648, 160527648, 160527648, 160527648, 105797408, 105797408, 105797408, 105797408, 80075632, 110290023, 108105318, 158173506, 172888920],[2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2750615, 3729182, 2395229, 2395229, 2395229, 2395229, 3729182, 3729182, 3729182, 3729182, 4987721, 3573004, 3648951, 2434425, 2200542]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 172295506, 128792931, 196075576, 196075576, 196075576, 196075576, 128792931, 128792931, 128792931, 128792931, 90047122, 119012215, 115643944, 160107564, 174489644],[1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 2207708, 3021981, 1920547, 1920547, 1920547, 1920547, 3021981, 3021981, 3021981, 3021981, 4419204, 3295779, 3390069, 2402224, 2181213]⟩,
⟨51867,126333558471,12668252587,0,0,0,0,[134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 118039528, 95481128, 134331237, 134331237, 134331237, 134331237, 95481128, 95481128, 95481128, 95481128, 72727321, 103936882, 104723330, 156748236, 171709296],[2898325, 2898325, 2898325, 2898325, 2898325, 2898325, 2898325, 2898325, 2898325, 2898325, 3323008, 4151242, 2898325, 2898325, 2898325, 2898325, 4151242, 4151242, 4151242, 4151242, 5517152, 3793860, 3766521, 2458156, 2214787]⟩]
private theorem success : checkAll pk2_25_25_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_25_8_0 lg mn ≤ 119309354516331520 := by decide +kernel
theorem cert : Cert pk2_25_25_8_0 ![5000000000000,1490000000000,0,0] 119309354516331520 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_25_8_0 119309354516331520 ≤ 121684387183279416 := by decide +kernel
end pk2_25_25_8_0_v

namespace pk2_28_0_0_0_v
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
![1270423459332,21747185431,8961534777,610018222],
![0,70184857662,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975962,243398081404,76056596084,1636806849],
![6101699898751,183150248677,0,0],
![0,0,0,0],
![42442277363392,857874914103,28795368324,0],
![17341332898281,0,24291833949,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2077245518207,133978641359,20816838539,415255922]
  | some i => match i.val with
    | 1 => ![440573235202,116725540303,19849714373,406453776]
    | 3 => ![440573235202,116725540303,19849714373,406453924]
    | 4 => ![440573235202,116725540303,19849714373,406453924]
    | 5 => ![1873930529158,114003092920,19819699683,456042760]
    | 7 => ![1890047086404,114003092920,19819699683,451529008]
    | 9 => ![1726548419613,114003092920,21734859477,497318467]
    | 10 => ![2050676544083,116208541302,20521026461,424496079]
    | 12 => ![1986969705725,115285243870,23140234318,429013398]
    | 13 => ![2037411428680,114056074321,19819699683,449775125]
    | 15 => ![1968427132981,115016512015,19819699683,449775125]
    | 16 => ![2275013619677,119996517104,22765593850,371113597]
    | 17 => ![2124629256156,117280330988,21261054425,398778995]
    | 18 => ![2448588944905,123432901313,28577017857,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2862858,100334165,3946129,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199362, 123599381, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,116696752892,19843875872,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,116696752892,19843875872,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016967, 91016966, 91016966, 91016966, 67002778, 127199362, 123599381, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 127199362, 123599381, 161643121, 175429710],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 2514549, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5160671, 3066591, 3167367, 2376657, 2169861]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 127199362, 123599381, 161691791, 175429710],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 2501461, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5143316, 3066591, 3167367, 2375847, 2169861]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 127199362, 125857657, 161198045, 176758492],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 2638331, 3748711, 1841925, 1841925, 1841925, 1841925, 3748711, 3748711, 3748711, 3748711, 5319374, 3066591, 3104150, 2384067, 2153815]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619601, 138619601, 138619601, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 161981780, 106025487, 199155982, 199155982, 199155982, 199155982, 106025487, 106025487, 106025487, 106025487, 80326816, 128050282, 124426218, 162176872, 176208775],[2804170, 2804170, 2804170, 2804171, 2804170, 2804170, 2804170, 2804170, 2804170, 2804170, 2371018, 3721253, 1883349, 1883349, 1883349, 1883349, 3721253, 3721253, 3721253, 3721253, 4970348, 3042770, 3144221, 2367770, 2160453]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115445983, 216851237, 216851237, 216851237, 216851237, 115445983, 115445983, 115445983, 115445983, 79334919, 129001832, 127514541, 161984485, 177409389],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2422753, 3395611, 1723177, 1723177, 1723177, 1723177, 3395611, 3395611, 3395611, 3395611, 5038949, 3016133, 3057767, 2370973, 2145955]⟩,
⟨46746,114027927428,7948159370,0,0,0,0,[128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 161334797, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 80120283, 127199362, 123599381, 162136813, 175429710],[3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 2381790, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 4984632, 3066591, 3167367, 2368437, 2169861]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793, 133059792, 133059793, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 127199362, 123599381, 161928489, 175429710],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2437811, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5058916, 3066591, 3167367, 2371906, 2169861]⟩,
⟨48940,119966944847,9248530741,0,0,0,0,[153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 170456466, 114098680, 214320492, 214320492, 202924354, 214320492, 114098680, 114098680, 114098680, 114098680, 83819669, 130774005, 127072854, 162854341, 178129326],[2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2229916, 3440602, 1744014, 1744014, 1837843, 1744014, 3440602, 3440602, 3440602, 3440602, 4761902, 2976427, 3070132, 2356490, 2137261]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 165588722, 108686821, 204154974, 202924354, 204154974, 202924354, 108686821, 108686821, 108686821, 108686821, 81478237, 128948160, 125298683, 162400200, 177030831],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2310963, 3628736, 1827711, 1837843, 1827711, 1837843, 3628736, 3628736, 3628736, 3628736, 4901132, 3017635, 3119798, 2364052, 2150526]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134998067, 202924354, 251394156, 202924354, 250671240, 134998067, 134998067, 134998067, 134998067, 86522185, 135816729, 133924304, 163378518, 178563160],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2097893, 2883684, 1837843, 1441019, 1837843, 1444722, 2883684, 2883684, 2883684, 2883684, 4601200, 2865710, 2907260, 2347763, 2132022]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 163277644, 106981623, 200951967, 200951967, 200951967, 200951967, 106981623, 106981623, 106981623, 106981623, 80740486, 128372862, 124739668, 162257107, 176504114],[2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2349442, 3688015, 1861661, 1861661, 1861661, 1861661, 3688015, 3688015, 3688015, 3688015, 4945002, 3033740, 3135446, 2366434, 2156886]⟩]
private theorem success : checkAll pk2_28_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_0_0_0 lg mn ≤ 120723027896599950 := by decide +kernel
theorem cert : Cert pk2_28_0_0_0 ![5000000000000,1490000000000,0,0] 120723027896599950 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_0_0_0 120723027896599950 ≤ 123252881107437000 := by decide +kernel
end pk2_28_0_0_0_v

namespace pk2_28_12_0_0_v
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
![960845922126,81131344040,975835703,582689493],
![0,0,5916808701,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272849498067,439268742982,0,385207090],
![5634206682069,0,72235810015,1151221718],
![43076230816130,0,0,159057570],
![0,863387644523,35443098635,0],
![17341332898281,0,24031543967,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1614408470306,126652641449,22193882325,438856180]
  | some i => match i.val with
    | 1 => ![440573275635,118931137937,19351950485,406453803]
    | 3 => ![415824746647,118931137937,19351950485,430989624]
    | 4 => ![415824746647,118931137937,19351950485,430989624]
    | 5 => ![1429690267360,106286510445,19321935795,518395942]
    | 7 => ![1460776314782,106286510445,19321935795,518395942]
    | 9 => ![1330169946874,106384223470,19321935795,539711695]
    | 10 => ![1564668669484,106286510445,19321935795,518395942]
    | 12 => ![1393190990850,106644695688,21960132725,513343904]
    | 13 => ![1850340358819,106286510445,19321935795,518395942]
    | 15 => ![1485833637296,106286510445,19321935795,518395942]
    | 16 => ![1663627377455,108752951924,20027796061,498640957]
    | 17 => ![1604993507683,107028750909,19321935795,518395942]
    | 18 => ![1736811514854,109914493087,24997995685,406507706]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118901821309,19346231419,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 119449475, 116068829, 159667295, 175429710],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 4314219, 4730439, 2510517, 2510517, 2510517, 2510517, 4730439, 4730439, 4730439, 4730439, 6213965, 3283538, 3378175, 2409554, 2169861]⟩,
⟨66736,118901821309,19346231419,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 119449474, 116068829, 159592557, 175429710],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,118901821309,19346231419,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 119449474, 116068829, 159592557, 175429710],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 103936882, 116263772, 116263772, 116594897, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72607400, 119449474, 116068829, 161182312, 175429710],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3793860, 3372718, 3372718, 3363449, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5526696, 3283538, 3378175, 2384329, 2169861]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 103936882, 118791706, 118791706, 118111065, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73091397, 119449474, 116068829, 161276188, 175429710],[3301952, 3301952, 3301952, 3301952, 3301952, 3301952, 3301952, 3793860, 3301952, 3301952, 3321005, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5488175, 3283538, 3378175, 2382766, 2169861]⟩,
⟨53272,106357917379,14750672421,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 111740941, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71057901, 119449474, 116068829, 160881773, 175429710],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 3522565, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5650021, 3283538, 3378175, 2389333, 2169861]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 127240336, 127240336, 123178265, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 74708968, 119449474, 116068829, 161589930, 175429710],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3793860, 3065443, 3065443, 3179156, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5359433, 3283538, 3378175, 2377542, 2169861]⟩,
⟨51784,106618327099,12096595698,0,0,0,0,[113295596, 113295596, 113295596, 113295596, 113295596, 113295596, 113295596, 104568773, 113295596, 113295596, 114814686, 103761766, 191432522, 191432522, 191432522, 191432522, 103761766, 103761766, 103761766, 103761766, 72039114, 119953017, 119179539, 161072088, 176654244],[3468520, 3468520, 3468520, 3468520, 3468520, 3468520, 3468520, 3771894, 3468520, 3468520, 3415711, 3801262, 1976615, 1976615, 1976615, 1976615, 3801262, 3801262, 3801262, 3801262, 5571926, 3269442, 3291095, 2386164, 2155074]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 128697654, 128697654, 137111487, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 79156784, 119449474, 116068829, 162452623, 175429710],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3793860, 3024648, 3024648, 2837282, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5051269, 3283538, 3378175, 2363179, 2169861]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 103936882, 120829392, 120829392, 119333200, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73481531, 119449474, 116068829, 161351858, 175429710],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3793860, 3244909, 3244909, 3286793, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5457124, 3283538, 3378175, 2381506, 2169861]⟩,
⟨48940,108726077475,11586754993,0,0,0,0,[135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 124866953, 135287768, 135287768, 128004839, 96811440, 181848515, 181848515, 181848515, 181848515, 96811440, 96811440, 96811440, 96811440, 76249725, 120305896, 116901012, 161888773, 176213811],[2877324, 2877324, 2877324, 2877324, 2877324, 2877324, 2877324, 3131883, 2877324, 2877324, 3044042, 4095017, 2092349, 2092349, 2092349, 2092349, 4095017, 4095017, 4095017, 4095017, 5252324, 3259564, 3354879, 2372567, 2160392]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519584, 130519584, 113693081, 130519585, 130519585, 125145046, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 75336811, 119449474, 116068829, 161711706, 175429710],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3454702, 2982013, 2982013, 3124098, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5315461, 3283538, 3378175, 2375515, 2169861]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 131574278, 114686711, 215425037, 215425037, 215425037, 215425037, 114686711, 114686711, 114686711, 114686711, 77389175, 124549753, 122761065, 162109780, 177513089],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 2958856, 3420160, 1734920, 1734920, 1734920, 1734920, 3420160, 3420160, 3420160, 3420160, 5173518, 3140763, 3190835, 2368887, 2144702]⟩,
⟨65075,126621472105,22187430862,0,0,0,0,[131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 121172708, 131285217, 131285217, 125604246, 104493564, 196278450, 196278450, 196278450, 196278450, 104493564, 104493564, 104493564, 104493564, 75483399, 122897680, 119419444, 161740138, 177207155],[2965203, 2965203, 2965203, 2965203, 2965203, 2965203, 2965203, 3235299, 2965203, 2965203, 3111244, 3774508, 1918097, 1918097, 1918097, 1918097, 3774508, 3774508, 3774508, 3774508, 5305323, 3187010, 3284379, 2375042, 2148397]⟩]
private theorem success : checkAll pk2_28_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_12_0_0 lg mn ≤ 114052368929733235 := by decide +kernel
theorem cert : Cert pk2_28_12_0_0 ![5000000000000,1490000000000,0,0] 114052368929733235 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_12_0_0 114052368929733235 ≤ 116582222140570285 := by decide +kernel
end pk2_28_12_0_0_v

namespace pk2_28_12_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190777137354,0,0,486834299],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112529034166,19872905627,0,198329966],
![0,0,0,0],
![0,0,0,0],
![536426603327,38936192360,0,0],
![0,13920562905,1506885168,484490295],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620792060182,301333327672,0,1681774736],
![4904546064763,157126528971,69573125819,0],
![256787216116,0,0,0],
![43809709891428,651926334618,41860488636,0],
![17341332898281,215704042187,24833734396,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127715321215,95413649644,28065771500,481490622]
  | some i => match i.val with
    | 1 => ![440573275633,115258436239,20180813487,406453582]
    | 3 => ![415824746645,115258436239,20180813487,432268157]
    | 4 => ![415824746645,115258436239,20180813487,432268157]
    | 5 => ![973086992206,91538485858,20150798797,745891607]
    | 7 => ![1171493832262,91538485858,20150798797,745891607]
    | 9 => ![917969161161,91538485858,20150798797,745891607]
    | 10 => ![1065086142264,93642246451,20177423181,745891607]
    | 12 => ![849808239519,93085122034,21522449222,698208149]
    | 13 => ![1231384707404,91538485858,20150798797,745891607]
    | 15 => ![995723685309,92056123420,20150798797,745891607]
    | 16 => ![820924770375,95435179738,20150798797,745891607]
    | 17 => ![1076815101739,93910452978,20150798797,745891607]
    | 18 => ![1044333314335,93167687902,22880644439,651003927]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2862858,100334165,3946129,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 107646313, 107557216, 159667295, 175429710],[5961432, 5961432, 5961432, 5961432, 5961432, 5961432, 5961432, 7242730, 5027107, 5027107, 6455314, 5295655, 2843250, 2843250, 2843250, 2843250, 5295655, 5295655, 5295655, 5295655, 6643332, 3664908, 3668005, 2409554, 2169861]⟩,
⟨66736,115230000848,20174895541,128310011,3035499,94698049,4184339,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 107557216, 159592557, 175429710],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3675425, 3668005, 2410798, 2169861]⟩,
⟨66736,115230000848,20174895541,128310011,3035499,94698049,4184339,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 107557216, 159592557, 175429710],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3675425, 3668005, 2410798, 2169861]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 79112747, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66059558, 107557216, 107557216, 160699297, 175429710],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3379230, 3379230, 5054315, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6090246, 3668005, 3668005, 2392371, 2169861]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 96374955, 136118666, 136118666, 88789750, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69148688, 107557216, 107557216, 161298461, 175429710],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4113465, 2859081, 2859081, 4482699, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5809905, 3668005, 3668005, 2382395, 2169861]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 107557216, 107557216, 160532848, 175429710],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 5240239, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6172392, 3668005, 3668005, 2395143, 2169861]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67491953, 110689950, 107557216, 160977123, 175429710],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 4774972, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5960255, 3559101, 3668005, 2387746, 2169861]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 82819159, 155565717, 155565717, 155565717, 155565717, 82819159, 82819159, 82819159, 82819159, 64140145, 110316895, 109174715, 160327010, 176037580],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 5487490, 4821396, 2477845, 2477845, 2477845, 2477845, 4821396, 4821396, 4821396, 4821396, 6281322, 3572069, 3611775, 2398570, 2162520]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 100870191, 136118666, 136118666, 91710842, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70081170, 107557216, 107557216, 161479324, 175429710],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3923474, 2859081, 2859081, 4335188, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5727759, 3668005, 3668005, 2379384, 2169861]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423393, 83182166, 118450550, 118450550, 80216818, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66412004, 110689950, 107557216, 160767657, 175429710],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3311502, 3311502, 4977956, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6058261, 3559101, 3668005, 2391233, 2169861]⟩,
⟨48940,94600428432,14525045614,0,0,0,0,[87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 70062265, 99767946, 99767946, 71691251, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 63690440, 109963803, 107557216, 160239786, 175429710],[4535670, 4535670, 4535670, 4535670, 4535670, 4535670, 4535670, 5729263, 3970060, 3970060, 5599612, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6327481, 3584344, 3668005, 2400022, 2169861]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 110689950, 107557216, 161012543, 175429710],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3068879, 3068879, 4740956, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5943682, 3559101, 3668005, 2387156, 2169861]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 82587679, 87703578, 164740504, 164740504, 164740504, 164740504, 87703578, 87703578, 87703578, 87703578, 67168839, 112694905, 110775976, 160914452, 176523776],[3526811, 3526811, 3526811, 3526811, 3526811, 3526811, 3526811, 4582858, 3166063, 3166063, 4835161, 4537549, 2325086, 2325086, 2325086, 2325086, 4537549, 4537549, 4537549, 4537549, 5989578, 3489402, 3556110, 2388789, 2156649]⟩,
⟨65075,95389975859,28057911122,0,0,0,0,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 86654507, 104941751, 189891391, 189891391, 189891391, 189891391, 104941751, 104941751, 104941751, 104941751, 68467067, 113714223, 116853369, 161166255, 176732181],[3253271, 3253271, 3253271, 3253271, 3253271, 3253271, 3253271, 4265591, 2937261, 2937261, 4593332, 3758928, 1995226, 1995226, 1995226, 1995226, 3758928, 3758928, 3758928, 3758928, 5871762, 3453967, 3356213, 2384597, 2154132]⟩]
private theorem success : checkAll pk2_28_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_12_12_0 lg mn ≤ 107342980791768136 := by decide +kernel
theorem cert : Cert pk2_28_12_12_0 ![5000000000000,1490000000000,0,0] 107342980791768136 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_12_12_0 107342980791768136 ≤ 109872834002605186 := by decide +kernel
end pk2_28_12_12_0_v

namespace pk2_28_16_0_0_v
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
![1270423459332,91932043092,8961534777,610018222],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975963,390291586953,0,1728741449],
![4479647004648,0,72771703163,0],
![42327724823549,0,0,0],
![0,691237235453,51234757302,0],
![16794677047302,202894421778,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2077245383840,133978641359,20816838539,415255922]
  | some i => match i.val with
    | 1 => ![440573468959,116725540303,19849714373,406453924]
    | 3 => ![440573468959,116725540303,19849714373,406453924]
    | 4 => ![440573468959,116725540303,19849714373,406453924]
    | 5 => ![1873930394791,114003092920,19819700209,456042760]
    | 7 => ![1890046952036,114003092920,19819700209,451529008]
    | 9 => ![1726548253273,114003092920,21028511096,497318467]
    | 10 => ![2050676409716,116208541302,20521026087,424496079]
    | 12 => ![1986969539385,115285243870,23140220633,429013398]
    | 13 => ![2458232584869,114056074321,19819700209,449775125]
    | 15 => ![1968426998614,115016512015,19819700209,449775125]
    | 16 => ![2275013455889,119996517104,22765583235,371113597]
    | 17 => ![2124629121788,117280330988,21261054051,398779479]
    | 18 => ![2448589101497,123432901313,28577004172,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,116696752892,19843875872,135946601,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,116696752892,19843875872,135946601,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 123213798, 119726616, 156398788, 169722927],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 2514549, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5160671, 3178161, 3275780, 2463974, 2242129]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 123213798, 119726616, 156447458, 169722927],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 2501461, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5143316, 3178161, 3275780, 2463164, 2242129]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 123213799, 121152150, 155953712, 171051708],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 2638331, 3748711, 1841925, 1841925, 1841925, 1841925, 3748711, 3748711, 3748711, 3748711, 5319374, 3178161, 3235874, 2471385, 2222728]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619600, 138619601, 138619600, 138619600, 161981780, 106025487, 199155982, 199155982, 199155982, 199155982, 106025487, 106025487, 106025487, 106025487, 80326816, 124064718, 120553453, 156932539, 170501991],[2804171, 2804171, 2804171, 2804171, 2804170, 2804170, 2804171, 2804170, 2804171, 2804171, 2371018, 3721253, 1883349, 1883349, 1883349, 1883349, 3721253, 3721253, 3721253, 3721253, 4970348, 3154341, 3252634, 2455087, 2229366]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115445983, 216851237, 216851237, 216851237, 216851237, 115445983, 115445983, 115445983, 115445983, 79334919, 124488666, 123641776, 156740152, 171702605],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2422753, 3395611, 1723177, 1723177, 1723177, 1723177, 3395611, 3395611, 3395611, 3395611, 5038949, 3142473, 3166180, 2458291, 2214868]⟩,
⟨46746,114027927428,7948159370,0,0,0,0,[128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 181859745, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 86672336, 123213798, 119726616, 158163308, 169722927],[3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 2092213, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 4592272, 3178161, 3275780, 2434595, 2242129]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059792, 133059792, 133059792, 133059793, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 123213798, 119726616, 156684156, 169722927],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2437811, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5058916, 3178161, 3275780, 2459223, 2242129]⟩,
⟨48940,119966944847,9248530741,0,0,0,0,[153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 172923486, 114098680, 214320492, 214320492, 214320492, 214320492, 114098680, 114098680, 114098680, 114098680, 83819669, 126788441, 123200089, 157610009, 172422542],[2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2200125, 3440602, 1744014, 1744014, 1744014, 1744014, 3440602, 3440602, 3440602, 3440602, 4761902, 3078094, 3178545, 2443808, 2206174]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618592, 143618592, 165588722, 108686821, 204154974, 204154974, 204154974, 204154974, 108686821, 108686821, 108686821, 108686821, 81478237, 124962596, 121425918, 157155867, 171324047],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2310963, 3628736, 1827711, 1827711, 1827711, 1827711, 3628736, 3628736, 3628736, 3628736, 4901132, 3129206, 3228210, 2451369, 2219439]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134998067, 251394156, 251394156, 250671240, 251394156, 134998067, 134998067, 134998067, 134998067, 86522185, 131554356, 130051539, 158134185, 172856377],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2097893, 2883684, 1441019, 1441019, 1444722, 1441019, 2883684, 2883684, 2883684, 2883684, 4601200, 2959294, 2992289, 2435080, 2200935]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 163277644, 106981623, 200951967, 200951967, 200951967, 200951967, 106981623, 106981623, 106981623, 106981623, 80740486, 124387298, 120866903, 157012774, 170797331],[2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2349442, 3688015, 1861661, 1861661, 1861661, 1861661, 3688015, 3688015, 3688015, 3688015, 4945002, 3145311, 3243859, 2453751, 2225800]⟩]
private theorem success : checkAll pk2_28_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_16_0_0 lg mn ≤ 118692743989081294 := by decide +kernel
theorem cert : Cert pk2_28_16_0_0 ![5000000000000,1490000000000,0,0] 118692743989081294 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_16_0_0 118692743989081294 ≤ 121222597199918344 := by decide +kernel
end pk2_28_16_0_0_v

namespace pk2_28_20_20_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190777137354,0,0,486834299],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112529034166,19872905627,0,192317659],
![0,0,0,369774009],
![0,0,0,0],
![1606208902162,21272709765,4756721554,0],
![0,76515555926,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1978075671508,224389870739,76645417271,438365889],
![4479647004648,162637195052,0,1104300314],
![0,0,0,0],
![40239749151029,707433689590,45057504792,0],
![16137207159945,186697967642,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127715165923,99489087252,27299725075,481487609]
  | some i => match i.val with
    | 1 => ![440573157249,115258436239,20180813487,406453582]
    | 3 => ![415824991449,115258436239,20180813487,432268157]
    | 4 => ![415824991449,115258436239,20180813487,432268157]
    | 5 => ![973087204962,91538485858,20150799349,673120143]
    | 7 => ![1171494045018,91538485858,20150799349,673120143]
    | 9 => ![917969373917,91538485858,20150799349,673120143]
    | 10 => ![1065086355020,93642246451,20177423181,673120143]
    | 12 => ![849808484323,93085122034,21522419462,648210777]
    | 13 => ![1231384920160,91538485858,20150799349,673120143]
    | 15 => ![995723898065,92056123420,20150799349,673120143]
    | 16 => ![820924651992,94214628116,20150799349,673120143]
    | 17 => ![1076814983356,93910452978,20150799349,673120143]
    | 18 => ![1044333559139,93167687902,22880613830,596711425]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2862858,100334165,3946129,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 114622104, 86762330, 168250965, 168250965, 168250965, 168250965, 86762330, 86762330, 86762330, 86762330, 67388104, 123213799, 119726616, 148117535, 162860960],[5961432, 5961432, 5961432, 5961432, 5961432, 5961432, 5961432, 7242730, 5027107, 5027107, 3422406, 4586921, 2266637, 2266637, 2266637, 2266637, 4586921, 4586921, 4586921, 4586921, 5969679, 3178161, 3275780, 2601856, 2356380]⟩,
⟨66736,115230000848,20174895541,128310011,3035499,94698049,4184339,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 123213799, 119726616, 148042798, 162860960],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 3464368, 4641252, 2266637, 2266637, 2266637, 2266637, 4641252, 4641252, 4641252, 4641252, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,115230000848,20174895541,128310011,3035499,94698049,4184339,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002778, 123213798, 119726616, 148042798, 162860960],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 3464368, 4641252, 2266637, 2266637, 2266637, 2266637, 4641252, 4641252, 4641252, 4641252, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 131289819, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72708836, 123213798, 119726616, 149149538, 162860960],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3379230, 3379230, 2965102, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5518623, 3178161, 3275780, 2584673, 2356380]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 96374955, 136118666, 136118666, 140966821, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 75797966, 123213798, 119726616, 149748702, 162860960],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4113465, 2859081, 2859081, 2752635, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5283568, 3178161, 3275780, 2574697, 2356380]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 128601524, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 71850668, 123213798, 119726616, 148983089, 162860960],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 3027339, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5586924, 3178161, 3275780, 2587444, 2356380]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 135776939, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74141231, 123213798, 119726616, 149427364, 162860960],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 2866583, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5404619, 3178161, 3275780, 2580047, 2356380]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 125277070, 94506413, 177518802, 177518802, 177518802, 177518802, 94506413, 94506413, 94506413, 94506413, 70789423, 124751649, 121344115, 148777251, 163468830],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 3120403, 4194016, 2144633, 2144633, 2144633, 2144633, 4194016, 4194016, 4194016, 4194016, 5671389, 3135111, 3230500, 2590872, 2346259]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 100870191, 136118666, 136118666, 143887914, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 76730448, 123213798, 119726616, 149929565, 162860960],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3923474, 2859081, 2859081, 2688500, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5219076, 3178161, 3275780, 2571686, 2356380]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423393, 83182166, 118450550, 118450550, 132393890, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 73061282, 123213798, 119726616, 149217898, 162860960],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3311502, 3311502, 2940861, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5490572, 3178161, 3275780, 2583535, 2356380]⟩,
⟨48940,94191242027,14610160894,0,0,0,0,[87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 70062265, 99767946, 99767946, 123868323, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 70339718, 123213798, 119726616, 148690026, 162860960],[4535670, 4535670, 4535670, 4535670, 4535670, 4535670, 4535670, 5729263, 3970060, 3970060, 3159839, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5707181, 3178161, 3275780, 2592324, 2356380]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 136348997, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74323846, 123213798, 119726616, 149462783, 162860960],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3068879, 3068879, 2854023, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5390085, 3178161, 3275780, 2579458, 2356380]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 134764751, 99390832, 186693589, 186693589, 186693589, 186693589, 99390832, 99390832, 99390832, 99390832, 73818117, 124833745, 122945375, 149364693, 163955026],[3526811, 3526811, 3526811, 3526811, 3526811, 3526811, 3526811, 4582858, 3166063, 3166063, 2888807, 3985999, 2033841, 2033841, 2033841, 2033841, 3985999, 3985999, 3985999, 3985999, 5430335, 3132813, 3185675, 2581091, 2338164]⟩,
⟨65075,99464435597,27292048504,0,0,0,0,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 138831578, 105087507, 216340661, 216340661, 202924354, 216340661, 105087507, 105087507, 105087507, 105087507, 75116345, 130524274, 128119629, 149616495, 164163430],[3253271, 3253271, 3253271, 3253271, 3253271, 3253271, 3253271, 4265591, 2937261, 2937261, 2799516, 3753861, 1727381, 1727381, 1837843, 1727381, 3753861, 3753861, 3753861, 3753861, 5330709, 2981910, 3040829, 2576898, 2334694]⟩]
private theorem success : checkAll pk2_28_20_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_20_20_0 lg mn ≤ 107218756002679912 := by decide +kernel
theorem cert : Cert pk2_28_20_20_0 ![5000000000000,1490000000000,0,0] 107218756002679912 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_20_20_0 107218756002679912 ≤ 109748609213516962 := by decide +kernel
end pk2_28_20_20_0_v

namespace pk2_28_20_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190777137354,0,0,486834299],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112529034166,19872905627,0,192317659],
![0,0,0,0],
![0,0,0,0],
![1606208902162,21272709765,1150124574,369774009],
![0,76515555926,3606596981,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1978075671509,387027065790,0,438365889],
![4479647004648,0,76645417272,1104300314],
![42327724823549,0,0,0],
![0,894131657231,27215993622,0],
![16794677047302,0,24018763682,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127715154877,99489087252,27299725075,481487609]
  | some i => match i.val with
    | 1 => ![440573141267,115258436239,20180813487,406453582]
    | 3 => ![415824980403,115258436239,20180813487,432268157]
    | 4 => ![415824980403,115258436239,20180813487,432268009]
    | 5 => ![973087188980,91538485858,20150799321,673120143]
    | 7 => ![1171494029037,91538485858,20150799321,673120143]
    | 9 => ![917969357935,91538485858,20150799321,673120143]
    | 10 => ![1065086339039,93642246451,20177423181,673120143]
    | 12 => ![849808473277,93085122034,21522435598,648210777]
    | 13 => ![1231384904178,91538485858,20150799321,673120143]
    | 15 => ![995723882083,92056123420,20150799321,673120143]
    | 16 => ![820924967150,94214628116,20150799321,673120143]
    | 17 => ![1076814967374,93910452978,20150799321,673120143]
    | 18 => ![1044333548093,93167687902,22880629966,596711425]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2862858,100334165,3946129,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 114622104, 86762330, 168250965, 168250965, 168250965, 168250965, 86762330, 86762330, 86762330, 86762330, 67388104, 123213798, 119726616, 154422962, 169722927],[5961432, 5961432, 5961432, 5961432, 5961432, 5961432, 5961432, 7242730, 5027107, 5027107, 3422406, 4586921, 2266637, 2266637, 2266637, 2266637, 4586921, 4586921, 4586921, 4586921, 5969679, 3178161, 3275780, 2496871, 2242129]⟩,
⟨66736,115230000848,20174895541,128310011,3035499,94698049,4184339,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833847, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 123213798, 119726616, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 3464368, 4641252, 2266637, 2266637, 2266637, 2266637, 4641252, 4641252, 4641252, 4641252, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,115230000848,20174895541,128310011,3035499,94698049,4184339,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 123213798, 119726616, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 3464368, 4641252, 2266637, 2266637, 2266637, 2266637, 4641252, 4641252, 4641252, 4641252, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 131289819, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72708836, 123213798, 119726616, 155454965, 169722927],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3379230, 3379230, 2965102, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5518623, 3178161, 3275780, 2479689, 2242129]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 96374955, 136118666, 136118666, 140966821, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 75797966, 123213798, 119726616, 156054129, 169722927],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4113465, 2859081, 2859081, 2752635, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5283568, 3178161, 3275780, 2469713, 2242129]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 128601524, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 71850668, 123213799, 119726616, 155288516, 169722927],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 3027339, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5586924, 3178161, 3275780, 2482460, 2242129]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 135776939, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74141231, 123213798, 119726616, 155732791, 169722927],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 2866583, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5404619, 3178161, 3275780, 2475063, 2242129]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 125277070, 94506413, 177518802, 177518802, 177518802, 177518802, 94506413, 94506413, 94506413, 94506413, 70789423, 124751649, 121344115, 155082678, 170330797],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 3120403, 4194016, 2144633, 2144633, 2144633, 2144633, 4194016, 4194016, 4194016, 4194016, 5671389, 3135111, 3230500, 2485887, 2232008]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 100870191, 136118666, 136118666, 143887914, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 76730448, 123213799, 119726616, 156234992, 169722927],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3923474, 2859081, 2859081, 2688500, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5219076, 3178161, 3275780, 2466701, 2242129]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423393, 83182166, 118450550, 118450550, 132393890, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 73061282, 123213798, 119726616, 155523325, 169722927],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3311502, 3311502, 2940861, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5490572, 3178161, 3275780, 2478550, 2242129]⟩,
⟨48940,94191242027,14610160894,0,0,0,0,[87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 70062265, 99767946, 99767946, 123868323, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 70339718, 123213798, 119726616, 154995454, 169722927],[4535670, 4535670, 4535670, 4535670, 4535670, 4535670, 4535670, 5729263, 3970060, 3970060, 3159839, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5707181, 3178161, 3275780, 2487339, 2242129]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 136348997, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74323846, 123213799, 119726616, 155768210, 169722927],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3068879, 3068879, 2854023, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5390085, 3178161, 3275780, 2474473, 2242129]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 134764751, 99390832, 186693589, 186693589, 186693589, 186693589, 99390832, 99390832, 99390832, 99390832, 73818117, 124833745, 122945375, 155670120, 170816993],[3526811, 3526811, 3526811, 3526811, 3526811, 3526811, 3526811, 4582858, 3166063, 3166063, 2888807, 3985999, 2033841, 2033841, 2033841, 2033841, 3985999, 3985999, 3985999, 3985999, 5430335, 3132813, 3185675, 2476106, 2225562]⟩,
⟨65075,99464435597,27292048504,0,0,0,0,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 138831578, 105087507, 216340661, 216340661, 216340661, 216340661, 105087507, 105087507, 105087507, 105087507, 75116345, 130524274, 128119629, 155921922, 171025397],[3253271, 3253271, 3253271, 3253271, 3253271, 3253271, 3253271, 4265591, 2937261, 2937261, 2799516, 3753861, 1727381, 1727381, 1727381, 1727381, 3753861, 3753861, 3753861, 3753861, 5330709, 2981910, 3040829, 2471914, 2223046]⟩]
private theorem success : checkAll pk2_28_20_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_20_4_0 lg mn ≤ 109225466225813636 := by decide +kernel
theorem cert : Cert pk2_28_20_4_0 ![5000000000000,1490000000000,0,0] 109225466225813636 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_20_4_0 109225466225813636 ≤ 111755319436650686 := by decide +kernel
end pk2_28_20_4_0_v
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

namespace pk2_28_24_0_0_v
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
![722334130087,20758722799,2950511670,671717824],
![0,51755418924,4316423198,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219713069153,275416285239,0,1687186503],
![4093671169650,125216437613,68063271747,0],
![0,0,0,166499371],
![42880160894602,700383084813,35014862280,0],
![16794677047302,201542737285,22607335353,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2077245383840,133978641359,20816838539,418811905]
  | some i => match i.val with
    | 1 => ![440573468958,117533265475,19865305369,406453924]
    | 3 => ![440573468958,117533265475,19865305369,406453924]
    | 4 => ![440573468958,117533265475,19865305369,406453924]
    | 5 => ![1873930394791,115285693525,20012602248,456042760]
    | 7 => ![1890046952036,115285693525,20012602248,451529792]
    | 9 => ![1726548253273,115285693525,21031481120,497318467]
    | 10 => ![2050676409716,116208541302,20521026240,430046357]
    | 12 => ![1942990987065,117121847589,23672087280,438673604]
    | 13 => ![2458002111808,115285693525,20012602248,451529792]
    | 15 => ![1968426998614,115285693525,20012602248,451529792]
    | 16 => ![2280150285881,120098213879,22816986447,370257952]
    | 17 => ![2124629121788,117280330988,21261054204,398779488]
    | 18 => ![2448589101497,123432901313,28577003954,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,115257251594,11802480993,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 115463910, 112405108, 156398788, 169919892],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3082557, 4040436, 2169015, 2169015, 2169015, 2169015, 4040436, 4040436, 4040436, 4040436, 5339917, 3395109, 3499476, 2463974, 2238850]⟩,
⟨49888,115257251594,9727195571,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 115463910, 112405108, 156447458, 169919892],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3060552, 4040436, 2155859, 2155859, 2155859, 2155859, 4040436, 4040436, 4040436, 4040436, 5322563, 3395109, 3499476, 2463164, 2238850]⟩,
⟨53272,115257251594,12874577904,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102844, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 115463910, 113606328, 155953712, 171051708],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3283786, 4040436, 2311822, 2311822, 2311822, 2311822, 4040436, 4040436, 4040436, 4040436, 5520240, 3395109, 3457717, 2471385, 2222728]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 135249522, 99931267, 187447242, 187447242, 187447242, 187447242, 99931267, 99931267, 99931267, 99931267, 77735084, 116295914, 113004520, 156932539, 170484672],[2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2878163, 3963157, 2024740, 2024740, 2024740, 2024740, 3963157, 3963157, 3963157, 3963157, 5149595, 3371818, 3478638, 2455087, 2229575]⟩,
⟨51784,117092965087,9759480826,0,0,0,0,[131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 129997308, 111264494, 180168006, 180168006, 180168006, 180168006, 111264494, 111264494, 111264494, 111264494, 76058452, 117289634, 116719894, 156607342, 171592685],[2963992, 2963992, 2963992, 2963992, 2963992, 2963992, 2963992, 2963992, 2963992, 2963992, 2993480, 3539128, 2112642, 2112642, 2112642, 2112642, 3539128, 3539128, 3539128, 3539128, 5265552, 3344000, 3359949, 2460502, 2216195]⟩,
⟨46746,115257251594,7683129082,0,0,0,0,[134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 155116238, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84077013, 115463910, 112405108, 158162612, 169919892],[2898675, 2898675, 2898675, 2898675, 2898675, 2898675, 2898675, 2898675, 2898675, 2898675, 2485328, 4040436, 2063056, 2063056, 2063056, 2063056, 4040436, 4040436, 4040436, 4040436, 4746599, 3395109, 3499476, 2434607, 2238850]⟩,
⟨49416,115257251594,9566948544,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 115463910, 112405108, 156684156, 169919892],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2966241, 4040436, 2091879, 2091879, 2091879, 2091879, 4040436, 4040436, 4040436, 4040436, 5238162, 3395109, 3499476, 2459223, 2238850]⟩,
⟨48940,120068617220,9227381767,0,0,0,0,[154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 146441770, 108189317, 202958985, 202924354, 202958985, 202958985, 108189317, 108189317, 108189317, 108189317, 81307916, 119082004, 115711758, 157625521, 172435381],[2501727, 2501727, 2501727, 2501727, 2501727, 2501727, 2501727, 2501727, 2501727, 2501727, 2632428, 3646031, 1837558, 1837843, 1837558, 1837558, 3646031, 3646031, 3646031, 3646031, 4911260, 3293825, 3388171, 2443549, 2206019]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 138856464, 102592601, 192446234, 192446234, 192446234, 192446234, 102592601, 102592601, 102592601, 102592601, 78886505, 117193791, 113876986, 157155867, 171306728],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2798970, 3850676, 1964374, 1964374, 1964374, 1964374, 3850676, 3850676, 3850676, 3850676, 5069962, 3346683, 3448309, 2451369, 2219649]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 128903846, 202924354, 214344946, 214344946, 214344946, 128903846, 128903846, 128903846, 128903846, 83930453, 123564836, 122502606, 158134185, 172856377],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2492973, 3018876, 1837843, 1743813, 1743813, 1743813, 3018876, 3018876, 3018876, 3018876, 4755314, 3168334, 3198070, 2435080, 2200935]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 136545386, 100887403, 189243227, 189243227, 189243227, 189243227, 100887403, 100887403, 100887403, 100887403, 78148754, 116618494, 113317970, 157012774, 170780012],[2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2849712, 3922746, 2003053, 2003053, 2003053, 2003053, 3922746, 3922746, 3922746, 3922746, 5120985, 3362788, 3467742, 2453751, 2226009]⟩]
private theorem success : checkAll pk2_28_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_0_0 lg mn ≤ 116995867597465070 := by decide +kernel
theorem cert : Cert pk2_28_24_0_0 ![5000000000000,1490000000000,0,0] 116995867597465070 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_0_0 116995867597465070 ≤ 119525720808302120 := by decide +kernel
end pk2_28_24_0_0_v

namespace pk2_28_24_24_0_v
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
![148149444228,48213762184,0,764476548],
![0,0,5071722837,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,417868743544,0,366427974],
![3491344688470,0,60280989657,1752865759],
![0,0,0,0],
![41655117377370,723282897611,39347034344,0],
![16137207159945,184814772183,22075404899,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2077245399821,133978641359,20816838539,422715013]
  | some i => match i.val with
    | 1 => ![440573480004,116656456417,19865305369,406453924]
    | 3 => ![440573480004,116656456417,19865305369,406453924]
    | 4 => ![440573480004,116656456417,19865305369,406453924]
    | 5 => ![1873930410772,116178204674,20459675645,456042760]
    | 7 => ![1890046968017,116178204674,20459675645,451529008]
    | 9 => ![1726548264318,116178204674,21031481146,497319209]
    | 10 => ![2050676425697,116208541302,20521026266,436137849]
    | 12 => ![1908086623070,118579489301,24094212749,446477000]
    | 13 => ![2457467668710,116178204674,20459675645,439235235]
    | 15 => ![1968427014595,116178204674,20459675645,439235235]
    | 16 => ![2292055553502,120333906946,22936117641,368274868]
    | 17 => ![2124629137769,117280330988,21261054230,398779496]
    | 18 => ![2448589112542,123432901313,26791006776,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358207, 100432974, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358207, 100432974, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,116149548592,11604538870,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816083, 91816083, 91816083, 70925659, 103936882, 101169100, 150093361, 163554554],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 4018410, 4329874, 2846612, 2846612, 2846612, 2846612, 4329874, 4329874, 4329874, 4329874, 5660546, 3793860, 3910840, 2568959, 2344832]⟩,
⟨49888,116149548592,9533881088,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816083, 91816083, 91816083, 71176589, 103936882, 101169100, 150142031, 163554554],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3985187, 4329874, 2822693, 2822693, 2822693, 2822693, 4329874, 4329874, 4329874, 4329874, 5640574, 3793860, 3910840, 2568148, 2344832]⟩,
⟨53272,116149548592,12686470180,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 103936882, 101843238, 149648285, 164189741],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 4349086, 4329874, 3079899, 3079899, 3079899, 3079899, 4329874, 4329874, 4329874, 4329874, 5856888, 3793860, 3882348, 2576369, 2334256]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619600, 107244501, 92036715, 148634063, 148634063, 148634063, 148634063, 92036715, 92036715, 92036715, 92036715, 73677538, 103994858, 101241430, 150627112, 163622705],[2804171, 2804171, 2804171, 2804171, 2804170, 2804170, 2804170, 2804170, 2804170, 2804171, 3678876, 4318732, 2593256, 2593256, 2593256, 2593256, 4318732, 4318732, 4318732, 4318732, 5441524, 3791845, 3907783, 2560072, 2343697]⟩,
⟨51784,118550257049,9434327945,0,0,0,0,[128980942, 128980942, 128980942, 128980942, 128980942, 128980942, 128980942, 128980942, 128980942, 128980942, 100289883, 101940098, 138995404, 138995404, 138995404, 138995404, 101940098, 101940098, 101940098, 101940098, 71457458, 108525960, 105454471, 150196508, 164643478],[3016718, 3016718, 3016718, 3016718, 3016718, 3016718, 3016718, 3016718, 3016718, 3016718, 3948001, 3878254, 2795919, 2795919, 2795919, 2795919, 3878254, 3878254, 3878254, 3878254, 5618220, 3634328, 3741104, 2567241, 2326701]⟩,
⟨46746,116149548592,7490758560,0,0,0,0,[138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 127085146, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816083, 91816082, 91816083, 80011144, 103936882, 101169100, 151855571, 163554554],[2813270, 2813270, 2813270, 2813270, 2813270, 2813270, 2813270, 2813270, 2813270, 2813270, 3069788, 4329874, 2205657, 2205657, 2205657, 2205657, 4329874, 4329874, 4329874, 4329874, 4992181, 3793860, 3910840, 2539618, 2344832]⟩,
⟨49416,116149548592,9374748573,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 103936882, 101169100, 150378729, 163554554],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 3823614, 4329874, 2706365, 2706365, 2706365, 2706365, 4329874, 4329874, 4329874, 4329874, 5543446, 3793860, 3910840, 2564207, 2344832]⟩,
⟨48940,120304253734,9178366776,0,0,0,0,[154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 119017404, 100723194, 164950557, 164950557, 164950557, 164950557, 100723194, 100723194, 100723194, 100723194, 77435728, 107120842, 104089120, 151356046, 165603170],[2488328, 2488328, 2488328, 2488328, 2488328, 2488328, 2488328, 2488328, 2488328, 2488328, 3295634, 3929687, 2321589, 2321589, 2321589, 2321589, 3929687, 3929687, 3929687, 3929687, 5170299, 3683175, 3788568, 2547935, 2310723]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 110851443, 94698049, 153633055, 153633055, 153633055, 153633055, 94698049, 94698049, 94698049, 94698049, 74828959, 105088087, 102113896, 150850440, 164444761],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 3553487, 4184339, 2510023, 2510023, 2510023, 2510023, 4184339, 4184339, 4184339, 4184339, 5350585, 3753840, 3870909, 2556353, 2330010]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 114586374, 175531767, 175531767, 175531767, 175531767, 114586374, 114586374, 114586374, 114586374, 79872907, 111797983, 108633889, 151828758, 165994410],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 3081910, 3423648, 2168628, 2168628, 2168628, 2168628, 3423648, 3423648, 3423648, 3423648, 5001741, 3520582, 3630576, 2540064, 2304209]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 108540365, 92992851, 150430048, 150430048, 150430048, 150430048, 92992851, 92992851, 92992851, 92992851, 74091208, 104512790, 101554880, 150707347, 163918044],[2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 3633828, 4270449, 2563353, 2563353, 2563353, 2563353, 4270449, 4270449, 4270449, 4270449, 5408600, 3773840, 3894535, 2558736, 2338780]⟩]
private theorem success : checkAll pk2_28_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_24_0 lg mn ≤ 112489078938806887 := by decide +kernel
theorem cert : Cert pk2_28_24_24_0 ![5000000000000,1490000000000,0,0] 112489078938806887 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_24_0 112489078938806887 ≤ 115018932149643937 := by decide +kernel
end pk2_28_24_24_0_v

namespace pk2_28_24_8_0_v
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
![148149444228,44529156684,0,177215679],
![0,3684605501,5071722837,587260869],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,417868743544,61827252601,2053956365],
![3491344688470,0,0,0],
![43743093049890,0,0,0],
![0,707447443657,42997690249,0],
![16794677047302,200650226137,23055738560,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2077245383840,133978641359,20816838539,422715013]
  | some i => match i.val with
    | 1 => ![440573468958,116668983848,19865305369,406549862]
    | 3 => ![440573468958,116668983848,19865305369,406549862]
    | 4 => ![440573468958,116668983848,19865305369,406549862]
    | 5 => ![1873930394791,116178204674,20459675620,456042760]
    | 7 => ![1890046952036,116178204674,20459675620,451529008]
    | 9 => ![1726548253273,116178204674,21260722683,497318467]
    | 10 => ![2050676409716,116208541302,20521026241,436137849]
    | 12 => ![1894848805265,119132314789,23829734361,450184254]
    | 13 => ![2457467652729,116178204674,20459675620,439235235]
    | 15 => ![1968426998614,116178204674,20459675620,439235235]
    | 16 => ![2292055542457,120333906946,22936118103,368274868]
    | 17 => ![2124629121788,117280330988,21261054205,398778898]
    | 18 => ![2448589101497,123432901313,28026671719,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 102255960, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3864904, 2498116, 2242129]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772199, 80772199, 80772198, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 102255960, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3864904, 2498116, 2242129]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358207, 102255960, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3864904, 2498116, 2242129]⟩,
⟨53888,116149548592,11604538870,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816083, 91816082, 70925659, 103936882, 102992086, 156398788, 170416521],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 4018410, 4329874, 2846612, 2846612, 2846612, 2846612, 4329874, 4329874, 4329874, 4329874, 5660546, 3793860, 3833792, 2463974, 2230581]⟩,
⟨49888,116149548592,9533881088,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 103936882, 102992086, 156447458, 170416521],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3985187, 4329874, 2822693, 2822693, 2822693, 2822693, 4329874, 4329874, 4329874, 4329874, 5640574, 3793860, 3833792, 2463164, 2230581]⟩,
⟨53272,116149548592,12686470180,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 103936882, 103936882, 155953712, 171051708],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 4349086, 4329874, 3079899, 3079899, 3079899, 3079899, 4329874, 4329874, 4329874, 4329874, 5856888, 3793860, 3793860, 2471385, 2222728]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619601, 138619601, 138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 107244501, 92036715, 148634063, 148634063, 148634063, 148634063, 92036715, 92036715, 92036715, 92036715, 73677538, 103994858, 103064416, 156932539, 170484672],[2804170, 2804170, 2804171, 2804171, 2804171, 2804171, 2804170, 2804170, 2804170, 2804170, 3678876, 4318732, 2593256, 2593256, 2593256, 2593256, 4318732, 4318732, 4318732, 4318732, 5441524, 3791845, 3830735, 2455087, 2229575]⟩,
⟨51784,119102949890,9311010399,0,0,0,0,[128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 99644229, 103936882, 138100568, 138100568, 138100568, 138100568, 103936882, 103936882, 103936882, 103936882, 71251350, 109582461, 106965650, 156461959, 171472358],[3041767, 3041767, 3041767, 3041767, 3041767, 3041767, 3041767, 3041767, 3041767, 3041767, 3975289, 3793860, 2815566, 2815566, 2815566, 2815566, 3793860, 3793860, 3793860, 3793860, 5634624, 3597601, 3688570, 2462922, 2217648]⟩,
⟨46746,116149548592,7490758560,0,0,0,0,[138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 127085146, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80011144, 103936882, 102992086, 158160998, 170416521],[2813270, 2813270, 2813270, 2813270, 2813270, 2813270, 2813270, 2813270, 2813270, 2813270, 3069788, 4329874, 2205657, 2205657, 2205657, 2205657, 4329874, 4329874, 4329874, 4329874, 4992181, 3793860, 3833792, 2434634, 2230581]⟩,
⟨49416,116149548592,9374748573,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816083, 91816083, 72396943, 103936882, 102992086, 156684156, 170416521],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 3823614, 4329874, 2706365, 2706365, 2706365, 2706365, 4329874, 4329874, 4329874, 4329874, 5543446, 3793860, 3833792, 2459223, 2230581]⟩,
⟨48940,120304253734,9178366776,0,0,0,0,[154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 119017404, 100723194, 164950557, 164950557, 164950557, 164950557, 100723194, 100723194, 100723194, 100723194, 77435728, 108996925, 105912106, 157661473, 172465137],[2488328, 2488328, 2488328, 2488328, 2488328, 2488328, 2488328, 2488328, 2488328, 2488328, 3295634, 3929687, 2321589, 2321589, 2321589, 2321589, 3929687, 3929687, 3929687, 3929687, 5170299, 3617956, 3725195, 2442951, 2205660]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 110851443, 94698049, 153633055, 153633055, 153633055, 153633055, 94698049, 94698049, 94698049, 94698049, 74828959, 106043148, 103936882, 157155867, 171306728],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 3553487, 4184339, 2510023, 2510023, 2510023, 2510023, 4184339, 4184339, 4184339, 4184339, 5350585, 3720639, 3793860, 2451369, 2219649]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 114586374, 175531767, 175531767, 175531767, 175531767, 114586374, 114586374, 114586374, 114586374, 79872907, 115173299, 111913677, 158134185, 172856377],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 3081910, 3423648, 2168628, 2168628, 2168628, 2168628, 3423648, 3423648, 3423648, 3423648, 5001741, 3403244, 3516560, 2435080, 2200935]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 108540365, 92992851, 150430048, 150430048, 150430048, 150430048, 92992851, 92992851, 92992851, 92992851, 74091208, 106388872, 103377866, 157012774, 170780012],[2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 3633828, 4270449, 2563353, 2563353, 2563353, 2563353, 4270449, 4270449, 4270449, 4270449, 5408600, 3708621, 3817487, 2453751, 2226009]⟩]
private theorem success : checkAll pk2_28_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_8_0 lg mn ≤ 114582934861270809 := by decide +kernel
theorem cert : Cert pk2_28_24_8_0 ![5000000000000,1490000000000,0,0] 114582934861270809 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_8_0 114582934861270809 ≤ 117112788072107859 := by decide +kernel
end pk2_28_24_8_0_v

namespace pk2_28_28_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190777137354,0,0,486834299],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,192317659],
![112529034166,19872905627,0,0],
![0,0,0,480857757],
![0,0,0,0],
![536426603327,52856755264,1506885168,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620792060182,301333327672,0,1778659611],
![3491344688469,116659235983,66502345728,0],
![43743093049890,0,0,9840734],
![0,908097669792,40608901550,0],
![16794677047302,0,24018763682,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127715154878,95413649644,28065771500,481490825]
  | some i => match i.val with
    | 1 => ![440573141268,115258436239,20180813487,406453582]
    | 3 => ![415824980404,115258436239,20180813487,432268157]
    | 4 => ![415824980404,115258436239,20180813487,432268157]
    | 5 => ![973087188981,91538485858,20150799323,755536052]
    | 7 => ![1171494029038,91538485858,20150799323,755536052]
    | 9 => ![917969357936,91538485858,20150799323,755536052]
    | 10 => ![1065086339040,93642246451,20177423181,755536052]
    | 12 => ![849808473278,93085122034,21522435570,707853443]
    | 13 => ![1231384904179,91538485858,20150799323,755536052]
    | 15 => ![995723882084,92056123420,20150799323,755536052]
    | 16 => ![820924967151,95435179739,20150799323,755536052]
    | 17 => ![1076814967375,93910452978,20150799323,755536052]
    | 18 => ![1044333548094,93167687902,22880629938,660649220]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2862858,100334165,3946129,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 103705392, 103936882, 154422962, 169722927],[5961432, 5961432, 5961432, 5961432, 5961432, 5961432, 5961432, 7242730, 5027107, 5027107, 6455314, 5295655, 2843250, 2843250, 2843250, 2843250, 5295655, 5295655, 5295655, 5295655, 6643332, 3803644, 3793860, 2496871, 2242129]⟩,
⟨66736,115230000848,20174895541,128310011,3035499,94698049,4184339,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 103936882, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,115230000848,20174895541,128310011,3035499,94698049,4184339,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353501, 103358206, 103936882, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 103936882, 103936882, 155454965, 169722927],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3379230, 3379230, 5054315, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6090246, 3793860, 3793860, 2479689, 2242129]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003973, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 96374955, 136118666, 136118666, 88789750, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 69148688, 103936882, 103936882, 156054129, 169722927],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4113465, 2859081, 2859081, 4482699, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5809905, 3793860, 3793860, 2469713, 2242129]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 103936882, 103936882, 155288516, 169722927],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 5240239, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6172392, 3793860, 3793860, 2482460, 2242129]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 67491953, 106964169, 103936882, 155732791, 169722927],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 4774972, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5960255, 3688621, 3793860, 2475063, 2242129]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 82819159, 155565717, 155565717, 155565717, 155565717, 82819159, 82819159, 82819159, 82819159, 64140145, 106770044, 105554381, 155082678, 170330797],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 5487490, 4821396, 2477845, 2477845, 2477845, 2477845, 4821396, 4821396, 4821396, 4821396, 6281322, 3695370, 3737630, 2485887, 2232008]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 100870191, 136118666, 136118666, 91710842, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70081170, 103936882, 103936882, 156234992, 169722927],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3923474, 2859081, 2859081, 4335188, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5727759, 3793860, 3793860, 2466701, 2242129]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423393, 83182166, 118450550, 118450550, 80216818, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66412004, 104926135, 103936882, 155523325, 169722927],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3311502, 3311502, 4977956, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6058261, 3759470, 3793860, 2478550, 2242129]⟩,
⟨48940,94191242027,14610160894,0,0,0,0,[87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 70062265, 99767946, 99767946, 71691251, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 63690440, 106364851, 103936882, 154995454, 169722927],[4535670, 4535670, 4535670, 4535670, 4535670, 4535670, 4535670, 5729263, 3970060, 3970060, 5599612, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6327481, 3709456, 3793860, 2487339, 2242129]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 106964169, 103936882, 155768210, 169722927],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3068879, 3068879, 4740956, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5943682, 3688621, 3793860, 2474473, 2242129]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 82587679, 87703578, 164740504, 164740504, 164740504, 164740504, 87703578, 87703578, 87703578, 87703578, 67168839, 107050439, 107155641, 155670120, 170816993],[3526811, 3526811, 3526811, 3526811, 3526811, 3526811, 3526811, 4582858, 3166063, 3166063, 4835161, 4537549, 2325086, 2325086, 2325086, 2325086, 4537549, 4537549, 4537549, 4537549, 5989578, 3685622, 3681965, 2476106, 2225562]⟩,
⟨65075,95389975859,28057911122,0,0,0,0,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 86654507, 104941751, 189891391, 189891391, 189891391, 189891391, 104941751, 104941751, 104941751, 104941751, 68467067, 110668682, 113233034, 155921922, 171025397],[3253271, 3253271, 3253271, 3253271, 3253271, 3253271, 3253271, 4265591, 2937261, 2937261, 4593332, 3758928, 1995226, 1995226, 1995226, 1995226, 3758928, 3758928, 3758928, 3758928, 5871762, 3559840, 3470694, 2471914, 2223046]⟩]
private theorem success : checkAll pk2_28_28_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_12_0 lg mn ≤ 105399354381927786 := by decide +kernel
theorem cert : Cert pk2_28_28_12_0 ![5000000000000,1490000000000,0,0] 105399354381927786 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_12_0 105399354381927786 ≤ 107929207592764836 := by decide +kernel
end pk2_28_28_12_0_v

namespace pk2_28_28_24_0_v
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
![399624929975,57294718802,5629950297,91551637],
![0,0,0,543586176],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2573464816112,418401910223,60721562263,427640866],
![3491344688470,0,0,1661669667],
![0,0,0,0],
![41655117377370,908091102520,61422439242,0],
![16137207159945,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1614408346265,130335192439,21501685489,438855811]
  | some i => match i.val with
    | 1 => ![440573157249,121082151245,18866505302,406453803]
    | 3 => ![415824991449,121082151245,18866505302,430989624]
    | 4 => ![415824991449,121082151245,18866505302,430989624]
    | 5 => ![1429690480114,106286510445,18836491164,554201872]
    | 7 => ![1449139955968,106286510445,18836491164,554201872]
    | 9 => ![1330170159628,106384223470,18836491164,554201872]
    | 10 => ![1564668551098,106286510445,18836491164,554201872]
    | 12 => ![1379669216412,107209375287,21750281228,519002130]
    | 13 => ![1850920727897,106286510445,18836491164,554201872]
    | 15 => ![1485833518911,106286510445,18836491164,554201872]
    | 16 => ![1651897637316,108606581077,19886586826,505836746]
    | 17 => ![1604993389297,107028750909,19321936243,529696711]
    | 18 => ![1736811684771,109914493087,24997985022,406507706]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103358207, 100432974, 148117535, 162860960],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 6218380, 5102318, 3653851, 3653851, 3653851, 3653851, 5102318, 5102318, 5102318, 5102318, 6643332, 3818318, 3941953, 2601856, 2356380]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 103936882, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 103358207, 100432974, 149632553, 162860960],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3793860, 3372718, 3372718, 4460863, 4523276, 2591131, 2591131, 2591131, 2591131, 4523276, 4523276, 4523276, 4523276, 5864249, 3818318, 3941953, 2576631, 2356380]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 103936882, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986220, 87986220, 87986220, 68852676, 103358206, 100432974, 149691288, 162860960],[3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3793860, 3328442, 3328442, 4412959, 4523276, 2564797, 2564797, 2564797, 2564797, 4523276, 4523276, 4523276, 4523276, 5836768, 3818318, 3941953, 2575653, 2356380]⟩,
⟨53272,106357917379,14750672421,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986220, 87986220, 67000355, 103358207, 100432974, 149332014, 162860960],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 4729284, 4523276, 2759184, 2759184, 2759184, 2759184, 4523276, 4523276, 4523276, 4523276, 6004868, 3818318, 3941953, 2581635, 2356380]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 103358207, 100432974, 150040170, 162860960],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3793860, 3065443, 3065443, 4137532, 4523276, 2408373, 2408373, 2408373, 2408373, 4523276, 4523276, 4523276, 4523276, 5682372, 3818318, 3941953, 2569844, 2356380]⟩,
⟨51784,107182871207,11970633882,0,0,0,0,[112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 103553878, 112196002, 112196002, 86782452, 94698049, 144693891, 144693891, 144693891, 144693891, 94698049, 94698049, 94698049, 94698049, 67771040, 105713113, 103868634, 149481495, 164051697],[3506745, 3506745, 3506745, 3506745, 3506745, 3506745, 3506745, 3810048, 3506745, 3506745, 4585724, 4184339, 2670804, 2670804, 2670804, 2670804, 4184339, 4184339, 4184339, 4184339, 5934927, 3732112, 3796745, 2579146, 2336554]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 103936882, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986221, 75108275, 103358207, 100432974, 150904616, 162860960],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3793860, 3065443, 3065443, 3591183, 4523276, 2316246, 2316246, 2316246, 2316246, 4523276, 4523276, 4523276, 4523276, 5331267, 3818318, 3941953, 2555451, 2356380]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 103936882, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986220, 87986220, 87986220, 69423985, 103358206, 100432974, 149802098, 162860960],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3793860, 3244909, 3244909, 4322583, 4523276, 2515114, 2515114, 2515114, 2515114, 4523276, 4523276, 4523276, 4523276, 5784921, 3818318, 3941953, 2573808, 2356380]⟩,
⟨48940,108579741748,11617194436,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 104632289, 101670998, 150303591, 164027453],[2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 3156529, 2898267, 2898267, 3957717, 4332573, 2290267, 2290267, 2290267, 2290267, 4332573, 4332573, 4332573, 4332573, 5574279, 3769686, 3889628, 2565458, 2336958]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 113693081, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 103947198, 101005296, 150161946, 163400214],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3454702, 2982013, 2982013, 4054406, 4435116, 2353774, 2353774, 2353774, 2353774, 4435116, 4435116, 4435116, 4435116, 5632402, 3793502, 3917764, 2567817, 2347402]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 104301572, 173737043, 173737043, 173737043, 173737043, 104301572, 104301572, 104301572, 104301572, 73331629, 110834353, 107697532, 150560020, 164944339],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 3784660, 3781182, 2190301, 2190301, 2190301, 2190301, 3781182, 3781182, 3781182, 3781182, 5469055, 3554081, 3663127, 2561189, 2321692]⟩,
⟨65075,130303139495,21495400113,0,0,0,0,[131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 121172708, 131285217, 131285217, 98231511, 97463269, 163783106, 163783106, 163783106, 163783106, 97463269, 97463269, 97463269, 97463269, 71425853, 106555560, 103539837, 150190378, 164638404],[2965203, 2965203, 2965203, 2965203, 2965203, 2965203, 2965203, 3235299, 2965203, 2965203, 4034998, 4067467, 2341026, 2341026, 2341026, 2341026, 4067467, 4067467, 4067467, 4067467, 5620735, 3702826, 3810641, 2567343, 2326786]⟩]
private theorem success : checkAll pk2_28_28_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_24_0 lg mn ≤ 107721436361167545 := by decide +kernel
theorem cert : Cert pk2_28_28_24_0 ![5000000000000,1490000000000,0,0] 107721436361167545 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_24_0 107721436361167545 ≤ 110251289572004595 := by decide +kernel
end pk2_28_28_24_0_v

namespace pk2_28_28_28_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190777137354,0,0,486834299],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112529034166,19872905627,0,192317659],
![0,0,0,0],
![0,0,0,415392422],
![536426603327,52856755264,2207280601,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620792060182,417999130926,0,543160991],
![3491344688469,0,63530319208,1389755707],
![41655117377370,0,0,0],
![0,908091102520,38386093562,0],
![16137207159945,0,23036345680,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127715165923,95413649644,28065771500,481490591]
  | some i => match i.val with
    | 1 => ![440573157249,118361896628,19480418055,406453582]
    | 3 => ![415824991449,118361896628,19480418055,432268157]
    | 4 => ![415824991449,118361896628,19480418055,432268157]
    | 5 => ![973087204962,91538485858,19450403915,820998833]
    | 7 => ![1154704943541,91538485858,19450403915,820998833]
    | 9 => ![917969373917,91538485858,19450403915,820998833]
    | 10 => ![1065086355020,93642246451,20177423181,772572833]
    | 12 => ![849808484323,93085122034,21522438659,714600668]
    | 13 => ![1232222371840,91538485858,19450403915,820998833]
    | 15 => ![995723898065,92056123420,19450403915,820998833]
    | 16 => ![854155820799,92915105076,19450403915,820998833]
    | 17 => ![1076814983356,93910452978,19450403915,820998833]
    | 18 => ![1044333559139,93167687902,22414952523,676886994]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118332716585,19474668164,135946600,2862858,100334165,3946129,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 103358206, 100432974, 148117535, 162860960],[5961432, 5961432, 5961432, 5961432, 5961432, 5961432, 5961432, 7242730, 5027107, 5027107, 6455314, 5295655, 2843250, 2843250, 2843250, 2843250, 5295655, 5295655, 5295655, 5295655, 6643332, 3818318, 3941953, 2601856, 2356380]⟩,
⟨66736,118332716585,19474668164,128310011,3035499,94698049,4184339,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,118332716585,19474668164,128310011,3035499,94698049,4184339,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 103358206, 100432974, 149149538, 162860960],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3379230, 3379230, 5054315, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6090246, 3818318, 3941953, 2584673, 2356380]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 95114830, 131387400, 131387400, 87970896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 68887290, 103358207, 100432974, 149698001, 162860960],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4166724, 2962959, 2962959, 4524050, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5833627, 3818318, 3941953, 2575541, 2356380]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 103358207, 100432974, 148983089, 162860960],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 5240239, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6172392, 3818318, 3941953, 2587444, 2356380]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 80404006, 151029146, 151029146, 151029146, 151029146, 80404006, 80404006, 80404006, 80404006, 67491953, 104207997, 101258714, 149427364, 163638990],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 4774972, 4965010, 2553378, 2553378, 2553378, 2553378, 4965010, 4965010, 4965010, 4965010, 5960255, 3784435, 3907053, 2580047, 2343426]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 85337962, 160188558, 160188558, 160188558, 160188558, 85337962, 85337962, 85337962, 85337962, 64140145, 105872608, 102876214, 148777251, 163468830],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 5487490, 4671619, 2400875, 2400875, 2400875, 2400875, 4671619, 4671619, 4671619, 4671619, 6281322, 3726568, 3838689, 2590872, 2346259]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 100933046, 131387400, 131387400, 91751687, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70094208, 103358207, 100432974, 149932094, 162860960],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3920817, 2962959, 2962959, 4333126, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5726721, 3818318, 3941953, 2571644, 2356380]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423393, 106423393, 106423393, 83182166, 118450550, 118450550, 80216818, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66412004, 103358207, 100432974, 149217898, 162860960],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3311502, 3311502, 4977956, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6058261, 3818318, 3941953, 2583535, 2356380]⟩,
⟨48940,92892030798,14880411143,0,0,0,0,[91292541, 91292541, 91292541, 91292541, 91292541, 91292541, 91292541, 72556492, 103319699, 103319699, 73312048, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64207837, 103358207, 100432974, 148790380, 162860960],[4356312, 4356312, 4356312, 4356312, 4356312, 4356312, 4356312, 5530748, 3819945, 3819945, 5470613, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6274374, 3818318, 3941953, 2590653, 2356380]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 103358207, 100432974, 149462783, 162860960],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3068879, 3068879, 4740956, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5943682, 3818318, 3941953, 2579458, 2356380]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 82587679, 88547673, 166326034, 166326034, 166326034, 166326034, 88547673, 88547673, 88547673, 88547673, 67168839, 106955496, 103928454, 149364693, 163955026],[3526811, 3526811, 3526811, 3526811, 3526811, 3526811, 3526811, 4582858, 3166063, 3166063, 4835161, 4494923, 2298687, 2298687, 2298687, 2298687, 4494923, 4494923, 4494923, 4494923, 5989578, 3688923, 3794216, 2581091, 2338164]⟩,
⟨65075,95389975859,28057911122,0,0,0,0,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 86654507, 104941751, 189891391, 189891391, 189891391, 189891391, 104941751, 104941751, 104941751, 104941751, 68467067, 110668682, 110554867, 149616495, 164163430],[3253271, 3253271, 3253271, 3253271, 3253271, 3253271, 3253271, 4265591, 2937261, 2937261, 4593332, 3758928, 1995226, 1995226, 1995226, 1995226, 3758928, 3758928, 3758928, 3758928, 5871762, 3559840, 3563797, 2576898, 2334694]⟩]
private theorem success : checkAll pk2_28_28_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_28_0 lg mn ≤ 103306859827014918 := by decide +kernel
theorem cert : Cert pk2_28_28_28_0 ![5000000000000,1490000000000,0,0] 103306859827014918 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_28_0 103306859827014918 ≤ 105836713037851968 := by decide +kernel
end pk2_28_28_28_0_v

namespace pk2_28_8_0_0_v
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
![722334130087,72514141721,2950511670,26761518],
![0,0,4316423198,644956307],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219713069153,439170900424,71348164668,365598154],
![5634206682068,0,0,1388711319],
![43076230816130,0,0,0],
![0,863387644523,36052336535,0],
![17341332898281,0,23422306067,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2077245518206,133978641359,20816838539,418811905]
  | some i => match i.val with
    | 1 => ![440573235201,116656456417,19865305369,406453776]
    | 3 => ![440573235201,116656456417,19865305369,406453924]
    | 4 => ![440573235201,116656456417,19865305369,406453924]
    | 5 => ![1873930529157,115285693525,20012602623,456042760]
    | 7 => ![1890047086403,115285693525,20012602623,451529792]
    | 9 => ![1726548419612,115285693525,21853986899,497319115]
    | 10 => ![2050676544082,116208541302,20521025715,430046357]
    | 12 => ![1942990753308,117121847589,23672100966,438673604]
    | 13 => ![2458002246175,115285693525,20012602623,451529792]
    | 15 => ![1968427132980,115285693525,20012602623,451529792]
    | 16 => ![2280150452220,120098213879,22816996966,370257952]
    | 17 => ![2124629256155,117280330988,21261054579,398779272]
    | 18 => ![2448588944904,123432901313,28577017639,342200828]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 93510666, 85616475, 129599840, 129599840, 129599840, 129599840, 85616475, 85616475, 85616475, 85616475, 64411047, 119449474, 116068829, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨53888,115257251594,11802480993,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 119449474, 116277873, 161643121, 175626676],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3082557, 4040436, 2169015, 2169015, 2169015, 2169015, 4040436, 4040436, 4040436, 4040436, 5339917, 3283538, 3372323, 2376657, 2167482]⟩,
⟨49888,115257251594,9727195571,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 119449474, 116277873, 161691791, 175626676],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3060552, 4040436, 2155859, 2155859, 2155859, 2155859, 4040436, 4040436, 4040436, 4040436, 5322563, 3283538, 3372323, 2375847, 2167482]⟩,
⟨53272,115257251594,12874577904,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102844, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 119449474, 118449171, 161198045, 176758492],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3283786, 4040436, 2311822, 2311822, 2311822, 2311822, 4040436, 4040436, 4040436, 4040436, 5520240, 3283538, 3311541, 2384067, 2153815]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 135249522, 99931267, 187447242, 187447242, 187447242, 187447242, 99931267, 99931267, 99931267, 99931267, 77735084, 120281478, 116877285, 162176872, 176191455],[2804171, 2804171, 2804171, 2804171, 2804170, 2804170, 2804170, 2804170, 2804170, 2804170, 2878163, 3963157, 2024740, 2024740, 2024740, 2024740, 3963157, 3963157, 3963157, 3963157, 5149595, 3260248, 3355543, 2367770, 2160662]⟩,
⟨51784,117092965087,9759480826,0,0,0,0,[131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 129997308, 111264494, 180168006, 180168006, 180168006, 180168006, 111264494, 111264494, 111264494, 111264494, 76058452, 122030770, 120592659, 161851674, 177299468],[2963992, 2963992, 2963992, 2963992, 2963992, 2963992, 2963992, 2963992, 2963992, 2963992, 2993480, 3539128, 2112642, 2112642, 2112642, 2112642, 3539128, 3539128, 3539128, 3539128, 5265552, 3211278, 3251536, 2373184, 2147282]⟩,
⟨46746,115257251594,7683129082,0,0,0,0,[134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 155116238, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84077013, 119449474, 116277873, 163406945, 175626676],[2898675, 2898675, 2898675, 2898675, 2898675, 2898675, 2898675, 2898675, 2898675, 2898675, 2485328, 4040436, 2063056, 2063056, 2063056, 2063056, 4040436, 4040436, 4040436, 4040436, 4746599, 3283538, 3372323, 2347289, 2167482]⟩,
⟨49416,115257251594,9566948544,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 119449474, 116277873, 161928489, 175626676],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2966241, 4040436, 2091879, 2091879, 2091879, 2091879, 4040436, 4040436, 4040436, 4040436, 5238162, 3283538, 3372323, 2371906, 2167482]⟩,
⟨48940,120068617220,9227381767,0,0,0,0,[154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 146441770, 108189317, 202958985, 202958985, 202958985, 202958985, 108189317, 108189317, 108189317, 108189317, 81307916, 123067568, 119584523, 162869854, 178142165],[2501727, 2501727, 2501727, 2501727, 2501727, 2501727, 2501727, 2501727, 2501727, 2501727, 2632428, 3646031, 1837558, 1837558, 1837558, 1837558, 3646031, 3646031, 3646031, 3646031, 4911260, 3182255, 3279758, 2356232, 2137106]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 138856464, 102592601, 192446234, 192446234, 192446234, 192446234, 102592601, 102592601, 102592601, 102592601, 78886505, 121179355, 117749751, 162400200, 177013512],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2798970, 3850676, 1964374, 1964374, 1964374, 1964374, 3850676, 3850676, 3850676, 3850676, 5069962, 3235113, 3331120, 2364052, 2150735]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 128903846, 214344946, 214344946, 214344946, 214344946, 128903846, 128903846, 128903846, 128903846, 83930453, 130056207, 126375371, 163378518, 178563160],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2492973, 3018876, 1743813, 1743813, 1743813, 1743813, 3018876, 3018876, 3018876, 3018876, 4755314, 2992187, 3089657, 2347763, 2132022]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 136545386, 100887403, 189243227, 189243227, 189243227, 189243227, 100887403, 100887403, 100887403, 100887403, 78148754, 120604058, 117190735, 162257107, 176486795],[2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2849712, 3922746, 2003053, 2003053, 2003053, 2003053, 3922746, 3922746, 3922746, 3922746, 5120985, 3251217, 3346769, 2366434, 2157096]⟩]
private theorem success : checkAll pk2_28_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_8_0_0 lg mn ≤ 118881175175210040 := by decide +kernel
theorem cert : Cert pk2_28_8_0_0 ![5000000000000,1490000000000,0,0] 118881175175210040 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_8_0_0 118881175175210040 ≤ 121411028386047090 := by decide +kernel
end pk2_28_8_0_0_v

namespace pk2_28_8_8_0_v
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
![148149444228,44529156684,0,177215679],
![0,3684605501,5071722837,587260869],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,324451206200,0,363141309],
![4904546064762,138473849131,76712202925,1209723210],
![44066497107542,0,0,0],
![0,863041358006,32435107102,0],
![17341332898281,0,23870709274,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2077245518207,133978641359,20816838539,422715013]
  | some i => match i.val with
    | 1 => ![440573235202,116668983848,19865305369,406549862]
    | 3 => ![440573235202,116668983848,19865305369,406549862]
    | 4 => ![440573235202,116668983848,19865305369,406549862]
    | 5 => ![1873930529158,116178204674,20459675094,456077491]
    | 7 => ![1890047086404,116178204674,20459675094,451532864]
    | 9 => ![1726548419613,116178204674,21031481495,505057915]
    | 10 => ![2050676544083,116208541302,20521025715,436137849]
    | 12 => ![1894848802013,119132314789,23829682237,450184254]
    | 13 => ![2457467455957,116178204674,20459675094,439235235]
    | 15 => ![1968427132981,116178204674,20459675094,439235235]
    | 16 => ![2292055351137,120333906946,22936128549,368274868]
    | 17 => ![2124629256156,117280330988,21261054579,398779039]
    | 18 => ![2448588944905,123432901313,28249154105,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 119804756, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3273593, 2410798, 2169861]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772199, 80772199, 80772199, 80772198, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 107343770, 119804756, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3273593, 2410798, 2169861]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 107343770, 119804756, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3273593, 2410798, 2169861]⟩,
⟨53888,116149548592,11604538870,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816083, 91816083, 91816083, 70925659, 115644612, 119936290, 161643121, 176123304],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 4018410, 4329874, 2846612, 2846612, 2846612, 2846612, 4329874, 4329874, 4329874, 4329874, 5660546, 3390050, 3269911, 2376657, 2161485]⟩,
⟨49888,116149548592,9533881088,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 115841633, 119936290, 161691791, 176123304],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3985187, 4329874, 2822693, 2822693, 2822693, 2822693, 4329874, 4329874, 4329874, 4329874, 5640574, 3384535, 3269911, 2375847, 2161485]⟩,
⟨53272,116149548592,12686470180,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 113842911, 119936290, 161198045, 176758492],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 4349086, 4329874, 3079899, 3079899, 3079899, 3079899, 4329874, 4329874, 4329874, 4329874, 5856888, 3449493, 3269911, 2384067, 2153815]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619601, 138619601, 138619600, 138619600, 138619601, 138619600, 138619601, 138619601, 107244501, 92036715, 148634063, 148634063, 148634063, 148634063, 92036715, 92036715, 92036715, 92036715, 73677538, 117805279, 119978938, 162176872, 176191455],[2804171, 2804171, 2804170, 2804170, 2804171, 2804171, 2804170, 2804171, 2804170, 2804170, 3678876, 4318732, 2593256, 2593256, 2593256, 2593256, 4318732, 4318732, 4318732, 4318732, 5441524, 3329565, 3268717, 2367770, 2160662]⟩,
⟨51784,119102949890,9311010399,0,0,0,0,[128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 99644229, 103936882, 138100568, 138100568, 138100568, 138100568, 103936882, 103936882, 103936882, 103936882, 71251350, 115900332, 124089227, 161706291, 177179142],[3041767, 3041767, 3041767, 3041767, 3041767, 3041767, 3041767, 3041767, 3041767, 3041767, 3975289, 3793860, 2815566, 2815566, 2815566, 2815566, 3793860, 3793860, 3793860, 3793860, 5634624, 3382892, 3153655, 2375605, 2148735]⟩,
⟨46746,116149548592,7490758560,0,0,0,0,[138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 127085146, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80011144, 119936290, 119936290, 163405330, 176123304],[2813270, 2813270, 2813270, 2813270, 2813270, 2813270, 2813270, 2813270, 2813270, 2813270, 3069788, 4329874, 2205657, 2205657, 2205657, 2205657, 4329874, 4329874, 4329874, 4329874, 4992181, 3269911, 3269911, 2347316, 2161485]⟩,
⟨49416,116149548592,9374748573,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 116799806, 119936290, 161928489, 176123304],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 3823614, 4329874, 2706365, 2706365, 2706365, 2706365, 4329874, 4329874, 4329874, 4329874, 5543446, 3357712, 3269911, 2371906, 2161485]⟩,
⟨48940,120304253734,9178366776,0,0,0,0,[154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 119017404, 100723194, 164950557, 164950557, 164950557, 164950557, 100723194, 100723194, 100723194, 100723194, 77435728, 120756062, 123460902, 162905806, 178171920],[2488328, 2488328, 2488328, 2488328, 2488328, 2488328, 2488328, 2488328, 2488328, 2488328, 3295634, 3929687, 2321589, 2321589, 2321589, 2321589, 3929687, 3929687, 3929687, 3929687, 5170299, 3246962, 3171244, 2355633, 2136747]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618593, 143618593, 143618592, 143618592, 143618593, 143618592, 143618592, 143618592, 143618592, 143618592, 110851443, 94698049, 153633055, 153633055, 153633055, 153633055, 94698049, 94698049, 94698049, 94698049, 74828959, 118709330, 121485677, 162400200, 177013512],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 3553487, 4184339, 2510023, 2510023, 2510023, 2510023, 4184339, 4184339, 4184339, 4184339, 5350585, 3304258, 3226538, 2364052, 2150735]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 114586374, 175531767, 175531767, 175531767, 175531767, 114586374, 114586374, 114586374, 114586374, 79872907, 122669638, 129724759, 163378518, 178563160],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 3081910, 3423648, 2168628, 2168628, 2168628, 2168628, 3423648, 3423648, 3423648, 3423648, 5001741, 3193394, 2999464, 2347763, 2132022]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 108540365, 92992851, 150430048, 150430048, 150430048, 150430048, 92992851, 92992851, 92992851, 92992851, 74091208, 118130077, 120926662, 162257107, 176486795],[2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 3633828, 4270449, 2563353, 2563353, 2563353, 2563353, 4270449, 4270449, 4270449, 4270449, 5408600, 3320473, 3242186, 2366434, 2157096]⟩]
private theorem success : checkAll pk2_28_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_8_8_0 lg mn ≤ 116502981684892337 := by decide +kernel
theorem cert : Cert pk2_28_8_8_0 ![5000000000000,1490000000000,0,0] 116502981684892337 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_8_8_0 116502981684892337 ≤ 119032834895729387 := by decide +kernel
end pk2_28_8_8_0_v

namespace pk2_29_0_0_0_v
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
![1270423459332,23551811190,5414313195,610018222],
![0,68380231903,3547221583,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975963,243398081404,0,371456520],
![6101699898751,183150248677,76056596084,1106292762],
![42442277363392,0,0,159057570],
![0,641809871734,29842782091,0],
![17341332898281,216065042369,23244420182,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935534388696,114539802398,19819699682,449775125]
  | some i => match i.val with
    | 1 => ![440573235201,116725540303,19849714373,406453924]
    | 3 => ![440573235201,116725540303,19849714373,406453924]
    | 4 => ![440573235201,116725540303,19849714373,406453924]
    | 5 => ![1873930529157,114003092920,19819699682,456042760]
    | 7 => ![1890047086403,114003092920,19819699682,451529008]
    | 9 => ![1726548419612,114003092920,21734859476,497319271]
    | 10 => ![2050676544082,116208541302,20521026460,424496079]
    | 12 => ![1986969705724,115285243870,23140234317,429013398]
    | 13 => ![2458232719235,114056074321,19819699682,449775125]
    | 15 => ![1968427132980,115016512015,19819699682,449775125]
    | 16 => ![2244837579164,119399107823,23064410012,376139995]
    | 17 => ![2124629256155,117280330988,21261054424,398779151]
    | 18 => ![2448588944904,123432901313,28577017856,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,116696752892,19843875872,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199363, 123599381, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066590, 3167367, 2410798, 2169861]⟩,
⟨66736,116696752892,19843875872,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 127199362, 123599381, 161643121, 175429710],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 2514549, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5160671, 3066591, 3167367, 2376657, 2169861]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 127199362, 123599381, 161691791, 175429710],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 2501461, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5143316, 3066591, 3167367, 2375847, 2169861]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 127199363, 125857657, 161198045, 176758492],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 2638331, 3748711, 1841925, 1841925, 1841925, 1841925, 3748711, 3748711, 3748711, 3748711, 5319374, 3066590, 3104150, 2384067, 2153815]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619600, 138619601, 161981780, 106025487, 199155982, 199155982, 199155982, 199155982, 106025487, 106025487, 106025487, 106025487, 80326816, 128050282, 124426218, 162176872, 176208775],[2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804170, 2804171, 2804171, 2804170, 2371018, 3721253, 1883349, 1883349, 1883349, 1883349, 3721253, 3721253, 3721253, 3721253, 4970348, 3042770, 3144221, 2367770, 2160453]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115445983, 216851237, 216851237, 216851237, 202924354, 115445983, 115445983, 115445983, 115445983, 79334919, 129001832, 127514541, 161984485, 177409389],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2422753, 3395611, 1723177, 1723177, 1723177, 1837843, 3395611, 3395611, 3395611, 3395611, 5038949, 3016133, 3057767, 2370973, 2145955]⟩,
⟨46746,114027927428,7948159370,0,0,0,0,[128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 170456466, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 86672336, 127199362, 123599381, 163407641, 175429710],[3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 2229916, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 4592272, 3066591, 3167367, 2347278, 2169861]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793, 133059792, 133059792, 133059793, 133059793, 133059793, 133059792, 133059792, 133059792, 133059792, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 127199362, 123599381, 161928489, 175429710],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2437811, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5058916, 3066591, 3167367, 2371906, 2169861]⟩,
⟨48940,119369678909,9372768636,0,0,0,0,[151744315, 151744315, 151744315, 151744315, 151744315, 151744315, 151744315, 151744315, 151744315, 151744315, 171451705, 115173299, 216339034, 216339034, 216339034, 216339034, 115173299, 115173299, 115173299, 115173299, 83349841, 131136559, 127425147, 162763214, 178053904],[2541470, 2541470, 2541470, 2541470, 2541470, 2541470, 2541470, 2541470, 2541470, 2541470, 2217898, 3403244, 1727394, 1727394, 1727394, 1727394, 3403244, 3403244, 3403244, 3403244, 4789840, 2968467, 3060270, 2358008, 2138172]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 165588722, 108686821, 204154974, 204154974, 204154974, 204154974, 108686821, 108686821, 108686821, 108686821, 81478237, 128948160, 125298683, 162400200, 177030831],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2310963, 3628736, 1827711, 1827711, 1827711, 1827711, 3628736, 3628736, 3628736, 3628736, 4901132, 3017635, 3119798, 2364052, 2150526]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134998067, 251394156, 251394156, 250671240, 250671240, 134998067, 134998067, 134998067, 134998067, 86522185, 135816729, 133924304, 163378518, 178563160],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2097893, 2883684, 1441019, 1441019, 1444722, 1444722, 2883684, 2883684, 2883684, 2883684, 4601200, 2865710, 2907260, 2347763, 2132022]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 156365898, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 78534092, 127199362, 123599381, 161829157, 175429710],[2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2464522, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5094335, 3066591, 3167367, 2373559, 2169861]⟩]
private theorem success : checkAll pk2_29_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_0_0_0 lg mn ≤ 117639007458697289 := by decide +kernel
theorem cert : Cert pk2_29_0_0_0 ![5000000000000,1490000000000,0,0] 117639007458697289 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_0_0_0 117639007458697289 ≤ 120085870856486549 := by decide +kernel
end pk2_29_0_0_0_v

namespace pk2_29_12_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487435088939,0,0,378911291],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68137968],
![0,735591226,0,0],
![0,0,0,0],
![0,0,0,0],
![960845922126,25427352864,7378089586,0],
![0,55252538157,0,638255565],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272849498068,439268742982,72235810015,330870480],
![5634206682068,0,0,1213457560],
![0,0,0,159057570],
![43076230816130,646807311575,35444543295,0],
![17341332898281,216580332948,24030099308,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1496612888816,117167588986,18863204717,476617772]
  | some i => match i.val with
    | 1 => ![440573275635,121082151245,18866505302,406453803]
    | 3 => ![415824746647,121082151245,18866505302,430989624]
    | 4 => ![415824746647,121082151245,18866505302,430989624]
    | 5 => ![1429690267360,106286510445,18836490613,499166002]
    | 7 => ![1449139743214,106286510445,18836490613,492612270]
    | 9 => ![1330169946874,106286510445,18836490613,539711695]
    | 10 => ![1564668669484,106286510445,18836490613,462826854]
    | 12 => ![1392998144578,106652751986,21589116982,513424732]
    | 13 => ![1850920846282,106286510445,18836490613,462826576]
    | 15 => ![1485833637296,106286510445,18836490613,480249528]
    | 16 => ![1651897424562,108155128056,19886586275,428946190]
    | 17 => ![1604993507683,107028750909,19321935691,441343789]
    | 18 => ![1736811514854,109914493087,24997996037,406507706]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 119449474, 116068829, 159667295, 175429710],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 4314219, 4730439, 2510517, 2510517, 2510517, 2510517, 4730439, 4730439, 4730439, 4730439, 6213965, 3283538, 3378175, 2409554, 2169861]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 119449474, 116068829, 159592557, 175429710],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 119449474, 116068829, 159592557, 175429710],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 116594897, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 72607400, 119449474, 116068829, 161182312, 175429710],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3676658, 3372718, 3372718, 3363449, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5526696, 3283538, 3378175, 2384329, 2169861]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 117543516, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72910222, 119449474, 116068829, 161241047, 175429710],[3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3625909, 3328442, 3328442, 3336893, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5502595, 3283538, 3378175, 2383351, 2169861]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 111740941, 94272982, 177080332, 177080332, 170456466, 177080332, 94272982, 94272982, 94272982, 94272982, 71057901, 119449474, 116068829, 160881773, 175429710],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 3522565, 4205804, 2149928, 2149928, 2229916, 2149928, 4205804, 4205804, 4205804, 4205804, 5650021, 3283538, 3378175, 2389333, 2169861]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109870896, 127240336, 127240336, 123178265, 94272982, 177080332, 177080332, 170456466, 177080332, 94272982, 94272982, 94272982, 94272982, 74708968, 119449474, 116068829, 161589930, 175429710],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3587574, 3065443, 3065443, 3179156, 4205804, 2149928, 2149928, 2229916, 2149928, 4205804, 4205804, 4205804, 4205804, 5359433, 3283538, 3378175, 2377542, 2169861]⟩,
⟨51784,106626381464,12094798598,0,0,0,0,[113279908, 113279908, 113279908, 113279908, 113279908, 113279908, 113279908, 104554293, 113279908, 113279908, 114805277, 103936882, 191416834, 191416834, 191416834, 191416834, 103936882, 103936882, 103936882, 103936882, 72036111, 119964343, 119314447, 161071506, 176653762],[3469065, 3469065, 3469065, 3469065, 3469065, 3469065, 3469065, 3772397, 3469065, 3469065, 3416038, 3793860, 1976805, 1976805, 1976805, 1976805, 3793860, 3793860, 3793860, 3793860, 5572165, 3269125, 3287318, 2386174, 2155079]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 109870896, 127240337, 127240337, 137139796, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 79165821, 119449474, 116068829, 162454376, 175429710],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3587574, 3065443, 3065443, 2836661, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5050644, 3283538, 3378175, 2363150, 2169861]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109870896, 120829392, 120829392, 119333200, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73481531, 119449474, 116068829, 161351858, 175429710],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3587574, 3244909, 3244909, 3286793, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5457124, 3283538, 3378175, 2381506, 2169861]⟩,
⟨48940,108128397050,11711079106,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 127432728, 98049399, 184173871, 184173871, 184173871, 184173871, 98049399, 98049399, 98049399, 98049399, 76067094, 120723557, 117306852, 161853350, 176596203],[2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 3156529, 2898267, 2898267, 3060058, 4042694, 2064269, 2064269, 2064269, 2064269, 4042694, 4042694, 4042694, 4042694, 5264954, 3247872, 3343518, 2373157, 2155774]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519584, 130519585, 117211411, 130519585, 130519585, 125145046, 96018769, 180359580, 180359580, 180359580, 180359580, 96018769, 96018769, 96018769, 96018769, 75336811, 120038466, 116641151, 161711706, 175968964],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3346190, 2982013, 2982013, 3124098, 4128519, 2110329, 2110329, 2110329, 2110329, 4128519, 4128519, 4128519, 4128519, 5315461, 3267050, 3362154, 2375515, 2163349]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 131574278, 116432497, 218704285, 218704285, 218704285, 218704285, 116432497, 116432497, 116432497, 116432497, 77389175, 124549753, 123333387, 162109780, 177513089],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 2958856, 3367995, 1707920, 1707920, 1707920, 1707920, 3367995, 3367995, 3367995, 3367995, 5173518, 3140763, 3174813, 2368887, 2144702]⟩,
⟨57995,117138695508,18857591365,0,0,0,0,[121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 112331328, 121705977, 121705977, 119858946, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73649362, 119449474, 116068829, 161384410, 175429710],[3220371, 3220371, 3220371, 3220371, 3220371, 3220371, 3220371, 3502041, 3220371, 3220371, 3272076, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5443767, 3283538, 3378175, 2380964, 2169861]⟩]
private theorem success : checkAll pk2_29_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_0_0 lg mn ≤ 110794043948121186 := by decide +kernel
theorem cert : Cert pk2_29_12_0_0 ![5000000000000,1490000000000,0,0] 110794043948121186 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_0_0 110794043948121186 ≤ 113240907345910446 := by decide +kernel
end pk2_29_12_0_0_v

namespace pk2_29_12_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166028648800,0,0,511370068],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112529034166,17887054329,0,192317659],
![0,0,0,0],
![0,0,0,0],
![1082375150299,79008772107,5803617035,0],
![0,0,0,559780221],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335449187316,437310389182,75044566959,1418505643],
![5634206682068,0,0,0],
![43076230816130,0,0,128208657],
![0,647683602337,34648492686,0],
![17341332898281,215704042187,24826149916,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1038089667107,116042120838,19075632184,525408281]
  | some i => match i.val with
    | 1 => ![440573235201,126551279892,17632220909,407732240]
    | 3 => ![440573235201,126551279892,17632220909,407732388]
    | 4 => ![440573235201,126551279892,17632220909,407732388]
    | 5 => ![973086992208,92764520054,17602206219,565897276]
    | 7 => ![1068025004924,93709449923,18696751017,535255076]
    | 9 => ![917969161163,92764520054,17626454804,597924739]
    | 10 => ![1065086293857,96224341063,19605983323,510562175]
    | 12 => ![849808239521,95070973332,21082963571,648210777]
    | 13 => ![1234432183804,92764520054,17602206219,565897276]
    | 15 => ![995723685311,92764520054,17602206219,565897276]
    | 16 => ![941845640383,92764520054,17602206219,581961773]
    | 17 => ![1076815101741,93910452978,17602206219,565897276]
    | 18 => ![1044333314337,93167687902,21186068952,521974439]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126520134869,17626914479,135946600,2862858,100334165,3946129,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449475, 116068829, 159592557, 175429710],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500917, 5210047, 5210047, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,126520134869,17626914479,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,126520134869,17626914479,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨53888,92741481908,16797252098,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 105740591, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70117104, 119449474, 116068829, 160699297, 175429710],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3379230, 3379230, 3731157, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5724899, 3283538, 3378175, 2392371, 2169861]⟩,
⟨49888,93686185048,14400526970,0,0,0,0,[114150983, 114150983, 114150983, 114150983, 114150983, 114150983, 114150983, 88608884, 126178141, 126178141, 110371050, 88109375, 165502744, 165502744, 165502744, 165502744, 88109375, 88109375, 88109375, 88109375, 71595257, 120777873, 117359631, 160985998, 176582991],[3438783, 3438783, 3438783, 3438783, 3438783, 3438783, 3438783, 4491832, 3095178, 3095178, 3570187, 4517057, 2312395, 2312395, 2312395, 2312395, 4517057, 4517057, 4517057, 4517057, 5607253, 3246352, 3342041, 2387598, 2155934]⟩,
⟨53272,92741481908,17621192767,0,0,0,0,[98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 103052297, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 69258936, 119449474, 116068829, 160532848, 175429710],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 3831247, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5799900, 3283538, 3378175, 2395143, 2169861]⟩,
⟨58946,96200472759,19600232660,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 110227711, 91282318, 171462732, 171462732, 171462732, 171462732, 91282318, 91282318, 91282318, 91282318, 71549499, 121848356, 118399818, 160977123, 176575646],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 3575170, 4356828, 2217765, 2217765, 2217765, 2217765, 4356828, 4356828, 4356828, 4356828, 5610894, 3216385, 3312922, 2387746, 2156023]⟩,
⟨51784,95047381770,14678320093,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 99727843, 91308796, 181621935, 181621935, 181621935, 181621935, 91308796, 91308796, 91308796, 91308796, 68197691, 122422599, 120172886, 160327010, 176037580],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 3971755, 4355491, 2095085, 2095085, 2095085, 2095085, 4355491, 4355491, 4355491, 4355491, 5896208, 3200310, 3263287, 2398570, 2162520]⟩,
⟨46746,92741481908,12537309214,0,0,0,0,[109734414, 109734414, 109734414, 109734414, 109734414, 109734414, 109734414, 101098907, 118902578, 118902578, 118487311, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 74186160, 119449475, 116068829, 161488527, 175429710],[3592318, 3592318, 3592318, 3592318, 3592318, 3592318, 3592318, 3913807, 3298848, 3298848, 3310473, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5401043, 3283538, 3378175, 2379231, 2169861]⟩,
⟨49416,92741481908,14416825078,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 118450550, 118450550, 106844663, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70469550, 119449475, 116068829, 160767657, 175429710],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3311502, 3311502, 3692776, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5696847, 3283538, 3378175, 2391233, 2169861]⟩,
⟨48940,92741481908,14911726971,0,0,0,0,[100664875, 100664875, 100664875, 100664875, 100664875, 100664875, 100664875, 79138234, 112692032, 112692032, 104216837, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69630685, 119449474, 116068829, 160604952, 175429710],[3932151, 3932151, 3932151, 3932151, 3932151, 3932151, 3932151, 5052552, 3489502, 3489502, 3784128, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5766163, 3283538, 3378175, 2393942, 2169861]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 118902578, 118902578, 110799770, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 71732114, 119449474, 116068829, 161012543, 175429710],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3298848, 3298848, 3555283, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5596360, 3283538, 3378175, 2387156, 2169861]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 109215523, 97061825, 182318834, 182318834, 182318834, 182318834, 97061825, 97061825, 97061825, 97061825, 71226385, 120016255, 120016255, 160914452, 176523776],[3526811, 3526811, 3526811, 3526811, 3526811, 3526811, 3526811, 4582858, 3166063, 3166063, 3610357, 4084434, 2086670, 2086670, 2086670, 2086670, 4084434, 4084434, 4084434, 4084434, 5636611, 3267672, 3267672, 2388789, 2156649]⟩,
⟨57995,116013497408,19069967861,0,0,0,0,[110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 86362010, 122978615, 122978615, 108910987, 89374715, 167879532, 167879532, 167879532, 167879532, 89374715, 89374715, 89374715, 89374715, 71129170, 121204772, 117774448, 160895597, 176508170],[3550010, 3550010, 3550010, 3550010, 3550010, 3550010, 3550010, 4610725, 3184745, 3184745, 3620943, 4453159, 2272822, 2272822, 2272822, 2272822, 4453159, 4453159, 4453159, 4453159, 5644348, 3234401, 3330429, 2389103, 2156837]⟩]
private theorem success : checkAll pk2_29_12_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_4_0 lg mn ≤ 105877950545150413 := by decide +kernel
theorem cert : Cert pk2_29_12_4_0 ![5000000000000,1490000000000,0,0] 105877950545150413 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_4_0 105877950545150413 ≤ 108324813942939673 := by decide +kernel
end pk2_29_12_4_0_v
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

namespace pk2_29_12_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487435088939,0,0,378911291],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,690890291,0,68137968],
![0,0,0,0],
![0,0,0,0],
![399624929975,56887966716,0,723490019],
![0,0,5629950297,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2573464816112,462294358133,76274620954,1554041917],
![4904546064763,0,0,0],
![44066497107542,0,0,0],
![0,647618321663,57183970952,0],
![17341332898281,216580332948,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1496612888816,117167588986,18863204717,476617772]
  | some i => match i.val with
    | 1 => ![440573275635,121082151245,18866505302,406453803]
    | 3 => ![415824746647,121082151245,18866505302,430989624]
    | 4 => ![415824746647,121082151245,18866505302,430989624]
    | 5 => ![1429690267360,106286510445,18836490613,499165210]
    | 7 => ![1449139743214,106286510445,18836490613,492612270]
    | 9 => ![1330169946874,106286510445,18836490613,539711695]
    | 10 => ![1564668669484,106286510445,18836490613,465852949]
    | 12 => ![1379669346434,107209375287,20702442788,519001378]
    | 13 => ![1850920846282,106286510445,18836490613,465852949]
    | 15 => ![1485833637296,106286510445,18836490613,480249528]
    | 16 => ![1651897424562,108199828991,19886586275,428946190]
    | 17 => ![1604993507683,107028750909,19321935691,441344109]
    | 18 => ![1736811514854,109914493087,23372862929,406507706]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 107646313, 118769445, 159667295, 175429710],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 6218380, 5102318, 3653851, 3653851, 3653851, 3653851, 5102318, 5102318, 5102318, 5102318, 6643332, 3664908, 3302575, 2409554, 2169861]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 107343770, 118769445, 159592557, 175429710],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3675425, 3302575, 2410798, 2169861]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 107343770, 118769445, 159592557, 175429710],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3675425, 3302575, 2410798, 2169861]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986221, 87986220, 87986220, 87986220, 68549854, 113779224, 118309343, 161182312, 175429710],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3676658, 3372718, 3372718, 4460863, 4523276, 2591131, 2591131, 2591131, 2591131, 4523276, 4523276, 4523276, 4523276, 5864249, 3451707, 3315455, 2384329, 2169861]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986221, 87986221, 87986221, 68852676, 114016988, 118309343, 161241047, 175429710],[3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3625909, 3328442, 3328442, 4412959, 4523276, 2564797, 2564797, 2564797, 2564797, 4523276, 4523276, 4523276, 4523276, 5836768, 3443442, 3315455, 2383351, 2169861]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986220, 87986220, 67000355, 112562619, 118309343, 160881773, 175429710],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 4729284, 4523276, 2759184, 2759184, 2759184, 2759184, 4523276, 4523276, 4523276, 4523276, 6004868, 3494000, 3315455, 2389333, 2169861]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 115429292, 118309343, 161589930, 175429710],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3607999, 3065443, 3065443, 4137532, 4523276, 2408373, 2408373, 2408373, 2408373, 4523276, 4523276, 4523276, 4523276, 5682372, 3396078, 3315455, 2377542, 2169861]⟩,
⟨51784,107182871207,11970633882,0,0,0,0,[112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 103553878, 112196002, 112196002, 86782452, 94698049, 144693891, 144693891, 144693891, 144693891, 94698049, 94698049, 94698049, 94698049, 67771040, 113167730, 119606722, 161031255, 176620448],[3506745, 3506745, 3506745, 3506745, 3506745, 3506745, 3506745, 3810048, 3506745, 3506745, 4585724, 4184339, 2670804, 2670804, 2670804, 2670804, 4184339, 4184339, 4184339, 4184339, 5934927, 3472965, 3279136, 2386844, 2155482]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986221, 87986220, 87986221, 75108275, 118309343, 118309343, 162454376, 175429710],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3607999, 3065443, 3065443, 3591183, 4523276, 2316246, 2316246, 2316246, 2316246, 4523276, 4523276, 4523276, 4523276, 5331267, 3315455, 3315455, 2363150, 2169861]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109283336, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986221, 87986221, 87986221, 69423985, 114465557, 118309343, 161351858, 175429710],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3607999, 3244909, 3244909, 4322583, 4523276, 2515114, 2515114, 2515114, 2515114, 4523276, 4523276, 4523276, 4523276, 5784921, 3427848, 3315455, 2381506, 2169861]⟩,
⟨48940,108173087259,11701783050,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 116495639, 120007468, 161853350, 176596203],[2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 3156529, 2898267, 2898267, 3957717, 4332573, 2290267, 2290267, 2290267, 2290267, 4332573, 4332573, 4332573, 4332573, 5574279, 3366227, 3267918, 2373157, 2155774]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 116942536, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 115922250, 119341766, 161711706, 175968964],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3353717, 2982013, 2982013, 4054406, 4435116, 2353774, 2353774, 2353774, 2353774, 4435116, 4435116, 4435116, 4435116, 5632402, 3382278, 3286554, 2375515, 2163349]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 104301572, 173737043, 173737043, 173737043, 173737043, 104301572, 104301572, 104301572, 104301572, 73331629, 117533685, 123409621, 162109780, 177513089],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 3784660, 3781182, 2190301, 2190301, 2190301, 2190301, 3781182, 3781182, 3781182, 3781182, 5469055, 3337168, 3172679, 2368887, 2144702]⟩,
⟨57995,117138695508,18857591365,0,0,0,0,[121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 112331328, 121705977, 121705977, 92486210, 87986220, 154203866, 154203866, 154203866, 154203866, 87986220, 87986220, 87986220, 87986220, 69591816, 114597331, 118769445, 161384410, 175429710],[3220371, 3220371, 3220371, 3220371, 3220371, 3220371, 3220371, 3502041, 3220371, 3220371, 4296034, 4523276, 2500519, 2500519, 2500519, 2500519, 4523276, 4523276, 4523276, 4523276, 5769691, 3423267, 3302575, 2380964, 2169861]⟩]
private theorem success : checkAll pk2_29_12_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_8_0 lg mn ≤ 108471894001241585 := by decide +kernel
theorem cert : Cert pk2_29_12_8_0 ![5000000000000,1490000000000,0,0] 108471894001241585 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_8_0 108471894001241585 ≤ 110918757399030845 := by decide +kernel
end pk2_29_12_8_0_v

namespace pk2_29_13_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166028648800,0,0,511370068],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,192317659],
![112529034166,15411819789,0,0],
![0,0,0,5238340],
![0,0,0,0],
![536426603327,38936192360,4577289135,0],
![0,16009681623,0,727042948],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620792060182,297992808712,76821285538,223643604],
![4904546064763,161644847695,0,1211554251],
![806486860863,684144329,0,0],
![43260010246680,649684501565,34621466280,0],
![17341332898281,216083931149,24824597032,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960515282821,102989229388,17104314037,569480010]
  | some i => match i.val with
    | 1 => ![440573235200,128863432287,17110409519,407732388]
    | 3 => ![440573235200,128863432287,17110409519,407732388]
    | 4 => ![440573235200,128863432287,17110409519,407732388]
    | 5 => ![973086992207,93910452978,17080394831,561149459]
    | 7 => ![1058536534997,94763217856,18097247317,514160764]
    | 9 => ![917969161162,95239754594,17104643415,597924739]
    | 10 => ![1065086293856,99442754131,18893720690,510559060]
    | 12 => ![849808239520,98629913686,20535172635,648210777]
    | 13 => ![1235056050535,93910452978,17080394831,504112799]
    | 15 => ![995723685310,93910452978,17080394831,548701448]
    | 16 => ![966603612830,93921492850,17080394831,565409477]
    | 17 => ![1076815101740,93910452978,17105172986,504112919]
    | 18 => ![1020273141280,94108499583,21103835265,535201941]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 116102523, 159592557, 175429710],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3675425, 3377232, 2410798, 2169861]⟩,
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 116102523, 159592557, 175429710],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3675425, 3377232, 2410798, 2169861]⟩,
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 116102523, 159592557, 175429710],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3675425, 3377232, 2410798, 2169861]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 111823942, 116102523, 160699297, 175429710],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3397523, 3397523, 5054315, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6090246, 3519679, 3377232, 2392371, 2169861]⟩,
⟨49888,94739700137,14172284887,0,0,0,0,[113136829, 113136829, 113136829, 113136829, 113136829, 113136829, 113136829, 87896692, 122246649, 122246649, 83280409, 81542068, 153166858, 153166858, 153166858, 153166858, 81542068, 81542068, 81542068, 81542068, 67389975, 112868533, 117301354, 160957344, 176559275],[3474039, 3474039, 3474039, 3474039, 3474039, 3474039, 3474039, 4527797, 3205235, 3205235, 4793968, 4897337, 2517785, 2517785, 2517785, 2517785, 4897337, 4897337, 4897337, 4897337, 5969509, 3483366, 3343672, 2388075, 2156220]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 111150142, 116102523, 160532848, 175429710],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 5240239, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6172392, 3543103, 3377232, 2395143, 2169861]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 84310644, 158367291, 158367291, 158367291, 158367291, 84310644, 84310644, 84310644, 84310644, 67491953, 112948602, 118208977, 160977123, 176575646],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 4774972, 4732707, 2431199, 2431199, 2431199, 2431199, 4732707, 4732707, 4732707, 4732707, 5960255, 3480582, 3318264, 2387746, 2156023]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 88526750, 160188558, 160188558, 160188558, 160188558, 88526750, 88526750, 88526750, 88526750, 64140145, 110316895, 120175951, 160327010, 176037580],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 5487490, 4495980, 2400875, 2400875, 2400875, 2400875, 4495980, 4495980, 4495980, 4495980, 6281322, 3572069, 3263202, 2398570, 2162520]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 91889896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70138328, 115026431, 116102523, 161490411, 175429710],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3911828, 3397523, 3397523, 4326146, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5723209, 3408350, 3377232, 2379199, 2169861]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 80216818, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66412004, 112100668, 116102523, 160767657, 175429710],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3397523, 3397523, 4977956, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6058261, 3510059, 3377232, 2391233, 2169861]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 78796525, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65958612, 111744683, 116102523, 160679718, 175429710],[3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 4929779, 3398629, 3398629, 5076185, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6099407, 3522435, 3377232, 2392697, 2169861]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 113091984, 116102523, 161012543, 175429710],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3397523, 3397523, 4740956, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5943682, 3475598, 3377232, 2387156, 2169861]⟩,
⟨50132,94085138959,14317857687,0,0,0,0,[109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 85024750, 121074371, 121074371, 81414166, 92355918, 170456466, 173479360, 173479360, 173479360, 92355918, 92355918, 92355918, 92355918, 66794225, 112400774, 116380940, 160841793, 176463640],[3616208, 3616208, 3616208, 3616208, 3616208, 3616208, 3616208, 4690243, 3238052, 3238052, 4904942, 4302613, 2229916, 2193413, 2193413, 2193413, 4302613, 4302613, 4302613, 4302613, 6023574, 3499627, 3369438, 2389999, 2157375]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274, 102660273, 102660274, 102660274, 102660274, 102660274, 102660274, 80539507, 114687431, 114687431, 78499567, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65863816, 111670253, 116102523, 160661332, 175429710],[3847816, 3847816, 3847816, 3847816, 3847816, 3847816, 3847816, 4956953, 3420135, 3420135, 5096723, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6108009, 3525022, 3377232, 2393003, 2169861]⟩]
private theorem success : checkAll pk2_29_13_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_12_0 lg mn ≤ 101232019498785155 := by decide +kernel
theorem cert : Cert pk2_29_13_12_0 ![5000000000000,1490000000000,0,0] 101232019498785155 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_12_0 101232019498785155 ≤ 103607052165733051 := by decide +kernel
end pk2_29_13_12_0_v

namespace pk2_29_13_13_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166028648799,0,0,511370068],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,192317659],
![112529034166,15411819789,0,0],
![0,0,0,0],
![0,0,0,732281287],
![536426603327,54945873982,4577289135,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620792060182,460321800735,76821285538,1435197853],
![4904546064763,0,0,0],
![44066497107542,0,0,0],
![0,865768432712,34621466280,0],
![17341332898281,0,24824597032,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036282639103,93910452978,17080394831,526398269]
  | some i => match i.val with
    | 1 => ![440573235201,128863432287,17110409519,407732388]
    | 3 => ![440573235201,128863432287,17110409519,407732388]
    | 4 => ![440573235201,128863432287,17110409519,407732240]
    | 5 => ![973086992207,93910452978,17080394831,561149459]
    | 7 => ![1048169434784,94987837993,18364770808,519861612]
    | 9 => ![917969161162,95239754594,17104643415,597924739]
    | 10 => ![1065086293856,99442754131,18893720690,510559060]
    | 12 => ![849808239520,97546207873,20535172635,648210777]
    | 13 => ![1235056050535,93910452978,17080394831,504112801]
    | 15 => ![995723685310,93910452978,17080394831,548701448]
    | 16 => ![966603612830,93921492850,17080394831,565409477]
    | 17 => ![1076815101740,93910452978,17105172986,504112921]
    | 18 => ![1020273141280,94108499583,21103835265,535201941]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 116102523, 159592557, 175429710],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3675425, 3377232, 2410798, 2169861]⟩,
⟨66736,128831732481,17105228294,135946601,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 116102523, 159592557, 175429710],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3675425, 3377232, 2410798, 2169861]⟩,
⟨66736,128831732481,17105228294,135946601,2862858,100334165,3946129,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 116102523, 159592557, 175429710],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500917, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3675425, 3377232, 2410798, 2169861]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 79112747, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66059558, 111823942, 116102523, 160699297, 175429710],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3397523, 3397523, 5054315, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6090246, 3519679, 3377232, 2392371, 2169861]⟩,
⟨49888,94964266378,14123633030,0,0,0,0,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 82774772, 82505295, 154976162, 154976162, 154976162, 154976162, 82505295, 82505295, 82505295, 82505295, 67228564, 112741799, 117617129, 160926036, 176533364],[3512558, 3512558, 3512558, 3512558, 3512558, 3512558, 3512558, 4567091, 3154586, 3154586, 4824035, 4840060, 2487661, 2487661, 2487661, 2487661, 4840060, 4840060, 4840060, 4840060, 5984157, 3487771, 3334832, 2388596, 2156533]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 111150142, 116102523, 160532848, 175429710],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 5240239, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6172392, 3543103, 3377232, 2395143, 2169861]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 84310644, 158367291, 158367291, 158367291, 158367291, 84310644, 84310644, 84310644, 84310644, 67491953, 112948602, 118208977, 160977123, 176575646],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 4774972, 4732707, 2431199, 2431199, 2431199, 2431199, 4732707, 4732707, 4732707, 4732707, 5960255, 3480582, 3318264, 2387746, 2156023]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 88526750, 160188558, 160188558, 160188558, 160188558, 88526750, 88526750, 88526750, 88526750, 64140145, 110316895, 120175951, 160327010, 176037580],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 5487490, 4495980, 2400875, 2400875, 2400875, 2400875, 4495980, 4495980, 4495980, 4495980, 6281322, 3572069, 3263202, 2398570, 2162520]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 101145736, 115377671, 115377671, 91889896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70138328, 115026431, 116102523, 161490411, 175429710],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3911828, 3397523, 3397523, 4326146, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5723209, 3408350, 3377232, 2379199, 2169861]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 80216818, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66412004, 112100668, 116102523, 160767657, 175429710],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3397523, 3397523, 4977956, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6058261, 3510059, 3377232, 2391233, 2169861]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 78796525, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 65958612, 111744683, 116102523, 160679718, 175429710],[3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 4929779, 3398629, 3398629, 5076185, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6099407, 3522435, 3377232, 2392697, 2169861]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 84171926, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 67674568, 113091984, 116102523, 161012543, 175429710],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3397523, 3397523, 4740956, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5943682, 3475598, 3377232, 2387156, 2169861]⟩,
⟨50132,94085138959,14317857687,0,0,0,0,[109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 85024750, 121074371, 121074371, 81414166, 92355918, 173479360, 173479360, 173479360, 173479360, 92355918, 92355918, 92355918, 92355918, 66794225, 112400774, 116380940, 160841793, 176463640],[3616208, 3616208, 3616208, 3616208, 3616208, 3616208, 3616208, 4690243, 3238052, 3238052, 4904942, 4302613, 2193413, 2193413, 2193413, 2193413, 4302613, 4302613, 4302613, 4302613, 6023574, 3499627, 3369438, 2389999, 2157375]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 82195011, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67043490, 112596486, 116102523, 160890140, 175429710],[3556724, 3556724, 3556724, 3556724, 3556724, 3556724, 3556724, 4618790, 3397523, 3397523, 4858510, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6000953, 3492823, 3377232, 2389194, 2169861]⟩]
private theorem success : checkAll pk2_29_13_13_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_13_0 lg mn ≤ 100339979480778378 := by decide +kernel
theorem cert : Cert pk2_29_13_13_0 ![5000000000000,1490000000000,0,0] 100339979480778378 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_13_0 100339979480778378 ≤ 102686411138709804 := by decide +kernel
end pk2_29_13_13_0_v

namespace pk2_29_13_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166028648800,0,0,511370068],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112529034166,15411819789,0,813882349],
![0,0,0,0],
![0,0,0,0],
![1082375150299,80338073724,6325428424,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335449187316,252982069781,75044566959,237804199],
![5634206682068,184328319401,0,1149852533],
![43076230816130,0,0,159057570],
![0,863387644523,34650045570,0],
![17341332898281,0,24824597032,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036282639104,93910452978,17080394831,526398269]
  | some i => match i.val with
    | 1 => ![440573235201,128863432287,17110409519,407732240]
    | 3 => ![440573235201,128863432287,17110409519,407732388]
    | 4 => ![440573235201,128863432287,17110409519,407732388]
    | 5 => ![973086992208,93910452978,17080394831,561149459]
    | 7 => ![1048169434785,95019218139,18364770729,519861612]
    | 9 => ![917969161163,95239754594,17104643415,597924739]
    | 10 => ![1065086293857,99442754131,18893720690,510559060]
    | 12 => ![849808239521,97546207873,20535172556,648210777]
    | 13 => ![1235056050536,93910452978,17080394831,504113130]
    | 15 => ![995723685311,93910452978,17080394831,548701448]
    | 16 => ![966603612831,93921492850,17080394831,565409477]
    | 17 => ![1076815101741,93910452978,17105172986,504113130]
    | 18 => ![1025337956545,93910452978,21048116713,532416653]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500917, 5210047, 5210047, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 105740591, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70117104, 119449474, 116068829, 160699297, 175429710],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3397523, 3397523, 3731157, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5724899, 3283538, 3378175, 2392371, 2169861]⟩,
⟨49888,94995638995,14116836210,0,0,0,0,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 109402617, 88792057, 166785079, 166785079, 166785079, 166785079, 88792057, 88792057, 88792057, 88792057, 71286110, 121008195, 117583435, 160926036, 176533364],[3512558, 3512558, 3512558, 3512558, 3512558, 3512558, 3512558, 4567091, 3154586, 3154586, 3603853, 4482582, 2291044, 2291044, 2291044, 2291044, 4482582, 4482582, 4482582, 4482582, 5631858, 3239904, 3335776, 2388596, 2156533]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 103052297, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69258936, 119449474, 116068829, 160532848, 175429710],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 3831247, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5799900, 3283538, 3378175, 2395143, 2169861]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 110227711, 90597406, 170176208, 170176208, 170176208, 170176208, 90597406, 90597406, 90597406, 90597406, 71549499, 121617281, 118175283, 160977123, 176575646],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 3575170, 4391415, 2234582, 2234582, 2234582, 2234582, 4391415, 4391415, 4391415, 4391415, 5610894, 3222854, 3319208, 2387746, 2156023]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 99727843, 91308796, 181446440, 181446440, 181446440, 181446440, 91308796, 91308796, 91308796, 91308796, 68197691, 122422599, 120142257, 160327010, 176037580],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 3971755, 4355491, 2097204, 2097204, 2097204, 2097204, 4355491, 4355491, 4355491, 4355491, 5896208, 3200310, 3264145, 2398570, 2162520]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 118517741, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 74195874, 119449474, 116068829, 161490411, 175429710],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3911828, 3397523, 3397523, 3309621, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5400270, 3283538, 3378175, 2379199, 2169861]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 106844663, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70469550, 119449474, 116068829, 160767657, 175429710],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3397523, 3397523, 3692776, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5696847, 3283538, 3378175, 2391233, 2169861]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 105424369, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70016158, 119449474, 116068829, 160679718, 175429710],[3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 4929779, 3398629, 3398629, 3742150, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5732933, 3283538, 3378175, 2392697, 2169861]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 110799770, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 71732114, 119449474, 116068829, 161012543, 175429710],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3397523, 3397523, 3555283, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5596360, 3283538, 3378175, 2387156, 2169861]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 108289041, 98442282, 184911853, 184911853, 184911853, 184911853, 98442282, 98442282, 98442282, 98442282, 70930630, 119449474, 119449475, 160857088, 176476299],[3597389, 3597389, 3597389, 3597389, 3597389, 3597389, 3597389, 4667638, 3222898, 3222898, 3642564, 4026089, 2055357, 2055357, 2055357, 2055357, 4026089, 4026089, 4026089, 4026089, 5660150, 3283538, 3283538, 2389744, 2157222]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 108822855, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 71101036, 119449474, 116068829, 160890140, 175429710],[3556724, 3556724, 3556724, 3556724, 3556724, 3556724, 3556724, 4618790, 3397523, 3397523, 3624007, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5646588, 3283538, 3378175, 2389194, 2169861]⟩]
private theorem success : checkAll pk2_29_13_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_5_0 lg mn ≤ 102563132636800502 := by decide +kernel
theorem cert : Cert pk2_29_13_5_0 ![5000000000000,1490000000000,0,0] 102563132636800502 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_5_0 102563132636800502 ≤ 104909564294731928 := by decide +kernel
end pk2_29_13_5_0_v

namespace pk2_29_13_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487435088939,0,0,378911291],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,2833396851,0,68137968],
![0,0,0,0],
![0,0,0,0],
![399624929975,39887151921,5629950297,723490019],
![0,17407566881,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2573464816112,460964155840,76274620954,1554041917],
![4904546064763,0,0,0],
![44066497107542,0,0,0],
![0,865528856903,33153871644,0],
![17341332898281,0,24030099308,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394656706503,103737251800,18836490613,512730741]
  | some i => match i.val with
    | 1 => ![440573275635,121082151245,18866505302,406453803]
    | 3 => ![415824746647,121543741548,18866505302,430989624]
    | 4 => ![415824746647,121543741548,18866505302,430989624]
    | 5 => ![1429690267360,104146371613,18836490613,499165210]
    | 7 => ![1449139743214,104190400524,18836490613,498229626]
    | 9 => ![1330169946874,103834964826,18836490613,539711695]
    | 10 => ![1564668669484,106286510445,18836490613,465849665]
    | 12 => ![1440713193442,104660116643,20702442788,495451443]
    | 13 => ![1850920846282,103933758200,18836490613,503686219]
    | 15 => ![1485833637296,105036546413,18836490613,480249528]
    | 16 => ![1651897424562,108055570230,19886586275,428946190]
    | 17 => ![1604993507683,107028750909,19321935691,441344109]
    | 18 => ![1736811514854,109914493087,24997930165,406507706]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 107646313, 118769445, 159667295, 175429710],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 6218380, 5102318, 3653851, 3653851, 3653851, 3653851, 5102318, 5102318, 5102318, 5102318, 6643332, 3664908, 3302575, 2409554, 2169861]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 107343770, 118769445, 159592557, 175429710],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3675425, 3302575, 2410798, 2169861]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453927, 73453927, 73453927, 73453927, 73453927, 73453927, 73453927, 67795989, 73453927, 73453927, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 107343771, 118769445, 159592557, 175429710],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3675425, 3302575, 2410798, 2169861]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 113779224, 117014470, 161182312, 175429710],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3676658, 3372718, 3372718, 4460863, 4523276, 2591131, 2591131, 2591131, 2591131, 4523276, 4523276, 4523276, 4523276, 5864249, 3451707, 3351703, 2384329, 2169861]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986220, 87986220, 87986220, 68852676, 114016988, 117076367, 161241047, 175429710],[3366396, 3366396, 3366396, 3366396, 3366396, 3366396, 3366396, 3625909, 3328442, 3328442, 4412959, 4523276, 2564797, 2564797, 2564797, 2564797, 4523276, 4523276, 4523276, 4523276, 5836768, 3443442, 3349970, 2383351, 2169861]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986220, 87986220, 67000355, 112562619, 116576689, 160881773, 175429710],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 4729284, 4523276, 2759184, 2759184, 2759184, 2759184, 4523276, 4523276, 4523276, 4523276, 6004868, 3494000, 3363958, 2389333, 2169861]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 115429292, 118769445, 161589930, 175429710],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3339808, 3065443, 3065443, 4137532, 4523276, 2408373, 2408373, 2408373, 2408373, 4523276, 4523276, 4523276, 4523276, 5682372, 3396078, 3302575, 2377542, 2169861]⟩,
⟨51784,104634224238,12539291313,0,0,0,0,[117160142, 117160142, 117160142, 117160142, 117160142, 117160142, 117160142, 108135645, 117160142, 117160142, 89759773, 94698049, 149658031, 149658031, 149658031, 149658031, 94698049, 94698049, 94698049, 94698049, 68721472, 113913972, 117736701, 161215599, 176773021],[3347625, 3347625, 3347625, 3347625, 3347625, 3347625, 3347625, 3647897, 3347625, 3347625, 4433714, 4184339, 2576207, 2576207, 2576207, 2576207, 4184339, 4184339, 4184339, 4184339, 5848675, 3447023, 3331485, 2383775, 2153639]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986220, 75108275, 116715575, 116715575, 162454376, 175429710],[3403244, 3403244, 3403244, 3403244, 3403244, 3403244, 3403244, 3704069, 3065443, 3065443, 3591183, 4523276, 2316246, 2316246, 2316246, 2316246, 4523276, 4523276, 4523276, 4523276, 5331267, 3360070, 3360070, 2363150, 2169861]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 91960464, 87986221, 153327281, 153327281, 153327281, 153327281, 87986221, 87986221, 87986221, 87986221, 69423985, 114465557, 118265893, 161351858, 175429710],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3530167, 3244909, 3244909, 4322583, 4523276, 2515114, 2515114, 2515114, 2515114, 4523276, 4523276, 4523276, 4523276, 5784921, 3427848, 3316671, 2381506, 2169861]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 116495639, 120007468, 161853350, 176596203],[2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 3156529, 2898267, 2898267, 3957717, 4332573, 2290267, 2290267, 2290267, 2290267, 4332573, 4332573, 4332573, 4332573, 5574279, 3366227, 3267918, 2373157, 2155774]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 120466049, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 115922250, 119341766, 161711706, 175968964],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3255081, 2982013, 2982013, 4054406, 4435116, 2353774, 2353774, 2353774, 2353774, 4435116, 4435116, 4435116, 4435116, 5632402, 3382278, 3286554, 2375515, 2163349]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 110145735, 173737043, 173737043, 173737043, 173737043, 110145735, 110145735, 110145735, 110145735, 73331629, 117533685, 125123391, 162109780, 177513089],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 3784660, 3578019, 2190301, 2190301, 2190301, 2190301, 3578019, 3578019, 3578019, 3578019, 5469055, 3337168, 3124705, 2368887, 2144702]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 87513441, 87986221, 145912682, 145912682, 145912682, 145912682, 87986220, 87986221, 87986221, 87986221, 68004390, 113350947, 116439323, 161076515, 175429710],[3464376, 3464376, 3464376, 3464376, 3464376, 3464376, 3464376, 3793860, 3464376, 3464376, 4547150, 4523276, 2644045, 2644045, 2644045, 2644045, 4523276, 4523276, 4523276, 4523276, 5913751, 3466595, 3367804, 2386091, 2169861]⟩]
private theorem success : checkAll pk2_29_13_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_8_0 lg mn ≤ 106814914963523421 := by decide +kernel
theorem cert : Cert pk2_29_13_8_0 ![5000000000000,1490000000000,0,0] 106814914963523421 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_8_0 106814914963523421 ≤ 109189947630471317 := by decide +kernel
end pk2_29_13_8_0_v

namespace pk2_29_16_0_0_v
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
![1838083975963,243398081404,72771703163,371456520],
![4479647004648,146893505550,0,1198227361],
![42327724823549,0,0,159057570],
![0,894131657231,28805307836,0],
![16794677047302,0,22429449468,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935534585469,114539802398,19819700208,449775125]
  | some i => match i.val with
    | 1 => ![440573468958,116725540303,19849714373,406453924]
    | 3 => ![440573468958,116725540303,19849714373,406453924]
    | 4 => ![440573468958,116725540303,19849714373,406453924]
    | 5 => ![1873930394791,114003092920,19819700208,456042760]
    | 7 => ![1890046952036,114003092920,19819700208,451529008]
    | 9 => ![1726548253273,114003092920,21015890125,497319271]
    | 10 => ![2050676409716,116208541302,20521026086,424496079]
    | 12 => ![1986969539385,115285243870,23140220633,429013398]
    | 13 => ![2458232584869,114056074321,19819700208,449775125]
    | 15 => ![1968426998614,115016512015,19819700208,449775125]
    | 16 => ![2275013455889,119996517104,22765583235,371113597]
    | 17 => ![2124629121788,117280330988,21261054050,398779478]
    | 18 => ![2448589101497,123432901313,28577004172,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,116696752892,19843875872,135946601,2862858,100334165,3946129,[80772199, 80772199, 80772199, 80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,116696752892,19843875872,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77574937, 123213798, 119726616, 156398788, 169722927],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 2514549, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5160671, 3178161, 3275780, 2463974, 2242129]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77825867, 123213798, 119726616, 156447458, 169722927],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 2501461, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5143316, 3178161, 3275780, 2463164, 2242129]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202498859, 202498859, 202498859, 202498859, 105235633, 105235633, 105235633, 105235633, 75280246, 123213799, 121136879, 155953712, 171051708],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 2638331, 3748711, 1842982, 1842982, 1842982, 1842982, 3748711, 3748711, 3748711, 3748711, 5319374, 3178161, 3236302, 2471385, 2222728]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 161981780, 106025487, 199155982, 199155982, 199155982, 199155982, 106025487, 106025487, 106025487, 106025487, 80326816, 124064718, 120553453, 156932539, 170501991],[2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804170, 2371018, 3721253, 1883349, 1883349, 1883349, 1883349, 3721253, 3721253, 3721253, 3721253, 4970348, 3154341, 3252634, 2455087, 2229366]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115445983, 216851237, 216851237, 216851237, 216851237, 115445983, 115445983, 115445983, 115445983, 79334919, 124488666, 123641776, 156740152, 171702605],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2422753, 3395611, 1723177, 1723177, 1723177, 1723177, 3395611, 3395611, 3395611, 3395611, 5038949, 3142473, 3166180, 2458291, 2214868]⟩,
⟨46746,114027927428,7948159370,0,0,0,0,[128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 181859745, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 86672336, 123213798, 119726616, 158163308, 169722927],[3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 2092213, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 4592272, 3178161, 3275780, 2434595, 2242129]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 79046221, 123213798, 119726616, 156684156, 169722927],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2437811, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5058916, 3178161, 3275780, 2459223, 2242129]⟩,
⟨48940,119966944847,9248530741,0,0,0,0,[153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 172923486, 114098680, 214320492, 202924354, 214320492, 214320492, 114098680, 114098680, 114098680, 114098680, 83819669, 126788441, 123200089, 157610009, 172422542],[2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2200125, 3440602, 1744014, 1837843, 1744014, 1744014, 3440602, 3440602, 3440602, 3440602, 4761902, 3078094, 3178545, 2443808, 2206174]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 165588722, 108686821, 202924354, 204154974, 204154974, 204154974, 108686821, 108686821, 108686821, 108686821, 81478237, 124962596, 121425918, 157155867, 171324047],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2310963, 3628736, 1837843, 1827711, 1827711, 1827711, 3628736, 3628736, 3628736, 3628736, 4901132, 3129206, 3228210, 2451369, 2219439]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134998067, 251394156, 251394156, 251394156, 251394156, 134998067, 134998067, 134998067, 134998067, 86522185, 131554356, 130051539, 158134185, 172856377],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2097893, 2883684, 1441019, 1441019, 1441019, 1441019, 2883684, 2883684, 2883684, 2883684, 4601200, 2959294, 2992289, 2435080, 2200935]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 156365898, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 78534092, 123213798, 119726616, 156584825, 169722927],[2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2464522, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5094335, 3178161, 3275780, 2460877, 2242129]⟩]
private theorem success : checkAll pk2_29_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_16_0_0 lg mn ≤ 115608723393331807 := by decide +kernel
theorem cert : Cert pk2_29_16_0_0 ![5000000000000,1490000000000,0,0] 115608723393331807 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_16_0_0 115608723393331807 ≤ 118055586791121067 := by decide +kernel
end pk2_29_16_0_0_v

namespace pk2_29_16_16_0_v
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
![1270423459332,91932043092,7102403464,0],
![0,0,1859131313,610018222],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975962,243398081404,0,371456520],
![4479647004648,146893505550,72771703163,1198227361],
![40239749151029,0,0,159057570],
![0,707072689407,23608388986,0],
![16137207159945,187058967824,21449115807,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935534601451,114539802398,19819700233,449775125]
  | some i => match i.val with
    | 1 => ![440573480005,116725540303,19849714373,406453924]
    | 3 => ![440573480005,116725540303,19849714373,406453924]
    | 4 => ![440573480005,116725540303,19849714373,406453776]
    | 5 => ![1873930410773,114003092920,19819700233,456042760]
    | 7 => ![1890046968018,114003092920,19819700233,451529008]
    | 9 => ![1726548264319,114003092920,21028494958,497319271]
    | 10 => ![2050676425698,116208541302,20521026111,424496079]
    | 12 => ![1986969550431,115285243870,23140204495,429013398]
    | 13 => ![2458232600850,114056074321,19819700233,449775125]
    | 15 => ![1968427014596,115016512015,19819700233,449775125]
    | 16 => ![2275013471870,119996517104,22765583235,371113597]
    | 17 => ![2124629137770,117280330988,21261054075,398779478]
    | 18 => ![2448589112543,123432901313,28576988034,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 123213798, 119726616, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,116696752892,19843875872,135946601,2862858,100334165,3946129,[80772199, 80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213799, 119726616, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,116696752892,19843875872,135946601,2862858,100334165,3946129,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016966, 91016966, 67002779, 123213798, 119726616, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 123213798, 119726616, 150093361, 162860960],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 2514549, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5160671, 3178161, 3275780, 2568959, 2356380]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 123213798, 119726616, 150142031, 162860960],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 2501461, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5143316, 3178161, 3275780, 2568148, 2356380]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 123213798, 121152150, 149648285, 164189741],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 2638331, 3748711, 1841925, 1841925, 1841925, 1841925, 3748711, 3748711, 3748711, 3748711, 5319374, 3178161, 3235874, 2576369, 2334256]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619601, 138619601, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 161981780, 106025487, 199155982, 199155982, 199155982, 199155982, 106025487, 106025487, 106025487, 106025487, 80326816, 124064718, 120553453, 150627112, 163640024],[2804171, 2804171, 2804170, 2804170, 2804171, 2804171, 2804170, 2804170, 2804170, 2804170, 2371018, 3721253, 1883349, 1883349, 1883349, 1883349, 3721253, 3721253, 3721253, 3721253, 4970348, 3154341, 3252634, 2560072, 2343409]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115445983, 216851237, 216851237, 216851237, 216851237, 115445983, 115445983, 115445983, 115445983, 79334919, 124488666, 123641776, 150434725, 164840638],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2422753, 3395611, 1723177, 1723177, 1723177, 1723177, 3395611, 3395611, 3395611, 3395611, 5038949, 3142473, 3166180, 2563275, 2323419]⟩,
⟨46746,114027927428,7948159370,0,0,0,0,[128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 181859745, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 86672336, 123213798, 119726616, 151857881, 162860960],[3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 2092213, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 4592272, 3178161, 3275780, 2539580, 2356380]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059793, 133059793, 133059793, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 123213798, 119726616, 150378729, 162860960],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2437811, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5058916, 3178161, 3275780, 2564207, 2356380]⟩,
⟨48940,119966944847,9248530741,0,0,0,0,[153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 172923486, 114098680, 202924354, 214320492, 214320492, 214320492, 114098680, 114098680, 114098680, 114098680, 83819669, 126788441, 123200089, 151304582, 165560575],[2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2200125, 3440602, 1837843, 1744014, 1744014, 1744014, 3440602, 3440602, 3440602, 3440602, 4761902, 3078094, 3178545, 2548792, 2311432]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 143618593, 165588722, 108686821, 204154974, 204154974, 204154974, 204154974, 108686821, 108686821, 108686821, 108686821, 81478237, 124962596, 121425918, 150850440, 164462080],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2310963, 3628736, 1827711, 1827711, 1827711, 1827711, 3628736, 3628736, 3628736, 3628736, 4901132, 3129206, 3228210, 2556353, 2329722]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134998067, 250671240, 251394156, 250671240, 202924354, 134998067, 134998067, 134998067, 134998067, 86522185, 131554356, 130051539, 151828758, 165994410],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2097893, 2883684, 1444722, 1441019, 1444722, 1837843, 2883684, 2883684, 2883684, 2883684, 4601200, 2959294, 2992289, 2540064, 2304209]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 156365898, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 78534092, 123213798, 119726616, 150279398, 162860960],[2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2464522, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5094335, 3178161, 3275780, 2565861, 2356380]⟩]
private theorem success : checkAll pk2_29_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_16_16_0 lg mn ≤ 113602012923163887 := by decide +kernel
theorem cert : Cert pk2_29_16_16_0 ![5000000000000,1490000000000,0,0] 113602012923163887 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_16_16_0 113602012923163887 ≤ 116048876320953147 := by decide +kernel
end pk2_29_16_16_0_v

namespace pk2_29_17_0_0_v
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
![1270423459332,21729018585,8945943780,0],
![0,70855596864,0,610560090],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975962,390291586953,0,1569578358],
![4479647004648,0,72771703163,0],
![42327724823549,0,0,159057570],
![0,690653746983,51234757302,0],
![16794677047302,203477910248,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812878544723,113350520563,19835291206,473140862]
  | some i => match i.val with
    | 1 => ![440573468960,116656456417,19865305369,406453924]
    | 3 => ![440573468960,116656456417,19865305369,406453924]
    | 4 => ![440573468960,116656456417,19865305369,406453924]
    | 5 => ![1873930394792,113866803464,19835291206,456042760]
    | 7 => ![1890046952037,114003092920,19835291206,451529008]
    | 9 => ![1726548253274,113350520563,21744473918,497318467]
    | 10 => ![2050676409717,116208541302,20521026243,424496163]
    | 12 => ![1986969539386,115285243870,23140219953,429013398]
    | 13 => ![2037224200522,114072436104,19835291206,449233257]
    | 15 => ![1968426998615,115016512015,19835291206,449233257]
    | 16 => ![2275428752986,120004736550,22769737664,371044465]
    | 17 => ![2124629121789,117280330988,21261054207,398779346]
    | 18 => ![2448589101498,123432901313,28577004340,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 123213798, 119726616, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213798, 119726616, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213798, 119726616, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 123213798, 119726616, 156398788, 169722927],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 2514549, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5160671, 3178161, 3275780, 2463974, 2242129]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 123213798, 119726616, 156447458, 169722927],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 2501461, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5143316, 3178161, 3275780, 2463164, 2242129]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 123213799, 121977862, 155953712, 171051708],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 2638331, 3748711, 1841925, 1841925, 1841925, 1841925, 3748711, 3748711, 3748711, 3748711, 5319374, 3178161, 3212760, 2471385, 2222728]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 161981780, 105969418, 199050663, 199050663, 199050663, 199050663, 105969418, 105969418, 105969418, 105969418, 80326816, 124045802, 120535072, 156932539, 170484672],[2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804170, 2371018, 3723202, 1884621, 1884621, 1884621, 1884621, 3723202, 3723202, 3723202, 3723202, 4970348, 3154870, 3253149, 2455087, 2229575]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115389913, 216745918, 216745918, 216745918, 216745918, 115389913, 115389913, 115389913, 115389913, 79334919, 125137531, 123623394, 156740152, 171702605],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2422753, 3397180, 1724044, 1724044, 1724044, 1724044, 3397180, 3397180, 3397180, 3397180, 5038949, 3124309, 3166695, 2458291, 2214868]⟩,
⟨46746,114044285285,7944632776,0,0,0,0,[128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 161325673, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 80117371, 123213798, 119726616, 156891915, 169722927],[3035337, 3035337, 3035337, 3035337, 3035337, 3035337, 3035337, 3035337, 3035337, 3035337, 2381942, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 4984834, 3178161, 3275780, 2455764, 2242129]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059793, 133059793, 133059793, 133059793, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 123213798, 119726616, 156684156, 169722927],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2437811, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5058916, 3178161, 3275780, 2459223, 2242129]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 170456466, 114057551, 214243237, 214243237, 214243237, 214243237, 114057551, 114057551, 114057551, 114057551, 83826133, 126774565, 123186606, 157611262, 172423580],[2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2229916, 3442031, 1744650, 1744650, 1744650, 1744650, 3442031, 3442031, 3442031, 3442031, 4761518, 3078482, 3178922, 2443787, 2206162]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 143618593, 165588722, 108630752, 204049655, 204049655, 204049655, 204049655, 108630752, 108630752, 108630752, 108630752, 81478237, 124943679, 121407537, 157155867, 171306728],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2310963, 3630685, 1828578, 1828578, 1828578, 1828578, 3630685, 3630685, 3630685, 3630685, 4901132, 3129735, 3228725, 2451369, 2219649]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134941997, 251394156, 250671240, 250671240, 251394156, 134941997, 134941997, 134941997, 134941997, 86522185, 132008791, 130033158, 158134185, 172856377],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2097893, 2884915, 1441019, 1444722, 1444722, 1441019, 2884915, 2884915, 2884915, 2884915, 4601200, 2949316, 2992693, 2435080, 2200935]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 150383529, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 76624378, 123213798, 119726616, 156214419, 169722927],[3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 2564127, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5226412, 3178161, 3275780, 2467044, 2242129]⟩]
private theorem success : checkAll pk2_29_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_0_0 lg mn ≤ 114703660281041819 := by decide +kernel
theorem cert : Cert pk2_29_17_0_0 ![5000000000000,1490000000000,0,0] 114703660281041819 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_0_0 114703660281041819 ≤ 117078692947989715 := by decide +kernel
end pk2_29_17_0_0_v

namespace pk2_29_17_16_0_v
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
![1270423459332,26860384433,7086677874,0],
![0,65724231016,1859265907,610560090],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975963,242814592934,72771703163,1569578358],
![4479647004648,147476994020,0,0],
![0,0,0,159057570],
![40239749151029,894131657231,45057504792,0],
![16137207159945,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812878560703,113350520563,19835291230,473140862]
  | some i => match i.val with
    | 1 => ![440573480003,116656456417,19865305369,406453924]
    | 3 => ![440573480003,116656456417,19865305369,406453924]
    | 4 => ![440573480003,116656456417,19865305369,406453924]
    | 5 => ![1873930410772,113866803464,19835291230,456042760]
    | 7 => ![1890046968017,114003092920,19835291230,451529008]
    | 9 => ![1726548264318,113350520563,21044085954,497318467]
    | 10 => ![2050676425697,116208541302,20521026267,424496163]
    | 12 => ![1986969550430,115285243870,23140203814,429013398]
    | 13 => ![2458214057040,114072436104,19835291230,449233257]
    | 15 => ![1968427014595,115016512015,19835291230,449233257]
    | 16 => ![2275428764030,120004736550,22769737663,371044465]
    | 17 => ![2124629137769,117280330988,21261054231,398779346]
    | 18 => ![2448589112542,123432901313,28576988201,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772199, 80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 126672093, 126672093, 126672093, 126672093, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 123213798, 119726616, 150093361, 162860960],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 2514549, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5160671, 3178161, 3275780, 2568959, 2356380]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 123213798, 119726616, 150142031, 162860960],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 2501461, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5143316, 3178161, 3275780, 2568148, 2356380]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 123213799, 121152150, 149648285, 164189741],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 2638331, 3748711, 1841925, 1841925, 1841925, 1841925, 3748711, 3748711, 3748711, 3748711, 5319374, 3178161, 3235874, 2576369, 2334256]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619600, 138619600, 138619600, 138619600, 161981780, 105969418, 170456466, 199050663, 199050663, 199050663, 105969418, 105969418, 105969418, 105969418, 80326816, 124045802, 120535072, 150627112, 163622705],[2804171, 2804171, 2804171, 2804171, 2804170, 2804171, 2804171, 2804171, 2804171, 2804171, 2371018, 3723202, 2229916, 1884621, 1884621, 1884621, 3723202, 3723202, 3723202, 3723202, 4970348, 3154870, 3253149, 2560072, 2343697]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115389913, 216745918, 216745918, 216745918, 216745918, 115389913, 115389913, 115389913, 115389913, 79334919, 125137531, 123623394, 150434725, 164840638],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2422753, 3397180, 1724044, 1724044, 1724044, 1724044, 3397180, 3397180, 3397180, 3397180, 5038949, 3124309, 3166695, 2563275, 2323419]⟩,
⟨46746,114044285285,7944632776,0,0,0,0,[128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 181858836, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 86672045, 123213798, 119726616, 151857825, 162860960],[3035337, 3035337, 3035337, 3035337, 3035337, 3035337, 3035337, 3035337, 3035337, 3035337, 2092224, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 4592289, 3178161, 3275780, 2539580, 2356380]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 123213798, 119726616, 150378729, 162860960],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2437811, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5058916, 3178161, 3275780, 2564207, 2356380]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 172943736, 114057551, 214243237, 214243237, 214243237, 214243237, 114057551, 114057551, 114057551, 114057551, 83826133, 126774565, 123186606, 151305835, 165561613],[2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2199881, 3442031, 1744650, 1744650, 1744650, 1744650, 3442031, 3442031, 3442031, 3442031, 4761518, 3078482, 3178922, 2548771, 2311415]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 165588722, 108630752, 204049655, 204049655, 204049655, 204049655, 108630752, 108630752, 108630752, 108630752, 81478237, 124943679, 121407537, 150850440, 164444761],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2310963, 3630685, 1828578, 1828578, 1828578, 1828578, 3630685, 3630685, 3630685, 3630685, 4901132, 3129735, 3228725, 2556353, 2330010]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134941997, 251394156, 251394156, 202924354, 251394156, 134941997, 134941997, 134941997, 134941997, 86522185, 132008791, 130033158, 151828758, 165994410],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2097893, 2884915, 1441019, 1441019, 1837843, 1441019, 2884915, 2884915, 2884915, 2884915, 4601200, 2949316, 2992693, 2540064, 2304209]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 150383529, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 76624378, 123213798, 119726616, 149908992, 162860960],[3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 2564127, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5226412, 3178161, 3275780, 2572028, 2356380]⟩]
private theorem success : checkAll pk2_29_17_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_16_0 lg mn ≤ 112696950044875455 := by decide +kernel
theorem cert : Cert pk2_29_17_16_0 ![5000000000000,1490000000000,0,0] 112696950044875455 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_16_0 112696950044875455 ≤ 115071982711823351 := by decide +kernel
end pk2_29_17_16_0_v

namespace pk2_29_17_1_0_v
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
![1838083975963,243398081404,72771703163,1569683880],
![4479647004648,146893505550,0,0],
![42327724823549,0,0,159057570],
![0,894131657231,28805307836,0],
![16794677047302,0,22429449468,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1676771950478,114003092920,19819700208,513091060]
  | some i => match i.val with
    | 1 => ![440573468958,116725540303,19849714373,406453924]
    | 3 => ![440573468958,116725540303,19849714373,406453924]
    | 4 => ![440573468958,116725540303,19849714373,406453924]
    | 5 => ![1873930394791,114003092920,19819700208,456042760]
    | 7 => ![1890046952036,114003092920,19819700208,451529008]
    | 9 => ![1726548253273,114003092920,21734845792,497318467]
    | 10 => ![2050676409716,116208541302,20521026086,424496079]
    | 12 => ![1986969539385,115285243870,23140220633,429013398]
    | 13 => ![2458232584869,114056074321,19819700208,449775125]
    | 15 => ![1968426998614,115016512015,19819700208,449775125]
    | 16 => ![2275013455889,119996517104,22765583235,371113597]
    | 17 => ![2124629121788,117280330988,21261054050,398779478]
    | 18 => ![2448589101497,123432901313,28577004172,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,116696752892,19843875872,135946601,2862858,100334165,3946129,[80772199, 80772199, 80772199, 80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,116696752892,19843875872,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 123213798, 119726616, 156398788, 169722927],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 2514549, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5160671, 3178161, 3275780, 2463974, 2242129]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 123213798, 119726616, 156447458, 169722927],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 2501461, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5143316, 3178161, 3275780, 2463164, 2242129]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 123213798, 121984892, 155953712, 171051708],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 2638331, 3748711, 1841925, 1841925, 1841925, 1841925, 3748711, 3748711, 3748711, 3748711, 5319374, 3178161, 3212563, 2471385, 2222728]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 161981780, 106025487, 199155982, 199155982, 199155982, 199155982, 106025487, 106025487, 106025487, 106025487, 80326816, 124064718, 120553453, 156932539, 170501991],[2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2371018, 3721253, 1883349, 1883349, 1883349, 1883349, 3721253, 3721253, 3721253, 3721253, 4970348, 3154341, 3252634, 2455087, 2229366]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115445983, 216851237, 216851237, 216851237, 216851237, 115445983, 115445983, 115445983, 115445983, 79334919, 124488666, 123641776, 156740152, 171702605],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2422753, 3395611, 1723177, 1723177, 1723177, 1723177, 3395611, 3395611, 3395611, 3395611, 5038949, 3142473, 3166180, 2458291, 2214868]⟩,
⟨46746,114027927428,7948159370,0,0,0,0,[128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 181859745, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 86672336, 123213798, 119726616, 158163308, 169722927],[3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 2092213, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 4592272, 3178161, 3275780, 2434595, 2242129]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059792, 133059792, 133059792, 133059793, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 123213798, 119726616, 156684156, 169722927],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2437811, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5058916, 3178161, 3275780, 2459223, 2242129]⟩,
⟨48940,119966944847,9248530741,0,0,0,0,[153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 172923486, 114098680, 214320492, 202924354, 202924354, 214320492, 114098680, 114098680, 114098680, 114098680, 83819669, 126788441, 123200089, 157610009, 172422542],[2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2200125, 3440602, 1744014, 1837843, 1837843, 1744014, 3440602, 3440602, 3440602, 3440602, 4761902, 3078094, 3178545, 2443808, 2206174]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618593, 143618593, 143618593, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 165588722, 108686821, 204154974, 204154974, 204154974, 204154974, 108686821, 108686821, 108686821, 108686821, 81478237, 124962596, 121425918, 157155867, 171324047],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2310963, 3628736, 1827711, 1827711, 1827711, 1827711, 3628736, 3628736, 3628736, 3628736, 4901132, 3129206, 3228210, 2451369, 2219439]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134998067, 251394156, 250671240, 251394156, 251394156, 134998067, 134998067, 134998067, 134998067, 86522185, 131554356, 130051539, 158134185, 172856377],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2097893, 2883684, 1441019, 1444722, 1441019, 1441019, 2883684, 2883684, 2883684, 2883684, 4601200, 2959294, 2992289, 2435080, 2200935]⟩,
⟨45067,113974958739,10048144943,0,0,0,0,[113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 143745129, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 74505242, 123213798, 119726616, 155803394, 169722927],[3466810, 3466810, 3466810, 3466810, 3466810, 3466810, 3466810, 3466810, 3466810, 3466810, 2691635, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5375647, 3178161, 3275780, 2473887, 2242129]⟩]
private theorem success : checkAll pk2_29_17_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_1_0 lg mn ≤ 114660430543061176 := by decide +kernel
theorem cert : Cert pk2_29_17_1_0 ![5000000000000,1490000000000,0,0] 114660430543061176 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_1_0 114660430543061176 ≤ 117006862200992602 := by decide +kernel
end pk2_29_17_1_0_v

namespace pk2_29_1_0_0_v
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
![1270423459332,21729018585,4047040429,0],
![0,70855596864,4898903352,610560090],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975962,426548330080,0,370914651],
![6101699898751,0,76056596084,1106729109],
![42442277363392,0,0,159057570],
![0,857874914103,28794902721,0],
![17341332898281,0,24292299551,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812878347950,113350520563,19835290679,473140862]
  | some i => match i.val with
    | 1 => ![440573235202,116656456417,19865305369,406453776]
    | 3 => ![440573235202,116656456417,19865305369,406453924]
    | 4 => ![440573235202,116656456417,19865305369,406453924]
    | 5 => ![1873930529158,113866803464,19835290679,456042760]
    | 7 => ![1890047086404,114003092920,19835290679,451529008]
    | 9 => ![1726548419613,113350520563,21744487602,497319272]
    | 10 => ![2050676544083,116208541302,20521025716,424496163]
    | 12 => ![1986969705725,115285243870,23140233637,429013398]
    | 13 => ![2037224334888,114072436104,19835290679,449233257]
    | 15 => ![1968427132981,115016512015,19835290679,449233257]
    | 16 => ![2275428519229,120004736550,22769748518,371044465]
    | 17 => ![2124629256156,117280330988,21261054580,398779473]
    | 18 => ![2448588944905,123432901313,28577018024,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199362, 123599381, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 127199362, 123599381, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 126672093, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 127199362, 123599381, 161643121, 175429710],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 2514549, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5160671, 3066591, 3167367, 2376657, 2169861]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761529, 127761529, 127761528, 127761529, 127761529, 127761528, 127761529, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 127199362, 123599381, 161691791, 175429710],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 2501461, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5143316, 3066591, 3167367, 2375847, 2169861]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 127199362, 125850627, 161198045, 176758492],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 2638331, 3748711, 1841925, 1841925, 1841925, 1841925, 3748711, 3748711, 3748711, 3748711, 5319374, 3066591, 3104347, 2384067, 2153815]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619601, 138619600, 138619600, 138619600, 138619601, 138619601, 138619600, 138619600, 138619600, 138619600, 161981780, 105969418, 199050663, 199050663, 199050663, 199050663, 105969418, 105969418, 105969418, 105969418, 80326816, 128031366, 124407837, 162176872, 176191455],[2804170, 2804171, 2804171, 2804171, 2804170, 2804170, 2804171, 2804171, 2804171, 2804171, 2371018, 3723202, 1884621, 1884621, 1884621, 1884621, 3723202, 3723202, 3723202, 3723202, 4970348, 3043300, 3144736, 2367770, 2160662]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115389913, 216745918, 216745918, 216745918, 216745918, 115389913, 115389913, 115389913, 115389913, 79334919, 129597362, 127496159, 161984485, 177409389],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2422753, 3397180, 1724044, 1724044, 1724044, 1724044, 3397180, 3397180, 3397180, 3397180, 5038949, 3002261, 3058282, 2370973, 2145955]⟩,
⟨46746,114044285285,7944632776,0,0,0,0,[128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 161325673, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 80117371, 127199362, 123599381, 162136248, 175429710],[3035337, 3035337, 3035337, 3035337, 3035337, 3035337, 3035337, 3035337, 3035337, 3035337, 2381942, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 4984834, 3066591, 3167367, 2368446, 2169861]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793, 133059792, 133059793, 133059793, 133059793, 133059793, 133059792, 133059792, 133059792, 133059792, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 127199362, 123599381, 161928489, 175429710],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2437811, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5058916, 3066591, 3167367, 2371906, 2169861]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 172943736, 114057551, 214243237, 214243237, 214243237, 214243237, 114057551, 114057551, 114057551, 114057551, 83826133, 130760129, 127059371, 162855595, 178130363],[2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2199881, 3442031, 1744650, 1744650, 1744650, 1744650, 3442031, 3442031, 3442031, 3442031, 4761518, 2976732, 3070509, 2356469, 2137248]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 165588722, 108630752, 204049655, 204049655, 204049655, 202924354, 108630752, 108630752, 108630752, 108630752, 81478237, 128929243, 125280302, 162400200, 177013512],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2310963, 3630685, 1828578, 1828578, 1828578, 1837843, 3630685, 3630685, 3630685, 3630685, 4901132, 3018165, 3120312, 2364052, 2150735]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134941997, 202924354, 250671240, 202924354, 250671240, 134941997, 134941997, 134941997, 134941997, 86522185, 136358229, 133905923, 163378518, 178563160],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2097893, 2884915, 1837843, 1444722, 1837843, 1444722, 2884915, 2884915, 2884915, 2884915, 4601200, 2853821, 2907663, 2347763, 2132022]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 150383529, 103503336, 194418429, 170456466, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 76624378, 127199362, 123599381, 161458751, 175429710],[3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 2564127, 3812184, 1940558, 2229916, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5226412, 3066591, 3167367, 2379727, 2169861]⟩]
private theorem success : checkAll pk2_29_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_1_0_0 lg mn ≤ 116733944527216115 := by decide +kernel
theorem cert : Cert pk2_29_1_0_0 ![5000000000000,1490000000000,0,0] 116733944527216115 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_1_0_0 116733944527216115 ≤ 119108977194164011 := by decide +kernel
end pk2_29_1_0_0_v
end
end Band78A1.Early80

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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165988811484,0,0,511247368],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112502033676,18307969505,0,192271513],
![0,0,0,0],
![0,0,0,0],
![2358005636192,121219182739,9060330999,394350916],
![0,0,94577694,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1439499155105,376000487509,82897964908,339187806],
![4974723732660,0,0,1068442830],
![39519862103638,0,0,0],
![0,695502914501,36834768913,0],
![16133335159506,186653170880,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1037840579223,116138680058,19047574644,526298495]
  | some i => match i.val with
    | 1 => ![440467767739,126123722824,17717629323,408005147]
    | 3 => ![440467767739,126123722824,17717629323,408005147]
    | 4 => ![440467767739,126123722824,17717629323,408005147]
    | 5 => ![972853720069,92400380581,17687622386,561241107]
    | 7 => ![1040210979223,93139779791,19549371629,524186347]
    | 9 => ![917749114129,92661937486,17711864601,598022363]
    | 10 => ![1064830795629,95730242551,19723634728,511450863]
    | 12 => ![849604579223,94705225495,21171977229,648316611]
    | 13 => ![1234028609369,92400380581,17687622386,555575695]
    | 15 => ![995484981669,92400380581,17687622386,555575695]
    | 16 => ![937366736549,92512952266,17687622386,584901423]
    | 17 => ![1076556609769,93899995019,17687622386,555575695]
    | 18 => ![1044082979223,93228233361,20877948493,522056331]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126122942821,17716553611,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179727, 129410489, 148042798, 162860960],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 2569106, 4279361, 2098531, 2098531, 2098531, 2098531, 4279361, 4279361, 4279361, 4279361, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨66736,126122942821,17716553611,135946601,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 148042798, 162860960],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 2569106, 4279361, 2098531, 2098531, 2098531, 2098531, 4279361, 4279361, 4279361, 4279361, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨66736,126122942821,17716553611,135946601,2863339,100334165,3946792,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336739, 133179726, 129410489, 148042798, 162860960],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 2569106, 4279361, 2098531, 2098531, 2098531, 2098531, 4279361, 4279361, 4279361, 4279361, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨53888,92316274869,16891577625,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 167985210, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76042796, 133179726, 129410489, 149149538, 162860960],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3379798, 3379798, 2271444, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5267520, 2924099, 3006869, 2585107, 2356776]⟩,
⟨49888,93056011649,14537052863,0,61995776,0,61995776,[111204868, 111204868, 111204868, 111204868, 111204868, 111204868, 111204868, 86539968, 123232025, 123232025, 171271246, 103252615, 193947479, 193947479, 193947479, 193947479, 103252615, 103252615, 103252615, 103252615, 77091777, 133694984, 131606359, 149352997, 163945346],[3541795, 3541795, 3541795, 3541795, 3541795, 3541795, 3541795, 4600916, 3178185, 3178185, 2220450, 3823423, 1946572, 1946572, 1946572, 1946572, 3823423, 3823423, 3823423, 3823423, 5194959, 2912784, 2958649, 2581719, 2338718]⟩,
⟨53272,92316274869,17710831899,0,61995776,0,61995776,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 165296916, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 75184628, 133179726, 129410489, 148983089, 162860960],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 2316211, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5326881, 2924099, 3006869, 2587879, 2356776]⟩,
⟨58946,95647599134,19722588372,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 172472330, 103782462, 194942732, 194942732, 194942732, 194942732, 103782462, 103782462, 103782462, 103782462, 77475191, 135500133, 131780058, 149427364, 164006895],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 2205944, 3801025, 1934552, 1934552, 1934552, 1934552, 3801025, 3801025, 3801025, 3801025, 5168437, 2873144, 2954835, 2580481, 2337693]⟩,
⟨51784,94622174731,14773192841,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 161972462, 100166280, 202924354, 204911031, 204911031, 202924354, 100166280, 100166280, 100166280, 100166280, 74123383, 134785882, 133519809, 148777251, 163468830],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 2371572, 3953889, 1838152, 1821792, 1821792, 1838152, 3953889, 3953889, 3953889, 3953889, 5406948, 2888828, 2916631, 2591307, 2346653]⟩,
⟨46746,92316274869,12628979700,0,61995776,0,61995776,[107746534, 107746534, 107746534, 107746534, 107746534, 107746534, 107746534, 101090861, 119508248, 119508248, 180726701, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 80110183, 133179726, 129410489, 149938443, 162860960],[3662039, 3662039, 3662039, 3662039, 3662039, 3662039, 3662039, 3914805, 3282444, 3282444, 2106250, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 4986168, 2924099, 3006869, 2571970, 2356776]⟩,
⟨49416,92316274869,14508414291,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 118450550, 118450550, 169089281, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 76395242, 133179726, 129410489, 149217898, 162860960],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 4800617, 3312058, 3312058, 2253058, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5243140, 2924099, 3006869, 2583969, 2356776]⟩,
⟨48940,92316274869,15000174719,0,61995776,0,61995776,[100210199, 100210199, 100210199, 100210199, 100210199, 100210199, 100210199, 78818937, 112237357, 112237357, 166253970, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75490143, 133179726, 129410489, 149042346, 162860960],[3952032, 3952032, 3952032, 3952032, 3952032, 3952032, 3952032, 5075487, 3505896, 3505896, 2300273, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5305748, 2924099, 3006869, 2586892, 2356776]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 119508248, 119508248, 173044389, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 77657806, 133179726, 129410489, 149462783, 162860960],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3282444, 3282444, 2199034, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5155805, 2924099, 3006869, 2579891, 2356776]⟩,
⟨50132,93144553019,14523007391,0,61995776,0,61995776,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 171460142, 106033609, 202924354, 202924354, 202924354, 202924354, 106033609, 106033609, 106033609, 106033609, 77152077, 133756657, 133173077, 149364693, 163955026],[3527403, 3527403, 3527403, 3527403, 3527403, 3527403, 3527403, 4583627, 3166595, 3166595, 2218169, 3721596, 1838152, 1838152, 1838152, 1838152, 3721596, 3721596, 3721596, 3721596, 5190788, 2911429, 2924245, 2581524, 2338557]⟩,
⟨57995,116137900055,19046487375,0,61995776,0,61995776,[110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 86362010, 122978615, 122978615, 171155606, 101350268, 190374152, 190374152, 190374152, 190374152, 101350268, 101350268, 101350268, 101350268, 77054862, 134797742, 130982712, 149345837, 163939420],[3550606, 3550606, 3550606, 3550606, 3550606, 3550606, 3550606, 4611500, 3185280, 3185280, 2221847, 3903839, 1989730, 1989730, 1989730, 1989730, 3903839, 3903839, 3903839, 3903839, 5197513, 2888568, 2972344, 2581838, 2338817]⟩]
private theorem success : checkAll pk2_21_20_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_20_0 lg mn ≤ 105761087410384164 := by decide +kernel
theorem cert : Cert pk2_21_20_20_0 ![5000000000000,1490000000000,0,0] 105761087410384164 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_20_0 105761087410384164 ≤ 108207959595902975 := by decide +kernel
end pk2_21_20_20_0_v

namespace pk2_21_21_17_0_v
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
![1346840970529,192988279829,80089881904,1526832599],
![4974723732660,186463527467,0,0],
![0,0,0,0],
![39519862103638,882156085380,14605309052,0],
![16133335159506,0,22229459862,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1281212322309,106344333511,18831971489,560158339]
  | some i => match i.val with
    | 1 => ![440467445062,121053098501,18861978427,406673145]
    | 3 => ![415725217396,121200190648,18861978427,431240375]
    | 4 => ![415725217396,121200189656,18861978427,431240375]
    | 5 => ![1429347436729,106344333511,18831971489,499246719]
    | 7 => ![1448792245829,106344333511,18831971489,492692835]
    | 9 => ![1329850995389,106344333511,18831971489,539799755]
    | 10 => ![1564293120749,106344333511,18831971489,458517793]
    | 12 => ![1401431749983,106344333511,21477871421,509838635]
    | 13 => ![1850476613509,106344333511,18831971489,458517793]
    | 15 => ![1485477004429,106344333511,18831971489,480328027]
    | 16 => ![1651501277009,108172631097,19881815189,429865906]
    | 17 => ![1604608283309,107086027145,19317300089,442261970]
    | 18 => ![1736394949983,109969800831,22754890733,406574003]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 155837848, 96372540, 200339273, 200339273, 200339273, 200339273, 96372540, 96372540, 96372540, 96372540, 70722064, 133179726, 129410489, 148117535, 162860960],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 2473729, 4114258, 1869374, 1869374, 1869374, 1869374, 4114258, 4114258, 4114258, 4114258, 5677703, 2924099, 3006869, 2602293, 2356776]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336739, 133179726, 129410489, 148042798, 162860960],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 2493830, 4145813, 1869374, 1869374, 1869374, 1869374, 4145813, 4145813, 4145813, 4145813, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 148042798, 162860960],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 2493830, 4145813, 1869374, 1869374, 1869374, 1869374, 4145813, 4145813, 4145813, 4145813, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨53888,106260227800,13798329907,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 170456466, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 78533092, 133179726, 129410489, 149632553, 162860960],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3677275, 3373284, 3373284, 2230291, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5095260, 2924099, 3006869, 2577064, 2356776]⟩,
⟨49888,106260227800,11676384022,0,61995776,0,61995776,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 170456466, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 78835914, 133179726, 129410489, 149691288, 162860960],[3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3626518, 3329001, 3329001, 2230291, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5074313, 2924099, 3006869, 2576086, 2356776]⟩,
⟨53272,106260227800,14771266645,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 175452703, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 76983593, 133179726, 129410489, 149332014, 162860960],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 2169947, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5202442, 2924099, 3006869, 2582068, 2356776]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 110767627, 127240336, 127240336, 186890028, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80634660, 133179726, 129410489, 150040170, 162860960],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3556998, 3065958, 3065958, 2031810, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 4952126, 2924099, 3006869, 2570276, 2356776]⟩,
⟨51784,106260227800,12176495281,0,61995776,0,61995776,[113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 105212537, 113993085, 113993085, 178944779, 110662224, 218219330, 218219330, 218219330, 218219330, 110662224, 110662224, 110662224, 110662224, 78098347, 133179726, 132531065, 149548230, 164106931],[3444851, 3444851, 3444851, 3444851, 3444851, 3444851, 3444851, 3750144, 3444851, 3444851, 2127771, 3560663, 1712201, 1712201, 1712201, 1712201, 3560663, 3560663, 3560663, 3560663, 5125332, 2924099, 2938343, 2578468, 2336027]⟩,
⟨46746,106260227800,9622799577,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 110767627, 127240336, 127240336, 200339273, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 85091513, 133179726, 129410489, 150904616, 162860960],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3556998, 3065958, 3065958, 1869374, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 4687061, 2924099, 3006869, 2555881, 2356776]⟩,
⟨49416,106260227800,11504899375,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 110767627, 120829392, 120829392, 183044962, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79407223, 133179726, 129410489, 149802098, 162860960],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3556998, 3245455, 3245455, 2078250, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5034794, 2924099, 3006869, 2574240, 2356776]⟩,
⟨48940,108089382139,11719194637,0,61995776,0,61995776,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 191144490, 110431857, 207432812, 207432812, 202924354, 207432812, 110431857, 110431857, 110431857, 110431857, 81992786, 134453809, 130648512, 150303591, 164027453],[2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 3157060, 2898754, 2898754, 1980426, 3568672, 1801026, 1801026, 1838152, 1801026, 3568672, 3568672, 3568672, 3568672, 4871353, 2896120, 2979683, 2565889, 2337351]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 117621765, 130519585, 130519585, 188856808, 108401227, 202924354, 203618521, 203618521, 203618521, 108401227, 108401227, 108401227, 108401227, 81262503, 133696604, 129982811, 150161946, 163400214],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3335263, 2982514, 2982514, 2008056, 3639276, 1838152, 1832436, 1832436, 1832436, 3639276, 3639276, 3639276, 3639276, 4914786, 2912748, 2994301, 2568248, 2347796]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 195286040, 120767914, 226847837, 226847837, 226847837, 226847837, 120767914, 120767914, 120767914, 120767914, 83314867, 135706161, 134036984, 150560020, 164944339],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 1930406, 3247176, 1641146, 1641146, 1641146, 1641146, 3247176, 3247176, 3247176, 3247176, 4792724, 2868619, 2905274, 2561619, 2322082]⟩,
⟨45067,106260227800,11520359996,0,61995776,0,61995776,[104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 96187069, 104214393, 104214393, 170456466, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 76226123, 133179726, 129410489, 149185096, 162860960],[3784849, 3784849, 3784849, 3784849, 3784849, 3784849, 3784849, 4122098, 3784849, 3784849, 2230291, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5254838, 2924099, 3006869, 2584515, 2356776]⟩]
private theorem success : checkAll pk2_21_21_17_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_17_0 lg mn ≤ 108921143073664614 := by decide +kernel
theorem cert : Cert pk2_21_21_17_0 ![5000000000000,1490000000000,0,0] 108921143073664614 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_17_0 108921143073664614 ≤ 111267583519325591 := by decide +kernel
end pk2_21_21_17_0_v

namespace pk2_21_21_21_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165988811484,0,0,511247368],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,637178145],
![112502033677,15408121839,0,0],
![0,0,0,0],
![0,0,0,0],
![2358005636192,122548165400,9676933806,0],
![0,0,89300203,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1439499155105,185102955445,0,1267319389],
![4974723732660,190897532064,82897964908,0],
![39519862103638,0,0,140311248],
![0,882156085380,36834768913,0],
![16133335159506,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036033872588,93971245586,17076297070,526484195]
  | some i => match i.val with
    | 1 => ![440467767738,128832512484,17106304006,408005147]
    | 3 => ![440467767738,128832512484,17106304006,408005147]
    | 4 => ![440467767738,128832512484,17106304006,408005147]
    | 5 => ![972853720068,93971245586,17076297070,561241107]
    | 7 => ![1014346579222,93971245586,19227679017,538414919]
    | 9 => ![917749114128,95243934484,17100539285,598022363]
    | 10 => ![1064830795628,99418893596,18889187285,510642423]
    | 12 => ![849604579222,97662099220,20530215497,648316611]
    | 13 => ![1234759589848,93971245586,17076297070,505019978]
    | 15 => ![995484981668,93971245586,17076297070,548791199]
    | 16 => ![966371896328,93971245586,17076297070,565501879]
    | 17 => ![1076556609768,93971245586,17101068729,505019978]
    | 18 => ![1025091779222,93971245586,20266623177,532503651]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 148042798, 162860960],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 2569106, 4279361, 2098531, 2098531, 2098531, 2098531, 4279361, 4279361, 4279361, 4279361, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨66736,128831732481,17105228294,135946601,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 148042798, 162860960],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 2569106, 4279361, 2098531, 2098531, 2098531, 2098531, 4279361, 4279361, 4279361, 4279361, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨66736,128831732481,17105228294,135946601,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 148042798, 162860960],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 2569106, 4279361, 2098531, 2098531, 2098531, 2098531, 4279361, 4279361, 4279361, 4279361, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨53888,93887139874,16543105809,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 167985210, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76042796, 133179726, 129410489, 149149538, 162860960],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3398094, 3398094, 2271444, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5267520, 2924099, 3006869, 2585107, 2356776]⟩,
⟨49888,93887139874,14356990481,0,61995776,0,61995776,[108439813, 108439813, 108439813, 108439813, 108439813, 108439813, 108439813, 84598202, 120466971, 120466971, 170009449, 104294460, 195904458, 195904458, 195904458, 195904458, 104294460, 104294460, 104294460, 104294460, 76688981, 133179726, 131947907, 149274871, 163880685],[3637934, 3637934, 3637934, 3637934, 3637934, 3637934, 3637934, 4716400, 3255602, 3255602, 2237735, 3782065, 1922937, 1922937, 1922937, 1922937, 3782065, 3782065, 3782065, 3782065, 5222821, 2924099, 2951149, 2583020, 2339795]⟩,
⟨53272,95216122534,17099506583,0,61995776,0,61995776,[98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 165296916, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75184628, 133179726, 129410489, 148983089, 162860960],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 2316211, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5326881, 2924099, 3006869, 2587879, 2356776]⟩,
⟨58946,99418113593,18888140929,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 172472330, 102979864, 193435150, 193435150, 193435150, 193435150, 102979864, 102979864, 102979864, 102979864, 77475191, 135347533, 131516943, 149427364, 164006895],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 2205944, 3834953, 1952760, 1952760, 1952760, 1952760, 3834953, 3834953, 3834953, 3834953, 5168437, 2876495, 2960612, 2580481, 2337693]⟩,
⟨51784,97522022397,14126175052,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 161972462, 100166280, 204705382, 204705382, 204705382, 204705382, 100166280, 100166280, 100166280, 100166280, 74123383, 135711574, 133483917, 148777251, 163468830],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 2371572, 3953889, 1823486, 1823486, 1823486, 1823486, 3953889, 3953889, 3953889, 3953889, 5406948, 2868500, 2917419, 2591307, 2346653]⟩,
⟨46746,93887139874,12290316541,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 101145736, 115377671, 115377671, 180762359, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 80121566, 133179726, 129410489, 149940651, 162860960],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3912485, 3398094, 3398094, 2105819, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 4985381, 2924099, 3006869, 2571933, 2356776]⟩,
⟨49416,93887139874,14170051382,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 169089281, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76395242, 133179726, 129410489, 149217898, 162860960],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 4800617, 3398094, 3398094, 2253058, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5243140, 2924099, 3006869, 2583969, 2356776]⟩,
⟨48940,93898177097,14671121628,0,61995776,0,61995776,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 167668988, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75941850, 133179726, 129410489, 149129959, 162860960],[3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 4930607, 3399200, 3399200, 2276710, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5274502, 2924099, 3006869, 2585433, 2356776]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 173044389, 96554422, 181365739, 181365739, 181365739, 181365739, 96554423, 96554422, 96554422, 96554422, 77657806, 133179726, 129410489, 149462783, 162860960],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3398094, 3398094, 2199034, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5155805, 2924099, 3006869, 2579891, 2356776]⟩,
⟨50132,93887139874,14361042953,0,61995776,0,61995776,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 170533660, 105460658, 202924354, 202924354, 202924354, 202924354, 105460658, 105460658, 105460658, 105460658, 76856322, 133179726, 133173077, 149307328, 163907548],[3597993, 3597993, 3597993, 3597993, 3597993, 3597993, 3597993, 4668422, 3223439, 3223439, 2229358, 3741517, 1838152, 1838152, 1838152, 1838152, 3741517, 3741517, 3741517, 3741517, 5211246, 2924099, 2924245, 2582480, 2339347]⟩,
⟨45067,93887139874,13881537132,0,61995776,0,61995776,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 171067474, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 77026728, 133179726, 129410489, 149340380, 162860960],[3557321, 3557321, 3557321, 3557321, 3557321, 3557321, 3557321, 4619566, 3398094, 3398094, 2222911, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5199459, 2924099, 3006869, 2581929, 2356776]⟩]
private theorem success : checkAll pk2_21_21_21_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_21_0 lg mn ≤ 102444932476700769 := by decide +kernel
theorem cert : Cert pk2_21_21_21_0 ![5000000000000,1490000000000,0,0] 102444932476700769 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_21_0 102444932476700769 ≤ 104791372922361746 := by decide +kernel
end pk2_21_21_21_0_v

namespace pk2_21_21_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165988811485,0,0,511247368],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112502033677,15408121839,0,192271513],
![0,0,0,0],
![0,0,0,0],
![2358005636192,122548165400,8534674152,444906633],
![0,0,1231559857,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1439499155105,376000487509,82897964908,1407630636],
![4974723732660,0,0,0],
![41607336782235,0,0,0],
![0,679291462334,19006673848,0],
![16790647291951,202864623047,24003865390,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960284680131,102964517903,17100209986,569573063]
  | some i => match i.val with
    | 1 => ![440467756695,128832512484,17106304006,408005147]
    | 3 => ![440467756695,128832512484,17106304006,408005147]
    | 4 => ![440467756695,128832512484,17106304006,408005147]
    | 5 => ![972853704091,94180222218,17076297045,561241107]
    | 7 => ![1018194168180,94492937108,19128288351,536298223]
    | 9 => ![917749098151,95243934484,17100539285,598022363]
    | 10 => ![1064830779651,99418893596,18889187285,510642423]
    | 12 => ![849604568180,97604471252,20530231631,648316611]
    | 13 => ![1234759573871,93971245586,17076297045,505019978]
    | 15 => ![995484965691,94008555938,17076297045,548791199]
    | 16 => ![966371880351,94229410778,17076297045,565501879]
    | 17 => ![1076556593791,93971245586,17101068729,505019978]
    | 18 => ![1025091768180,93971245586,21043113055,532503651]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336739, 133179726, 129410489, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502177, 5210922, 5210922, 2569106, 4279361, 2098531, 2098531, 2098531, 2098531, 4279361, 4279361, 4279361, 4279361, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 2569106, 4279361, 2098531, 2098531, 2098531, 2098531, 4279361, 4279361, 4279361, 4279361, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 2569106, 4279361, 2098531, 2098531, 2098531, 2098531, 4279361, 4279361, 4279361, 4279361, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨53888,93887139874,16543105809,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 167985210, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76042796, 133179726, 129410489, 155454965, 169722927],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3398094, 3398094, 2271444, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5267520, 2924099, 3006869, 2480105, 2242506]⟩,
⟨49888,94409055090,14243918521,0,61995776,0,61995776,[108851148, 108851148, 108851148, 108851148, 108851148, 108851148, 108851148, 84887062, 120878305, 120878305, 170197156, 103936882, 195232791, 195232791, 195232791, 195232791, 103936882, 103936882, 103936882, 103936882, 76748902, 133543262, 131830682, 155591920, 170752271],[3623632, 3623632, 3623632, 3623632, 3623632, 3623632, 3623632, 4699220, 3244085, 3244085, 2234609, 3794498, 1931049, 1931049, 1931049, 1931049, 3794498, 3794498, 3794498, 3794498, 5218677, 2916116, 2953723, 2477825, 2226718]⟩,
⟨53272,95216122534,17099506583,0,61995776,0,61995776,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 165296916, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75184628, 133179726, 129410489, 155288516, 169722927],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 2316211, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5326881, 2924099, 3006869, 2482877, 2242506]⟩,
⟨58946,99418113593,18888140929,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 172472330, 102979864, 193435150, 193435150, 193435150, 193435150, 102979864, 102979864, 102979864, 102979864, 77475191, 135347533, 131516943, 155732791, 170868862],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 2205944, 3834953, 1952760, 1952760, 1952760, 1952760, 3834953, 3834953, 3834953, 3834953, 5168437, 2876495, 2960612, 2475479, 2225310]⟩,
⟨51784,97522022397,14126175052,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 161972462, 100166280, 204705382, 204705382, 202924354, 204705382, 100166280, 100166280, 100166280, 100166280, 74123383, 135711574, 133483917, 155082678, 170330797],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 2371572, 3953889, 1823486, 1823486, 1838152, 1823486, 3953889, 3953889, 3953889, 3953889, 5406948, 2868500, 2917419, 2486305, 2232383]⟩,
⟨46746,93887139874,12290316541,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 101145736, 115377671, 115377671, 173044389, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 80121566, 133179726, 129410489, 156246078, 169722927],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3912485, 3398094, 3398094, 2199034, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 4985381, 2924099, 3006869, 2466931, 2242506]⟩,
⟨49416,93887139874,14170051382,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 169089281, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76395242, 133179726, 129410489, 155523325, 169722927],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 4800617, 3398094, 3398094, 2253058, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5243140, 2924099, 3006869, 2478967, 2242506]⟩,
⟨48940,93898177097,14671121628,0,61995776,0,61995776,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 167668988, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 75941850, 133179727, 129410489, 155435386, 169722927],[3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 4930607, 3399200, 3399200, 2276710, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5274502, 2924099, 3006869, 2480431, 2242506]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 173044389, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 77657806, 133179726, 129410489, 155768210, 169722927],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3398094, 3398094, 2199034, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5155805, 2924099, 3006869, 2474889, 2242506]⟩,
⟨50132,93887139874,14361042953,0,61995776,0,61995776,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 170533660, 105460658, 170456466, 208170795, 208170795, 208170795, 105460658, 105460658, 105460658, 105460658, 76856322, 133179726, 134088730, 155612755, 170769515],[3597993, 3597993, 3597993, 3597993, 3597993, 3597993, 3597993, 4668422, 3223439, 3223439, 2229358, 3741517, 2230291, 1794949, 1794949, 1794949, 3741517, 3741517, 3741517, 3741517, 5211246, 2924099, 2904137, 2477478, 2226510]⟩,
⟨51867,102963737900,17099156421,0,61995776,0,61995776,[102660273, 102660274, 102660274, 102660274, 102660274, 102660274, 102660274, 80539507, 114687431, 114687431, 167372030, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75847054, 133179726, 129410489, 155416999, 169722927],[3848462, 3848462, 3848462, 3848462, 3848462, 3848462, 3848462, 4957785, 3420709, 3420709, 2281655, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5281060, 2924099, 3006869, 2480737, 2242506]⟩]
private theorem success : checkAll pk2_21_21_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_4_0 lg mn ≤ 105287633322888335 := by decide +kernel
theorem cert : Cert pk2_21_21_4_0 ![5000000000000,1490000000000,0,0] 105287633322888335 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_4_0 105287633322888335 ≤ 107662674777565782 := by decide +kernel
end pk2_21_21_4_0_v

namespace pk2_21_5_0_0_v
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
![2266579083685,33724931797,8828154276,501954909],
![0,88122877702,1990488317,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1346840970529,190439632860,83373986640,355354075],
![6701189126324,224551520404,0,959079005],
![41617060137217,0,0,140311248],
![0,846616739413,44862539728,0],
![17337171977006,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394322069205,103805215235,18831970939,512814471]
  | some i => match i.val with
    | 1 => ![440467563418,121053098501,18861978427,406673145]
    | 3 => ![415724972652,121200190647,18861978427,431240375]
    | 4 => ![415724972652,121200189655,18861978427,431240375]
    | 5 => ![1429347224025,104137327143,18831970939,499246719]
    | 7 => ![1448792033125,104181979895,18831970939,498311063]
    | 9 => ![1329850782685,103830596521,18831970939,539799755]
    | 10 => ![1564293239105,106275429295,18831970939,458517793]
    | 12 => ![1446249161265,104481761355,20935888469,493549903]
    | 13 => ![1589221726045,103927946329,18831970939,503765455]
    | 15 => ![1485477122785,105026666597,18831970939,480328027]
    | 16 => ![1651501064305,108043241379,19881814639,429836865]
    | 17 => ![1604608401665,107017083970,19317299539,442232929]
    | 18 => ![1736394780105,109977244533,24991997973,406947940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 155837848, 96372540, 200339273, 200339273, 200339273, 200339273, 96372540, 96372540, 96372540, 96372540, 70722064, 137165291, 133283254, 159667295, 175429710],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 2473729, 4114258, 1869374, 1869374, 1869374, 1869374, 4114258, 4114258, 4114258, 4114258, 5677703, 2836577, 2921825, 2409959, 2170225]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626069, 200339273, 200339273, 200339273, 200339273, 95626069, 95626069, 95626069, 95626069, 70336739, 137165290, 133283254, 159592557, 175429710],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 2493830, 4145813, 1869374, 1869374, 1869374, 1869374, 4145813, 4145813, 4145813, 4145813, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626069, 95626069, 95626069, 95626069, 70336738, 137165291, 133283254, 159592557, 175429710],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 2493830, 4145813, 1869374, 1869374, 1869374, 1869374, 4145813, 4145813, 4145813, 4145813, 5708377, 2836577, 2921825, 2411203, 2170225]⟩,
⟨53888,104120602478,14272972297,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 170456466, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 78533092, 137165291, 133283254, 161182312, 175429710],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3677275, 3373284, 3373284, 2230291, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5095260, 2836577, 2921825, 2384730, 2170225]⟩,
⟨49888,104164620824,12130393371,0,61995776,0,61995776,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 181255279, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 78835914, 137165290, 133283254, 161241047, 175429710],[3366962, 3366962, 3366962, 3366962, 3366962, 3366962, 3366962, 3626518, 3329001, 3329001, 2099865, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5074313, 2836578, 2921825, 2383752, 2170225]⟩,
⟨53272,103809270410,15287960098,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 175452703, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 76983593, 137165291, 133283254, 160881773, 175429710],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 2169947, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5202442, 2836577, 2921825, 2389735, 2170225]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 186890028, 106655440, 200339273, 200339273, 200339273, 170456466, 106655440, 106655440, 106655440, 106655440, 80634660, 137165290, 133283254, 161589930, 175429710],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3340369, 3065958, 3065958, 2031810, 3699975, 1869374, 1869374, 1869374, 2230291, 3699975, 3699975, 3699975, 3699975, 4952126, 2836578, 2921825, 2377942, 2170225]⟩,
⟨51784,104388589030,12594097761,0,61995776,0,61995776,[117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 108577229, 117638579, 117638579, 181131222, 112014354, 214557080, 214557080, 214557080, 214557080, 112014354, 112014354, 112014354, 112014354, 78796312, 137727202, 135764664, 161233366, 176787725],[3334792, 3334792, 3334792, 3334792, 3334792, 3334792, 3334792, 3633156, 3334792, 3334792, 2101364, 3513650, 1742359, 1742359, 1742359, 1742359, 3513650, 3513650, 3513650, 3513650, 5077052, 2824238, 2867335, 2383880, 2153823]⟩,
⟨46746,103908040080,10129908286,0,61995776,0,61995776,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240336, 127240336, 170456466, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 81022884, 137165291, 133283254, 161665229, 175429710],[3403816, 3403816, 3403816, 3403816, 3403816, 3403816, 3403816, 3704691, 3065958, 3065958, 2230291, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 4929037, 2836577, 2921825, 2376688, 2170225]⟩,
⟨49416,105010563687,11774075901,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 170456466, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79407223, 137165291, 133283254, 161351858, 175429710],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3530760, 3245455, 3245455, 2230291, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5034794, 2836577, 2921825, 2381906, 2170225]⟩,
⟨48940,108028863112,11731783261,0,61995776,0,61995776,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 191144490, 110431857, 207432812, 207432812, 207432812, 207432812, 110431857, 110431857, 110431857, 110431857, 81992786, 138439373, 134521277, 161853350, 176596203],[2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 3157060, 2898754, 2898754, 1980426, 3568672, 1801026, 1801026, 1801026, 1801026, 3568672, 3568672, 3568672, 3568672, 4871353, 2808599, 2894639, 2373555, 2156137]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519584, 130519584, 130519584, 130519584, 130519584, 130519585, 120466049, 130519585, 130519585, 188856808, 108401227, 203618521, 203618521, 203618521, 203618521, 108401227, 108401227, 108401227, 108401227, 81262503, 137754282, 133855576, 161711706, 175968964],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3255628, 2982514, 2982514, 2008056, 3639276, 1832436, 1832436, 1832436, 1832436, 3639276, 3639276, 3639276, 3639276, 4914786, 2823644, 2909257, 2375914, 2163712]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 170456466, 120767914, 241963226, 241963226, 241963226, 241963226, 120767914, 120767914, 120767914, 120767914, 83314867, 142291121, 140547812, 162109780, 177513089],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 2230291, 3247176, 1516674, 1516674, 1516674, 1516674, 3247176, 3247176, 3247176, 3247176, 4792724, 2724017, 2762299, 2369285, 2145063]⟩,
⟨51867,103711580830,16957365854,0,61995776,0,61995776,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 170456466, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 77987628, 137165290, 133283254, 161076515, 175429710],[3464958, 3464958, 3464958, 3464958, 3464958, 3464958, 3464958, 3794498, 3464958, 3464958, 2230291, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5132991, 2836578, 2921825, 2386492, 2170225]⟩]
private theorem success : checkAll pk2_21_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_5_0_0 lg mn ≤ 113237048948964346 := by decide +kernel
theorem cert : Cert pk2_21_5_0_0 ![5000000000000,1490000000000,0,0] 113237048948964346 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_5_0_0 113237048948964346 ≤ 115612090403641793 := by decide +kernel
end pk2_21_5_0_0_v

namespace pk2_21_5_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165988811484,0,0,511247368],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112502033677,15408121839,0,192271513],
![0,0,0,0],
![0,0,0,444906633],
![2358005636192,122548165400,8534674152,0],
![0,0,1231559857,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1439499155105,411539833477,86182069644,1335542365],
![6701189126324,0,0,0],
![41617060137217,0,0,0],
![0,630584655966,20043899170,0],
![17337171977006,216032083448,24818640558,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960284814465,102964517903,17100209986,569573063]
  | some i => match i.val with
    | 1 => ![440467522995,128832512484,17106304006,408005147]
    | 3 => ![440467522995,128832512484,17106304006,408005147]
    | 4 => ![440467522995,128832512484,17106304006,408005147]
    | 5 => ![972853507365,94168546698,17076296519,561241107]
    | 7 => ![1018194334479,94502340114,19128302033,536298223]
    | 9 => ![917748901425,95243934484,17100539285,598022363]
    | 10 => ![1064830734479,99418893596,18889187285,510642423]
    | 12 => ![849604334479,97560684282,20530245313,648316611]
    | 13 => ![1234759708205,93980774280,17076296519,504990937]
    | 15 => ![995484768965,93996880418,17076296519,548791199]
    | 16 => ![966371683625,94217735258,17076296519,565501879]
    | 17 => ![1076556728125,93980695498,17101068729,504990937]
    | 18 => ![1025091934479,93980774280,20266652993,532503651]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 137165290, 133283254, 159592557, 175429710],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 2569106, 4279361, 2098531, 2098531, 2098531, 2098531, 4279361, 4279361, 4279361, 4279361, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨66736,128831732481,17105228294,135946601,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 137165290, 133283254, 159592557, 175429710],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 2569106, 4279361, 2098531, 2098531, 2098531, 2098531, 4279361, 4279361, 4279361, 4279361, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨66736,128831732481,17105228294,135946601,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 137165290, 133283254, 159592557, 175429710],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 2569106, 4279361, 2098531, 2098531, 2098531, 2098531, 4279361, 4279361, 4279361, 4279361, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨53888,93887139874,16543105809,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 167985210, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76042796, 137165290, 133283254, 160699297, 175429710],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3398094, 3398094, 2271444, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5267520, 2836578, 2921825, 2392773, 2170225]⟩,
⟨49888,94409055090,14243918521,0,61995776,0,61995776,[108851148, 108851148, 108851148, 108851148, 108851148, 108851148, 108851148, 84887062, 120878305, 120878305, 170197156, 103936882, 195232791, 195232791, 195232791, 195232791, 103936882, 103936882, 103936882, 103936882, 76748902, 137598476, 135703447, 160836253, 176459055],[3623632, 3623632, 3623632, 3623632, 3623632, 3623632, 3623632, 4699220, 3244085, 3244085, 2234609, 3794498, 1931049, 1931049, 1931049, 1931049, 3794498, 3794498, 3794498, 3794498, 5218677, 2827065, 2868679, 2390493, 2157793]⟩,
⟨53272,95216122534,17099506583,0,61995776,0,61995776,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 165296916, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75184628, 137165291, 133283254, 160532848, 175429710],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 2316211, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5326881, 2836577, 2921825, 2395545, 2170225]⟩,
⟨58946,99418113593,18888140929,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 172472330, 102979864, 193435150, 193435150, 193435150, 193435150, 102979864, 102979864, 102979864, 102979864, 77475191, 139333097, 135389708, 160977123, 176575646],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 2205944, 3834953, 1952760, 1952760, 1952760, 1952760, 3834953, 3834953, 3834953, 3834953, 5168437, 2788974, 2875568, 2388147, 2156385]⟩,
⟨51784,97522022397,14126175052,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 161972462, 100166280, 204705382, 204705382, 202924354, 204705382, 100166280, 100166280, 100166280, 100166280, 74123383, 140138415, 137356682, 160327010, 176037580],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 2371572, 3953889, 1823486, 1823486, 1838152, 1823486, 3953889, 3953889, 3953889, 3953889, 5406948, 2771289, 2832375, 2398973, 2162883]⟩,
⟨46746,93887139874,12290316541,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 101145736, 115377671, 115377671, 173044389, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 80121566, 137165290, 133283254, 161490411, 175429710],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3912485, 3398094, 3398094, 2199034, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 4985381, 2836578, 2921825, 2379599, 2170225]⟩,
⟨49416,93887139874,14170051382,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 169089281, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76395242, 137165290, 133283254, 160767657, 175429710],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 4800617, 3398094, 3398094, 2253058, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5243140, 2836578, 2921825, 2391635, 2170225]⟩,
⟨48940,93898177097,14671121628,0,61995776,0,61995776,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 167668988, 96554422, 170456466, 170456466, 170456466, 181365739, 96554422, 96554422, 96554422, 96554422, 75941850, 137165290, 133283254, 160679718, 175429710],[3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 4930607, 3399200, 3399200, 2276710, 4106569, 2230291, 2230291, 2230291, 2098531, 4106569, 4106569, 4106569, 4106569, 5274502, 2836578, 2921825, 2393099, 2170225]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 173044389, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 77657806, 137165291, 133283254, 161012543, 175429710],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3398094, 3398094, 2199034, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5155805, 2836577, 2921825, 2387557, 2170225]⟩,
⟨50132,93887139874,14361042953,0,61995776,0,61995776,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 170533660, 105460658, 202924354, 202924354, 202924354, 202924354, 105460658, 105460658, 105460658, 105460658, 76856322, 137165290, 137045842, 160857088, 176476299],[3597993, 3597993, 3597993, 3597993, 3597993, 3597993, 3597993, 4668422, 3223439, 3223439, 2229358, 3741517, 1838152, 1838152, 1838152, 1838152, 3741517, 3741517, 3741517, 3741517, 5211246, 2836578, 2839201, 2390146, 2157585]⟩,
⟨51867,102963737900,17099156421,0,61995776,0,61995776,[102660274, 102660274, 102660274, 102660273, 102660273, 102660274, 102660274, 80539507, 114687431, 114687431, 167372030, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75847054, 137165290, 133283254, 160661332, 175429710],[3848462, 3848462, 3848462, 3848462, 3848462, 3848462, 3848462, 4957785, 3420709, 3420709, 2281655, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5281060, 2836578, 2921825, 2393405, 2170225]⟩]
private theorem success : checkAll pk2_21_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_5_4_0 lg mn ≤ 107363120688865933 := by decide +kernel
theorem cert : Cert pk2_21_5_4_0 ![5000000000000,1490000000000,0,0] 107363120688865933 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_5_4_0 107363120688865933 ≤ 109738162143543380 := by decide +kernel
end pk2_21_5_4_0_v

namespace pk2_24_16_0_0_v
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
![922693893096,79405438674,3992982864,0],
![0,0,4909661005,573485322],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1754662022617,390099699934,75373580940,1667223523],
![4478572147332,0,0,0],
![42317568607083,0,0,0],
![0,692319261390,25654767268,0],
![16790647291951,201597855732,25567696642,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2741456837921,127756254260,22525915595,393279852]
  | some i => match i.val with
    | 1 => ![440467756696,128385275102,17282353443,406619652]
    | 3 => ![440467756696,128385275102,17282353443,406619652]
    | 4 => ![440467756696,128385275102,17282353443,406619652]
    | 5 => ![2523622856372,126669139262,20890235531,450151146]
    | 7 => ![2563325637921,126700550246,21062257419,444169976]
    | 9 => ![2300708837921,126669136262,20890235531,451725399]
    | 10 => ![2761396837921,128020809042,22689756827,387583076]
    | 12 => ![2705540037921,132117551620,26996592795,379988911]
    | 13 => ![2703172254192,126669136262,20890235531,450151146]
    | 15 => ![2681043237921,126954677168,22029513355,410539204]
    | 16 => ![3259464837921,140718784348,26782256633,311307291]
    | 17 => ![2891424557292,129746043294,23758161355,355461419]
    | 18 => ![3531714037921,140352705214,33255488299,284289447]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 154348225, 169722927],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,128051655358,17281277731,135946601,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 154348225, 169722927],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,128051655358,17281277731,135946601,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 154348225, 169722927],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨53888,126577744272,9291206872,0,61995776,0,61995776,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 168129387, 107168382, 191334453, 191334453, 191334453, 170456466, 107168382, 107168382, 107168382, 107168382, 80996982, 123213799, 124016971, 157062524, 171969416],[2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2269043, 3682141, 1978132, 1978132, 1978132, 2230291, 3682141, 3682141, 3682141, 3682141, 4930578, 3178695, 3156207, 2453335, 2212018]⟩,
⟨49888,126609196301,7267817889,0,61995776,0,61995776,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 169291694, 107787165, 193538701, 170456466, 193538701, 170456466, 107787165, 107787165, 107787165, 107787165, 81615292, 123245079, 124219827, 157182450, 172068673],[2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2249687, 3660626, 1951510, 2230291, 1951510, 2230291, 3660626, 3660626, 3660626, 3660626, 4893804, 3177819, 3150528, 2451338, 2210819]⟩,
⟨53272,126577744272,10488071932,0,61995776,0,61995776,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 157254466, 107168383, 178958585, 170456466, 170456466, 170456466, 107168382, 107168383, 107168383, 107168383, 77525448, 123213798, 124016971, 156389189, 171412131],[3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 2450139, 3682141, 2127604, 2230291, 2230291, 2230291, 3682141, 3682141, 3682141, 3682141, 5164961, 3178695, 3156207, 2464548, 2218748]⟩,
⟨58946,127930526978,12578097380,0,61995776,0,61995776,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 179729250, 113641480, 202924354, 204535319, 204535319, 204535319, 113641480, 113641480, 113641480, 113641480, 84699935, 124559219, 126139048, 157780744, 172563851],[2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2118296, 3457076, 1838152, 1824886, 1824886, 1824886, 3457076, 3457076, 3457076, 3457076, 4710349, 3141025, 3096793, 2441375, 2204838]⟩,
⟨51784,132030495739,6426599530,0,61995776,0,61995776,[150207608, 150207608, 150207608, 150207608, 150207608, 150207608, 150207608, 150207608, 150207608, 150207608, 177004260, 129133696, 201434229, 170456466, 170456466, 201434229, 129133696, 129133696, 129133696, 129133696, 83830053, 128636875, 131217864, 157612023, 172424209],[2567488, 2567488, 2567488, 2567488, 2567488, 2567488, 2567488, 2567488, 2567488, 2567488, 2151208, 3012947, 1856149, 2230291, 2230291, 1856149, 3012947, 3012947, 3012947, 3012947, 4762084, 3026858, 2967180, 2444185, 2206525]⟩,
⟨46746,126577744272,5242541377,0,61995776,0,61995776,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 168129387, 107168382, 201302772, 201302772, 201302772, 201302772, 107168382, 107168382, 107168382, 107168382, 83793178, 123213798, 124016971, 157604871, 172418289],[2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2269043, 3682141, 1857737, 1857737, 1857737, 1857737, 3682141, 3682141, 3682141, 3682141, 4764278, 3178695, 3156207, 2444304, 2206596]⟩,
⟨49416,126863547761,7066962792,0,61995776,0,61995776,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 175809188, 111266502, 200074213, 200074213, 200074213, 200074213, 111266502, 111266502, 111266502, 111266502, 83448558, 123498047, 125360459, 157538028, 172362967],[2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2165642, 3539652, 1872575, 1872575, 1872575, 1872575, 3539652, 3539652, 3539652, 3539652, 4784773, 3170736, 3118592, 2445417, 2207264]⟩,
⟨48940,140635690379,4949203965,0,61995776,0,61995776,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 204027618, 128362692, 232187326, 232187326, 232187326, 170456466, 128362692, 128362692, 128362692, 128362692, 92456553, 134779623, 130965106, 159285208, 173809021],[2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 1829067, 3034534, 1597177, 1597177, 1597177, 2230291, 3034534, 3034534, 3034534, 3034534, 4298253, 2888966, 2972731, 2416322, 2189799]⟩,
⟨54848,129657109942,9131271939,0,61995776,0,61995776,[160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 186072685, 117484662, 211754269, 170456466, 211754269, 211754269, 117484662, 117484662, 117484662, 117484662, 86724910, 126276406, 127398959, 158173506, 172888920],[2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2041682, 3339102, 1765439, 2230291, 1765439, 1765439, 3339102, 3339102, 3339102, 3339102, 4589917, 3092947, 3061517, 2434834, 2200912]⟩,
⟨50016,140269481307,4244687028,0,61995776,0,61995776,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 217309356, 151647709, 247302197, 247302197, 247302197, 247302197, 151647709, 151647709, 151647709, 151647709, 96696400, 134524543, 138598637, 160107564, 174489644],[1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1719694, 2543506, 1472708, 1472708, 1472708, 1472708, 2543506, 2543506, 2543506, 2543506, 4100568, 2894567, 2805102, 2402627, 2181579]⟩,
⟨65075,127665752845,21991140892,0,61995776,0,61995776,[152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201662, 152201661, 152201661, 152201661, 170456466, 113052122, 203428282, 203428282, 203428282, 203428282, 113052122, 113052122, 113052122, 113052122, 84389402, 124295886, 125945839, 157720513, 172514001],[2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2230291, 3477568, 1834002, 1834002, 1834002, 1834002, 3477568, 3477568, 3477568, 3477568, 4728818, 3148398, 3102202, 2442378, 2205440]⟩]
private theorem success : checkAll pk2_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_16_0_0 lg mn ≤ 125994652820981215 := by decide +kernel
theorem cert : Cert pk2_24_16_0_0 ![5000000000000,1490000000000,0,0] 125994652820981215 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_16_0_0 125994652820981215 ≤ 128524514819547816 := by decide +kernel
end pk2_24_16_0_0_v

namespace pk2_24_24_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1184559481225,0,0,249560067],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,18024514312,5653587256,691143487],
![0,20684643079,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250392476776,322442423085,62261629744,511697071],
![3490506966796,94713135910,0,1459934007],
![0,0,0,76397031],
![43732597226555,907879778645,42791839588,0],
![16790647291951,0,24791632131,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2741456837922,127772150902,22525914988,403222575]
  | some i => match i.val with
    | 1 => ![440467756697,128224878160,17282353443,407106783]
    | 3 => ![440467756697,128224877168,17282353443,407106783]
    | 4 => ![440467756697,128224877168,17282353443,407106783]
    | 5 => ![2523622856373,126364627082,20890235772,463895611]
    | 7 => ![2563325637922,126535528938,21062256812,455825457]
    | 9 => ![2300708837922,126364627082,20890235772,463895611]
    | 10 => ![2761396837922,128036398834,22689757068,392810012]
    | 12 => ![2701315237922,132304729030,27047689282,380566851]
    | 13 => ![3398562791013,126364627082,20890567681,463895611]
    | 15 => ![2681043237922,127496775076,22029512748,415766220]
    | 16 => ![3259464837922,135424675610,26782256634,311307291]
    | 17 => ![2891424557293,129759699270,23758161596,355662524]
    | 18 => ![3531714037922,140290096241,30192786042,284289447]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2863339,100334165,3946792,[90219103, 90219102, 90219103, 90219103, 90219103, 90219103, 90219103, 90219103, 90219103, 90219103, 79277319, 82394001, 90219103, 90219103, 90219103, 90219103, 82394001, 82394001, 82394001, 82394001, 60353501, 103358206, 100432974, 154348225, 169722927],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 5043780, 4847492, 4411260, 4411260, 4411260, 4411260, 4847492, 4847492, 4847492, 4847492, 6688871, 3818959, 3942615, 2498535, 2242506]⟩,
⟨66736,128051655358,17281277731,135946600,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394001, 90219102, 90219102, 90219102, 90219102, 82394001, 82394001, 82394001, 82394001, 60353500, 103358206, 100432974, 154348225, 169722927],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 5043780, 4847492, 4411260, 4411260, 4411260, 4411260, 4847492, 4847492, 4847492, 4847492, 6688871, 3818959, 3942615, 2498535, 2242506]⟩,
⟨66736,128051655358,17281277731,135946600,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 103358206, 100432974, 154348225, 169722927],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 5043780, 4847492, 4411260, 4411260, 4411260, 4411260, 4847492, 4847492, 4847492, 4847492, 6688871, 3818959, 3942615, 2498535, 2242506]⟩,
⟨53888,126255504972,9362690618,0,61995776,0,61995776,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 123115537, 95481128, 140107832, 140107832, 140107832, 140107832, 95481128, 95481128, 95481128, 95481128, 74347704, 103936882, 104723330, 157062524, 171969416],[2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 3181446, 4151940, 2771961, 2771961, 2771961, 2771961, 4151940, 4151940, 4151940, 4151940, 5389091, 3794498, 3767153, 2453335, 2212018]⟩,
⟨49888,126426778730,7307338316,0,61995776,0,61995776,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 125052454, 96099911, 142312080, 142312080, 142312080, 142312080, 96099911, 96099911, 96099911, 96099911, 74966014, 104264280, 104926185, 157182450, 172068673],[2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 3127216, 4125783, 2723556, 2723556, 2723556, 2723556, 4125783, 4125783, 4125783, 4125783, 5342003, 3783114, 3760100, 2451338, 2210819]⟩,
⟨53272,126255504972,10556004136,0,61995776,0,61995776,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 112240616, 95481128, 127731964, 127731964, 127731964, 127731964, 95481128, 95481128, 95481128, 95481128, 70876170, 103936882, 104723330, 156389189, 171412131],[3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3505783, 4151940, 3052194, 3052194, 3052194, 3052194, 4151940, 4151940, 4151940, 4151940, 5665436, 3794498, 3767153, 2464548, 2218748]⟩,
⟨58946,127930526978,12578097380,0,61995776,0,61995776,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 134715400, 101532693, 153308698, 153308698, 153308698, 153308698, 101532693, 101532693, 101532693, 101532693, 78050657, 107138773, 106845407, 157780744, 172563851],[2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2890376, 3896128, 2515846, 2515846, 2515846, 2515846, 3896128, 3896128, 3896128, 3896128, 5128631, 3683170, 3693370, 2441375, 2204838]⟩,
⟨51784,132206927888,6387233759,0,61995776,0,61995776,[149973054, 149973054, 149973054, 149973054, 149973054, 149973054, 149973054, 149973054, 149973054, 149973054, 131784303, 112880760, 149973054, 149973054, 149973054, 149973054, 112880760, 112880760, 112880760, 112880760, 77114981, 115246158, 111984474, 157599261, 172413647],[2571393, 2571393, 2571393, 2571393, 2571393, 2571393, 2571393, 2571393, 2571393, 2571393, 2954741, 3483526, 2571393, 2571393, 2571393, 2571393, 3483526, 3483526, 3483526, 3483526, 5193354, 3401776, 3514689, 2444397, 2206652]⟩,
⟨46746,126255504972,5312013025,0,61995776,0,61995776,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 165799705, 95481128, 179349687, 179349687, 179349687, 179349687, 95481128, 95481128, 95481128, 95481128, 87973507, 103936882, 104723330, 159705368, 173765395],[2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2307838, 4151940, 2122881, 2122881, 2122881, 2122881, 4151940, 4151940, 4151940, 4151940, 4524678, 3794498, 3767153, 2409325, 2190326]⟩,
⟨49416,127389829977,6953602076,0,61995776,0,61995776,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 130795338, 99579248, 148847592, 148847592, 148847592, 148847592, 99579248, 99579248, 99579248, 99579248, 76799280, 106105203, 106066817, 157538028, 172362967],[2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2976459, 3978704, 2590135, 2590135, 2590135, 2590135, 3978704, 3978704, 3978704, 3978704, 5215192, 3719107, 3720441, 2445417, 2207264]⟩,
⟨48940,135409392175,6036331569,0,61995776,0,61995776,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 159013768, 116675438, 180960705, 180960705, 180960705, 180960705, 116675438, 116675438, 116675438, 116675438, 85807275, 114924031, 111671464, 159285208, 173809021],[2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2420842, 3361759, 2103423, 2103423, 2103423, 2103423, 3361759, 3361759, 3361759, 3361759, 4644492, 3412483, 3525572, 2416322, 2189799]⟩,
⟨54848,129657109942,9131271939,0,61995776,0,61995776,[160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 141058835, 105797408, 160527648, 160527648, 160527648, 160527648, 105797408, 105797408, 105797408, 105797408, 80075632, 110439226, 108105318, 158173506, 172888920],[2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2751077, 3729809, 2395632, 2395632, 2395632, 2395632, 3729809, 3729809, 3729809, 3729809, 4988558, 3568416, 3649564, 2434834, 2200912]⟩,
⟨50016,140269481307,4244687028,0,61995776,0,61995776,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 172295506, 128943529, 170456466, 196075576, 170456466, 196075576, 128943529, 128943529, 128943529, 128943529, 90047122, 119063023, 115693315, 160107564, 174489644],[1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 2208079, 3018272, 2230291, 1920870, 2230291, 1920870, 3018272, 3018272, 3018272, 3018272, 4419946, 3294910, 3389256, 2402627, 2181579]⟩,
⟨65075,127665752845,21991140892,0,61995776,0,61995776,[152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201662, 152201662, 152201662, 152201661, 133742625, 100576110, 152201661, 152201661, 152201661, 152201661, 100576110, 100576110, 100576110, 100576110, 77740124, 106632644, 106652197, 157720513, 172514001],[2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2911738, 3936564, 2534281, 2534281, 2534281, 2534281, 3936564, 3936564, 3936564, 3936564, 5150111, 3700768, 3700088, 2442378, 2205440]⟩]
private theorem success : checkAll pk2_24_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_24_8_0 lg mn ≤ 121853669918776457 := by decide +kernel
theorem cert : Cert pk2_24_24_8_0 ![5000000000000,1490000000000,0,0] 121853669918776457 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_24_8_0 121853669918776457 ≤ 124383531917343058 := by decide +kernel
end pk2_24_24_8_0_v

namespace pk2_24_8_0_0_v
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
![360358434432,14500696280,7401307092,621315684],
![0,46580911303,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2150577186096,439746789483,73773114741,460350936],
![5632854796917,0,0,1245852670],
![43065895001329,0,0,0],
![0,862330643857,33853964813,0],
![17337171977006,0,25606407299,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2741457004220,127771959054,22525863988,401484238]
  | some i => match i.val with
    | 1 => ![440467522995,128083711637,17282353443,410856483]
    | 3 => ![440467522995,128083711637,17282353443,410856483]
    | 4 => ![440467522995,128083711637,17282353443,410856483]
    | 5 => ![2523623004220,126948223158,20890249677,459045016]
    | 7 => ![2563325804220,126976605536,21062270717,451773370]
    | 9 => ![2300708705606,126948223158,21132177293,459045016]
    | 10 => ![2761397004220,128036402486,22689710238,392644686]
    | 12 => ![2688462204220,132843233396,27203139885,382325535]
    | 13 => ![3398562925346,126948223158,20890568055,459045016]
    | 15 => ![2681043404220,127459988872,22029466354,414909180]
    | 16 => ![3259465004220,135424675610,26782267309,311307291]
    | 17 => ![2891424604220,129760715254,23758174653,355496350]
    | 18 => ![3531713933106,140364419576,31732302797,284289447]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,128051655358,17281277731,135946601,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449475, 116068829, 159592557, 175429710],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,128051655358,17281277731,135946601,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨53888,126840959080,9232816787,0,61995776,0,61995776,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140695712, 101767890, 160114408, 160114408, 160114408, 160114408, 101767890, 101767890, 101767890, 101767890, 78405250, 120644477, 120359185, 162306856, 177676200],[2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2759051, 3886185, 2402513, 2402513, 2402513, 2402513, 3886185, 3886185, 3886185, 3886185, 5104103, 3250632, 3258620, 2366003, 2143093]⟩,
⟨49888,126869419770,7211440959,0,61995776,0,61995776,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142632629, 102386673, 162318656, 162318656, 162318656, 162318656, 102386673, 102386673, 102386673, 102386673, 79023560, 120684497, 120562040, 162426783, 177775457],[2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2716517, 3860028, 2365807, 2365807, 2365807, 2365807, 3860028, 3860028, 3860028, 3860028, 5061333, 3249511, 3252940, 2364006, 2141894]⟩,
⟨53272,126840959080,10432582854,0,61995776,0,61995776,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 129820791, 101767890, 147738540, 147738540, 147738540, 147738540, 101767890, 101767890, 101767890, 101767890, 74933716, 120644477, 120644477, 161633522, 177118914],[3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 2997859, 3886185, 2608604, 2608604, 2608604, 2608604, 3886185, 3886185, 3886185, 3886185, 5344237, 3250632, 3250632, 2377216, 2149823]⟩,
⟨58946,127930526978,12578097380,0,61995776,0,61995776,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 152295576, 108240988, 173315274, 173315274, 173315274, 173315274, 108240988, 108240988, 108240988, 108240988, 82108203, 122176577, 122176577, 163025077, 178270635],[2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2532717, 3644847, 2195763, 2195763, 2195763, 2195763, 3644847, 3644847, 3644847, 3644847, 4864489, 3207736, 3207736, 2354043, 2135913]⟩,
⟨51784,132743681516,6267472590,0,61995776,0,61995776,[149259477, 149259477, 149259477, 149259477, 149259477, 149259477, 149259477, 149259477, 149259477, 149259477, 148737444, 124476130, 169266052, 169266052, 169266052, 169266052, 124476130, 124476130, 124476130, 124476130, 80972363, 128944614, 127803631, 162804770, 178088298],[2583276, 2583276, 2583276, 2583276, 2583276, 2583276, 2583276, 2583276, 2583276, 2583276, 2591970, 3143352, 2250114, 2250114, 2250114, 2250114, 3143352, 3143352, 3143352, 3143352, 4932042, 3018241, 3050187, 2357712, 2138115]⟩,
⟨46746,126840959080,5185794834,0,61995776,0,61995776,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 183379880, 101767890, 191158605, 170456466, 191158605, 191158605, 101767890, 101767890, 101767890, 101767890, 92031053, 120644477, 120359185, 164949701, 179472179],[2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2074205, 3886185, 1980256, 2230291, 1980256, 1980256, 3886185, 3886185, 3886185, 3886185, 4319744, 3250632, 3258620, 2321993, 2121401]⟩,
⟨49416,127353362389,6961457161,0,61995776,0,61995776,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148375513, 105866010, 168854168, 168854168, 168854168, 168854168, 105866010, 105866010, 105866010, 105866010, 80856826, 121364995, 121364995, 162782361, 178069751],[2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2597997, 3727423, 2256973, 2256973, 2256973, 2256973, 3727423, 3727423, 3727423, 3727423, 4938913, 3230459, 3230459, 2358085, 2138339]⟩,
⟨48940,135409392175,6036331569,0,61995776,0,61995776,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 176593944, 122962200, 200967281, 200967281, 200967281, 200967281, 122962200, 122962200, 122962200, 122962200, 89864821, 131015299, 127307319, 164529541, 179515805],[2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2156164, 3185739, 1861789, 1861789, 1861789, 1861789, 3185739, 3185739, 3185739, 3185739, 4429153, 2971628, 3064083, 2328990, 2120874]⟩,
⟨54848,129657109942,9131271939,0,61995776,0,61995776,[160527648, 160527649, 160527649, 160527649, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 158639011, 112084170, 180534224, 170456466, 180534224, 180534224, 112084170, 112084170, 112084170, 112084170, 84133178, 124604419, 123741172, 163417838, 178595704],[2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2427082, 3511223, 2108574, 2230291, 2108574, 2108574, 3511223, 3511223, 3511223, 3511223, 4744056, 3139760, 3163929, 2347502, 2131987]⟩,
⟨50016,140269481307,4244687028,0,61995776,0,61995776,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 189875681, 140768083, 216082152, 216082152, 216082152, 216082152, 140768083, 140768083, 140768083, 140768083, 94104668, 135268442, 133144625, 165351897, 180196427],[1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1995751, 2757462, 1729800, 1729800, 1729800, 1729800, 2757462, 2757462, 2757462, 2757462, 4215012, 2878231, 2924869, 2315295, 2112654]⟩,
⟨65075,127665752845,21991140892,0,61995776,0,61995776,[152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 151322800, 107326459, 170456466, 172208237, 172208237, 172208237, 107326459, 107326459, 107326459, 107326459, 81797670, 121804264, 121804264, 162964846, 178220785],[2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2548917, 3676645, 2230291, 2209133, 2209133, 2209133, 3676645, 3676645, 3676645, 3676645, 4882958, 3218160, 3218160, 2355046, 2136515]⟩]
private theorem success : checkAll pk2_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_8_0_0 lg mn ≤ 126098649475515100 := by decide +kernel
theorem cert : Cert pk2_24_8_0_0 ![5000000000000,1490000000000,0,0] 126098649475515100 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_8_0_0 126098649475515100 ≤ 128628511474081701 := by decide +kernel
end pk2_24_8_0_0_v

namespace pk2_24_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1184559481224,0,0,247280678],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,18024514312,5653587256,693422876],
![0,20801319777,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250392476776,322325746388,73852862335,511697071],
![4903369256140,138494681435,0,1169081036],
![552691761177,0,0,0],
![43503231924681,864214909818,35521937054,0],
![17337171977006,0,25606407299,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2741457004220,127773436488,22525864136,395989504]
  | some i => match i.val with
    | 1 => ![440467522996,128224877167,17282353443,407581595]
    | 3 => ![440467522996,128224877167,17282353443,407581595]
    | 4 => ![440467522996,128224877167,17282353443,407581595]
    | 5 => ![2523623004220,126248488418,20890183532,460817714]
    | 7 => ![2563325804220,126419543392,21062206000,453546068]
    | 9 => ![2300708705606,126248488418,20890183532,460817714]
    | 10 => ![2761397004220,128037879920,22689770463,385428913]
    | 12 => ![2786211004220,128767979396,23366460047,368950627]
    | 13 => ![3398562925346,126248488418,20890568056,460817714]
    | 15 => ![2681043404220,127381372862,22029461776,412658106]
    | 16 => ![3259465004220,135424675610,26782267647,311307291]
    | 17 => ![2891424604220,129681733756,23758174991,355515713]
    | 18 => ![3531713933106,140290047123,30253779519,284289447]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 107343770, 114101881, 159592557, 175429710],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 5043780, 4847492, 4411260, 4411260, 4411260, 4411260, 4847492, 4847492, 4847492, 4847492, 6688871, 3676043, 3441068, 2411203, 2170225]⟩,
⟨66736,128051655358,17281277731,135946601,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 107343770, 114101881, 159592557, 175429710],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 5043780, 4847492, 4411260, 4411260, 4411260, 4411260, 4847492, 4847492, 4847492, 4847492, 6688871, 3676043, 3441068, 2411203, 2170225]⟩,
⟨66736,128051655358,17281277731,135946601,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219103, 90219102, 90219102, 90219102, 79277319, 82394001, 90219102, 90219102, 90219102, 90219102, 82394001, 82394001, 82394001, 82394001, 60353500, 107343770, 114101881, 159592557, 175429710],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 5043780, 4847492, 4411260, 4411260, 4411260, 4411260, 4847492, 4847492, 4847492, 4847492, 6688871, 3676043, 3441068, 2411203, 2170225]⟩,
⟨53888,126138828275,9388573517,0,61995776,0,61995776,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 123115537, 95481128, 140107832, 140107832, 140107832, 140107832, 95481128, 95481128, 95481128, 95481128, 74347704, 117994909, 117994909, 162306856, 177676200],[2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 3181446, 4151940, 2771961, 2771961, 2771961, 2771961, 4151940, 4151940, 4151940, 4151940, 5389091, 3324815, 3324815, 2366003, 2143093]⟩,
⟨49888,126310102032,7332616106,0,61995776,0,61995776,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 125052454, 96099911, 142312080, 142312080, 142312080, 142312080, 96099911, 96099911, 96099911, 96099911, 74966014, 118235746, 118235746, 162426783, 177775457],[2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 3127216, 4125783, 2723556, 2723556, 2723556, 2723556, 4125783, 4125783, 4125783, 4125783, 5342003, 3318072, 3318072, 2364006, 2141894]⟩,
⟨53272,126138828275,10580601090,0,61995776,0,61995776,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 112240616, 95481128, 127731964, 127731964, 127731964, 127731964, 95481128, 95481128, 95481128, 95481128, 70876170, 115605756, 117994909, 161633522, 177118914],[3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3505783, 4151940, 3052194, 3052194, 3052194, 3052194, 4151940, 4151940, 4151940, 4151940, 5665436, 3391708, 3324815, 2377216, 2149823]⟩,
⟨58946,127930526978,12578097380,0,61995776,0,61995776,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 134715400, 101954226, 153308698, 153308698, 153308698, 153308698, 101954226, 101954226, 101954226, 101954226, 78050657, 120514313, 120514313, 163025077, 178270635],[2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2890376, 3878309, 2515846, 2515846, 2515846, 2515846, 3878309, 3878309, 3878309, 3878309, 5128631, 3254276, 3254276, 2354043, 2135913]⟩,
⟨51784,128661587295,7178274770,0,61995776,0,61995776,[154686337, 154686337, 154686337, 154686337, 154686337, 154686337, 154686337, 154686337, 154686337, 154686337, 135925959, 104388362, 154686337, 154686337, 154686337, 154686337, 104388362, 104388362, 104388362, 104388362, 78437096, 121542296, 121312296, 163100030, 178332670],[2492905, 2492905, 2492905, 2492905, 2492905, 2492905, 2492905, 2492905, 2492905, 2492905, 2863793, 3778800, 2492905, 2492905, 2492905, 2492905, 3778800, 3778800, 3778800, 3778800, 5101900, 3225494, 3231934, 2352795, 2135164]⟩,
⟨46746,126138828275,5337167381,0,61995776,0,61995776,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 165799705, 95481128, 179349687, 179349687, 170456466, 179349687, 95481128, 95481128, 95481128, 95481129, 87973507, 117994909, 117994909, 164949701, 179472179],[2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2307838, 4151940, 2122881, 2122881, 2230291, 2122881, 4151940, 4151940, 4151940, 4151940, 4524678, 3324815, 3324815, 2321993, 2121401]⟩,
⟨49416,127273153279,6978734132,0,61995776,0,61995776,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 130795338, 99579248, 148847592, 148847592, 148847592, 148847592, 99579248, 99579248, 99579248, 99579248, 76799280, 119589944, 119589944, 162782361, 178069751],[2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2976459, 3978704, 2590135, 2590135, 2590135, 2590135, 3978704, 3978704, 3978704, 3978704, 5215192, 3280157, 3280157, 2358085, 2138339]⟩,
⟨48940,135409392175,6036331569,0,61995776,0,61995776,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 159013768, 116675438, 180960705, 180960705, 180960705, 180960705, 116675438, 116675438, 116675438, 116675438, 85807275, 127329070, 125340371, 164529541, 179515805],[2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2420842, 3361759, 2103423, 2103423, 2103423, 2103423, 3361759, 3361759, 3361759, 3361759, 4644492, 3063474, 3119154, 2328990, 2120874]⟩,
⟨54848,129657109942,9131271939,0,61995776,0,61995776,[160527648, 160527648, 160527649, 160527649, 160527648, 160527649, 160527648, 160527648, 160527648, 160527648, 141058835, 105797408, 160527648, 160527648, 160527648, 160527648, 105797408, 105797408, 105797408, 105797408, 80075632, 122828810, 121774224, 163417838, 178595704],[2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2751077, 3729809, 2395632, 2395632, 2395632, 2395632, 3729809, 3729809, 3729809, 3729809, 4988558, 3189474, 3219001, 2347502, 2131987]⟩,
⟨50016,140269481307,4244687028,0,61995776,0,61995776,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 172295506, 129162892, 170456466, 170456466, 196075576, 170456466, 129162892, 129162892, 129133696, 129162892, 90047122, 130658030, 129434135, 165351897, 180196427],[1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 2208079, 3012306, 2230291, 2230291, 1920870, 2230291, 3012306, 3012306, 3012947, 3012306, 4419946, 2979474, 3006350, 2315295, 2112654]⟩,
⟨65075,127665752845,21991140892,0,61995776,0,61995776,[152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201662, 152201662, 152201661, 133742625, 100997642, 152201661, 152201661, 152201661, 152201661, 100997642, 100997642, 100997642, 100997642, 77740124, 120142000, 120142000, 162964846, 178220785],[2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2911738, 3918745, 2534281, 2534281, 2534281, 2534281, 3918745, 3918745, 3918745, 3918745, 5150111, 3264700, 3264700, 2355046, 2136515]⟩]
private theorem success : checkAll pk2_24_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_8_8_0 lg mn ≤ 123788269632796545 := by decide +kernel
theorem cert : Cert pk2_24_8_8_0 ![5000000000000,1490000000000,0,0] 123788269632796545 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_8_8_0 123788269632796545 ≤ 126318131631363146 := by decide +kernel
end pk2_24_8_8_0_v

namespace pk2_25_16_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1184559481224,0,0,246247515],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![922693893096,80235341592,4102054546,573485322],
![0,0,4800589323,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1754662022617,390099699934,0,442810645],
![4478572147332,0,75373580940,1224412878],
![40230093928486,0,0,0],
![0,707321012829,45046693585,0],
![16133335159506,186596104293,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2568915648963,125879027084,21108171509,442573144]
  | some i => match i.val with
    | 1 => ![440467767739,128399301865,17282353443,407030156]
    | 3 => ![440467767739,128399301865,17282353443,407030156]
    | 4 => ![440467767739,128399301865,17282353443,407030156]
    | 5 => ![2523622872349,125839233344,20890219397,450151146]
    | 7 => ![2563325648963,125870647328,21062241285,444169976]
    | 9 => ![2300708848963,125839233344,20890219397,451725399]
    | 10 => ![2761396848963,128020181130,22689740693,387583076]
    | 12 => ![2788116848963,128671098624,25997914197,368689851]
    | 13 => ![2619831248963,125839233344,20890219397,450151146]
    | 15 => ![2681043248963,126954046256,22029497221,410539204]
    | 16 => ![3259464848963,139888881430,26782256633,311307291]
    | 17 => ![2891424573269,129745341116,23758145221,355461419]
    | 18 => ![3531714048963,140352337692,33255472165,284289447]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002778, 123213799, 119726616, 148042798, 162860960],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,128051655358,17281277731,135946601,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,128051655358,17281277731,135946601,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 123213798, 119726616, 148042798, 162860960],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨53888,125747841354,9475307846,0,61995776,0,61995776,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 168129387, 107168382, 170456466, 191334453, 191334453, 191334453, 107168382, 107168382, 107168382, 107168382, 80996982, 123213798, 124016971, 150757097, 165107449],[2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2269043, 3682141, 2230291, 1978132, 1978132, 1978132, 3682141, 3682141, 3682141, 3682141, 4930578, 3178695, 3156207, 2558337, 2319366]⟩,
⟨49888,125779293382,7447614811,0,61995776,0,61995776,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 170028665, 107787165, 193538701, 193538701, 193538701, 193538701, 107787165, 107787165, 107787165, 107787165, 81615292, 123245079, 124219827, 150877023, 165206706],[2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2237415, 3660626, 1951510, 1951510, 1951510, 1951510, 3660626, 3660626, 3660626, 3660626, 4893804, 3177819, 3150528, 2556340, 2317713]⟩,
⟨53272,125747841354,10663026179,0,61995776,0,61995776,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 157254466, 107168382, 170456466, 178958585, 178958585, 178958585, 107168383, 107168383, 107168383, 107168383, 77525448, 123213798, 124016971, 150083762, 164550164],[3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 2450139, 3682141, 2230291, 2127604, 2127604, 2127604, 3682141, 3682141, 3682141, 3682141, 5164961, 3178695, 3156207, 2569550, 2328646]⟩,
⟨58946,127930526978,12578097380,0,61995776,0,61995776,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 179729250, 113641480, 170456466, 204535319, 204535319, 204535319, 113641480, 113641480, 113641480, 113641480, 84699935, 125384606, 126139048, 151475317, 165701884],[2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2118296, 3457076, 2230291, 1824886, 1824886, 1824886, 3457076, 3457076, 3457076, 3457076, 4710349, 3117916, 3096793, 2546377, 2309467]⟩,
⟨51784,128581990674,7196034472,0,61995776,0,61995776,[154792156, 154792156, 154792156, 154792156, 154792156, 154792156, 154792156, 154792156, 154792156, 154792156, 181032793, 125541386, 206018776, 170456466, 170456466, 170456466, 125541386, 125541386, 125541386, 125541386, 85116057, 126032524, 130040196, 151556027, 165768684],[2491143, 2491143, 2491143, 2491143, 2491143, 2491143, 2491143, 2491143, 2491143, 2491143, 2102553, 3113526, 1812670, 2230291, 2230291, 2230291, 3113526, 3113526, 3113526, 3113526, 4685601, 3099775, 2993041, 2545033, 2308355]⟩,
⟨46746,125747841354,5421460344,0,61995776,0,61995776,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 168866358, 107168382, 196675807, 196675807, 196675807, 196675807, 107168382, 107168382, 107168382, 107168382, 82495276, 123213798, 124016971, 151047704, 165347970],[2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2256770, 3682141, 1913620, 1913620, 1913620, 1913620, 3682141, 3682141, 3682141, 3682141, 4841469, 3178695, 3156207, 2553498, 2315361]⟩,
⟨49416,126863547761,7066962792,0,61995776,0,61995776,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847593, 148847592, 148847592, 148847592, 175809188, 111266502, 200074213, 200074213, 170456466, 170456466, 111266502, 111266502, 111266502, 111266502, 83448558, 124323433, 125360459, 151232601, 165501000],[2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2165642, 3539652, 1872575, 1872575, 2230291, 2230291, 3539652, 3539652, 3539652, 3539652, 4784773, 3147627, 3118592, 2550419, 2312812]⟩,
⟨48940,139805787460,5121832915,0,61995776,0,61995776,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 170456466, 128362692, 170456466, 170456466, 170456466, 170456466, 128362692, 128362692, 128362692, 128362692, 92456553, 134779623, 130965106, 152979781, 166947054],[2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2230291, 3034534, 2230291, 2230291, 2230291, 2230291, 3034534, 3034534, 3034534, 3034534, 4298253, 2888966, 2972731, 2521324, 2288732]⟩,
⟨54848,129657109942,9131271939,0,61995776,0,61995776,[160527648, 160527648, 160527648, 160527648, 160527648, 160527649, 160527648, 160527648, 160527648, 160527648, 186072685, 117484662, 211754269, 211754269, 211754269, 170456466, 117484662, 117484662, 117484662, 117484662, 86724910, 127101792, 127398959, 151868079, 166026953],[2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2041682, 3339102, 1765439, 1765439, 1765439, 2230291, 3339102, 3339102, 3339102, 3339102, 4589917, 3069837, 3061517, 2539836, 2304054]⟩,
⟨50016,140269481307,4244687028,0,61995776,0,61995776,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 217309356, 151647709, 247302197, 247302197, 170456466, 170456466, 151647709, 151647709, 151647709, 151647709, 96696400, 135102605, 138598637, 153802137, 167627677],[1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1719694, 2543506, 1472708, 1472708, 2230291, 2230291, 2543506, 2543506, 2543506, 2543506, 4100568, 2881873, 2805102, 2507629, 2277397]⟩,
⟨57995,125787691207,17225129140,0,61995776,0,61995776,[142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 170339006, 107952382, 193849042, 170456466, 193849042, 193849042, 107952382, 107952382, 107952382, 107952382, 81702345, 123253431, 124273990, 150893908, 165220681],[2716742, 2716742, 2716742, 2716742, 2716742, 2716742, 2716742, 2716742, 2716742, 2716742, 2232247, 3654882, 1947761, 2230291, 1947761, 1947761, 3654882, 3654882, 3654882, 3654882, 4888627, 3177585, 3149011, 2556059, 2317480]⟩]
private theorem success : checkAll pk2_25_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_16_16_0 lg mn ≤ 122130524327844572 := by decide +kernel
theorem cert : Cert pk2_25_16_16_0 ![5000000000000,1490000000000,0,0] 122130524327844572 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_16_16_0 122130524327844572 ≤ 124577396513363383 := by decide +kernel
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
![360358434432,11822456147,7401307092,11077875],
![0,50348479123,0,610237810],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2150577186097,400368021502,70489010004,1735602586],
![4092688924309,0,0,0],
![42869872125291,0,0,62513561],
![0,901709411838,32816739492,0],
![16790647291951,0,24791632131,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2568915637920,125885276778,21108187260,449831817]
  | some i => match i.val with
    | 1 => ![440467756695,128083711637,17282353443,406619652]
    | 3 => ![440467756695,128083711637,17282353443,406619652]
    | 4 => ![440467756695,128083711637,17282353443,406619652]
    | 5 => ![2523622856371,125849235842,20890235996,459045015]
    | 7 => ![2563325637920,125877711170,21062257036,451773369]
    | 9 => ![2300708837920,125849238842,26373995900,459045015]
    | 10 => ![2761396837920,128026427824,22689756444,391953051]
    | 12 => ![2730579637920,131078267524,26693772460,376562711]
    | 13 => ![3398562791011,125849235842,20890567681,459045015]
    | 15 => ![2681043237920,126960295950,22029512972,415612361]
    | 16 => ![3259464837920,137469069658,26782256634,311307291]
    | 17 => ![2891424557291,129751590810,23758160972,355534144]
    | 18 => ![3531714037920,140355785148,32337267580,284293960]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 115463911, 112196064, 154348225, 169722927],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4093758, 4488956, 3575841, 3575841, 3575841, 3575841, 4488956, 4488956, 4488956, 4488956, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,128051655358,17281277731,135946601,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 154348225, 169722927],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,128051655358,17281277731,135946601,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 154348225, 169722927],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,125751631392,9474467085,0,61995776,0,61995776,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140695712, 101767890, 160114408, 160114408, 160114408, 160114408, 101767891, 101767891, 101767891, 101767891, 78405250, 115463910, 116486420, 157062524, 171969416],[2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2759051, 3886185, 2402513, 2402513, 2402513, 2402513, 3886185, 3886185, 3886185, 3886185, 5104103, 3395679, 3367051, 2453335, 2212018]⟩,
⟨49888,125780092082,7447441774,0,61995776,0,61995776,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142632629, 102386673, 162318656, 162318656, 162318656, 162318656, 102386673, 102386673, 102386673, 102386673, 79023560, 115492216, 116689275, 157182450, 172068673],[2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2716517, 3860028, 2365807, 2365807, 2365807, 2365807, 3860028, 3860028, 3860028, 3860028, 5061333, 3394887, 3361371, 2451338, 2210819]⟩,
⟨53272,125751631392,10662227190,0,61995776,0,61995776,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 129820791, 101767890, 147738540, 147738540, 147738540, 147738540, 101767891, 101767891, 101767891, 101767891, 74933716, 115463911, 122953118, 156389189, 171412131],[3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 2997859, 3886185, 2608604, 2608604, 2608604, 2608604, 3886185, 3886185, 3886185, 3886185, 5344237, 3395679, 3185994, 2464548, 2218748]⟩,
⟨58946,127930526978,12578097380,0,61995776,0,61995776,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 152295576, 108240988, 173315274, 173315274, 173315274, 170456466, 108240988, 108240988, 108240988, 108240988, 82108203, 117630948, 118608496, 157780744, 172563851],[2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2532717, 3644847, 2195763, 2195763, 2195763, 2230291, 3644847, 3644847, 3644847, 3644847, 4864489, 3335006, 3307636, 2441375, 2204838]⟩,
⟨51784,130984819334,6659912211,0,61995776,0,61995776,[151597762, 151597762, 151597762, 151597762, 151597762, 151597762, 151597762, 151597762, 151597762, 151597762, 150792142, 122643922, 171604337, 171604337, 171604337, 171604337, 122643922, 122643922, 122643922, 122643922, 81628271, 120668619, 123330213, 157687657, 172486808],[2544338, 2544338, 2544338, 2544338, 2544338, 2544338, 2544338, 2544338, 2544338, 2544338, 2557754, 3194651, 2216427, 2216427, 2216427, 2216427, 3194651, 3194651, 3194651, 3194651, 4893032, 3249956, 3175436, 2442925, 2205769]⟩,
⟨46746,125751631392,5420643249,0,61995776,0,61995776,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 170456466, 101767890, 191158605, 170456466, 191158605, 191158605, 101767890, 101767890, 101767890, 101767890, 92031053, 115463910, 116486420, 159705368, 173765395],[2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2230291, 3886185, 1980256, 2230291, 1980256, 1980256, 3886185, 3886185, 3886185, 3886185, 4319744, 3395679, 3367051, 2409325, 2190326]⟩,
⟨49416,126863547761,7066962792,0,61995776,0,61995776,[148847592, 148847592, 148847592, 148847592, 148847593, 148847593, 148847593, 148847592, 148847592, 148847592, 148375513, 105866010, 168854168, 168854168, 168854168, 168854168, 105866010, 105866010, 105866010, 105866010, 80856826, 116569776, 117829907, 157538028, 172362967],[2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2597997, 3727423, 2256973, 2256973, 2256973, 2256973, 3727423, 3727423, 3727423, 3727423, 4938913, 3364717, 3329435, 2445417, 2207264]⟩,
⟨48940,137380743296,5626268818,0,61995776,0,61995776,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 176593944, 122962200, 170456466, 200967281, 200967281, 200967281, 122962200, 122962200, 122962200, 122962200, 89864821, 127029735, 123434554, 159285208, 173809021],[2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2156164, 3185739, 2230291, 1861789, 1861789, 1861789, 3185739, 3185739, 3185739, 3185739, 4429153, 3071855, 3172514, 2416322, 2189799]⟩,
⟨54848,129657109942,9131271939,0,61995776,0,61995776,[160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 158639011, 112084170, 180534224, 170456466, 180534224, 180534224, 112084170, 112084170, 112084170, 112084170, 84133178, 119348135, 119868407, 158173506, 172888920],[2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2427082, 3511223, 2108574, 2230291, 2108574, 2108574, 3511223, 3511223, 3511223, 3511223, 4744056, 3286927, 3272361, 2434834, 2200912]⟩,
⟨50016,140269481307,4244687028,0,61995776,0,61995776,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 189875681, 142944264, 170456466, 216082152, 170456466, 216082152, 142944264, 142944264, 142944264, 142944264, 94104668, 129672307, 129985278, 160107564, 174489644],[1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1995751, 2709674, 2230291, 1729800, 2230291, 1729800, 2709674, 2709674, 2709674, 2709674, 4215012, 3001120, 2994247, 2402627, 2181579]⟩,
⟨57995,125787691207,17225129140,0,61995776,0,61995776,[142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142905332, 102551890, 162628997, 162628997, 162628997, 162628997, 102551890, 102551890, 102551890, 102551890, 79110613, 115499774, 116743438, 157199335, 172082648],[2716742, 2716742, 2716742, 2716742, 2716742, 2716742, 2716742, 2716742, 2716742, 2716742, 2710529, 3853044, 2360639, 2360639, 2360639, 2360639, 3853044, 3853044, 3853044, 3853044, 5055311, 3394675, 3359855, 2451057, 2210650]⟩]
private theorem success : checkAll pk2_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_0_0 lg mn ≤ 122214249147058600 := by decide +kernel
theorem cert : Cert pk2_25_24_0_0 ![5000000000000,1490000000000,0,0] 122214249147058600 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_0_0 122214249147058600 ≤ 124661121332577411 := by decide +kernel
end pk2_25_24_0_0_v

namespace pk2_25_24_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1184559481225,0,0,254511767],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,18024514312,857728458,85310968],
![0,21152456845,4795858799,600880819],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250392476776,321974609319,0,2052979809],
![3490506966796,95180949676,62261629744,0],
![41645122547958,0,0,0],
![0,907879778645,61407701393,0],
![16133335159506,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2568915648964,125896813316,21108171749,468048803]
  | some i => match i.val with
    | 1 => ![440467767739,128224877168,17282353443,406900492]
    | 3 => ![440467767739,128224877168,17282353443,406900492]
    | 4 => ![440467767739,128224877168,17282353443,406900492]
    | 5 => ![2523622872350,125896813316,20890219637,468048803]
    | 7 => ![2563325648964,126067715172,21062240677,460777157]
    | 9 => ![2300708848964,125896813316,20890219637,468048803]
    | 10 => ![2761396848964,128035532596,22689740933,392810012]
    | 12 => ![2706279648964,132023259075,26987653465,379887679]
    | 13 => ![3070262523150,125896813316,20890219637,468048803]
    | 15 => ![2681043248964,127028961310,22029496613,419889195]
    | 16 => ![3259464848964,135424675610,26782256633,311307291]
    | 17 => ![2891424573270,129717289724,23758164273,355662524]
    | 18 => ![3531714048964,140289970237,33255491865,284289447]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394001, 90219102, 90219102, 90219102, 90219102, 82394001, 82394001, 82394001, 82394001, 60353500, 103358207, 100432974, 148042798, 162860960],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 5043780, 4847492, 4411260, 4411260, 4411260, 4411260, 4847492, 4847492, 4847492, 4847492, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,128051655358,17281277731,135946601,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 103358207, 100432974, 148042798, 162860960],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 5043780, 4847492, 4411260, 4411260, 4411260, 4411260, 4847492, 4847492, 4847492, 4847492, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,128051655358,17281277731,135946601,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 103358206, 100432974, 148042798, 162860960],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 5043780, 4847492, 4411260, 4411260, 4411260, 4411260, 4847492, 4847492, 4847492, 4847492, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,125787691207,9466467780,0,61995776,0,61995776,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 123115537, 95481128, 140107832, 140107832, 140107832, 140107832, 95481128, 95481128, 95481128, 95481128, 74347704, 103936882, 104723330, 150757097, 165107449],[2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 3181446, 4151940, 2771961, 2771961, 2771961, 2771961, 4151940, 4151940, 4151940, 4151940, 5389091, 3794498, 3767153, 2558337, 2319366]⟩,
⟨49888,125958964964,7408689297,0,61995776,0,61995776,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 125052454, 96099911, 142312080, 142312080, 142312080, 142312080, 96099911, 96099911, 96099911, 96099911, 74966014, 104264280, 104926185, 150877023, 165206706],[2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 3127216, 4125783, 2723556, 2723556, 2723556, 2723556, 4125783, 4125783, 4125783, 4125783, 5342003, 3783114, 3760100, 2556340, 2317713]⟩,
⟨53272,125787691207,10654625316,0,61995776,0,61995776,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 112240616, 95481128, 127731964, 127731964, 127731964, 127731964, 95481128, 95481128, 95481128, 95481128, 70876170, 103936882, 104723330, 150083762, 164550164],[3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3505783, 4151940, 3052194, 3052194, 3052194, 3052194, 4151940, 4151940, 4151940, 4151940, 5665436, 3794498, 3767153, 2569550, 2328646]⟩,
⟨58946,127930526978,12578097380,0,61995776,0,61995776,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 134715400, 101954226, 153308698, 153308698, 153308698, 153308698, 101954226, 101954226, 101954226, 101954226, 78050657, 108033023, 106845407, 151475317, 165701884],[2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2890376, 3878309, 2515846, 2515846, 2515846, 2515846, 3878309, 3878309, 3878309, 3878309, 5128631, 3652078, 3693370, 2546377, 2309467]⟩,
⟨51784,131999616266,6433489398,0,61995776,0,61995776,[150248660, 150248660, 150248660, 150248660, 150248660, 150248660, 150248660, 150248660, 150248660, 150248660, 132026484, 113525994, 150248660, 150248660, 150248660, 150248660, 113525994, 113525994, 113525994, 113525994, 77192291, 115173299, 111913677, 151308829, 165564091],[2566804, 2566804, 2566804, 2566804, 2566804, 2566804, 2566804, 2566804, 2566804, 2566804, 2949423, 3461092, 2566804, 2566804, 2566804, 2566804, 3461092, 3461092, 3461092, 3461092, 5188006, 3403816, 3517151, 2549149, 2311762]⟩,
⟨46746,125787691207,5412869105,0,61995776,0,61995776,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 146945236, 95481128, 170456466, 170456466, 170456466, 170456466, 95481128, 95481128, 95481128, 95481128, 82860748, 103936882, 104723330, 152408277, 166474048],[2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2621815, 4151940, 2230291, 2230291, 2230291, 2230291, 4151940, 4151940, 4151940, 4151940, 4819733, 3794498, 3767153, 2530841, 2296608]⟩,
⟨49416,126922016211,7054368740,0,61995776,0,61995776,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 130795338, 99579248, 148847592, 148847592, 148847592, 148847592, 99579248, 99579248, 99579248, 99579248, 76799280, 106105203, 106066817, 151232601, 165501000],[2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2976459, 3978704, 2590135, 2590135, 2590135, 2590135, 3978704, 3978704, 3978704, 3978704, 5215192, 3719107, 3720441, 2550419, 2312812]⟩,
⟨48940,135409392175,6036331569,0,61995776,0,61995776,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 159013768, 116675438, 180960705, 180960705, 180960705, 180960705, 116675438, 116675438, 116675438, 116675438, 85807275, 114924031, 111671464, 152979781, 166947054],[2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2420842, 3361759, 2103423, 2103423, 2103423, 2103423, 3361759, 3361759, 3361759, 3361759, 4644492, 3412483, 3525572, 2521324, 2288732]⟩,
⟨54848,129657109942,9131271939,0,61995776,0,61995776,[160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 141058835, 105797408, 160527648, 160527648, 160527648, 160527648, 105797408, 105797408, 105797408, 105797408, 80075632, 111254016, 108105318, 151868079, 166026953],[2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2751077, 3729809, 2395632, 2395632, 2395632, 2395632, 3729809, 3729809, 3729809, 3729809, 4988558, 3540086, 3649564, 2539836, 2304054]⟩,
⟨50016,140269481307,4244687028,0,61995776,0,61995776,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 170456466, 129728819, 196075576, 170456466, 196075576, 196075576, 129728819, 129728819, 129133696, 129728819, 90047122, 122779899, 119304996, 153802137, 167627677],[1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 2230291, 2999879, 1920870, 2230291, 1920870, 1920870, 2999879, 2999879, 3012947, 2999879, 4419946, 3190843, 3288135, 2507629, 2277397]⟩,
⟨57995,125787691207,17225129140,0,61995776,0,61995776,[142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 125325156, 95481128, 142622421, 142622421, 142622421, 142622421, 95481128, 95481128, 95481128, 95481128, 75053067, 103936882, 104980349, 150893908, 165220681],[2716742, 2716742, 2716742, 2716742, 2716742, 2716742, 2716742, 2716742, 2716742, 2716742, 3119580, 4151940, 2716742, 2716742, 2716742, 2716742, 4151940, 4151940, 4151940, 4151940, 5335982, 3794498, 3758217, 2556059, 2317480]⟩]
private theorem success : checkAll pk2_25_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_24_0 lg mn ≤ 117890693198496394 := by decide +kernel
theorem cert : Cert pk2_25_24_24_0 ![5000000000000,1490000000000,0,0] 117890693198496394 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_24_0 117890693198496394 ≤ 120337565384015205 := by decide +kernel
end pk2_25_24_24_0_v

namespace pk2_25_24_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1184559481225,0,0,254511767],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,18024514312,3648189865,85310968],
![0,21152456845,2005397392,600880819],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250392476776,417155558994,62261629744,2052979809],
![3490506966796,0,0,0],
![43732597226555,0,0,0],
![0,907879778645,42791839588,0],
![16790647291951,0,24791632131,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2568915637922,125896813317,21108187883,468048803]
  | some i => match i.val with
    | 1 => ![440467756697,128093363608,17282353443,406900492]
    | 3 => ![440467756697,128093363608,17282353443,406900492]
    | 4 => ![440467756697,128093363608,17282353443,406900492]
    | 5 => ![2523622856373,125896813317,20890235771,468048803]
    | 7 => ![2563325637922,126067715173,21062256811,460777157]
    | 9 => ![2300708837922,125896813317,20890235771,468048803]
    | 10 => ![2761396837922,128035532597,22689757067,392810012]
    | 12 => ![2716072037922,131688668107,26869225713,378547687]
    | 13 => ![3398562791013,125896813317,20890567680,468048803]
    | 15 => ![2681043237922,127028961311,22029512747,419889195]
    | 16 => ![3259464837922,135424675610,26782256633,311307291]
    | 17 => ![2891424557293,129717289725,23758164273,355662524]
    | 18 => ![3531714037922,140289970237,30411096601,284289447]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2863339,100334165,3946792,[90219103, 90219103, 90219103, 90219103, 90219103, 90219103, 90219103, 90219103, 90219103, 90219103, 79277319, 82394001, 90219103, 90219103, 90219103, 90219103, 82394001, 82394001, 82394001, 82394001, 60353501, 103358206, 100432974, 154348225, 169722927],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 5043780, 4847492, 4411260, 4411260, 4411260, 4411260, 4847492, 4847492, 4847492, 4847492, 6688871, 3818959, 3942615, 2498535, 2242506]⟩,
⟨66736,128051655358,17281277731,135946600,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394001, 82394001, 82394001, 82394001, 60353501, 103358206, 100432974, 154348225, 169722927],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 5043780, 4847492, 4411260, 4411260, 4411260, 4411260, 4847492, 4847492, 4847492, 4847492, 6688871, 3818959, 3942615, 2498535, 2242506]⟩,
⟨66736,128051655358,17281277731,135946600,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394001, 90219102, 90219102, 90219102, 90219102, 82394001, 82394001, 82394001, 82394001, 60353500, 103358206, 100432974, 154348225, 169722927],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 5043780, 4847492, 4411260, 4411260, 4411260, 4411260, 4847492, 4847492, 4847492, 4847492, 6688871, 3818959, 3942615, 2498535, 2242506]⟩,
⟨53888,125787691207,9466467780,0,61995776,0,61995776,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 123115537, 95481128, 140107832, 140107832, 140107832, 140107832, 95481128, 95481128, 95481128, 95481128, 74347704, 103936882, 104723330, 157062524, 171969416],[2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 3181446, 4151940, 2771961, 2771961, 2771961, 2771961, 4151940, 4151940, 4151940, 4151940, 5389091, 3794498, 3767153, 2453335, 2212018]⟩,
⟨49888,125958964964,7408689297,0,61995776,0,61995776,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 125052454, 96099911, 142312080, 142312080, 142312080, 142312080, 96099911, 96099911, 96099911, 96099911, 74966014, 104264280, 104926185, 157182450, 172068673],[2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 3127216, 4125783, 2723556, 2723556, 2723556, 2723556, 4125783, 4125783, 4125783, 4125783, 5342003, 3783114, 3760100, 2451338, 2210819]⟩,
⟨53272,125787691207,10654625316,0,61995776,0,61995776,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 112240616, 95481128, 127731964, 127731964, 127731964, 127731964, 95481128, 95481128, 95481128, 95481128, 70876170, 103936882, 104723330, 156389189, 171412131],[3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3505783, 4151940, 3052194, 3052194, 3052194, 3052194, 4151940, 4151940, 4151940, 4151940, 5665436, 3794498, 3767153, 2464548, 2218748]⟩,
⟨58946,127930526978,12578097380,0,61995776,0,61995776,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 134715400, 101954226, 153308698, 153308698, 153308698, 153308698, 101954226, 101954226, 101954226, 101954226, 78050657, 108033023, 106845407, 157780744, 172563851],[2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2890376, 3878309, 2515846, 2515846, 2515846, 2515846, 3878309, 3878309, 3878309, 3878309, 5128631, 3652078, 3693370, 2441375, 2204838]⟩,
⟨51784,131590669572,6524734117,0,61995776,0,61995776,[150792326, 150792326, 150792326, 150792326, 150792326, 150792326, 150792326, 150792326, 150792326, 150792326, 132504214, 112513081, 150792326, 150792326, 150792326, 150792326, 112513081, 112513081, 112513081, 112513081, 77344793, 115029576, 111774022, 157643836, 172450539],[2557750, 2557750, 2557750, 2557750, 2557750, 2557750, 2557750, 2557750, 2557750, 2557750, 2938932, 3496310, 2557750, 2557750, 2557750, 2557750, 3496310, 3496310, 3496310, 3496310, 5177457, 3408813, 3522006, 2443655, 2206207]⟩,
⟨46746,125787691207,5412869105,0,61995776,0,61995776,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 165799705, 95481128, 179349687, 179349687, 179349687, 179349687, 95481128, 95481128, 95481128, 95481128, 87973507, 103936882, 104723330, 159705368, 173765395],[2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2307838, 4151940, 2122881, 2122881, 2122881, 2122881, 4151940, 4151940, 4151940, 4151940, 4524678, 3794498, 3767153, 2409325, 2190326]⟩,
⟨49416,126922016211,7054368740,0,61995776,0,61995776,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 130795338, 99579248, 148847592, 148847592, 148847592, 148847592, 99579248, 99579248, 99579248, 99579248, 76799280, 106105203, 106066817, 157538028, 172362967],[2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2976459, 3978704, 2590135, 2590135, 2590135, 2590135, 3978704, 3978704, 3978704, 3978704, 5215192, 3719107, 3720441, 2445417, 2207264]⟩,
⟨48940,135409392175,6036331569,0,61995776,0,61995776,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 159013768, 116675438, 170456466, 170456466, 180960705, 180960705, 116675438, 116675438, 116675438, 116675438, 85807275, 114924031, 111671464, 159285208, 173809021],[2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2420842, 3361759, 2230291, 2230291, 2103423, 2103423, 3361759, 3361759, 3361759, 3361759, 4644492, 3412483, 3525572, 2416322, 2189799]⟩,
⟨54848,129657109942,9131271939,0,61995776,0,61995776,[160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 141058835, 105797408, 160527648, 160527648, 160527648, 160527648, 105797408, 105797408, 105797408, 105797408, 80075632, 111254016, 108105318, 158173506, 172888920],[2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2751077, 3729809, 2395632, 2395632, 2395632, 2395632, 3729809, 3729809, 3729809, 3729809, 4988558, 3540086, 3649564, 2434834, 2200912]⟩,
⟨50016,140269481307,4244687028,0,61995776,0,61995776,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 172295506, 129728819, 196075576, 170456466, 196075576, 196075576, 129728819, 129728819, 129728819, 129133696, 90047122, 119327963, 115950757, 160107564, 174489644],[1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 2208079, 2999879, 1920870, 2230291, 1920870, 1920870, 2999879, 2999879, 2999879, 3012947, 4419946, 3287492, 3382048, 2402627, 2181579]⟩,
⟨57995,125787691207,17225129140,0,61995776,0,61995776,[142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 125325156, 95481128, 142622421, 142622421, 142622421, 142622421, 95481128, 95481128, 95481128, 95481128, 75053067, 103936882, 104980349, 157199335, 172082648],[2716742, 2716742, 2716742, 2716742, 2716742, 2716742, 2716742, 2716742, 2716742, 2716742, 3119580, 4151940, 2716742, 2716742, 2716742, 2716742, 4151940, 4151940, 4151940, 4151940, 5335982, 3794498, 3758217, 2451057, 2210650]⟩]
private theorem success : checkAll pk2_25_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_8_0 lg mn ≤ 119968642052587297 := by decide +kernel
theorem cert : Cert pk2_25_24_8_0 ![5000000000000,1490000000000,0,0] 119968642052587297 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_8_0 119968642052587297 ≤ 122415514238106108 := by decide +kernel
end pk2_25_24_8_0_v

namespace pk2_25_25_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1184559481224,0,0,246247515],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,38631103891,0,93575219],
![0,0,5653587256,600880819],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250392476776,322520476584,0,2044715558],
![3490506966796,94635082411,62261629744,0],
![0,0,0,0],
![41645122547958,907879778645,37596167700,0],
![16133335159506,0,23811533694,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2419574848964,126442680582,20890219638,459784552]
  | some i => match i.val with
    | 1 => ![440467767740,128224877169,17282353443,406900493]
    | 3 => ![440467767740,128224877169,17282353443,406900493]
    | 4 => ![440467767740,128224877169,17282353443,406900493]
    | 5 => ![2523622872350,126442680582,20890219638,459784552]
    | 7 => ![2563325648964,126613582438,21062240678,452512906]
    | 9 => ![2300708848964,126442680582,20890219638,459784552]
    | 10 => ![2761396848964,128036571342,22689740934,392810012]
    | 12 => ![2698424848964,132425387522,27082645834,380962455]
    | 13 => ![3398562806990,126442680582,20890567706,459784552]
    | 15 => ![2681043248964,127496873318,22029496614,415766220]
    | 16 => ![3259464848964,135424675610,26782256634,311307291]
    | 17 => ![2891424573270,129759871778,23758145462,355662524]
    | 18 => ![3531714048964,140290116541,30150920250,284289447]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394001, 90219102, 90219102, 90219102, 90219102, 82394001, 82394001, 82394001, 82394001, 60353500, 103358206, 100432974, 148042798, 162860960],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 5043780, 4847492, 4411260, 4411260, 4411260, 4411260, 4847492, 4847492, 4847492, 4847492, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,128051655358,17281277731,135946601,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 103358206, 100432974, 148042798, 162860960],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 5043780, 4847492, 4411260, 4411260, 4411260, 4411260, 4847492, 4847492, 4847492, 4847492, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,128051655358,17281277731,135946601,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219103, 90219102, 90219102, 90219102, 79277319, 82394001, 90219102, 90219102, 90219102, 90219102, 82394001, 82394001, 82394001, 82394001, 60353500, 103358206, 100432974, 148042798, 162860960],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 5043780, 4847492, 4411260, 4411260, 4411260, 4411260, 4847492, 4847492, 4847492, 4847492, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,126333558471,9345375670,0,61995776,0,61995776,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 123115537, 95481128, 140107832, 140107832, 140107832, 140107832, 95481128, 95481128, 95481128, 95481128, 74347704, 103936882, 104723330, 150757097, 165107449],[2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 3181446, 4151940, 2771961, 2771961, 2771961, 2771961, 4151940, 4151940, 4151940, 4151940, 5389091, 3794498, 3767153, 2558337, 2319366]⟩,
⟨49888,126504832229,7290428171,0,61995776,0,61995776,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 125052454, 96099911, 142312080, 142312080, 142312080, 142312080, 96099911, 96099911, 96099911, 96099911, 74966014, 104264280, 104926185, 150877023, 165206706],[2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 3127216, 4125783, 2723556, 2723556, 2723556, 2723556, 4125783, 4125783, 4125783, 4125783, 5342003, 3783114, 3760100, 2556340, 2317713]⟩,
⟨53272,126333558471,10539549451,0,61995776,0,61995776,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 112240616, 95481128, 127731964, 127731964, 127731964, 127731964, 95481128, 95481128, 95481128, 95481128, 70876170, 103936882, 104723330, 150083762, 164550164],[3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3505783, 4151940, 3052194, 3052194, 3052194, 3052194, 4151940, 4151940, 4151940, 4151940, 5665436, 3794498, 3767153, 2569550, 2328646]⟩,
⟨58946,127930526978,12578097380,0,61995776,0,61995776,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 134715400, 101250699, 153308698, 153308698, 153308698, 153308698, 101250699, 101250699, 101250699, 101250699, 78050657, 106989570, 106845407, 151475317, 165701884],[2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2890376, 3908048, 2515846, 2515846, 2515846, 2515846, 3908048, 3908048, 3908048, 3908048, 5128631, 3688358, 3693370, 2546377, 2309467]⟩,
⟨51784,132327636133,6360301178,0,61995776,0,61995776,[149812580, 149812580, 149812580, 149812580, 149812580, 149812580, 149812580, 149812580, 149812580, 149812580, 131643292, 112986411, 149812580, 149812580, 149812580, 149812580, 112986411, 112986411, 112986411, 112986411, 77069967, 115288581, 112025696, 151285103, 165544454],[2574066, 2574066, 2574066, 2574066, 2574066, 2574066, 2574066, 2574066, 2574066, 2574066, 2957838, 3479852, 2574066, 2574066, 2574066, 2574066, 3479852, 3479852, 3479852, 3479852, 5196468, 3400588, 3513256, 2549544, 2312089]⟩,
⟨46746,126333558471,5295185452,0,61995776,0,61995776,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 95481128, 170456466, 179349687, 179349687, 179349687, 95481128, 95481128, 95481128, 95481128, 87973507, 103936882, 104723330, 153399941, 166903428],[2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 4151940, 2230291, 2122881, 2122881, 2122881, 4151940, 4151940, 4151940, 4151940, 4524678, 3794498, 3767153, 2514327, 2289458]⟩,
⟨49416,127389829977,6953602076,0,61995776,0,61995776,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 130795338, 99297254, 148847592, 148847592, 148847592, 148847592, 99297254, 99297254, 99297254, 99297254, 76799280, 105955999, 106066817, 151232601, 165501000],[2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2976459, 3990624, 2590135, 2590135, 2590135, 2590135, 3990624, 3990624, 3990624, 3990624, 5215192, 3724294, 3720441, 2550419, 2312812]⟩,
⟨48940,135409392175,6036331569,0,61995776,0,61995776,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 159013768, 116675438, 170456466, 180960705, 180960705, 180960705, 116675438, 116675438, 116675438, 116675438, 85807275, 114924031, 111671464, 152979781, 166947054],[2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2420842, 3361759, 2230291, 2103423, 2103423, 2103423, 3361759, 3361759, 3361759, 3361759, 4644492, 3412483, 3525572, 2521324, 2288732]⟩,
⟨54848,129657109942,9131271939,0,61995776,0,61995776,[160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 141058835, 105797408, 160527648, 160527648, 160527648, 160527648, 105797408, 105797408, 105797408, 105797408, 80075632, 110290023, 108105318, 151868079, 166026953],[2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2751077, 3729809, 2395632, 2395632, 2395632, 2395632, 3729809, 3729809, 3729809, 3729809, 4988558, 3573604, 3649564, 2539836, 2304054]⟩,
⟨50016,140269481307,4244687028,0,61995776,0,61995776,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 172295506, 128792931, 170456466, 196075576, 170456466, 196075576, 128792931, 128792931, 128792931, 128792931, 90047122, 119012215, 115643944, 153802137, 167627677],[1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 2208079, 3022488, 2230291, 1920870, 2230291, 1920870, 3022488, 3022488, 3022488, 3022488, 4419946, 3296333, 3390639, 2507629, 2277397]⟩,
⟨51867,126333558471,12668252587,0,61995776,0,61995776,[134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 118039528, 95481128, 134331237, 134331237, 134331237, 134331237, 95481128, 95481128, 95481128, 95481128, 72727321, 103936882, 104723330, 150442809, 164847329],[2898812, 2898812, 2898812, 2898812, 2898812, 2898812, 2898812, 2898812, 2898812, 2898812, 3323566, 4151940, 2898812, 2898812, 2898812, 2898812, 4151940, 4151940, 4151940, 4151940, 5518079, 3794498, 3767153, 2563571, 2323698]⟩]
private theorem success : checkAll pk2_25_25_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_25_24_0 lg mn ≤ 117221576173882029 := by decide +kernel
theorem cert : Cert pk2_25_25_24_0 ![5000000000000,1490000000000,0,0] 117221576173882029 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_25_24_0 117221576173882029 ≤ 119596617628559476 := by decide +kernel
end pk2_25_25_24_0_v

namespace pk2_25_25_8_0_v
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
![0,18024514312,3648189865,694456038],
![0,20606589580,2005397392,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250392476776,322520476584,0,2044715558],
![3490506966796,94635082411,62261629745,0],
![43732597226555,0,0,0],
![0,706037737113,42791839588,0],
![16790647291951,201842041533,24791632131,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2419574837922,126442680581,20890235770,459784552]
  | some i => match i.val with
    | 1 => ![440467756697,128385275100,17282353443,406900493]
    | 3 => ![440467756697,128385275100,17282353443,406900493]
    | 4 => ![440467756697,128385275100,17282353443,406900493]
    | 5 => ![2523622856373,126442680581,20890235770,459784552]
    | 7 => ![2563325637922,126613582437,21062256810,452512906]
    | 9 => ![2300708837922,126442680581,20890235770,459784552]
    | 10 => ![2761396837922,128036571341,22689757066,392810012]
    | 12 => ![2677282837922,133233799324,27338333032,383855263]
    | 13 => ![3398562791013,126442680581,20890567679,459784552]
    | 15 => ![2681043237922,127496873317,22029512746,415766220]
    | 16 => ![3259464837922,135424675610,26782256632,311307291]
    | 17 => ![2891424557293,129759871777,23758161594,355662524]
    | 18 => ![3531714037922,140290116540,30150920248,284289447]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 103358206, 100432974, 154348225, 169722927],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 5043780, 4847492, 4411260, 4411260, 4411260, 4411260, 4847492, 4847492, 4847492, 4847492, 6688871, 3818959, 3942615, 2498535, 2242506]⟩,
⟨66736,128051655358,17281277731,135946601,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 103358206, 100432974, 154348225, 169722927],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 5043780, 4847492, 4411260, 4411260, 4411260, 4411260, 4847492, 4847492, 4847492, 4847492, 6688871, 3818959, 3942615, 2498535, 2242506]⟩,
⟨66736,128051655358,17281277731,135946601,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 103358206, 100432974, 154348225, 169722927],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 5043780, 4847492, 4411260, 4411260, 4411260, 4411260, 4847492, 4847492, 4847492, 4847492, 6688871, 3818959, 3942615, 2498535, 2242506]⟩,
⟨53888,126333558471,9345375670,0,61995776,0,61995776,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 123115537, 95481128, 140107832, 140107832, 140107832, 140107832, 95481128, 95481129, 95481129, 95481129, 74347704, 103936882, 104723330, 157062524, 171969416],[2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 3181446, 4151940, 2771961, 2771961, 2771961, 2771961, 4151940, 4151940, 4151940, 4151940, 5389091, 3794498, 3767153, 2453335, 2212018]⟩,
⟨49888,126504832229,7290428171,0,61995776,0,61995776,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 125052454, 96099911, 142312080, 142312080, 142312080, 142312080, 96099911, 96099911, 96099911, 96099911, 74966014, 104264280, 104926185, 157182450, 172068673],[2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 3127216, 4125783, 2723556, 2723556, 2723556, 2723556, 4125783, 4125783, 4125783, 4125783, 5342003, 3783114, 3760100, 2451338, 2210819]⟩,
⟨53272,126333558471,10539549451,0,61995776,0,61995776,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 112240616, 95481128, 127731964, 127731964, 127731964, 127731964, 95481128, 95481128, 95481128, 95481128, 70876170, 103936882, 104723330, 156389189, 171412131],[3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3505783, 4151940, 3052194, 3052194, 3052194, 3052194, 4151940, 4151940, 4151940, 4151940, 5665436, 3794498, 3767153, 2464548, 2218748]⟩,
⟨58946,127930526978,12578097380,0,61995776,0,61995776,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 134715400, 101250699, 153308698, 153308698, 153308698, 153308698, 101250699, 101250699, 101250699, 101250699, 78050657, 106989570, 106845407, 157780744, 172563851],[2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2890376, 3908048, 2515846, 2515846, 2515846, 2515846, 3908048, 3908048, 3908048, 3908048, 5128631, 3688358, 3693370, 2441375, 2204838]⟩,
⟨51784,133210555606,6163303035,0,61995776,0,61995776,[148638800, 148638800, 148638800, 148638800, 148638800, 148638800, 148638800, 148638800, 148638800, 148638800, 130611868, 115173299, 148638800, 148638800, 148638800, 148638800, 115173299, 115173299, 115173299, 115173299, 76740712, 115598881, 112327214, 157526669, 172353566],[2593612, 2593612, 2593612, 2593612, 2593612, 2593612, 2593612, 2593612, 2593612, 2593612, 2980488, 3403816, 2593612, 2593612, 2593612, 2593612, 3403816, 3403816, 3403816, 3403816, 5219243, 3391900, 3502772, 2445606, 2207378]⟩,
⟨46746,126333558471,5295185452,0,61995776,0,61995776,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 165799705, 95481128, 179349687, 179349687, 179349687, 179349687, 95481128, 95481128, 95481128, 95481128, 87973507, 103936882, 104723330, 159705368, 173765395],[2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2749080, 2307838, 4151940, 2122881, 2122881, 2122881, 2122881, 4151940, 4151940, 4151940, 4151940, 4524678, 3794498, 3767153, 2409325, 2190326]⟩,
⟨49416,127389829977,6953602076,0,61995776,0,61995776,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 130795338, 99297254, 148847592, 148847592, 148847592, 148847592, 99297254, 99297254, 99297254, 99297254, 76799280, 105955999, 106066817, 157538028, 172362967],[2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2976459, 3990624, 2590135, 2590135, 2590135, 2590135, 3990624, 3990624, 3990624, 3990624, 5215192, 3724294, 3720441, 2445417, 2207264]⟩,
⟨48940,135409392175,6036331569,0,61995776,0,61995776,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 159013768, 116675438, 170456466, 170456466, 180960705, 180960705, 116675438, 116675438, 116675438, 116675438, 85807275, 114924031, 111671464, 159285208, 173809021],[2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2420842, 3361759, 2230291, 2230291, 2103423, 2103423, 3361759, 3361759, 3361759, 3361759, 4644492, 3412483, 3525572, 2416322, 2189799]⟩,
⟨54848,129657109942,9131271939,0,61995776,0,61995776,[160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 141058835, 105797408, 160527648, 160527648, 160527648, 160527648, 105797408, 105797408, 105797408, 105797408, 80075632, 110290023, 108105318, 158173506, 172888920],[2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2751077, 3729809, 2395632, 2395632, 2395632, 2395632, 3729809, 3729809, 3729809, 3729809, 4988558, 3573604, 3649564, 2434834, 2200912]⟩,
⟨50016,140269481307,4244687028,0,61995776,0,61995776,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 172295506, 128792931, 196075576, 196075576, 196075576, 196075576, 128792931, 128792931, 128792931, 128792931, 90047122, 119012215, 115643944, 160107564, 174489644],[1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 2208079, 3022488, 1920870, 1920870, 1920870, 1920870, 3022488, 3022488, 3022488, 3022488, 4419946, 3296333, 3390639, 2402627, 2181579]⟩,
⟨51867,126333558471,12668252587,0,61995776,0,61995776,[134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 118039528, 95481128, 134331237, 134331237, 134331237, 134331237, 95481128, 95481128, 95481128, 95481128, 72727321, 103936882, 104723330, 156748236, 171709296],[2898812, 2898812, 2898812, 2898812, 2898812, 2898812, 2898812, 2898812, 2898812, 2898812, 3323566, 4151940, 2898812, 2898812, 2898812, 2898812, 4151940, 4151940, 4151940, 4151940, 5518079, 3794498, 3767153, 2458569, 2215159]⟩]
private theorem success : checkAll pk2_25_25_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_25_8_0 lg mn ≤ 119338302773932350 := by decide +kernel
theorem cert : Cert pk2_25_25_8_0 ![5000000000000,1490000000000,0,0] 119338302773932350 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_25_8_0 119338302773932350 ≤ 121713344228609797 := by decide +kernel
end pk2_25_25_8_0_v

namespace pk2_28_0_0_0_v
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
![1270118630860,21741967358,8959384524,609871852],
![0,70168017337,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941656,243339679880,76038346880,1636414109],
![6100235842148,183106303164,0,0],
![0,0,0,0],
![42432093660913,857669073525,28788459093,0],
![17337171977006,0,24286005307,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2076747098903,133946494200,20811843696,415569670]
  | some i => match i.val with
    | 1 => ![440467522996,116852276257,19844951584,406651362]
    | 3 => ![440467522996,116852276257,19844951584,406651362]
    | 4 => ![440467522996,116852275265,19844951584,406651362]
    | 5 => ![1873480893743,114076184153,19814944096,456117151]
    | 7 => ![1889593583943,114076184153,19814944096,451602855]
    | 9 => ![1726134147417,114076184153,21729644362,497399827]
    | 10 => ![2050184499803,116196620658,20516102596,424811502]
    | 12 => ![1986492947417,115356301959,23134681994,429083471]
    | 13 => ![2036922567263,114076184153,19814944096,450094490]
    | 15 => ![1967954823823,115005595246,19814944096,450094490]
    | 16 => ![2274467747417,119981905739,22760131418,371174179]
    | 17 => ![2124119467483,117267490306,21255952996,399750943]
    | 18 => ![2448001424563,123497054623,28570161018,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2863339,100334165,3946792,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199362, 123599381, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,116696752892,19843875872,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,116696752892,19843875872,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016967, 91016966, 91016966, 91016966, 67002778, 127199362, 123599381, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨53888,113974958739,12086937594,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 127199362, 123599381, 161643121, 175429710],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 2514971, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5161538, 3067106, 3167899, 2377056, 2170225]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 127199362, 123599381, 161691791, 175429710],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 2501881, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5144180, 3067106, 3167899, 2376246, 2170225]⟩,
⟨53272,113974958739,13144901788,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 127199362, 125857657, 161198045, 176758492],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 2638775, 3749341, 1842234, 1842234, 1842234, 1842234, 3749341, 3749341, 3749341, 3749341, 5320267, 3067106, 3104671, 2384468, 2154176]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619601, 138619601, 138619601, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 161981780, 106025487, 199155982, 199155982, 199155982, 199155982, 106025487, 106025487, 106025487, 106025487, 80326816, 128050282, 124426218, 162176872, 176208775],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2371417, 3721878, 1883666, 1883666, 1883666, 1883666, 3721878, 3721878, 3721878, 3721878, 4971183, 3043281, 3144749, 2368168, 2160816]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115445983, 216851237, 216851237, 216851237, 216851237, 115445983, 115445983, 115445983, 115445983, 79334919, 129001832, 127514541, 161984485, 177409389],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2423160, 3396181, 1723467, 1723467, 1723467, 1723467, 3396181, 3396181, 3396181, 3396181, 5039795, 3016639, 3058281, 2371372, 2146315]⟩,
⟨46746,114027927428,7948159370,0,61995776,0,61995776,[128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 161334797, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 80120283, 127199362, 123599381, 162136813, 175429710],[3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 2382191, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 4985470, 3067106, 3167899, 2368835, 2170225]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059793, 133059792, 133059793, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 127199362, 123599381, 161928489, 175429710],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2438220, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5059765, 3067106, 3167899, 2372304, 2170225]⟩,
⟨48940,119966944847,9248530741,0,61995776,0,61995776,[153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 170456466, 114098680, 214320492, 214320492, 202924354, 214320492, 114098680, 114098680, 114098680, 114098680, 83819669, 130774005, 127072854, 162854341, 178129326],[2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2230291, 3441180, 1744307, 1744307, 1838152, 1744307, 3441180, 3441180, 3441180, 3441180, 4762702, 2976927, 3070648, 2356886, 2137620]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 165588722, 108686821, 204154974, 202924354, 204154974, 202924354, 108686821, 108686821, 108686821, 108686821, 81478237, 128948160, 125298683, 162400200, 177030831],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2311351, 3629346, 1828018, 1838152, 1828018, 1838152, 3629346, 3629346, 3629346, 3629346, 4901956, 3018142, 3120322, 2364449, 2150887]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134998067, 202924354, 251394156, 202924354, 250671240, 134998067, 134998067, 134998067, 134998067, 86522185, 135816729, 133924304, 163378518, 178563160],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2098246, 2884169, 1838152, 1441261, 1838152, 1444965, 2884169, 2884169, 2884169, 2884169, 4601973, 2866191, 2907748, 2348157, 2132380]⟩,
⟨65075,133945714197,20810717487,0,61995776,0,61995776,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 163277644, 106981623, 200951967, 200951967, 200951967, 200951967, 106981623, 106981623, 106981623, 106981623, 80740486, 128372862, 124739668, 162257107, 176504114],[2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2349837, 3688634, 1861974, 1861974, 1861974, 1861974, 3688634, 3688634, 3688634, 3688634, 4945832, 3034250, 3135973, 2366832, 2157249]⟩]
private theorem success : checkAll pk2_28_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_0_0_0 lg mn ≤ 120720618238454468 := by decide +kernel
theorem cert : Cert pk2_28_0_0_0 ![5000000000000,1490000000000,0,0] 120720618238454468 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_0_0_0 120720618238454468 ≤ 123250480237021069 := by decide +kernel
end pk2_28_0_0_0_v

namespace pk2_28_12_0_0_v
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
![960615374436,81111877189,975601558,582549681],
![0,0,5915389007,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272304145072,439163343779,0,385114662],
![5632854796917,0,72218477580,1150945491],
![43065895001329,0,0,159019405],
![0,863180481207,35434594332,0],
![17337171977006,0,24025777780,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1614021105240,126622252108,22188557071,439874479]
  | some i => match i.val with
    | 1 => ![440467563419,118902601312,19347307131,406673145]
    | 3 => ![415724972653,118902601312,19347307131,431240375]
    | 4 => ![415724972653,118902601312,19347307131,431240375]
    | 5 => ![1429347224026,106368582383,19317299643,519427055]
    | 7 => ![1460425812586,106368582383,19317299643,519427055]
    | 9 => ![1329850782686,106379243490,19317299643,539799755]
    | 10 => ![1564293239106,106368582383,19317299643,519427055]
    | 12 => ![1392856705240,106726248747,21954863557,513470945]
    | 13 => ![1849896383686,106368582383,19317299643,519427055]
    | 15 => ![1485477122786,106368582383,19317299643,519427055]
    | 16 => ![1663228202686,108742906057,20022990543,499668655]
    | 17 => ![1604608401666,107020857409,19317299643,519427055]
    | 18 => ![1736394780106,109990949783,24991997605,406574003]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118901821309,19346231419,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 119449475, 116068829, 159667295, 175429710],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 4314944, 4731234, 2510938, 2510938, 2510938, 2510938, 4731234, 4731234, 4731234, 4731234, 6215008, 3284090, 3378743, 2409959, 2170225]⟩,
⟨66736,118901821309,19346231419,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 119449474, 116068829, 159592557, 175429710],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,118901821309,19346231419,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 119449474, 116068829, 159592557, 175429710],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨53888,106260227800,13798329907,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 103936882, 116263772, 116263772, 116594897, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72607400, 119449474, 116068829, 161182312, 175429710],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3794498, 3373284, 3373284, 3364014, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5527625, 3284090, 3378743, 2384730, 2170225]⟩,
⟨49888,106260227800,11676384022,0,61995776,0,61995776,[118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 103936882, 118791706, 118791706, 118111065, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73091397, 119449474, 116068829, 161276188, 175429710],[3302506, 3302506, 3302506, 3302506, 3302506, 3302506, 3302506, 3794498, 3302506, 3302506, 3321563, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5489097, 3284090, 3378743, 2383167, 2170225]⟩,
⟨53272,106357917379,14750672421,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 111740941, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71057901, 119449474, 116068829, 160881773, 175429710],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 3523156, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5650970, 3284090, 3378743, 2389735, 2170225]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 127240336, 127240336, 123178265, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 74708968, 119449474, 116068829, 161589930, 175429710],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3794498, 3065958, 3065958, 3179690, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5360333, 3284090, 3378743, 2377942, 2170225]⟩,
⟨51784,106618327099,12096595698,0,61995776,0,61995776,[113295596, 113295596, 113295596, 113295596, 113295596, 113295596, 113295596, 104568773, 113295596, 113295596, 114814686, 103761766, 191432522, 191432522, 191432522, 191432522, 103761766, 103761766, 103761766, 103761766, 72039114, 119953017, 119179539, 161072088, 176654244],[3469102, 3469102, 3469102, 3469102, 3469102, 3469102, 3469102, 3772527, 3469102, 3469102, 3416285, 3801900, 1976947, 1976947, 1976947, 1976947, 3801900, 3801900, 3801900, 3801900, 5572862, 3269992, 3291648, 2386565, 2155436]⟩,
⟨46746,106260227800,9622799577,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 128697654, 128697654, 137111487, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 79156784, 119449474, 116068829, 162452623, 175429710],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3794498, 3025156, 3025156, 2837759, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5052117, 3284090, 3378743, 2363576, 2170225]⟩,
⟨49416,106260227800,11504899375,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 103936882, 120829392, 120829392, 119333200, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73481531, 119449474, 116068829, 161351858, 175429710],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3794498, 3245455, 3245455, 3287345, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5458041, 3284090, 3378743, 2381906, 2170225]⟩,
⟨48940,108726077475,11586754993,0,61995776,0,61995776,[135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 124866953, 135287768, 135287768, 128004839, 96811440, 181848515, 181848515, 181848515, 181848515, 96811440, 96811440, 96811440, 96811440, 76249725, 120305896, 116901012, 161888773, 176213811],[2877807, 2877807, 2877807, 2877807, 2877807, 2877807, 2877807, 3132409, 2877807, 2877807, 3044554, 4095705, 2092701, 2092701, 2092701, 2092701, 4095705, 4095705, 4095705, 4095705, 5253206, 3260112, 3355443, 2372965, 2160755]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519585, 130519585, 130519585, 130519585, 130519584, 130519584, 113693081, 130519585, 130519585, 125145046, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 75336811, 119449474, 116068829, 161711706, 175429710],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3455282, 2982514, 2982514, 3124623, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5316354, 3284090, 3378743, 2375914, 2170225]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 131574278, 114686711, 215425037, 215425037, 215425037, 215425037, 114686711, 114686711, 114686711, 114686711, 77389175, 124549753, 122761065, 162109780, 177513089],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 2959353, 3420734, 1735211, 1735211, 1735211, 1735211, 3420734, 3420734, 3420734, 3420734, 5174387, 3141290, 3191371, 2369285, 2145063]⟩,
⟨65075,126621472105,22187430862,0,61995776,0,61995776,[131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 121172708, 131285217, 131285217, 125604246, 104493564, 196278450, 196278450, 196278450, 196278450, 104493564, 104493564, 104493564, 104493564, 75483399, 122897680, 119419444, 161740138, 177207155],[2965701, 2965701, 2965701, 2965701, 2965701, 2965701, 2965701, 3235842, 2965701, 2965701, 3111766, 3775142, 1918420, 1918420, 1918420, 1918420, 3775142, 3775142, 3775142, 3775142, 5306215, 3187546, 3284931, 2375441, 2148758]⟩]
private theorem success : checkAll pk2_28_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_12_0_0 lg mn ≤ 114033913080523323 := by decide +kernel
theorem cert : Cert pk2_28_12_0_0 ![5000000000000,1490000000000,0,0] 114033913080523323 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_12_0_0 114033913080523323 ≤ 116563775079089924 := by decide +kernel
end pk2_28_12_0_0_v

namespace pk2_28_12_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190731361827,0,0,486717486],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112502033677,19868137274,0,198282378],
![0,0,0,0],
![0,0,0,0],
![536297891832,38926849916,0,0],
![0,13917222771,1506523602,484374045],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620163221008,301261025025,0,1681371206],
![4903369256141,157088827652,69556432275,0],
![256725601971,0,0,0],
![43799198083887,651769909839,41850444529,0],
![17337171977006,215652285638,24827775729,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127444734478,95402259794,28059037331,482523115]
  | some i => match i.val with
    | 1 => ![440467563417,115230780851,20175971253,406520032]
    | 3 => ![415724972651,115403222658,20175971253,432535029]
    | 4 => ![415724972651,115403222658,20175971253,432535029]
    | 5 => ![972853507364,91636750984,20145963765,746966827]
    | 7 => ![1171212741204,91636750984,20145963765,746966827]
    | 9 => ![917748901424,91835702223,20145963765,746966827]
    | 10 => ![1064830582924,93632014531,20172581761,746966827]
    | 12 => ![849604334478,93107381986,21517285073,699276155]
    | 13 => ![1231089245984,91636750984,20145963765,746966827]
    | 15 => ![995484768964,92127093980,20145963765,746966827]
    | 16 => ![820727795704,95576149814,20145963765,746966827]
    | 17 => ![1076556728124,93899995019,20145963765,746966827]
    | 18 => ![1044082734478,93157864635,22875154401,652064603]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2863339,100334165,3946792,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 107646313, 107557216, 159667295, 175429710],[5962434, 5962434, 5962434, 5962434, 5962434, 5962434, 5962434, 7243946, 5027952, 5027952, 6456399, 5296544, 2843728, 2843728, 2843728, 2843728, 5296544, 5296544, 5296544, 5296544, 6644448, 3665523, 3668621, 2409959, 2170225]⟩,
⟨66736,115230000848,20174895541,128310011,3036009,94698049,4185042,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 107557216, 159592557, 175429710],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3676043, 3668621, 2411203, 2170225]⟩,
⟨66736,115230000848,20174895541,128310011,3036009,94698049,4185042,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 107557216, 159592557, 175429710],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3676043, 3668621, 2411203, 2170225]⟩,
⟨53888,91515741889,17069163337,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 79112747, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66059558, 107557216, 107557216, 160699297, 175429710],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3379798, 3379798, 5055164, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6091269, 3668621, 3668621, 2392773, 2170225]⟩,
⟨49888,91515741889,14870749438,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 96374955, 136118666, 136118666, 88789750, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69148688, 107557216, 107557216, 161298461, 175429710],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4114156, 2859561, 2859561, 4483452, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5810881, 3668621, 3668621, 2382796, 2170225]⟩,
⟨53272,91515741889,17879594584,0,61995776,0,61995776,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 107557216, 107557216, 160532848, 175429710],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 5241120, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6173429, 3668621, 3668621, 2395545, 2170225]⟩,
⟨58946,93618997701,20171535405,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67491953, 110689950, 107557216, 160977123, 175429710],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 4775774, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5961256, 3559699, 3668621, 2388147, 2170225]⟩,
⟨51784,93062006962,15121299506,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 82819159, 155565717, 155565717, 155565717, 155565717, 82819159, 82819159, 82819159, 82819159, 64140145, 110316895, 109174715, 160327010, 176037580],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 5488412, 4822206, 2478261, 2478261, 2478261, 2478261, 4822206, 4822206, 4822206, 4822206, 6282377, 3572669, 3612382, 2398973, 2162883]⟩,
⟨46746,91515741889,12801566796,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 100870191, 136118666, 136118666, 91710842, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70081170, 107557216, 107557216, 161479324, 175429710],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3924133, 2859561, 2859561, 4335917, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5728721, 3668621, 3668621, 2379784, 2170225]⟩,
⟨49416,92033255248,14569376463,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423393, 83182166, 118450550, 118450550, 80216818, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66412004, 110689950, 107557216, 160767657, 175429710],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708043, 4800617, 3312058, 3312058, 4978792, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6059279, 3559699, 3668621, 2391635, 2170225]⟩,
⟨48940,94600428432,14525045614,0,61995776,0,61995776,[87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 70062265, 99767946, 99767946, 71691251, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 63690440, 109963803, 107557216, 160239786, 175429710],[4536432, 4536432, 4536432, 4536432, 4536432, 4536432, 4536432, 5730226, 3970727, 3970727, 5600553, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6328544, 3584946, 3668621, 2400425, 2170225]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 110689950, 107557216, 161012543, 175429710],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3069394, 3069394, 4741752, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5944681, 3559699, 3668621, 2387557, 2170225]⟩,
⟨50132,93144553019,14523007391,0,61995776,0,61995776,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 82587679, 87703578, 164740504, 164740504, 164740504, 164740504, 87703578, 87703578, 87703578, 87703578, 67168839, 112694905, 110775976, 160914452, 176523776],[3527403, 3527403, 3527403, 3527403, 3527403, 3527403, 3527403, 4583627, 3166595, 3166595, 4835973, 4538311, 2325477, 2325477, 2325477, 2325477, 4538311, 4538311, 4538311, 4538311, 5990584, 3489988, 3556708, 2389190, 2157011]⟩,
⟨65075,95389975859,28057911122,0,61995776,0,61995776,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 86654507, 104941751, 189891391, 189891391, 189891391, 189891391, 104941751, 104941751, 104941751, 104941751, 68467067, 113714223, 116853369, 161166255, 176732181],[3253818, 3253818, 3253818, 3253818, 3253818, 3253818, 3253818, 4266307, 2937755, 2937755, 4594104, 3759559, 1995561, 1995561, 1995561, 1995561, 3759559, 3759559, 3759559, 3759559, 5872749, 3454547, 3356777, 2384997, 2154494]⟩]
private theorem success : checkAll pk2_28_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_12_12_0 lg mn ≤ 107336869779633139 := by decide +kernel
theorem cert : Cert pk2_28_12_12_0 ![5000000000000,1490000000000,0,0] 107336869779633139 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_12_12_0 107336869779633139 ≤ 109866731778199740 := by decide +kernel
end pk2_28_12_12_0_v

namespace pk2_28_16_0_0_v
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
![1270118630860,91909984695,8959384524,609871852],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941657,390197939447,0,1728326650],
![4478572147332,0,72754242144,0],
![42317568607083,0,0,0],
![0,691071378322,51222463910,0],
![16790647291951,202845738800,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2076746964568,133946494200,20811843696,415569670]
  | some i => match i.val with
    | 1 => ![440467756697,117030372636,19844951584,406651362]
    | 3 => ![440467756697,117030372636,19844951584,406651362]
    | 4 => ![440467756697,117030372636,19844951584,406651362]
    | 5 => ![1873480759408,114066350728,19814944622,456117151]
    | 7 => ![1889593449608,114066350728,19814944622,451602855]
    | 9 => ![1726133981117,114066353728,21023465464,497399827]
    | 10 => ![2050184365468,116196620658,20516102222,424811502]
    | 12 => ![1986492781117,115347186124,23134668312,429083471]
    | 13 => ![2457642750608,114066350728,19814944622,450094490]
    | 15 => ![1967954689488,115005595246,19814944622,450094490]
    | 16 => ![2274467583668,119981905739,22760120806,371174179]
    | 17 => ![2124119333148,117267490306,21255952622,399787890]
    | 18 => ![2448001581117,123487612264,28570147336,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,116696752892,19843875872,135946601,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,116696752892,19843875872,135946601,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨53888,113974958739,12086937594,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 123213798, 119726616, 156398788, 169722927],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 2514971, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5161538, 3178695, 3276330, 2464388, 2242506]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 123213798, 119726616, 156447458, 169722927],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 2501881, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5144180, 3178695, 3276330, 2463578, 2242506]⟩,
⟨53272,113974958739,13144901788,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 123213799, 121152150, 155953712, 171051708],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 2638775, 3749341, 1842234, 1842234, 1842234, 1842234, 3749341, 3749341, 3749341, 3749341, 5320267, 3178695, 3236418, 2471800, 2223102]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619600, 138619601, 138619600, 138619600, 161981780, 106025487, 199155982, 199155982, 199155982, 199155982, 106025487, 106025487, 106025487, 106025487, 80326816, 124064718, 120553453, 156932539, 170501991],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2371417, 3721878, 1883666, 1883666, 1883666, 1883666, 3721878, 3721878, 3721878, 3721878, 4971183, 3154871, 3253180, 2455500, 2229741]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115445983, 216851237, 216851237, 216851237, 216851237, 115445983, 115445983, 115445983, 115445983, 79334919, 124488666, 123641776, 156740152, 171702605],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2423160, 3396181, 1723467, 1723467, 1723467, 1723467, 3396181, 3396181, 3396181, 3396181, 5039795, 3143001, 3166712, 2458703, 2215240]⟩,
⟨46746,114027927428,7948159370,0,61995776,0,61995776,[128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 181859745, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 86672336, 123213798, 119726616, 158163308, 169722927],[3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 2092565, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 4593043, 3178695, 3276330, 2435004, 2242506]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059792, 133059792, 133059792, 133059793, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 123213798, 119726616, 156684156, 169722927],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2438220, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5059765, 3178695, 3276330, 2459636, 2242506]⟩,
⟨48940,119966944847,9248530741,0,61995776,0,61995776,[153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 172923486, 114098680, 214320492, 214320492, 214320492, 214320492, 114098680, 114098680, 114098680, 114098680, 83819669, 126788441, 123200089, 157610009, 172422542],[2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2200495, 3441180, 1744307, 1744307, 1744307, 1744307, 3441180, 3441180, 3441180, 3441180, 4762702, 3078611, 3179079, 2444218, 2206545]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618592, 143618592, 165588722, 108686821, 204154974, 204154974, 204154974, 204154974, 108686821, 108686821, 108686821, 108686821, 81478237, 124962596, 121425918, 157155867, 171324047],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2311351, 3629346, 1828018, 1828018, 1828018, 1828018, 3629346, 3629346, 3629346, 3629346, 4901956, 3129731, 3228753, 2451781, 2219812]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134998067, 251394156, 251394156, 250671240, 251394156, 134998067, 134998067, 134998067, 134998067, 86522185, 131554356, 130051539, 158134185, 172856377],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2098246, 2884169, 1441261, 1441261, 1444965, 1441261, 2884169, 2884169, 2884169, 2884169, 4601973, 2959791, 2992792, 2435489, 2201305]⟩,
⟨65075,133945714197,20810717487,0,61995776,0,61995776,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 163277644, 106981623, 200951967, 200951967, 200951967, 200951967, 106981623, 106981623, 106981623, 106981623, 80740486, 124387298, 120866903, 157012774, 170797331],[2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2349837, 3688634, 1861974, 1861974, 1861974, 1861974, 3688634, 3688634, 3688634, 3688634, 4945832, 3145839, 3244404, 2454164, 2226174]⟩]
private theorem success : checkAll pk2_28_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_16_0_0 lg mn ≤ 118714346086180747 := by decide +kernel
theorem cert : Cert pk2_28_16_0_0 ![5000000000000,1490000000000,0,0] 118714346086180747 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_16_0_0 118714346086180747 ≤ 121244208084747348 := by decide +kernel
end pk2_28_16_0_0_v

namespace pk2_28_20_20_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190731361827,0,0,486717486],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112502033677,19868137274,0,192271513],
![0,0,0,369685284],
![0,0,0,0],
![1605823504520,21267605539,4755580214,0],
![0,76497196598,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1977601047256,224336030091,76627026784,438260706],
![4478572147332,162598171490,0,1104035345],
![0,0,0,0],
![40230093928486,707263946242,45046693585,0],
![16133335159506,186653170880,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127444579223,99550186334,27293174713,481969957]
  | some i => match i.val with
    | 1 => ![440467445062,115230780851,20175971253,406520032]
    | 3 => ![415725217396,115230780851,20175971253,432535029]
    | 4 => ![415725217396,115230780851,20175971253,432535029]
    | 5 => ![972853720069,91607133878,20145964317,674078840]
    | 7 => ![1171212953909,91607133878,20145964317,674078840]
    | 9 => ![917749114129,91861404506,20145964317,674078840]
    | 10 => ![1064830795629,93632014531,20172581761,674078840]
    | 12 => ![849604579223,93152186716,21517255320,648316611]
    | 13 => ![1231089458689,91607133878,20145964317,674078840]
    | 15 => ![995484981669,92047252403,20145964317,674078840]
    | 16 => ![820727677349,94339053214,20145964317,674078840]
    | 17 => ![1076556609769,93899995019,20145964317,674078840]
    | 18 => ![1044082979223,93234634182,22875123800,597657080]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2863339,100334165,3946792,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 114622104, 86762330, 168250965, 168250965, 168250965, 168250965, 86762330, 86762330, 86762330, 86762330, 67388104, 123213799, 119726616, 148117535, 162860960],[5962434, 5962434, 5962434, 5962434, 5962434, 5962434, 5962434, 7243946, 5027952, 5027952, 3422981, 4587691, 2267018, 2267018, 2267018, 2267018, 4587691, 4587691, 4587691, 4587691, 5970682, 3178695, 3276330, 2602293, 2356776]⟩,
⟨66736,115230000848,20174895541,128310011,3036009,94698049,4185042,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 123213799, 119726616, 148042798, 162860960],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 3464950, 4642031, 2267018, 2267018, 2267018, 2267018, 4642031, 4642031, 4642031, 4642031, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,115230000848,20174895541,128310011,3036009,94698049,4185042,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002778, 123213798, 119726616, 148042798, 162860960],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 3464950, 4642031, 2267018, 2267018, 2267018, 2267018, 4642031, 4642031, 4642031, 4642031, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨53888,91515741889,17069163337,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 131289819, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72708836, 123213798, 119726616, 149149538, 162860960],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3379798, 3379798, 2965600, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5519550, 3178695, 3276330, 2585107, 2356776]⟩,
⟨49888,91515741889,14870749438,0,61995776,0,61995776,[104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 96374955, 136118666, 136118666, 140966821, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 75797966, 123213798, 119726616, 149748702, 162860960],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4114156, 2859561, 2859561, 2753098, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5284455, 3178695, 3276330, 2575130, 2356776]⟩,
⟨53272,91515741889,17879594584,0,61995776,0,61995776,[98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 128601524, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 71850668, 123213798, 119726616, 148983089, 162860960],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 3027847, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5587863, 3178695, 3276330, 2587879, 2356776]⟩,
⟨58946,93618997701,20171535405,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 135776939, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74141231, 123213798, 119726616, 149427364, 162860960],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 2867065, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5405527, 3178695, 3276330, 2580481, 2356776]⟩,
⟨51784,93062006962,15121299506,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 125277070, 94506413, 177518802, 177518802, 177518802, 177518802, 94506413, 94506413, 94506413, 94506413, 70789423, 124751649, 121344115, 148777251, 163468830],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 3120927, 4194721, 2144994, 2144994, 2144994, 2144994, 4194721, 4194721, 4194721, 4194721, 5672341, 3135638, 3231043, 2591307, 2346653]⟩,
⟨46746,91515741889,12801566796,0,61995776,0,61995776,[104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 100870191, 136118666, 136118666, 143887914, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 76730448, 123213798, 119726616, 149929565, 162860960],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3924133, 2859561, 2859561, 2688952, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5219953, 3178695, 3276330, 2572118, 2356776]⟩,
⟨49416,92033255248,14569376463,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423393, 83182166, 118450550, 118450550, 132393890, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 73061282, 123213798, 119726616, 149217898, 162860960],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708043, 4800617, 3312058, 3312058, 2941355, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5491494, 3178695, 3276330, 2583969, 2356776]⟩,
⟨48940,94191242027,14610160894,0,61995776,0,61995776,[87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 70062265, 99767946, 99767946, 123868323, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 70339718, 123213798, 119726616, 148690026, 162860960],[4536432, 4536432, 4536432, 4536432, 4536432, 4536432, 4536432, 5730226, 3970727, 3970727, 3160369, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5708139, 3178695, 3276330, 2592759, 2356776]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 136348997, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74323846, 123213798, 119726616, 149462783, 162860960],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3069394, 3069394, 2854503, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5390990, 3178695, 3276330, 2579891, 2356776]⟩,
⟨50132,93144553019,14523007391,0,61995776,0,61995776,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 134764751, 99390832, 186693589, 186693589, 186693589, 186693589, 99390832, 99390832, 99390832, 99390832, 73818117, 124833745, 122945375, 149364693, 163955026],[3527403, 3527403, 3527403, 3527403, 3527403, 3527403, 3527403, 4583627, 3166595, 3166595, 2889292, 3986668, 2034183, 2034183, 2034183, 2034183, 3986668, 3986668, 3986668, 3986668, 5431248, 3133339, 3186210, 2581524, 2338557]⟩,
⟨65075,99464435597,27292048504,0,61995776,0,61995776,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 138831578, 105087507, 216340661, 216340661, 202924354, 216340661, 105087507, 105087507, 105087507, 105087507, 75116345, 130524274, 128119629, 149616495, 164163430],[3253818, 3253818, 3253818, 3253818, 3253818, 3253818, 3253818, 4266307, 2937755, 2937755, 2799987, 3754491, 1727671, 1727671, 1838152, 1727671, 3754491, 3754491, 3754491, 3754491, 5331605, 2982411, 3041340, 2577331, 2335086]⟩]
private theorem success : checkAll pk2_28_20_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_20_20_0 lg mn ≤ 107205682296922797 := by decide +kernel
theorem cert : Cert pk2_28_20_20_0 ![5000000000000,1490000000000,0,0] 107205682296922797 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_20_20_0 107205682296922797 ≤ 109735544295489398 := by decide +kernel
end pk2_28_20_20_0_v

namespace pk2_28_20_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190731361827,0,0,486717486],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112502033677,19868137274,0,192271513],
![0,0,0,0],
![0,0,0,0],
![1605823504520,21267605539,1149848610,369685284],
![0,76497196598,3605731605,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1977601047257,386934201581,0,438260706],
![4478572147332,0,76627026785,1104035345],
![42317568607083,0,0,0],
![0,893917117122,27209463350,0],
![16790647291951,0,24013000561,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127444568180,99550186334,27293174713,481969957]
  | some i => match i.val with
    | 1 => ![440467429084,115230780851,20175971253,406520032]
    | 3 => ![415725206353,115230780851,20175971253,432535029]
    | 4 => ![415725206353,115230780851,20175971253,432535029]
    | 5 => ![972853704091,91607133878,20145964289,674078840]
    | 7 => ![1171212937931,91607133878,20145964289,674078840]
    | 9 => ![917749098151,91607136878,20145964289,674078840]
    | 10 => ![1064830779651,93632014531,20172581761,674078840]
    | 12 => ![849604568180,93152186716,21517271452,648316611]
    | 13 => ![1231089442711,91607136878,20145964289,674078840]
    | 15 => ![995484965691,92047252403,20145964289,674078840]
    | 16 => ![820727992431,94222034420,20145964289,674078840]
    | 17 => ![1076556593791,93899995019,20145964289,674078840]
    | 18 => ![1044082968180,93234634182,22875139932,597657080]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2863339,100334165,3946792,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 114622104, 86762330, 168250965, 168250965, 168250965, 168250965, 86762330, 86762330, 86762330, 86762330, 67388104, 123213798, 119726616, 154422962, 169722927],[5962434, 5962434, 5962434, 5962434, 5962434, 5962434, 5962434, 7243946, 5027952, 5027952, 3422981, 4587691, 2267018, 2267018, 2267018, 2267018, 4587691, 4587691, 4587691, 4587691, 5970682, 3178695, 3276330, 2497291, 2242506]⟩,
⟨66736,115230000848,20174895541,128310011,3036009,94698049,4185042,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833847, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 123213798, 119726616, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 3464950, 4642031, 2267018, 2267018, 2267018, 2267018, 4642031, 4642031, 4642031, 4642031, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,115230000848,20174895541,128310011,3036009,94698049,4185042,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 123213798, 119726616, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 3464950, 4642031, 2267018, 2267018, 2267018, 2267018, 4642031, 4642031, 4642031, 4642031, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨53888,91515741889,17069163337,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 131289819, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72708836, 123213798, 119726616, 155454965, 169722927],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3379798, 3379798, 2965600, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5519550, 3178695, 3276330, 2480105, 2242506]⟩,
⟨49888,91515741889,14870749438,0,61995776,0,61995776,[104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 96374955, 136118666, 136118666, 140966821, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 75797966, 123213798, 119726616, 156054129, 169722927],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4114156, 2859561, 2859561, 2753098, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5284455, 3178695, 3276330, 2470128, 2242506]⟩,
⟨53272,91515741889,17879594584,0,61995776,0,61995776,[98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 128601524, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 71850668, 123213799, 119726616, 155288516, 169722927],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 3027847, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5587863, 3178695, 3276330, 2482877, 2242506]⟩,
⟨58946,93618997701,20171535405,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 135776939, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74141231, 123213798, 119726616, 155732791, 169722927],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 2867065, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5405527, 3178695, 3276330, 2475479, 2242506]⟩,
⟨51784,93062006962,15121299506,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 125277070, 94506413, 177518802, 177518802, 177518802, 177518802, 94506413, 94506413, 94506413, 94506413, 70789423, 124751649, 121344115, 155082678, 170330797],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 3120927, 4194721, 2144994, 2144994, 2144994, 2144994, 4194721, 4194721, 4194721, 4194721, 5672341, 3135638, 3231043, 2486305, 2232383]⟩,
⟨46746,91515741889,12801566796,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 100870191, 136118666, 136118666, 143887914, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 76730448, 123213799, 119726616, 156234992, 169722927],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3924133, 2859561, 2859561, 2688952, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5219953, 3178695, 3276330, 2467116, 2242506]⟩,
⟨49416,92033255248,14569376463,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423393, 83182166, 118450550, 118450550, 132393890, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 73061282, 123213798, 119726616, 155523325, 169722927],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708043, 4800617, 3312058, 3312058, 2941355, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5491494, 3178695, 3276330, 2478967, 2242506]⟩,
⟨48940,94191242027,14610160894,0,61995776,0,61995776,[87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 70062265, 99767946, 99767946, 123868323, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 70339718, 123213798, 119726616, 154995454, 169722927],[4536432, 4536432, 4536432, 4536432, 4536432, 4536432, 4536432, 5730226, 3970727, 3970727, 3160369, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5708139, 3178695, 3276330, 2487757, 2242506]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 136348997, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74323846, 123213799, 119726616, 155768210, 169722927],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3069394, 3069394, 2854503, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5390990, 3178695, 3276330, 2474889, 2242506]⟩,
⟨50132,93144553019,14523007391,0,61995776,0,61995776,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 134764751, 99390832, 186693589, 186693589, 186693589, 186693589, 99390832, 99390832, 99390832, 99390832, 73818117, 124833745, 122945375, 155670120, 170816993],[3527403, 3527403, 3527403, 3527403, 3527403, 3527403, 3527403, 4583627, 3166595, 3166595, 2889292, 3986668, 2034183, 2034183, 2034183, 2034183, 3986668, 3986668, 3986668, 3986668, 5431248, 3133339, 3186210, 2476522, 2225936]⟩,
⟨65075,99464435597,27292048504,0,61995776,0,61995776,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 138831578, 105087507, 216340661, 216340661, 216340661, 216340661, 105087507, 105087507, 105087507, 105087507, 75116345, 130524274, 128119629, 155921922, 171025397],[3253818, 3253818, 3253818, 3253818, 3253818, 3253818, 3253818, 4266307, 2937755, 2937755, 2799987, 3754491, 1727671, 1727671, 1727671, 1727671, 3754491, 3754491, 3754491, 3754491, 5331605, 2982411, 3041340, 2472329, 2223419]⟩]
private theorem success : checkAll pk2_28_20_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_20_4_0 lg mn ≤ 109210827496889120 := by decide +kernel
theorem cert : Cert pk2_28_20_4_0 ![5000000000000,1490000000000,0,0] 109210827496889120 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_20_4_0 109210827496889120 ≤ 111740689495455721 := by decide +kernel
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
![722160811492,20753741900,2949803717,671556650],
![0,51743000603,4315387504,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219180465841,275350201190,0,1686781675],
![4092688924308,125186392878,68046940481,0],
![0,0,0,166459420],
![42869872125291,700215033205,35006460729,0],
![16790647291951,201494378634,22601910894,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2076746964568,133946494200,20811843696,419151210]
  | some i => match i.val with
    | 1 => ![440467756696,117667006923,19860538839,406651362]
    | 3 => ![440467756696,117667006923,19860538839,406651362]
    | 4 => ![440467756696,117667006923,19860538839,406651362]
    | 5 => ![1873480759408,115354856043,20007800375,456117151]
    | 7 => ![1889593449608,115354856043,20007800375,451874312]
    | 9 => ![1726133981117,115354856043,21026434775,497399827]
    | 10 => ![2050184365468,116196620119,20516102375,430387414]
    | 12 => ![1942524781117,117189123921,23666407342,438745207]
    | 13 => ![2457412332848,115354856043,20007800375,451874312]
    | 15 => ![1967954689488,115354856043,20007800375,451874312]
    | 16 => ![2279603181117,120083549085,22811511684,370318443]
    | 17 => ![2124119333148,117267490306,21255952775,399863127]
    | 18 => ![2448001581117,123493650051,28570147118,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,115257251594,11802480993,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 115463910, 112405108, 156398788, 169919892],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3083075, 4041114, 2169379, 2169379, 2169379, 2169379, 4041114, 4041114, 4041114, 4041114, 5340814, 3395679, 3500064, 2464388, 2239226]⟩,
⟨49888,115257251594,9727195571,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 115463910, 112405108, 156447458, 169919892],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3061067, 4041114, 2156222, 2156222, 2156222, 2156222, 4041114, 4041114, 4041114, 4041114, 5323457, 3395679, 3500064, 2463578, 2239226]⟩,
⟨53272,115257251594,12874577904,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102844, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 115463910, 113606328, 155953712, 171051708],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3284337, 4041114, 2312210, 2312210, 2312210, 2312210, 4041114, 4041114, 4041114, 4041114, 5521168, 3395679, 3458298, 2471800, 2223102]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 135249522, 99931267, 187447242, 187447242, 187447242, 187447242, 99931267, 99931267, 99931267, 99931267, 77735084, 116295914, 113004520, 156932539, 170484672],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2878647, 3963823, 2025081, 2025081, 2025081, 2025081, 3963823, 3963823, 3963823, 3963823, 5150460, 3372385, 3479223, 2455500, 2229950]⟩,
⟨51784,117092965087,9759480826,0,61995776,0,61995776,[131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 129997308, 111264494, 180168006, 180168006, 180168006, 180168006, 111264494, 111264494, 111264494, 111264494, 76058452, 117289634, 116719894, 156607342, 171592685],[2964490, 2964490, 2964490, 2964490, 2964490, 2964490, 2964490, 2964490, 2964490, 2964490, 2993983, 3539722, 2112997, 2112997, 2112997, 2112997, 3539722, 3539722, 3539722, 3539722, 5266437, 3344562, 3360514, 2460915, 2216568]⟩,
⟨46746,115257251594,7683129082,0,61995776,0,61995776,[134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 155116238, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84077013, 115463910, 112405108, 158162612, 169919892],[2899162, 2899162, 2899162, 2899162, 2899162, 2899162, 2899162, 2899162, 2899162, 2899162, 2485746, 4041114, 2063403, 2063403, 2063403, 2063403, 4041114, 4041114, 4041114, 4041114, 4747397, 3395679, 3500064, 2435016, 2239226]⟩,
⟨49416,115257251594,9566948544,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 115463910, 112405108, 156684156, 169919892],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2966739, 4041114, 2092230, 2092230, 2092230, 2092230, 4041114, 4041114, 4041114, 4041114, 5239042, 3395679, 3500064, 2459636, 2239226]⟩,
⟨48940,120068617220,9227381767,0,61995776,0,61995776,[154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 146441770, 108189317, 202958985, 202924354, 202958985, 202958985, 108189317, 108189317, 108189317, 108189317, 81307916, 119082004, 115711758, 157625521, 172435381],[2502147, 2502147, 2502147, 2502147, 2502147, 2502147, 2502147, 2502147, 2502147, 2502147, 2632870, 3646644, 1837867, 1838152, 1837867, 1837867, 3646644, 3646644, 3646644, 3646644, 4912085, 3294379, 3388740, 2443960, 2206390]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 138856464, 102592601, 192446234, 192446234, 192446234, 192446234, 102592601, 102592601, 102592601, 102592601, 78886505, 117193791, 113876986, 157155867, 171306728],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2799440, 3851323, 1964704, 1964704, 1964704, 1964704, 3851323, 3851323, 3851323, 3851323, 5070813, 3347245, 3448888, 2451781, 2220021]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 128903846, 202924354, 214344946, 214344946, 214344946, 128903846, 128903846, 128903846, 128903846, 83930453, 123564836, 122502606, 158134185, 172856377],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2493391, 3019383, 1838152, 1744106, 1744106, 1744106, 3019383, 3019383, 3019383, 3019383, 4756113, 3168867, 3198607, 2435489, 2201305]⟩,
⟨65075,133945714197,20810717487,0,61995776,0,61995776,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 136545386, 100887403, 189243227, 189243227, 189243227, 189243227, 100887403, 100887403, 100887403, 100887403, 78148754, 116618494, 113317970, 157012774, 170780012],[2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2850190, 3923405, 2003389, 2003389, 2003389, 2003389, 3923405, 3923405, 3923405, 3923405, 5121845, 3363353, 3468324, 2454164, 2226383]⟩]
private theorem success : checkAll pk2_28_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_0_0 lg mn ≤ 116995822289039119 := by decide +kernel
theorem cert : Cert pk2_28_24_0_0 ![5000000000000,1490000000000,0,0] 116995822289039119 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_0_0 116995822289039119 ≤ 119525684287605720 := by decide +kernel
end pk2_28_24_0_0_v

namespace pk2_28_24_24_0_v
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
![148113896892,48202193657,0,764293117],
![0,0,5070505915,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,417768479109,0,366340052],
![3490506966797,0,60266525690,1752445172],
![0,0,0,0],
![41645122547958,723109351366,39337593321,0],
![16133335159506,184770427280,22070108073,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2076746980545,133946494200,20811843696,423092301]
  | some i => match i.val with
    | 1 => ![440467767739,116975332088,19860538839,406651362]
    | 3 => ![440467767739,116975332088,19860538839,406651362]
    | 4 => ![440467767739,116975332088,19860538839,406651362]
    | 5 => ![1873480775385,116258670702,20454766501,456117151]
    | 7 => ![1889593465585,116258670702,20454766501,451602855]
    | 9 => ![1726133992159,116258670702,21026434801,497856517]
    | 10 => ![2050184381445,116288926446,20516102401,436517477]
    | 12 => ![1907628792159,118654773008,24088431525,446549839]
    | 13 => ![2456878017985,116258670702,20454766501,439615231]
    | 15 => ![1967954705465,116258670702,20454766501,439615231]
    | 16 => ![2291505592159,120319109084,22930614293,368335095]
    | 17 => ![2124119349125,117267489767,21255952801,400007539]
    | 18 => ![2448001592159,123425888841,26784578477,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358207, 100432974, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358207, 100432974, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,116149548592,11604538870,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816083, 91816083, 91816083, 70925659, 103936882, 101169100, 150093361, 163554554],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 4019085, 4330601, 2847090, 2847090, 2847090, 2847090, 4330601, 4330601, 4330601, 4330601, 5661497, 3794498, 3911497, 2569390, 2345226]⟩,
⟨49888,116149548592,9533881088,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816083, 91816083, 91816083, 71176589, 103936882, 101169100, 150142031, 163554554],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3985857, 4330601, 2823167, 2823167, 2823167, 2823167, 4330601, 4330601, 4330601, 4330601, 5641522, 3794498, 3911497, 2568580, 2345226]⟩,
⟨53272,116149548592,12686470180,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 103936882, 101843238, 149648285, 164189741],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 4349817, 4330601, 3080416, 3080416, 3080416, 3080416, 4330601, 4330601, 4330601, 4330601, 5857872, 3794498, 3883000, 2576802, 2334648]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619600, 107244501, 92036715, 148634063, 148634063, 148634063, 148634063, 92036715, 92036715, 92036715, 92036715, 73677538, 103994858, 101241430, 150627112, 163622705],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 3679494, 4319458, 2593691, 2593691, 2593691, 2593691, 4319458, 4319458, 4319458, 4319458, 5442438, 3792482, 3908440, 2560502, 2344091]⟩,
⟨51784,118550257049,9434327945,0,61995776,0,61995776,[128980942, 128980942, 128980942, 128980942, 128980942, 128980942, 128980942, 128980942, 128980942, 128980942, 100289883, 101940098, 138995404, 138995404, 138995404, 138995404, 101940098, 101940098, 101940098, 101940098, 71457458, 108525960, 105454471, 150196508, 164643478],[3017224, 3017224, 3017224, 3017224, 3017224, 3017224, 3017224, 3017224, 3017224, 3017224, 3948664, 3878906, 2796389, 2796389, 2796389, 2796389, 3878906, 3878906, 3878906, 3878906, 5619164, 3634939, 3741732, 2567672, 2327092]⟩,
⟨46746,116149548592,7490758560,0,61995776,0,61995776,[138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 127085146, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816083, 91816082, 91816083, 80011144, 103936882, 101169100, 151855571, 163554554],[2813742, 2813742, 2813742, 2813742, 2813742, 2813742, 2813742, 2813742, 2813742, 2813742, 3070304, 4330601, 2206028, 2206028, 2206028, 2206028, 4330601, 4330601, 4330601, 4330601, 4993019, 3794498, 3911497, 2540045, 2345226]⟩,
⟨49416,116149548592,9374748573,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 103936882, 101169100, 150378729, 163554554],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 3824256, 4330601, 2706820, 2706820, 2706820, 2706820, 4330601, 4330601, 4330601, 4330601, 5544378, 3794498, 3911497, 2564638, 2345226]⟩,
⟨48940,120304253734,9178366776,0,61995776,0,61995776,[154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 119017404, 100723194, 164950557, 164950557, 164950557, 164950557, 100723194, 100723194, 100723194, 100723194, 77435728, 107120842, 104089120, 151356046, 165603170],[2488746, 2488746, 2488746, 2488746, 2488746, 2488746, 2488746, 2488746, 2488746, 2488746, 3296187, 3930347, 2321979, 2321979, 2321979, 2321979, 3930347, 3930347, 3930347, 3930347, 5171167, 3683794, 3789204, 2548363, 2311111]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 110851443, 94698049, 153633055, 153633055, 153633055, 153633055, 94698049, 94698049, 94698049, 94698049, 74828959, 105088087, 102113896, 150850440, 164444761],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 3554084, 4185042, 2510445, 2510445, 2510445, 2510445, 4185042, 4185042, 4185042, 4185042, 5351484, 3754471, 3871559, 2556783, 2330401]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 114586374, 175531767, 175531767, 175531767, 175531767, 114586374, 114586374, 114586374, 114586374, 79872907, 111797983, 108633889, 151828758, 165994410],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 3082428, 3424223, 2168993, 2168993, 2168993, 2168993, 3424223, 3424223, 3424223, 3424223, 5002581, 3521173, 3631186, 2540491, 2304596]⟩,
⟨65075,133945714197,20810717487,0,61995776,0,61995776,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 108540365, 92992851, 150430048, 150430048, 150430048, 150430048, 92992851, 92992851, 92992851, 92992851, 74091208, 104512790, 101554880, 150707347, 163918044],[2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 3634438, 4271166, 2563783, 2563783, 2563783, 2563783, 4271166, 4271166, 4271166, 4271166, 5409509, 3774474, 3895190, 2559166, 2339173]⟩]
private theorem success : checkAll pk2_28_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_24_0 lg mn ≤ 112515609807593169 := by decide +kernel
theorem cert : Cert pk2_28_24_24_0 ![5000000000000,1490000000000,0,0] 112515609807593169 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_24_0 112515609807593169 ≤ 115045471806159770 := by decide +kernel
end pk2_28_24_24_0_v

namespace pk2_28_24_8_0_v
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
![148113896892,44518472250,0,177173157],
![0,3683721407,5070505915,587119960],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,417768479109,61812417620,2053463533],
![3490506966797,0,0,0],
![43732597226555,0,0,0],
![0,707277697009,42987373279,0],
![16790647291951,200602081637,23050206510,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2076746964568,133946494200,20811843696,423092301]
  | some i => match i.val with
    | 1 => ![440467756696,116961305325,19860538839,406818909]
    | 3 => ![440467756696,116961305325,19860538839,406818909]
    | 4 => ![440467756696,116961305325,19860538839,406818909]
    | 5 => ![1873480759408,116258670702,20454766476,456117151]
    | 7 => ![1889593449608,116258670702,20454766476,451602855]
    | 9 => ![1726133981117,116258670702,21255621333,497399827]
    | 10 => ![2050184365468,116288926446,20516102376,436517477]
    | 12 => ![1894394150668,119206390764,23824016597,450257831]
    | 13 => ![2456878002008,116258670702,20454766476,439615231]
    | 15 => ![1967954689488,116258670702,20454766476,439615231]
    | 16 => ![2291505581117,120319109084,22930614755,368335095]
    | 17 => ![2124119333148,117358374458,21255952776,399981502]
    | 18 => ![2448001581117,123425888841,28019946931,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 102255960, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3865554, 2498535, 2242506]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772199, 80772199, 80772198, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 102255960, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3865554, 2498535, 2242506]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358207, 102255960, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3865554, 2498535, 2242506]⟩,
⟨53888,116149548592,11604538870,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816083, 91816082, 70925659, 103936882, 102992086, 156398788, 170416521],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 4019085, 4330601, 2847090, 2847090, 2847090, 2847090, 4330601, 4330601, 4330601, 4330601, 5661497, 3794498, 3834436, 2464388, 2230956]⟩,
⟨49888,116149548592,9533881088,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 103936882, 102992086, 156447458, 170416521],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3985857, 4330601, 2823167, 2823167, 2823167, 2823167, 4330601, 4330601, 4330601, 4330601, 5641522, 3794498, 3834436, 2463578, 2230956]⟩,
⟨53272,116149548592,12686470180,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 103936882, 103936882, 155953712, 171051708],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 4349817, 4330601, 3080416, 3080416, 3080416, 3080416, 4330601, 4330601, 4330601, 4330601, 5857872, 3794498, 3794498, 2471800, 2223102]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619601, 138619601, 138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 107244501, 92036715, 148634063, 148634063, 148634063, 148634063, 92036715, 92036715, 92036715, 92036715, 73677538, 103994858, 103064416, 156932539, 170484672],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 3679494, 4319458, 2593691, 2593691, 2593691, 2593691, 4319458, 4319458, 4319458, 4319458, 5442438, 3792482, 3831378, 2455500, 2229950]⟩,
⟨51784,119102949890,9311010399,0,61995776,0,61995776,[128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 99644229, 103936882, 138100568, 138100568, 138100568, 138100568, 103936882, 103936882, 103936882, 103936882, 71251350, 109582461, 106965650, 156461959, 171472358],[3042278, 3042278, 3042278, 3042278, 3042278, 3042278, 3042278, 3042278, 3042278, 3042278, 3975957, 3794498, 2816039, 2816039, 2816039, 2816039, 3794498, 3794498, 3794498, 3794498, 5635571, 3598205, 3689190, 2463336, 2218021]⟩,
⟨46746,116149548592,7490758560,0,61995776,0,61995776,[138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 127085146, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80011144, 103936882, 102992086, 158160998, 170416521],[2813742, 2813742, 2813742, 2813742, 2813742, 2813742, 2813742, 2813742, 2813742, 2813742, 3070304, 4330601, 2206028, 2206028, 2206028, 2206028, 4330601, 4330601, 4330601, 4330601, 4993019, 3794498, 3834436, 2435043, 2230956]⟩,
⟨49416,116149548592,9374748573,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816083, 91816083, 72396943, 103936882, 102992086, 156684156, 170416521],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 3824256, 4330601, 2706820, 2706820, 2706820, 2706820, 4330601, 4330601, 4330601, 4330601, 5544378, 3794498, 3834436, 2459636, 2230956]⟩,
⟨48940,120304253734,9178366776,0,61995776,0,61995776,[154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 119017404, 100723194, 164950557, 164950557, 164950557, 164950557, 100723194, 100723194, 100723194, 100723194, 77435728, 108996925, 105912106, 157661473, 172465137],[2488746, 2488746, 2488746, 2488746, 2488746, 2488746, 2488746, 2488746, 2488746, 2488746, 3296187, 3930347, 2321979, 2321979, 2321979, 2321979, 3930347, 3930347, 3930347, 3930347, 5171167, 3618564, 3725821, 2443361, 2206031]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 110851443, 94698049, 153633055, 153633055, 153633055, 153633055, 94698049, 94698049, 94698049, 94698049, 74828959, 106043148, 103936882, 157155867, 171306728],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 3554084, 4185042, 2510445, 2510445, 2510445, 2510445, 4185042, 4185042, 4185042, 4185042, 5351484, 3721264, 3794498, 2451781, 2220021]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 114586374, 175531767, 175531767, 175531767, 175531767, 114586374, 114586374, 114586374, 114586374, 79872907, 115173299, 111913677, 158134185, 172856377],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 3082428, 3424223, 2168993, 2168993, 2168993, 2168993, 3424223, 3424223, 3424223, 3424223, 5002581, 3403816, 3517151, 2435489, 2201305]⟩,
⟨65075,133945714197,20810717487,0,61995776,0,61995776,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 108540365, 92992851, 150430048, 150430048, 150430048, 150430048, 92992851, 92992851, 92992851, 92992851, 74091208, 106388872, 103377866, 157012774, 170780012],[2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 3634438, 4271166, 2563783, 2563783, 2563783, 2563783, 4271166, 4271166, 4271166, 4271166, 5409509, 3709244, 3818128, 2454164, 2226383]⟩]
private theorem success : checkAll pk2_28_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_8_0 lg mn ≤ 114608918806731101 := by decide +kernel
theorem cert : Cert pk2_28_24_8_0 ![5000000000000,1490000000000,0,0] 114608918806731101 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_8_0 114608918806731101 ≤ 117138780805297702 := by decide +kernel
end pk2_28_24_8_0_v

namespace pk2_28_28_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190731361827,0,0,486717486],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,192271513],
![112502033677,19868137274,0,0],
![0,0,0,480742378],
![0,0,0,0],
![536297891832,52844072686,1506523602,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620163221008,301261025025,0,1778232835],
![3490506966796,116631244484,66486388994,0],
![43732597226555,0,0,9838372],
![0,907879778645,40599157752,0],
![16790647291951,0,24013000561,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127444568181,95402259794,28059037331,482562494]
  | some i => match i.val with
    | 1 => ![440467429085,115230780851,20175971253,406520032]
    | 3 => ![415725206354,115403222659,20175971253,432535029]
    | 4 => ![415725206354,115403223651,20175971253,432535029]
    | 5 => ![972853704092,91624863999,20145964291,756653054]
    | 7 => ![1171212937932,91624863999,20145964291,756653054]
    | 9 => ![917749098152,91624863999,20145964291,756653054]
    | 10 => ![1064830779652,93632014531,20172581761,756653054]
    | 12 => ![849604568181,93104150137,21517271424,708961534]
    | 13 => ![1231089442712,91624863999,20145964291,756653054]
    | 15 => ![995484965692,92141357663,20145964291,756653054]
    | 16 => ![820727992432,95576149815,20145964291,756653054]
    | 17 => ![1076556593792,93899995019,20145964291,756653054]
    | 18 => ![1044082968181,93250562903,22875139904,661749982]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2863339,100334165,3946792,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 103705392, 103936882, 154422962, 169722927],[5962434, 5962434, 5962434, 5962434, 5962434, 5962434, 5962434, 7243946, 5027952, 5027952, 6456399, 5296544, 2843728, 2843728, 2843728, 2843728, 5296544, 5296544, 5296544, 5296544, 6644448, 3804283, 3794498, 2497291, 2242506]⟩,
⟨66736,115230000848,20174895541,128310011,3036009,94698049,4185042,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 103936882, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,115230000848,20174895541,128310011,3036009,94698049,4185042,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353501, 103358206, 103936882, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨53888,91515741889,17069163337,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 103936882, 103936882, 155454965, 169722927],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3379798, 3379798, 5055164, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6091269, 3794498, 3794498, 2480105, 2242506]⟩,
⟨49888,91515741889,14870749438,0,61995776,0,61995776,[104003973, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 96374955, 136118666, 136118666, 88789750, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 69148688, 103936882, 103936882, 156054129, 169722927],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4114156, 2859561, 2859561, 4483452, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5810881, 3794498, 3794498, 2470128, 2242506]⟩,
⟨53272,91515741889,17879594584,0,61995776,0,61995776,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 103936882, 103936882, 155288516, 169722927],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 5241120, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6173429, 3794498, 3794498, 2482877, 2242506]⟩,
⟨58946,93618997701,20171535405,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 67491953, 106964169, 103936882, 155732791, 169722927],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 4775774, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5961256, 3689241, 3794498, 2475479, 2242506]⟩,
⟨51784,93062006962,15121299506,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 82819159, 155565717, 155565717, 155565717, 155565717, 82819159, 82819159, 82819159, 82819159, 64140145, 106770044, 105554381, 155082678, 170330797],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 5488412, 4822206, 2478261, 2478261, 2478261, 2478261, 4822206, 4822206, 4822206, 4822206, 6282377, 3695991, 3738258, 2486305, 2232383]⟩,
⟨46746,91515741889,12801566796,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 100870191, 136118666, 136118666, 91710842, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70081170, 103936882, 103936882, 156234992, 169722927],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3924133, 2859561, 2859561, 4335917, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5728721, 3794498, 3794498, 2467116, 2242506]⟩,
⟨49416,92033255248,14569376463,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423393, 83182166, 118450550, 118450550, 80216818, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66412004, 104926135, 103936882, 155523325, 169722927],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708043, 4800617, 3312058, 3312058, 4978792, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6059279, 3760102, 3794498, 2478967, 2242506]⟩,
⟨48940,94191242027,14610160894,0,61995776,0,61995776,[87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 70062265, 99767946, 99767946, 71691251, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 63690440, 106364851, 103936882, 154995454, 169722927],[4536432, 4536432, 4536432, 4536432, 4536432, 4536432, 4536432, 5730226, 3970727, 3970727, 5600553, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6328544, 3710079, 3794498, 2487757, 2242506]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 106964169, 103936882, 155768210, 169722927],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3069394, 3069394, 4741752, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5944681, 3689241, 3794498, 2474889, 2242506]⟩,
⟨50132,93144553019,14523007391,0,61995776,0,61995776,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 82587679, 87703578, 164740504, 164740504, 164740504, 164740504, 87703578, 87703578, 87703578, 87703578, 67168839, 107050439, 107155641, 155670120, 170816993],[3527403, 3527403, 3527403, 3527403, 3527403, 3527403, 3527403, 4583627, 3166595, 3166595, 4835973, 4538311, 2325477, 2325477, 2325477, 2325477, 4538311, 4538311, 4538311, 4538311, 5990584, 3686242, 3682584, 2476522, 2225936]⟩,
⟨65075,95389975859,28057911122,0,61995776,0,61995776,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 86654507, 104941751, 189891391, 189891391, 189891391, 189891391, 104941751, 104941751, 104941751, 104941751, 68467067, 110668682, 113233034, 155921922, 171025397],[3253818, 3253818, 3253818, 3253818, 3253818, 3253818, 3253818, 4266307, 2937755, 2937755, 4594104, 3759559, 1995561, 1995561, 1995561, 1995561, 3759559, 3759559, 3759559, 3759559, 5872749, 3560438, 3471278, 2472329, 2223419]⟩]
private theorem success : checkAll pk2_28_28_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_12_0 lg mn ≤ 105393435770286377 := by decide +kernel
theorem cert : Cert pk2_28_28_12_0 ![5000000000000,1490000000000,0,0] 105393435770286377 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_12_0 105393435770286377 ≤ 107923297768852978 := by decide +kernel
end pk2_28_28_12_0_v

namespace pk2_28_28_24_0_v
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
![399529043004,57280971368,5628599433,91529669],
![0,0,0,543455746],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2572847332752,418301517858,60706992584,427538256],
![3490506966797,0,0,1661270961],
![0,0,0,0],
![41645122547958,907873212948,61407701393,0],
![16133335159506,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1614020981229,130303919498,21496526322,440053886]
  | some i => match i.val with
    | 1 => ![440467445062,121053098501,18861978427,406673145]
    | 3 => ![415725217396,121053098501,18861978427,431240375]
    | 4 => ![415725217396,121053098501,18861978427,431240375]
    | 5 => ![1429347436729,106369996839,18831971490,554576245]
    | 7 => ![1448792245829,106369993839,18831971490,554576245]
    | 9 => ![1329850995389,106379243490,18831971490,554576245]
    | 10 => ![1564293120749,106369996839,18831971490,554576245]
    | 12 => ![1379338175249,107290160319,21745062413,519542853]
    | 13 => ![1850476613509,106369996839,18831971490,554576245]
    | 15 => ![1485477004429,106369993839,18831971490,554576245]
    | 16 => ![1651501277009,108596713153,19881815190,507045886]
    | 17 => ![1604608283309,107020857409,19317300090,530909454]
    | 18 => ![1736394949983,109964185093,24991986945,406574003]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103358207, 100432974, 148117535, 162860960],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 6219425, 5103176, 3654464, 3654464, 3654464, 3654464, 5103176, 5103176, 5103176, 5103176, 6644448, 3818959, 3942615, 2602293, 2356776]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,106260227800,13798329907,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 103936882, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 103358207, 100432974, 149632553, 162860960],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3794498, 3373284, 3373284, 4461612, 4524036, 2591566, 2591566, 2591566, 2591566, 4524036, 4524036, 4524036, 4524036, 5865235, 3818959, 3942615, 2577064, 2356776]⟩,
⟨49888,106260227800,11676384022,0,61995776,0,61995776,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 103936882, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986220, 87986220, 87986220, 68852676, 103358206, 100432974, 149691288, 162860960],[3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3794498, 3329001, 3329001, 4413700, 4524036, 2565228, 2565228, 2565228, 2565228, 4524036, 4524036, 4524036, 4524036, 5837749, 3818959, 3942615, 2576086, 2356776]⟩,
⟨53272,106357917379,14750672421,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986220, 87986220, 67000355, 103358207, 100432974, 149332014, 162860960],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 4730079, 4524036, 2759647, 2759647, 2759647, 2759647, 4524036, 4524036, 4524036, 4524036, 6005876, 3818959, 3942615, 2582068, 2356776]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 103358207, 100432974, 150040170, 162860960],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3794498, 3065958, 3065958, 4138227, 4524036, 2408778, 2408778, 2408778, 2408778, 4524036, 4524036, 4524036, 4524036, 5683327, 3818959, 3942615, 2570276, 2356776]⟩,
⟨51784,107182871207,11970633882,0,61995776,0,61995776,[112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 103553878, 112196002, 112196002, 86782452, 94698049, 144693891, 144693891, 144693891, 144693891, 94698049, 94698049, 94698049, 94698049, 67771040, 105713113, 103868634, 149481495, 164051697],[3507334, 3507334, 3507334, 3507334, 3507334, 3507334, 3507334, 3810688, 3507334, 3507334, 4586494, 4185042, 2671253, 2671253, 2671253, 2671253, 4185042, 4185042, 4185042, 4185042, 5935924, 3732739, 3797383, 2579579, 2336947]⟩,
⟨46746,106260227800,9622799577,0,61995776,0,61995776,[127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 103936882, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986221, 75108275, 103358207, 100432974, 150904616, 162860960],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3794498, 3065958, 3065958, 3591787, 4524036, 2316635, 2316635, 2316635, 2316635, 4524036, 4524036, 4524036, 4524036, 5332163, 3818959, 3942615, 2555881, 2356776]⟩,
⟨49416,106260227800,11504899375,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 103936882, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986220, 87986220, 87986220, 69423985, 103358206, 100432974, 149802098, 162860960],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3794498, 3245455, 3245455, 4323309, 4524036, 2515537, 2515537, 2515537, 2515537, 4524036, 4524036, 4524036, 4524036, 5785893, 3818959, 3942615, 2574240, 2356776]⟩,
⟨48940,108579741748,11617194436,0,61995776,0,61995776,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 104632289, 101670998, 150303591, 164027453],[2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 3157060, 2898754, 2898754, 3958382, 4333301, 2290652, 2290652, 2290652, 2290652, 4333301, 4333301, 4333301, 4333301, 5575216, 3770319, 3890281, 2565889, 2337351]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 113693081, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 103947198, 101005296, 150161946, 163400214],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3455282, 2982514, 2982514, 4055087, 4435861, 2354170, 2354170, 2354170, 2354170, 4435861, 4435861, 4435861, 4435861, 5633348, 3794139, 3918422, 2568248, 2347796]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 104301572, 173737043, 173737043, 173737043, 173737043, 104301572, 104301572, 104301572, 104301572, 73331629, 110834353, 107697532, 150560020, 164944339],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 3785296, 3781818, 2190669, 2190669, 2190669, 2190669, 3781818, 3781818, 3781818, 3781818, 5469974, 3554678, 3663743, 2561619, 2322082]⟩,
⟨65075,130303139495,21495400113,0,61995776,0,61995776,[131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 121172708, 131285217, 131285217, 98231511, 97463269, 163783106, 163783106, 163783106, 163783106, 97463269, 97463269, 97463269, 97463269, 71425853, 106555560, 103539837, 150190378, 164638404],[2965701, 2965701, 2965701, 2965701, 2965701, 2965701, 2965701, 3235842, 2965701, 2965701, 4035675, 4068151, 2341420, 2341420, 2341420, 2341420, 4068151, 4068151, 4068151, 4068151, 5621680, 3703448, 3811281, 2567774, 2327177]⟩]
private theorem success : checkAll pk2_28_28_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_24_0 lg mn ≤ 107704410892780873 := by decide +kernel
theorem cert : Cert pk2_28_28_24_0 ![5000000000000,1490000000000,0,0] 107704410892780873 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_24_0 107704410892780873 ≤ 110234272891347474 := by decide +kernel
end pk2_28_28_24_0_v

namespace pk2_28_28_28_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190731361827,0,0,486717486],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112502033677,19868137274,0,192271513],
![0,0,0,0],
![0,0,0,415292751],
![536297891832,52844072686,2206750980,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620163221008,417898835205,0,543030663],
![3490506966796,0,63515075589,1389422245],
![41645122547958,0,0,0],
![0,907873212948,38376883110,0],
![16133335159506,0,23030818283,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127444579223,95402259794,28059037331,482593636]
  | some i => match i.val with
    | 1 => ![440467445062,118333496588,19475743876,406520032]
    | 3 => ![415725217396,118333496588,19475743876,432535029]
    | 4 => ![415725217396,118333496588,19475743876,432535029]
    | 5 => ![972853720069,91625507929,19445736938,821378134]
    | 7 => ![1154427880849,91625510929,19445736938,821378134]
    | 9 => ![917749114129,91625510929,19445736938,821378134]
    | 10 => ![1064830795629,93632014531,20172581761,773723908]
    | 12 => ![849604579223,93091863394,21517274513,715741908]
    | 13 => ![1231926709429,91625510929,19445736938,821378134]
    | 15 => ![995484981669,92047252403,19445736938,821378134]
    | 16 => ![853950872589,92921750093,19445736938,821378134]
    | 17 => ![1076556609769,93899995019,19445736938,821378134]
    | 18 => ![1044082979223,93194417273,22409574225,678022868]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118332716585,19474668164,135946600,2863339,100334165,3946792,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 103358206, 100432974, 148117535, 162860960],[5962434, 5962434, 5962434, 5962434, 5962434, 5962434, 5962434, 7243946, 5027952, 5027952, 6456399, 5296544, 2843728, 2843728, 2843728, 2843728, 5296544, 5296544, 5296544, 5296544, 6644448, 3818959, 3942615, 2602293, 2356776]⟩,
⟨66736,118332716585,19474668164,128310011,3036009,94698049,4185042,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,118332716585,19474668164,128310011,3036009,94698049,4185042,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,91515741889,17069163337,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 103358206, 100432974, 149149538, 162860960],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3379798, 3379798, 5055164, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6091269, 3818959, 3942615, 2585107, 2356776]⟩,
⟨49888,91515741889,14870749438,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 95114830, 131387400, 131387400, 87970896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 68887290, 103358207, 100432974, 149698001, 162860960],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4167424, 2963457, 2963457, 4524810, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5834607, 3818959, 3942615, 2575974, 2356776]⟩,
⟨53272,91515741889,17879594584,0,61995776,0,61995776,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 103358207, 100432974, 148983089, 162860960],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 5241120, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6173429, 3818959, 3942615, 2587879, 2356776]⟩,
⟨58946,93618997701,20171535405,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 80404006, 151029146, 151029146, 151029146, 151029146, 80404006, 80404006, 80404006, 80404006, 67491953, 104207997, 101258714, 149427364, 163638990],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 4775774, 4965844, 2553807, 2553807, 2553807, 2553807, 4965844, 4965844, 4965844, 4965844, 5961256, 3785071, 3907709, 2580481, 2343820]⟩,
⟨51784,93062006962,15121299506,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 85337962, 160188558, 160188558, 160188558, 160188558, 85337962, 85337962, 85337962, 85337962, 64140145, 105872608, 102876214, 148777251, 163468830],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 5488412, 4672404, 2401278, 2401278, 2401278, 2401278, 4672404, 4672404, 4672404, 4672404, 6282377, 3727194, 3839334, 2591307, 2346653]⟩,
⟨46746,91515741889,12801566796,0,61995776,0,61995776,[104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 100933046, 131387400, 131387400, 91751687, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70094208, 103358207, 100432974, 149932094, 162860960],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3921476, 2963457, 2963457, 4333854, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5727683, 3818959, 3942615, 2572076, 2356776]⟩,
⟨49416,92033255248,14569376463,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423393, 106423393, 106423393, 83182166, 118450550, 118450550, 80216818, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66412004, 103358207, 100432974, 149217898, 162860960],[3708044, 3708044, 3708044, 3708044, 3708043, 3708043, 3708043, 4800617, 3312058, 3312058, 4978792, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6059279, 3818959, 3942615, 2583969, 2356776]⟩,
⟨48940,92892030798,14880411143,0,61995776,0,61995776,[91292541, 91292541, 91292541, 91292541, 91292541, 91292541, 91292541, 72556492, 103319699, 103319699, 73312048, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64207837, 103358207, 100432974, 148790380, 162860960],[4357044, 4357044, 4357044, 4357044, 4357044, 4357044, 4357044, 5531677, 3820587, 3820587, 5471532, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6275428, 3818959, 3942615, 2591088, 2356776]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 103358207, 100432974, 149462783, 162860960],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3069394, 3069394, 4741752, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5944681, 3818959, 3942615, 2579891, 2356776]⟩,
⟨50132,93144553019,14523007391,0,61995776,0,61995776,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 82587679, 88547673, 166326034, 166326034, 166326034, 166326034, 88547673, 88547673, 88547673, 88547673, 67168839, 106955496, 103928454, 149364693, 163955026],[3527403, 3527403, 3527403, 3527403, 3527403, 3527403, 3527403, 4583627, 3166595, 3166595, 4835973, 4495678, 2299073, 2299073, 2299073, 2299073, 4495678, 4495678, 4495678, 4495678, 5990584, 3689543, 3794854, 2581524, 2338557]⟩,
⟨65075,95389975859,28057911122,0,61995776,0,61995776,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 86654507, 104941751, 189891391, 189891391, 189891391, 189891391, 104941751, 104941751, 104941751, 104941751, 68467067, 110668682, 110554867, 149616495, 164163430],[3253818, 3253818, 3253818, 3253818, 3253818, 3253818, 3253818, 4266307, 2937755, 2937755, 4594104, 3759559, 1995561, 1995561, 1995561, 1995561, 3759559, 3759559, 3759559, 3759559, 5872749, 3560438, 3564395, 2577331, 2335086]⟩]
private theorem success : checkAll pk2_28_28_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_28_0 lg mn ≤ 103289892340441898 := by decide +kernel
theorem cert : Cert pk2_28_28_28_0 ![5000000000000,1490000000000,0,0] 103289892340441898 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_28_0 103289892340441898 ≤ 105819754339008499 := by decide +kernel
end pk2_28_28_28_0_v

namespace pk2_28_8_0_0_v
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
![722160811492,72496742502,2949803717,26755096],
![0,0,4315387504,644801554],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219180465841,439065524698,71331045217,365510431],
![5632854796916,0,0,1388378108],
![43065895001329,0,0,0],
![0,863180481207,36043686050,0],
![17337171977006,0,23416686062,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2076747098902,133946494200,20811843696,419151210]
  | some i => match i.val with
    | 1 => ![440467522995,116669725222,19860538839,406651362]
    | 3 => ![440467522995,116669724230,19860538839,406651362]
    | 4 => ![440467522995,116669724230,19860538839,406651362]
    | 5 => ![1873480893742,115365606180,20007800750,456117151]
    | 7 => ![1889593583942,115365606180,20007800750,451874312]
    | 9 => ![1726134147416,115365606180,21848743200,497818893]
    | 10 => ![2050184499802,116196620658,20516101850,430387414]
    | 12 => ![1942524547416,117198945476,23666421024,438745207]
    | 13 => ![2457412467182,115365606180,20007800750,451874312]
    | 15 => ![1967954823822,115365606180,20007800750,451874312]
    | 16 => ![2279603347416,120083549085,22811522200,370318443]
    | 17 => ![2124119467482,117267489767,21255953150,399822451]
    | 18 => ![2448001424562,123416309324,28570160800,342267459]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 93510666, 85616475, 129599840, 129599840, 129599840, 129599840, 85616475, 85616475, 85616475, 85616475, 64411047, 119449474, 116068829, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨53888,115257251594,11802480993,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 119449474, 116277873, 161643121, 175626676],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3083075, 4041114, 2169379, 2169379, 2169379, 2169379, 4041114, 4041114, 4041114, 4041114, 5340814, 3284090, 3372890, 2377056, 2167846]⟩,
⟨49888,115257251594,9727195571,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 119449474, 116277873, 161691791, 175626676],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3061067, 4041114, 2156222, 2156222, 2156222, 2156222, 4041114, 4041114, 4041114, 4041114, 5323457, 3284090, 3372890, 2376246, 2167846]⟩,
⟨53272,115257251594,12874577904,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102844, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 119449474, 118449171, 161198045, 176758492],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3284337, 4041114, 2312210, 2312210, 2312210, 2312210, 4041114, 4041114, 4041114, 4041114, 5521168, 3284090, 3312097, 2384468, 2154176]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 135249522, 99931267, 187447242, 187447242, 187447242, 187447242, 99931267, 99931267, 99931267, 99931267, 77735084, 120281478, 116877285, 162176872, 176191455],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2878647, 3963823, 2025081, 2025081, 2025081, 2025081, 3963823, 3963823, 3963823, 3963823, 5150460, 3260795, 3356107, 2368168, 2161025]⟩,
⟨51784,117092965087,9759480826,0,61995776,0,61995776,[131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 129997308, 111264494, 180168006, 180168006, 180168006, 180168006, 111264494, 111264494, 111264494, 111264494, 76058452, 122030770, 120592659, 161851674, 177299468],[2964490, 2964490, 2964490, 2964490, 2964490, 2964490, 2964490, 2964490, 2964490, 2964490, 2993983, 3539722, 2112997, 2112997, 2112997, 2112997, 3539722, 3539722, 3539722, 3539722, 5266437, 3211818, 3252083, 2373583, 2147643]⟩,
⟨46746,115257251594,7683129082,0,61995776,0,61995776,[134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 155116238, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84077013, 119449474, 116277873, 163406945, 175626676],[2899162, 2899162, 2899162, 2899162, 2899162, 2899162, 2899162, 2899162, 2899162, 2899162, 2485746, 4041114, 2063403, 2063403, 2063403, 2063403, 4041114, 4041114, 4041114, 4041114, 4747397, 3284090, 3372890, 2347684, 2167846]⟩,
⟨49416,115257251594,9566948544,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 119449474, 116277873, 161928489, 175626676],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2966739, 4041114, 2092230, 2092230, 2092230, 2092230, 4041114, 4041114, 4041114, 4041114, 5239042, 3284090, 3372890, 2372304, 2167846]⟩,
⟨48940,120068617220,9227381767,0,61995776,0,61995776,[154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 146441770, 108189317, 202958985, 202958985, 202958985, 202958985, 108189317, 108189317, 108189317, 108189317, 81307916, 123067568, 119584523, 162869854, 178142165],[2502147, 2502147, 2502147, 2502147, 2502147, 2502147, 2502147, 2502147, 2502147, 2502147, 2632870, 3646644, 1837867, 1837867, 1837867, 1837867, 3646644, 3646644, 3646644, 3646644, 4912085, 3182789, 3280309, 2356628, 2137465]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 138856464, 102592601, 192446234, 192446234, 192446234, 192446234, 102592601, 102592601, 102592601, 102592601, 78886505, 121179355, 117749751, 162400200, 177013512],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2799440, 3851323, 1964704, 1964704, 1964704, 1964704, 3851323, 3851323, 3851323, 3851323, 5070813, 3235656, 3331679, 2364449, 2151096]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 128903846, 214344946, 214344946, 214344946, 214344946, 128903846, 128903846, 128903846, 128903846, 83930453, 130056207, 126375371, 163378518, 178563160],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2493391, 3019383, 1744106, 1744106, 1744106, 1744106, 3019383, 3019383, 3019383, 3019383, 4756113, 2992690, 3090176, 2348157, 2132380]⟩,
⟨65075,133945714197,20810717487,0,61995776,0,61995776,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 136545386, 100887403, 189243227, 189243227, 189243227, 189243227, 100887403, 100887403, 100887403, 100887403, 78148754, 120604058, 117190735, 162257107, 176486795],[2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2850190, 3923405, 2003389, 2003389, 2003389, 2003389, 3923405, 3923405, 3923405, 3923405, 5121845, 3251764, 3347331, 2366832, 2157458]⟩]
private theorem success : checkAll pk2_28_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_8_0_0 lg mn ≤ 118864280825054863 := by decide +kernel
theorem cert : Cert pk2_28_8_0_0 ![5000000000000,1490000000000,0,0] 118864280825054863 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_8_0_0 118864280825054863 ≤ 121394142823621464 := by decide +kernel
end pk2_28_8_0_0_v

namespace pk2_28_8_8_0_v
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
![148113896892,44518472250,0,177173157],
![0,3683721407,5070505915,587119960],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,324373356594,0,363054175],
![4903369256140,138440623381,76693796413,1209432946],
![44055923685857,0,0,0],
![0,862834277779,32427324544,0],
![17337171977006,0,23864981678,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2076747098903,133946494200,20811843696,423092301]
  | some i => match i.val with
    | 1 => ![440467522996,116800907393,19860538839,407106783]
    | 3 => ![440467522996,116800907393,19860538839,407106783]
    | 4 => ![440467522996,116800907393,19860538839,407106783]
    | 5 => ![1873480893743,116257459088,20454765950,457094466]
    | 7 => ![1889593583943,116257459088,20454765950,452549282]
    | 9 => ![1726134147417,116257459088,21026435150,506083738]
    | 10 => ![2050184499803,116287755380,20516101850,436517477]
    | 12 => ![1894394147417,119206986256,23823964485,451194626]
    | 13 => ![2456877805283,116257459088,20454765950,439615231]
    | 15 => ![1967954823823,116257459088,20454765950,439615231]
    | 16 => ![2291505389843,120319109084,22930625198,368335095]
    | 17 => ![2124119467483,117357916928,21255953150,399787450]
    | 18 => ![2448001424563,123501489344,28242375934,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 119804756, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3274143, 2411203, 2170225]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772199, 80772199, 80772199, 80772198, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 107343770, 119804756, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3274143, 2411203, 2170225]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 107343770, 119804756, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3274143, 2411203, 2170225]⟩,
⟨53888,116149548592,11604538870,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816083, 91816083, 91816083, 70925659, 115644612, 119936290, 161643121, 176123304],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 4019085, 4330601, 2847090, 2847090, 2847090, 2847090, 4330601, 4330601, 4330601, 4330601, 5661497, 3390620, 3270460, 2377056, 2161848]⟩,
⟨49888,116149548592,9533881088,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 115841633, 119936290, 161691791, 176123304],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3985857, 4330601, 2823167, 2823167, 2823167, 2823167, 4330601, 4330601, 4330601, 4330601, 5641522, 3385104, 3270460, 2376246, 2161848]⟩,
⟨53272,116149548592,12686470180,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 113842911, 119936290, 161198045, 176758492],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 4349817, 4330601, 3080416, 3080416, 3080416, 3080416, 4330601, 4330601, 4330601, 4330601, 5857872, 3450073, 3270460, 2384468, 2154176]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619601, 138619601, 138619600, 138619600, 138619601, 138619600, 138619601, 138619601, 107244501, 92036715, 148634063, 148634063, 148634063, 148634063, 92036715, 92036715, 92036715, 92036715, 73677538, 117805279, 119978938, 162176872, 176191455],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 3679494, 4319458, 2593691, 2593691, 2593691, 2593691, 4319458, 4319458, 4319458, 4319458, 5442438, 3330125, 3269266, 2368168, 2161025]⟩,
⟨51784,119102949890,9311010399,0,61995776,0,61995776,[128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 99644229, 103936882, 138100568, 138100568, 138100568, 138100568, 103936882, 103936882, 103936882, 103936882, 71251350, 115900332, 124089227, 161706291, 177179142],[3042278, 3042278, 3042278, 3042278, 3042278, 3042278, 3042278, 3042278, 3042278, 3042278, 3975957, 3794498, 2816039, 2816039, 2816039, 2816039, 3794498, 3794498, 3794498, 3794498, 5635571, 3383460, 3154184, 2376004, 2149096]⟩,
⟨46746,116149548592,7490758560,0,61995776,0,61995776,[138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 127085146, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80011144, 119936290, 119936290, 163405330, 176123304],[2813742, 2813742, 2813742, 2813742, 2813742, 2813742, 2813742, 2813742, 2813742, 2813742, 3070304, 4330601, 2206028, 2206028, 2206028, 2206028, 4330601, 4330601, 4330601, 4330601, 4993019, 3270460, 3270460, 2347711, 2161848]⟩,
⟨49416,116149548592,9374748573,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 116799806, 119936290, 161928489, 176123304],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 3824256, 4330601, 2706820, 2706820, 2706820, 2706820, 4330601, 4330601, 4330601, 4330601, 5544378, 3358276, 3270460, 2372304, 2161848]⟩,
⟨48940,120304253734,9178366776,0,61995776,0,61995776,[154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 119017404, 100723194, 164950557, 164950557, 164950557, 164950557, 100723194, 100723194, 100723194, 100723194, 77435728, 120756062, 123460902, 162905806, 178171920],[2488746, 2488746, 2488746, 2488746, 2488746, 2488746, 2488746, 2488746, 2488746, 2488746, 3296187, 3930347, 2321979, 2321979, 2321979, 2321979, 3930347, 3930347, 3930347, 3930347, 5171167, 3247508, 3171776, 2356029, 2137105]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618593, 143618593, 143618592, 143618592, 143618593, 143618592, 143618592, 143618592, 143618592, 143618592, 110851443, 94698049, 153633055, 153633055, 153633055, 153633055, 94698049, 94698049, 94698049, 94698049, 74828959, 118709330, 121485677, 162400200, 177013512],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 3554084, 4185042, 2510445, 2510445, 2510445, 2510445, 4185042, 4185042, 4185042, 4185042, 5351484, 3304813, 3227080, 2364449, 2151096]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 114586374, 175531767, 175531767, 175531767, 175531767, 114586374, 114586374, 114586374, 114586374, 79872907, 122669638, 129724759, 163378518, 178563160],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 3082428, 3424223, 2168993, 2168993, 2168993, 2168993, 3424223, 3424223, 3424223, 3424223, 5002581, 3193931, 2999968, 2348157, 2132380]⟩,
⟨65075,133945714197,20810717487,0,61995776,0,61995776,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 108540365, 92992851, 150430048, 150430048, 150430048, 150430048, 92992851, 92992851, 92992851, 92992851, 74091208, 118130077, 120926662, 162257107, 176486795],[2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 3634438, 4271166, 2563783, 2563783, 2563783, 2563783, 4271166, 4271166, 4271166, 4271166, 5409509, 3321031, 3242731, 2366832, 2157458]⟩]
private theorem success : checkAll pk2_28_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_8_8_0 lg mn ≤ 116508184428366339 := by decide +kernel
theorem cert : Cert pk2_28_8_8_0 ![5000000000000,1490000000000,0,0] 116508184428366339 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_8_8_0 116508184428366339 ≤ 119038046426932940 := by decide +kernel
end pk2_28_8_8_0_v

namespace pk2_29_0_0_0_v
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
![1270118630860,23546160111,5413014071,609871852],
![0,68363824585,3546370454,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941657,243339679880,0,371367391],
![6100235842148,183106303164,76038346880,1106027315],
![42432093660913,0,0,159019405],
![0,641655874324,29835621541,0],
![17337171977006,216013199201,23238842859,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935069971902,114529293314,19814944095,450094490]
  | some i => match i.val with
    | 1 => ![440467522995,117018697116,19844951584,406651362]
    | 3 => ![440467522995,117018697116,19844951584,406651362]
    | 4 => ![440467522995,117018697116,19844951584,406651362]
    | 5 => ![1873480893742,114076184152,19814944095,456117151]
    | 7 => ![1889593583942,114076184152,19814944095,451602855]
    | 9 => ![1726134147416,114076187152,21729644361,497796253]
    | 10 => ![2050184499802,116196620658,20516102595,424811502]
    | 12 => ![1986492947416,115356301958,23134681993,429083471]
    | 13 => ![2457642884942,114076184152,19814944095,450094490]
    | 15 => ![1967954823822,115005595246,19814944095,450094490]
    | 16 => ![2244298947416,119384842954,23058875881,376201443]
    | 17 => ![2124119467482,117267490306,21255952995,399750941]
    | 18 => ![2448001424562,123497054622,28570161017,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,116696752892,19843875872,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199363, 123599381, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,116696752892,19843875872,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨53888,113974958739,12086937594,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 127199362, 123599381, 161643121, 175429710],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 2514971, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5161538, 3067106, 3167899, 2377056, 2170225]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 127199362, 123599381, 161691791, 175429710],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 2501881, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5144180, 3067106, 3167899, 2376246, 2170225]⟩,
⟨53272,113974958739,13144901788,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 127199363, 125857657, 161198045, 176758492],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 2638775, 3749341, 1842234, 1842234, 1842234, 1842234, 3749341, 3749341, 3749341, 3749341, 5320267, 3067106, 3104671, 2384468, 2154176]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619600, 138619601, 161981780, 106025487, 199155982, 199155982, 199155982, 199155982, 106025487, 106025487, 106025487, 106025487, 80326816, 128050282, 124426218, 162176872, 176208775],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2371417, 3721878, 1883666, 1883666, 1883666, 1883666, 3721878, 3721878, 3721878, 3721878, 4971183, 3043281, 3144749, 2368168, 2160816]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115445983, 216851237, 216851237, 216851237, 202924354, 115445983, 115445983, 115445983, 115445983, 79334919, 129001832, 127514541, 161984485, 177409389],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2423160, 3396181, 1723467, 1723467, 1723467, 1838152, 3396181, 3396181, 3396181, 3396181, 5039795, 3016639, 3058281, 2371372, 2146315]⟩,
⟨46746,114027927428,7948159370,0,61995776,0,61995776,[128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 170456466, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 86672336, 127199362, 123599381, 163407641, 175429710],[3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 2230291, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 4593043, 3067106, 3167899, 2347672, 2170225]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059793, 133059792, 133059792, 133059793, 133059793, 133059793, 133059792, 133059792, 133059792, 133059792, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 127199362, 123599381, 161928489, 175429710],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2438220, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5059765, 3067106, 3167899, 2372304, 2170225]⟩,
⟨48940,119369678909,9372768636,0,61995776,0,61995776,[151744315, 151744315, 151744315, 151744315, 151744315, 151744315, 151744315, 151744315, 151744315, 151744315, 171451705, 115173299, 216339034, 216339034, 216339034, 216339034, 115173299, 115173299, 115173299, 115173299, 83349841, 131136559, 127425147, 162763214, 178053904],[2541897, 2541897, 2541897, 2541897, 2541897, 2541897, 2541897, 2541897, 2541897, 2541897, 2218270, 3403816, 1727685, 1727685, 1727685, 1727685, 3403816, 3403816, 3403816, 3403816, 4790644, 2968966, 3060784, 2358404, 2138531]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 165588722, 108686821, 204154974, 204154974, 204154974, 204154974, 108686821, 108686821, 108686821, 108686821, 81478237, 128948160, 125298683, 162400200, 177030831],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2311351, 3629346, 1828018, 1828018, 1828018, 1828018, 3629346, 3629346, 3629346, 3629346, 4901956, 3018142, 3120322, 2364449, 2150887]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134998067, 251394156, 251394156, 250671240, 250671240, 134998067, 134998067, 134998067, 134998067, 86522185, 135816729, 133924304, 163378518, 178563160],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2098246, 2884169, 1441261, 1441261, 1444965, 1444965, 2884169, 2884169, 2884169, 2884169, 4601973, 2866191, 2907748, 2348157, 2132380]⟩,
⟨57995,114511539438,19353456226,0,61995776,0,61995776,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 156365898, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 78534092, 127199362, 123599381, 161829157, 175429710],[2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2464936, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5095191, 3067106, 3167899, 2373958, 2170225]⟩]
private theorem success : checkAll pk2_29_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_0_0_0 lg mn ≤ 117660152147617157 := by decide +kernel
theorem cert : Cert pk2_29_0_0_0 ![5000000000000,1490000000000,0,0] 117660152147617157 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_0_0_0 117660152147617157 ≤ 120107024333135968 := by decide +kernel
end pk2_29_0_0_0_v

namespace pk2_29_12_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487318132587,0,0,378820374],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68121618],
![0,735414726,0,0],
![0,0,0,0],
![0,0,0,0],
![960615374436,25421251763,7376319269,0],
![0,55239280729,0,638102420],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272304145073,439163343779,72218477580,330791090],
![5632854796916,0,0,1213166400],
![0,0,0,159019405],
![43065895001329,646652115067,35436038645,0],
![17337171977006,216528366140,24024333467,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1496253787906,117139475511,18858678634,476695663]
  | some i => match i.val with
    | 1 => ![440467563419,121053098501,18861978427,406673145]
    | 3 => ![415724972653,121053098501,18861978427,431240375]
    | 4 => ![415724972653,121053098501,18861978427,431240375]
    | 5 => ![1429347224026,106368582383,18831970939,499665892]
    | 7 => ![1448792033126,106368582383,18831970939,492964424]
    | 9 => ![1329850782686,106579585036,18831970939,539799755]
    | 10 => ![1564293239106,106368582383,18831970939,463187290]
    | 12 => ![1392663905240,106734220071,21583936837,513508591]
    | 13 => ![1850476731866,106368582383,18831970939,463187290]
    | 15 => ![1485477122786,106368582383,18831970939,480328027]
    | 16 => ![1651501064306,108145368456,19881814639,429016279]
    | 17 => ![1604608401666,107020272982,19317299539,442387779]
    | 18 => ![1736394780106,109990949783,24991997957,406574003]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 119449474, 116068829, 159667295, 175429710],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 4314944, 4731234, 2510938, 2510938, 2510938, 2510938, 4731234, 4731234, 4731234, 4731234, 6215008, 3284090, 3378743, 2409959, 2170225]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 119449474, 116068829, 159592557, 175429710],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 119449474, 116068829, 159592557, 175429710],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨53888,106260227800,13798329907,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 116594897, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 72607400, 119449474, 116068829, 161182312, 175429710],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3677275, 3373284, 3373284, 3364014, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5527625, 3284090, 3378743, 2384730, 2170225]⟩,
⟨49888,106260227800,11676384022,0,61995776,0,61995776,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 117543516, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72910222, 119449474, 116068829, 161241047, 175429710],[3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3626518, 3329001, 3329001, 3337454, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5503519, 3284090, 3378743, 2383752, 2170225]⟩,
⟨53272,106260227800,14771266645,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 111740941, 94272982, 177080332, 177080332, 170456466, 177080332, 94272982, 94272982, 94272982, 94272982, 71057901, 119449474, 116068829, 160881773, 175429710],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 3523156, 4206511, 2150289, 2150289, 2230291, 2150289, 4206511, 4206511, 4206511, 4206511, 5650970, 3284090, 3378743, 2389735, 2170225]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109870896, 127240336, 127240336, 123178265, 94272982, 177080332, 177080332, 170456466, 177080332, 94272982, 94272982, 94272982, 94272982, 74708968, 119449474, 116068829, 161589930, 175429710],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3588176, 3065958, 3065958, 3179690, 4206511, 2150289, 2150289, 2230291, 2150289, 4206511, 4206511, 4206511, 4206511, 5360333, 3284090, 3378743, 2377942, 2170225]⟩,
⟨51784,106626381464,12094798598,0,61995776,0,61995776,[113279908, 113279908, 113279908, 113279908, 113279908, 113279908, 113279908, 104554293, 113279908, 113279908, 114805277, 103936882, 191416834, 191416834, 191416834, 191416834, 103936882, 103936882, 103936882, 103936882, 72036111, 119964343, 119314447, 161071506, 176653762],[3469648, 3469648, 3469648, 3469648, 3469648, 3469648, 3469648, 3773031, 3469648, 3469648, 3416612, 3794498, 1977137, 1977137, 1977137, 1977137, 3794498, 3794498, 3794498, 3794498, 5573101, 3269674, 3287871, 2386575, 2155441]⟩,
⟨46746,106260227800,9622799577,0,61995776,0,61995776,[127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 109870896, 127240337, 127240337, 137139796, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 79165821, 119449474, 116068829, 162454376, 175429710],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3588176, 3065958, 3065958, 2837137, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5051492, 3284090, 3378743, 2363547, 2170225]⟩,
⟨49416,106260227800,11504899375,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109870896, 120829392, 120829392, 119333200, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73481531, 119449474, 116068829, 161351858, 175429710],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3588176, 3245455, 3245455, 3287345, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5458041, 3284090, 3378743, 2381906, 2170225]⟩,
⟨48940,108128397050,11711079106,0,61995776,0,61995776,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 127432728, 98049399, 184173871, 184173871, 184173871, 184173871, 98049399, 98049399, 98049399, 98049399, 76067094, 120723557, 117306852, 161853350, 176596203],[2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 3157060, 2898754, 2898754, 3060572, 4043374, 2064615, 2064615, 2064615, 2064615, 4043374, 4043374, 4043374, 4043374, 5265839, 3248418, 3344080, 2373555, 2156137]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519585, 130519585, 130519585, 130519585, 130519584, 130519585, 117211411, 130519585, 130519585, 125145046, 96018769, 180359580, 180359580, 180359580, 180359580, 96018769, 96018769, 96018769, 96018769, 75336811, 120038466, 116641151, 161711706, 175968964],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3346752, 2982514, 2982514, 3124623, 4129213, 2110683, 2110683, 2110683, 2110683, 4129213, 4129213, 4129213, 4129213, 5316354, 3267599, 3362718, 2375914, 2163712]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 131574278, 116432497, 218704285, 218704285, 218704285, 218704285, 116432497, 116432497, 116432497, 116432497, 77389175, 124549753, 123333387, 162109780, 177513089],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 2959353, 3368560, 1708207, 1708207, 1708207, 1708207, 3368560, 3368560, 3368560, 3368560, 5174387, 3141290, 3175347, 2369285, 2145063]⟩,
⟨57995,117138695508,18857591365,0,61995776,0,61995776,[121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 112331328, 121705977, 121705977, 119858946, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73649362, 119449474, 116068829, 161384410, 175429710],[3220912, 3220912, 3220912, 3220912, 3220912, 3220912, 3220912, 3502629, 3220912, 3220912, 3272625, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5444681, 3284090, 3378743, 2381364, 2170225]⟩]
private theorem success : checkAll pk2_29_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_0_0 lg mn ≤ 110776128134001571 := by decide +kernel
theorem cert : Cert pk2_29_12_0_0 ![5000000000000,1490000000000,0,0] 110776128134001571 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_0_0 110776128134001571 ≤ 113223000319520382 := by decide +kernel
end pk2_29_12_0_0_v

namespace pk2_29_12_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165988811485,0,0,511247368],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112502033677,17882762466,0,192271513],
![0,0,0,0],
![0,0,0,0],
![1082115442592,78989814551,5802224501,0],
![0,0,0,559645905],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2334888814000,437205459871,75026560584,1418165283],
![5632854796916,0,0,0],
![43065895001329,0,0,128177894],
![0,647528195570,34640179043,0],
![17337171977006,215652285638,24820193069,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1037840585366,116014277411,19071055130,526421077]
  | some i => match i.val with
    | 1 => ![440467522995,126520914872,17627990191,408005147]
    | 3 => ![440467522995,126520914872,17627990191,408005147]
    | 4 => ![440467522995,126520914872,17627990191,408005147]
    | 5 => ![972853507366,92849836492,17597982703,566917317]
    | 7 => ![1067768740426,93793315566,18692264873,536269749]
    | 9 => ![917748901426,93061442242,17622225469,598022363]
    | 10 => ![1064830734480,96201252762,19601279016,511573445]
    | 12 => ![849604334480,95077238202,21077904873,648316611]
    | 13 => ![1234135991166,92849839492,17597982703,566917317]
    | 15 => ![995484768966,92849839492,17597982703,566917317]
    | 16 => ![941619651666,92880151182,17597982703,582056863]
    | 17 => ![1076556728126,93899995019,17597982703,566917317]
    | 18 => ![1044082734480,93252380934,21180985515,522935227]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126520134869,17626914479,135946600,2863339,100334165,3946792,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449475, 116068829, 159592557, 175429710],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502177, 5210922, 5210922, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,126520134869,17626914479,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,126520134869,17626914479,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨53888,92741481908,16797252098,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 105740591, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70117104, 119449474, 116068829, 160699297, 175429710],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3379798, 3379798, 3731784, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5725860, 3284090, 3378743, 2392773, 2170225]⟩,
⟨49888,93686185048,14400526970,0,61995776,0,61995776,[114150983, 114150983, 114150983, 114150983, 114150983, 114150983, 114150983, 88608884, 126178141, 126178141, 110371050, 88109375, 165502744, 165502744, 165502744, 165502744, 88109375, 88109375, 88109375, 88109375, 71595257, 120777873, 117359631, 160985998, 176582991],[3439361, 3439361, 3439361, 3439361, 3439361, 3439361, 3439361, 4492587, 3095698, 3095698, 3570786, 4517815, 2312783, 2312783, 2312783, 2312783, 4517815, 4517815, 4517815, 4517815, 5608195, 3246897, 3342602, 2387999, 2156296]⟩,
⟨53272,92741481908,17621192767,0,61995776,0,61995776,[98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 103052297, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 69258936, 119449474, 116068829, 160532848, 175429710],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 3831891, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5800874, 3284090, 3378743, 2395545, 2170225]⟩,
⟨58946,96200472759,19600232660,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 110227711, 91282318, 171462732, 171462732, 171462732, 171462732, 91282318, 91282318, 91282318, 91282318, 71549499, 121848356, 118399818, 160977123, 176575646],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 3575770, 4357560, 2218137, 2218137, 2218137, 2218137, 4357560, 4357560, 4357560, 4357560, 5611837, 3216925, 3313479, 2388147, 2156385]⟩,
⟨51784,95047381770,14678320093,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 99727843, 91308796, 181621935, 181621935, 181621935, 181621935, 91308796, 91308796, 91308796, 91308796, 68197691, 122422599, 120172886, 160327010, 176037580],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 3972422, 4356223, 2095437, 2095437, 2095437, 2095437, 4356223, 4356223, 4356223, 4356223, 5897199, 3200847, 3263836, 2398973, 2162883]⟩,
⟨46746,92741481908,12537309214,0,61995776,0,61995776,[109734414, 109734414, 109734414, 109734414, 109734414, 109734414, 109734414, 101098907, 118902578, 118902578, 118487311, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 74186160, 119449475, 116068829, 161488527, 175429710],[3592922, 3592922, 3592922, 3592922, 3592922, 3592922, 3592922, 3914465, 3299402, 3299402, 3311029, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5401950, 3284090, 3378743, 2379631, 2170225]⟩,
⟨49416,92741481908,14416825078,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 118450550, 118450550, 106844663, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70469550, 119449475, 116068829, 160767657, 175429710],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 4800617, 3312058, 3312058, 3693396, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5697804, 3284090, 3378743, 2391635, 2170225]⟩,
⟨48940,92741481908,14911726971,0,61995776,0,61995776,[100664875, 100664875, 100664875, 100664875, 100664875, 100664875, 100664875, 79138234, 112692032, 112692032, 104216837, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69630685, 119449474, 116068829, 160604952, 175429710],[3932812, 3932812, 3932812, 3932812, 3932812, 3932812, 3932812, 5053401, 3490088, 3490088, 3784764, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5767132, 3284090, 3378743, 2394344, 2170225]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 118902578, 118902578, 110799770, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 71732114, 119449474, 116068829, 161012543, 175429710],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3299402, 3299402, 3555880, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5597300, 3284090, 3378743, 2387557, 2170225]⟩,
⟨50132,93144553019,14523007391,0,61995776,0,61995776,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 109215523, 97061825, 182318834, 182318834, 182318834, 182318834, 97061825, 97061825, 97061825, 97061825, 71226385, 120016255, 120016255, 160914452, 176523776],[3527403, 3527403, 3527403, 3527403, 3527403, 3527403, 3527403, 4583627, 3166595, 3166595, 3610963, 4085120, 2087020, 2087020, 2087020, 2087020, 4085120, 4085120, 4085120, 4085120, 5637558, 3268221, 3268221, 2389190, 2157011]⟩,
⟨57995,116013497408,19069967861,0,61995776,0,61995776,[110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 86362010, 122978615, 122978615, 108910987, 89374715, 167879532, 167879532, 167879532, 167879532, 89374715, 89374715, 89374715, 89374715, 71129170, 121204772, 117774448, 160895597, 176508170],[3550606, 3550606, 3550606, 3550606, 3550606, 3550606, 3550606, 4611500, 3185280, 3185280, 3621552, 4453907, 2273203, 2273203, 2273203, 2273203, 4453907, 4453907, 4453907, 4453907, 5645297, 3234944, 3330988, 2389504, 2157200]⟩]
private theorem success : checkAll pk2_29_12_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_4_0 lg mn ≤ 105860599810270022 := by decide +kernel
theorem cert : Cert pk2_29_12_4_0 ![5000000000000,1490000000000,0,0] 105860599810270022 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_4_0 105860599810270022 ≤ 108307471995788833 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487318132587,0,0,378820374],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,690724517,0,68121618],
![0,0,0,0],
![0,0,0,0],
![399529043004,56874316879,0,723316423],
![0,0,5628599433,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2572847332752,462183434108,76256319437,1553669036],
![4903369256141,0,0,0],
![44055923685857,0,0,0],
![0,647462930559,57170250091,0],
![17337171977006,216528366140,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1496253787906,117139475511,18858678634,476695663]
  | some i => match i.val with
    | 1 => ![440467563419,121053098501,18861978427,406673145]
    | 3 => ![415724972653,121053098501,18861978427,431240375]
    | 4 => ![415724972653,121053098501,18861978427,431240375]
    | 5 => ![1429347224026,106369649880,18831970939,499581235]
    | 7 => ![1448792033126,106369649880,18831970939,492769227]
    | 9 => ![1329850782686,106579585037,18831970939,539799755]
    | 10 => ![1564293239106,106369649880,18831970939,466874947]
    | 12 => ![1379338305240,107291055730,20697475393,519086119]
    | 13 => ![1850476731866,106369649880,18831970939,466874947]
    | 15 => ![1485477122786,106369649880,18831970939,480328027]
    | 16 => ![1651501064306,108190058665,19881814639,429134179]
    | 17 => ![1604608401666,107102928388,19317299539,442362675]
    | 18 => ![1736394780106,109992014280,23367254787,406574003]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 107646313, 118769445, 159667295, 175429710],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 6219425, 5103176, 3654464, 3654464, 3654464, 3654464, 5103176, 5103176, 5103176, 5103176, 6644448, 3665523, 3303130, 2409959, 2170225]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 107343770, 118769445, 159592557, 175429710],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3676043, 3303130, 2411203, 2170225]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 107343770, 118769445, 159592557, 175429710],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3676043, 3303130, 2411203, 2170225]⟩,
⟨53888,106260227800,13798329907,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986221, 87986220, 87986220, 87986220, 68549854, 113779224, 118309343, 161182312, 175429710],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3677275, 3373284, 3373284, 4461612, 4524036, 2591566, 2591566, 2591566, 2591566, 4524036, 4524036, 4524036, 4524036, 5865235, 3452287, 3316012, 2384730, 2170225]⟩,
⟨49888,106260227800,11676384022,0,61995776,0,61995776,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986221, 87986221, 87986221, 68852676, 114016988, 118309343, 161241047, 175429710],[3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3626518, 3329001, 3329001, 4413700, 4524036, 2565228, 2565228, 2565228, 2565228, 4524036, 4524036, 4524036, 4524036, 5837749, 3444020, 3316012, 2383752, 2170225]⟩,
⟨53272,106260227800,14771266645,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986220, 87986220, 67000355, 112562619, 118309343, 160881773, 175429710],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 4730079, 4524036, 2759647, 2759647, 2759647, 2759647, 4524036, 4524036, 4524036, 4524036, 6005876, 3494587, 3316012, 2389735, 2170225]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 115429292, 118309343, 161589930, 175429710],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3608605, 3065958, 3065958, 4138227, 4524036, 2408778, 2408778, 2408778, 2408778, 4524036, 4524036, 4524036, 4524036, 5683327, 3396649, 3316012, 2377942, 2170225]⟩,
⟨51784,107182871207,11970633882,0,61995776,0,61995776,[112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 103553878, 112196002, 112196002, 86782452, 94698049, 144693891, 144693891, 144693891, 144693891, 94698049, 94698049, 94698049, 94698049, 67771040, 113167730, 119606722, 161031255, 176620448],[3507334, 3507334, 3507334, 3507334, 3507334, 3507334, 3507334, 3810688, 3507334, 3507334, 4586494, 4185042, 2671253, 2671253, 2671253, 2671253, 4185042, 4185042, 4185042, 4185042, 5935924, 3473548, 3279687, 2387245, 2155844]⟩,
⟨46746,106260227800,9622799577,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986221, 87986220, 87986221, 75108275, 118309343, 118309343, 162454376, 175429710],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3608605, 3065958, 3065958, 3591787, 4524036, 2316635, 2316635, 2316635, 2316635, 4524036, 4524036, 4524036, 4524036, 5332163, 3316012, 3316012, 2363547, 2170225]⟩,
⟨49416,106260227800,11504899375,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109283336, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986221, 87986221, 87986221, 69423985, 114465557, 118309343, 161351858, 175429710],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3608605, 3245455, 3245455, 4323309, 4524036, 2515537, 2515537, 2515537, 2515537, 4524036, 4524036, 4524036, 4524036, 5785893, 3428424, 3316012, 2381906, 2170225]⟩,
⟨48940,108173087259,11701783050,0,61995776,0,61995776,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 116495639, 120007468, 161853350, 176596203],[2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 3157060, 2898754, 2898754, 3958382, 4333301, 2290652, 2290652, 2290652, 2290652, 4333301, 4333301, 4333301, 4333301, 5575216, 3366793, 3268467, 2373555, 2156137]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 116942536, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 115922250, 119341766, 161711706, 175968964],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3354280, 2982514, 2982514, 4055087, 4435861, 2354170, 2354170, 2354170, 2354170, 4435861, 4435861, 4435861, 4435861, 5633348, 3382847, 3287106, 2375914, 2163712]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 104301572, 173737043, 173737043, 173737043, 173737043, 104301572, 104301572, 104301572, 104301572, 73331629, 117533685, 123409621, 162109780, 177513089],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 3785296, 3781818, 2190669, 2190669, 2190669, 2190669, 3781818, 3781818, 3781818, 3781818, 5469974, 3337729, 3173212, 2369285, 2145063]⟩,
⟨57995,117138695508,18857591365,0,61995776,0,61995776,[121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 112331328, 121705977, 121705977, 92486210, 87986220, 154203866, 154203866, 154203866, 154203866, 87986220, 87986220, 87986220, 87986220, 69591816, 114597331, 118769445, 161384410, 175429710],[3220912, 3220912, 3220912, 3220912, 3220912, 3220912, 3220912, 3502629, 3220912, 3220912, 4296755, 4524036, 2500939, 2500939, 2500939, 2500939, 4524036, 4524036, 4524036, 4524036, 5770660, 3423842, 3303130, 2381364, 2170225]⟩]
private theorem success : checkAll pk2_29_12_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_8_0 lg mn ≤ 108457461739573396 := by decide +kernel
theorem cert : Cert pk2_29_12_8_0 ![5000000000000,1490000000000,0,0] 108457461739573396 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_8_0 108457461739573396 ≤ 110904333925092207 := by decide +kernel
end pk2_29_12_8_0_v

namespace pk2_29_13_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165988811485,0,0,511247368],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,192271513],
![112502033677,15408121839,0,0],
![0,0,0,5237083],
![0,0,0,0],
![536297891832,38926849916,4576190849,0],
![0,16005840221,0,726868499],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620163221008,297921307598,76802852853,223589942],
![4903369256141,161606062240,0,1211263547],
![806293350458,683980173,0,0],
![43249630335399,649528614697,34613159121,0],
![17337171977006,216032083448,24818640558,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960284814465,102964517903,17100209986,569573063]
  | some i => match i.val with
    | 1 => ![440467522994,128832512484,17106304006,408005147]
    | 3 => ![440467522994,128832512484,17106304006,408005147]
    | 4 => ![440467522994,128832512484,17106304006,408005147]
    | 5 => ![972853507365,94168546696,17076296519,561241107]
    | 7 => ![1058282547185,94850048001,18092905019,514244743]
    | 9 => ![917748901425,95243934484,17100539285,598022363]
    | 10 => ![1064830734479,99418893596,18889187285,510642423]
    | 12 => ![849604334479,98768897182,20530245376,648316611]
    | 13 => ![1234759708205,93999573190,17076296519,505146816]
    | 15 => ![995484768965,93998567831,17076296519,548791199]
    | 16 => ![966371683625,94217735256,17076296519,565501879]
    | 17 => ![1076556728125,93998567831,17101068729,505147208]
    | 18 => ![1020028334479,94196328141,21098771559,535289307]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 116102523, 159592557, 175429710],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3676043, 3377799, 2411203, 2170225]⟩,
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 116102523, 159592557, 175429710],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3676043, 3377799, 2411203, 2170225]⟩,
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 116102523, 159592557, 175429710],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3676043, 3377799, 2411203, 2170225]⟩,
⟨53888,93887139874,16543105809,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 111823942, 116102523, 160699297, 175429710],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3398094, 3398094, 5055164, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6091269, 3520271, 3377799, 2392773, 2170225]⟩,
⟨49888,94739700137,14172284887,0,61995776,0,61995776,[113136829, 113136829, 113136829, 113136829, 113136829, 113136829, 113136829, 87896692, 122246649, 122246649, 83280409, 81542068, 153166858, 153166858, 153166858, 153166858, 81542068, 81542068, 81542068, 81542068, 67389975, 112868533, 117301354, 160957344, 176559275],[3474622, 3474622, 3474622, 3474622, 3474622, 3474622, 3474622, 4528557, 3205774, 3205774, 4794774, 4898159, 2518208, 2518208, 2518208, 2518208, 4898159, 4898159, 4898159, 4898159, 5970512, 3483951, 3344234, 2388476, 2156583]⟩,
⟨53272,95216122534,17099506583,0,61995776,0,61995776,[98112947, 98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 111150142, 116102523, 160532848, 175429710],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 5241120, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6173429, 3543698, 3377799, 2395545, 2170225]⟩,
⟨58946,99418113593,18888140929,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 84310644, 158367291, 158367291, 158367291, 158367291, 84310644, 84310644, 84310644, 84310644, 67491953, 112948602, 118208977, 160977123, 176575646],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 4775774, 4733502, 2431607, 2431607, 2431607, 2431607, 4733502, 4733502, 4733502, 4733502, 5961256, 3481167, 3318822, 2388147, 2156385]⟩,
⟨51784,97522022397,14126175052,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 88526750, 160188558, 160188558, 160188558, 160188558, 88526750, 88526750, 88526750, 88526750, 64140145, 110316895, 120175951, 160327010, 176037580],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 5488412, 4496735, 2401278, 2401278, 2401278, 2401278, 4496735, 4496735, 4496735, 4496735, 6282377, 3572669, 3263750, 2398973, 2162883]⟩,
⟨46746,93887139874,12290316541,0,61995776,0,61995776,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 91889896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70138328, 115026431, 116102523, 161490411, 175429710],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3912485, 3398094, 3398094, 4326873, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5724171, 3408922, 3377799, 2379599, 2170225]⟩,
⟨49416,93887139874,14170051382,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 80216818, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66412004, 112100668, 116102523, 160767657, 175429710],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 4800617, 3398094, 3398094, 4978792, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6059279, 3510649, 3377799, 2391635, 2170225]⟩,
⟨48940,93898177097,14671121628,0,61995776,0,61995776,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 78796525, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65958612, 111744683, 116102523, 160679718, 175429710],[3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 4930607, 3399200, 3399200, 5077037, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6100431, 3523026, 3377799, 2393099, 2170225]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 113091984, 116102523, 161012543, 175429710],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3398094, 3398094, 4741752, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5944681, 3476182, 3377799, 2387557, 2170225]⟩,
⟨50132,94085138959,14317857687,0,61995776,0,61995776,[109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 85024750, 121074371, 121074371, 81414166, 92355918, 170456466, 173479360, 173479360, 173479360, 92355918, 92355918, 92355918, 92355918, 66794225, 112400774, 116380940, 160841793, 176463640],[3616815, 3616815, 3616815, 3616815, 3616815, 3616815, 3616815, 4691031, 3238596, 3238596, 4905766, 4303336, 2230291, 2193781, 2193781, 2193781, 4303336, 4303336, 4303336, 4303336, 6024586, 3500215, 3370004, 2390400, 2157738]⟩,
⟨51867,102963737900,17099156421,0,61995776,0,61995776,[102660274, 102660273, 102660274, 102660274, 102660274, 102660274, 102660274, 80539507, 114687431, 114687431, 78499567, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65863816, 111670253, 116102523, 160661332, 175429710],[3848462, 3848462, 3848462, 3848462, 3848462, 3848462, 3848462, 4957785, 3420709, 3420709, 5097579, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6109035, 3525614, 3377799, 2393405, 2170225]⟩]
private theorem success : checkAll pk2_29_13_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_12_0 lg mn ≤ 101218474139726945 := by decide +kernel
theorem cert : Cert pk2_29_13_12_0 ![5000000000000,1490000000000,0,0] 101218474139726945 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_12_0 101218474139726945 ≤ 103593515594404392 := by decide +kernel
end pk2_29_13_12_0_v

namespace pk2_29_13_13_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165988811484,0,0,511247368],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,192271513],
![112502033677,15408121839,0,0],
![0,0,0,0],
![0,0,0,732105581],
![536297891832,54932690136,4576190849,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620163221008,460211350010,76802852853,1434853488],
![4903369256141,0,0,0],
![44055923685857,0,0,0],
![0,865560698144,34613159121,0],
![17337171977006,0,24818640558,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036033990945,93998567833,17076296519,526484195]
  | some i => match i.val with
    | 1 => ![440467522995,128832512484,17106304006,408005147]
    | 3 => ![440467522995,128832512484,17106304006,408005147]
    | 4 => ![440467522995,128832512484,17106304006,408005147]
    | 5 => ![972853507365,93998567833,17076296519,561241107]
    | 7 => ![1047917934479,95074338341,18360364320,519946591]
    | 9 => ![917748901425,95243934484,17100539285,598022363]
    | 10 => ![1064830734479,99418893596,18889187285,510642423]
    | 12 => ![849604334479,97551878829,20530245376,648316611]
    | 13 => ![1234759708205,93998567833,17076296519,505146818]
    | 15 => ![995484768965,93998567833,17076296519,548791199]
    | 16 => ![966371683625,93998567833,17076296519,565501879]
    | 17 => ![1076556728125,93998567833,17101068729,505147210]
    | 18 => ![1020028334479,94196328143,21098771559,535289307]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 116102523, 159592557, 175429710],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3676043, 3377799, 2411203, 2170225]⟩,
⟨66736,128831732481,17105228294,135946601,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 116102523, 159592557, 175429710],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3676043, 3377799, 2411203, 2170225]⟩,
⟨66736,128831732481,17105228294,135946601,2863339,100334165,3946792,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 116102523, 159592557, 175429710],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502177, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3676043, 3377799, 2411203, 2170225]⟩,
⟨53888,93887139874,16543105809,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 79112747, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66059558, 111823942, 116102523, 160699297, 175429710],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3398094, 3398094, 5055164, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6091269, 3520271, 3377799, 2392773, 2170225]⟩,
⟨49888,94964266378,14123633030,0,61995776,0,61995776,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 82774772, 82505295, 154976162, 154976162, 154976162, 154976162, 82505295, 82505295, 82505295, 82505295, 67228564, 112741799, 117617129, 160926036, 176533364],[3513148, 3513148, 3513148, 3513148, 3513148, 3513148, 3513148, 4567858, 3155116, 3155116, 4824846, 4840873, 2488079, 2488079, 2488079, 2488079, 4840873, 4840873, 4840873, 4840873, 5985163, 3488357, 3335393, 2388997, 2156896]⟩,
⟨53272,95216122534,17099506583,0,61995776,0,61995776,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 111150142, 116102523, 160532848, 175429710],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 5241120, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6173429, 3543698, 3377799, 2395545, 2170225]⟩,
⟨58946,99418113593,18888140929,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 84310644, 158367291, 158367291, 158367291, 158367291, 84310644, 84310644, 84310644, 84310644, 67491953, 112948602, 118208977, 160977123, 176575646],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 4775774, 4733502, 2431607, 2431607, 2431607, 2431607, 4733502, 4733502, 4733502, 4733502, 5961256, 3481167, 3318822, 2388147, 2156385]⟩,
⟨51784,97522022397,14126175052,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 88526750, 160188558, 160188558, 160188558, 160188558, 88526750, 88526750, 88526750, 88526750, 64140145, 110316895, 120175951, 160327010, 176037580],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 5488412, 4496735, 2401278, 2401278, 2401278, 2401278, 4496735, 4496735, 4496735, 4496735, 6282377, 3572669, 3263750, 2398973, 2162883]⟩,
⟨46746,93887139874,12290316541,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 101145736, 115377671, 115377671, 91889896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70138328, 115026431, 116102523, 161490411, 175429710],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3912485, 3398094, 3398094, 4326873, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5724171, 3408922, 3377799, 2379599, 2170225]⟩,
⟨49416,93887139874,14170051382,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 80216818, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66412004, 112100668, 116102523, 160767657, 175429710],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 4800617, 3398094, 3398094, 4978792, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6059279, 3510649, 3377799, 2391635, 2170225]⟩,
⟨48940,93898177097,14671121628,0,61995776,0,61995776,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 78796525, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 65958612, 111744683, 116102523, 160679718, 175429710],[3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 4930607, 3399200, 3399200, 5077037, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6100431, 3523026, 3377799, 2393099, 2170225]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 84171926, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 67674568, 113091984, 116102523, 161012543, 175429710],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3398094, 3398094, 4741752, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5944681, 3476182, 3377799, 2387557, 2170225]⟩,
⟨50132,94085138959,14317857687,0,61995776,0,61995776,[109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 85024750, 121074371, 121074371, 81414166, 92355918, 173479360, 173479360, 173479360, 173479360, 92355918, 92355918, 92355918, 92355918, 66794225, 112400774, 116380940, 160841793, 176463640],[3616815, 3616815, 3616815, 3616815, 3616815, 3616815, 3616815, 4691031, 3238596, 3238596, 4905766, 4303336, 2193781, 2193781, 2193781, 2193781, 4303336, 4303336, 4303336, 4303336, 6024586, 3500215, 3370004, 2390400, 2157738]⟩,
⟨45067,93887139874,13881537132,0,61995776,0,61995776,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 82195011, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67043490, 112596486, 116102523, 160890140, 175429710],[3557321, 3557321, 3557321, 3557321, 3557321, 3557321, 3557321, 4619566, 3398094, 3398094, 4859326, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6001961, 3493410, 3377799, 2389595, 2170225]⟩]
private theorem success : checkAll pk2_29_13_13_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_13_0 lg mn ≤ 100327849869704028 := by decide +kernel
theorem cert : Cert pk2_29_13_13_0 ![5000000000000,1490000000000,0,0] 100327849869704028 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_13_0 100327849869704028 ≤ 102674290315365005 := by decide +kernel
end pk2_29_13_13_0_v

namespace pk2_29_13_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165988811485,0,0,511247368],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112502033677,15408121839,0,813687064],
![0,0,0,0],
![0,0,0,0],
![1082115442592,80318797212,6323910685,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2334888814000,252921368652,75026560584,237747139],
![5632854796916,184284091219,0,1149576634],
![43065895001329,0,0,159019405],
![0,863180481207,34641731554,0],
![17337171977006,0,24818640558,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036033990946,93995494458,17076296519,526484195]
  | some i => match i.val with
    | 1 => ![440467522995,128832512484,17106304006,408005147]
    | 3 => ![440467522995,128832512484,17106304006,408005147]
    | 4 => ![440467522995,128832512484,17106304006,408005147]
    | 5 => ![972853507366,93995494458,17076296519,561241107]
    | 7 => ![1047917934480,95102527414,18360364241,519946591]
    | 9 => ![917748901426,95243934484,17100539285,598022363]
    | 10 => ![1064830734480,99418893596,18889187285,510642423]
    | 12 => ![849604334480,97674764949,20530245297,648316611]
    | 13 => ![1234759708206,93995494458,17076296519,505147670]
    | 15 => ![995484768966,93995494458,17076296519,548791199]
    | 16 => ![966371683626,93995494458,17076296519,565501879]
    | 17 => ![1076556728126,93995494458,17101068729,505147670]
    | 18 => ![1025091934480,93995497458,21043066377,532503651]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502177, 5210922, 5210922, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨53888,93887139874,16543105809,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 105740591, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70117104, 119449474, 116068829, 160699297, 175429710],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3398094, 3398094, 3731784, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5725860, 3284090, 3378743, 2392773, 2170225]⟩,
⟨49888,94995638995,14116836210,0,61995776,0,61995776,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 109402617, 88792057, 166785079, 166785079, 166785079, 166785079, 88792057, 88792057, 88792057, 88792057, 71286110, 121008195, 117583435, 160926036, 176533364],[3513148, 3513148, 3513148, 3513148, 3513148, 3513148, 3513148, 4567858, 3155116, 3155116, 3604458, 4483335, 2291429, 2291429, 2291429, 2291429, 4483335, 4483335, 4483335, 4483335, 5632804, 3240448, 3336336, 2388997, 2156896]⟩,
⟨53272,95216122534,17099506583,0,61995776,0,61995776,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 103052297, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69258936, 119449474, 116068829, 160532848, 175429710],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 3831891, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5800874, 3284090, 3378743, 2395545, 2170225]⟩,
⟨58946,99418113593,18888140929,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 110227711, 90597406, 170176208, 170176208, 170176208, 170176208, 90597406, 90597406, 90597406, 90597406, 71549499, 121617281, 118175283, 160977123, 176575646],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 3575770, 4392153, 2234958, 2234958, 2234958, 2234958, 4392153, 4392153, 4392153, 4392153, 5611837, 3223395, 3319765, 2388147, 2156385]⟩,
⟨51784,97522022397,14126175052,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 99727843, 91308796, 181446440, 181446440, 181446440, 181446440, 91308796, 91308796, 91308796, 91308796, 68197691, 122422599, 120142257, 160327010, 176037580],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 3972422, 4356223, 2097557, 2097557, 2097557, 2097557, 4356223, 4356223, 4356223, 4356223, 5897199, 3200847, 3264693, 2398973, 2162883]⟩,
⟨46746,93887139874,12290316541,0,61995776,0,61995776,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 118517741, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 74195874, 119449474, 116068829, 161490411, 175429710],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3912485, 3398094, 3398094, 3310177, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5401177, 3284090, 3378743, 2379599, 2170225]⟩,
⟨49416,93887139874,14170051382,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 106844663, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70469550, 119449474, 116068829, 160767657, 175429710],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 4800617, 3398094, 3398094, 3693396, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5697804, 3284090, 3378743, 2391635, 2170225]⟩,
⟨48940,93898177097,14671121628,0,61995776,0,61995776,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 105424369, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70016158, 119449474, 116068829, 160679718, 175429710],[3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 4930607, 3399200, 3399200, 3742779, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5733896, 3284090, 3378743, 2393099, 2170225]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 110799770, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 71732114, 119449474, 116068829, 161012543, 175429710],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3398094, 3398094, 3555880, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5597300, 3284090, 3378743, 2387557, 2170225]⟩,
⟨50132,93887139874,14361042953,0,61995776,0,61995776,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 108289041, 98442282, 184911853, 184911853, 184911853, 184911853, 98442282, 98442282, 98442282, 98442282, 70930630, 119449474, 119449475, 160857088, 176476299],[3597993, 3597993, 3597993, 3597993, 3597993, 3597993, 3597993, 4668422, 3223439, 3223439, 3643176, 4026766, 2055702, 2055702, 2055702, 2055702, 4026766, 4026766, 4026766, 4026766, 5661101, 3284090, 3284090, 2390146, 2157585]⟩,
⟨45067,93887139874,13881537132,0,61995776,0,61995776,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 108822855, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 71101036, 119449474, 116068829, 160890140, 175429710],[3557321, 3557321, 3557321, 3557321, 3557321, 3557321, 3557321, 4619566, 3398094, 3398094, 3624616, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5647536, 3284090, 3378743, 2389595, 2170225]⟩]
private theorem success : checkAll pk2_29_13_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_5_0 lg mn ≤ 102550884598551915 := by decide +kernel
theorem cert : Cert pk2_29_13_5_0 ![5000000000000,1490000000000,0,0] 102550884598551915 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_5_0 102550884598551915 ≤ 104897325044212892 := by decide +kernel
end pk2_29_13_5_0_v

namespace pk2_29_13_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487318132587,0,0,378820374],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,2832716998,0,68121618],
![0,0,0,0],
![0,0,0,0],
![399529043004,39877581301,5628599433,723316423],
![0,17403390067,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2572847332752,460853550987,76256319437,1553669036],
![4903369256141,0,0,0],
![44055923685857,0,0,0],
![0,865321179819,33145916624,0],
![17337171977006,0,24024333467,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394322069206,103822686205,18831970939,512814471]
  | some i => match i.val with
    | 1 => ![440467563419,121053098501,18861978427,406673145]
    | 3 => ![415724972653,121567011933,18861978427,431240375]
    | 4 => ![415724972653,121567011933,18861978427,431240375]
    | 5 => ![1429347224026,104231191659,18831970939,499581235]
    | 7 => ![1448792033126,104275154453,18831970939,498311063]
    | 9 => ![1329850782686,103920250633,18831970939,539799755]
    | 10 => ![1564293239106,106275429295,18831970939,466245237]
    | 12 => ![1440367505240,104744170837,20697475393,495720795]
    | 13 => ![1850476731866,104018940217,18831970939,504715251]
    | 15 => ![1485477122786,105119982943,18831970939,480328027]
    | 16 => ![1651501064306,108043241379,19881814639,429134179]
    | 17 => ![1604608401666,107017083970,19317299539,442362675]
    | 18 => ![1736394780106,109990414725,24991932101,406574003]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 107646313, 118769445, 159667295, 175429710],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 6219425, 5103176, 3654464, 3654464, 3654464, 3654464, 5103176, 5103176, 5103176, 5103176, 6644448, 3665523, 3303130, 2409959, 2170225]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 107343770, 118769445, 159592557, 175429710],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3676043, 3303130, 2411203, 2170225]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453927, 73453927, 73453927, 73453927, 73453927, 73453927, 73453927, 67795989, 73453927, 73453927, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 107343771, 118769445, 159592557, 175429710],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3676043, 3303130, 2411203, 2170225]⟩,
⟨53888,104120602478,14272972297,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 113779224, 117014470, 161182312, 175429710],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3677275, 3373284, 3373284, 4461612, 4524036, 2591566, 2591566, 2591566, 2591566, 4524036, 4524036, 4524036, 4524036, 5865235, 3452287, 3352266, 2384730, 2170225]⟩,
⟨49888,104164620824,12130393371,0,61995776,0,61995776,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986220, 87986220, 87986220, 68852676, 114016988, 117076367, 161241047, 175429710],[3366962, 3366962, 3366962, 3366962, 3366962, 3366962, 3366962, 3626518, 3329001, 3329001, 4413700, 4524036, 2565228, 2565228, 2565228, 2565228, 4524036, 4524036, 4524036, 4524036, 5837749, 3444020, 3350533, 2383752, 2170225]⟩,
⟨53272,103809270410,15287960098,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986220, 87986220, 67000355, 112562619, 116576689, 160881773, 175429710],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 4730079, 4524036, 2759647, 2759647, 2759647, 2759647, 4524036, 4524036, 4524036, 4524036, 6005876, 3494587, 3364523, 2389735, 2170225]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 115429292, 118769445, 161589930, 175429710],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3340369, 3065958, 3065958, 4138227, 4524036, 2408778, 2408778, 2408778, 2408778, 4524036, 4524036, 4524036, 4524036, 5683327, 3396649, 3303130, 2377942, 2170225]⟩,
⟨51784,104634224238,12539291313,0,61995776,0,61995776,[117160142, 117160142, 117160142, 117160142, 117160142, 117160142, 117160142, 108135645, 117160142, 117160142, 89759773, 94698049, 149658031, 149658031, 149658031, 149658031, 94698049, 94698049, 94698049, 94698049, 68721472, 113913972, 117736701, 161215599, 176773021],[3348188, 3348188, 3348188, 3348188, 3348188, 3348188, 3348188, 3648510, 3348188, 3348188, 4434459, 4185042, 2576639, 2576639, 2576639, 2576639, 4185042, 4185042, 4185042, 4185042, 5849657, 3447602, 3332045, 2384175, 2154001]⟩,
⟨46746,103908040080,10129908286,0,61995776,0,61995776,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986220, 75108275, 116715575, 116715575, 162454376, 175429710],[3403816, 3403816, 3403816, 3403816, 3403816, 3403816, 3403816, 3704691, 3065958, 3065958, 3591787, 4524036, 2316635, 2316635, 2316635, 2316635, 4524036, 4524036, 4524036, 4524036, 5332163, 3360635, 3360635, 2363547, 2170225]⟩,
⟨49416,105010563687,11774075901,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 91960464, 87986221, 153327281, 153327281, 153327281, 153327281, 87986221, 87986221, 87986221, 87986221, 69423985, 114465557, 118265893, 161351858, 175429710],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3530760, 3245455, 3245455, 4323309, 4524036, 2515537, 2515537, 2515537, 2515537, 4524036, 4524036, 4524036, 4524036, 5785893, 3428424, 3317228, 2381906, 2170225]⟩,
⟨48940,108028863112,11731783261,0,61995776,0,61995776,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 116495639, 120007468, 161853350, 176596203],[2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 3157060, 2898754, 2898754, 3958382, 4333301, 2290652, 2290652, 2290652, 2290652, 4333301, 4333301, 4333301, 4333301, 5575216, 3366793, 3268467, 2373555, 2156137]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 120466049, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 115922250, 119341766, 161711706, 175968964],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3255628, 2982514, 2982514, 4055087, 4435861, 2354170, 2354170, 2354170, 2354170, 4435861, 4435861, 4435861, 4435861, 5633348, 3382847, 3287106, 2375914, 2163712]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 110145735, 173737043, 173737043, 173737043, 173737043, 110145735, 110145735, 110145735, 110145735, 73331629, 117533685, 125123391, 162109780, 177513089],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 3785296, 3578621, 2190669, 2190669, 2190669, 2190669, 3578621, 3578621, 3578621, 3578621, 5469974, 3337729, 3125229, 2369285, 2145063]⟩,
⟨51867,103711580830,16957365854,0,61995776,0,61995776,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 87513441, 87986221, 145912682, 145912682, 145912682, 145912682, 87986220, 87986221, 87986221, 87986221, 68004390, 113350947, 116439323, 161076515, 175429710],[3464958, 3464958, 3464958, 3464958, 3464958, 3464958, 3464958, 3794498, 3464958, 3464958, 4547914, 4524036, 2644489, 2644489, 2644489, 2644489, 4524036, 4524036, 4524036, 4524036, 5914744, 3467178, 3368369, 2386492, 2170225]⟩]
private theorem success : checkAll pk2_29_13_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_8_0 lg mn ≤ 106802659852954913 := by decide +kernel
theorem cert : Cert pk2_29_13_8_0 ![5000000000000,1490000000000,0,0] 106802659852954913 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_8_0 106802659852954913 ≤ 109177701307632360 := by decide +kernel
end pk2_29_13_8_0_v

namespace pk2_29_16_0_0_v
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
![1837642941657,243339679880,72754242144,371367391],
![4478572147332,146858259567,0,1197939855],
![42317568607083,0,0,159019405],
![0,893917117122,28798396220,0],
![16790647291951,0,22424067691,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935070168628,114529293314,19814944621,450094490]
  | some i => match i.val with
    | 1 => ![440467756696,116852276256,19844951584,406651362]
    | 3 => ![440467756696,116852276256,19844951584,406651362]
    | 4 => ![440467756696,116852276256,19844951584,406651362]
    | 5 => ![1873480759408,114066350727,19814944621,456117151]
    | 7 => ![1889593449608,114066350727,19814944621,451602855]
    | 9 => ![1726133981117,114066353727,21010847521,497796253]
    | 10 => ![2050184365468,116196620658,20516102221,424811502]
    | 12 => ![1986492781117,115347186123,23134668312,429083471]
    | 13 => ![2457642750608,114066350727,19814944621,450094490]
    | 15 => ![1967954689488,115005594707,19814944621,450094490]
    | 16 => ![2274467583668,119981905739,22760120806,371174179]
    | 17 => ![2124119333148,117267489767,21255952621,399787889]
    | 18 => ![2448001581117,123487612263,28570147336,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,116696752892,19843875872,135946601,2863339,100334165,3946792,[80772199, 80772199, 80772199, 80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,116696752892,19843875872,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨53888,113974958739,12086937594,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77574937, 123213798, 119726616, 156398788, 169722927],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 2514971, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5161538, 3178695, 3276330, 2464388, 2242506]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77825867, 123213798, 119726616, 156447458, 169722927],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 2501881, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5144180, 3178695, 3276330, 2463578, 2242506]⟩,
⟨53272,113974958739,13144901788,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202498859, 202498859, 202498859, 202498859, 105235633, 105235633, 105235633, 105235633, 75280246, 123213799, 121136879, 155953712, 171051708],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 2638775, 3749341, 1843291, 1843291, 1843291, 1843291, 3749341, 3749341, 3749341, 3749341, 5320267, 3178695, 3236845, 2471800, 2223102]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 161981780, 106025487, 199155982, 199155982, 199155982, 199155982, 106025487, 106025487, 106025487, 106025487, 80326816, 124064718, 120553453, 156932539, 170501991],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2371417, 3721878, 1883666, 1883666, 1883666, 1883666, 3721878, 3721878, 3721878, 3721878, 4971183, 3154871, 3253180, 2455500, 2229741]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115445983, 216851237, 216851237, 216851237, 216851237, 115445983, 115445983, 115445983, 115445983, 79334919, 124488666, 123641776, 156740152, 171702605],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2423160, 3396181, 1723467, 1723467, 1723467, 1723467, 3396181, 3396181, 3396181, 3396181, 5039795, 3143001, 3166712, 2458703, 2215240]⟩,
⟨46746,114027927428,7948159370,0,61995776,0,61995776,[128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 181859745, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 86672336, 123213798, 119726616, 158163308, 169722927],[3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 2092565, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 4593043, 3178695, 3276330, 2435004, 2242506]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 79046221, 123213798, 119726616, 156684156, 169722927],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2438220, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5059765, 3178695, 3276330, 2459636, 2242506]⟩,
⟨48940,119966944847,9248530741,0,61995776,0,61995776,[153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 172923486, 114098680, 214320492, 202924354, 214320492, 214320492, 114098680, 114098680, 114098680, 114098680, 83819669, 126788441, 123200089, 157610009, 172422542],[2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2200495, 3441180, 1744307, 1838152, 1744307, 1744307, 3441180, 3441180, 3441180, 3441180, 4762702, 3078611, 3179079, 2444218, 2206545]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 165588722, 108686821, 202924354, 204154974, 204154974, 204154974, 108686821, 108686821, 108686821, 108686821, 81478237, 124962596, 121425918, 157155867, 171324047],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2311351, 3629346, 1838152, 1828018, 1828018, 1828018, 3629346, 3629346, 3629346, 3629346, 4901956, 3129731, 3228753, 2451781, 2219812]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134998067, 251394156, 251394156, 251394156, 251394156, 134998067, 134998067, 134998067, 134998067, 86522185, 131554356, 130051539, 158134185, 172856377],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2098246, 2884169, 1441261, 1441261, 1441261, 1441261, 2884169, 2884169, 2884169, 2884169, 4601973, 2959791, 2992792, 2435489, 2201305]⟩,
⟨57995,114511539438,19353456226,0,61995776,0,61995776,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 156365898, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 78534092, 123213798, 119726616, 156584825, 169722927],[2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2464936, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5095191, 3178695, 3276330, 2461290, 2242506]⟩]
private theorem success : checkAll pk2_29_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_16_0_0 lg mn ≤ 115607905782076833 := by decide +kernel
theorem cert : Cert pk2_29_16_0_0 ![5000000000000,1490000000000,0,0] 115607905782076833 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_16_0_0 115607905782076833 ≤ 118054777967595644 := by decide +kernel
end pk2_29_16_0_0_v

namespace pk2_29_16_16_0_v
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
![1270118630860,91909984695,7100699296,0],
![0,0,1858685228,609871852],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941656,243339679880,0,371367391],
![4478572147332,146858259567,72754242144,1197939855],
![40230093928486,0,0,159019405],
![0,706903032679,23602724332,0],
![16133335159506,187014084443,21443969254,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935070184606,114529293314,19814944646,450094490]
  | some i => match i.val with
    | 1 => ![440467767740,117044399399,19844951584,406651362]
    | 3 => ![440467767740,117044399399,19844951584,406651362]
    | 4 => ![440467767740,117044399399,19844951584,406651362]
    | 5 => ![1873480775386,114066350728,19814944646,456117151]
    | 7 => ![1889593465586,114066350728,19814944646,451602855]
    | 9 => ![1726133992160,114066350728,21023449330,497796253]
    | 10 => ![2050184381446,116196620658,20516102246,424811502]
    | 12 => ![1986492792160,115347186124,23134652178,429083471]
    | 13 => ![2457642766586,114066350728,19814944646,450094490]
    | 15 => ![1967954705466,115005595246,19814944646,450094490]
    | 16 => ![2274467599646,119981905739,22760120806,371174179]
    | 17 => ![2124119349126,117267490306,21255952646,399787889]
    | 18 => ![2448001592160,123487612264,28570131202,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 123213798, 119726616, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,116696752892,19843875872,135946601,2863339,100334165,3946792,[80772199, 80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213799, 119726616, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,116696752892,19843875872,135946601,2863339,100334165,3946792,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016966, 91016966, 67002779, 123213798, 119726616, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨53888,113974958739,12086937594,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 123213798, 119726616, 150093361, 162860960],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 2514971, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5161538, 3178695, 3276330, 2569390, 2356776]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 123213798, 119726616, 150142031, 162860960],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 2501881, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5144180, 3178695, 3276330, 2568580, 2356776]⟩,
⟨53272,113974958739,13144901788,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 123213798, 121152150, 149648285, 164189741],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 2638775, 3749341, 1842234, 1842234, 1842234, 1842234, 3749341, 3749341, 3749341, 3749341, 5320267, 3178695, 3236418, 2576802, 2334648]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619601, 138619601, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 161981780, 106025487, 199155982, 199155982, 199155982, 199155982, 106025487, 106025487, 106025487, 106025487, 80326816, 124064718, 120553453, 150627112, 163640024],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2371417, 3721878, 1883666, 1883666, 1883666, 1883666, 3721878, 3721878, 3721878, 3721878, 4971183, 3154871, 3253180, 2560502, 2343802]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115445983, 216851237, 216851237, 216851237, 216851237, 115445983, 115445983, 115445983, 115445983, 79334919, 124488666, 123641776, 150434725, 164840638],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2423160, 3396181, 1723467, 1723467, 1723467, 1723467, 3396181, 3396181, 3396181, 3396181, 5039795, 3143001, 3166712, 2563705, 2323809]⟩,
⟨46746,114027927428,7948159370,0,61995776,0,61995776,[128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 181859745, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 86672336, 123213798, 119726616, 151857881, 162860960],[3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 2092565, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 4593043, 3178695, 3276330, 2540006, 2356776]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059793, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059793, 133059793, 133059793, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 123213798, 119726616, 150378729, 162860960],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2438220, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5059765, 3178695, 3276330, 2564638, 2356776]⟩,
⟨48940,119966944847,9248530741,0,61995776,0,61995776,[153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 172923486, 114098680, 202924354, 214320492, 214320492, 214320492, 114098680, 114098680, 114098680, 114098680, 83819669, 126788441, 123200089, 151304582, 165560575],[2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2200495, 3441180, 1838152, 1744307, 1744307, 1744307, 3441180, 3441180, 3441180, 3441180, 4762702, 3078611, 3179079, 2549220, 2311820]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 143618593, 165588722, 108686821, 204154974, 204154974, 204154974, 204154974, 108686821, 108686821, 108686821, 108686821, 81478237, 124962596, 121425918, 150850440, 164462080],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2311351, 3629346, 1828018, 1828018, 1828018, 1828018, 3629346, 3629346, 3629346, 3629346, 4901956, 3129731, 3228753, 2556783, 2330113]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134998067, 250671240, 251394156, 250671240, 202924354, 134998067, 134998067, 134998067, 134998067, 86522185, 131554356, 130051539, 151828758, 165994410],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2098246, 2884169, 1444965, 1441261, 1444965, 1838152, 2884169, 2884169, 2884169, 2884169, 4601973, 2959791, 2992792, 2540491, 2304596]⟩,
⟨57995,114511539438,19353456226,0,61995776,0,61995776,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 156365898, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 78534092, 123213798, 119726616, 150279398, 162860960],[2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2464936, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5095191, 3178695, 3276330, 2566292, 2356776]⟩]
private theorem success : checkAll pk2_29_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_16_16_0 lg mn ≤ 113627315028562235 := by decide +kernel
theorem cert : Cert pk2_29_16_16_0 ![5000000000000,1490000000000,0,0] 113627315028562235 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_16_16_0 113627315028562235 ≤ 116074187214081046 := by decide +kernel
end pk2_29_16_16_0_v

namespace pk2_29_17_0_0_v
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
![1270118630860,21723804871,8943797268,0],
![0,70838595601,0,610413590],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941656,390197939447,0,1569201749],
![4478572147332,0,72754242144,0],
![42317568607083,0,0,159019405],
![0,690488029855,51222463910,0],
![16790647291951,203429087267,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812443558269,113413934951,19830531878,473218255]
  | some i => match i.val with
    | 1 => ![440467756698,116961305326,19860538839,406651362]
    | 3 => ![440467756698,116961305326,19860538839,406651362]
    | 4 => ![440467756698,116961305326,19860538839,406651362]
    | 5 => ![1873480759409,113857085847,19830531878,456117151]
    | 7 => ![1889593449609,113993167271,19830531878,451602855]
    | 9 => ![1726133981118,113413937951,21739256496,497399827]
    | 10 => ![2050184365469,116196620658,20516102378,424811864]
    | 12 => ![1986492781118,115346675925,23134667632,429083471]
    | 13 => ![2036735384029,114063979731,19830531878,449552752]
    | 15 => ![1967954689489,115005595246,19830531878,449552752]
    | 16 => ![2274882781118,119990125844,22764274238,371105063]
    | 17 => ![2124119333149,117267490306,21255952778,399787520]
    | 18 => ![2448001581118,123487338073,28570147504,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 123213798, 119726616, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213798, 119726616, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213798, 119726616, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨53888,113838701985,12117164022,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 123213798, 119726616, 156398788, 169722927],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 2514971, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5161538, 3178695, 3276330, 2464388, 2242506]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 123213798, 119726616, 156447458, 169722927],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 2501881, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5144180, 3178695, 3276330, 2463578, 2242506]⟩,
⟨53272,113322542962,13282439455,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 123213799, 121977862, 155953712, 171051708],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 2638775, 3749341, 1842234, 1842234, 1842234, 1842234, 3749341, 3749341, 3749341, 3749341, 5320267, 3178695, 3213299, 2471800, 2223102]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 161981780, 105969418, 199050663, 199050663, 199050663, 199050663, 105969418, 105969418, 105969418, 105969418, 80326816, 124045802, 120535072, 156932539, 170484672],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2371417, 3723828, 1884938, 1884938, 1884938, 1884938, 3723828, 3723828, 3723828, 3723828, 4971183, 3155400, 3253695, 2455500, 2229950]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115389913, 216745918, 216745918, 216745918, 216745918, 115389913, 115389913, 115389913, 115389913, 79334919, 125137531, 123623394, 156740152, 171702605],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2423160, 3397751, 1724334, 1724334, 1724334, 1724334, 3397751, 3397751, 3397751, 3397751, 5039795, 3124834, 3167227, 2458703, 2215240]⟩,
⟨46746,114044285285,7944632776,0,61995776,0,61995776,[128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 161325673, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 80117371, 123213798, 119726616, 156891915, 169722927],[3035846, 3035846, 3035846, 3035846, 3035846, 3035846, 3035846, 3035846, 3035846, 3035846, 2382342, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 4985671, 3178695, 3276330, 2456176, 2242506]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059793, 133059793, 133059793, 133059793, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 123213798, 119726616, 156684156, 169722927],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2438220, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5059765, 3178695, 3276330, 2459636, 2242506]⟩,
⟨48940,119975162320,9246821416,0,61995776,0,61995776,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 170456466, 114057551, 214243237, 214243237, 214243237, 214243237, 114057551, 114057551, 114057551, 114057551, 83826133, 126774565, 123186606, 157611262, 172423580],[2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2230291, 3442610, 1744943, 1744943, 1744943, 1744943, 3442610, 3442610, 3442610, 3442610, 4762318, 3078999, 3179456, 2444197, 2206532]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 143618593, 165588722, 108630752, 204049655, 204049655, 204049655, 204049655, 108630752, 108630752, 108630752, 108630752, 81478237, 124943679, 121407537, 157155867, 171306728],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2311351, 3631295, 1828885, 1828885, 1828885, 1828885, 3631295, 3631295, 3631295, 3631295, 4901956, 3130261, 3229267, 2451781, 2220021]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134941997, 251394156, 250671240, 250671240, 251394156, 134941997, 134941997, 134941997, 134941997, 86522185, 132008791, 130033158, 158134185, 172856377],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2098246, 2885400, 1441261, 1444965, 1444965, 1441261, 2885400, 2885400, 2885400, 2885400, 4601973, 2949812, 2993196, 2435489, 2201305]⟩,
⟨51867,113322542962,15135133252,0,61995776,0,61995776,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 150383529, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 76624378, 123213798, 119726616, 156214419, 169722927],[3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 2564558, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5227290, 3178695, 3276330, 2467458, 2242506]⟩]
private theorem success : checkAll pk2_29_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_0_0 lg mn ≤ 114728115314642308 := by decide +kernel
theorem cert : Cert pk2_29_17_0_0 ![5000000000000,1490000000000,0,0] 114728115314642308 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_0_0 114728115314642308 ≤ 117103156769319755 := by decide +kernel
end pk2_29_17_0_0_v

namespace pk2_29_17_16_0_v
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
![1270118630860,26853939487,7084977479,0],
![0,65708460985,1858819790,610413590],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941657,242756331414,72754242144,1569201749],
![4478572147332,147441608034,0,0],
![0,0,0,159019405],
![40230093928486,893917117122,45046693585,0],
![16133335159506,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812443574245,113413934950,19830531902,473218255]
  | some i => match i.val with
    | 1 => ![440467767738,116783208946,19860538839,406651362]
    | 3 => ![440467767738,116783208946,19860538839,406651362]
    | 4 => ![440467767738,116783208946,19860538839,406651362]
    | 5 => ![1873480775385,113857086386,19830531902,456117151]
    | 7 => ![1889593465585,113993167271,19830531902,451602855]
    | 9 => ![1726133992159,113413937950,21039036585,497399827]
    | 10 => ![2050184381445,116196620658,20516102402,424811864]
    | 12 => ![1986492792159,115346675924,23134651497,429083471]
    | 13 => ![2457624227225,114062393093,19830531902,449552752]
    | 15 => ![1967954705465,115005594707,19830531902,449552752]
    | 16 => ![2274882792159,119990125844,22764274237,371105063]
    | 17 => ![2124119349125,117267490306,21255952802,399787520]
    | 18 => ![2448001592159,123487338072,28570131369,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772199, 80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨53888,113838701985,12117164022,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 126672093, 126672093, 126672093, 126672093, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 123213798, 119726616, 150093361, 162860960],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 2514971, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5161538, 3178695, 3276330, 2569390, 2356776]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 123213798, 119726616, 150142031, 162860960],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 2501881, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5144180, 3178695, 3276330, 2568580, 2356776]⟩,
⟨53272,113322542962,13282439455,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 123213799, 121152150, 149648285, 164189741],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 2638775, 3749341, 1842234, 1842234, 1842234, 1842234, 3749341, 3749341, 3749341, 3749341, 5320267, 3178695, 3236418, 2576802, 2334648]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619600, 138619600, 138619600, 138619600, 161981780, 105969418, 170456466, 199050663, 199050663, 199050663, 105969418, 105969418, 105969418, 105969418, 80326816, 124045802, 120535072, 150627112, 163622705],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2371417, 3723828, 2230291, 1884938, 1884938, 1884938, 3723828, 3723828, 3723828, 3723828, 4971183, 3155400, 3253695, 2560502, 2344091]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115389913, 216745918, 216745918, 216745918, 216745918, 115389913, 115389913, 115389913, 115389913, 79334919, 125137531, 123623394, 150434725, 164840638],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2423160, 3397751, 1724334, 1724334, 1724334, 1724334, 3397751, 3397751, 3397751, 3397751, 5039795, 3124834, 3167227, 2563705, 2323809]⟩,
⟨46746,114044285285,7944632776,0,61995776,0,61995776,[128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 181858836, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 86672045, 123213798, 119726616, 151857825, 162860960],[3035846, 3035846, 3035846, 3035846, 3035846, 3035846, 3035846, 3035846, 3035846, 3035846, 2092576, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 4593061, 3178695, 3276330, 2540007, 2356776]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 123213798, 119726616, 150378729, 162860960],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2438220, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5059765, 3178695, 3276330, 2564638, 2356776]⟩,
⟨48940,119975162320,9246821416,0,61995776,0,61995776,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 172943736, 114057551, 214243237, 214243237, 214243237, 214243237, 114057551, 114057551, 114057551, 114057551, 83826133, 126774565, 123186606, 151305835, 165561613],[2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2200250, 3442610, 1744943, 1744943, 1744943, 1744943, 3442610, 3442610, 3442610, 3442610, 4762318, 3078999, 3179456, 2549199, 2311803]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 165588722, 108630752, 204049655, 204049655, 204049655, 204049655, 108630752, 108630752, 108630752, 108630752, 81478237, 124943679, 121407537, 150850440, 164444761],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2311351, 3631295, 1828885, 1828885, 1828885, 1828885, 3631295, 3631295, 3631295, 3631295, 4901956, 3130261, 3229267, 2556783, 2330401]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134941997, 251394156, 251394156, 202924354, 251394156, 134941997, 134941997, 134941997, 134941997, 86522185, 132008791, 130033158, 151828758, 165994410],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2098246, 2885400, 1441261, 1441261, 1838152, 1441261, 2885400, 2885400, 2885400, 2885400, 4601973, 2949812, 2993196, 2540491, 2304596]⟩,
⟨51867,113322542962,15135133252,0,61995776,0,61995776,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 150383529, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 76624378, 123213798, 119726616, 149908992, 162860960],[3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 2564558, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5227290, 3178695, 3276330, 2572460, 2356776]⟩]
private theorem success : checkAll pk2_29_17_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_16_0 lg mn ≤ 112698114924575973 := by decide +kernel
theorem cert : Cert pk2_29_17_16_0 ![5000000000000,1490000000000,0,0] 112698114924575973 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_16_0 112698114924575973 ≤ 115073156379253420 := by decide +kernel
end pk2_29_17_16_0_v

namespace pk2_29_17_1_0_v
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
![1837642941657,243339679880,72754242144,1569307246],
![4478572147332,146858259567,0,0],
![42317568607083,0,0,159019405],
![0,893917117122,28798396220,0],
![16790647291951,0,22424067691,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1676369621768,114066350727,19814944621,513174851]
  | some i => match i.val with
    | 1 => ![440467756696,116852276256,19844951584,406651362]
    | 3 => ![440467756696,116852276256,19844951584,406651362]
    | 4 => ![440467756696,116852276256,19844951584,406651362]
    | 5 => ![1873480759408,114066350727,19814944621,456117151]
    | 7 => ![1889593449608,114066350727,19814944621,451602855]
    | 9 => ![1726133981117,114066350727,21729630680,497399827]
    | 10 => ![2050184365468,116196620119,20516102221,424811502]
    | 12 => ![1986492781117,115347186123,23134668312,429083471]
    | 13 => ![2457642750608,114066350727,19814944621,450094490]
    | 15 => ![1967954689488,115005595246,19814944621,450094490]
    | 16 => ![2274467583668,119981905739,22760120806,371174179]
    | 17 => ![2124119333148,117267490306,21255952621,399787889]
    | 18 => ![2448001581117,123487612263,28570147336,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,116696752892,19843875872,135946601,2863339,100334165,3946792,[80772199, 80772199, 80772199, 80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,116696752892,19843875872,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨53888,113974958739,12086937594,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 123213798, 119726616, 156398788, 169722927],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 2514971, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5161538, 3178695, 3276330, 2464388, 2242506]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 123213798, 119726616, 156447458, 169722927],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 2501881, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5144180, 3178695, 3276330, 2463578, 2242506]⟩,
⟨53272,113974958739,13144901788,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 123213798, 121984892, 155953712, 171051708],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 2638775, 3749341, 1842234, 1842234, 1842234, 1842234, 3749341, 3749341, 3749341, 3749341, 5320267, 3178695, 3213102, 2471800, 2223102]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 161981780, 106025487, 199155982, 199155982, 199155982, 199155982, 106025487, 106025487, 106025487, 106025487, 80326816, 124064718, 120553453, 156932539, 170501991],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2371417, 3721878, 1883666, 1883666, 1883666, 1883666, 3721878, 3721878, 3721878, 3721878, 4971183, 3154871, 3253180, 2455500, 2229741]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115445983, 216851237, 216851237, 216851237, 216851237, 115445983, 115445983, 115445983, 115445983, 79334919, 124488666, 123641776, 156740152, 171702605],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2423160, 3396181, 1723467, 1723467, 1723467, 1723467, 3396181, 3396181, 3396181, 3396181, 5039795, 3143001, 3166712, 2458703, 2215240]⟩,
⟨46746,114027927428,7948159370,0,61995776,0,61995776,[128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 181859745, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 86672336, 123213798, 119726616, 158163308, 169722927],[3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 2092565, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 4593043, 3178695, 3276330, 2435004, 2242506]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059792, 133059792, 133059792, 133059793, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 123213798, 119726616, 156684156, 169722927],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2438220, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5059765, 3178695, 3276330, 2459636, 2242506]⟩,
⟨48940,119966944847,9248530741,0,61995776,0,61995776,[153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 172923486, 114098680, 214320492, 202924354, 202924354, 214320492, 114098680, 114098680, 114098680, 114098680, 83819669, 126788441, 123200089, 157610009, 172422542],[2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2200495, 3441180, 1744307, 1838152, 1838152, 1744307, 3441180, 3441180, 3441180, 3441180, 4762702, 3078611, 3179079, 2444218, 2206545]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618593, 143618593, 143618593, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 165588722, 108686821, 204154974, 204154974, 204154974, 204154974, 108686821, 108686821, 108686821, 108686821, 81478237, 124962596, 121425918, 157155867, 171324047],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2311351, 3629346, 1828018, 1828018, 1828018, 1828018, 3629346, 3629346, 3629346, 3629346, 4901956, 3129731, 3228753, 2451781, 2219812]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134998067, 251394156, 250671240, 251394156, 251394156, 134998067, 134998067, 134998067, 134998067, 86522185, 131554356, 130051539, 158134185, 172856377],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2098246, 2884169, 1441261, 1444965, 1441261, 1441261, 2884169, 2884169, 2884169, 2884169, 4601973, 2959791, 2992792, 2435489, 2201305]⟩,
⟨45067,113974958739,10048144943,0,61995776,0,61995776,[113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 143745129, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 74505242, 123213798, 119726616, 155803394, 169722927],[3467393, 3467393, 3467393, 3467393, 3467393, 3467393, 3467393, 3467393, 3467393, 3467393, 2692087, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5376550, 3178695, 3276330, 2474303, 2242506]⟩]
private theorem success : checkAll pk2_29_17_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_1_0 lg mn ≤ 114661512587727458 := by decide +kernel
theorem cert : Cert pk2_29_17_1_0 ![5000000000000,1490000000000,0,0] 114661512587727458 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_1_0 114661512587727458 ≤ 117007953033388435 := by decide +kernel
end pk2_29_17_1_0_v

namespace pk2_29_1_0_0_v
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
![1270118630860,21723804871,4046069372,0],
![0,70838595601,4897727897,610413590],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941656,426445983044,0,370825652],
![6100235842148,0,76038346880,1106463557],
![42432093660913,0,0,159019405],
![0,857669073525,28787993602,0],
![17337171977006,0,24286470798,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812443361543,113423768376,19830531351,473218255]
  | some i => match i.val with
    | 1 => ![440467522996,116657177140,19860538839,406651362]
    | 3 => ![440467522996,116657176601,19860538839,406651362]
    | 4 => ![440467522996,116657176601,19860538839,406651362]
    | 5 => ![1873480893743,113857086386,19830531351,456117151]
    | 7 => ![1889593583943,113993167810,19830531351,451602855]
    | 9 => ![1726134147417,113423768376,21739270177,497796254]
    | 10 => ![2050184499803,116196620658,20516101851,424811864]
    | 12 => ![1986492947417,115355914496,23134681313,429083471]
    | 13 => ![2036735518363,114063979731,19830531351,449552752]
    | 15 => ![1967954823823,115005595246,19830531351,449552752]
    | 16 => ![2274882547417,119990125844,22764285089,371105063]
    | 17 => ![2124119467483,117267489767,21255953151,399750572]
    | 18 => ![2448001424563,123496669084,28570161185,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199362, 123599381, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 127199362, 123599381, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨53888,113838701985,12117164022,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 126672093, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 127199362, 123599381, 161643121, 175429710],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 2514971, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5161538, 3067106, 3167899, 2377056, 2170225]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761529, 127761529, 127761528, 127761529, 127761529, 127761528, 127761529, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 127199362, 123599381, 161691791, 175429710],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 2501881, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5144180, 3067106, 3167899, 2376246, 2170225]⟩,
⟨53272,113322542962,13282439455,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 127199362, 125850627, 161198045, 176758492],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 2638775, 3749341, 1842234, 1842234, 1842234, 1842234, 3749341, 3749341, 3749341, 3749341, 5320267, 3067106, 3104868, 2384468, 2154176]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619601, 138619600, 138619600, 138619600, 138619601, 138619601, 138619600, 138619600, 138619600, 138619600, 161981780, 105969418, 199050663, 199050663, 199050663, 199050663, 105969418, 105969418, 105969418, 105969418, 80326816, 128031366, 124407837, 162176872, 176191455],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2371417, 3723828, 1884938, 1884938, 1884938, 1884938, 3723828, 3723828, 3723828, 3723828, 4971183, 3043811, 3145264, 2368168, 2161025]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115389913, 216745918, 216745918, 216745918, 216745918, 115389913, 115389913, 115389913, 115389913, 79334919, 129597362, 127496159, 161984485, 177409389],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2423160, 3397751, 1724334, 1724334, 1724334, 1724334, 3397751, 3397751, 3397751, 3397751, 5039795, 3002766, 3058796, 2371372, 2146315]⟩,
⟨46746,114044285285,7944632776,0,61995776,0,61995776,[128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 161325673, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 80117371, 127199362, 123599381, 162136248, 175429710],[3035846, 3035846, 3035846, 3035846, 3035846, 3035846, 3035846, 3035846, 3035846, 3035846, 2382342, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 4985671, 3067106, 3167899, 2368844, 2170225]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059793, 133059792, 133059793, 133059793, 133059793, 133059793, 133059792, 133059792, 133059792, 133059792, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 127199362, 123599381, 161928489, 175429710],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2438220, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5059765, 3067106, 3167899, 2372304, 2170225]⟩,
⟨48940,119975162320,9246821416,0,61995776,0,61995776,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 172943736, 114057551, 214243237, 214243237, 214243237, 214243237, 114057551, 114057551, 114057551, 114057551, 83826133, 130760129, 127059371, 162855595, 178130363],[2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2200250, 3442610, 1744943, 1744943, 1744943, 1744943, 3442610, 3442610, 3442610, 3442610, 4762318, 2977232, 3071025, 2356865, 2137607]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 165588722, 108630752, 204049655, 204049655, 204049655, 202924354, 108630752, 108630752, 108630752, 108630752, 81478237, 128929243, 125280302, 162400200, 177013512],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2311351, 3631295, 1828885, 1828885, 1828885, 1838152, 3631295, 3631295, 3631295, 3631295, 4901956, 3018672, 3120836, 2364449, 2151096]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134941997, 202924354, 250671240, 202924354, 250671240, 134941997, 134941997, 134941997, 134941997, 86522185, 136358229, 133905923, 163378518, 178563160],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2098246, 2885400, 1838152, 1444965, 1838152, 1444965, 2885400, 2885400, 2885400, 2885400, 4601973, 2854300, 2908152, 2348157, 2132380]⟩,
⟨51867,113322542962,15135133252,0,61995776,0,61995776,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 150383529, 103503336, 194418429, 170456466, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 76624378, 127199362, 123599381, 161458751, 175429710],[3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 2564558, 3812824, 1940884, 2230291, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5227290, 3067106, 3167899, 2380126, 2170225]⟩]
private theorem success : checkAll pk2_29_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_1_0_0 lg mn ≤ 116717731131800845 := by decide +kernel
theorem cert : Cert pk2_29_1_0_0 ![5000000000000,1490000000000,0,0] 116717731131800845 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_1_0_0 116717731131800845 ≤ 119092772586478292 := by decide +kernel
end pk2_29_1_0_0_v
end
end Band78A1.Early80

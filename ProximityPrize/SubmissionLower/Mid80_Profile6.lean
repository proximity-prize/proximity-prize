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
  | none => ![1037840579223,116138680058,19047574644,525281743]
  | some i => match i.val with
    | 1 => ![440467767739,126123722824,17717629323,407634555]
    | 3 => ![440467767739,126123722824,17717629323,407634555]
    | 4 => ![440467767739,126123722824,17717629323,407634407]
    | 5 => ![972853720069,92317054872,17687622386,561014815]
    | 7 => ![1040210979223,93056791652,19549371629,523975003]
    | 9 => ![917749114129,92317054872,17711864601,597781271]
    | 10 => ![1064830795629,95648379137,19723634728,510440047]
    | 12 => ![849604579223,94622954734,21171977229,648055243]
    | 13 => ![1234028609369,92317054872,17687622386,554547919]
    | 15 => ![995484981669,92317054872,17687622386,554547919]
    | 16 => ![937366736549,92317054872,17687622386,584665511]
    | 17 => ![1076556609769,93887919877,17687622386,554547919]
    | 18 => ![1044082979223,93145333022,20877948493,521845727]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126122942821,17716553611,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179727, 129410489, 148042798, 162860960],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 2568070, 4277635, 2097685, 2097685, 2097685, 2097685, 4277635, 4277635, 4277635, 4277635, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨66736,126122942821,17716553611,135946601,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 148042798, 162860960],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 2568070, 4277635, 2097685, 2097685, 2097685, 2097685, 4277635, 4277635, 4277635, 4277635, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨66736,126122942821,17716553611,135946601,2862185,100334165,3945200,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336739, 133179726, 129410489, 148042798, 162860960],[6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 7499152, 5208821, 5208821, 2568070, 4277635, 2097685, 2097685, 2097685, 2097685, 4277635, 4277635, 4277635, 4277635, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨53888,92316274869,16891577625,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 167985210, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76042796, 133179726, 129410489, 149149538, 162860960],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3378435, 3378435, 2270528, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5265395, 2922919, 3005657, 2584065, 2355825]⟩,
⟨49888,93056011649,14537052863,0,0,0,0,[111204868, 111204868, 111204868, 111204868, 111204868, 111204868, 111204868, 86539968, 123232025, 123232025, 171271246, 103252615, 193947479, 193947479, 193947479, 193947479, 103252615, 103252615, 103252615, 103252615, 77091777, 133694984, 131606359, 149352997, 163945346],[3540367, 3540367, 3540367, 3540367, 3540367, 3540367, 3540367, 4599060, 3176903, 3176903, 2219555, 3821881, 1945787, 1945787, 1945787, 1945787, 3821881, 3821881, 3821881, 3821881, 5192864, 2911609, 2957456, 2580678, 2337775]⟩,
⟨53272,92316274869,17710831899,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 165296916, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 75184628, 133179726, 129410489, 148983089, 162860960],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 2315277, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5324733, 2922919, 3005657, 2586835, 2355825]⟩,
⟨58946,95647599134,19722588372,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 172472330, 103782462, 194942732, 194942732, 194942732, 194942732, 103782462, 103782462, 103782462, 103782462, 77475191, 135500133, 131780058, 149427364, 164006895],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 2205054, 3799492, 1933772, 1933772, 1933772, 1933772, 3799492, 3799492, 3799492, 3799492, 5166353, 2871985, 2953643, 2579440, 2336750]⟩,
⟨51784,94622174731,14773192841,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 161972462, 100166280, 202924354, 204911031, 204911031, 202924354, 100166280, 100166280, 100166280, 100166280, 74123383, 134785882, 133519809, 148777251, 163468830],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 2370615, 3952294, 1837411, 1821058, 1821058, 1837411, 3952294, 3952294, 3952294, 3952294, 5404767, 2887663, 2915454, 2590262, 2345707]⟩,
⟨46746,92316274869,12628979700,0,0,0,0,[107746534, 107746534, 107746534, 107746534, 107746534, 107746534, 107746534, 101090861, 119508248, 119508248, 180726701, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 80110183, 133179726, 129410489, 149938443, 162860960],[3660562, 3660562, 3660562, 3660562, 3660562, 3660562, 3660562, 3913226, 3281121, 3281121, 2105400, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 4984158, 2922919, 3005657, 2570933, 2355825]⟩,
⟨49416,92316274869,14508414291,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 118450550, 118450550, 169089281, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 76395242, 133179726, 129410489, 149217898, 162860960],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3310723, 3310723, 2252149, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5241026, 2922919, 3005657, 2582927, 2355825]⟩,
⟨48940,92316274869,15000174719,0,0,0,0,[100210199, 100210199, 100210199, 100210199, 100210199, 100210199, 100210199, 78818937, 112237357, 112237357, 166253970, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75490143, 133179726, 129410489, 149042346, 162860960],[3950438, 3950438, 3950438, 3950438, 3950438, 3950438, 3950438, 5073440, 3504483, 3504483, 2299346, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5303608, 2922919, 3005657, 2585849, 2355825]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 119508248, 119508248, 173044389, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 77657806, 133179726, 129410489, 149462783, 162860960],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3281121, 3281121, 2198148, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5153726, 2922919, 3005657, 2578850, 2355825]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 171460142, 106033609, 202924354, 202924354, 202924354, 202924354, 106033609, 106033609, 106033609, 106033609, 77152077, 133756657, 133173077, 149364693, 163955026],[3525980, 3525980, 3525980, 3525980, 3525980, 3525980, 3525980, 4581779, 3165318, 3165318, 2217274, 3720095, 1837411, 1837411, 1837411, 1837411, 3720095, 3720095, 3720095, 3720095, 5188695, 2910255, 2923065, 2580483, 2337614]⟩,
⟨57995,116137900055,19046487375,0,0,0,0,[110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 86362010, 122978615, 122978615, 171155606, 101350268, 190374152, 190374152, 190374152, 190374152, 101350268, 101350268, 101350268, 101350268, 77054862, 134797742, 130982712, 149345837, 163939420],[3549174, 3549174, 3549174, 3549174, 3549174, 3549174, 3549174, 4609640, 3183995, 3183995, 2220951, 3902265, 1988928, 1988928, 1988928, 1988928, 3902265, 3902265, 3902265, 3902265, 5195417, 2887403, 2971145, 2580797, 2337874]⟩]
private theorem success : checkAll pk2_21_20_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_20_0 lg mn ≤ 105752692705246102 := by decide +kernel
theorem cert : Cert pk2_21_20_20_0 ![5000000000000,1490000000000,0,0] 105752692705246102 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_20_0 105752692705246102 ≤ 108199543791518357 := by decide +kernel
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
  | none => ![1281212322309,106261007803,18831971489,559932343]
  | some i => match i.val with
    | 1 => ![440467445062,121053098501,18861978427,406356277]
    | 3 => ![415725217396,121053098501,18861978427,430886211]
    | 4 => ![415725217396,121053098501,18861978427,430886211]
    | 5 => ![1429347436729,106261007803,18831971489,499045439]
    | 7 => ![1448792245829,106261007803,18831971489,492494071]
    | 9 => ![1329850995389,106261007803,18831971489,539582195]
    | 10 => ![1564293120749,106261007803,18831971489,458103017]
    | 12 => ![1401431749983,106261007803,21477871421,509633063]
    | 13 => ![1850476613509,106261007803,18831971489,458103017]
    | 15 => ![1485477004429,106261007803,18831971489,480134295]
    | 16 => ![1651501277009,108090162142,19881815189,428846610]
    | 17 => ![1604608283309,107003070172,19317300089,441238434]
    | 18 => ![1736394949983,109888119938,22754890733,406410167]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 155837848, 96372540, 200339273, 200339273, 200339273, 200339273, 96372540, 96372540, 96372540, 96372540, 70722064, 133179726, 129410489, 148117535, 162860960],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 2472732, 4112599, 1868620, 1868620, 1868620, 1868620, 4112599, 4112599, 4112599, 4112599, 5675414, 2922919, 3005657, 2601243, 2355825]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336739, 133179726, 129410489, 148042798, 162860960],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 2492824, 4144141, 1868620, 1868620, 1868620, 1868620, 4144141, 4144141, 4144141, 4144141, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 148042798, 162860960],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 2492824, 4144141, 1868620, 1868620, 1868620, 1868620, 4144141, 4144141, 4144141, 4144141, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 170456466, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 78533092, 133179726, 129410489, 149632553, 162860960],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3675792, 3371924, 3371924, 2229391, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5093205, 2922919, 3005657, 2576024, 2355825]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 170456466, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 78835914, 133179726, 129410489, 149691288, 162860960],[3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3625056, 3327658, 3327658, 2229391, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5072266, 2922919, 3005657, 2575047, 2355825]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 175452703, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 76983593, 133179726, 129410489, 149332014, 162860960],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 2169072, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5200344, 2922919, 3005657, 2581027, 2355825]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 110767627, 127240336, 127240336, 186890028, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80634660, 133179726, 129410489, 150040170, 162860960],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3555563, 3064722, 3064722, 2030991, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 4950129, 2922919, 3005657, 2569239, 2355825]⟩,
⟨51784,106260227800,12176495281,0,0,0,0,[113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 105212537, 113993085, 113993085, 178944779, 110662224, 218219330, 218219330, 218219330, 218219330, 110662224, 110662224, 110662224, 110662224, 78098347, 133179726, 132531065, 149548230, 164106931],[3443462, 3443462, 3443462, 3443462, 3443462, 3443462, 3443462, 3748632, 3443462, 3443462, 2126913, 3559227, 1711510, 1711510, 1711510, 1711510, 3559227, 3559227, 3559227, 3559227, 5123265, 2922919, 2937158, 2577428, 2335085]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 110767627, 127240336, 127240336, 200339273, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 85091513, 133179726, 129410489, 150904616, 162860960],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3555563, 3064722, 3064722, 1868620, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 4685171, 2922919, 3005657, 2554850, 2355825]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 110767627, 120829392, 120829392, 183044962, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79407223, 133179726, 129410489, 149802098, 162860960],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3555563, 3244146, 3244146, 2077412, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5032764, 2922919, 3005657, 2573202, 2355825]⟩,
⟨48940,108089382139,11719194637,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 191144490, 110431857, 207432812, 207432812, 202924354, 207432812, 110431857, 110431857, 110431857, 110431857, 81992786, 134453809, 130648512, 150303591, 164027453],[2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 3155786, 2897585, 2897585, 1979628, 3567233, 1800299, 1800299, 1837411, 1800299, 3567233, 3567233, 3567233, 3567233, 4869389, 2894952, 2978481, 2564854, 2336408]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 117621765, 130519585, 130519585, 188856808, 108401227, 202924354, 203618521, 203618521, 203618521, 108401227, 108401227, 108401227, 108401227, 81262503, 133696604, 129982811, 150161946, 163400214],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3333918, 2981311, 2981311, 2007246, 3637808, 1837411, 1831697, 1831697, 1831697, 3637808, 3637808, 3637808, 3637808, 4912804, 2911574, 2993094, 2567212, 2346849]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 195286040, 120767914, 226847837, 226847837, 226847837, 226847837, 120767914, 120767914, 120767914, 120767914, 83314867, 135706161, 134036984, 150560020, 164944339],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 1929627, 3245866, 1640485, 1640485, 1640485, 1640485, 3245866, 3245866, 3245866, 3245866, 4790792, 2867462, 2904102, 2560586, 2321146]⟩,
⟨45067,106260227800,11520359996,0,0,0,0,[104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 96187069, 104214393, 104214393, 170456466, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 76226123, 133179726, 129410489, 149185096, 162860960],[3783322, 3783322, 3783322, 3783322, 3783322, 3783322, 3783322, 4120436, 3783322, 3783322, 2229391, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5252719, 2922919, 3005657, 2583473, 2355825]⟩]
private theorem success : checkAll pk2_21_21_17_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_17_0 lg mn ≤ 108901196239587778 := by decide +kernel
theorem cert : Cert pk2_21_21_17_0 ![5000000000000,1490000000000,0,0] 108901196239587778 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_17_0 108901196239587778 ≤ 111247615586002199 := by decide +kernel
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
  | none => ![1036033872588,93887919877,17076297070,526271963]
  | some i => match i.val with
    | 1 => ![440467767738,128832512484,17106304006,407634555]
    | 3 => ![440467767738,128832512484,17106304006,407634555]
    | 4 => ![440467767738,128832512484,17106304006,407634555]
    | 5 => ![972853720068,93887919877,17076297070,561014815]
    | 7 => ![1014346579222,93887919877,19227679017,538197803]
    | 9 => ![917749114128,95216902537,17100539285,597781271]
    | 10 => ![1064830795628,99418893596,18889187285,510436555]
    | 12 => ![849604579222,97522802400,20530215497,648055243]
    | 13 => ![1234759589848,93887919877,17076297070,503992202]
    | 15 => ![995484981668,93887919877,17076297070,548569791]
    | 16 => ![966371896328,93898957100,17076297070,565273811]
    | 17 => ![1076556609768,93887919877,17101068729,503992202]
    | 18 => ![1025091779222,93887919877,20266623177,532288903]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 148042798, 162860960],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 2568070, 4277635, 2097685, 2097685, 2097685, 2097685, 4277635, 4277635, 4277635, 4277635, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨66736,128831732481,17105228294,135946601,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 148042798, 162860960],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 2568070, 4277635, 2097685, 2097685, 2097685, 2097685, 4277635, 4277635, 4277635, 4277635, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨66736,128831732481,17105228294,135946601,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 148042798, 162860960],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 2568070, 4277635, 2097685, 2097685, 2097685, 2097685, 4277635, 4277635, 4277635, 4277635, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 167985210, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76042796, 133179726, 129410489, 149149538, 162860960],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3396724, 3396724, 2270528, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5265395, 2922919, 3005657, 2584065, 2355825]⟩,
⟨49888,93887139874,14356990481,0,0,0,0,[108439813, 108439813, 108439813, 108439813, 108439813, 108439813, 108439813, 84598202, 120466971, 120466971, 170009449, 104294460, 195904458, 195904458, 195904458, 195904458, 104294460, 104294460, 104294460, 104294460, 76688981, 133179726, 131947907, 149274871, 163880685],[3636467, 3636467, 3636467, 3636467, 3636467, 3636467, 3636467, 4714498, 3254289, 3254289, 2236832, 3780540, 1922161, 1922161, 1922161, 1922161, 3780540, 3780540, 3780540, 3780540, 5220715, 2922919, 2949959, 2581978, 2338851]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 165296916, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75184628, 133179726, 129410489, 148983089, 162860960],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 2315277, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5324733, 2922919, 3005657, 2586835, 2355825]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 172472330, 102979864, 193435150, 193435150, 193435150, 193435150, 102979864, 102979864, 102979864, 102979864, 77475191, 135347533, 131516943, 149427364, 164006895],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 2205054, 3833406, 1951973, 1951973, 1951973, 1951973, 3833406, 3833406, 3833406, 3833406, 5166353, 2875335, 2959419, 2579440, 2336750]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 161972462, 100166280, 204705382, 204705382, 204705382, 204705382, 100166280, 100166280, 100166280, 100166280, 74123383, 135711574, 133483917, 148777251, 163468830],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 2370615, 3952294, 1822750, 1822750, 1822750, 1822750, 3952294, 3952294, 3952294, 3952294, 5404767, 2867344, 2916242, 2590262, 2345707]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 101145736, 115377671, 115377671, 180762359, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 80121566, 133179726, 129410489, 149940651, 162860960],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3910907, 3396724, 3396724, 2104970, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 4983371, 2922919, 3005657, 2570896, 2355825]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 169089281, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76395242, 133179726, 129410489, 149217898, 162860960],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3396724, 3396724, 2252149, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5241026, 2922919, 3005657, 2582927, 2355825]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 167668988, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75941850, 133179726, 129410489, 149129959, 162860960],[3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 4928618, 3397829, 3397829, 2275791, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5272375, 2922919, 3005657, 2584391, 2355825]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 173044389, 96554422, 181365739, 181365739, 181365739, 181365739, 96554423, 96554422, 96554422, 96554422, 77657806, 133179726, 129410489, 149462783, 162860960],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3396724, 3396724, 2198148, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5153726, 2922919, 3005657, 2578850, 2355825]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 170533660, 105460658, 202924354, 202924354, 202924354, 202924354, 105460658, 105460658, 105460658, 105460658, 76856322, 133179726, 133173077, 149307328, 163907548],[3596542, 3596542, 3596542, 3596542, 3596542, 3596542, 3596542, 4666540, 3222139, 3222139, 2228459, 3740008, 1837411, 1837411, 1837411, 1837411, 3740008, 3740008, 3740008, 3740008, 5209145, 2922919, 2923065, 2581438, 2338404]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 171067474, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 77026728, 133179726, 129410489, 149340380, 162860960],[3555887, 3555887, 3555887, 3555887, 3555887, 3555887, 3555887, 4617703, 3396724, 3396724, 2222015, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5197362, 2922919, 3005657, 2580888, 2355825]⟩]
private theorem success : checkAll pk2_21_21_21_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_21_0 lg mn ≤ 102434721707067266 := by decide +kernel
theorem cert : Cert pk2_21_21_21_0 ![5000000000000,1490000000000,0,0] 102434721707067266 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_21_0 102434721707067266 ≤ 104781141053481687 := by decide +kernel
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
  | none => ![960284680131,102964517903,17100209986,569343367]
  | some i => match i.val with
    | 1 => ![440467756695,128832512484,17106304006,407634407]
    | 3 => ![440467756695,128832512484,17106304006,407634555]
    | 4 => ![440467756695,128832512484,17106304006,407634555]
    | 5 => ![972853704091,93887919877,17076297045,561014815]
    | 7 => ![1018194168180,94409835093,19128288351,536081995]
    | 9 => ![917749098151,95216902537,17100539285,597781271]
    | 10 => ![1064830779651,99418893596,18889187285,510436555]
    | 12 => ![849604568180,97522802400,20530231631,648055243]
    | 13 => ![1234759573871,93887919877,17076297045,503992202]
    | 15 => ![995484965691,93887919877,17076297045,548569791]
    | 16 => ![966371880351,93898957100,17076297045,565273811]
    | 17 => ![1076556593791,93887919877,17101068729,503992202]
    | 18 => ![1025091768180,93887919877,21043113055,532288903]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336739, 133179726, 129410489, 154348225, 169722927],[6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 7499152, 5208821, 5208821, 2568070, 4277635, 2097685, 2097685, 2097685, 2097685, 4277635, 4277635, 4277635, 4277635, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 154348225, 169722927],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 2568070, 4277635, 2097685, 2097685, 2097685, 2097685, 4277635, 4277635, 4277635, 4277635, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 154348225, 169722927],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 2568070, 4277635, 2097685, 2097685, 2097685, 2097685, 4277635, 4277635, 4277635, 4277635, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 167985210, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76042796, 133179726, 129410489, 155454965, 169722927],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3396724, 3396724, 2270528, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5265395, 2922919, 3005657, 2479105, 2241602]⟩,
⟨49888,94409055090,14243918521,0,0,0,0,[108851148, 108851148, 108851148, 108851148, 108851148, 108851148, 108851148, 84887062, 120878305, 120878305, 170197156, 103936882, 195232791, 195232791, 195232791, 195232791, 103936882, 103936882, 103936882, 103936882, 76748902, 133543262, 131830682, 155591920, 170752271],[3622171, 3622171, 3622171, 3622171, 3622171, 3622171, 3622171, 4697325, 3242777, 3242777, 2233708, 3792967, 1930270, 1930270, 1930270, 1930270, 3792967, 3792967, 3792967, 3792967, 5216572, 2914940, 2952532, 2476825, 2225820]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 165296916, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75184628, 133179726, 129410489, 155288516, 169722927],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 2315277, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5324733, 2922919, 3005657, 2481876, 2241602]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 172472330, 102979864, 193435150, 193435150, 193435150, 193435150, 102979864, 102979864, 102979864, 102979864, 77475191, 135347533, 131516943, 155732791, 170868862],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 2205054, 3833406, 1951973, 1951973, 1951973, 1951973, 3833406, 3833406, 3833406, 3833406, 5166353, 2875335, 2959419, 2474480, 2224412]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 161972462, 100166280, 204705382, 204705382, 202924354, 204705382, 100166280, 100166280, 100166280, 100166280, 74123383, 135711574, 133483917, 155082678, 170330797],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 2370615, 3952294, 1822750, 1822750, 1837411, 1822750, 3952294, 3952294, 3952294, 3952294, 5404767, 2867344, 2916242, 2485302, 2231483]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 101145736, 115377671, 115377671, 173044389, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 80121566, 133179726, 129410489, 156246078, 169722927],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3910907, 3396724, 3396724, 2198148, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 4983371, 2922919, 3005657, 2465936, 2241602]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 169089281, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76395242, 133179726, 129410489, 155523325, 169722927],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3396724, 3396724, 2252149, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5241026, 2922919, 3005657, 2477967, 2241602]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 167668988, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 75941850, 133179727, 129410489, 155435386, 169722927],[3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 4928618, 3397829, 3397829, 2275791, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5272375, 2922919, 3005657, 2479431, 2241602]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 173044389, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 77657806, 133179726, 129410489, 155768210, 169722927],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3396724, 3396724, 2198148, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5153726, 2922919, 3005657, 2473891, 2241602]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 170533660, 105460658, 170456466, 208170795, 208170795, 208170795, 105460658, 105460658, 105460658, 105460658, 76856322, 133179726, 134088730, 155612755, 170769515],[3596542, 3596542, 3596542, 3596542, 3596542, 3596542, 3596542, 4666540, 3222139, 3222139, 2228459, 3740008, 2229391, 1794225, 1794225, 1794225, 3740008, 3740008, 3740008, 3740008, 5209145, 2922919, 2902966, 2476479, 2225612]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660273, 102660274, 102660274, 102660274, 102660274, 102660274, 102660274, 80539507, 114687431, 114687431, 167372030, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75847054, 133179726, 129410489, 155416999, 169722927],[3846910, 3846910, 3846910, 3846910, 3846910, 3846910, 3846910, 4955786, 3419330, 3419330, 2280735, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5278930, 2922919, 3005657, 2479737, 2241602]⟩]
private theorem success : checkAll pk2_21_21_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_4_0 lg mn ≤ 105278534798014403 := by decide +kernel
theorem cert : Cert pk2_21_21_4_0 ![5000000000000,1490000000000,0,0] 105278534798014403 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_4_0 105278534798014403 ≤ 107653555153445294 := by decide +kernel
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
  | none => ![1394322069205,103712360833,18831970939,512607715]
  | some i => match i.val with
    | 1 => ![440467563418,121053098501,18861978427,406356277]
    | 3 => ![415724972652,121053098501,18861978427,430886211]
    | 4 => ![415724972652,121053098501,18861978427,430886211]
    | 5 => ![1429347224025,104121382481,18831970939,499045439]
    | 7 => ![1448792033125,104165400827,18831970939,498110079]
    | 9 => ![1329850782685,103810050413,18831970939,539582195]
    | 10 => ![1564293239105,106261007803,18831970939,458103017]
    | 12 => ![1446249161265,104389369033,20935888469,493350843]
    | 13 => ![1589221726045,103908820083,18831970939,503562251]
    | 15 => ![1485477122785,105011343690,18831970939,480134295]
    | 16 => ![1651501064305,108029643115,19881814639,428847025]
    | 17 => ![1604608401665,107003070172,19317299539,441238337]
    | 18 => ![1736394780105,109888119938,24991997973,406410844]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 155837848, 96372540, 200339273, 200339273, 200339273, 200339273, 96372540, 96372540, 96372540, 96372540, 70722064, 137165291, 133283254, 159667295, 175429710],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 2472732, 4112599, 1868620, 1868620, 1868620, 1868620, 4112599, 4112599, 4112599, 4112599, 5675414, 2835434, 2920647, 2408987, 2169350]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626069, 200339273, 200339273, 200339273, 200339273, 95626069, 95626069, 95626069, 95626069, 70336739, 137165290, 133283254, 159592557, 175429710],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 2492824, 4144141, 1868620, 1868620, 1868620, 1868620, 4144141, 4144141, 4144141, 4144141, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626069, 95626069, 95626069, 95626069, 70336738, 137165291, 133283254, 159592557, 175429710],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 2492824, 4144141, 1868620, 1868620, 1868620, 1868620, 4144141, 4144141, 4144141, 4144141, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 170456466, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 78533092, 137165291, 133283254, 161182312, 175429710],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3675792, 3371924, 3371924, 2229391, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5093205, 2835434, 2920647, 2383768, 2169350]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 181255279, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 78835914, 137165290, 133283254, 161241047, 175429710],[3365604, 3365604, 3365604, 3365604, 3365604, 3365604, 3365604, 3625056, 3327658, 3327658, 2099019, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5072266, 2835434, 2920647, 2382790, 2169350]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 175452703, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 76983593, 137165291, 133283254, 160881773, 175429710],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 2169072, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5200344, 2835434, 2920647, 2388771, 2169350]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 186890028, 106655440, 200339273, 200339273, 200339273, 170456466, 106655440, 106655440, 106655440, 106655440, 80634660, 137165290, 133283254, 161589930, 175429710],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3339022, 3064722, 3064722, 2030991, 3698483, 1868620, 1868620, 1868620, 2229391, 3698483, 3698483, 3698483, 3698483, 4950129, 2835434, 2920647, 2376983, 2169350]⟩,
⟨51784,104388589030,12594097761,0,0,0,0,[117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 108577229, 117638579, 117638579, 181131222, 112014354, 214557080, 214557080, 214557080, 214557080, 112014354, 112014354, 112014354, 112014354, 78796312, 137727202, 135764664, 161233366, 176787725],[3333447, 3333447, 3333447, 3333447, 3333447, 3333447, 3333447, 3631691, 3333447, 3333447, 2100516, 3512233, 1741656, 1741656, 1741656, 1741656, 3512233, 3512233, 3512233, 3512233, 5075005, 2823099, 2866178, 2382918, 2152955]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240336, 127240336, 170456466, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 81022884, 137165291, 133283254, 161665229, 175429710],[3402443, 3402443, 3402443, 3402443, 3402443, 3402443, 3402443, 3703197, 3064722, 3064722, 2229391, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 4927049, 2835434, 2920647, 2375730, 2169350]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 170456466, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79407223, 137165291, 133283254, 161351858, 175429710],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3529336, 3244146, 3244146, 2229391, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5032764, 2835434, 2920647, 2380946, 2169350]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 191144490, 110431857, 207432812, 207432812, 207432812, 207432812, 110431857, 110431857, 110431857, 110431857, 81992786, 138439373, 134521277, 161853350, 176596203],[2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 3155786, 2897585, 2897585, 1979628, 3567233, 1800299, 1800299, 1800299, 1800299, 3567233, 3567233, 3567233, 3567233, 4869389, 2807467, 2893471, 2372598, 2155267]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519584, 130519584, 130519584, 130519584, 130519584, 130519585, 120466049, 130519585, 130519585, 188856808, 108401227, 203618521, 203618521, 203618521, 203618521, 108401227, 108401227, 108401227, 108401227, 81262503, 137754282, 133855576, 161711706, 175968964],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3254315, 2981311, 2981311, 2007246, 3637808, 1831697, 1831697, 1831697, 1831697, 3637808, 3637808, 3637808, 3637808, 4912804, 2822505, 2908084, 2374956, 2162840]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 170456466, 120767914, 241963226, 241963226, 241963226, 241963226, 120767914, 120767914, 120767914, 120767914, 83314867, 142291121, 140547812, 162109780, 177513089],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 2229391, 3245866, 1516062, 1516062, 1516062, 1516062, 3245866, 3245866, 3245866, 3245866, 4790792, 2722918, 2761185, 2368330, 2144198]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 170456466, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 77987628, 137165290, 133283254, 161076515, 175429710],[3463561, 3463561, 3463561, 3463561, 3463561, 3463561, 3463561, 3792967, 3463561, 3463561, 2229391, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5130921, 2835434, 2920647, 2385529, 2169350]⟩]
private theorem success : checkAll pk2_21_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_5_0_0 lg mn ≤ 113220761448805854 := by decide +kernel
theorem cert : Cert pk2_21_5_0_0 ![5000000000000,1490000000000,0,0] 113220761448805854 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_5_0_0 113220761448805854 ≤ 115595781804236745 := by decide +kernel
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
  | none => ![960284814465,102964517903,17100209986,569343367]
  | some i => match i.val with
    | 1 => ![440467522995,128832512484,17106304006,407634555]
    | 3 => ![440467522995,128832512484,17106304006,407634555]
    | 4 => ![440467522995,128832512484,17106304006,407634555]
    | 5 => ![972853507365,93887919877,17076296519,561014815]
    | 7 => ![1018194334479,94409835093,19128302033,536081995]
    | 9 => ![917748901425,95216902537,17100539285,597781271]
    | 10 => ![1064830734479,99418893596,18889187285,510436555]
    | 12 => ![849604334479,97522802400,20530245313,648055243]
    | 13 => ![1234759708205,93887919877,17076296519,503991993]
    | 15 => ![995484768965,93887919877,17076296519,548569791]
    | 16 => ![966371683625,93898957100,17076296519,565273811]
    | 17 => ![1076556728125,93887919877,17101068729,503991993]
    | 18 => ![1025091934479,93887919877,20266652993,532288903]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 137165290, 133283254, 159592557, 175429710],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 2568070, 4277635, 2097685, 2097685, 2097685, 2097685, 4277635, 4277635, 4277635, 4277635, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,128831732481,17105228294,135946601,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 137165290, 133283254, 159592557, 175429710],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 2568070, 4277635, 2097685, 2097685, 2097685, 2097685, 4277635, 4277635, 4277635, 4277635, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,128831732481,17105228294,135946601,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 137165290, 133283254, 159592557, 175429710],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 2568070, 4277635, 2097685, 2097685, 2097685, 2097685, 4277635, 4277635, 4277635, 4277635, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 167985210, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76042796, 137165290, 133283254, 160699297, 175429710],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3396724, 3396724, 2270528, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5265395, 2835434, 2920647, 2391808, 2169350]⟩,
⟨49888,94409055090,14243918521,0,0,0,0,[108851148, 108851148, 108851148, 108851148, 108851148, 108851148, 108851148, 84887062, 120878305, 120878305, 170197156, 103936882, 195232791, 195232791, 195232791, 195232791, 103936882, 103936882, 103936882, 103936882, 76748902, 137598476, 135703447, 160836253, 176459055],[3622171, 3622171, 3622171, 3622171, 3622171, 3622171, 3622171, 4697325, 3242777, 3242777, 2233708, 3792967, 1930270, 1930270, 1930270, 1930270, 3792967, 3792967, 3792967, 3792967, 5216572, 2825925, 2867522, 2389529, 2156923]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 165296916, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75184628, 137165291, 133283254, 160532848, 175429710],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 2315277, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5324733, 2835434, 2920647, 2394579, 2169350]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 172472330, 102979864, 193435150, 193435150, 193435150, 193435150, 102979864, 102979864, 102979864, 102979864, 77475191, 139333097, 135389708, 160977123, 176575646],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 2205054, 3833406, 1951973, 1951973, 1951973, 1951973, 3833406, 3833406, 3833406, 3833406, 5166353, 2787849, 2874409, 2387184, 2155515]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 161972462, 100166280, 204705382, 204705382, 202924354, 204705382, 100166280, 100166280, 100166280, 100166280, 74123383, 140138415, 137356682, 160327010, 176037580],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 2370615, 3952294, 1822750, 1822750, 1837411, 1822750, 3952294, 3952294, 3952294, 3952294, 5404767, 2770172, 2831232, 2398005, 2162011]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 101145736, 115377671, 115377671, 173044389, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 80121566, 137165290, 133283254, 161490411, 175429710],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3910907, 3396724, 3396724, 2198148, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 4983371, 2835434, 2920647, 2378640, 2169350]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 169089281, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76395242, 137165290, 133283254, 160767657, 175429710],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3396724, 3396724, 2252149, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5241026, 2835434, 2920647, 2390670, 2169350]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 167668988, 96554422, 170456466, 170456466, 170456466, 181365739, 96554422, 96554422, 96554422, 96554422, 75941850, 137165290, 133283254, 160679718, 175429710],[3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 4928618, 3397829, 3397829, 2275791, 4104913, 2229391, 2229391, 2229391, 2097685, 4104913, 4104913, 4104913, 4104913, 5272375, 2835434, 2920647, 2392134, 2169350]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 173044389, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 77657806, 137165291, 133283254, 161012543, 175429710],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3396724, 3396724, 2198148, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5153726, 2835434, 2920647, 2386594, 2169350]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 170533660, 105460658, 202924354, 202924354, 202924354, 202924354, 105460658, 105460658, 105460658, 105460658, 76856322, 137165290, 137045842, 160857088, 176476299],[3596542, 3596542, 3596542, 3596542, 3596542, 3596542, 3596542, 4666540, 3222139, 3222139, 2228459, 3740008, 1837411, 1837411, 1837411, 1837411, 3740008, 3740008, 3740008, 3740008, 5209145, 2835434, 2838056, 2389182, 2156715]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274, 102660274, 102660274, 102660273, 102660273, 102660274, 102660274, 80539507, 114687431, 114687431, 167372030, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75847054, 137165290, 133283254, 160661332, 175429710],[3846910, 3846910, 3846910, 3846910, 3846910, 3846910, 3846910, 4955786, 3419330, 3419330, 2280735, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5278930, 2835434, 2920647, 2392440, 2169350]⟩]
private theorem success : checkAll pk2_21_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_5_4_0 lg mn ≤ 107353998711355437 := by decide +kernel
theorem cert : Cert pk2_21_5_4_0 ![5000000000000,1490000000000,0,0] 107353998711355437 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_5_4_0 107353998711355437 ≤ 109729019066786328 := by decide +kernel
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
  | none => ![2741456837921,127666532848,22525915595,392889818]
  | some i => match i.val with
    | 1 => ![440467756696,128052435361,17282353443,406356360]
    | 3 => ![440467756696,128052435361,17282353443,406356360]
    | 4 => ![440467756696,128052435361,17282353443,406356360]
    | 5 => ![2523622856372,126578524275,20890235531,449738316]
    | 7 => ![2563325637921,126609976304,21062257419,443759648]
    | 9 => ![2300708837921,126578524275,20890235531,451543211]
    | 10 => ![2761396837921,127931306981,22689756827,387195544]
    | 12 => ![2705540037921,132031275742,26996592795,379835583]
    | 13 => ![2703172254192,126578524275,20890235531,449738316]
    | 15 => ![2681043237921,126864327764,22029513355,410142498]
    | 16 => ![3259464837921,140636470382,26782256633,311181787]
    | 17 => ![2891424557292,129657889945,23758161355,354414987]
    | 18 => ![3531714037921,140270261310,33255488299,284174747]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 154348225, 169722927],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,128051655358,17281277731,135946601,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 154348225, 169722927],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,128051655358,17281277731,135946601,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 154348225, 169722927],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨53888,126577744272,9291206872,0,0,0,0,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 168129387, 107168382, 191334453, 191334453, 191334453, 170456466, 107168382, 107168382, 107168382, 107168382, 80996982, 123213799, 124016971, 157062524, 171969416],[2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2268128, 3680656, 1977334, 1977334, 1977334, 2229391, 3680656, 3680656, 3680656, 3680656, 4928589, 3177413, 3154935, 2452346, 2211126]⟩,
⟨49888,126609196301,7267817889,0,0,0,0,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 169291694, 107787165, 193538701, 170456466, 193538701, 170456466, 107787165, 107787165, 107787165, 107787165, 81615292, 123245079, 124219827, 157182450, 172068673],[2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2248780, 3659150, 1950723, 2229391, 1950723, 2229391, 3659150, 3659150, 3659150, 3659150, 4891831, 3176538, 3149257, 2450349, 2209927]⟩,
⟨53272,126577744272,10488071932,0,0,0,0,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 157254466, 107168383, 178958585, 170456466, 170456466, 170456466, 107168382, 107168383, 107168383, 107168383, 77525448, 123213798, 124016971, 156389189, 171412131],[3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 2449151, 3680656, 2126746, 2229391, 2229391, 2229391, 3680656, 3680656, 3680656, 3680656, 5162878, 3177413, 3154935, 2463554, 2217854]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 179729250, 113641480, 202924354, 204535319, 204535319, 204535319, 113641480, 113641480, 113641480, 113641480, 84699935, 124559219, 126139048, 157780744, 172563851],[2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2117442, 3455682, 1837411, 1824150, 1824150, 1824150, 3455682, 3455682, 3455682, 3455682, 4708450, 3139759, 3095544, 2440390, 2203949]⟩,
⟨51784,132030495739,6426599530,0,0,0,0,[150207608, 150207608, 150207608, 150207608, 150207608, 150207608, 150207608, 150207608, 150207608, 150207608, 177004260, 129133696, 201434229, 170456466, 170456466, 201434229, 129133696, 129133696, 129133696, 129133696, 83830053, 128636875, 131217864, 157612023, 172424209],[2566452, 2566452, 2566452, 2566452, 2566452, 2566452, 2566452, 2566452, 2566452, 2566452, 2150341, 3011732, 1855401, 2229391, 2229391, 1855401, 3011732, 3011732, 3011732, 3011732, 4760164, 3025637, 2965984, 2443199, 2205635]⟩,
⟨46746,126577744272,5242541377,0,0,0,0,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 168129387, 107168382, 201302772, 201302772, 201302772, 201302772, 107168382, 107168382, 107168382, 107168382, 83793178, 123213798, 124016971, 157604871, 172418289],[2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2268128, 3680656, 1856988, 1856988, 1856988, 1856988, 3680656, 3680656, 3680656, 3680656, 4762356, 3177413, 3154935, 2443318, 2205706]⟩,
⟨49416,126863547761,7066962792,0,0,0,0,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 175809188, 111266502, 200074213, 200074213, 200074213, 200074213, 111266502, 111266502, 111266502, 111266502, 83448558, 123498047, 125360459, 157538028, 172362967],[2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2164769, 3538225, 1871820, 1871820, 1871820, 1871820, 3538225, 3538225, 3538225, 3538225, 4782844, 3169458, 3117334, 2444431, 2206374]⟩,
⟨48940,140635690379,4949203965,0,0,0,0,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 204027618, 128362692, 232187326, 232187326, 232187326, 170456466, 128362692, 128362692, 128362692, 128362692, 92456553, 134779623, 130965106, 159285208, 173809021],[2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 1828329, 3033311, 1596533, 1596533, 1596533, 2229391, 3033311, 3033311, 3033311, 3033311, 4296520, 2887801, 2971532, 2415347, 2188916]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 186072685, 117484662, 211754269, 170456466, 211754269, 211754269, 117484662, 117484662, 117484662, 117484662, 86724910, 126276406, 127398959, 158173506, 172888920],[2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2040859, 3337755, 1764727, 2229391, 1764727, 1764727, 3337755, 3337755, 3337755, 3337755, 4588066, 3091700, 3060283, 2433852, 2200025]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 217309356, 151647709, 247302197, 247302197, 247302197, 247302197, 151647709, 151647709, 151647709, 151647709, 96696400, 134524543, 138598637, 160107564, 174489644],[1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1719001, 2542480, 1472115, 1472115, 1472115, 1472115, 2542480, 2542480, 2542480, 2542480, 4098914, 2893400, 2803971, 2401658, 2180699]⟩,
⟨65075,127665752845,21991140892,0,0,0,0,[152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201662, 152201661, 152201661, 152201661, 170456466, 113052122, 203428282, 203428282, 203428282, 203428282, 113052122, 113052122, 113052122, 113052122, 84389402, 124295886, 125945839, 157720513, 172514001],[2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2229391, 3476165, 1833263, 1833263, 1833263, 1833263, 3476165, 3476165, 3476165, 3476165, 4726911, 3147129, 3100951, 2441393, 2204551]⟩]
private theorem success : checkAll pk2_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_16_0_0 lg mn ≤ 125937466097537768 := by decide +kernel
theorem cert : Cert pk2_24_16_0_0 ![5000000000000,1490000000000,0,0] 125937466097537768 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_16_0_0 125937466097537768 ≤ 128467306996857813 := by decide +kernel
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
  | none => ![2741456837922,127666532848,22525914988,402781389]
  | some i => match i.val with
    | 1 => ![440467756697,128052435361,17282353443,406357017]
    | 3 => ![440467756697,128052435361,17282353443,406357017]
    | 4 => ![440467756697,128052435361,17282353443,406357017]
    | 5 => ![2523622856373,126256284975,20890235772,462634067]
    | 7 => ![2563325637922,126427558733,21062256812,455362865]
    | 9 => ![2300708837922,126256284975,20890235772,462634067]
    | 10 => ![2761396837922,127931306981,22689757068,391547340]
    | 12 => ![2701315237922,132207707891,27047689282,380413523]
    | 13 => ![3398562791013,126256284975,20890567681,462634067]
    | 15 => ![2681043237922,127390609980,22029512748,414494220]
    | 16 => ![3259464837922,135410172178,26782256634,311181787]
    | 17 => ![2891424557293,129657889945,23758161596,354414268]
    | 18 => ![3531714037922,140270261310,30192786042,284174747]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2862185,100334165,3945200,[90219103, 90219102, 90219103, 90219103, 90219103, 90219103, 90219103, 90219103, 90219103, 90219103, 79277319, 82394001, 90219103, 90219103, 90219103, 90219103, 82394001, 82394001, 82394001, 82394001, 60353501, 103358206, 100432974, 154348225, 169722927],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 5041746, 4845537, 4409481, 4409481, 4409481, 4409481, 4845537, 4845537, 4845537, 4845537, 6686174, 3817419, 3941025, 2497528, 2241602]⟩,
⟨66736,128051655358,17281277731,135946600,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394001, 90219102, 90219102, 90219102, 90219102, 82394001, 82394001, 82394001, 82394001, 60353500, 103358206, 100432974, 154348225, 169722927],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 5041746, 4845537, 4409481, 4409481, 4409481, 4409481, 4845537, 4845537, 4845537, 4845537, 6686174, 3817419, 3941025, 2497528, 2241602]⟩,
⟨66736,128051655358,17281277731,135946600,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 103358206, 100432974, 154348225, 169722927],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 5041746, 4845537, 4409481, 4409481, 4409481, 4409481, 4845537, 4845537, 4845537, 4845537, 6686174, 3817419, 3941025, 2497528, 2241602]⟩,
⟨53888,126255504972,9362690618,0,0,0,0,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 123115537, 95481128, 140107832, 140107832, 140107832, 140107832, 95481128, 95481128, 95481128, 95481128, 74347704, 103936882, 104723330, 157062524, 171969416],[2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 3180163, 4150265, 2770843, 2770843, 2770843, 2770843, 4150265, 4150265, 4150265, 4150265, 5386918, 3792967, 3765634, 2452346, 2211126]⟩,
⟨49888,126426778730,7307338316,0,0,0,0,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 125052454, 96099911, 142312080, 142312080, 142312080, 142312080, 96099911, 96099911, 96099911, 96099911, 74966014, 104264280, 104926185, 157182450, 172068673],[2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 3125955, 4124119, 2722458, 2722458, 2722458, 2722458, 4124119, 4124119, 4124119, 4124119, 5339849, 3781589, 3758584, 2450349, 2209927]⟩,
⟨53272,126255504972,10556004136,0,0,0,0,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 112240616, 95481128, 127731964, 127731964, 127731964, 127731964, 95481128, 95481128, 95481128, 95481128, 70876170, 103936882, 104723330, 156389189, 171412131],[3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3504369, 4150265, 3050963, 3050963, 3050963, 3050963, 4150265, 4150265, 4150265, 4150265, 5663151, 3792967, 3765634, 2463554, 2217854]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 134715400, 101532693, 153308698, 153308698, 153308698, 153308698, 101532693, 101532693, 101532693, 101532693, 78050657, 107138773, 106845407, 157780744, 172563851],[2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2889210, 3894556, 2514832, 2514832, 2514832, 2514832, 3894556, 3894556, 3894556, 3894556, 5126563, 3681685, 3691881, 2440390, 2203949]⟩,
⟨51784,132206927888,6387233759,0,0,0,0,[149973054, 149973054, 149973054, 149973054, 149973054, 149973054, 149973054, 149973054, 149973054, 149973054, 131784303, 112880760, 149973054, 149973054, 149973054, 149973054, 112880760, 112880760, 112880760, 112880760, 77114981, 115246158, 111984474, 157599261, 172413647],[2570357, 2570357, 2570357, 2570357, 2570357, 2570357, 2570357, 2570357, 2570357, 2570357, 2953550, 3482121, 2570357, 2570357, 2570357, 2570357, 3482121, 3482121, 3482121, 3482121, 5191260, 3400404, 3513272, 2443411, 2205763]⟩,
⟨46746,126255504972,5312013025,0,0,0,0,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 165799705, 95481128, 179349687, 179349687, 179349687, 179349687, 95481128, 95481128, 95481128, 95481128, 87973507, 103936882, 104723330, 159705368, 173765395],[2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2306907, 4150265, 2122025, 2122025, 2122025, 2122025, 4150265, 4150265, 4150265, 4150265, 4522853, 3792967, 3765634, 2408353, 2189443]⟩,
⟨49416,127389829977,6953602076,0,0,0,0,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 130795338, 99579248, 148847592, 148847592, 148847592, 148847592, 99579248, 99579248, 99579248, 99579248, 76799280, 106105203, 106066817, 157538028, 172362967],[2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2975258, 3977099, 2589091, 2589091, 2589091, 2589091, 3977099, 3977099, 3977099, 3977099, 5213089, 3717607, 3718941, 2444431, 2206374]⟩,
⟨48940,135409392175,6036331569,0,0,0,0,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 159013768, 116675438, 180960705, 180960705, 180960705, 180960705, 116675438, 116675438, 116675438, 116675438, 85807275, 114924031, 111671464, 159285208, 173809021],[2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2419866, 3360403, 2102575, 2102575, 2102575, 2102575, 3360403, 3360403, 3360403, 3360403, 4642619, 3411107, 3524150, 2415347, 2188916]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 141058835, 105797408, 160527648, 160527648, 160527648, 160527648, 105797408, 105797408, 105797408, 105797408, 80075632, 110439226, 108105318, 158173506, 172888920],[2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2749968, 3728304, 2394666, 2394666, 2394666, 2394666, 3728304, 3728304, 3728304, 3728304, 4986547, 3566977, 3648092, 2433852, 2200025]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 172295506, 128943529, 170456466, 196075576, 170456466, 196075576, 128943529, 128943529, 128943529, 128943529, 90047122, 119063023, 115693315, 160107564, 174489644],[1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 2207189, 3017055, 2229391, 1920095, 2229391, 1920095, 3017055, 3017055, 3017055, 3017055, 4418163, 3293581, 3387890, 2401658, 2180699]⟩,
⟨65075,127665752845,21991140892,0,0,0,0,[152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201662, 152201662, 152201662, 152201661, 133742625, 100576110, 152201661, 152201661, 152201661, 152201661, 100576110, 100576110, 100576110, 100576110, 77740124, 106632644, 106652197, 157720513, 172514001],[2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2910563, 3934977, 2533259, 2533259, 2533259, 2533259, 3934977, 3934977, 3934977, 3934977, 5148034, 3699276, 3698596, 2441393, 2204551]⟩]
private theorem success : checkAll pk2_24_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_24_8_0 lg mn ≤ 121813894913054779 := by decide +kernel
theorem cert : Cert pk2_24_24_8_0 ![5000000000000,1490000000000,0,0] 121813894913054779 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_24_8_0 121813894913054779 ≤ 124343735812374824 := by decide +kernel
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
  | none => ![2741457004220,127666532848,22525863988,400383534]
  | some i => match i.val with
    | 1 => ![440467522995,128052435361,17282353443,410155367]
    | 3 => ![440467522995,128052435361,17282353443,410155367]
    | 4 => ![440467522995,128052435361,17282353443,410155367]
    | 5 => ![2523623004220,126841739083,20890249677,458609390]
    | 7 => ![2563325804220,126870199773,21062270717,451340524]
    | 9 => ![2300708705606,126841739083,21132177293,458609390]
    | 10 => ![2761397004220,127931306981,22689710238,391547374]
    | 12 => ![2688462204220,132744461519,27203139885,382171467]
    | 13 => ![3398562925346,126841739083,20890568055,458609390]
    | 15 => ![2681043404220,127354142392,22029466354,414491346]
    | 16 => ![3259465004220,135410172178,26782267309,311181787]
    | 17 => ![2891424604220,129657889945,23758174653,354414302]
    | 18 => ![3531713933106,140270261310,31732302797,284174747]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,128051655358,17281277731,135946601,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449475, 116068829, 159592557, 175429710],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,128051655358,17281277731,135946601,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨53888,126840959080,9232816787,0,0,0,0,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140695712, 101767890, 160114408, 160114408, 160114408, 160114408, 101767890, 101767890, 101767890, 101767890, 78405250, 120644477, 120359185, 162306856, 177676200],[2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2757939, 3884618, 2401544, 2401544, 2401544, 2401544, 3884618, 3884618, 3884618, 3884618, 5102045, 3249321, 3257305, 2365049, 2142228]⟩,
⟨49888,126869419770,7211440959,0,0,0,0,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142632629, 102386673, 162318656, 162318656, 162318656, 162318656, 102386673, 102386673, 102386673, 102386673, 79023560, 120684497, 120562040, 162426783, 177775457],[2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2715422, 3858471, 2364853, 2364853, 2364853, 2364853, 3858471, 3858471, 3858471, 3858471, 5059292, 3248201, 3251628, 2363053, 2141030]⟩,
⟨53272,126840959080,10432582854,0,0,0,0,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 129820791, 101767890, 147738540, 147738540, 147738540, 147738540, 101767890, 101767890, 101767890, 101767890, 74933716, 120644477, 120644477, 161633522, 177118914],[3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 2996650, 3884618, 2607552, 2607552, 2607552, 2607552, 3884618, 3884618, 3884618, 3884618, 5342082, 3249321, 3249321, 2376257, 2148956]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 152295576, 108240988, 173315274, 173315274, 173315274, 173315274, 108240988, 108240988, 108240988, 108240988, 82108203, 122176577, 122176577, 163025077, 178270635],[2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2531696, 3643377, 2194877, 2194877, 2194877, 2194877, 3643377, 3643377, 3643377, 3643377, 4862527, 3206442, 3206442, 2353094, 2135052]⟩,
⟨51784,132743681516,6267472590,0,0,0,0,[149259477, 149259477, 149259477, 149259477, 149259477, 149259477, 149259477, 149259477, 149259477, 149259477, 148737444, 124476130, 169266052, 169266052, 169266052, 169266052, 124476130, 124476130, 124476130, 124476130, 80972363, 128944614, 127803631, 162804770, 178088298],[2582235, 2582235, 2582235, 2582235, 2582235, 2582235, 2582235, 2582235, 2582235, 2582235, 2590924, 3142084, 2249207, 2249207, 2249207, 2249207, 3142084, 3142084, 3142084, 3142084, 4930053, 3017024, 3048957, 2356761, 2137253]⟩,
⟨46746,126840959080,5185794834,0,0,0,0,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 183379880, 101767890, 191158605, 170456466, 191158605, 191158605, 101767890, 101767890, 101767890, 101767890, 92031053, 120644477, 120359185, 164949701, 179472179],[2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2073369, 3884618, 1979457, 2229391, 1979457, 1979457, 3884618, 3884618, 3884618, 3884618, 4318002, 3249321, 3257305, 2321056, 2120546]⟩,
⟨49416,127353362389,6961457161,0,0,0,0,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148375513, 105866010, 168854168, 168854168, 168854168, 168854168, 105866010, 105866010, 105866010, 105866010, 80856826, 121364995, 121364995, 162782361, 178069751],[2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2596949, 3725920, 2256063, 2256063, 2256063, 2256063, 3725920, 3725920, 3725920, 3725920, 4936921, 3229156, 3229156, 2357134, 2137477]⟩,
⟨48940,135409392175,6036331569,0,0,0,0,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 176593944, 122962200, 200967281, 200967281, 200967281, 200967281, 122962200, 122962200, 122962200, 122962200, 89864821, 131015299, 127307319, 164529541, 179515805],[2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2155294, 3184455, 1861038, 1861038, 1861038, 1861038, 3184455, 3184455, 3184455, 3184455, 4427367, 2970430, 3062847, 2328050, 2120019]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648, 160527649, 160527649, 160527649, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 158639011, 112084170, 180534224, 170456466, 180534224, 180534224, 112084170, 112084170, 112084170, 112084170, 84133178, 124604419, 123741172, 163417838, 178595704],[2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2426104, 3509807, 2107724, 2229391, 2107724, 2107724, 3509807, 3509807, 3509807, 3509807, 4742143, 3138494, 3162653, 2346556, 2131127]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 189875681, 140768083, 216082152, 216082152, 216082152, 216082152, 140768083, 140768083, 140768083, 140768083, 94104668, 135268442, 133144625, 165351897, 180196427],[1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1994946, 2756350, 1729102, 1729102, 1729102, 1729102, 2756350, 2756350, 2756350, 2756350, 4213312, 2877071, 2923690, 2314362, 2111802]⟩,
⟨65075,127665752845,21991140892,0,0,0,0,[152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 151322800, 107326459, 170456466, 172208237, 172208237, 172208237, 107326459, 107326459, 107326459, 107326459, 81797670, 121804264, 121804264, 162964846, 178220785],[2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2547889, 3675162, 2229391, 2208242, 2208242, 2208242, 3675162, 3675162, 3675162, 3675162, 4880989, 3216862, 3216862, 2354096, 2135654]⟩]
private theorem success : checkAll pk2_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_8_0_0 lg mn ≤ 126078097324296819 := by decide +kernel
theorem cert : Cert pk2_24_8_0_0 ![5000000000000,1490000000000,0,0] 126078097324296819 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_8_0_0 126078097324296819 ≤ 128607938223616864 := by decide +kernel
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
  | none => ![2741457004220,127666532848,22525864136,395550264]
  | some i => match i.val with
    | 1 => ![440467522996,128052435361,17282353443,406359603]
    | 3 => ![440467522996,128052435361,17282353443,406359603]
    | 4 => ![440467522996,128052435361,17282353443,406359603]
    | 5 => ![2523623004220,126139608278,20890183532,460352064]
    | 7 => ![2563325804220,126310882035,21062206000,453083476]
    | 9 => ![2300708705606,126139608278,20890183532,460352064]
    | 10 => ![2761397004220,127931306981,22689770463,384316337]
    | 12 => ![2786211004220,128662367298,23366460047,368801887]
    | 13 => ![3398562925346,126139608278,20890568056,460352064]
    | 15 => ![2681043404220,127273933282,22029461776,412211916]
    | 16 => ![3259465004220,135410172178,26782267647,311181787]
    | 17 => ![2891424604220,129657889945,23758174991,354415009]
    | 18 => ![3531713933106,140270261310,30253779519,284174747]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 107343770, 114101881, 159592557, 175429710],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 5041746, 4845537, 4409481, 4409481, 4409481, 4409481, 4845537, 4845537, 4845537, 4845537, 6686174, 3674560, 3439681, 2410231, 2169350]⟩,
⟨66736,128051655358,17281277731,135946601,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 107343770, 114101881, 159592557, 175429710],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 5041746, 4845537, 4409481, 4409481, 4409481, 4409481, 4845537, 4845537, 4845537, 4845537, 6686174, 3674560, 3439681, 2410231, 2169350]⟩,
⟨66736,128051655358,17281277731,135946601,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219103, 90219102, 90219102, 90219102, 79277319, 82394001, 90219102, 90219102, 90219102, 90219102, 82394001, 82394001, 82394001, 82394001, 60353500, 107343770, 114101881, 159592557, 175429710],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 5041746, 4845537, 4409481, 4409481, 4409481, 4409481, 4845537, 4845537, 4845537, 4845537, 6686174, 3674560, 3439681, 2410231, 2169350]⟩,
⟨53888,126138828275,9388573517,0,0,0,0,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 123115537, 95481128, 140107832, 140107832, 140107832, 140107832, 95481128, 95481128, 95481128, 95481128, 74347704, 117994909, 117994909, 162306856, 177676200],[2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 3180163, 4150265, 2770843, 2770843, 2770843, 2770843, 4150265, 4150265, 4150265, 4150265, 5386918, 3323475, 3323475, 2365049, 2142228]⟩,
⟨49888,126310102032,7332616106,0,0,0,0,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 125052454, 96099911, 142312080, 142312080, 142312080, 142312080, 96099911, 96099911, 96099911, 96099911, 74966014, 118235746, 118235746, 162426783, 177775457],[2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 3125955, 4124119, 2722458, 2722458, 2722458, 2722458, 4124119, 4124119, 4124119, 4124119, 5339849, 3316734, 3316734, 2363053, 2141030]⟩,
⟨53272,126138828275,10580601090,0,0,0,0,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 112240616, 95481128, 127731964, 127731964, 127731964, 127731964, 95481128, 95481128, 95481128, 95481128, 70876170, 115605756, 117994909, 161633522, 177118914],[3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3504369, 4150265, 3050963, 3050963, 3050963, 3050963, 4150265, 4150265, 4150265, 4150265, 5663151, 3390340, 3323475, 2376257, 2148956]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 134715400, 101954226, 153308698, 153308698, 153308698, 153308698, 101954226, 101954226, 101954226, 101954226, 78050657, 120514313, 120514313, 163025077, 178270635],[2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2889210, 3876745, 2514832, 2514832, 2514832, 2514832, 3876745, 3876745, 3876745, 3876745, 5126563, 3252964, 3252964, 2353094, 2135052]⟩,
⟨51784,128661587295,7178274770,0,0,0,0,[154686337, 154686337, 154686337, 154686337, 154686337, 154686337, 154686337, 154686337, 154686337, 154686337, 135925959, 104388362, 154686337, 154686337, 154686337, 154686337, 104388362, 104388362, 104388362, 104388362, 78437096, 121542296, 121312296, 163100030, 178332670],[2491900, 2491900, 2491900, 2491900, 2491900, 2491900, 2491900, 2491900, 2491900, 2491900, 2862638, 3777276, 2491900, 2491900, 2491900, 2491900, 3777276, 3777276, 3777276, 3777276, 5099843, 3224194, 3230631, 2351846, 2134303]⟩,
⟨46746,126138828275,5337167381,0,0,0,0,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 165799705, 95481128, 179349687, 179349687, 170456466, 179349687, 95481128, 95481128, 95481128, 95481129, 87973507, 117994909, 117994909, 164949701, 179472179],[2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2306907, 4150265, 2122025, 2122025, 2229391, 2122025, 4150265, 4150265, 4150265, 4150265, 4522853, 3323475, 3323475, 2321056, 2120546]⟩,
⟨49416,127273153279,6978734132,0,0,0,0,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 130795338, 99579248, 148847592, 148847592, 148847592, 148847592, 99579248, 99579248, 99579248, 99579248, 76799280, 119589944, 119589944, 162782361, 178069751],[2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2975258, 3977099, 2589091, 2589091, 2589091, 2589091, 3977099, 3977099, 3977099, 3977099, 5213089, 3278834, 3278834, 2357134, 2137477]⟩,
⟨48940,135409392175,6036331569,0,0,0,0,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 159013768, 116675438, 180960705, 180960705, 180960705, 180960705, 116675438, 116675438, 116675438, 116675438, 85807275, 127329070, 125340371, 164529541, 179515805],[2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2419866, 3360403, 2102575, 2102575, 2102575, 2102575, 3360403, 3360403, 3360403, 3360403, 4642619, 3062239, 3117897, 2328050, 2120019]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648, 160527648, 160527649, 160527649, 160527648, 160527649, 160527648, 160527648, 160527648, 160527648, 141058835, 105797408, 160527648, 160527648, 160527648, 160527648, 105797408, 105797408, 105797408, 105797408, 80075632, 122828810, 121774224, 163417838, 178595704],[2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2749968, 3728304, 2394666, 2394666, 2394666, 2394666, 3728304, 3728304, 3728304, 3728304, 4986547, 3188188, 3217703, 2346556, 2131127]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 172295506, 129162892, 170456466, 170456466, 196075576, 170456466, 129162892, 129162892, 129133696, 129162892, 90047122, 130658030, 129434135, 165351897, 180196427],[1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 2207189, 3011092, 2229391, 2229391, 1920095, 2229391, 3011092, 3011092, 3011732, 3011092, 4418163, 2978272, 3005138, 2314362, 2111802]⟩,
⟨65075,127665752845,21991140892,0,0,0,0,[152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201662, 152201662, 152201661, 133742625, 100997642, 152201661, 152201661, 152201661, 152201661, 100997642, 100997642, 100997642, 100997642, 77740124, 120142000, 120142000, 162964846, 178220785],[2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2910563, 3917165, 2533259, 2533259, 2533259, 2533259, 3917165, 3917165, 3917165, 3917165, 5148034, 3263384, 3263384, 2354096, 2135654]⟩]
private theorem success : checkAll pk2_24_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_8_8_0 lg mn ≤ 123749902302414564 := by decide +kernel
theorem cert : Cert pk2_24_8_8_0 ![5000000000000,1490000000000,0,0] 123749902302414564 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_8_8_0 123749902302414564 ≤ 126279743201734609 := by decide +kernel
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
  | none => ![2568915648963,125788471210,21108171509,442163372]
  | some i => match i.val with
    | 1 => ![440467767739,128052435361,17282353443,406357118]
    | 3 => ![440467767739,128052435361,17282353443,406356840]
    | 4 => ![440467767739,128052435361,17282353443,406357118]
    | 5 => ![2523622872349,125748621357,20890219397,449738316]
    | 7 => ![2563325648963,125780073385,21062241285,443759648]
    | 9 => ![2300708848963,125748621357,20890219397,451543211]
    | 10 => ![2761396848963,127931306981,22689740693,387195544]
    | 12 => ![2788116848963,128582770677,25997914197,368541111]
    | 13 => ![2619831248963,125748621357,20890219397,449738316]
    | 15 => ![2681043248963,126864327764,22029497221,410142498]
    | 16 => ![3259464848963,139806567463,26782256633,311181787]
    | 17 => ![2891424573269,129657889945,23758145221,354414987]
    | 18 => ![3531714048963,140270261310,33255472165,284174747]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002778, 123213799, 119726616, 148042798, 162860960],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003235, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,128051655358,17281277731,135946601,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,128051655358,17281277731,135946601,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 123213798, 119726616, 148042798, 162860960],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003235, 3177413, 3275009, 2602487, 2355825]⟩,
⟨53888,125747841354,9475307846,0,0,0,0,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 168129387, 107168382, 170456466, 191334453, 191334453, 191334453, 107168382, 107168382, 107168382, 107168382, 80996982, 123213798, 124016971, 150757097, 165107449],[2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2268128, 3680656, 2229391, 1977334, 1977334, 1977334, 3680656, 3680656, 3680656, 3680656, 4928589, 3177413, 3154935, 2557305, 2318431]⟩,
⟨49888,125779293382,7447614811,0,0,0,0,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 170028665, 107787165, 193538701, 193538701, 193538701, 193538701, 107787165, 107787165, 107787165, 107787165, 81615292, 123245079, 124219827, 150877023, 165206706],[2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2236512, 3659150, 1950723, 1950723, 1950723, 1950723, 3659150, 3659150, 3659150, 3659150, 4891831, 3176538, 3149257, 2555309, 2316778]⟩,
⟨53272,125747841354,10663026179,0,0,0,0,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 157254466, 107168382, 170456466, 178958585, 178958585, 178958585, 107168383, 107168383, 107168383, 107168383, 77525448, 123213798, 124016971, 150083762, 164550164],[3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 2449151, 3680656, 2229391, 2126746, 2126746, 2126746, 3680656, 3680656, 3680656, 3680656, 5162878, 3177413, 3154935, 2568514, 2327707]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 179729250, 113641480, 170456466, 204535319, 204535319, 204535319, 113641480, 113641480, 113641480, 113641480, 84699935, 125384606, 126139048, 151475317, 165701884],[2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2117442, 3455682, 2229391, 1824150, 1824150, 1824150, 3455682, 3455682, 3455682, 3455682, 4708450, 3116659, 3095544, 2545350, 2308536]⟩,
⟨51784,128581990674,7196034472,0,0,0,0,[154792156, 154792156, 154792156, 154792156, 154792156, 154792156, 154792156, 154792156, 154792156, 154792156, 181032793, 125541386, 206018776, 170456466, 170456466, 170456466, 125541386, 125541386, 125541386, 125541386, 85116057, 126032524, 130040196, 151556027, 165768684],[2490138, 2490138, 2490138, 2490138, 2490138, 2490138, 2490138, 2490138, 2490138, 2490138, 2101705, 3112271, 1811939, 2229391, 2229391, 2229391, 3112271, 3112271, 3112271, 3112271, 4683711, 3098525, 2991834, 2544006, 2307424]⟩,
⟨46746,125747841354,5421460344,0,0,0,0,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 168866358, 107168382, 196675807, 196675807, 196675807, 196675807, 107168382, 107168382, 107168382, 107168382, 82495276, 123213798, 124016971, 151047704, 165347970],[2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2255860, 3680656, 1912849, 1912849, 1912849, 1912849, 3680656, 3680656, 3680656, 3680656, 4839516, 3177413, 3154935, 2552468, 2314427]⟩,
⟨49416,126863547761,7066962792,0,0,0,0,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847593, 148847592, 148847592, 148847592, 175809188, 111266502, 200074213, 200074213, 170456466, 170456466, 111266502, 111266502, 111266502, 111266502, 83448558, 124323433, 125360459, 151232601, 165501000],[2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2164769, 3538225, 1871820, 1871820, 2229391, 2229391, 3538225, 3538225, 3538225, 3538225, 4782844, 3146358, 3117334, 2549390, 2311880]⟩,
⟨48940,139805787460,5121832915,0,0,0,0,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 170456466, 128362692, 170456466, 170456466, 170456466, 170456466, 128362692, 128362692, 128362692, 128362692, 92456553, 134779623, 130965106, 152979781, 166947054],[2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2229391, 3033311, 2229391, 2229391, 2229391, 2229391, 3033311, 3033311, 3033311, 3033311, 4296520, 2887801, 2971532, 2520307, 2287809]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648, 160527648, 160527648, 160527648, 160527648, 160527649, 160527648, 160527648, 160527648, 160527648, 186072685, 117484662, 211754269, 211754269, 211754269, 170456466, 117484662, 117484662, 117484662, 117484662, 86724910, 127101792, 127398959, 151868079, 166026953],[2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2040859, 3337755, 1764727, 1764727, 1764727, 2229391, 3337755, 3337755, 3337755, 3337755, 4588066, 3068599, 3060283, 2538812, 2303125]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 217309356, 151647709, 247302197, 247302197, 170456466, 170456466, 151647709, 151647709, 151647709, 151647709, 96696400, 135102605, 138598637, 153802137, 167627677],[1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1719001, 2542480, 1472115, 1472115, 2229391, 2229391, 2542480, 2542480, 2542480, 2542480, 4098914, 2880711, 2803971, 2506618, 2276479]⟩,
⟨57995,125787691207,17225129140,0,0,0,0,[142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 170339006, 107952382, 193849042, 170456466, 193849042, 193849042, 107952382, 107952382, 107952382, 107952382, 81702345, 123253431, 124273990, 150893908, 165220681],[2715646, 2715646, 2715646, 2715646, 2715646, 2715646, 2715646, 2715646, 2715646, 2715646, 2231347, 3653408, 1946976, 2229391, 1946976, 1946976, 3653408, 3653408, 3653408, 3653408, 4886656, 3176304, 3147741, 2555028, 2316546]⟩]
private theorem success : checkAll pk2_25_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_16_16_0 lg mn ≤ 122070611798512735 := by decide +kernel
theorem cert : Cert pk2_25_16_16_0 ![5000000000000,1490000000000,0,0] 122070611798512735 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_16_16_0 122070611798512735 ≤ 124517462884784990 := by decide +kernel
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
  | none => ![2568915637920,125788471210,21108187260,449399805]
  | some i => match i.val with
    | 1 => ![440467756695,128052435361,17282353443,406356360]
    | 3 => ![440467756695,128052435361,17282353443,406356360]
    | 4 => ![440467756695,128052435361,17282353443,406356360]
    | 5 => ![2523622856371,125752411395,20890235996,458609389]
    | 7 => ![2563325637920,125780872085,21062257036,451340523]
    | 9 => ![2300708837920,125752411395,26373995900,458609389]
    | 10 => ![2761396837920,127931306981,22689756444,391544391]
    | 12 => ![2730579637920,130985599337,26693772460,376410863]
    | 13 => ![3398562791011,125752411395,20890567681,458609389]
    | 15 => ![2681043237920,126864327764,22029512972,414494193]
    | 16 => ![3259464837920,137381523299,26782256634,311181787]
    | 17 => ![2891424557291,129657889945,23758160972,354414784]
    | 18 => ![3531714037920,140270261310,32337267580,284174820]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 115463911, 112196064, 154348225, 169722927],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,128051655358,17281277731,135946601,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 154348225, 169722927],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,128051655358,17281277731,135946601,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 154348225, 169722927],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,125751631392,9474467085,0,0,0,0,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140695712, 101767890, 160114408, 160114408, 160114408, 160114408, 101767891, 101767891, 101767891, 101767891, 78405250, 115463910, 116486420, 157062524, 171969416],[2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2757939, 3884618, 2401544, 2401544, 2401544, 2401544, 3884618, 3884618, 3884618, 3884618, 5102045, 3394310, 3365693, 2452346, 2211126]⟩,
⟨49888,125780092082,7447441774,0,0,0,0,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142632629, 102386673, 162318656, 162318656, 162318656, 162318656, 102386673, 102386673, 102386673, 102386673, 79023560, 115492216, 116689275, 157182450, 172068673],[2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2715422, 3858471, 2364853, 2364853, 2364853, 2364853, 3858471, 3858471, 3858471, 3858471, 5059292, 3393518, 3360016, 2450349, 2209927]⟩,
⟨53272,125751631392,10662227190,0,0,0,0,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 129820791, 101767890, 147738540, 147738540, 147738540, 147738540, 101767891, 101767891, 101767891, 101767891, 74933716, 115463911, 122953118, 156389189, 171412131],[3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 2996650, 3884618, 2607552, 2607552, 2607552, 2607552, 3884618, 3884618, 3884618, 3884618, 5342082, 3394310, 3184709, 2463554, 2217854]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 152295576, 108240988, 173315274, 173315274, 173315274, 170456466, 108240988, 108240988, 108240988, 108240988, 82108203, 117630948, 118608496, 157780744, 172563851],[2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2531696, 3643377, 2194877, 2194877, 2194877, 2229391, 3643377, 3643377, 3643377, 3643377, 4862527, 3333661, 3306302, 2440390, 2203949]⟩,
⟨51784,130984819334,6659912211,0,0,0,0,[151597762, 151597762, 151597762, 151597762, 151597762, 151597762, 151597762, 151597762, 151597762, 151597762, 150792142, 122643922, 171604337, 171604337, 171604337, 171604337, 122643922, 122643922, 122643922, 122643922, 81628271, 120668619, 123330213, 157687657, 172486808],[2543312, 2543312, 2543312, 2543312, 2543312, 2543312, 2543312, 2543312, 2543312, 2543312, 2556722, 3193362, 2215533, 2215533, 2215533, 2215533, 3193362, 3193362, 3193362, 3193362, 4891059, 3248645, 3174155, 2441940, 2204879]⟩,
⟨46746,125751631392,5420643249,0,0,0,0,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 170456466, 101767890, 191158605, 170456466, 191158605, 191158605, 101767890, 101767890, 101767890, 101767890, 92031053, 115463910, 116486420, 159705368, 173765395],[2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2229391, 3884618, 1979457, 2229391, 1979457, 1979457, 3884618, 3884618, 3884618, 3884618, 4318002, 3394310, 3365693, 2408353, 2189443]⟩,
⟨49416,126863547761,7066962792,0,0,0,0,[148847592, 148847592, 148847592, 148847592, 148847593, 148847593, 148847593, 148847592, 148847592, 148847592, 148375513, 105866010, 168854168, 168854168, 168854168, 168854168, 105866010, 105866010, 105866010, 105866010, 80856826, 116569776, 117829907, 157538028, 172362967],[2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2596949, 3725920, 2256063, 2256063, 2256063, 2256063, 3725920, 3725920, 3725920, 3725920, 4936921, 3363360, 3328093, 2444431, 2206374]⟩,
⟨48940,137380743296,5626268818,0,0,0,0,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 176593944, 122962200, 170456466, 200967281, 200967281, 200967281, 122962200, 122962200, 122962200, 122962200, 89864821, 127029735, 123434554, 159285208, 173809021],[2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2155294, 3184455, 2229391, 1861038, 1861038, 1861038, 3184455, 3184455, 3184455, 3184455, 4427367, 3070616, 3171235, 2415347, 2188916]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 158639011, 112084170, 180534224, 170456466, 180534224, 180534224, 112084170, 112084170, 112084170, 112084170, 84133178, 119348135, 119868407, 158173506, 172888920],[2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2426104, 3509807, 2107724, 2229391, 2107724, 2107724, 3509807, 3509807, 3509807, 3509807, 4742143, 3285602, 3271041, 2433852, 2200025]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 189875681, 142944264, 170456466, 216082152, 170456466, 216082152, 142944264, 142944264, 142944264, 142944264, 94104668, 129672307, 129985278, 160107564, 174489644],[1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1994946, 2708581, 2229391, 1729102, 2229391, 1729102, 2708581, 2708581, 2708581, 2708581, 4213312, 2999910, 2993040, 2401658, 2180699]⟩,
⟨57995,125787691207,17225129140,0,0,0,0,[142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142905332, 102551890, 162628997, 162628997, 162628997, 162628997, 102551890, 102551890, 102551890, 102551890, 79110613, 115499774, 116743438, 157199335, 172082648],[2715646, 2715646, 2715646, 2715646, 2715646, 2715646, 2715646, 2715646, 2715646, 2715646, 2709436, 3851490, 2359687, 2359687, 2359687, 2359687, 3851490, 3851490, 3851490, 3851490, 5053273, 3393306, 3358500, 2450068, 2209759]⟩]
private theorem success : checkAll pk2_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_0_0 lg mn ≤ 122197110471040931 := by decide +kernel
theorem cert : Cert pk2_25_24_0_0 ![5000000000000,1490000000000,0,0] 122197110471040931 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_0_0 122197110471040931 ≤ 124643961557313186 := by decide +kernel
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
  | none => ![2568915648964,125788471210,21108171749,467583153]
  | some i => match i.val with
    | 1 => ![440467767739,128052435361,17282353443,406357002]
    | 3 => ![440467767739,128052435361,17282353443,406357002]
    | 4 => ![440467767739,128052435361,17282353443,406357002]
    | 5 => ![2523622872350,125788471210,20890219637,467583153]
    | 7 => ![2563325648964,125959744967,21062240677,460314565]
    | 9 => ![2300708848964,125788471210,20890219637,467583153]
    | 10 => ![2761396848964,127931306981,22689740933,391547340]
    | 12 => ![2706279648964,132000396269,26987653465,379734499]
    | 13 => ![3070262523150,125788471210,20890219637,467583153]
    | 15 => ![2681043248964,126922796214,22029496613,419443005]
    | 16 => ![3259464848964,135410172178,26782256633,311181787]
    | 17 => ![2891424573270,129657889945,23758164273,354414268]
    | 18 => ![3531714048964,140270261310,33255491865,284174747]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394001, 90219102, 90219102, 90219102, 90219102, 82394001, 82394001, 82394001, 82394001, 60353500, 103358207, 100432974, 148042798, 162860960],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 5041746, 4845537, 4409481, 4409481, 4409481, 4409481, 4845537, 4845537, 4845537, 4845537, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,128051655358,17281277731,135946601,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 103358207, 100432974, 148042798, 162860960],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 5041746, 4845537, 4409481, 4409481, 4409481, 4409481, 4845537, 4845537, 4845537, 4845537, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,128051655358,17281277731,135946601,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 103358206, 100432974, 148042798, 162860960],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 5041746, 4845537, 4409481, 4409481, 4409481, 4409481, 4845537, 4845537, 4845537, 4845537, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,125787691207,9466467780,0,0,0,0,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 123115537, 95481128, 140107832, 140107832, 140107832, 140107832, 95481128, 95481128, 95481128, 95481128, 74347704, 103936882, 104723330, 150757097, 165107449],[2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 3180163, 4150265, 2770843, 2770843, 2770843, 2770843, 4150265, 4150265, 4150265, 4150265, 5386918, 3792967, 3765634, 2557305, 2318431]⟩,
⟨49888,125958964964,7408689297,0,0,0,0,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 125052454, 96099911, 142312080, 142312080, 142312080, 142312080, 96099911, 96099911, 96099911, 96099911, 74966014, 104264280, 104926185, 150877023, 165206706],[2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 3125955, 4124119, 2722458, 2722458, 2722458, 2722458, 4124119, 4124119, 4124119, 4124119, 5339849, 3781589, 3758584, 2555309, 2316778]⟩,
⟨53272,125787691207,10654625316,0,0,0,0,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 112240616, 95481128, 127731964, 127731964, 127731964, 127731964, 95481128, 95481128, 95481128, 95481128, 70876170, 103936882, 104723330, 150083762, 164550164],[3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3504369, 4150265, 3050963, 3050963, 3050963, 3050963, 4150265, 4150265, 4150265, 4150265, 5663151, 3792967, 3765634, 2568514, 2327707]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 134715400, 101954226, 153308698, 153308698, 153308698, 153308698, 101954226, 101954226, 101954226, 101954226, 78050657, 108033023, 106845407, 151475317, 165701884],[2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2889210, 3876745, 2514832, 2514832, 2514832, 2514832, 3876745, 3876745, 3876745, 3876745, 5126563, 3650605, 3691881, 2545350, 2308536]⟩,
⟨51784,131999616266,6433489398,0,0,0,0,[150248660, 150248660, 150248660, 150248660, 150248660, 150248660, 150248660, 150248660, 150248660, 150248660, 132026484, 113525994, 150248660, 150248660, 150248660, 150248660, 113525994, 113525994, 113525994, 113525994, 77192291, 115173299, 111913677, 151308829, 165564091],[2565769, 2565769, 2565769, 2565769, 2565769, 2565769, 2565769, 2565769, 2565769, 2565769, 2948234, 3459696, 2565769, 2565769, 2565769, 2565769, 3459696, 3459696, 3459696, 3459696, 5185914, 3402443, 3515732, 2548121, 2310829]⟩,
⟨46746,125787691207,5412869105,0,0,0,0,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 146945236, 95481128, 170456466, 170456466, 170456466, 170456466, 95481128, 95481128, 95481128, 95481128, 82860748, 103936882, 104723330, 152408277, 166474048],[2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2620757, 4150265, 2229391, 2229391, 2229391, 2229391, 4150265, 4150265, 4150265, 4150265, 4817789, 3792967, 3765634, 2529820, 2295682]⟩,
⟨49416,126922016211,7054368740,0,0,0,0,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 130795338, 99579248, 148847592, 148847592, 148847592, 148847592, 99579248, 99579248, 99579248, 99579248, 76799280, 106105203, 106066817, 151232601, 165501000],[2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2975258, 3977099, 2589091, 2589091, 2589091, 2589091, 3977099, 3977099, 3977099, 3977099, 5213089, 3717607, 3718941, 2549390, 2311880]⟩,
⟨48940,135409392175,6036331569,0,0,0,0,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 159013768, 116675438, 180960705, 180960705, 180960705, 180960705, 116675438, 116675438, 116675438, 116675438, 85807275, 114924031, 111671464, 152979781, 166947054],[2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2419866, 3360403, 2102575, 2102575, 2102575, 2102575, 3360403, 3360403, 3360403, 3360403, 4642619, 3411107, 3524150, 2520307, 2287809]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 141058835, 105797408, 160527648, 160527648, 160527648, 160527648, 105797408, 105797408, 105797408, 105797408, 80075632, 111254016, 108105318, 151868079, 166026953],[2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2749968, 3728304, 2394666, 2394666, 2394666, 2394666, 3728304, 3728304, 3728304, 3728304, 4986547, 3538659, 3648092, 2538812, 2303125]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 170456466, 129728819, 196075576, 170456466, 196075576, 196075576, 129728819, 129728819, 129133696, 129728819, 90047122, 122779899, 119304996, 153802137, 167627677],[1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 2229391, 2998669, 1920095, 2229391, 1920095, 1920095, 2998669, 2998669, 3011732, 2998669, 4418163, 3189557, 3286809, 2506618, 2276479]⟩,
⟨57995,125787691207,17225129140,0,0,0,0,[142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 125325156, 95481128, 142622421, 142622421, 142622421, 142622421, 95481128, 95481128, 95481128, 95481128, 75053067, 103936882, 104980349, 150893908, 165220681],[2715646, 2715646, 2715646, 2715646, 2715646, 2715646, 2715646, 2715646, 2715646, 2715646, 3118322, 4150265, 2715646, 2715646, 2715646, 2715646, 4150265, 4150265, 4150265, 4150265, 5333830, 3792967, 3756701, 2555028, 2316546]⟩]
private theorem success : checkAll pk2_25_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_24_0 lg mn ≤ 117854164701788627 := by decide +kernel
theorem cert : Cert pk2_25_24_24_0 ![5000000000000,1490000000000,0,0] 117854164701788627 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_24_0 117854164701788627 ≤ 120301015788060882 := by decide +kernel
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
  | none => ![2568915637922,125788471210,21108187883,467583153]
  | some i => match i.val with
    | 1 => ![440467756697,128052435361,17282353443,406357002]
    | 3 => ![440467756697,128052435361,17282353443,406357002]
    | 4 => ![440467756697,128052435361,17282353443,406357002]
    | 5 => ![2523622856373,125788471210,20890235771,467583153]
    | 7 => ![2563325637922,125959744967,21062256811,460314565]
    | 9 => ![2300708837922,125788471210,20890235771,467583153]
    | 10 => ![2761396837922,127931306981,22689757067,391547340]
    | 12 => ![2716072037922,131591449575,26869225713,378395099]
    | 13 => ![3398562791013,125788471210,20890567680,467583153]
    | 15 => ![2681043237922,126922796214,22029512747,419443005]
    | 16 => ![3259464837922,135410172178,26782256633,311181787]
    | 17 => ![2891424557293,129657889945,23758164273,354414268]
    | 18 => ![3531714037922,140270261310,30411096601,284174747]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2862185,100334165,3945200,[90219103, 90219103, 90219103, 90219103, 90219103, 90219103, 90219103, 90219103, 90219103, 90219103, 79277319, 82394001, 90219103, 90219103, 90219103, 90219103, 82394001, 82394001, 82394001, 82394001, 60353501, 103358206, 100432974, 154348225, 169722927],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 5041746, 4845537, 4409481, 4409481, 4409481, 4409481, 4845537, 4845537, 4845537, 4845537, 6686174, 3817419, 3941025, 2497528, 2241602]⟩,
⟨66736,128051655358,17281277731,135946600,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394001, 82394001, 82394001, 82394001, 60353501, 103358206, 100432974, 154348225, 169722927],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 5041746, 4845537, 4409481, 4409481, 4409481, 4409481, 4845537, 4845537, 4845537, 4845537, 6686174, 3817419, 3941025, 2497528, 2241602]⟩,
⟨66736,128051655358,17281277731,135946600,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394001, 90219102, 90219102, 90219102, 90219102, 82394001, 82394001, 82394001, 82394001, 60353500, 103358206, 100432974, 154348225, 169722927],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 5041746, 4845537, 4409481, 4409481, 4409481, 4409481, 4845537, 4845537, 4845537, 4845537, 6686174, 3817419, 3941025, 2497528, 2241602]⟩,
⟨53888,125787691207,9466467780,0,0,0,0,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 123115537, 95481128, 140107832, 140107832, 140107832, 140107832, 95481128, 95481128, 95481128, 95481128, 74347704, 103936882, 104723330, 157062524, 171969416],[2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 3180163, 4150265, 2770843, 2770843, 2770843, 2770843, 4150265, 4150265, 4150265, 4150265, 5386918, 3792967, 3765634, 2452346, 2211126]⟩,
⟨49888,125958964964,7408689297,0,0,0,0,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 125052454, 96099911, 142312080, 142312080, 142312080, 142312080, 96099911, 96099911, 96099911, 96099911, 74966014, 104264280, 104926185, 157182450, 172068673],[2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 3125955, 4124119, 2722458, 2722458, 2722458, 2722458, 4124119, 4124119, 4124119, 4124119, 5339849, 3781589, 3758584, 2450349, 2209927]⟩,
⟨53272,125787691207,10654625316,0,0,0,0,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 112240616, 95481128, 127731964, 127731964, 127731964, 127731964, 95481128, 95481128, 95481128, 95481128, 70876170, 103936882, 104723330, 156389189, 171412131],[3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3504369, 4150265, 3050963, 3050963, 3050963, 3050963, 4150265, 4150265, 4150265, 4150265, 5663151, 3792967, 3765634, 2463554, 2217854]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 134715400, 101954226, 153308698, 153308698, 153308698, 153308698, 101954226, 101954226, 101954226, 101954226, 78050657, 108033023, 106845407, 157780744, 172563851],[2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2889210, 3876745, 2514832, 2514832, 2514832, 2514832, 3876745, 3876745, 3876745, 3876745, 5126563, 3650605, 3691881, 2440390, 2203949]⟩,
⟨51784,131590669572,6524734117,0,0,0,0,[150792326, 150792326, 150792326, 150792326, 150792326, 150792326, 150792326, 150792326, 150792326, 150792326, 132504214, 112513081, 150792326, 150792326, 150792326, 150792326, 112513081, 112513081, 112513081, 112513081, 77344793, 115029576, 111774022, 157643836, 172450539],[2556719, 2556719, 2556719, 2556719, 2556719, 2556719, 2556719, 2556719, 2556719, 2556719, 2937747, 3494900, 2556719, 2556719, 2556719, 2556719, 3494900, 3494900, 3494900, 3494900, 5175369, 3407438, 3520586, 2442669, 2205317]⟩,
⟨46746,125787691207,5412869105,0,0,0,0,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 165799705, 95481128, 179349687, 179349687, 179349687, 179349687, 95481128, 95481128, 95481128, 95481128, 87973507, 103936882, 104723330, 159705368, 173765395],[2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2306907, 4150265, 2122025, 2122025, 2122025, 2122025, 4150265, 4150265, 4150265, 4150265, 4522853, 3792967, 3765634, 2408353, 2189443]⟩,
⟨49416,126922016211,7054368740,0,0,0,0,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 130795338, 99579248, 148847592, 148847592, 148847592, 148847592, 99579248, 99579248, 99579248, 99579248, 76799280, 106105203, 106066817, 157538028, 172362967],[2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2975258, 3977099, 2589091, 2589091, 2589091, 2589091, 3977099, 3977099, 3977099, 3977099, 5213089, 3717607, 3718941, 2444431, 2206374]⟩,
⟨48940,135409392175,6036331569,0,0,0,0,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 159013768, 116675438, 170456466, 170456466, 180960705, 180960705, 116675438, 116675438, 116675438, 116675438, 85807275, 114924031, 111671464, 159285208, 173809021],[2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2419866, 3360403, 2229391, 2229391, 2102575, 2102575, 3360403, 3360403, 3360403, 3360403, 4642619, 3411107, 3524150, 2415347, 2188916]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 141058835, 105797408, 160527648, 160527648, 160527648, 160527648, 105797408, 105797408, 105797408, 105797408, 80075632, 111254016, 108105318, 158173506, 172888920],[2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2749968, 3728304, 2394666, 2394666, 2394666, 2394666, 3728304, 3728304, 3728304, 3728304, 4986547, 3538659, 3648092, 2433852, 2200025]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 172295506, 129728819, 196075576, 170456466, 196075576, 196075576, 129728819, 129728819, 129728819, 129133696, 90047122, 119327963, 115950757, 160107564, 174489644],[1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 2207189, 2998669, 1920095, 2229391, 1920095, 1920095, 2998669, 2998669, 2998669, 3011732, 4418163, 3286166, 3380685, 2401658, 2180699]⟩,
⟨57995,125787691207,17225129140,0,0,0,0,[142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 142622421, 125325156, 95481128, 142622421, 142622421, 142622421, 142622421, 95481128, 95481128, 95481128, 95481128, 75053067, 103936882, 104980349, 157199335, 172082648],[2715646, 2715646, 2715646, 2715646, 2715646, 2715646, 2715646, 2715646, 2715646, 2715646, 3118322, 4150265, 2715646, 2715646, 2715646, 2715646, 4150265, 4150265, 4150265, 4150265, 5333830, 3792967, 3756701, 2450068, 2209759]⟩]
private theorem success : checkAll pk2_25_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_8_0 lg mn ≤ 119949572270819257 := by decide +kernel
theorem cert : Cert pk2_25_24_8_0 ![5000000000000,1490000000000,0,0] 119949572270819257 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_8_0 119949572270819257 ≤ 122396423357091512 := by decide +kernel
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
  | none => ![2419574848964,126334338474,20890219638,459318902]
  | some i => match i.val with
    | 1 => ![440467767740,128052435361,17282353443,406357003]
    | 3 => ![440467767740,128052435361,17282353443,406357003]
    | 4 => ![440467767740,128052435361,17282353443,406357003]
    | 5 => ![2523622872350,126334338474,20890219638,459318902]
    | 7 => ![2563325648964,126505612232,21062240678,452050314]
    | 9 => ![2300708848964,126334338474,20890219638,459318902]
    | 10 => ![2761396848964,127931306981,22689740934,391547340]
    | 12 => ![2698424848964,132328416136,27082645834,380808831]
    | 13 => ![3398562806990,126334338474,20890567706,459318902]
    | 15 => ![2681043248964,127390609980,22029496614,414494220]
    | 16 => ![3259464848964,135410172178,26782256634,311181787]
    | 17 => ![2891424573270,129657889945,23758145462,354414268]
    | 18 => ![3531714048964,140270261310,30150920250,284174747]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394001, 90219102, 90219102, 90219102, 90219102, 82394001, 82394001, 82394001, 82394001, 60353500, 103358206, 100432974, 148042798, 162860960],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 5041746, 4845537, 4409481, 4409481, 4409481, 4409481, 4845537, 4845537, 4845537, 4845537, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,128051655358,17281277731,135946601,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 103358206, 100432974, 148042798, 162860960],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 5041746, 4845537, 4409481, 4409481, 4409481, 4409481, 4845537, 4845537, 4845537, 4845537, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,128051655358,17281277731,135946601,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219103, 90219102, 90219102, 90219102, 79277319, 82394001, 90219102, 90219102, 90219102, 90219102, 82394001, 82394001, 82394001, 82394001, 60353500, 103358206, 100432974, 148042798, 162860960],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 5041746, 4845537, 4409481, 4409481, 4409481, 4409481, 4845537, 4845537, 4845537, 4845537, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,126333558471,9345375670,0,0,0,0,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 123115537, 95481128, 140107832, 140107832, 140107832, 140107832, 95481128, 95481128, 95481128, 95481128, 74347704, 103936882, 104723330, 150757097, 165107449],[2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 3180163, 4150265, 2770843, 2770843, 2770843, 2770843, 4150265, 4150265, 4150265, 4150265, 5386918, 3792967, 3765634, 2557305, 2318431]⟩,
⟨49888,126504832229,7290428171,0,0,0,0,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 125052454, 96099911, 142312080, 142312080, 142312080, 142312080, 96099911, 96099911, 96099911, 96099911, 74966014, 104264280, 104926185, 150877023, 165206706],[2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 3125955, 4124119, 2722458, 2722458, 2722458, 2722458, 4124119, 4124119, 4124119, 4124119, 5339849, 3781589, 3758584, 2555309, 2316778]⟩,
⟨53272,126333558471,10539549451,0,0,0,0,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 112240616, 95481128, 127731964, 127731964, 127731964, 127731964, 95481128, 95481128, 95481128, 95481128, 70876170, 103936882, 104723330, 150083762, 164550164],[3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3504369, 4150265, 3050963, 3050963, 3050963, 3050963, 4150265, 4150265, 4150265, 4150265, 5663151, 3792967, 3765634, 2568514, 2327707]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 134715400, 101250699, 153308698, 153308698, 153308698, 153308698, 101250699, 101250699, 101250699, 101250699, 78050657, 106989570, 106845407, 151475317, 165701884],[2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2889210, 3906472, 2514832, 2514832, 2514832, 2514832, 3906472, 3906472, 3906472, 3906472, 5126563, 3686871, 3691881, 2545350, 2308536]⟩,
⟨51784,132327636133,6360301178,0,0,0,0,[149812580, 149812580, 149812580, 149812580, 149812580, 149812580, 149812580, 149812580, 149812580, 149812580, 131643292, 112986411, 149812580, 149812580, 149812580, 149812580, 112986411, 112986411, 112986411, 112986411, 77069967, 115288581, 112025696, 151285103, 165544454],[2573028, 2573028, 2573028, 2573028, 2573028, 2573028, 2573028, 2573028, 2573028, 2573028, 2956645, 3478449, 2573028, 2573028, 2573028, 2573028, 3478449, 3478449, 3478449, 3478449, 5194372, 3399217, 3511839, 2548516, 2311156]⟩,
⟨46746,126333558471,5295185452,0,0,0,0,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 95481128, 170456466, 179349687, 179349687, 179349687, 95481128, 95481128, 95481128, 95481128, 87973507, 103936882, 104723330, 153399941, 166903428],[2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 4150265, 2229391, 2122025, 2122025, 2122025, 4150265, 4150265, 4150265, 4150265, 4522853, 3792967, 3765634, 2513313, 2288535]⟩,
⟨49416,127389829977,6953602076,0,0,0,0,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 130795338, 99297254, 148847592, 148847592, 148847592, 148847592, 99297254, 99297254, 99297254, 99297254, 76799280, 105955999, 106066817, 151232601, 165501000],[2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2975258, 3989015, 2589091, 2589091, 2589091, 2589091, 3989015, 3989015, 3989015, 3989015, 5213089, 3722793, 3718941, 2549390, 2311880]⟩,
⟨48940,135409392175,6036331569,0,0,0,0,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 159013768, 116675438, 170456466, 180960705, 180960705, 180960705, 116675438, 116675438, 116675438, 116675438, 85807275, 114924031, 111671464, 152979781, 166947054],[2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2419866, 3360403, 2229391, 2102575, 2102575, 2102575, 3360403, 3360403, 3360403, 3360403, 4642619, 3411107, 3524150, 2520307, 2287809]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 141058835, 105797408, 160527648, 160527648, 160527648, 160527648, 105797408, 105797408, 105797408, 105797408, 80075632, 110290023, 108105318, 151868079, 166026953],[2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2749968, 3728304, 2394666, 2394666, 2394666, 2394666, 3728304, 3728304, 3728304, 3728304, 4986547, 3572163, 3648092, 2538812, 2303125]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 172295506, 128792931, 170456466, 196075576, 170456466, 196075576, 128792931, 128792931, 128792931, 128792931, 90047122, 119012215, 115643944, 153802137, 167627677],[1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 2207189, 3021269, 2229391, 1920095, 2229391, 1920095, 3021269, 3021269, 3021269, 3021269, 4418163, 3295003, 3389271, 2506618, 2276479]⟩,
⟨51867,126333558471,12668252587,0,0,0,0,[134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 118039528, 95481128, 134331237, 134331237, 134331237, 134331237, 95481128, 95481128, 95481128, 95481128, 72727321, 103936882, 104723330, 150442809, 164847329],[2897643, 2897643, 2897643, 2897643, 2897643, 2897643, 2897643, 2897643, 2897643, 2897643, 3322226, 4150265, 2897643, 2897643, 2897643, 2897643, 4150265, 4150265, 4150265, 4150265, 5515853, 3792967, 3765634, 2562537, 2322761]⟩]
private theorem success : checkAll pk2_25_25_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_25_24_0 lg mn ≤ 117185319267639800 := by decide +kernel
theorem cert : Cert pk2_25_25_24_0 ![5000000000000,1490000000000,0,0] 117185319267639800 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_25_24_0 117185319267639800 ≤ 119560339623070691 := by decide +kernel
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
  | none => ![2419574837922,126334338474,20890235770,459318902]
  | some i => match i.val with
    | 1 => ![440467756697,128052435361,17282353443,406357003]
    | 3 => ![440467756697,128052435361,17282353443,406357003]
    | 4 => ![440467756697,128052435361,17282353443,406357003]
    | 5 => ![2523622856373,126334338474,20890235770,459318902]
    | 7 => ![2563325637922,126505612232,21062256810,452050314]
    | 9 => ![2300708837922,126334338474,20890235770,459318902]
    | 10 => ![2761396837922,127931306981,22689757066,391547340]
    | 12 => ![2677282837922,133211335609,27338333032,383700455]
    | 13 => ![3398562791013,126334338474,20890567679,459318902]
    | 15 => ![2681043237922,127390609980,22029512746,414494220]
    | 16 => ![3259464837922,135410172178,26782256632,311181787]
    | 17 => ![2891424557293,129657889945,23758161594,354414268]
    | 18 => ![3531714037922,140270261310,30150920248,284174747]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 103358206, 100432974, 154348225, 169722927],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 5041746, 4845537, 4409481, 4409481, 4409481, 4409481, 4845537, 4845537, 4845537, 4845537, 6686174, 3817419, 3941025, 2497528, 2241602]⟩,
⟨66736,128051655358,17281277731,135946601,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 103358206, 100432974, 154348225, 169722927],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 5041746, 4845537, 4409481, 4409481, 4409481, 4409481, 4845537, 4845537, 4845537, 4845537, 6686174, 3817419, 3941025, 2497528, 2241602]⟩,
⟨66736,128051655358,17281277731,135946601,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 79277319, 82394000, 90219102, 90219102, 90219102, 90219102, 82394000, 82394000, 82394000, 82394000, 60353500, 103358206, 100432974, 154348225, 169722927],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 5041746, 4845537, 4409481, 4409481, 4409481, 4409481, 4845537, 4845537, 4845537, 4845537, 6686174, 3817419, 3941025, 2497528, 2241602]⟩,
⟨53888,126333558471,9345375670,0,0,0,0,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 123115537, 95481128, 140107832, 140107832, 140107832, 140107832, 95481128, 95481129, 95481129, 95481129, 74347704, 103936882, 104723330, 157062524, 171969416],[2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 3180163, 4150265, 2770843, 2770843, 2770843, 2770843, 4150265, 4150265, 4150265, 4150265, 5386918, 3792967, 3765634, 2452346, 2211126]⟩,
⟨49888,126504832229,7290428171,0,0,0,0,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 125052454, 96099911, 142312080, 142312080, 142312080, 142312080, 96099911, 96099911, 96099911, 96099911, 74966014, 104264280, 104926185, 157182450, 172068673],[2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 3125955, 4124119, 2722458, 2722458, 2722458, 2722458, 4124119, 4124119, 4124119, 4124119, 5339849, 3781589, 3758584, 2450349, 2209927]⟩,
⟨53272,126333558471,10539549451,0,0,0,0,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 112240616, 95481128, 127731964, 127731964, 127731964, 127731964, 95481128, 95481128, 95481128, 95481128, 70876170, 103936882, 104723330, 156389189, 171412131],[3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3504369, 4150265, 3050963, 3050963, 3050963, 3050963, 4150265, 4150265, 4150265, 4150265, 5663151, 3792967, 3765634, 2463554, 2217854]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 134715400, 101250699, 153308698, 153308698, 153308698, 153308698, 101250699, 101250699, 101250699, 101250699, 78050657, 106989570, 106845407, 157780744, 172563851],[2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2889210, 3906472, 2514832, 2514832, 2514832, 2514832, 3906472, 3906472, 3906472, 3906472, 5126563, 3686871, 3691881, 2440390, 2203949]⟩,
⟨51784,133210555606,6163303035,0,0,0,0,[148638800, 148638800, 148638800, 148638800, 148638800, 148638800, 148638800, 148638800, 148638800, 148638800, 130611868, 115173299, 148638800, 148638800, 148638800, 148638800, 115173299, 115173299, 115173299, 115173299, 76740712, 115598881, 112327214, 157526669, 172353566],[2592566, 2592566, 2592566, 2592566, 2592566, 2592566, 2592566, 2592566, 2592566, 2592566, 2979286, 3402443, 2592566, 2592566, 2592566, 2592566, 3402443, 3402443, 3402443, 3402443, 5217138, 3390533, 3501360, 2444620, 2206488]⟩,
⟨46746,126333558471,5295185452,0,0,0,0,[141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 141149773, 165799705, 95481128, 179349687, 179349687, 179349687, 179349687, 95481128, 95481128, 95481128, 95481128, 87973507, 103936882, 104723330, 159705368, 173765395],[2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2747972, 2306907, 4150265, 2122025, 2122025, 2122025, 2122025, 4150265, 4150265, 4150265, 4150265, 4522853, 3792967, 3765634, 2408353, 2189443]⟩,
⟨49416,127389829977,6953602076,0,0,0,0,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 130795338, 99297254, 148847592, 148847592, 148847592, 148847592, 99297254, 99297254, 99297254, 99297254, 76799280, 105955999, 106066817, 157538028, 172362967],[2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2975258, 3989015, 2589091, 2589091, 2589091, 2589091, 3989015, 3989015, 3989015, 3989015, 5213089, 3722793, 3718941, 2444431, 2206374]⟩,
⟨48940,135409392175,6036331569,0,0,0,0,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 159013768, 116675438, 170456466, 170456466, 180960705, 180960705, 116675438, 116675438, 116675438, 116675438, 85807275, 114924031, 111671464, 159285208, 173809021],[2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2419866, 3360403, 2229391, 2229391, 2102575, 2102575, 3360403, 3360403, 3360403, 3360403, 4642619, 3411107, 3524150, 2415347, 2188916]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 141058835, 105797408, 160527648, 160527648, 160527648, 160527648, 105797408, 105797408, 105797408, 105797408, 80075632, 110290023, 108105318, 158173506, 172888920],[2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2749968, 3728304, 2394666, 2394666, 2394666, 2394666, 3728304, 3728304, 3728304, 3728304, 4986547, 3572163, 3648092, 2433852, 2200025]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 172295506, 128792931, 196075576, 196075576, 196075576, 196075576, 128792931, 128792931, 128792931, 128792931, 90047122, 119012215, 115643944, 160107564, 174489644],[1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 2207189, 3021269, 1920095, 1920095, 1920095, 1920095, 3021269, 3021269, 3021269, 3021269, 4418163, 3295003, 3389271, 2401658, 2180699]⟩,
⟨51867,126333558471,12668252587,0,0,0,0,[134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 134331237, 118039528, 95481128, 134331237, 134331237, 134331237, 134331237, 95481128, 95481128, 95481128, 95481128, 72727321, 103936882, 104723330, 156748236, 171709296],[2897643, 2897643, 2897643, 2897643, 2897643, 2897643, 2897643, 2897643, 2897643, 2897643, 3322226, 4150265, 2897643, 2897643, 2897643, 2897643, 4150265, 4150265, 4150265, 4150265, 5515853, 3792967, 3765634, 2457577, 2214266]⟩]
private theorem success : checkAll pk2_25_25_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_25_8_0 lg mn ≤ 119280727137647400 := by decide +kernel
theorem cert : Cert pk2_25_25_8_0 ![5000000000000,1490000000000,0,0] 119280727137647400 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_25_8_0 119280727137647400 ≤ 121655747493078291 := by decide +kernel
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
  | none => ![2076747098903,133946494200,20811843696,415156284]
  | some i => match i.val with
    | 1 => ![440467522996,116697532895,19844951584,406356250]
    | 3 => ![440467522996,116697532895,19844951584,406356398]
    | 4 => ![440467522996,116697532895,19844951584,406356398]
    | 5 => ![1873480893743,113975738742,19814944096,455933335]
    | 7 => ![1889593583943,113975738742,19814944096,451420667]
    | 9 => ![1726134147417,113975738742,21729644362,497199139]
    | 10 => ![2050184499803,116180657944,20516102596,424394224]
    | 12 => ![1986492947417,115257582050,23134681994,428910459]
    | 13 => ![2036922567263,114028707431,19814944096,449667204]
    | 15 => ![1967954823823,114988914675,19814944096,449667204]
    | 16 => ![2274467747417,119967724850,22760131418,371024551]
    | 17 => ![2124119467483,117252190462,21255952996,398683311]
    | 18 => ![2448001424563,123403284524,28570161018,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2862185,100334165,3945200,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199362, 123599381, 159592557, 175429710],[4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,116696752892,19843875872,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,116696752892,19843875872,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016967, 91016966, 91016966, 91016966, 67002778, 127199362, 123599381, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003235, 3065869, 3166622, 2410231, 2169350]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 127199362, 123599381, 161643121, 175429710],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 2513957, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5159456, 3065869, 3166622, 2376098, 2169350]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 127199362, 123599381, 161691791, 175429710],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 2500872, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5142106, 3065869, 3166622, 2375287, 2169350]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 127199362, 125857657, 161198045, 176758492],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 2637711, 3747829, 1841491, 1841491, 1841491, 1841491, 3747829, 3747829, 3747829, 3747829, 5318122, 3065869, 3103419, 2383506, 2153308]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619601, 138619601, 138619601, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 161981780, 106025487, 199155982, 199155982, 199155982, 199155982, 106025487, 106025487, 106025487, 106025487, 80326816, 128050282, 124426218, 162176872, 176208775],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2370460, 3720377, 1882906, 1882906, 1882906, 1882906, 3720377, 3720377, 3720377, 3720377, 4969179, 3042054, 3143481, 2367213, 2159944]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115445983, 216851237, 216851237, 216851237, 216851237, 115445983, 115445983, 115445983, 115445983, 79334919, 129001832, 127514541, 161984485, 177409389],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2422183, 3394812, 1722772, 1722772, 1722772, 1722772, 3394812, 3394812, 3394812, 3394812, 5037763, 3015423, 3057048, 2370415, 2145450]⟩,
⟨46746,114027927428,7948159370,0,0,0,0,[128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 161334797, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 80120283, 127199362, 123599381, 162136813, 175429710],[3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 2381230, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 4983459, 3065869, 3166622, 2367880, 2169350]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793, 133059792, 133059793, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 127199362, 123599381, 161928489, 175429710],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2437237, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5057725, 3065869, 3166622, 2371347, 2169350]⟩,
⟨48940,119966944847,9248530741,0,0,0,0,[153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 170456466, 114098680, 214320492, 214320492, 202924354, 214320492, 114098680, 114098680, 114098680, 114098680, 83819669, 130774005, 127072854, 162854341, 178129326],[2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2229391, 3439792, 1743604, 1743604, 1837411, 1743604, 3439792, 3439792, 3439792, 3439792, 4760781, 2975727, 3069409, 2355936, 2136758]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 165588722, 108686821, 204154974, 202924354, 204154974, 202924354, 108686821, 108686821, 108686821, 108686821, 81478237, 128948160, 125298683, 162400200, 177030831],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2310419, 3627882, 1827281, 1837411, 1827281, 1837411, 3627882, 3627882, 3627882, 3627882, 4899979, 3016925, 3119063, 2363495, 2150020]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134998067, 202924354, 251394156, 202924354, 250671240, 134998067, 134998067, 134998067, 134998067, 86522185, 135816729, 133924304, 163378518, 178563160],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2097400, 2883006, 1837411, 1440680, 1837411, 1444382, 2883006, 2883006, 2883006, 2883006, 4600118, 2865035, 2906575, 2347210, 2131520]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 163277644, 106981623, 200951967, 200951967, 200951967, 200951967, 106981623, 106981623, 106981623, 106981623, 80740486, 128372862, 124739668, 162257107, 176504114],[2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2348889, 3687147, 1861223, 1861223, 1861223, 1861223, 3687147, 3687147, 3687147, 3687147, 4943838, 3033026, 3134708, 2365877, 2156379]⟩]
private theorem success : checkAll pk2_28_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_0_0_0 lg mn ≤ 120694061317444172 := by decide +kernel
theorem cert : Cert pk2_28_0_0_0 ![5000000000000,1490000000000,0,0] 120694061317444172 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_0_0_0 120694061317444172 ≤ 123223902216764217 := by decide +kernel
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
  | none => ![1614021105240,126622252108,22188557071,438750879]
  | some i => match i.val with
    | 1 => ![440467563419,118902601312,19347307131,406356277]
    | 3 => ![415724972653,118902601312,19347307131,430886211]
    | 4 => ![415724972653,118902601312,19347307131,430886211]
    | 5 => ![1429347224026,106261007803,19317299643,518271556]
    | 7 => ![1460425812586,106261007803,19317299643,518271556]
    | 9 => ![1329850782686,106358697382,19317299643,539582195]
    | 10 => ![1564293239106,106261007803,19317299643,518271556]
    | 12 => ![1392856705240,106619107102,21954863557,513220731]
    | 13 => ![1849896383686,106261007803,19317299643,518271556]
    | 15 => ![1485477122786,106261007803,19317299643,518271556]
    | 16 => ![1663228202686,108726857478,20022990543,498521311]
    | 17 => ![1604608401666,107003070172,19317299643,518271556]
    | 18 => ![1736394780106,109888119938,24991997605,406410167]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118901821309,19346231419,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 119449475, 116068829, 159667295, 175429710],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 4313204, 4729326, 2509926, 2509926, 2509926, 2509926, 4729326, 4729326, 4729326, 4729326, 6212502, 3282766, 3377380, 2408987, 2169350]⟩,
⟨66736,118901821309,19346231419,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 119449474, 116068829, 159592557, 175429710],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,118901821309,19346231419,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 119449474, 116068829, 159592557, 175429710],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 103936882, 116263772, 116263772, 116594897, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72607400, 119449474, 116068829, 161182312, 175429710],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3792967, 3371924, 3371924, 3362657, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5525396, 3282766, 3377380, 2383768, 2169350]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 103936882, 118791706, 118791706, 118111065, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73091397, 119449474, 116068829, 161276188, 175429710],[3301175, 3301175, 3301175, 3301175, 3301175, 3301175, 3301175, 3792967, 3301175, 3301175, 3320224, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5486883, 3282766, 3377380, 2382205, 2169350]⟩,
⟨53272,106357917379,14750672421,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 111740941, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71057901, 119449474, 116068829, 160881773, 175429710],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 3521736, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5648691, 3282766, 3377380, 2388771, 2169350]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 127240336, 127240336, 123178265, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 74708968, 119449474, 116068829, 161589930, 175429710],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3792967, 3064722, 3064722, 3178408, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5358171, 3282766, 3377380, 2376983, 2169350]⟩,
⟨51784,106618327099,12096595698,0,0,0,0,[113295596, 113295596, 113295596, 113295596, 113295596, 113295596, 113295596, 104568773, 113295596, 113295596, 114814686, 103761766, 191432522, 191432522, 191432522, 191432522, 103761766, 103761766, 103761766, 103761766, 72039114, 119953017, 119179539, 161072088, 176654244],[3467703, 3467703, 3467703, 3467703, 3467703, 3467703, 3467703, 3771006, 3467703, 3467703, 3414907, 3800367, 1976150, 1976150, 1976150, 1976150, 3800367, 3800367, 3800367, 3800367, 5570615, 3268673, 3290320, 2385603, 2154566]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 128697654, 128697654, 137111487, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 79156784, 119449474, 116068829, 162452623, 175429710],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3792967, 3023936, 3023936, 2836615, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5050080, 3282766, 3377380, 2362623, 2169350]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 103936882, 120829392, 120829392, 119333200, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73481531, 119449474, 116068829, 161351858, 175429710],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3792967, 3244146, 3244146, 3286020, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5455840, 3282766, 3377380, 2380946, 2169350]⟩,
⟨48940,108726077475,11586754993,0,0,0,0,[135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 124866953, 135287768, 135287768, 128004839, 96811440, 181848515, 181848515, 181848515, 181848515, 96811440, 96811440, 96811440, 96811440, 76249725, 120305896, 116901012, 161888773, 176213811],[2876646, 2876646, 2876646, 2876646, 2876646, 2876646, 2876646, 3131146, 2876646, 2876646, 3043326, 4094053, 2091857, 2091857, 2091857, 2091857, 4094053, 4094053, 4094053, 4094053, 5251087, 3258797, 3354090, 2372008, 2159884]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519584, 130519584, 113693081, 130519585, 130519585, 125145046, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 75336811, 119449474, 116068829, 161711706, 175429710],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3453889, 2981311, 2981311, 3123363, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5314210, 3282766, 3377380, 2374956, 2169350]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 131574278, 114686711, 215425037, 215425037, 215425037, 215425037, 114686711, 114686711, 114686711, 114686711, 77389175, 124549753, 122761065, 162109780, 177513089],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 2958160, 3419355, 1734511, 1734511, 1734511, 1734511, 3419355, 3419355, 3419355, 3419355, 5172301, 3140024, 3190084, 2368330, 2144198]⟩,
⟨65075,126621472105,22187430862,0,0,0,0,[131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 121172708, 131285217, 131285217, 125604246, 104493564, 196278450, 196278450, 196278450, 196278450, 104493564, 104493564, 104493564, 104493564, 75483399, 122897680, 119419444, 161740138, 177207155],[2964505, 2964505, 2964505, 2964505, 2964505, 2964505, 2964505, 3234537, 2964505, 2964505, 3110511, 3773620, 1917646, 1917646, 1917646, 1917646, 3773620, 3773620, 3773620, 3773620, 5304075, 3186260, 3283606, 2374483, 2147891]⟩]
private theorem success : checkAll pk2_28_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_12_0_0 lg mn ≤ 114025002922757654 := by decide +kernel
theorem cert : Cert pk2_28_12_0_0 ![5000000000000,1490000000000,0,0] 114025002922757654 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_12_0_0 114025002922757654 ≤ 116554843822077699 := by decide +kernel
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
  | none => ![1127444734478,95390755862,28059037331,481375091]
  | some i => match i.val with
    | 1 => ![440467563417,115230780851,20175971253,406356056]
    | 3 => ![415724972651,115230780851,20175971253,432164437]
    | 4 => ![415724972651,115230780851,20175971253,432164437]
    | 5 => ![972853507364,91516521892,20145963765,745712635]
    | 7 => ![1171212741204,91516521892,20145963765,745712635]
    | 9 => ![917748901424,91516521892,20145963765,745712635]
    | 10 => ![1064830582924,93619777704,20172581761,745712635]
    | 12 => ![849604334478,93062786965,21517285073,698040619]
    | 13 => ![1231089245984,91516521892,20145963765,745712635]
    | 15 => ![995484768964,92034035251,20145963765,745712635]
    | 16 => ![820727795704,95412280790,20145963765,745712635]
    | 17 => ![1076556728124,93887919877,20145963765,745712635]
    | 18 => ![1044082734478,93145333022,22875154401,650847723]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2862185,100334165,3945200,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 107646313, 107557216, 159667295, 175429710],[5960029, 5960029, 5960029, 5960029, 5960029, 5960029, 5960029, 7241025, 5025924, 5025924, 6453795, 5294408, 2842581, 2842581, 2842581, 2842581, 5294408, 5294408, 5294408, 5294408, 6641769, 3664045, 3667142, 2408987, 2169350]⟩,
⟨66736,115230000848,20174895541,128310011,3034785,94698049,4183354,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 107557216, 159592557, 175429710],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3674560, 3667142, 2410231, 2169350]⟩,
⟨66736,115230000848,20174895541,128310011,3034785,94698049,4183354,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 107557216, 159592557, 175429710],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3674560, 3667142, 2410231, 2169350]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 79112747, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66059558, 107557216, 107557216, 160699297, 175429710],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3378435, 3378435, 5053125, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6088812, 3667142, 3667142, 2391808, 2169350]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 96374955, 136118666, 136118666, 88789750, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69148688, 107557216, 107557216, 161298461, 175429710],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4112497, 2858408, 2858408, 4481644, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5808537, 3667142, 3667142, 2381835, 2169350]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 107557216, 107557216, 160532848, 175429710],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 5239006, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6170939, 3667142, 3667142, 2394579, 2169350]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67491953, 110689950, 107557216, 160977123, 175429710],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 4773848, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5958852, 3558263, 3667142, 2387184, 2169350]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 82819159, 155565717, 155565717, 155565717, 155565717, 82819159, 82819159, 82819159, 82819159, 64140145, 110316895, 109174715, 160327010, 176037580],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 5486199, 4820261, 2477261, 2477261, 2477261, 2477261, 4820261, 4820261, 4820261, 4820261, 6279844, 3571229, 3610925, 2398005, 2162011]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 100870191, 136118666, 136118666, 91710842, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70081170, 107557216, 107557216, 161479324, 175429710],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3922550, 2858408, 2858408, 4334168, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5726410, 3667142, 3667142, 2378824, 2169350]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423393, 83182166, 118450550, 118450550, 80216818, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66412004, 110689950, 107557216, 160767657, 175429710],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3310723, 3310723, 4976784, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6056835, 3558263, 3667142, 2390670, 2169350]⟩,
⟨48940,94600428432,14525045614,0,0,0,0,[87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 70062265, 99767946, 99767946, 71691251, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 63690440, 109963803, 107557216, 160239786, 175429710],[4534602, 4534602, 4534602, 4534602, 4534602, 4534602, 4534602, 5727915, 3969126, 3969126, 5598295, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6325992, 3583500, 3667142, 2399457, 2169350]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 110689950, 107557216, 161012543, 175429710],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3068156, 3068156, 4739840, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5942283, 3558263, 3667142, 2386594, 2169350]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 82587679, 87703578, 164740504, 164740504, 164740504, 164740504, 87703578, 87703578, 87703578, 87703578, 67168839, 112694905, 110775976, 160914452, 176523776],[3525980, 3525980, 3525980, 3525980, 3525980, 3525980, 3525980, 4581779, 3165318, 3165318, 4834023, 4536481, 2324539, 2324539, 2324539, 2324539, 4536481, 4536481, 4536481, 4536481, 5988168, 3488580, 3555273, 2388227, 2156141]⟩,
⟨65075,95389975859,28057911122,0,0,0,0,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 86654507, 104941751, 189891391, 189891391, 189891391, 189891391, 104941751, 104941751, 104941751, 104941751, 68467067, 113714223, 116853369, 161166255, 176732181],[3252505, 3252505, 3252505, 3252505, 3252505, 3252505, 3252505, 4264587, 2936570, 2936570, 4592251, 3758043, 1994756, 1994756, 1994756, 1994756, 3758043, 3758043, 3758043, 3758043, 5870380, 3453154, 3355423, 2384035, 2153625]⟩]
private theorem success : checkAll pk2_28_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_12_12_0 lg mn ≤ 107317224650558224 := by decide +kernel
theorem cert : Cert pk2_28_12_12_0 ![5000000000000,1490000000000,0,0] 107317224650558224 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_12_12_0 107317224650558224 ≤ 109847065549878269 := by decide +kernel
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
  | none => ![2076746964568,133946494200,20811843696,415156284]
  | some i => match i.val with
    | 1 => ![440467756697,116697532895,19844951584,406356398]
    | 3 => ![440467756697,116697532895,19844951584,406356398]
    | 4 => ![440467756697,116697532895,19844951584,406356398]
    | 5 => ![1873480759408,113975738742,19814944622,455933335]
    | 7 => ![1889593449608,113975738742,19814944622,451420667]
    | 9 => ![1726133981117,113975738742,21023465464,497199139]
    | 10 => ![2050184365468,116180657944,20516102222,424394224]
    | 12 => ![1986492781117,115257582050,23134668312,428910459]
    | 13 => ![2457642750608,114028707431,19814944622,449667204]
    | 15 => ![1967954689488,114988914675,19814944622,449667204]
    | 16 => ![2274467583668,119967724850,22760120806,371024551]
    | 17 => ![2124119333148,117252190462,21255952622,398683794]
    | 18 => ![2448001581117,123403284524,28570147336,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,116696752892,19843875872,135946601,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,116696752892,19843875872,135946601,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 123213798, 119726616, 156398788, 169722927],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 2513957, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5159456, 3177413, 3275009, 2463394, 2241602]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 123213798, 119726616, 156447458, 169722927],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 2500872, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5142106, 3177413, 3275009, 2462584, 2241602]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 123213799, 121152150, 155953712, 171051708],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 2637711, 3747829, 1841491, 1841491, 1841491, 1841491, 3747829, 3747829, 3747829, 3747829, 5318122, 3177413, 3235113, 2470803, 2222205]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619600, 138619601, 138619600, 138619600, 161981780, 106025487, 199155982, 199155982, 199155982, 199155982, 106025487, 106025487, 106025487, 106025487, 80326816, 124064718, 120553453, 156932539, 170501991],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2370460, 3720377, 1882906, 1882906, 1882906, 1882906, 3720377, 3720377, 3720377, 3720377, 4969179, 3153598, 3251868, 2454509, 2228842]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115445983, 216851237, 216851237, 216851237, 216851237, 115445983, 115445983, 115445983, 115445983, 79334919, 124488666, 123641776, 156740152, 171702605],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2422183, 3394812, 1722772, 1722772, 1722772, 1722772, 3394812, 3394812, 3394812, 3394812, 5037763, 3141733, 3165435, 2457712, 2214347]⟩,
⟨46746,114027927428,7948159370,0,0,0,0,[128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 181859745, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 86672336, 123213798, 119726616, 158163308, 169722927],[3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 2091721, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 4591191, 3177413, 3275009, 2434022, 2241602]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059792, 133059792, 133059792, 133059793, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 123213798, 119726616, 156684156, 169722927],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2437237, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5057725, 3177413, 3275009, 2458644, 2241602]⟩,
⟨48940,119966944847,9248530741,0,0,0,0,[153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 172923486, 114098680, 214320492, 214320492, 214320492, 214320492, 114098680, 114098680, 114098680, 114098680, 83819669, 126788441, 123200089, 157610009, 172422542],[2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2199607, 3439792, 1743604, 1743604, 1743604, 1743604, 3439792, 3439792, 3439792, 3439792, 4760781, 3077369, 3177797, 2443232, 2205655]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618592, 143618592, 165588722, 108686821, 204154974, 204154974, 204154974, 204154974, 108686821, 108686821, 108686821, 108686821, 81478237, 124962596, 121425918, 157155867, 171324047],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2310419, 3627882, 1827281, 1827281, 1827281, 1827281, 3627882, 3627882, 3627882, 3627882, 4899979, 3128469, 3227451, 2450792, 2218917]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134998067, 251394156, 251394156, 250671240, 251394156, 134998067, 134998067, 134998067, 134998067, 86522185, 131554356, 130051539, 158134185, 172856377],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2097400, 2883006, 1440680, 1440680, 1444382, 1440680, 2883006, 2883006, 2883006, 2883006, 4600118, 2958597, 2991585, 2434507, 2200417]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 163277644, 106981623, 200951967, 200951967, 200951967, 200951967, 106981623, 106981623, 106981623, 106981623, 80740486, 124387298, 120866903, 157012774, 170797331],[2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2348889, 3687147, 1861223, 1861223, 1861223, 1861223, 3687147, 3687147, 3687147, 3687147, 4943838, 3144570, 3243096, 2453174, 2225276]⟩]
private theorem success : checkAll pk2_28_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_16_0_0 lg mn ≤ 118664264560298657 := by decide +kernel
theorem cert : Cert pk2_28_16_0_0 ![5000000000000,1490000000000,0,0] 118664264560298657 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_16_0_0 118664264560298657 ≤ 121194105459618702 := by decide +kernel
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
  | none => ![1127444579223,99465215600,27293174713,481372079]
  | some i => match i.val with
    | 1 => ![440467445062,115230780851,20175971253,406356056]
    | 3 => ![415725217396,115230780851,20175971253,432164437]
    | 4 => ![415725217396,115230780851,20175971253,432164437]
    | 5 => ![972853720069,91516521892,20145964317,672958632]
    | 7 => ![1171212953909,91516521892,20145964317,672958632]
    | 9 => ![917749114129,91516521892,20145964317,672958632]
    | 10 => ![1064830795629,93619777704,20172581761,672958632]
    | 12 => ![849604579223,93062786965,21517255320,648055243]
    | 13 => ![1231089458689,91516521892,20145964317,672958632]
    | 15 => ![995484981669,92034035251,20145964317,672958632]
    | 16 => ![820727677349,94192022030,20145964317,672958632]
    | 17 => ![1076556609769,93887919877,20145964317,672958632]
    | 18 => ![1044082979223,93145333022,22875123800,596568248]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2862185,100334165,3945200,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 114622104, 86762330, 168250965, 168250965, 168250965, 168250965, 86762330, 86762330, 86762330, 86762330, 67388104, 123213799, 119726616, 148117535, 162860960],[5960029, 5960029, 5960029, 5960029, 5960029, 5960029, 5960029, 7241025, 5025924, 5025924, 3421600, 4585841, 2266104, 2266104, 2266104, 2266104, 4585841, 4585841, 4585841, 4585841, 5968274, 3177413, 3275009, 2601243, 2355825]⟩,
⟨66736,115230000848,20174895541,128310011,3034785,94698049,4183354,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 123213799, 119726616, 148042798, 162860960],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 3463552, 4640159, 2266104, 2266104, 2266104, 2266104, 4640159, 4640159, 4640159, 4640159, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,115230000848,20174895541,128310011,3034785,94698049,4183354,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002778, 123213798, 119726616, 148042798, 162860960],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 3463552, 4640159, 2266104, 2266104, 2266104, 2266104, 4640159, 4640159, 4640159, 4640159, 6003235, 3177413, 3275009, 2602487, 2355825]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 131289819, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72708836, 123213798, 119726616, 149149538, 162860960],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3378435, 3378435, 2964404, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5517324, 3177413, 3275009, 2584065, 2355825]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 96374955, 136118666, 136118666, 140966821, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 75797966, 123213798, 119726616, 149748702, 162860960],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4112497, 2858408, 2858408, 2751987, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5282324, 3177413, 3275009, 2574091, 2355825]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 128601524, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 71850668, 123213798, 119726616, 148983089, 162860960],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 3026626, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5585610, 3177413, 3275009, 2586835, 2355825]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 135776939, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74141231, 123213798, 119726616, 149427364, 162860960],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 2865909, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5403347, 3177413, 3275009, 2579440, 2355825]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 125277070, 94506413, 177518802, 177518802, 177518802, 177518802, 94506413, 94506413, 94506413, 94506413, 70789423, 124751649, 121344115, 148777251, 163468830],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 3119668, 4193029, 2144129, 2144129, 2144129, 2144129, 4193029, 4193029, 4193029, 4193029, 5670054, 3134373, 3229740, 2590262, 2345707]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 100870191, 136118666, 136118666, 143887914, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 76730448, 123213798, 119726616, 149929565, 162860960],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3922550, 2858408, 2858408, 2687868, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5217848, 3177413, 3275009, 2571080, 2355825]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423393, 83182166, 118450550, 118450550, 132393890, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 73061282, 123213798, 119726616, 149217898, 162860960],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3310723, 3310723, 2940169, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5489280, 3177413, 3275009, 2582927, 2355825]⟩,
⟨48940,94191242027,14610160894,0,0,0,0,[87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 70062265, 99767946, 99767946, 123868323, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 70339718, 123213798, 119726616, 148690026, 162860960],[4534602, 4534602, 4534602, 4534602, 4534602, 4534602, 4534602, 5727915, 3969126, 3969126, 3159095, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5705838, 3177413, 3275009, 2591714, 2355825]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 136348997, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74323846, 123213798, 119726616, 149462783, 162860960],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3068156, 3068156, 2853352, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5388816, 3177413, 3275009, 2578850, 2355825]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 134764751, 99390832, 186693589, 186693589, 186693589, 186693589, 99390832, 99390832, 99390832, 99390832, 73818117, 124833745, 122945375, 149364693, 163955026],[3525980, 3525980, 3525980, 3525980, 3525980, 3525980, 3525980, 4581779, 3165318, 3165318, 2888127, 3985061, 2033363, 2033363, 2033363, 2033363, 3985061, 3985061, 3985061, 3985061, 5429057, 3132076, 3184926, 2580483, 2337614]⟩,
⟨65075,99464435597,27292048504,0,0,0,0,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 138831578, 105087507, 216340661, 216340661, 202924354, 216340661, 105087507, 105087507, 105087507, 105087507, 75116345, 130524274, 128119629, 149616495, 164163430],[3252505, 3252505, 3252505, 3252505, 3252505, 3252505, 3252505, 4264587, 2936570, 2936570, 2798857, 3752977, 1726974, 1726974, 1837411, 1726974, 3752977, 3752977, 3752977, 3752977, 5329454, 2981208, 3040113, 2576292, 2334145]⟩]
private theorem success : checkAll pk2_28_20_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_20_20_0 lg mn ≤ 107193029667930120 := by decide +kernel
theorem cert : Cert pk2_28_20_20_0 ![5000000000000,1490000000000,0,0] 107193029667930120 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_20_20_0 107193029667930120 ≤ 109722870567250165 := by decide +kernel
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
  | none => ![1127444568180,99465215600,27293174713,481372079]
  | some i => match i.val with
    | 1 => ![440467429084,115230780851,20175971253,406356056]
    | 3 => ![415725206353,115230780851,20175971253,432164437]
    | 4 => ![415725206353,115230780851,20175971253,432164289]
    | 5 => ![972853704091,91516521892,20145964289,672958632]
    | 7 => ![1171212937931,91516521892,20145964289,672958632]
    | 9 => ![917749098151,91516521892,20145964289,672958632]
    | 10 => ![1064830779651,93619777704,20172581761,672958632]
    | 12 => ![849604568180,93062786965,21517271452,648055243]
    | 13 => ![1231089442711,91516521892,20145964289,672958632]
    | 15 => ![995484965691,92034035251,20145964289,672958632]
    | 16 => ![820727992431,94192022030,20145964289,672958632]
    | 17 => ![1076556593791,93887919877,20145964289,672958632]
    | 18 => ![1044082968180,93145333022,22875139932,596568248]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2862185,100334165,3945200,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 114622104, 86762330, 168250965, 168250965, 168250965, 168250965, 86762330, 86762330, 86762330, 86762330, 67388104, 123213798, 119726616, 154422962, 169722927],[5960029, 5960029, 5960029, 5960029, 5960029, 5960029, 5960029, 7241025, 5025924, 5025924, 3421600, 4585841, 2266104, 2266104, 2266104, 2266104, 4585841, 4585841, 4585841, 4585841, 5968274, 3177413, 3275009, 2496284, 2241602]⟩,
⟨66736,115230000848,20174895541,128310011,3034785,94698049,4183354,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833847, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 123213798, 119726616, 154348225, 169722927],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208656, 7499152, 5208821, 5208821, 3463552, 4640159, 2266104, 2266104, 2266104, 2266104, 4640159, 4640159, 4640159, 4640159, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,115230000848,20174895541,128310011,3034785,94698049,4183354,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 123213798, 119726616, 154348225, 169722927],[6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 7499152, 5208821, 5208821, 3463552, 4640159, 2266104, 2266104, 2266104, 2266104, 4640159, 4640159, 4640159, 4640159, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 131289819, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72708836, 123213798, 119726616, 155454965, 169722927],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3378435, 3378435, 2964404, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5517324, 3177413, 3275009, 2479105, 2241602]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 96374955, 136118666, 136118666, 140966821, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 75797966, 123213798, 119726616, 156054129, 169722927],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4112497, 2858408, 2858408, 2751987, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5282324, 3177413, 3275009, 2469131, 2241602]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 128601524, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 71850668, 123213799, 119726616, 155288516, 169722927],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 3026626, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5585610, 3177413, 3275009, 2481876, 2241602]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 135776939, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74141231, 123213798, 119726616, 155732791, 169722927],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 2865909, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5403347, 3177413, 3275009, 2474480, 2241602]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 125277070, 94506413, 177518802, 177518802, 177518802, 177518802, 94506413, 94506413, 94506413, 94506413, 70789423, 124751649, 121344115, 155082678, 170330797],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 3119668, 4193029, 2144129, 2144129, 2144129, 2144129, 4193029, 4193029, 4193029, 4193029, 5670054, 3134373, 3229740, 2485302, 2231483]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 100870191, 136118666, 136118666, 143887914, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 76730448, 123213799, 119726616, 156234992, 169722927],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3922550, 2858408, 2858408, 2687868, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5217848, 3177413, 3275009, 2466121, 2241602]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423393, 83182166, 118450550, 118450550, 132393890, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 73061282, 123213798, 119726616, 155523325, 169722927],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3310723, 3310723, 2940169, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5489280, 3177413, 3275009, 2477967, 2241602]⟩,
⟨48940,94191242027,14610160894,0,0,0,0,[87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 70062265, 99767946, 99767946, 123868323, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 70339718, 123213798, 119726616, 154995454, 169722927],[4534602, 4534602, 4534602, 4534602, 4534602, 4534602, 4534602, 5727915, 3969126, 3969126, 3159095, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5705838, 3177413, 3275009, 2486754, 2241602]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 136348997, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74323846, 123213799, 119726616, 155768210, 169722927],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3068156, 3068156, 2853352, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5388816, 3177413, 3275009, 2473891, 2241602]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 134764751, 99390832, 186693589, 186693589, 186693589, 186693589, 99390832, 99390832, 99390832, 99390832, 73818117, 124833745, 122945375, 155670120, 170816993],[3525980, 3525980, 3525980, 3525980, 3525980, 3525980, 3525980, 4581779, 3165318, 3165318, 2888127, 3985061, 2033363, 2033363, 2033363, 2033363, 3985061, 3985061, 3985061, 3985061, 5429057, 3132076, 3184926, 2475524, 2225039]⟩,
⟨65075,99464435597,27292048504,0,0,0,0,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 138831578, 105087507, 216340661, 216340661, 216340661, 216340661, 105087507, 105087507, 105087507, 105087507, 75116345, 130524274, 128119629, 155921922, 171025397],[3252505, 3252505, 3252505, 3252505, 3252505, 3252505, 3252505, 4264587, 2936570, 2936570, 2798857, 3752977, 1726974, 1726974, 1726974, 1726974, 3752977, 3752977, 3752977, 3752977, 5329454, 2981208, 3040113, 2471332, 2222523]⟩]
private theorem success : checkAll pk2_28_20_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_20_4_0 lg mn ≤ 109199258396086691 := by decide +kernel
theorem cert : Cert pk2_28_20_4_0 ![5000000000000,1490000000000,0,0] 109199258396086691 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_20_4_0 109199258396086691 ≤ 111729099295406736 := by decide +kernel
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
  | none => ![2076746964568,133946494200,20811843696,418711414]
  | some i => match i.val with
    | 1 => ![440467756696,117505064259,19860538839,406356398]
    | 3 => ![440467756696,117505064259,19860538839,406356398]
    | 4 => ![440467756696,117505064259,19860538839,406356398]
    | 5 => ![1873480759408,115258031597,20007800375,455933335]
    | 7 => ![1889593449608,115258031597,20007800375,451421450]
    | 9 => ![1726133981117,115258031597,21026434775,497199139]
    | 10 => ![2050184365468,116180657944,20516102375,429943170]
    | 12 => ![1942524781117,117093745090,23666407342,438568347]
    | 13 => ![2457412332848,115258031597,20007800375,451421450]
    | 15 => ![1967954689488,115258031597,20007800375,451421450]
    | 16 => ![2279603181117,120069397223,22811511684,370169111]
    | 17 => ![2124119333148,117252190462,21255952775,398683803]
    | 18 => ![2448001581117,123403284524,28570147118,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,115257251594,11802480993,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 115463910, 112405108, 156398788, 169919892],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3081832, 4039485, 2168505, 2168505, 2168505, 2168505, 4039485, 4039485, 4039485, 4039485, 5338660, 3394310, 3498652, 2463394, 2238323]⟩,
⟨49888,115257251594,9727195571,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 115463910, 112405108, 156447458, 169919892],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3059832, 4039485, 2155352, 2155352, 2155352, 2155352, 4039485, 4039485, 4039485, 4039485, 5321310, 3394310, 3498652, 2462584, 2238323]⟩,
⟨53272,115257251594,12874577904,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102844, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 115463910, 113606328, 155953712, 171051708],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3283013, 4039485, 2311278, 2311278, 2311278, 2311278, 4039485, 4039485, 4039485, 4039485, 5518941, 3394310, 3456904, 2470803, 2222205]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 135249522, 99931267, 187447242, 187447242, 187447242, 187447242, 99931267, 99931267, 99931267, 99931267, 77735084, 116295914, 113004520, 156932539, 170484672],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2877486, 3962225, 2024264, 2024264, 2024264, 2024264, 3962225, 3962225, 3962225, 3962225, 5148383, 3371025, 3477820, 2454509, 2229051]⟩,
⟨51784,117092965087,9759480826,0,0,0,0,[131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 129997308, 111264494, 180168006, 180168006, 180168006, 180168006, 111264494, 111264494, 111264494, 111264494, 76058452, 117289634, 116719894, 156607342, 171592685],[2963295, 2963295, 2963295, 2963295, 2963295, 2963295, 2963295, 2963295, 2963295, 2963295, 2992776, 3538295, 2112145, 2112145, 2112145, 2112145, 3538295, 3538295, 3538295, 3538295, 5264313, 3343213, 3359159, 2459923, 2215674]⟩,
⟨46746,115257251594,7683129082,0,0,0,0,[134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 155116238, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84077013, 115463910, 112405108, 158162612, 169919892],[2897993, 2897993, 2897993, 2897993, 2897993, 2897993, 2897993, 2897993, 2897993, 2897993, 2484743, 4039485, 2062571, 2062571, 2062571, 2062571, 4039485, 4039485, 4039485, 4039485, 4745482, 3394310, 3498652, 2434034, 2238323]⟩,
⟨49416,115257251594,9566948544,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 115463910, 112405108, 156684156, 169919892],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2965543, 4039485, 2091387, 2091387, 2091387, 2091387, 4039485, 4039485, 4039485, 4039485, 5236929, 3394310, 3498652, 2458644, 2238323]⟩,
⟨48940,120068617220,9227381767,0,0,0,0,[154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 146441770, 108189317, 202958985, 202924354, 202958985, 202958985, 108189317, 108189317, 108189317, 108189317, 81307916, 119082004, 115711758, 157625521, 172435381],[2501138, 2501138, 2501138, 2501138, 2501138, 2501138, 2501138, 2501138, 2501138, 2501138, 2631809, 3645173, 1837126, 1837411, 1837126, 1837126, 3645173, 3645173, 3645173, 3645173, 4910104, 3293050, 3387373, 2442974, 2205500]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 138856464, 102592601, 192446234, 192446234, 192446234, 192446234, 102592601, 102592601, 102592601, 102592601, 78886505, 117193791, 113876986, 157155867, 171306728],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2798311, 3849770, 1963912, 1963912, 1963912, 1963912, 3849770, 3849770, 3849770, 3849770, 5068768, 3345896, 3447497, 2450792, 2219126]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 128903846, 202924354, 214344946, 214344946, 214344946, 128903846, 128903846, 128903846, 128903846, 83930453, 123564836, 122502606, 158134185, 172856377],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2492386, 3018165, 1837411, 1743402, 1743402, 1743402, 3018165, 3018165, 3018165, 3018165, 4754195, 3167589, 3197317, 2434507, 2200417]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 136545386, 100887403, 189243227, 189243227, 189243227, 189243227, 100887403, 100887403, 100887403, 100887403, 78148754, 116618494, 113317970, 157012774, 170780012],[2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2849041, 3921823, 2002581, 2002581, 2002581, 2002581, 3921823, 3921823, 3921823, 3921823, 5119780, 3361997, 3466926, 2453174, 2225485]⟩]
private theorem success : checkAll pk2_28_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_0_0 lg mn ≤ 116967795321183074 := by decide +kernel
theorem cert : Cert pk2_28_24_0_0 ![5000000000000,1490000000000,0,0] 116967795321183074 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_0_0 116967795321183074 ≤ 119497636220503119 := by decide +kernel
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
  | none => ![2076746980545,133946494200,20811843696,422613585]
  | some i => match i.val with
    | 1 => ![440467767739,116628465585,19860538839,406356398]
    | 3 => ![440467767739,116628465585,19860538839,406356398]
    | 4 => ![440467767739,116628465585,19860538839,406356398]
    | 5 => ![1873480775385,116150328595,20454766501,455933335]
    | 7 => ![1889593465585,116150328595,20454766501,451420667]
    | 9 => ![1726133992159,116150328595,21026434801,497199881]
    | 10 => ![2050184381445,116180657944,20516102401,436033201]
    | 12 => ![1907628792159,118551037052,24088431525,446369871]
    | 13 => ![2456878017985,116150328595,20454766501,439129843]
    | 15 => ![1967954705465,116150328595,20454766501,439129843]
    | 16 => ![2291505592159,120305033737,22930614293,368186503]
    | 17 => ![2124119349125,117252190462,21255952801,398683811]
    | 18 => ![2448001592159,123403284524,26784578477,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358207, 100432974, 148042798, 162860960],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358207, 100432974, 148042798, 162860960],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,116149548592,11604538870,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816083, 91816083, 91816083, 70925659, 103936882, 101169100, 150093361, 163554554],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 4017464, 4328855, 2845942, 2845942, 2845942, 2845942, 4328855, 4328855, 4328855, 4328855, 5659214, 3792967, 3909920, 2568354, 2344280]⟩,
⟨49888,116149548592,9533881088,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816083, 91816083, 91816083, 71176589, 103936882, 101169100, 150142031, 163554554],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3984249, 4328855, 2822028, 2822028, 2822028, 2822028, 4328855, 4328855, 4328855, 4328855, 5639247, 3792967, 3909920, 2567544, 2344280]⟩,
⟨53272,116149548592,12686470180,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 103936882, 101843238, 149648285, 164189741],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 4348063, 4328855, 3079174, 3079174, 3079174, 3079174, 4328855, 4328855, 4328855, 4328855, 5855510, 3792967, 3881434, 2575763, 2333707]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619600, 107244501, 92036715, 148634063, 148634063, 148634063, 148634063, 92036715, 92036715, 92036715, 92036715, 73677538, 103994858, 101241430, 150627112, 163622705],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 3678010, 4317716, 2592645, 2592645, 2592645, 2592645, 4317716, 4317716, 4317716, 4317716, 5440243, 3790952, 3906864, 2559469, 2343146]⟩,
⟨51784,118550257049,9434327945,0,0,0,0,[128980942, 128980942, 128980942, 128980942, 128980942, 128980942, 128980942, 128980942, 128980942, 128980942, 100289883, 101940098, 138995404, 138995404, 138995404, 138995404, 101940098, 101940098, 101940098, 101940098, 71457458, 108525960, 105454471, 150196508, 164643478],[3016008, 3016008, 3016008, 3016008, 3016008, 3016008, 3016008, 3016008, 3016008, 3016008, 3947071, 3877341, 2795261, 2795261, 2795261, 2795261, 3877341, 3877341, 3877341, 3877341, 5616898, 3633473, 3740223, 2566637, 2326154]⟩,
⟨46746,116149548592,7490758560,0,0,0,0,[138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 127085146, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816083, 91816082, 91816083, 80011144, 103936882, 101169100, 151855571, 163554554],[2812608, 2812608, 2812608, 2812608, 2812608, 2812608, 2812608, 2812608, 2812608, 2812608, 3069065, 4328855, 2205138, 2205138, 2205138, 2205138, 4328855, 4328855, 4328855, 4328855, 4991006, 3792967, 3909920, 2539020, 2344280]⟩,
⟨49416,116149548592,9374748573,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 103936882, 101169100, 150378729, 163554554],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 3822714, 4328855, 2705728, 2705728, 2705728, 2705728, 4328855, 4328855, 4328855, 4328855, 5542142, 3792967, 3909920, 2563604, 2344280]⟩,
⟨48940,120304253734,9178366776,0,0,0,0,[154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 119017404, 100723194, 164950557, 164950557, 164950557, 164950557, 100723194, 100723194, 100723194, 100723194, 77435728, 107120842, 104089120, 151356046, 165603170],[2487742, 2487742, 2487742, 2487742, 2487742, 2487742, 2487742, 2487742, 2487742, 2487742, 3294858, 3928762, 2321042, 2321042, 2321042, 2321042, 3928762, 3928762, 3928762, 3928762, 5169082, 3682308, 3787676, 2547335, 2310179]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 110851443, 94698049, 153633055, 153633055, 153633055, 153633055, 94698049, 94698049, 94698049, 94698049, 74828959, 105088087, 102113896, 150850440, 164444761],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 3552650, 4183354, 2509432, 2509432, 2509432, 2509432, 4183354, 4183354, 4183354, 4183354, 5349326, 3752957, 3869998, 2555752, 2329462]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 114586374, 175531767, 175531767, 175531767, 175531767, 114586374, 114586374, 114586374, 114586374, 79872907, 111797983, 108633889, 151828758, 165994410],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 3081185, 3422842, 2168118, 2168118, 2168118, 2168118, 3422842, 3422842, 3422842, 3422842, 5000564, 3519753, 3629722, 2539467, 2303666]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 108540365, 92992851, 150430048, 150430048, 150430048, 150430048, 92992851, 92992851, 92992851, 92992851, 74091208, 104512790, 101554880, 150707347, 163918044],[2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 3632972, 4269444, 2562749, 2562749, 2562749, 2562749, 4269444, 4269444, 4269444, 4269444, 5407327, 3772952, 3893619, 2558134, 2338229]⟩]
private theorem success : checkAll pk2_28_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_24_0 lg mn ≤ 112462088032749465 := by decide +kernel
theorem cert : Cert pk2_28_24_24_0 ![5000000000000,1490000000000,0,0] 112462088032749465 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_24_0 112462088032749465 ≤ 114991928932069510 := by decide +kernel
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
  | none => ![2076746964568,133946494200,20811843696,422613585]
  | some i => match i.val with
    | 1 => ![440467756696,116640990010,19860538839,406452313]
    | 3 => ![440467756696,116640990010,19860538839,406452313]
    | 4 => ![440467756696,116640990010,19860538839,406452313]
    | 5 => ![1873480759408,116150328595,20454766476,455933335]
    | 7 => ![1889593449608,116150328595,20454766476,451420667]
    | 9 => ![1726133981117,116150328595,21255621333,497199139]
    | 10 => ![2050184365468,116180657944,20516102376,436033201]
    | 12 => ![1894394150668,119103729893,23824016597,450076235]
    | 13 => ![2456878002008,116150328595,20454766476,439129843]
    | 15 => ![1967954689488,116150328595,20454766476,439129843]
    | 16 => ![2291505581117,120305033737,22930614755,368186503]
    | 17 => ![2124119333148,117252190462,21255952776,398683214]
    | 18 => ![2448001581117,123403284524,28019946931,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 102255960, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3863995, 2497528, 2241602]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772199, 80772199, 80772198, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 102255960, 154348225, 169722927],[4941952, 4941952, 4941953, 4941952, 4941953, 4941952, 4941952, 4941952, 4941952, 4941952, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3863995, 2497528, 2241602]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358207, 102255960, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3863995, 2497528, 2241602]⟩,
⟨53888,116149548592,11604538870,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816083, 91816082, 70925659, 103936882, 102992086, 156398788, 170416521],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 4017464, 4328855, 2845942, 2845942, 2845942, 2845942, 4328855, 4328855, 4328855, 4328855, 5659214, 3792967, 3832890, 2463394, 2230056]⟩,
⟨49888,116149548592,9533881088,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 103936882, 102992086, 156447458, 170416521],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3984249, 4328855, 2822028, 2822028, 2822028, 2822028, 4328855, 4328855, 4328855, 4328855, 5639247, 3792967, 3832890, 2462584, 2230056]⟩,
⟨53272,116149548592,12686470180,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 103936882, 103936882, 155953712, 171051708],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 4348063, 4328855, 3079174, 3079174, 3079174, 3079174, 4328855, 4328855, 4328855, 4328855, 5855510, 3792967, 3792967, 2470803, 2222205]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619601, 138619601, 138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 107244501, 92036715, 148634063, 148634063, 148634063, 148634063, 92036715, 92036715, 92036715, 92036715, 73677538, 103994858, 103064416, 156932539, 170484672],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 3678010, 4317716, 2592645, 2592645, 2592645, 2592645, 4317716, 4317716, 4317716, 4317716, 5440243, 3790952, 3829833, 2454509, 2229051]⟩,
⟨51784,119102949890,9311010399,0,0,0,0,[128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 99644229, 103936882, 138100568, 138100568, 138100568, 138100568, 103936882, 103936882, 103936882, 103936882, 71251350, 109582461, 106965650, 156461959, 171472358],[3041051, 3041051, 3041051, 3041051, 3041051, 3041051, 3041051, 3041051, 3041051, 3041051, 3974353, 3792967, 2814904, 2814904, 2814904, 2814904, 3792967, 3792967, 3792967, 3792967, 5633298, 3596754, 3687702, 2462343, 2217127]⟩,
⟨46746,116149548592,7490758560,0,0,0,0,[138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 127085146, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80011144, 103936882, 102992086, 158160998, 170416521],[2812608, 2812608, 2812608, 2812608, 2812608, 2812608, 2812608, 2812608, 2812608, 2812608, 3069065, 4328855, 2205138, 2205138, 2205138, 2205138, 4328855, 4328855, 4328855, 4328855, 4991006, 3792967, 3832890, 2434061, 2230056]⟩,
⟨49416,116149548592,9374748573,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816083, 91816083, 72396943, 103936882, 102992086, 156684156, 170416521],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 3822714, 4328855, 2705728, 2705728, 2705728, 2705728, 4328855, 4328855, 4328855, 4328855, 5542142, 3792967, 3832890, 2458644, 2230056]⟩,
⟨48940,120304253734,9178366776,0,0,0,0,[154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 119017404, 100723194, 164950557, 164950557, 164950557, 164950557, 100723194, 100723194, 100723194, 100723194, 77435728, 108996925, 105912106, 157661473, 172465137],[2487742, 2487742, 2487742, 2487742, 2487742, 2487742, 2487742, 2487742, 2487742, 2487742, 3294858, 3928762, 2321042, 2321042, 2321042, 2321042, 3928762, 3928762, 3928762, 3928762, 5169082, 3617104, 3724318, 2442376, 2205141]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 110851443, 94698049, 153633055, 153633055, 153633055, 153633055, 94698049, 94698049, 94698049, 94698049, 74828959, 106043148, 103936882, 157155867, 171306728],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 3552650, 4183354, 2509432, 2509432, 2509432, 2509432, 4183354, 4183354, 4183354, 4183354, 5349326, 3719764, 3792967, 2450792, 2219126]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 114586374, 175531767, 175531767, 175531767, 175531767, 114586374, 114586374, 114586374, 114586374, 79872907, 115173299, 111913677, 158134185, 172856377],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 3081185, 3422842, 2168118, 2168118, 2168118, 2168118, 3422842, 3422842, 3422842, 3422842, 5000564, 3402443, 3515732, 2434507, 2200417]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 108540365, 92992851, 150430048, 150430048, 150430048, 150430048, 92992851, 92992851, 92992851, 92992851, 74091208, 106388872, 103377866, 157012774, 170780012],[2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 3632972, 4269444, 2562749, 2562749, 2562749, 2562749, 4269444, 4269444, 4269444, 4269444, 5407327, 3707748, 3816589, 2453174, 2225485]⟩]
private theorem success : checkAll pk2_28_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_8_0 lg mn ≤ 114555441551262030 := by decide +kernel
theorem cert : Cert pk2_28_24_8_0 ![5000000000000,1490000000000,0,0] 114555441551262030 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_8_0 114555441551262030 ≤ 117085282450582075 := by decide +kernel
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
  | none => ![1127444568181,95390755862,28059037331,481375294]
  | some i => match i.val with
    | 1 => ![440467429085,115230780851,20175971253,406356056]
    | 3 => ![415725206354,115230780851,20175971253,432164437]
    | 4 => ![415725206354,115230780851,20175971253,432164437]
    | 5 => ![972853704092,91516521892,20145964291,755354766]
    | 7 => ![1171212937932,91516521892,20145964291,755354766]
    | 9 => ![917749098152,91516521892,20145964291,755354766]
    | 10 => ![1064830779652,93619777704,20172581761,755354766]
    | 12 => ![849604568181,93062786965,21517271424,707683598]
    | 13 => ![1231089442712,91516521892,20145964291,755354766]
    | 15 => ![995484965692,92034035251,20145964291,755354766]
    | 16 => ![820727992432,95412280791,20145964291,755354766]
    | 17 => ![1076556593792,93887919877,20145964291,755354766]
    | 18 => ![1044082968181,93145333022,22875139904,660490702]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2862185,100334165,3945200,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 103705392, 103936882, 154422962, 169722927],[5960029, 5960029, 5960029, 5960029, 5960029, 5960029, 5960029, 7241025, 5025924, 5025924, 6453795, 5294408, 2842581, 2842581, 2842581, 2842581, 5294408, 5294408, 5294408, 5294408, 6641769, 3802749, 3792967, 2496284, 2241602]⟩,
⟨66736,115230000848,20174895541,128310011,3034785,94698049,4183354,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 103936882, 154348225, 169722927],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,115230000848,20174895541,128310011,3034785,94698049,4183354,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353501, 103358206, 103936882, 154348225, 169722927],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 103936882, 103936882, 155454965, 169722927],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3378435, 3378435, 5053125, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6088812, 3792967, 3792967, 2479105, 2241602]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003973, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 96374955, 136118666, 136118666, 88789750, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 69148688, 103936882, 103936882, 156054129, 169722927],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4112497, 2858408, 2858408, 4481644, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5808537, 3792967, 3792967, 2469131, 2241602]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 103936882, 103936882, 155288516, 169722927],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 5239006, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6170939, 3792967, 3792967, 2481876, 2241602]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 67491953, 106964169, 103936882, 155732791, 169722927],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 4773848, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5958852, 3687753, 3792967, 2474480, 2241602]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 82819159, 155565717, 155565717, 155565717, 155565717, 82819159, 82819159, 82819159, 82819159, 64140145, 106770044, 105554381, 155082678, 170330797],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 5486199, 4820261, 2477261, 2477261, 2477261, 2477261, 4820261, 4820261, 4820261, 4820261, 6279844, 3694500, 3736751, 2485302, 2231483]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 100870191, 136118666, 136118666, 91710842, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70081170, 103936882, 103936882, 156234992, 169722927],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3922550, 2858408, 2858408, 4334168, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5726410, 3792967, 3792967, 2466121, 2241602]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423393, 83182166, 118450550, 118450550, 80216818, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66412004, 104926135, 103936882, 155523325, 169722927],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3310723, 3310723, 4976784, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6056835, 3758586, 3792967, 2477967, 2241602]⟩,
⟨48940,94191242027,14610160894,0,0,0,0,[87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 70062265, 99767946, 99767946, 71691251, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 63690440, 106364851, 103936882, 154995454, 169722927],[4534602, 4534602, 4534602, 4534602, 4534602, 4534602, 4534602, 5727915, 3969126, 3969126, 5598295, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6325992, 3708583, 3792967, 2486754, 2241602]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 106964169, 103936882, 155768210, 169722927],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3068156, 3068156, 4739840, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5942283, 3687753, 3792967, 2473891, 2241602]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 82587679, 87703578, 164740504, 164740504, 164740504, 164740504, 87703578, 87703578, 87703578, 87703578, 67168839, 107050439, 107155641, 155670120, 170816993],[3525980, 3525980, 3525980, 3525980, 3525980, 3525980, 3525980, 4581779, 3165318, 3165318, 4834023, 4536481, 2324539, 2324539, 2324539, 2324539, 4536481, 4536481, 4536481, 4536481, 5988168, 3684755, 3681099, 2475524, 2225039]⟩,
⟨65075,95389975859,28057911122,0,0,0,0,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 86654507, 104941751, 189891391, 189891391, 189891391, 189891391, 104941751, 104941751, 104941751, 104941751, 68467067, 110668682, 113233034, 155921922, 171025397],[3252505, 3252505, 3252505, 3252505, 3252505, 3252505, 3252505, 4264587, 2936570, 2936570, 4592251, 3758043, 1994756, 1994756, 1994756, 1994756, 3758043, 3758043, 3758043, 3758043, 5870380, 3559002, 3469878, 2471332, 2222523]⟩]
private theorem success : checkAll pk2_28_28_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_12_0 lg mn ≤ 105374064598234576 := by decide +kernel
theorem cert : Cert pk2_28_28_12_0 ![5000000000000,1490000000000,0,0] 105374064598234576 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_12_0 105374064598234576 ≤ 107903905497554621 := by decide +kernel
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
  | none => ![1614020981229,130303919498,21496526322,438750510]
  | some i => match i.val with
    | 1 => ![440467445062,121053098501,18861978427,406356277]
    | 3 => ![415725217396,121053098501,18861978427,430886211]
    | 4 => ![415725217396,121053098501,18861978427,430886211]
    | 5 => ![1429347436729,106261007803,18831971490,554068895]
    | 7 => ![1448792245829,106261007803,18831971490,554068895]
    | 9 => ![1329850995389,106358697382,18831971490,554068895]
    | 10 => ![1564293120749,106261007803,18831971490,554068895]
    | 12 => ![1379338175249,107183651210,21745062413,518877599]
    | 13 => ![1850476613509,106261007803,18831971490,554068895]
    | 15 => ![1485477004429,106261007803,18831971490,554068895]
    | 16 => ![1651501277009,108580521751,19881815190,505715374]
    | 17 => ![1604608283309,107003070172,19317300090,529569614]
    | 18 => ![1736394949983,109888119938,24991986945,406410167]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103358207, 100432974, 148117535, 162860960],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 6216917, 5101118, 3652991, 3652991, 3652991, 3652991, 5101118, 5101118, 5101118, 5101118, 6641769, 3817419, 3941025, 2601243, 2355825]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 103936882, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 103358207, 100432974, 149632553, 162860960],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3792967, 3371924, 3371924, 4459813, 4522211, 2590521, 2590521, 2590521, 2590521, 4522211, 4522211, 4522211, 4522211, 5862869, 3817419, 3941025, 2576024, 2355825]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 103936882, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986220, 87986220, 87986220, 68852676, 103358206, 100432974, 149691288, 162860960],[3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3792967, 3327658, 3327658, 4411920, 4522211, 2564193, 2564193, 2564193, 2564193, 4522211, 4522211, 4522211, 4522211, 5835394, 3817419, 3941025, 2575047, 2355825]⟩,
⟨53272,106357917379,14750672421,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986220, 87986220, 67000355, 103358207, 100432974, 149332014, 162860960],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 4728171, 4522211, 2758534, 2758534, 2758534, 2758534, 4522211, 4522211, 4522211, 4522211, 6003454, 3817419, 3941025, 2581027, 2355825]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 103358207, 100432974, 150040170, 162860960],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3792967, 3064722, 3064722, 4136558, 4522211, 2407806, 2407806, 2407806, 2407806, 4522211, 4522211, 4522211, 4522211, 5681035, 3817419, 3941025, 2569239, 2355825]⟩,
⟨51784,107182871207,11970633882,0,0,0,0,[112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 103553878, 112196002, 112196002, 86782452, 94698049, 144693891, 144693891, 144693891, 144693891, 94698049, 94698049, 94698049, 94698049, 67771040, 105713113, 103868634, 149481495, 164051697],[3505920, 3505920, 3505920, 3505920, 3505920, 3505920, 3505920, 3809151, 3505920, 3505920, 4584645, 4183354, 2670176, 2670176, 2670176, 2670176, 4183354, 4183354, 4183354, 4183354, 5933531, 3731234, 3795851, 2578539, 2336005]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 103936882, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986221, 75108275, 103358207, 100432974, 150904616, 162860960],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3792967, 3064722, 3064722, 3590338, 4522211, 2315701, 2315701, 2315701, 2315701, 4522211, 4522211, 4522211, 4522211, 5330012, 3817419, 3941025, 2554850, 2355825]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 103936882, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986220, 87986220, 87986220, 69423985, 103358206, 100432974, 149802098, 162860960],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3792967, 3244146, 3244146, 4321566, 4522211, 2514522, 2514522, 2514522, 2514522, 4522211, 4522211, 4522211, 4522211, 5783560, 3817419, 3941025, 2573202, 2355825]⟩,
⟨48940,108579741748,11617194436,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 104632289, 101670998, 150303591, 164027453],[2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 3155786, 2897585, 2897585, 3956785, 4331553, 2289728, 2289728, 2289728, 2289728, 4331553, 4331553, 4331553, 4331553, 5572967, 3768798, 3888712, 2564854, 2336408]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 113693081, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 103947198, 101005296, 150161946, 163400214],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3453889, 2981311, 2981311, 4053451, 4434073, 2353220, 2353220, 2353220, 2353220, 4434073, 4434073, 4434073, 4434073, 5631077, 3792609, 3916842, 2567212, 2346849]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 104301572, 173737043, 173737043, 173737043, 173737043, 104301572, 104301572, 104301572, 104301572, 73331629, 110834353, 107697532, 150560020, 164944339],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 3783769, 3780292, 2189785, 2189785, 2189785, 2189785, 3780292, 3780292, 3780292, 3780292, 5467768, 3553244, 3662265, 2560586, 2321146]⟩,
⟨65075,130303139495,21495400113,0,0,0,0,[131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 121172708, 131285217, 131285217, 98231511, 97463269, 163783106, 163783106, 163783106, 163783106, 97463269, 97463269, 97463269, 97463269, 71425853, 106555560, 103539837, 150190378, 164638404],[2964505, 2964505, 2964505, 2964505, 2964505, 2964505, 2964505, 3234537, 2964505, 2964505, 4034048, 4066510, 2340476, 2340476, 2340476, 2340476, 4066510, 4066510, 4066510, 4066510, 5619413, 3701955, 3809744, 2566739, 2326238]⟩]
private theorem success : checkAll pk2_28_28_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_24_0 lg mn ≤ 107695589411802520 := by decide +kernel
theorem cert : Cert pk2_28_28_24_0 ![5000000000000,1490000000000,0,0] 107695589411802520 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_24_0 107695589411802520 ≤ 110225430311122565 := by decide +kernel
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
  | none => ![1127444579223,95390755862,28059037331,481375060]
  | some i => match i.val with
    | 1 => ![440467445062,118333496588,19475743876,406356056]
    | 3 => ![415725217396,118333496588,19475743876,432164437]
    | 4 => ![415725217396,118333496588,19475743876,432164437]
    | 5 => ![972853720069,91516521892,19445736938,820801840]
    | 7 => ![1154427880849,91516521892,19445736938,820801840]
    | 9 => ![917749114129,91516521892,19445736938,820801840]
    | 10 => ![1064830795629,93619777704,20172581761,772387460]
    | 12 => ![849604579223,93062786965,21517274513,714429204]
    | 13 => ![1231926709429,91516521892,19445736938,820801840]
    | 15 => ![995484981669,92034035251,19445736938,820801840]
    | 16 => ![853950872589,92892810801,19445736938,820801840]
    | 17 => ![1076556609769,93887919877,19445736938,820801840]
    | 18 => ![1044082979223,93145333022,22409574225,676724580]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118332716585,19474668164,135946600,2862185,100334165,3945200,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 103358206, 100432974, 148117535, 162860960],[5960029, 5960029, 5960029, 5960029, 5960029, 5960029, 5960029, 7241025, 5025924, 5025924, 6453795, 5294408, 2842581, 2842581, 2842581, 2842581, 5294408, 5294408, 5294408, 5294408, 6641769, 3817419, 3941025, 2601243, 2355825]⟩,
⟨66736,118332716585,19474668164,128310011,3034785,94698049,4183354,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,118332716585,19474668164,128310011,3034785,94698049,4183354,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 103358206, 100432974, 149149538, 162860960],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3378435, 3378435, 5053125, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6088812, 3817419, 3941025, 2584065, 2355825]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 95114830, 131387400, 131387400, 87970896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 68887290, 103358207, 100432974, 149698001, 162860960],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4165743, 2962262, 2962262, 4522985, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5832254, 3817419, 3941025, 2574935, 2355825]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 103358207, 100432974, 148983089, 162860960],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 5239006, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6170939, 3817419, 3941025, 2586835, 2355825]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 80404006, 151029146, 151029146, 151029146, 151029146, 80404006, 80404006, 80404006, 80404006, 67491953, 104207997, 101258714, 149427364, 163638990],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 4773848, 4963841, 2552777, 2552777, 2552777, 2552777, 4963841, 4963841, 4963841, 4963841, 5958852, 3783545, 3906133, 2579440, 2342874]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 85337962, 160188558, 160188558, 160188558, 160188558, 85337962, 85337962, 85337962, 85337962, 64140145, 105872608, 102876214, 148777251, 163468830],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 5486199, 4670519, 2400310, 2400310, 2400310, 2400310, 4670519, 4670519, 4670519, 4670519, 6279844, 3725691, 3837786, 2590262, 2345707]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 100933046, 131387400, 131387400, 91751687, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70094208, 103358207, 100432974, 149932094, 162860960],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3919894, 2962262, 2962262, 4332106, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5725373, 3817419, 3941025, 2571038, 2355825]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423393, 106423393, 106423393, 83182166, 118450550, 118450550, 80216818, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66412004, 103358207, 100432974, 149217898, 162860960],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3310723, 3310723, 4976784, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6056835, 3817419, 3941025, 2582927, 2355825]⟩,
⟨48940,92892030798,14880411143,0,0,0,0,[91292541, 91292541, 91292541, 91292541, 91292541, 91292541, 91292541, 72556492, 103319699, 103319699, 73312048, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64207837, 103358207, 100432974, 148790380, 162860960],[4355287, 4355287, 4355287, 4355287, 4355287, 4355287, 4355287, 5529446, 3819046, 3819046, 5469326, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6272897, 3817419, 3941025, 2590043, 2355825]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 103358207, 100432974, 149462783, 162860960],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3068156, 3068156, 4739840, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5942283, 3817419, 3941025, 2578850, 2355825]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 82587679, 88547673, 166326034, 166326034, 166326034, 166326034, 88547673, 88547673, 88547673, 88547673, 67168839, 106955496, 103928454, 149364693, 163955026],[3525980, 3525980, 3525980, 3525980, 3525980, 3525980, 3525980, 4581779, 3165318, 3165318, 4834023, 4493865, 2298146, 2298146, 2298146, 2298146, 4493865, 4493865, 4493865, 4493865, 5988168, 3688055, 3793323, 2580483, 2337614]⟩,
⟨65075,95389975859,28057911122,0,0,0,0,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 86654507, 104941751, 189891391, 189891391, 189891391, 189891391, 104941751, 104941751, 104941751, 104941751, 68467067, 110668682, 110554867, 149616495, 164163430],[3252505, 3252505, 3252505, 3252505, 3252505, 3252505, 3252505, 4264587, 2936570, 2936570, 4592251, 3758043, 1994756, 1994756, 1994756, 1994756, 3758043, 3758043, 3758043, 3758043, 5870380, 3559002, 3562958, 2576292, 2334145]⟩]
private theorem success : checkAll pk2_28_28_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_28_0 lg mn ≤ 103282072121896257 := by decide +kernel
theorem cert : Cert pk2_28_28_28_0 ![5000000000000,1490000000000,0,0] 103282072121896257 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_28_0 103282072121896257 ≤ 105811913021216302 := by decide +kernel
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
  | none => ![2076747098902,133946494200,20811843696,418711414]
  | some i => match i.val with
    | 1 => ![440467522995,116628465585,19860538839,406356250]
    | 3 => ![440467522995,116628465585,19860538839,406356398]
    | 4 => ![440467522995,116628465585,19860538839,406356398]
    | 5 => ![1873480893742,115258031597,20007800750,455933335]
    | 7 => ![1889593583942,115258031597,20007800750,451421450]
    | 9 => ![1726134147416,115258031597,21848743200,497199787]
    | 10 => ![2050184499802,116180657944,20516101850,429943170]
    | 12 => ![1942524547416,117093745090,23666421024,438568347]
    | 13 => ![2457412467182,115258031597,20007800750,451421450]
    | 15 => ![1967954823822,115258031597,20007800750,451421450]
    | 16 => ![2279603347416,120069397223,22811522200,370169111]
    | 17 => ![2124119467482,117252190462,21255953150,398683587]
    | 18 => ![2448001424562,123403284524,28570160800,342118719]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 93510666, 85616475, 129599840, 129599840, 129599840, 129599840, 85616475, 85616475, 85616475, 85616475, 64411047, 119449474, 116068829, 159592557, 175429710],[4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨53888,115257251594,11802480993,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 119449474, 116277873, 161643121, 175626676],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3081832, 4039485, 2168505, 2168505, 2168505, 2168505, 4039485, 4039485, 4039485, 4039485, 5338660, 3282766, 3371530, 2376098, 2166972]⟩,
⟨49888,115257251594,9727195571,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 119449474, 116277873, 161691791, 175626676],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3059832, 4039485, 2155352, 2155352, 2155352, 2155352, 4039485, 4039485, 4039485, 4039485, 5321310, 3282766, 3371530, 2375287, 2166972]⟩,
⟨53272,115257251594,12874577904,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102844, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 119449474, 118449171, 161198045, 176758492],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3283013, 4039485, 2311278, 2311278, 2311278, 2311278, 4039485, 4039485, 4039485, 4039485, 5518941, 3282766, 3310761, 2383506, 2153308]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 135249522, 99931267, 187447242, 187447242, 187447242, 187447242, 99931267, 99931267, 99931267, 99931267, 77735084, 120281478, 116877285, 162176872, 176191455],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2877486, 3962225, 2024264, 2024264, 2024264, 2024264, 3962225, 3962225, 3962225, 3962225, 5148383, 3259480, 3354754, 2367213, 2160154]⟩,
⟨51784,117092965087,9759480826,0,0,0,0,[131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 131340365, 129997308, 111264494, 180168006, 180168006, 180168006, 180168006, 111264494, 111264494, 111264494, 111264494, 76058452, 122030770, 120592659, 161851674, 177299468],[2963295, 2963295, 2963295, 2963295, 2963295, 2963295, 2963295, 2963295, 2963295, 2963295, 2992776, 3538295, 2112145, 2112145, 2112145, 2112145, 3538295, 3538295, 3538295, 3538295, 5264313, 3210523, 3250771, 2372626, 2146777]⟩,
⟨46746,115257251594,7683129082,0,0,0,0,[134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 134315296, 155116238, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84077013, 119449474, 116277873, 163406945, 175626676],[2897993, 2897993, 2897993, 2897993, 2897993, 2897993, 2897993, 2897993, 2897993, 2897993, 2484743, 4039485, 2062571, 2062571, 2062571, 2062571, 4039485, 4039485, 4039485, 4039485, 4745482, 3282766, 3371530, 2346737, 2166972]⟩,
⟨49416,115257251594,9566948544,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 119449474, 116277873, 161928489, 175626676],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2965543, 4039485, 2091387, 2091387, 2091387, 2091387, 4039485, 4039485, 4039485, 4039485, 5236929, 3282766, 3371530, 2371347, 2166972]⟩,
⟨48940,120068617220,9227381767,0,0,0,0,[154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 154131344, 146441770, 108189317, 202958985, 202958985, 202958985, 202958985, 108189317, 108189317, 108189317, 108189317, 81307916, 123067568, 119584523, 162869854, 178142165],[2501138, 2501138, 2501138, 2501138, 2501138, 2501138, 2501138, 2501138, 2501138, 2501138, 2631809, 3645173, 1837126, 1837126, 1837126, 1837126, 3645173, 3645173, 3645173, 3645173, 4910104, 3181506, 3278986, 2355677, 2136603]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 138856464, 102592601, 192446234, 192446234, 192446234, 192446234, 102592601, 102592601, 102592601, 102592601, 78886505, 121179355, 117749751, 162400200, 177013512],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2798311, 3849770, 1963912, 1963912, 1963912, 1963912, 3849770, 3849770, 3849770, 3849770, 5068768, 3234351, 3330336, 2363495, 2150229]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 128903846, 214344946, 214344946, 214344946, 214344946, 128903846, 128903846, 128903846, 128903846, 83930453, 130056207, 126375371, 163378518, 178563160],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2492386, 3018165, 1743402, 1743402, 1743402, 1743402, 3018165, 3018165, 3018165, 3018165, 4754195, 2991483, 3088930, 2347210, 2131520]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 136545386, 100887403, 189243227, 189243227, 189243227, 189243227, 100887403, 100887403, 100887403, 100887403, 78148754, 120604058, 117190735, 162257107, 176486795],[2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2849041, 3921823, 2002581, 2002581, 2002581, 2002581, 3921823, 3921823, 3921823, 3921823, 5119780, 3250452, 3345981, 2365877, 2156588]⟩]
private theorem success : checkAll pk2_28_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_8_0_0 lg mn ≤ 118852650532622377 := by decide +kernel
theorem cert : Cert pk2_28_8_0_0 ![5000000000000,1490000000000,0,0] 118852650532622377 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_8_0_0 118852650532622377 ≤ 121382491431942422 := by decide +kernel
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
  | none => ![2076747098903,133946494200,20811843696,422613585]
  | some i => match i.val with
    | 1 => ![440467522996,116640990010,19860538839,406452313]
    | 3 => ![440467522996,116640990010,19860538839,406452313]
    | 4 => ![440467522996,116640990010,19860538839,406452313]
    | 5 => ![1873480893743,116150328595,20454765950,455968058]
    | 7 => ![1889593583943,116150328595,20454765950,451424522]
    | 9 => ![1726134147417,116150328595,21026435150,504936730]
    | 10 => ![2050184499803,116180657944,20516101850,436033201]
    | 12 => ![1894394147417,119103729893,23823964485,450076235]
    | 13 => ![2456877805283,116150328595,20454765950,439129843]
    | 15 => ![1967954823823,116150328595,20454765950,439129843]
    | 16 => ![2291505389843,120305033737,22930625198,368186503]
    | 17 => ![2124119467483,117252190462,21255953150,398683354]
    | 18 => ![2448001424563,123403284524,28242375934,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 119804756, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3272822, 2410231, 2169350]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772199, 80772199, 80772199, 80772198, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 107343770, 119804756, 159592557, 175429710],[4941952, 4941952, 4941952, 4941953, 4941953, 4941952, 4941952, 4941952, 4941952, 4941952, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3272822, 2410231, 2169350]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 107343770, 119804756, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3272822, 2410231, 2169350]⟩,
⟨53888,116149548592,11604538870,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816083, 91816083, 91816083, 70925659, 115644612, 119936290, 161643121, 176123304],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 4017464, 4328855, 2845942, 2845942, 2845942, 2845942, 4328855, 4328855, 4328855, 4328855, 5659214, 3389253, 3269141, 2376098, 2160976]⟩,
⟨49888,116149548592,9533881088,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 115841633, 119936290, 161691791, 176123304],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3984249, 4328855, 2822028, 2822028, 2822028, 2822028, 4328855, 4328855, 4328855, 4328855, 5639247, 3383739, 3269141, 2375287, 2160976]⟩,
⟨53272,116149548592,12686470180,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 113842911, 119936290, 161198045, 176758492],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 4348063, 4328855, 3079174, 3079174, 3079174, 3079174, 4328855, 4328855, 4328855, 4328855, 5855510, 3448681, 3269141, 2383506, 2153308]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619601, 138619601, 138619600, 138619600, 138619601, 138619600, 138619601, 138619601, 107244501, 92036715, 148634063, 148634063, 148634063, 148634063, 92036715, 92036715, 92036715, 92036715, 73677538, 117805279, 119978938, 162176872, 176191455],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 3678010, 4317716, 2592645, 2592645, 2592645, 2592645, 4317716, 4317716, 4317716, 4317716, 5440243, 3328782, 3267947, 2367213, 2160154]⟩,
⟨51784,119102949890,9311010399,0,0,0,0,[128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 128086106, 99644229, 103936882, 138100568, 138100568, 138100568, 138100568, 103936882, 103936882, 103936882, 103936882, 71251350, 115900332, 124089227, 161706291, 177179142],[3041051, 3041051, 3041051, 3041051, 3041051, 3041051, 3041051, 3041051, 3041051, 3041051, 3974353, 3792967, 2814904, 2814904, 2814904, 2814904, 3792967, 3792967, 3792967, 3792967, 5633298, 3382096, 3152912, 2375046, 2148229]⟩,
⟨46746,116149548592,7490758560,0,0,0,0,[138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 127085146, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80011144, 119936290, 119936290, 163405330, 176123304],[2812608, 2812608, 2812608, 2812608, 2812608, 2812608, 2812608, 2812608, 2812608, 2812608, 3069065, 4328855, 2205138, 2205138, 2205138, 2205138, 4328855, 4328855, 4328855, 4328855, 4991006, 3269141, 3269141, 2346764, 2160976]⟩,
⟨49416,116149548592,9374748573,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 116799806, 119936290, 161928489, 176123304],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 3822714, 4328855, 2705728, 2705728, 2705728, 2705728, 4328855, 4328855, 4328855, 4328855, 5542142, 3356922, 3269141, 2371347, 2160976]⟩,
⟨48940,120304253734,9178366776,0,0,0,0,[154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 119017404, 100723194, 164950557, 164950557, 164950557, 164950557, 100723194, 100723194, 100723194, 100723194, 77435728, 120756062, 123460902, 162905806, 178171920],[2487742, 2487742, 2487742, 2487742, 2487742, 2487742, 2487742, 2487742, 2487742, 2487742, 3294858, 3928762, 2321042, 2321042, 2321042, 2321042, 3928762, 3928762, 3928762, 3928762, 5169082, 3246198, 3170497, 2355079, 2136244]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618593, 143618593, 143618592, 143618592, 143618593, 143618592, 143618592, 143618592, 143618592, 143618592, 110851443, 94698049, 153633055, 153633055, 153633055, 153633055, 94698049, 94698049, 94698049, 94698049, 74828959, 118709330, 121485677, 162400200, 177013512],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 3552650, 4183354, 2509432, 2509432, 2509432, 2509432, 4183354, 4183354, 4183354, 4183354, 5349326, 3303480, 3225778, 2363495, 2150229]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 114586374, 175531767, 175531767, 175531767, 175531767, 114586374, 114586374, 114586374, 114586374, 79872907, 122669638, 129724759, 163378518, 178563160],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 3081185, 3422842, 2168118, 2168118, 2168118, 2168118, 3422842, 3422842, 3422842, 3422842, 5000564, 3192643, 2998758, 2347210, 2131520]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 108540365, 92992851, 150430048, 150430048, 150430048, 150430048, 92992851, 92992851, 92992851, 92992851, 74091208, 118130077, 120926662, 162257107, 176486795],[2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 3632972, 4269444, 2562749, 2562749, 2562749, 2562749, 4269444, 4269444, 4269444, 4269444, 5407327, 3319692, 3241423, 2365877, 2156588]⟩]
private theorem success : checkAll pk2_28_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_8_8_0 lg mn ≤ 116475027673010951 := by decide +kernel
theorem cert : Cert pk2_28_8_8_0 ![5000000000000,1490000000000,0,0] 116475027673010951 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_8_8_0 116475027673010951 ≤ 119004868572330996 := by decide +kernel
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
  | none => ![1935069971902,114512319441,19814944095,449667204]
  | some i => match i.val with
    | 1 => ![440467522995,116697532895,19844951584,406356398]
    | 3 => ![440467522995,116697532895,19844951584,406356398]
    | 4 => ![440467522995,116697532895,19844951584,406356398]
    | 5 => ![1873480893742,113975738742,19814944095,455933335]
    | 7 => ![1889593583942,113975738742,19814944095,451420667]
    | 9 => ![1726134147416,113975738742,21729644361,497199943]
    | 10 => ![2050184499802,116180657944,20516102595,424394224]
    | 12 => ![1986492947416,115257582050,23134681993,428910459]
    | 13 => ![2457642884942,114028707431,19814944095,449667204]
    | 15 => ![1967954823822,114988914675,19814944095,449667204]
    | 16 => ![2244298947416,119370458912,23058875881,376049743]
    | 17 => ![2124119467482,117252190462,21255952995,398683466]
    | 18 => ![2448001424562,123403284524,28570161017,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,116696752892,19843875872,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199363, 123599381, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,116696752892,19843875872,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 127199362, 123599381, 161643121, 175429710],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 2513957, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5159456, 3065869, 3166622, 2376098, 2169350]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 127199362, 123599381, 161691791, 175429710],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 2500872, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5142106, 3065869, 3166622, 2375287, 2169350]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 127199363, 125857657, 161198045, 176758492],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 2637711, 3747829, 1841491, 1841491, 1841491, 1841491, 3747829, 3747829, 3747829, 3747829, 5318122, 3065869, 3103419, 2383506, 2153308]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619600, 138619601, 161981780, 106025487, 199155982, 199155982, 199155982, 199155982, 106025487, 106025487, 106025487, 106025487, 80326816, 128050282, 124426218, 162176872, 176208775],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2370460, 3720377, 1882906, 1882906, 1882906, 1882906, 3720377, 3720377, 3720377, 3720377, 4969179, 3042054, 3143481, 2367213, 2159944]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115445983, 216851237, 216851237, 216851237, 202924354, 115445983, 115445983, 115445983, 115445983, 79334919, 129001832, 127514541, 161984485, 177409389],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2422183, 3394812, 1722772, 1722772, 1722772, 1837411, 3394812, 3394812, 3394812, 3394812, 5037763, 3015423, 3057048, 2370415, 2145450]⟩,
⟨46746,114027927428,7948159370,0,0,0,0,[128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 170456466, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 86672336, 127199362, 123599381, 163407641, 175429710],[3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 2229391, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 4591191, 3065869, 3166622, 2346725, 2169350]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793, 133059792, 133059792, 133059793, 133059793, 133059793, 133059792, 133059792, 133059792, 133059792, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 127199362, 123599381, 161928489, 175429710],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2437237, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5057725, 3065869, 3166622, 2371347, 2169350]⟩,
⟨48940,119369678909,9372768636,0,0,0,0,[151744315, 151744315, 151744315, 151744315, 151744315, 151744315, 151744315, 151744315, 151744315, 151744315, 171451705, 115173299, 216339034, 216339034, 216339034, 216339034, 115173299, 115173299, 115173299, 115173299, 83349841, 131136559, 127425147, 162763214, 178053904],[2540872, 2540872, 2540872, 2540872, 2540872, 2540872, 2540872, 2540872, 2540872, 2540872, 2217376, 3402443, 1726988, 1726988, 1726988, 1726988, 3402443, 3402443, 3402443, 3402443, 4788712, 2967768, 3059550, 2357453, 2137668]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 165588722, 108686821, 204154974, 204154974, 204154974, 204154974, 108686821, 108686821, 108686821, 108686821, 81478237, 128948160, 125298683, 162400200, 177030831],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2310419, 3627882, 1827281, 1827281, 1827281, 1827281, 3627882, 3627882, 3627882, 3627882, 4899979, 3016925, 3119063, 2363495, 2150020]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134998067, 251394156, 251394156, 250671240, 250671240, 134998067, 134998067, 134998067, 134998067, 86522185, 135816729, 133924304, 163378518, 178563160],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2097400, 2883006, 1440680, 1440680, 1444382, 1444382, 2883006, 2883006, 2883006, 2883006, 4600118, 2865035, 2906575, 2347210, 2131520]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 156365898, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 78534092, 127199362, 123599381, 161829157, 175429710],[2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2463942, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5093136, 3065869, 3166622, 2373001, 2169350]⟩]
private theorem success : checkAll pk2_29_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_0_0_0 lg mn ≤ 117610780865425140 := by decide +kernel
theorem cert : Cert pk2_29_0_0_0 ![5000000000000,1490000000000,0,0] 117610780865425140 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_0_0_0 117610780865425140 ≤ 120057631951697395 := by decide +kernel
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
  | none => ![1496253787906,117139475511,18858678634,476503411]
  | some i => match i.val with
    | 1 => ![440467563419,121053098501,18861978427,406356277]
    | 3 => ![415724972653,121053098501,18861978427,430886211]
    | 4 => ![415724972653,121053098501,18861978427,430886211]
    | 5 => ![1429347224026,106261007803,18831970939,499046230]
    | 7 => ![1448792033126,106261007803,18831970939,492494071]
    | 9 => ![1329850782686,106261007803,18831970939,539582195]
    | 10 => ![1564293239106,106261007803,18831970939,462715802]
    | 12 => ![1392663905240,106627161467,21583936837,513301539]
    | 13 => ![1850476731866,106261007803,18831970939,462715524]
    | 15 => ![1485477122786,106261007803,18831970939,480134295]
    | 16 => ![1651501064306,108129177053,19881814639,428843267]
    | 17 => ![1604608401666,107003070172,19317299539,441237891]
    | 18 => ![1736394780106,109888119938,24991997957,406410167]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 119449474, 116068829, 159667295, 175429710],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 4313204, 4729326, 2509926, 2509926, 2509926, 2509926, 4729326, 4729326, 4729326, 4729326, 6212502, 3282766, 3377380, 2408987, 2169350]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 119449474, 116068829, 159592557, 175429710],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 119449474, 116068829, 159592557, 175429710],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 116594897, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 72607400, 119449474, 116068829, 161182312, 175429710],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3675792, 3371924, 3371924, 3362657, 4204814, 2149422, 2149422, 2149422, 2149422, 4204814, 4204814, 4204814, 4204814, 5525396, 3282766, 3377380, 2383768, 2169350]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 117543516, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72910222, 119449474, 116068829, 161241047, 175429710],[3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3625056, 3327658, 3327658, 3336108, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5501300, 3282766, 3377380, 2382790, 2169350]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 111740941, 94272982, 177080332, 177080332, 170456466, 177080332, 94272982, 94272982, 94272982, 94272982, 71057901, 119449474, 116068829, 160881773, 175429710],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 3521736, 4204815, 2149422, 2149422, 2229391, 2149422, 4204815, 4204815, 4204815, 4204815, 5648691, 3282766, 3377380, 2388771, 2169350]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109870896, 127240336, 127240336, 123178265, 94272982, 177080332, 177080332, 170456466, 177080332, 94272982, 94272982, 94272982, 94272982, 74708968, 119449474, 116068829, 161589930, 175429710],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3586729, 3064722, 3064722, 3178408, 4204815, 2149422, 2149422, 2229391, 2149422, 4204815, 4204815, 4204815, 4204815, 5358171, 3282766, 3377380, 2376983, 2169350]⟩,
⟨51784,106626381464,12094798598,0,0,0,0,[113279908, 113279908, 113279908, 113279908, 113279908, 113279908, 113279908, 104554293, 113279908, 113279908, 114805277, 103936882, 191416834, 191416834, 191416834, 191416834, 103936882, 103936882, 103936882, 103936882, 72036111, 119964343, 119314447, 161071506, 176653762],[3468249, 3468249, 3468249, 3468249, 3468249, 3468249, 3468249, 3771509, 3468249, 3468249, 3415234, 3792967, 1976340, 1976340, 1976340, 1976340, 3792967, 3792967, 3792967, 3792967, 5570854, 3268356, 3286545, 2385613, 2154572]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 109870896, 127240337, 127240337, 137139796, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 79165821, 119449474, 116068829, 162454376, 175429710],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3586729, 3064722, 3064722, 2835993, 4204814, 2149422, 2149422, 2149422, 2149422, 4204814, 4204814, 4204814, 4204814, 5049455, 3282766, 3377380, 2362593, 2169350]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109870896, 120829392, 120829392, 119333200, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73481531, 119449474, 116068829, 161351858, 175429710],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3586729, 3244146, 3244146, 3286020, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5455840, 3282766, 3377380, 2380946, 2169350]⟩,
⟨48940,108128397050,11711079106,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 127432728, 98049399, 184173871, 184173871, 184173871, 184173871, 98049399, 98049399, 98049399, 98049399, 76067094, 120723557, 117306852, 161853350, 176596203],[2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 3155786, 2897585, 2897585, 3059338, 4041743, 2063783, 2063783, 2063783, 2063783, 4041743, 4041743, 4041743, 4041743, 5263715, 3247108, 3342731, 2372598, 2155267]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519584, 130519585, 117211411, 130519585, 130519585, 125145046, 96018769, 180359580, 180359580, 180359580, 180359580, 96018769, 96018769, 96018769, 96018769, 75336811, 120038466, 116641151, 161711706, 175968964],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3345402, 2981311, 2981311, 3123363, 4127547, 2109832, 2109832, 2109832, 2109832, 4127547, 4127547, 4127547, 4127547, 5314210, 3266281, 3361362, 2374956, 2162840]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 131574278, 116432497, 218704285, 218704285, 218704285, 218704285, 116432497, 116432497, 116432497, 116432497, 77389175, 124549753, 123333387, 162109780, 177513089],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 2958160, 3367202, 1707518, 1707518, 1707518, 1707518, 3367202, 3367202, 3367202, 3367202, 5172301, 3140024, 3174066, 2368330, 2144198]⟩,
⟨57995,117138695508,18857591365,0,0,0,0,[121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 112331328, 121705977, 121705977, 119858946, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73649362, 119449474, 116068829, 161384410, 175429710],[3219613, 3219613, 3219613, 3219613, 3219613, 3219613, 3219613, 3501217, 3219613, 3219613, 3271306, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5442485, 3282766, 3377380, 2380404, 2169350]⟩]
private theorem success : checkAll pk2_29_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_0_0 lg mn ≤ 110767459752714019 := by decide +kernel
theorem cert : Cert pk2_29_12_0_0 ![5000000000000,1490000000000,0,0] 110767459752714019 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_0_0 110767459752714019 ≤ 113214310838986274 := by decide +kernel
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
  | none => ![1037840585366,116014277411,19071055130,525282213]
  | some i => match i.val with
    | 1 => ![440467522995,126520914872,17627990191,407634407]
    | 3 => ![440467522995,126520914872,17627990191,407634555]
    | 4 => ![440467522995,126520914872,17627990191,407634555]
    | 5 => ![972853507366,92742261911,17597982703,565761493]
    | 7 => ![1067768740426,93686965051,18692264873,535126645]
    | 9 => ![917748901426,92742261911,17622225469,597781271]
    | 10 => ![1064830734480,96201252762,19601279016,510439669]
    | 12 => ![849604334480,95048161773,21077904873,648055243]
    | 13 => ![1234135991166,92742261911,17597982703,565761493]
    | 15 => ![995484768966,92742261911,17597982703,565761493]
    | 16 => ![941619651666,92742261911,17597982703,581822135]
    | 17 => ![1076556728126,93887919877,17597982703,565761493]
    | 18 => ![1044082734480,93145333022,21180985515,521849195]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126520134869,17626914479,135946600,2862185,100334165,3945200,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449475, 116068829, 159592557, 175429710],[6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 7499152, 5208821, 5208821, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,126520134869,17626914479,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,126520134869,17626914479,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨53888,92741481908,16797252098,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 105740591, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70117104, 119449474, 116068829, 160699297, 175429710],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3378435, 3378435, 3730279, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5723551, 3282766, 3377380, 2391808, 2169350]⟩,
⟨49888,93686185048,14400526970,0,0,0,0,[114150983, 114150983, 114150983, 114150983, 114150983, 114150983, 114150983, 88608884, 126178141, 126178141, 110371050, 88109375, 165502744, 165502744, 165502744, 165502744, 88109375, 88109375, 88109375, 88109375, 71595257, 120777873, 117359631, 160985998, 176582991],[3437974, 3437974, 3437974, 3437974, 3437974, 3437974, 3437974, 4490775, 3094450, 3094450, 3569346, 4515994, 2311851, 2311851, 2311851, 2311851, 4515994, 4515994, 4515994, 4515994, 5605933, 3245588, 3341254, 2387036, 2155427]⟩,
⟨53272,92741481908,17621192767,0,0,0,0,[98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 103052297, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 69258936, 119449474, 116068829, 160532848, 175429710],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 3830346, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5798535, 3282766, 3377380, 2394579, 2169350]⟩,
⟨58946,96200472759,19600232660,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 110227711, 91282318, 171462732, 171462732, 171462732, 171462732, 91282318, 91282318, 91282318, 91282318, 71549499, 121848356, 118399818, 160977123, 176575646],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 3574328, 4355803, 2217243, 2217243, 2217243, 2217243, 4355803, 4355803, 4355803, 4355803, 5609574, 3215628, 3312142, 2387184, 2155515]⟩,
⟨51784,95047381770,14678320093,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 99727843, 91308796, 181621935, 181621935, 181621935, 181621935, 91308796, 91308796, 91308796, 91308796, 68197691, 122422599, 120172886, 160327010, 176037580],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 3970820, 4354466, 2094592, 2094592, 2094592, 2094592, 4354466, 4354466, 4354466, 4354466, 5894821, 3199556, 3262519, 2398005, 2162011]⟩,
⟨46746,92741481908,12537309214,0,0,0,0,[109734414, 109734414, 109734414, 109734414, 109734414, 109734414, 109734414, 101098907, 118902578, 118902578, 118487311, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 74186160, 119449475, 116068829, 161488527, 175429710],[3591473, 3591473, 3591473, 3591473, 3591473, 3591473, 3591473, 3912886, 3298072, 3298072, 3309694, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5399772, 3282766, 3377380, 2378671, 2169350]⟩,
⟨49416,92741481908,14416825078,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 118450550, 118450550, 106844663, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70469550, 119449475, 116068829, 160767657, 175429710],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3310723, 3310723, 3691907, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5695507, 3282766, 3377380, 2390670, 2169350]⟩,
⟨48940,92741481908,14911726971,0,0,0,0,[100664875, 100664875, 100664875, 100664875, 100664875, 100664875, 100664875, 79138234, 112692032, 112692032, 104216837, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69630685, 119449474, 116068829, 160604952, 175429710],[3931226, 3931226, 3931226, 3931226, 3931226, 3931226, 3931226, 5051363, 3488680, 3488680, 3783237, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5764806, 3282766, 3377380, 2393379, 2169350]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 118902578, 118902578, 110799770, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 71732114, 119449474, 116068829, 161012543, 175429710],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3298072, 3298072, 3554446, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5595043, 3282766, 3377380, 2386594, 2169350]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 109215523, 97061825, 182318834, 182318834, 182318834, 182318834, 97061825, 97061825, 97061825, 97061825, 71226385, 120016255, 120016255, 160914452, 176523776],[3525980, 3525980, 3525980, 3525980, 3525980, 3525980, 3525980, 4581779, 3165318, 3165318, 3609507, 4083473, 2086179, 2086179, 2086179, 2086179, 4083473, 4083473, 4083473, 4083473, 5635284, 3266903, 3266903, 2388227, 2156141]⟩,
⟨57995,116013497408,19069967861,0,0,0,0,[110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 86362010, 122978615, 122978615, 108910987, 89374715, 167879532, 167879532, 167879532, 167879532, 89374715, 89374715, 89374715, 89374715, 71129170, 121204772, 117774448, 160895597, 176508170],[3549174, 3549174, 3549174, 3549174, 3549174, 3549174, 3549174, 4609640, 3183995, 3183995, 3620091, 4452111, 2272287, 2272287, 2272287, 2272287, 4452111, 4452111, 4452111, 4452111, 5643020, 3233640, 3329645, 2388541, 2156330]⟩]
private theorem success : checkAll pk2_29_12_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_4_0 lg mn ≤ 105852545927591322 := by decide +kernel
theorem cert : Cert pk2_29_12_4_0 ![5000000000000,1490000000000,0,0] 105852545927591322 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_4_0 105852545927591322 ≤ 108299397013863577 := by decide +kernel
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
  | none => ![1496253787906,117139475511,18858678634,476503411]
  | some i => match i.val with
    | 1 => ![440467563419,121053098501,18861978427,406356277]
    | 3 => ![415724972653,121053098501,18861978427,430886211]
    | 4 => ![415724972653,121053098501,18861978427,430886211]
    | 5 => ![1429347224026,106261007803,18831970939,499045439]
    | 7 => ![1448792033126,106261007803,18831970939,492494071]
    | 9 => ![1329850782686,106261007803,18831970939,539582195]
    | 10 => ![1564293239106,106261007803,18831970939,465741171]
    | 12 => ![1379338305240,107183651210,20697475393,518876847]
    | 13 => ![1850476731866,106261007803,18831970939,465741171]
    | 15 => ![1485477122786,106261007803,18831970939,480134295]
    | 16 => ![1651501064306,108173867262,19881814639,428843267]
    | 17 => ![1604608401666,107003070172,19317299539,441238211]
    | 18 => ![1736394780106,109888119938,23367254787,406410167]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 107646313, 118769445, 159667295, 175429710],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 6216917, 5101118, 3652991, 3652991, 3652991, 3652991, 5101118, 5101118, 5101118, 5101118, 6641769, 3664045, 3301798, 2408987, 2169350]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 107343770, 118769445, 159592557, 175429710],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3674560, 3301798, 2410231, 2169350]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 107343770, 118769445, 159592557, 175429710],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3674560, 3301798, 2410231, 2169350]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986221, 87986220, 87986220, 87986220, 68549854, 113779224, 118309343, 161182312, 175429710],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3675792, 3371924, 3371924, 4459813, 4522211, 2590521, 2590521, 2590521, 2590521, 4522211, 4522211, 4522211, 4522211, 5862869, 3450895, 3314675, 2383768, 2169350]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986221, 87986221, 87986221, 68852676, 114016988, 118309343, 161241047, 175429710],[3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3625056, 3327658, 3327658, 4411920, 4522211, 2564193, 2564193, 2564193, 2564193, 4522211, 4522211, 4522211, 4522211, 5835394, 3442631, 3314675, 2382790, 2169350]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986220, 87986220, 67000355, 112562619, 118309343, 160881773, 175429710],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 4728171, 4522211, 2758534, 2758534, 2758534, 2758534, 4522211, 4522211, 4522211, 4522211, 6003454, 3493178, 3314675, 2388771, 2169350]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 115429292, 118309343, 161589930, 175429710],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3607150, 3064722, 3064722, 4136558, 4522211, 2407806, 2407806, 2407806, 2407806, 4522211, 4522211, 4522211, 4522211, 5681035, 3395279, 3314675, 2376983, 2169350]⟩,
⟨51784,107182871207,11970633882,0,0,0,0,[112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 103553878, 112196002, 112196002, 86782452, 94698049, 144693891, 144693891, 144693891, 144693891, 94698049, 94698049, 94698049, 94698049, 67771040, 113167730, 119606722, 161031255, 176620448],[3505920, 3505920, 3505920, 3505920, 3505920, 3505920, 3505920, 3809151, 3505920, 3505920, 4584645, 4183354, 2670176, 2670176, 2670176, 2670176, 4183354, 4183354, 4183354, 4183354, 5933531, 3472147, 3278365, 2386283, 2154974]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986221, 87986220, 87986221, 75108275, 118309343, 118309343, 162454376, 175429710],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3607150, 3064722, 3064722, 3590338, 4522211, 2315701, 2315701, 2315701, 2315701, 4522211, 4522211, 4522211, 4522211, 5330012, 3314675, 3314675, 2362593, 2169350]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109283336, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986221, 87986221, 87986221, 69423985, 114465557, 118309343, 161351858, 175429710],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3607150, 3244146, 3244146, 4321566, 4522211, 2514522, 2514522, 2514522, 2514522, 4522211, 4522211, 4522211, 4522211, 5783560, 3427041, 3314675, 2380946, 2169350]⟩,
⟨48940,108173087259,11701783050,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 116495639, 120007468, 161853350, 176596203],[2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 3155786, 2897585, 2897585, 3956785, 4331553, 2289728, 2289728, 2289728, 2289728, 4331553, 4331553, 4331553, 4331553, 5572967, 3365435, 3267149, 2372598, 2155267]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 116942536, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 115922250, 119341766, 161711706, 175968964],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3352928, 2981311, 2981311, 4053451, 4434073, 2353220, 2353220, 2353220, 2353220, 4434073, 4434073, 4434073, 4434073, 5631077, 3381482, 3285780, 2374956, 2162840]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 104301572, 173737043, 173737043, 173737043, 173737043, 104301572, 104301572, 104301572, 104301572, 73331629, 117533685, 123409621, 162109780, 177513089],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 3783769, 3780292, 2189785, 2189785, 2189785, 2189785, 3780292, 3780292, 3780292, 3780292, 5467768, 3336383, 3171933, 2368330, 2144198]⟩,
⟨57995,117138695508,18857591365,0,0,0,0,[121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 112331328, 121705977, 121705977, 92486210, 87986220, 154203866, 154203866, 154203866, 154203866, 87986220, 87986220, 87986220, 87986220, 69591816, 114597331, 118769445, 161384410, 175429710],[3219613, 3219613, 3219613, 3219613, 3219613, 3219613, 3219613, 3501217, 3219613, 3219613, 4295022, 4522211, 2499931, 2499931, 2499931, 2499931, 4522211, 4522211, 4522211, 4522211, 5768333, 3422461, 3301798, 2380404, 2169350]⟩]
private theorem success : checkAll pk2_29_12_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_8_0 lg mn ≤ 108445866988779587 := by decide +kernel
theorem cert : Cert pk2_29_12_8_0 ![5000000000000,1490000000000,0,0] 108445866988779587 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_8_0 108445866988779587 ≤ 110892718075051842 := by decide +kernel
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
  | none => ![960284814465,102964517903,17100209986,569343367]
  | some i => match i.val with
    | 1 => ![440467522994,128832512484,17106304006,407634555]
    | 3 => ![440467522994,128832512484,17106304006,407634555]
    | 4 => ![440467522994,128832512484,17106304006,407634555]
    | 5 => ![972853507365,93887919877,17076296519,561014815]
    | 7 => ![1058282547185,94740480140,18092905019,514037395]
    | 9 => ![917748901425,95216902537,17100539285,597781271]
    | 10 => ![1064830734479,99418893596,18889187285,510436555]
    | 12 => ![849604334479,98606248186,20530245376,648055243]
    | 13 => ![1234759708205,93887919877,17076296519,503991840]
    | 15 => ![995484768965,93887919877,17076296519,548569791]
    | 16 => ![966371683625,93898957100,17076296519,565273811]
    | 17 => ![1076556728125,93887919877,17101068729,503991960]
    | 18 => ![1020028334479,94085918962,21098771559,535073523]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 116102523, 159592557, 175429710],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3674560, 3376437, 2410231, 2169350]⟩,
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 116102523, 159592557, 175429710],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3674560, 3376437, 2410231, 2169350]⟩,
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 116102523, 159592557, 175429710],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3674560, 3376437, 2410231, 2169350]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 111823942, 116102523, 160699297, 175429710],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3396724, 3396724, 5053125, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6088812, 3518851, 3376437, 2391808, 2169350]⟩,
⟨49888,94739700137,14172284887,0,0,0,0,[113136829, 113136829, 113136829, 113136829, 113136829, 113136829, 113136829, 87896692, 122246649, 122246649, 83280409, 81542068, 153166858, 153166858, 153166858, 153166858, 81542068, 81542068, 81542068, 81542068, 67389975, 112868533, 117301354, 160957344, 176559275],[3473221, 3473221, 3473221, 3473221, 3473221, 3473221, 3473221, 4526731, 3204481, 3204481, 4792840, 4896184, 2517193, 2517193, 2517193, 2517193, 4896184, 4896184, 4896184, 4896184, 5968104, 3482546, 3342885, 2387513, 2155713]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 111150142, 116102523, 160532848, 175429710],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 5239006, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6170939, 3542269, 3376437, 2394579, 2169350]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 84310644, 158367291, 158367291, 158367291, 158367291, 84310644, 84310644, 84310644, 84310644, 67491953, 112948602, 118208977, 160977123, 176575646],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 4773848, 4731593, 2430627, 2430627, 2430627, 2430627, 4731593, 4731593, 4731593, 4731593, 5958852, 3479763, 3317484, 2387184, 2155515]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 88526750, 160188558, 160188558, 160188558, 160188558, 88526750, 88526750, 88526750, 88526750, 64140145, 110316895, 120175951, 160327010, 176037580],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 5486199, 4494922, 2400310, 2400310, 2400310, 2400310, 4494922, 4494922, 4494922, 4494922, 6279844, 3571229, 3262434, 2398005, 2162011]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 91889896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70138328, 115026431, 116102523, 161490411, 175429710],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3910907, 3396724, 3396724, 4325128, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5721862, 3407548, 3376437, 2378640, 2169350]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 80216818, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66412004, 112100668, 116102523, 160767657, 175429710],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3396724, 3396724, 4976784, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6056835, 3509233, 3376437, 2390670, 2169350]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 78796525, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65958612, 111744683, 116102523, 160679718, 175429710],[3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 4928618, 3397829, 3397829, 5074990, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6097971, 3521606, 3376437, 2392134, 2169350]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 113091984, 116102523, 161012543, 175429710],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3396724, 3396724, 4739840, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5942283, 3474780, 3376437, 2386594, 2169350]⟩,
⟨50132,94085138959,14317857687,0,0,0,0,[109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 85024750, 121074371, 121074371, 81414166, 92355918, 170456466, 173479360, 173479360, 173479360, 92355918, 92355918, 92355918, 92355918, 66794225, 112400774, 116380940, 160841793, 176463640],[3615357, 3615357, 3615357, 3615357, 3615357, 3615357, 3615357, 4689140, 3237289, 3237289, 4903788, 4301600, 2229391, 2192896, 2192896, 2192896, 4301600, 4301600, 4301600, 4301600, 6022156, 3498803, 3368645, 2389436, 2156867]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274, 102660273, 102660274, 102660274, 102660274, 102660274, 102660274, 80539507, 114687431, 114687431, 78499567, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65863816, 111670253, 116102523, 160661332, 175429710],[3846910, 3846910, 3846910, 3846910, 3846910, 3846910, 3846910, 4955786, 3419330, 3419330, 5095523, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6106572, 3524192, 3376437, 2392440, 2169350]⟩]
private theorem success : checkAll pk2_29_13_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_12_0 lg mn ≤ 101207729637057369 := by decide +kernel
theorem cert : Cert pk2_29_13_12_0 ![5000000000000,1490000000000,0,0] 101207729637057369 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_12_0 101207729637057369 ≤ 103582749992488260 := by decide +kernel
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
  | none => ![1036033990945,93887919877,17076296519,526271963]
  | some i => match i.val with
    | 1 => ![440467522995,128832512484,17106304006,407634555]
    | 3 => ![440467522995,128832512484,17106304006,407634555]
    | 4 => ![440467522995,128832512484,17106304006,407634407]
    | 5 => ![972853507365,93887919877,17076296519,561014815]
    | 7 => ![1047917934479,94965046381,18360364320,519736875]
    | 9 => ![917748901425,95216902537,17100539285,597781271]
    | 10 => ![1064830734479,99418893596,18889187285,510436555]
    | 12 => ![849604334479,97522802400,20530245376,648055243]
    | 13 => ![1234759708205,93887919877,17076296519,503991842]
    | 15 => ![995484768965,93887919877,17076296519,548569791]
    | 16 => ![966371683625,93898957100,17076296519,565273811]
    | 17 => ![1076556728125,93887919877,17101068729,503991962]
    | 18 => ![1020028334479,94085918962,21098771559,535073523]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 116102523, 159592557, 175429710],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3674560, 3376437, 2410231, 2169350]⟩,
⟨66736,128831732481,17105228294,135946601,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 116102523, 159592557, 175429710],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3674560, 3376437, 2410231, 2169350]⟩,
⟨66736,128831732481,17105228294,135946601,2862185,100334165,3945200,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 116102523, 159592557, 175429710],[6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3674560, 3376437, 2410231, 2169350]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 79112747, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66059558, 111823942, 116102523, 160699297, 175429710],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3396724, 3396724, 5053125, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6088812, 3518851, 3376437, 2391808, 2169350]⟩,
⟨49888,94964266378,14123633030,0,0,0,0,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 82774772, 82505295, 154976162, 154976162, 154976162, 154976162, 82505295, 82505295, 82505295, 82505295, 67228564, 112741799, 117617129, 160926036, 176533364],[3511731, 3511731, 3511731, 3511731, 3511731, 3511731, 3511731, 4566016, 3153844, 3153844, 4822900, 4838920, 2487075, 2487075, 2487075, 2487075, 4838920, 4838920, 4838920, 4838920, 5982749, 3486951, 3334048, 2388034, 2156026]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 111150142, 116102523, 160532848, 175429710],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 5239006, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6170939, 3542269, 3376437, 2394579, 2169350]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 84310644, 158367291, 158367291, 158367291, 158367291, 84310644, 84310644, 84310644, 84310644, 67491953, 112948602, 118208977, 160977123, 176575646],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 4773848, 4731593, 2430627, 2430627, 2430627, 2430627, 4731593, 4731593, 4731593, 4731593, 5958852, 3479763, 3317484, 2387184, 2155515]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 88526750, 160188558, 160188558, 160188558, 160188558, 88526750, 88526750, 88526750, 88526750, 64140145, 110316895, 120175951, 160327010, 176037580],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 5486199, 4494922, 2400310, 2400310, 2400310, 2400310, 4494922, 4494922, 4494922, 4494922, 6279844, 3571229, 3262434, 2398005, 2162011]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 101145736, 115377671, 115377671, 91889896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70138328, 115026431, 116102523, 161490411, 175429710],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3910907, 3396724, 3396724, 4325128, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5721862, 3407548, 3376437, 2378640, 2169350]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 80216818, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66412004, 112100668, 116102523, 160767657, 175429710],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3396724, 3396724, 4976784, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6056835, 3509233, 3376437, 2390670, 2169350]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 78796525, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 65958612, 111744683, 116102523, 160679718, 175429710],[3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 4928618, 3397829, 3397829, 5074990, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6097971, 3521606, 3376437, 2392134, 2169350]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 84171926, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 67674568, 113091984, 116102523, 161012543, 175429710],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3396724, 3396724, 4739840, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5942283, 3474780, 3376437, 2386594, 2169350]⟩,
⟨50132,94085138959,14317857687,0,0,0,0,[109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 85024750, 121074371, 121074371, 81414166, 92355918, 173479360, 173479360, 173479360, 173479360, 92355918, 92355918, 92355918, 92355918, 66794225, 112400774, 116380940, 160841793, 176463640],[3615357, 3615357, 3615357, 3615357, 3615357, 3615357, 3615357, 4689140, 3237289, 3237289, 4903788, 4301600, 2192896, 2192896, 2192896, 2192896, 4301600, 4301600, 4301600, 4301600, 6022156, 3498803, 3368645, 2389436, 2156867]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 82195011, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67043490, 112596486, 116102523, 160890140, 175429710],[3555887, 3555887, 3555887, 3555887, 3555887, 3555887, 3555887, 4617703, 3396724, 3396724, 4857367, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5999541, 3492001, 3376437, 2388632, 2169350]⟩]
private theorem success : checkAll pk2_29_13_13_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_13_0 lg mn ≤ 100315903657675484 := by decide +kernel
theorem cert : Cert pk2_29_13_13_0 ![5000000000000,1490000000000,0,0] 100315903657675484 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_13_0 100315903657675484 ≤ 102662323004089905 := by decide +kernel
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
  | none => ![1036033990946,93887919877,17076296519,526271963]
  | some i => match i.val with
    | 1 => ![440467522995,128832512484,17106304006,407634407]
    | 3 => ![440467522995,128832512484,17106304006,407634555]
    | 4 => ![440467522995,128832512484,17106304006,407634555]
    | 5 => ![972853507366,93887919877,17076296519,561014815]
    | 7 => ![1047917934480,94996418998,18360364241,519736875]
    | 9 => ![917748901426,95216902537,17100539285,597781271]
    | 10 => ![1064830734480,99418893596,18889187285,510436555]
    | 12 => ![849604334480,97522802400,20530245297,648055243]
    | 13 => ![1234759708206,93887919877,17076296519,503992171]
    | 15 => ![995484768966,93887919877,17076296519,548569791]
    | 16 => ![966371683626,93898957100,17076296519,565273811]
    | 17 => ![1076556728126,93887919877,17101068729,503992171]
    | 18 => ![1025091934480,93887919877,21043066377,532288903]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 7499152, 5208821, 5208821, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 105740591, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70117104, 119449474, 116068829, 160699297, 175429710],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3396724, 3396724, 3730279, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5723551, 3282766, 3377380, 2391808, 2169350]⟩,
⟨49888,94995638995,14116836210,0,0,0,0,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 109402617, 88792057, 166785079, 166785079, 166785079, 166785079, 88792057, 88792057, 88792057, 88792057, 71286110, 121008195, 117583435, 160926036, 176533364],[3511731, 3511731, 3511731, 3511731, 3511731, 3511731, 3511731, 4566016, 3153844, 3153844, 3603005, 4481527, 2290505, 2290505, 2290505, 2290505, 4481527, 4481527, 4481527, 4481527, 5630532, 3239142, 3334991, 2388034, 2156026]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 103052297, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69258936, 119449474, 116068829, 160532848, 175429710],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 3830346, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5798535, 3282766, 3377380, 2394579, 2169350]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 110227711, 90597406, 170176208, 170176208, 170176208, 170176208, 90597406, 90597406, 90597406, 90597406, 71549499, 121617281, 118175283, 160977123, 176575646],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 3574328, 4390382, 2234056, 2234056, 2234056, 2234056, 4390382, 4390382, 4390382, 4390382, 5609574, 3222095, 3318427, 2387184, 2155515]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 99727843, 91308796, 181446440, 181446440, 181446440, 181446440, 91308796, 91308796, 91308796, 91308796, 68197691, 122422599, 120142257, 160327010, 176037580],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 3970820, 4354466, 2096711, 2096711, 2096711, 2096711, 4354466, 4354466, 4354466, 4354466, 5894821, 3199556, 3263377, 2398005, 2162011]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 118517741, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 74195874, 119449474, 116068829, 161490411, 175429710],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3910907, 3396724, 3396724, 3308842, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5398999, 3282766, 3377380, 2378640, 2169350]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 106844663, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70469550, 119449474, 116068829, 160767657, 175429710],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3396724, 3396724, 3691907, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5695507, 3282766, 3377380, 2390670, 2169350]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 105424369, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70016158, 119449474, 116068829, 160679718, 175429710],[3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 4928618, 3397829, 3397829, 3741269, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5731584, 3282766, 3377380, 2392134, 2169350]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 110799770, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 71732114, 119449474, 116068829, 161012543, 175429710],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3396724, 3396724, 3554446, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5595043, 3282766, 3377380, 2386594, 2169350]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 108289041, 98442282, 184911853, 184911853, 184911853, 184911853, 98442282, 98442282, 98442282, 98442282, 70930630, 119449474, 119449475, 160857088, 176476299],[3596542, 3596542, 3596542, 3596542, 3596542, 3596542, 3596542, 4666540, 3222139, 3222139, 3641707, 4025142, 2054873, 2054873, 2054873, 2054873, 4025142, 4025142, 4025142, 4025142, 5658818, 3282766, 3282766, 2389182, 2156715]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 108822855, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 71101036, 119449474, 116068829, 160890140, 175429710],[3555887, 3555887, 3555887, 3555887, 3555887, 3555887, 3555887, 4617703, 3396724, 3396724, 3623154, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5645259, 3282766, 3377380, 2388632, 2169350]⟩]
private theorem success : checkAll pk2_29_13_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_5_0 lg mn ≤ 102538523385582174 := by decide +kernel
theorem cert : Cert pk2_29_13_5_0 ![5000000000000,1490000000000,0,0] 102538523385582174 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_5_0 102538523385582174 ≤ 104884942731996595 := by decide +kernel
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
  | none => ![1394322069206,103712360833,18831970939,512607715]
  | some i => match i.val with
    | 1 => ![440467563419,121053098501,18861978427,406356277]
    | 3 => ![415724972653,121514578049,18861978427,430886211]
    | 4 => ![415724972653,121514578049,18861978427,430886211]
    | 5 => ![1429347224026,104121382481,18831970939,499045439]
    | 7 => ![1448792033126,104165400827,18831970939,498110079]
    | 9 => ![1329850782686,103810050413,18831970939,539582195]
    | 10 => ![1564293239106,106261007803,18831970939,465737887]
    | 12 => ![1440367505240,104635004241,20697475393,495332563]
    | 13 => ![1850476731866,103908820083,18831970939,503565363]
    | 15 => ![1485477122786,105011343690,18831970939,480134295]
    | 16 => ![1651501064306,108029643115,19881814639,428843267]
    | 17 => ![1604608401666,107003070172,19317299539,441238211]
    | 18 => ![1736394780106,109888119938,24991932101,406410167]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 107646313, 118769445, 159667295, 175429710],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 6216917, 5101118, 3652991, 3652991, 3652991, 3652991, 5101118, 5101118, 5101118, 5101118, 6641769, 3664045, 3301798, 2408987, 2169350]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 107343770, 118769445, 159592557, 175429710],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3674560, 3301798, 2410231, 2169350]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453927, 73453927, 73453927, 73453927, 73453927, 73453927, 73453927, 67795989, 73453927, 73453927, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 107343771, 118769445, 159592557, 175429710],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3674560, 3301798, 2410231, 2169350]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 113779224, 117014470, 161182312, 175429710],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3675792, 3371924, 3371924, 4459813, 4522211, 2590521, 2590521, 2590521, 2590521, 4522211, 4522211, 4522211, 4522211, 5862869, 3450895, 3350914, 2383768, 2169350]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986220, 87986220, 87986220, 68852676, 114016988, 117076367, 161241047, 175429710],[3365604, 3365604, 3365604, 3365604, 3365604, 3365604, 3365604, 3625056, 3327658, 3327658, 4411920, 4522211, 2564193, 2564193, 2564193, 2564193, 4522211, 4522211, 4522211, 4522211, 5835394, 3442631, 3349182, 2382790, 2169350]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986220, 87986220, 67000355, 112562619, 116576689, 160881773, 175429710],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 4728171, 4522211, 2758534, 2758534, 2758534, 2758534, 4522211, 4522211, 4522211, 4522211, 6003454, 3493178, 3363167, 2388771, 2169350]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 115429292, 118769445, 161589930, 175429710],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3339022, 3064722, 3064722, 4136558, 4522211, 2407806, 2407806, 2407806, 2407806, 4522211, 4522211, 4522211, 4522211, 5681035, 3395279, 3301798, 2376983, 2169350]⟩,
⟨51784,104634224238,12539291313,0,0,0,0,[117160142, 117160142, 117160142, 117160142, 117160142, 117160142, 117160142, 108135645, 117160142, 117160142, 89759773, 94698049, 149658031, 149658031, 149658031, 149658031, 94698049, 94698049, 94698049, 94698049, 68721472, 113913972, 117736701, 161215599, 176773021],[3346837, 3346837, 3346837, 3346837, 3346837, 3346837, 3346837, 3647038, 3346837, 3346837, 4432671, 4183354, 2575600, 2575600, 2575600, 2575600, 4183354, 4183354, 4183354, 4183354, 5847298, 3446211, 3330701, 2383214, 2153132]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986220, 75108275, 116715575, 116715575, 162454376, 175429710],[3402443, 3402443, 3402443, 3402443, 3402443, 3402443, 3402443, 3703197, 3064722, 3064722, 3590338, 4522211, 2315701, 2315701, 2315701, 2315701, 4522211, 4522211, 4522211, 4522211, 5330012, 3359279, 3359279, 2362593, 2169350]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 91960464, 87986221, 153327281, 153327281, 153327281, 153327281, 87986221, 87986221, 87986221, 87986221, 69423985, 114465557, 118265893, 161351858, 175429710],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3529336, 3244146, 3244146, 4321566, 4522211, 2514522, 2514522, 2514522, 2514522, 4522211, 4522211, 4522211, 4522211, 5783560, 3427041, 3315891, 2380946, 2169350]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 116495639, 120007468, 161853350, 176596203],[2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 3155786, 2897585, 2897585, 3956785, 4331553, 2289728, 2289728, 2289728, 2289728, 4331553, 4331553, 4331553, 4331553, 5572967, 3365435, 3267149, 2372598, 2155267]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 120466049, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 115922250, 119341766, 161711706, 175968964],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3254315, 2981311, 2981311, 4053451, 4434073, 2353220, 2353220, 2353220, 2353220, 4434073, 4434073, 4434073, 4434073, 5631077, 3381482, 3285780, 2374956, 2162840]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 110145735, 173737043, 173737043, 173737043, 173737043, 110145735, 110145735, 110145735, 110145735, 73331629, 117533685, 125123391, 162109780, 177513089],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 3783769, 3577177, 2189785, 2189785, 2189785, 2189785, 3577177, 3577177, 3577177, 3577177, 5467768, 3336383, 3123969, 2368330, 2144198]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 87513441, 87986221, 145912682, 145912682, 145912682, 145912682, 87986220, 87986221, 87986221, 87986221, 68004390, 113350947, 116439323, 161076515, 175429710],[3463561, 3463561, 3463561, 3463561, 3463561, 3463561, 3463561, 3792967, 3463561, 3463561, 4546080, 4522211, 2643423, 2643423, 2643423, 2643423, 4522211, 4522211, 4522211, 4522211, 5912359, 3465780, 3367011, 2385529, 2169350]⟩]
private theorem success : checkAll pk2_29_13_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_8_0 lg mn ≤ 106789285530369607 := by decide +kernel
theorem cert : Cert pk2_29_13_8_0 ![5000000000000,1490000000000,0,0] 106789285530369607 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_8_0 106789285530369607 ≤ 109164305885800498 := by decide +kernel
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
  | none => ![1935070168628,114512319441,19814944621,449667204]
  | some i => match i.val with
    | 1 => ![440467756696,116697532895,19844951584,406356398]
    | 3 => ![440467756696,116697532895,19844951584,406356398]
    | 4 => ![440467756696,116697532895,19844951584,406356398]
    | 5 => ![1873480759408,113975738742,19814944621,455933335]
    | 7 => ![1889593449608,113975738742,19814944621,451420667]
    | 9 => ![1726133981117,113975738742,21010847521,497199943]
    | 10 => ![2050184365468,116180657944,20516102221,424394224]
    | 12 => ![1986492781117,115257582050,23134668312,428910459]
    | 13 => ![2457642750608,114028707431,19814944621,449667204]
    | 15 => ![1967954689488,114988914675,19814944621,449667204]
    | 16 => ![2274467583668,119967724850,22760120806,371024551]
    | 17 => ![2124119333148,117252190462,21255952621,398683793]
    | 18 => ![2448001581117,123403284524,28570147336,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,116696752892,19843875872,135946601,2862185,100334165,3945200,[80772199, 80772199, 80772199, 80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4941952, 4941952, 4941952, 4941952, 4941952, 4941953, 4941952, 4941952, 4941952, 4941952, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,116696752892,19843875872,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77574937, 123213798, 119726616, 156398788, 169722927],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 2513957, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5159456, 3177413, 3275009, 2463394, 2241602]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77825867, 123213798, 119726616, 156447458, 169722927],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 2500872, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5142106, 3177413, 3275009, 2462584, 2241602]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202498859, 202498859, 202498859, 202498859, 105235633, 105235633, 105235633, 105235633, 75280246, 123213799, 121136879, 155953712, 171051708],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 2637711, 3747829, 1842548, 1842548, 1842548, 1842548, 3747829, 3747829, 3747829, 3747829, 5318122, 3177413, 3235540, 2470803, 2222205]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 161981780, 106025487, 199155982, 199155982, 199155982, 199155982, 106025487, 106025487, 106025487, 106025487, 80326816, 124064718, 120553453, 156932539, 170501991],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2370460, 3720377, 1882906, 1882906, 1882906, 1882906, 3720377, 3720377, 3720377, 3720377, 4969179, 3153598, 3251868, 2454509, 2228842]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115445983, 216851237, 216851237, 216851237, 216851237, 115445983, 115445983, 115445983, 115445983, 79334919, 124488666, 123641776, 156740152, 171702605],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2422183, 3394812, 1722772, 1722772, 1722772, 1722772, 3394812, 3394812, 3394812, 3394812, 5037763, 3141733, 3165435, 2457712, 2214347]⟩,
⟨46746,114027927428,7948159370,0,0,0,0,[128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 181859745, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 86672336, 123213798, 119726616, 158163308, 169722927],[3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 2091721, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 4591191, 3177413, 3275009, 2434022, 2241602]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 79046221, 123213798, 119726616, 156684156, 169722927],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2437237, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5057725, 3177413, 3275009, 2458644, 2241602]⟩,
⟨48940,119966944847,9248530741,0,0,0,0,[153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 172923486, 114098680, 214320492, 202924354, 214320492, 214320492, 114098680, 114098680, 114098680, 114098680, 83819669, 126788441, 123200089, 157610009, 172422542],[2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2199607, 3439792, 1743604, 1837411, 1743604, 1743604, 3439792, 3439792, 3439792, 3439792, 4760781, 3077369, 3177797, 2443232, 2205655]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 165588722, 108686821, 202924354, 204154974, 204154974, 204154974, 108686821, 108686821, 108686821, 108686821, 81478237, 124962596, 121425918, 157155867, 171324047],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2310419, 3627882, 1837411, 1827281, 1827281, 1827281, 3627882, 3627882, 3627882, 3627882, 4899979, 3128469, 3227451, 2450792, 2218917]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134998067, 251394156, 251394156, 251394156, 251394156, 134998067, 134998067, 134998067, 134998067, 86522185, 131554356, 130051539, 158134185, 172856377],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2097400, 2883006, 1440680, 1440680, 1440680, 1440680, 2883006, 2883006, 2883006, 2883006, 4600118, 2958597, 2991585, 2434507, 2200417]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 156365898, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 78534092, 123213798, 119726616, 156584825, 169722927],[2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2463942, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5093136, 3177413, 3275009, 2460298, 2241602]⟩]
private theorem success : checkAll pk2_29_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_16_0_0 lg mn ≤ 115580983951381408 := by decide +kernel
theorem cert : Cert pk2_29_16_0_0 ![5000000000000,1490000000000,0,0] 115580983951381408 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_16_0_0 115580983951381408 ≤ 118027835037653663 := by decide +kernel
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
  | none => ![1935070184606,114512319441,19814944646,449667204]
  | some i => match i.val with
    | 1 => ![440467767740,116697532895,19844951584,406356398]
    | 3 => ![440467767740,116697532895,19844951584,406356398]
    | 4 => ![440467767740,116697532895,19844951584,406356250]
    | 5 => ![1873480775386,113975738742,19814944646,455933335]
    | 7 => ![1889593465586,113975738742,19814944646,451420667]
    | 9 => ![1726133992160,113975738742,21023449330,497199943]
    | 10 => ![2050184381446,116180657944,20516102246,424394224]
    | 12 => ![1986492792160,115257582050,23134652178,428910459]
    | 13 => ![2457642766586,114028707431,19814944646,449667204]
    | 15 => ![1967954705466,114988914675,19814944646,449667204]
    | 16 => ![2274467599646,119967724850,22760120806,371024551]
    | 17 => ![2124119349126,117252190462,21255952646,398683793]
    | 18 => ![2448001592160,123403284524,28570131202,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 123213798, 119726616, 148042798, 162860960],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003235, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,116696752892,19843875872,135946601,2862185,100334165,3945200,[80772199, 80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213799, 119726616, 148042798, 162860960],[4941952, 4941952, 4941952, 4941953, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,116696752892,19843875872,135946601,2862185,100334165,3945200,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016966, 91016966, 67002779, 123213798, 119726616, 148042798, 162860960],[4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 123213798, 119726616, 150093361, 162860960],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 2513957, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5159456, 3177413, 3275009, 2568354, 2355825]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 123213798, 119726616, 150142031, 162860960],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 2500872, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5142106, 3177413, 3275009, 2567544, 2355825]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 123213798, 121152150, 149648285, 164189741],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 2637711, 3747829, 1841491, 1841491, 1841491, 1841491, 3747829, 3747829, 3747829, 3747829, 5318122, 3177413, 3235113, 2575763, 2333707]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619601, 138619601, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 161981780, 106025487, 199155982, 199155982, 199155982, 199155982, 106025487, 106025487, 106025487, 106025487, 80326816, 124064718, 120553453, 150627112, 163640024],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2370460, 3720377, 1882906, 1882906, 1882906, 1882906, 3720377, 3720377, 3720377, 3720377, 4969179, 3153598, 3251868, 2559469, 2342857]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115445983, 216851237, 216851237, 216851237, 216851237, 115445983, 115445983, 115445983, 115445983, 79334919, 124488666, 123641776, 150434725, 164840638],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2422183, 3394812, 1722772, 1722772, 1722772, 1722772, 3394812, 3394812, 3394812, 3394812, 5037763, 3141733, 3165435, 2562672, 2322872]⟩,
⟨46746,114027927428,7948159370,0,0,0,0,[128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 181859745, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 86672336, 123213798, 119726616, 151857881, 162860960],[3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 2091721, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 4591191, 3177413, 3275009, 2538982, 2355825]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059793, 133059793, 133059793, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 123213798, 119726616, 150378729, 162860960],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2437237, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5057725, 3177413, 3275009, 2563604, 2355825]⟩,
⟨48940,119966944847,9248530741,0,0,0,0,[153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 172923486, 114098680, 202924354, 214320492, 214320492, 214320492, 114098680, 114098680, 114098680, 114098680, 83819669, 126788441, 123200089, 151304582, 165560575],[2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2199607, 3439792, 1837411, 1743604, 1743604, 1743604, 3439792, 3439792, 3439792, 3439792, 4760781, 3077369, 3177797, 2548192, 2310888]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 143618593, 165588722, 108686821, 204154974, 204154974, 204154974, 204154974, 108686821, 108686821, 108686821, 108686821, 81478237, 124962596, 121425918, 150850440, 164462080],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2310419, 3627882, 1827281, 1827281, 1827281, 1827281, 3627882, 3627882, 3627882, 3627882, 4899979, 3128469, 3227451, 2555752, 2329173]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134998067, 250671240, 251394156, 250671240, 202924354, 134998067, 134998067, 134998067, 134998067, 86522185, 131554356, 130051539, 151828758, 165994410],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2097400, 2883006, 1444382, 1440680, 1444382, 1837411, 2883006, 2883006, 2883006, 2883006, 4600118, 2958597, 2991585, 2539467, 2303666]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 156365898, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 78534092, 123213798, 119726616, 150279398, 162860960],[2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2463942, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5093136, 3177413, 3275009, 2565257, 2355825]⟩]
private theorem success : checkAll pk2_29_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_16_16_0 lg mn ≤ 113574754976192724 := by decide +kernel
theorem cert : Cert pk2_29_16_16_0 ![5000000000000,1490000000000,0,0] 113574754976192724 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_16_16_0 113574754976192724 ≤ 116021606062464979 := by decide +kernel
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
  | none => ![1812443558269,113323322965,19830531878,473027335]
  | some i => match i.val with
    | 1 => ![440467756698,116628465585,19860538839,406356398]
    | 3 => ![440467756698,116628465585,19860538839,406356398]
    | 4 => ![440467756698,116628465585,19860538839,406356398]
    | 5 => ![1873480759409,113839481988,19830531878,455933335]
    | 7 => ![1889593449609,113975738742,19830531878,451420667]
    | 9 => ![1726133981118,113323322965,21739256496,497199139]
    | 10 => ![2050184365469,116180657944,20516102378,424394308]
    | 12 => ![1986492781118,115257582050,23134667632,428910459]
    | 13 => ![2036735384029,114045065288,19830531878,449125466]
    | 15 => ![1967954689489,114988914675,19830531878,449125466]
    | 16 => ![2274882781118,119975942323,22764274238,370955435]
    | 17 => ![2124119333149,117252190462,21255952778,398683661]
    | 18 => ![2448001581118,123403284524,28570147504,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 123213798, 119726616, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003235, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213798, 119726616, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213798, 119726616, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 123213798, 119726616, 156398788, 169722927],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 2513957, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5159456, 3177413, 3275009, 2463394, 2241602]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 123213798, 119726616, 156447458, 169722927],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 2500872, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5142106, 3177413, 3275009, 2462584, 2241602]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 123213799, 121977862, 155953712, 171051708],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 2637711, 3747829, 1841491, 1841491, 1841491, 1841491, 3747829, 3747829, 3747829, 3747829, 5318122, 3177413, 3212003, 2470803, 2222205]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 161981780, 105969418, 199050663, 199050663, 199050663, 199050663, 105969418, 105969418, 105969418, 105969418, 80326816, 124045802, 120535072, 156932539, 170484672],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2370460, 3722326, 1884177, 1884177, 1884177, 1884177, 3722326, 3722326, 3722326, 3722326, 4969179, 3154128, 3252383, 2454509, 2229051]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115389913, 216745918, 216745918, 216745918, 216745918, 115389913, 115389913, 115389913, 115389913, 79334919, 125137531, 123623394, 156740152, 171702605],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2422183, 3396381, 1723639, 1723639, 1723639, 1723639, 3396381, 3396381, 3396381, 3396381, 5037763, 3123573, 3165950, 2457712, 2214347]⟩,
⟨46746,114044285285,7944632776,0,0,0,0,[128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 161325673, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 80117371, 123213798, 119726616, 156891915, 169722927],[3034622, 3034622, 3034622, 3034622, 3034622, 3034622, 3034622, 3034622, 3034622, 3034622, 2381382, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 4983661, 3177413, 3275009, 2455186, 2241602]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059793, 133059793, 133059793, 133059793, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 123213798, 119726616, 156684156, 169722927],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2437237, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5057725, 3177413, 3275009, 2458644, 2241602]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 170456466, 114057551, 214243237, 214243237, 214243237, 214243237, 114057551, 114057551, 114057551, 114057551, 83826133, 126774565, 123186606, 157611262, 172423580],[2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2229391, 3441221, 1744239, 1744239, 1744239, 1744239, 3441221, 3441221, 3441221, 3441221, 4760397, 3077758, 3178174, 2443212, 2205643]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 143618593, 165588722, 108630752, 204049655, 204049655, 204049655, 204049655, 108630752, 108630752, 108630752, 108630752, 81478237, 124943679, 121407537, 157155867, 171306728],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2310419, 3629831, 1828148, 1828148, 1828148, 1828148, 3629831, 3629831, 3629831, 3629831, 4899979, 3128999, 3227965, 2450792, 2219126]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134941997, 251394156, 250671240, 250671240, 251394156, 134941997, 134941997, 134941997, 134941997, 86522185, 132008791, 130033158, 158134185, 172856377],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2097400, 2884236, 1440680, 1444382, 1444382, 1440680, 2884236, 2884236, 2884236, 2884236, 4600118, 2948622, 2991989, 2434507, 2200417]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 150383529, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 76624378, 123213798, 119726616, 156214419, 169722927],[3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 2563524, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5225182, 3177413, 3275009, 2466463, 2241602]⟩]
private theorem success : checkAll pk2_29_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_0_0 lg mn ≤ 114676138002503336 := by decide +kernel
theorem cert : Cert pk2_29_17_0_0 ![5000000000000,1490000000000,0,0] 114676138002503336 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_0_0 114676138002503336 ≤ 117051158357934227 := by decide +kernel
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
  | none => ![1812443574245,113323322965,19830531902,473027335]
  | some i => match i.val with
    | 1 => ![440467767738,116628465585,19860538839,406356398]
    | 3 => ![440467767738,116628465585,19860538839,406356398]
    | 4 => ![440467767738,116628465585,19860538839,406356398]
    | 5 => ![1873480775385,113839481988,19830531902,455933335]
    | 7 => ![1889593465585,113975738742,19830531902,451420667]
    | 9 => ![1726133992159,113323322965,21039036585,497199139]
    | 10 => ![2050184381445,116180657944,20516102402,424394308]
    | 12 => ![1986492792159,115257582050,23134651497,428910459]
    | 13 => ![2457624227225,114045065288,19830531902,449125466]
    | 15 => ![1967954705465,114988914675,19830531902,449125466]
    | 16 => ![2274882792159,119975942323,22764274237,370955435]
    | 17 => ![2124119349125,117252190462,21255952802,398683661]
    | 18 => ![2448001592159,123403284524,28570131369,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 148042798, 162860960],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772199, 80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 148042798, 162860960],[4941952, 4941952, 4941952, 4941953, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 148042798, 162860960],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 126672093, 126672093, 126672093, 126672093, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 123213798, 119726616, 150093361, 162860960],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 2513957, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5159456, 3177413, 3275009, 2568354, 2355825]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 123213798, 119726616, 150142031, 162860960],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 2500872, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5142106, 3177413, 3275009, 2567544, 2355825]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 123213799, 121152150, 149648285, 164189741],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 2637711, 3747829, 1841491, 1841491, 1841491, 1841491, 3747829, 3747829, 3747829, 3747829, 5318122, 3177413, 3235113, 2575763, 2333707]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619600, 138619600, 138619600, 138619600, 161981780, 105969418, 170456466, 199050663, 199050663, 199050663, 105969418, 105969418, 105969418, 105969418, 80326816, 124045802, 120535072, 150627112, 163622705],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2370460, 3722326, 2229391, 1884177, 1884177, 1884177, 3722326, 3722326, 3722326, 3722326, 4969179, 3154128, 3252383, 2559469, 2343146]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115389913, 216745918, 216745918, 216745918, 216745918, 115389913, 115389913, 115389913, 115389913, 79334919, 125137531, 123623394, 150434725, 164840638],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2422183, 3396381, 1723639, 1723639, 1723639, 1723639, 3396381, 3396381, 3396381, 3396381, 5037763, 3123573, 3165950, 2562672, 2322872]⟩,
⟨46746,114044285285,7944632776,0,0,0,0,[128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 181858836, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 86672045, 123213798, 119726616, 151857825, 162860960],[3034622, 3034622, 3034622, 3034622, 3034622, 3034622, 3034622, 3034622, 3034622, 3034622, 2091732, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 4591208, 3177413, 3275009, 2538983, 2355825]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 123213798, 119726616, 150378729, 162860960],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2437237, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5057725, 3177413, 3275009, 2563604, 2355825]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 172943736, 114057551, 214243237, 214243237, 214243237, 214243237, 114057551, 114057551, 114057551, 114057551, 83826133, 126774565, 123186606, 151305835, 165561613],[2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2199363, 3441221, 1744239, 1744239, 1744239, 1744239, 3441221, 3441221, 3441221, 3441221, 4760397, 3077758, 3178174, 2548171, 2310871]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 165588722, 108630752, 204049655, 204049655, 204049655, 204049655, 108630752, 108630752, 108630752, 108630752, 81478237, 124943679, 121407537, 150850440, 164444761],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2310419, 3629831, 1828148, 1828148, 1828148, 1828148, 3629831, 3629831, 3629831, 3629831, 4899979, 3128999, 3227965, 2555752, 2329462]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134941997, 251394156, 251394156, 202924354, 251394156, 134941997, 134941997, 134941997, 134941997, 86522185, 132008791, 130033158, 151828758, 165994410],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2097400, 2884236, 1440680, 1440680, 1837411, 1440680, 2884236, 2884236, 2884236, 2884236, 4600118, 2948622, 2991989, 2539467, 2303666]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 150383529, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 76624378, 123213798, 119726616, 149908992, 162860960],[3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 2563524, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5225182, 3177413, 3275009, 2571423, 2355825]⟩]
private theorem success : checkAll pk2_29_17_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_16_0 lg mn ≤ 112669909261242400 := by decide +kernel
theorem cert : Cert pk2_29_17_16_0 ![5000000000000,1490000000000,0,0] 112669909261242400 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_16_0 112669909261242400 ≤ 115044929616673291 := by decide +kernel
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
  | none => ![1676369621768,113975738742,19814944621,512967947]
  | some i => match i.val with
    | 1 => ![440467756696,116697532895,19844951584,406356398]
    | 3 => ![440467756696,116697532895,19844951584,406356398]
    | 4 => ![440467756696,116697532895,19844951584,406356398]
    | 5 => ![1873480759408,113975738742,19814944621,455933335]
    | 7 => ![1889593449608,113975738742,19814944621,451420667]
    | 9 => ![1726133981117,113975738742,21729630680,497199139]
    | 10 => ![2050184365468,116180657944,20516102221,424394224]
    | 12 => ![1986492781117,115257582050,23134668312,428910459]
    | 13 => ![2457642750608,114028707431,19814944621,449667204]
    | 15 => ![1967954689488,114988914675,19814944621,449667204]
    | 16 => ![2274467583668,119967724850,22760120806,371024551]
    | 17 => ![2124119333148,117252190462,21255952621,398683793]
    | 18 => ![2448001581117,123403284524,28570147336,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,116696752892,19843875872,135946601,2862185,100334165,3945200,[80772199, 80772199, 80772199, 80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4941952, 4941952, 4941952, 4941952, 4941952, 4941953, 4941952, 4941952, 4941952, 4941952, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,116696752892,19843875872,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 123213798, 119726616, 156398788, 169722927],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 2513957, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5159456, 3177413, 3275009, 2463394, 2241602]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 123213798, 119726616, 156447458, 169722927],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 2500872, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5142106, 3177413, 3275009, 2462584, 2241602]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 123213798, 121984892, 155953712, 171051708],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 2637711, 3747829, 1841491, 1841491, 1841491, 1841491, 3747829, 3747829, 3747829, 3747829, 5318122, 3177413, 3211807, 2470803, 2222205]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 161981780, 106025487, 199155982, 199155982, 199155982, 199155982, 106025487, 106025487, 106025487, 106025487, 80326816, 124064718, 120553453, 156932539, 170501991],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2370460, 3720377, 1882906, 1882906, 1882906, 1882906, 3720377, 3720377, 3720377, 3720377, 4969179, 3153598, 3251868, 2454509, 2228842]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115445983, 216851237, 216851237, 216851237, 216851237, 115445983, 115445983, 115445983, 115445983, 79334919, 124488666, 123641776, 156740152, 171702605],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2422183, 3394812, 1722772, 1722772, 1722772, 1722772, 3394812, 3394812, 3394812, 3394812, 5037763, 3141733, 3165435, 2457712, 2214347]⟩,
⟨46746,114027927428,7948159370,0,0,0,0,[128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 181859745, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 86672336, 123213798, 119726616, 158163308, 169722927],[3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 2091721, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 4591191, 3177413, 3275009, 2434022, 2241602]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059792, 133059792, 133059792, 133059793, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 123213798, 119726616, 156684156, 169722927],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2437237, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5057725, 3177413, 3275009, 2458644, 2241602]⟩,
⟨48940,119966944847,9248530741,0,0,0,0,[153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 172923486, 114098680, 214320492, 202924354, 202924354, 214320492, 114098680, 114098680, 114098680, 114098680, 83819669, 126788441, 123200089, 157610009, 172422542],[2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2199607, 3439792, 1743604, 1837411, 1837411, 1743604, 3439792, 3439792, 3439792, 3439792, 4760781, 3077369, 3177797, 2443232, 2205655]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618593, 143618593, 143618593, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 165588722, 108686821, 204154974, 204154974, 204154974, 204154974, 108686821, 108686821, 108686821, 108686821, 81478237, 124962596, 121425918, 157155867, 171324047],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2310419, 3627882, 1827281, 1827281, 1827281, 1827281, 3627882, 3627882, 3627882, 3627882, 4899979, 3128469, 3227451, 2450792, 2218917]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134998067, 251394156, 250671240, 251394156, 251394156, 134998067, 134998067, 134998067, 134998067, 86522185, 131554356, 130051539, 158134185, 172856377],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2097400, 2883006, 1440680, 1444382, 1440680, 1440680, 2883006, 2883006, 2883006, 2883006, 4600118, 2958597, 2991585, 2434507, 2200417]⟩,
⟨45067,113974958739,10048144943,0,0,0,0,[113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 143745129, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 74505242, 123213798, 119726616, 155803394, 169722927],[3465995, 3465995, 3465995, 3465995, 3465995, 3465995, 3465995, 3465995, 3465995, 3465995, 2691002, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5374382, 3177413, 3275009, 2473305, 2241602]⟩]
private theorem success : checkAll pk2_29_17_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_1_0 lg mn ≤ 114632918637311078 := by decide +kernel
theorem cert : Cert pk2_29_17_1_0 ![5000000000000,1490000000000,0,0] 114632918637311078 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_1_0 114632918637311078 ≤ 116979337983725499 := by decide +kernel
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
  | none => ![1812443361543,113323322965,19830531351,473027335]
  | some i => match i.val with
    | 1 => ![440467522996,116628465585,19860538839,406356250]
    | 3 => ![440467522996,116628465585,19860538839,406356398]
    | 4 => ![440467522996,116628465585,19860538839,406356398]
    | 5 => ![1873480893743,113839481988,19830531351,455933335]
    | 7 => ![1889593583943,113975738742,19830531351,451420667]
    | 9 => ![1726134147417,113323322965,21739270177,497199944]
    | 10 => ![2050184499803,116180657944,20516101851,424394308]
    | 12 => ![1986492947417,115257582050,23134681313,428910459]
    | 13 => ![2036735518363,114045065288,19830531351,449125466]
    | 15 => ![1967954823823,114988914675,19830531351,449125466]
    | 16 => ![2274882547417,119975942323,22764285089,370955435]
    | 17 => ![2124119467483,117252190462,21255953151,398683788]
    | 18 => ![2448001424563,123403284524,28570161185,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199362, 123599381, 159592557, 175429710],[4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 127199362, 123599381, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003235, 3065869, 3166622, 2410231, 2169350]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 126672093, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 127199362, 123599381, 161643121, 175429710],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 2513957, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5159456, 3065869, 3166622, 2376098, 2169350]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761529, 127761529, 127761528, 127761529, 127761529, 127761528, 127761529, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 127199362, 123599381, 161691791, 175429710],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 2500872, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5142106, 3065869, 3166622, 2375287, 2169350]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 127199362, 125850627, 161198045, 176758492],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 2637711, 3747829, 1841491, 1841491, 1841491, 1841491, 3747829, 3747829, 3747829, 3747829, 5318122, 3065869, 3103616, 2383506, 2153308]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619601, 138619600, 138619600, 138619600, 138619601, 138619601, 138619600, 138619600, 138619600, 138619600, 161981780, 105969418, 199050663, 199050663, 199050663, 199050663, 105969418, 105969418, 105969418, 105969418, 80326816, 128031366, 124407837, 162176872, 176191455],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2370460, 3722326, 1884177, 1884177, 1884177, 1884177, 3722326, 3722326, 3722326, 3722326, 4969179, 3042583, 3143995, 2367213, 2160154]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115389913, 216745918, 216745918, 216745918, 216745918, 115389913, 115389913, 115389913, 115389913, 79334919, 129597362, 127496159, 161984485, 177409389],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2422183, 3396381, 1723639, 1723639, 1723639, 1723639, 3396381, 3396381, 3396381, 3396381, 5037763, 3001555, 3057562, 2370415, 2145450]⟩,
⟨46746,114044285285,7944632776,0,0,0,0,[128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 161325673, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 80117371, 127199362, 123599381, 162136248, 175429710],[3034622, 3034622, 3034622, 3034622, 3034622, 3034622, 3034622, 3034622, 3034622, 3034622, 2381382, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 4983661, 3065869, 3166622, 2367889, 2169350]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793, 133059792, 133059793, 133059793, 133059793, 133059793, 133059792, 133059792, 133059792, 133059792, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 127199362, 123599381, 161928489, 175429710],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2437237, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5057725, 3065869, 3166622, 2371347, 2169350]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 172943736, 114057551, 214243237, 214243237, 214243237, 214243237, 114057551, 114057551, 114057551, 114057551, 83826133, 130760129, 127059371, 162855595, 178130363],[2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2199363, 3441221, 1744239, 1744239, 1744239, 1744239, 3441221, 3441221, 3441221, 3441221, 4760397, 2976031, 3069787, 2355915, 2136745]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 165588722, 108630752, 204049655, 204049655, 204049655, 202924354, 108630752, 108630752, 108630752, 108630752, 81478237, 128929243, 125280302, 162400200, 177013512],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2310419, 3629831, 1828148, 1828148, 1828148, 1837411, 3629831, 3629831, 3629831, 3629831, 4899979, 3017454, 3119578, 2363495, 2150229]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134941997, 202924354, 250671240, 202924354, 250671240, 134941997, 134941997, 134941997, 134941997, 86522185, 136358229, 133905923, 163378518, 178563160],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2097400, 2884236, 1837411, 1444382, 1837411, 1444382, 2884236, 2884236, 2884236, 2884236, 4600118, 2853149, 2906979, 2347210, 2131520]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 150383529, 103503336, 194418429, 170456466, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 76624378, 127199362, 123599381, 161458751, 175429710],[3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 2563524, 3811287, 1940102, 2229391, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5225182, 3065869, 3166622, 2379167, 2169350]⟩]
private theorem success : checkAll pk2_29_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_1_0_0 lg mn ≤ 116705935096834964 := by decide +kernel
theorem cert : Cert pk2_29_1_0_0 ![5000000000000,1490000000000,0,0] 116705935096834964 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_1_0_0 116705935096834964 ≤ 119080955452265855 := by decide +kernel
end pk2_29_1_0_0_v
end
end Band78A1.Early80

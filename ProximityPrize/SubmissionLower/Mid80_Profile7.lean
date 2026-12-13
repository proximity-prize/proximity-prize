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
def pk2_29_1_1_0 : Profile := ⟨HS308, ML618, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_29_1_1_0_seedTab (i : ℕ) : Mass := ML557.getD i (fun _ => 0)
private theorem pk2_29_1_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_1_0.cutWeight 0) i k = pk2_29_1_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_1_1_0.cutWeight 0) pk2_29_1_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_1_1_0_seedLimit_eq : pk2_29_1_1_0.seedLimit = (72609143927371 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_1_0.cutWeight 0) pk2_29_1_1_0.history pk2_29_1_1_0_seedTab pk2_29_1_1_0_seedRun]; decide +kernel
private def pk2_29_1_1_0_pointTab (i : ℕ) : Mass := ML558.getD i (fun _ => 0)
private theorem pk2_29_1_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_1_0.cutWeight 2) i k = pk2_29_1_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_1_1_0.cutWeight 2) pk2_29_1_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_1_1_0_pointLimit_eq : pk2_29_1_1_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_1_0.cutWeight 2) (fun _ => pk2_29_1_1_0.initialMass) pk2_29_1_1_0_pointTab pk2_29_1_1_0_pointRun]; decide +kernel
theorem pk2_29_1_1_0_valid : pk2_29_1_1_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_1_1_0 W181 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_1_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_1_1_0

section Prof_pk2_29_21_0_0
def pk2_29_21_0_0 : Profile := ⟨HS309, ML619, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_29_21_0_0_seedTab (i : ℕ) : Mass := ML620.getD i (fun _ => 0)
private theorem pk2_29_21_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_0_0.cutWeight 0) i k = pk2_29_21_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_21_0_0.cutWeight 0) pk2_29_21_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_21_0_0_seedLimit_eq : pk2_29_21_0_0.seedLimit = (67371570650107 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_0_0.cutWeight 0) pk2_29_21_0_0.history pk2_29_21_0_0_seedTab pk2_29_21_0_0_seedRun]; decide +kernel
private def pk2_29_21_0_0_pointTab (i : ℕ) : Mass := ML621.getD i (fun _ => 0)
private theorem pk2_29_21_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_0_0.cutWeight 2) i k = pk2_29_21_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_21_0_0.cutWeight 2) pk2_29_21_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_21_0_0_pointLimit_eq : pk2_29_21_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_0_0.cutWeight 2) (fun _ => pk2_29_21_0_0.initialMass) pk2_29_21_0_0_pointTab pk2_29_21_0_0_pointRun]; decide +kernel
theorem pk2_29_21_0_0_valid : pk2_29_21_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_21_0_0 W88 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_21_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_21_0_0

section Prof_pk2_29_21_5_0
def pk2_29_21_5_0 : Profile := ⟨HS310, ML622, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_29_21_5_0_seedTab (i : ℕ) : Mass := ML572.getD i (fun _ => 0)
private theorem pk2_29_21_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_5_0.cutWeight 0) i k = pk2_29_21_5_0_seedTab i k := running_eq_table_fast 25 (pk2_29_21_5_0.cutWeight 0) pk2_29_21_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_21_5_0_seedLimit_eq : pk2_29_21_5_0.seedLimit = (60723289073481 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_5_0.cutWeight 0) pk2_29_21_5_0.history pk2_29_21_5_0_seedTab pk2_29_21_5_0_seedRun]; decide +kernel
private def pk2_29_21_5_0_pointTab (i : ℕ) : Mass := ML573.getD i (fun _ => 0)
private theorem pk2_29_21_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_5_0.cutWeight 2) i k = pk2_29_21_5_0_pointTab i k := running_eq_table_fast 25 (pk2_29_21_5_0.cutWeight 2) pk2_29_21_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_21_5_0_pointLimit_eq : pk2_29_21_5_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_5_0.cutWeight 2) (fun _ => pk2_29_21_5_0.initialMass) pk2_29_21_5_0_pointTab pk2_29_21_5_0_pointRun]; decide +kernel
theorem pk2_29_21_5_0_valid : pk2_29_21_5_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_21_5_0 W185 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_21_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_21_5_0

section Prof_pk2_29_24_0_0
def pk2_29_24_0_0 : Profile := ⟨HS311, ML623, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_29_24_0_0_seedTab (i : ℕ) : Mass := ML575.getD i (fun _ => 0)
private theorem pk2_29_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_0_0.cutWeight 0) i k = pk2_29_24_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_0_0.cutWeight 0) pk2_29_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_0_0_seedLimit_eq : pk2_29_24_0_0.seedLimit = (72084233669187 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_0_0.cutWeight 0) pk2_29_24_0_0.history pk2_29_24_0_0_seedTab pk2_29_24_0_0_seedRun]; decide +kernel
private def pk2_29_24_0_0_pointTab (i : ℕ) : Mass := ML576.getD i (fun _ => 0)
private theorem pk2_29_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_0_0.cutWeight 2) i k = pk2_29_24_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_0_0.cutWeight 2) pk2_29_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_0_0_pointLimit_eq : pk2_29_24_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_0_0.cutWeight 2) (fun _ => pk2_29_24_0_0.initialMass) pk2_29_24_0_0_pointTab pk2_29_24_0_0_pointRun]; decide +kernel
theorem pk2_29_24_0_0_valid : pk2_29_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_24_0_0 W186 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_24_0_0

section Prof_pk2_29_24_16_0
def pk2_29_24_16_0 : Profile := ⟨HS312, ML624, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_29_24_16_0_seedTab (i : ℕ) : Mass := ML625.getD i (fun _ => 0)
private theorem pk2_29_24_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_16_0.cutWeight 0) i k = pk2_29_24_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_16_0.cutWeight 0) pk2_29_24_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_16_0_seedLimit_eq : pk2_29_24_16_0.seedLimit = (72084233669187 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_16_0.cutWeight 0) pk2_29_24_16_0.history pk2_29_24_16_0_seedTab pk2_29_24_16_0_seedRun]; decide +kernel
private def pk2_29_24_16_0_pointTab (i : ℕ) : Mass := ML626.getD i (fun _ => 0)
private theorem pk2_29_24_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_16_0.cutWeight 2) i k = pk2_29_24_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_16_0.cutWeight 2) pk2_29_24_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_16_0_pointLimit_eq : pk2_29_24_16_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_16_0.cutWeight 2) (fun _ => pk2_29_24_16_0.initialMass) pk2_29_24_16_0_pointTab pk2_29_24_16_0_pointRun]; decide +kernel
theorem pk2_29_24_16_0_valid : pk2_29_24_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_24_16_0 W195 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_24_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_24_16_0

section Prof_pk2_29_24_24_0
def pk2_29_24_24_0 : Profile := ⟨HS313, ML627, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_29_24_24_0_seedTab (i : ℕ) : Mass := ML578.getD i (fun _ => 0)
private theorem pk2_29_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_24_0.cutWeight 0) i k = pk2_29_24_24_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_24_0.cutWeight 0) pk2_29_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_24_0_seedLimit_eq : pk2_29_24_24_0.seedLimit = (70507062429666 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_24_0.cutWeight 0) pk2_29_24_24_0.history pk2_29_24_24_0_seedTab pk2_29_24_24_0_seedRun]; decide +kernel
private def pk2_29_24_24_0_pointTab (i : ℕ) : Mass := ML579.getD i (fun _ => 0)
private theorem pk2_29_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_24_0.cutWeight 2) i k = pk2_29_24_24_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_24_0.cutWeight 2) pk2_29_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_24_0_pointLimit_eq : pk2_29_24_24_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_24_0.cutWeight 2) (fun _ => pk2_29_24_24_0.initialMass) pk2_29_24_24_0_pointTab pk2_29_24_24_0_pointRun]; decide +kernel
theorem pk2_29_24_24_0_valid : pk2_29_24_24_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_24_24_0 W187 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_24_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_24_24_0

section Prof_pk2_29_24_8_0
def pk2_29_24_8_0 : Profile := ⟨HS314, ML628, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_29_24_8_0_seedTab (i : ℕ) : Mass := ML581.getD i (fun _ => 0)
private theorem pk2_29_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_8_0.cutWeight 0) i k = pk2_29_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_8_0.cutWeight 0) pk2_29_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_8_0_seedLimit_eq : pk2_29_24_8_0.seedLimit = (70507062429666 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_8_0.cutWeight 0) pk2_29_24_8_0.history pk2_29_24_8_0_seedTab pk2_29_24_8_0_seedRun]; decide +kernel
private def pk2_29_24_8_0_pointTab (i : ℕ) : Mass := ML582.getD i (fun _ => 0)
private theorem pk2_29_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_8_0.cutWeight 2) i k = pk2_29_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_8_0.cutWeight 2) pk2_29_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_8_0_pointLimit_eq : pk2_29_24_8_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_8_0.cutWeight 2) (fun _ => pk2_29_24_8_0.initialMass) pk2_29_24_8_0_pointTab pk2_29_24_8_0_pointRun]; decide +kernel
theorem pk2_29_24_8_0_valid : pk2_29_24_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_24_8_0 W188 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_24_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_24_8_0

section Prof_pk2_29_25_0_0
def pk2_29_25_0_0 : Profile := ⟨HS315, ML629, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_29_25_0_0_seedTab (i : ℕ) : Mass := ML575.getD i (fun _ => 0)
private theorem pk2_29_25_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_0_0.cutWeight 0) i k = pk2_29_25_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_0_0.cutWeight 0) pk2_29_25_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_0_0_seedLimit_eq : pk2_29_25_0_0.seedLimit = (71656997248851 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_0_0.cutWeight 0) pk2_29_25_0_0.history pk2_29_25_0_0_seedTab pk2_29_25_0_0_seedRun]; decide +kernel
private def pk2_29_25_0_0_pointTab (i : ℕ) : Mass := ML576.getD i (fun _ => 0)
private theorem pk2_29_25_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_0_0.cutWeight 2) i k = pk2_29_25_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_0_0.cutWeight 2) pk2_29_25_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_0_0_pointLimit_eq : pk2_29_25_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_0_0.cutWeight 2) (fun _ => pk2_29_25_0_0.initialMass) pk2_29_25_0_0_pointTab pk2_29_25_0_0_pointRun]; decide +kernel
theorem pk2_29_25_0_0_valid : pk2_29_25_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_0_0 W186 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_0_0

section Prof_pk2_29_25_16_0
def pk2_29_25_16_0 : Profile := ⟨HS316, ML630, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_29_25_16_0_seedTab (i : ℕ) : Mass := ML625.getD i (fun _ => 0)
private theorem pk2_29_25_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_16_0.cutWeight 0) i k = pk2_29_25_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_16_0.cutWeight 0) pk2_29_25_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_16_0_seedLimit_eq : pk2_29_25_16_0.seedLimit = (71656997248851 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_16_0.cutWeight 0) pk2_29_25_16_0.history pk2_29_25_16_0_seedTab pk2_29_25_16_0_seedRun]; decide +kernel
private def pk2_29_25_16_0_pointTab (i : ℕ) : Mass := ML626.getD i (fun _ => 0)
private theorem pk2_29_25_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_16_0.cutWeight 2) i k = pk2_29_25_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_16_0.cutWeight 2) pk2_29_25_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_16_0_pointLimit_eq : pk2_29_25_16_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_16_0.cutWeight 2) (fun _ => pk2_29_25_16_0.initialMass) pk2_29_25_16_0_pointTab pk2_29_25_16_0_pointRun]; decide +kernel
theorem pk2_29_25_16_0_valid : pk2_29_25_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_16_0 W195 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_16_0

section Prof_pk2_29_25_1_0
def pk2_29_25_1_0 : Profile := ⟨HS317, ML631, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_29_25_1_0_seedTab (i : ℕ) : Mass := ML575.getD i (fun _ => 0)
private theorem pk2_29_25_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_1_0.cutWeight 0) i k = pk2_29_25_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_1_0.cutWeight 0) pk2_29_25_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_1_0_seedLimit_eq : pk2_29_25_1_0.seedLimit = (71486883530571 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_1_0.cutWeight 0) pk2_29_25_1_0.history pk2_29_25_1_0_seedTab pk2_29_25_1_0_seedRun]; decide +kernel
private def pk2_29_25_1_0_pointTab (i : ℕ) : Mass := ML576.getD i (fun _ => 0)
private theorem pk2_29_25_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_1_0.cutWeight 2) i k = pk2_29_25_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_1_0.cutWeight 2) pk2_29_25_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_1_0_pointLimit_eq : pk2_29_25_1_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_1_0.cutWeight 2) (fun _ => pk2_29_25_1_0.initialMass) pk2_29_25_1_0_pointTab pk2_29_25_1_0_pointRun]; decide +kernel
theorem pk2_29_25_1_0_valid : pk2_29_25_1_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_1_0 W186 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_1_0

section Prof_pk2_29_25_24_0
def pk2_29_25_24_0 : Profile := ⟨HS318, ML632, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_29_25_24_0_seedTab (i : ℕ) : Mass := ML578.getD i (fun _ => 0)
private theorem pk2_29_25_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_24_0.cutWeight 0) i k = pk2_29_25_24_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_24_0.cutWeight 0) pk2_29_25_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_24_0_seedLimit_eq : pk2_29_25_24_0.seedLimit = (70079826009330 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_24_0.cutWeight 0) pk2_29_25_24_0.history pk2_29_25_24_0_seedTab pk2_29_25_24_0_seedRun]; decide +kernel
private def pk2_29_25_24_0_pointTab (i : ℕ) : Mass := ML579.getD i (fun _ => 0)
private theorem pk2_29_25_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_24_0.cutWeight 2) i k = pk2_29_25_24_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_24_0.cutWeight 2) pk2_29_25_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_24_0_pointLimit_eq : pk2_29_25_24_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_24_0.cutWeight 2) (fun _ => pk2_29_25_24_0.initialMass) pk2_29_25_24_0_pointTab pk2_29_25_24_0_pointRun]; decide +kernel
theorem pk2_29_25_24_0_valid : pk2_29_25_24_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_24_0 W187 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_24_0

section Prof_pk2_29_25_25_0
def pk2_29_25_25_0 : Profile := ⟨HS319, ML633, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_29_25_25_0_seedTab (i : ℕ) : Mass := ML578.getD i (fun _ => 0)
private theorem pk2_29_25_25_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_25_0.cutWeight 0) i k = pk2_29_25_25_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_25_0.cutWeight 0) pk2_29_25_25_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_25_0_seedLimit_eq : pk2_29_25_25_0.seedLimit = (69909712291050 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_25_0.cutWeight 0) pk2_29_25_25_0.history pk2_29_25_25_0_seedTab pk2_29_25_25_0_seedRun]; decide +kernel
private def pk2_29_25_25_0_pointTab (i : ℕ) : Mass := ML579.getD i (fun _ => 0)
private theorem pk2_29_25_25_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_25_0.cutWeight 2) i k = pk2_29_25_25_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_25_0.cutWeight 2) pk2_29_25_25_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_25_0_pointLimit_eq : pk2_29_25_25_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_25_0.cutWeight 2) (fun _ => pk2_29_25_25_0.initialMass) pk2_29_25_25_0_pointTab pk2_29_25_25_0_pointRun]; decide +kernel
theorem pk2_29_25_25_0_valid : pk2_29_25_25_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_25_0 W187 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_25_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_25_0

section Prof_pk2_29_25_8_0
def pk2_29_25_8_0 : Profile := ⟨HS320, ML634, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_29_25_8_0_seedTab (i : ℕ) : Mass := ML581.getD i (fun _ => 0)
private theorem pk2_29_25_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_8_0.cutWeight 0) i k = pk2_29_25_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_8_0.cutWeight 0) pk2_29_25_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_8_0_seedLimit_eq : pk2_29_25_8_0.seedLimit = (70079826009330 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_8_0.cutWeight 0) pk2_29_25_8_0.history pk2_29_25_8_0_seedTab pk2_29_25_8_0_seedRun]; decide +kernel
private def pk2_29_25_8_0_pointTab (i : ℕ) : Mass := ML582.getD i (fun _ => 0)
private theorem pk2_29_25_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_8_0.cutWeight 2) i k = pk2_29_25_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_8_0.cutWeight 2) pk2_29_25_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_8_0_pointLimit_eq : pk2_29_25_8_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_8_0.cutWeight 2) (fun _ => pk2_29_25_8_0.initialMass) pk2_29_25_8_0_pointTab pk2_29_25_8_0_pointRun]; decide +kernel
theorem pk2_29_25_8_0_valid : pk2_29_25_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_8_0 W188 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_8_0

section Prof_pk2_29_28_12_0
def pk2_29_28_12_0 : Profile := ⟨HS321, ML635, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_29_28_12_0_seedTab (i : ℕ) : Mass := ML584.getD i (fun _ => 0)
private theorem pk2_29_28_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_12_0.cutWeight 0) i k = pk2_29_28_12_0_seedTab i k := running_eq_table_fast 25 (pk2_29_28_12_0.cutWeight 0) pk2_29_28_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_28_12_0_seedLimit_eq : pk2_29_28_12_0.seedLimit = (58578891239570 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_12_0.cutWeight 0) pk2_29_28_12_0.history pk2_29_28_12_0_seedTab pk2_29_28_12_0_seedRun]; decide +kernel
private def pk2_29_28_12_0_pointTab (i : ℕ) : Mass := ML585.getD i (fun _ => 0)
private theorem pk2_29_28_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_12_0.cutWeight 2) i k = pk2_29_28_12_0_pointTab i k := running_eq_table_fast 25 (pk2_29_28_12_0.cutWeight 2) pk2_29_28_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_28_12_0_pointLimit_eq : pk2_29_28_12_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_12_0.cutWeight 2) (fun _ => pk2_29_28_12_0.initialMass) pk2_29_28_12_0_pointTab pk2_29_28_12_0_pointRun]; decide +kernel
theorem pk2_29_28_12_0_valid : pk2_29_28_12_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_28_12_0 W97 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_28_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_28_12_0

section Prof_pk2_29_28_4_0
def pk2_29_28_4_0 : Profile := ⟨HS322, ML636, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_29_28_4_0_seedTab (i : ℕ) : Mass := ML637.getD i (fun _ => 0)
private theorem pk2_29_28_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_4_0.cutWeight 0) i k = pk2_29_28_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_28_4_0.cutWeight 0) pk2_29_28_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_28_4_0_seedLimit_eq : pk2_29_28_4_0.seedLimit = (60251482953769 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_4_0.cutWeight 0) pk2_29_28_4_0.history pk2_29_28_4_0_seedTab pk2_29_28_4_0_seedRun]; decide +kernel
private def pk2_29_28_4_0_pointTab (i : ℕ) : Mass := ML638.getD i (fun _ => 0)
private theorem pk2_29_28_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_4_0.cutWeight 2) i k = pk2_29_28_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_28_4_0.cutWeight 2) pk2_29_28_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_28_4_0_pointLimit_eq : pk2_29_28_4_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_4_0.cutWeight 2) (fun _ => pk2_29_28_4_0.initialMass) pk2_29_28_4_0_pointTab pk2_29_28_4_0_pointRun]; decide +kernel
theorem pk2_29_28_4_0_valid : pk2_29_28_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_28_4_0 W102 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_28_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_28_4_0

section Prof_pk2_29_28_8_0
def pk2_29_28_8_0 : Profile := ⟨HS323, ML639, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_29_28_8_0_seedTab (i : ℕ) : Mass := ML640.getD i (fun _ => 0)
private theorem pk2_29_28_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_8_0.cutWeight 0) i k = pk2_29_28_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_28_8_0.cutWeight 0) pk2_29_28_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_28_8_0_seedLimit_eq : pk2_29_28_8_0.seedLimit = (65086099811736 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_8_0.cutWeight 0) pk2_29_28_8_0.history pk2_29_28_8_0_seedTab pk2_29_28_8_0_seedRun]; decide +kernel
private def pk2_29_28_8_0_pointTab (i : ℕ) : Mass := ML641.getD i (fun _ => 0)
private theorem pk2_29_28_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_8_0.cutWeight 2) i k = pk2_29_28_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_28_8_0.cutWeight 2) pk2_29_28_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_28_8_0_pointLimit_eq : pk2_29_28_8_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_8_0.cutWeight 2) (fun _ => pk2_29_28_8_0.initialMass) pk2_29_28_8_0_pointTab pk2_29_28_8_0_pointRun]; decide +kernel
theorem pk2_29_28_8_0_valid : pk2_29_28_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_28_8_0 W196 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_28_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_28_8_0

section Prof_pk2_29_29_0_0
def pk2_29_29_0_0 : Profile := ⟨HS324, ML642, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_29_29_0_0_seedTab (i : ℕ) : Mass := ML643.getD i (fun _ => 0)
private theorem pk2_29_29_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_0_0.cutWeight 0) i k = pk2_29_29_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_0_0.cutWeight 0) pk2_29_29_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_0_0_seedLimit_eq : pk2_29_29_0_0.seedLimit = (66302414391779 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_0_0.cutWeight 0) pk2_29_29_0_0.history pk2_29_29_0_0_seedTab pk2_29_29_0_0_seedRun]; decide +kernel
private def pk2_29_29_0_0_pointTab (i : ℕ) : Mass := ML644.getD i (fun _ => 0)
private theorem pk2_29_29_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_0_0.cutWeight 2) i k = pk2_29_29_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_0_0.cutWeight 2) pk2_29_29_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_0_0_pointLimit_eq : pk2_29_29_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_0_0.cutWeight 2) (fun _ => pk2_29_29_0_0.initialMass) pk2_29_29_0_0_pointTab pk2_29_29_0_0_pointRun]; decide +kernel
theorem pk2_29_29_0_0_valid : pk2_29_29_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_0_0 W197 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_0_0

section Prof_pk2_29_29_12_0
def pk2_29_29_12_0 : Profile := ⟨HS325, ML645, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_29_29_12_0_seedTab (i : ℕ) : Mass := ML584.getD i (fun _ => 0)
private theorem pk2_29_29_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_12_0.cutWeight 0) i k = pk2_29_29_12_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_12_0.cutWeight 0) pk2_29_29_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_12_0_seedLimit_eq : pk2_29_29_12_0.seedLimit = (58151654819234 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_12_0.cutWeight 0) pk2_29_29_12_0.history pk2_29_29_12_0_seedTab pk2_29_29_12_0_seedRun]; decide +kernel
private def pk2_29_29_12_0_pointTab (i : ℕ) : Mass := ML585.getD i (fun _ => 0)
private theorem pk2_29_29_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_12_0.cutWeight 2) i k = pk2_29_29_12_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_12_0.cutWeight 2) pk2_29_29_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_12_0_pointLimit_eq : pk2_29_29_12_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_12_0.cutWeight 2) (fun _ => pk2_29_29_12_0.initialMass) pk2_29_29_12_0_pointTab pk2_29_29_12_0_pointRun]; decide +kernel
theorem pk2_29_29_12_0_valid : pk2_29_29_12_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_12_0 W97 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_12_0

section Prof_pk2_29_29_13_0
def pk2_29_29_13_0 : Profile := ⟨HS326, ML646, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_29_29_13_0_seedTab (i : ℕ) : Mass := ML584.getD i (fun _ => 0)
private theorem pk2_29_29_13_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_13_0.cutWeight 0) i k = pk2_29_29_13_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_13_0.cutWeight 0) pk2_29_29_13_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_13_0_seedLimit_eq : pk2_29_29_13_0.seedLimit = (57981541100954 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_13_0.cutWeight 0) pk2_29_29_13_0.history pk2_29_29_13_0_seedTab pk2_29_29_13_0_seedRun]; decide +kernel
private def pk2_29_29_13_0_pointTab (i : ℕ) : Mass := ML585.getD i (fun _ => 0)
private theorem pk2_29_29_13_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_13_0.cutWeight 2) i k = pk2_29_29_13_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_13_0.cutWeight 2) pk2_29_29_13_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_13_0_pointLimit_eq : pk2_29_29_13_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_13_0.cutWeight 2) (fun _ => pk2_29_29_13_0.initialMass) pk2_29_29_13_0_pointTab pk2_29_29_13_0_pointRun]; decide +kernel
theorem pk2_29_29_13_0_valid : pk2_29_29_13_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_13_0 W97 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_13_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_13_0

section Prof_pk2_29_29_16_0
def pk2_29_29_16_0 : Profile := ⟨HS327, ML647, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_29_29_16_0_seedTab (i : ℕ) : Mass := ML648.getD i (fun _ => 0)
private theorem pk2_29_29_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_16_0.cutWeight 0) i k = pk2_29_29_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_16_0.cutWeight 0) pk2_29_29_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_16_0_seedLimit_eq : pk2_29_29_16_0.seedLimit = (66302414391779 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_16_0.cutWeight 0) pk2_29_29_16_0.history pk2_29_29_16_0_seedTab pk2_29_29_16_0_seedRun]; decide +kernel
private def pk2_29_29_16_0_pointTab (i : ℕ) : Mass := ML649.getD i (fun _ => 0)
private theorem pk2_29_29_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_16_0.cutWeight 2) i k = pk2_29_29_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_16_0.cutWeight 2) pk2_29_29_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_16_0_pointLimit_eq : pk2_29_29_16_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_16_0.cutWeight 2) (fun _ => pk2_29_29_16_0.initialMass) pk2_29_29_16_0_pointTab pk2_29_29_16_0_pointRun]; decide +kernel
theorem pk2_29_29_16_0_valid : pk2_29_29_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_16_0 W198 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_16_0

section Prof_pk2_29_29_17_0
def pk2_29_29_17_0 : Profile := ⟨HS328, ML650, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_29_29_17_0_seedTab (i : ℕ) : Mass := ML648.getD i (fun _ => 0)
private theorem pk2_29_29_17_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_17_0.cutWeight 0) i k = pk2_29_29_17_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_17_0.cutWeight 0) pk2_29_29_17_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_17_0_seedLimit_eq : pk2_29_29_17_0.seedLimit = (66132300673499 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_17_0.cutWeight 0) pk2_29_29_17_0.history pk2_29_29_17_0_seedTab pk2_29_29_17_0_seedRun]; decide +kernel
private def pk2_29_29_17_0_pointTab (i : ℕ) : Mass := ML649.getD i (fun _ => 0)
private theorem pk2_29_29_17_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_17_0.cutWeight 2) i k = pk2_29_29_17_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_17_0.cutWeight 2) pk2_29_29_17_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_17_0_pointLimit_eq : pk2_29_29_17_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_17_0.cutWeight 2) (fun _ => pk2_29_29_17_0.initialMass) pk2_29_29_17_0_pointTab pk2_29_29_17_0_pointRun]; decide +kernel
theorem pk2_29_29_17_0_valid : pk2_29_29_17_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_17_0 W198 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_17_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_17_0

section Prof_pk2_29_29_1_0
def pk2_29_29_1_0 : Profile := ⟨HS329, ML651, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_29_29_1_0_seedTab (i : ℕ) : Mass := ML643.getD i (fun _ => 0)
private theorem pk2_29_29_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_1_0.cutWeight 0) i k = pk2_29_29_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_1_0.cutWeight 0) pk2_29_29_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_1_0_seedLimit_eq : pk2_29_29_1_0.seedLimit = (66132300673499 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_1_0.cutWeight 0) pk2_29_29_1_0.history pk2_29_29_1_0_seedTab pk2_29_29_1_0_seedRun]; decide +kernel
private def pk2_29_29_1_0_pointTab (i : ℕ) : Mass := ML644.getD i (fun _ => 0)
private theorem pk2_29_29_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_1_0.cutWeight 2) i k = pk2_29_29_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_1_0.cutWeight 2) pk2_29_29_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_1_0_pointLimit_eq : pk2_29_29_1_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_1_0.cutWeight 2) (fun _ => pk2_29_29_1_0.initialMass) pk2_29_29_1_0_pointTab pk2_29_29_1_0_pointRun]; decide +kernel
theorem pk2_29_29_1_0_valid : pk2_29_29_1_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_1_0 W197 (by decide +kernel)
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
def pk2_29_29_20_0 : Profile := ⟨HS330, ML652, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_29_29_20_0_seedTab (i : ℕ) : Mass := ML653.getD i (fun _ => 0)
private theorem pk2_29_29_20_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_20_0.cutWeight 0) i k = pk2_29_29_20_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_20_0.cutWeight 0) pk2_29_29_20_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_20_0_seedLimit_eq : pk2_29_29_20_0.seedLimit = (59824246533433 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_20_0.cutWeight 0) pk2_29_29_20_0.history pk2_29_29_20_0_seedTab pk2_29_29_20_0_seedRun]; decide +kernel
private def pk2_29_29_20_0_pointTab (i : ℕ) : Mass := ML654.getD i (fun _ => 0)
private theorem pk2_29_29_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_20_0.cutWeight 2) i k = pk2_29_29_20_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_20_0.cutWeight 2) pk2_29_29_20_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_20_0_pointLimit_eq : pk2_29_29_20_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_20_0.cutWeight 2) (fun _ => pk2_29_29_20_0.initialMass) pk2_29_29_20_0_pointTab pk2_29_29_20_0_pointRun]; decide +kernel
theorem pk2_29_29_20_0_valid : pk2_29_29_20_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_20_0 W99 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_20_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_20_0

section Prof_pk2_29_29_21_0
def pk2_29_29_21_0 : Profile := ⟨HS331, ML655, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_29_29_21_0_seedTab (i : ℕ) : Mass := ML653.getD i (fun _ => 0)
private theorem pk2_29_29_21_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_21_0.cutWeight 0) i k = pk2_29_29_21_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_21_0.cutWeight 0) pk2_29_29_21_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_21_0_seedLimit_eq : pk2_29_29_21_0.seedLimit = (59654132815153 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_21_0.cutWeight 0) pk2_29_29_21_0.history pk2_29_29_21_0_seedTab pk2_29_29_21_0_seedRun]; decide +kernel
private def pk2_29_29_21_0_pointTab (i : ℕ) : Mass := ML654.getD i (fun _ => 0)
private theorem pk2_29_29_21_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_21_0.cutWeight 2) i k = pk2_29_29_21_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_21_0.cutWeight 2) pk2_29_29_21_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_21_0_pointLimit_eq : pk2_29_29_21_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_21_0.cutWeight 2) (fun _ => pk2_29_29_21_0.initialMass) pk2_29_29_21_0_pointTab pk2_29_29_21_0_pointRun]; decide +kernel
theorem pk2_29_29_21_0_valid : pk2_29_29_21_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_21_0 W99 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_21_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_21_0

section Prof_pk2_29_29_24_0
def pk2_29_29_24_0 : Profile := ⟨HS332, ML656, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_29_29_24_0_seedTab (i : ℕ) : Mass := ML587.getD i (fun _ => 0)
private theorem pk2_29_29_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_24_0.cutWeight 0) i k = pk2_29_29_24_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_24_0.cutWeight 0) pk2_29_29_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_24_0_seedLimit_eq : pk2_29_29_24_0.seedLimit = (64658863391400 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_24_0.cutWeight 0) pk2_29_29_24_0.history pk2_29_29_24_0_seedTab pk2_29_29_24_0_seedRun]; decide +kernel
private def pk2_29_29_24_0_pointTab (i : ℕ) : Mass := ML588.getD i (fun _ => 0)
private theorem pk2_29_29_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_24_0.cutWeight 2) i k = pk2_29_29_24_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_24_0.cutWeight 2) pk2_29_29_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_24_0_pointLimit_eq : pk2_29_29_24_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_24_0.cutWeight 2) (fun _ => pk2_29_29_24_0.initialMass) pk2_29_29_24_0_pointTab pk2_29_29_24_0_pointRun]; decide +kernel
theorem pk2_29_29_24_0_valid : pk2_29_29_24_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_24_0 W199 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_24_0

section Prof_pk2_29_29_25_0
def pk2_29_29_25_0 : Profile := ⟨HS333, ML657, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_29_29_25_0_seedTab (i : ℕ) : Mass := ML587.getD i (fun _ => 0)
private theorem pk2_29_29_25_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_25_0.cutWeight 0) i k = pk2_29_29_25_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_25_0.cutWeight 0) pk2_29_29_25_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_25_0_seedLimit_eq : pk2_29_29_25_0.seedLimit = (64488749673120 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_25_0.cutWeight 0) pk2_29_29_25_0.history pk2_29_29_25_0_seedTab pk2_29_29_25_0_seedRun]; decide +kernel
private def pk2_29_29_25_0_pointTab (i : ℕ) : Mass := ML588.getD i (fun _ => 0)
private theorem pk2_29_29_25_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_25_0.cutWeight 2) i k = pk2_29_29_25_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_25_0.cutWeight 2) pk2_29_29_25_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_25_0_pointLimit_eq : pk2_29_29_25_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_25_0.cutWeight 2) (fun _ => pk2_29_29_25_0.initialMass) pk2_29_29_25_0_pointTab pk2_29_29_25_0_pointRun]; decide +kernel
theorem pk2_29_29_25_0_valid : pk2_29_29_25_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_25_0 W199 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_25_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_25_0

section Prof_pk2_29_29_28_0
def pk2_29_29_28_0 : Profile := ⟨HS334, ML658, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_29_29_28_0_seedTab (i : ℕ) : Mass := ML590.getD i (fun _ => 0)
private theorem pk2_29_29_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_28_0.cutWeight 0) i k = pk2_29_29_28_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_28_0.cutWeight 0) pk2_29_29_28_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_28_0_seedLimit_eq : pk2_29_29_28_0.seedLimit = (58151654819234 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_28_0.cutWeight 0) pk2_29_29_28_0.history pk2_29_29_28_0_seedTab pk2_29_29_28_0_seedRun]; decide +kernel
private def pk2_29_29_28_0_pointTab (i : ℕ) : Mass := ML591.getD i (fun _ => 0)
private theorem pk2_29_29_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_28_0.cutWeight 2) i k = pk2_29_29_28_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_28_0.cutWeight 2) pk2_29_29_28_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_28_0_pointLimit_eq : pk2_29_29_28_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_28_0.cutWeight 2) (fun _ => pk2_29_29_28_0.initialMass) pk2_29_29_28_0_pointTab pk2_29_29_28_0_pointRun]; decide +kernel
theorem pk2_29_29_28_0_valid : pk2_29_29_28_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_28_0 W101 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_28_0

section Prof_pk2_29_29_29_0
def pk2_29_29_29_0 : Profile := ⟨HS335, ML659, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_29_29_29_0_seedTab (i : ℕ) : Mass := ML590.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 0) i k = pk2_29_29_29_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_29_0_seedLimit_eq : pk2_29_29_29_0.seedLimit = (57981541100954 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0.history pk2_29_29_29_0_seedTab pk2_29_29_29_0_seedRun]; decide +kernel
private def pk2_29_29_29_0_pointTab (i : ℕ) : Mass := ML591.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 2) i k = pk2_29_29_29_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_29_0.cutWeight 2) pk2_29_29_29_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_29_0_pointLimit_eq : pk2_29_29_29_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0.cutWeight 2) (fun _ => pk2_29_29_29_0.initialMass) pk2_29_29_29_0_pointTab pk2_29_29_29_0_pointRun]; decide +kernel
theorem pk2_29_29_29_0_valid : pk2_29_29_29_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_29_0 W101 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_29_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_29_0

section Prof_pk2_29_29_4_0
def pk2_29_29_4_0 : Profile := ⟨HS336, ML660, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_29_29_4_0_seedTab (i : ℕ) : Mass := ML637.getD i (fun _ => 0)
private theorem pk2_29_29_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_4_0.cutWeight 0) i k = pk2_29_29_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_4_0.cutWeight 0) pk2_29_29_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_4_0_seedLimit_eq : pk2_29_29_4_0.seedLimit = (59824246533433 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_4_0.cutWeight 0) pk2_29_29_4_0.history pk2_29_29_4_0_seedTab pk2_29_29_4_0_seedRun]; decide +kernel
private def pk2_29_29_4_0_pointTab (i : ℕ) : Mass := ML638.getD i (fun _ => 0)
private theorem pk2_29_29_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_4_0.cutWeight 2) i k = pk2_29_29_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_4_0.cutWeight 2) pk2_29_29_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_4_0_pointLimit_eq : pk2_29_29_4_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_4_0.cutWeight 2) (fun _ => pk2_29_29_4_0.initialMass) pk2_29_29_4_0_pointTab pk2_29_29_4_0_pointRun]; decide +kernel
theorem pk2_29_29_4_0_valid : pk2_29_29_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_4_0 W102 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_4_0

section Prof_pk2_29_29_5_0
def pk2_29_29_5_0 : Profile := ⟨HS337, ML661, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_29_29_5_0_seedTab (i : ℕ) : Mass := ML637.getD i (fun _ => 0)
private theorem pk2_29_29_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_5_0.cutWeight 0) i k = pk2_29_29_5_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_5_0.cutWeight 0) pk2_29_29_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_5_0_seedLimit_eq : pk2_29_29_5_0.seedLimit = (59654132815153 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_5_0.cutWeight 0) pk2_29_29_5_0.history pk2_29_29_5_0_seedTab pk2_29_29_5_0_seedRun]; decide +kernel
private def pk2_29_29_5_0_pointTab (i : ℕ) : Mass := ML638.getD i (fun _ => 0)
private theorem pk2_29_29_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_5_0.cutWeight 2) i k = pk2_29_29_5_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_5_0.cutWeight 2) pk2_29_29_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_5_0_pointLimit_eq : pk2_29_29_5_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_5_0.cutWeight 2) (fun _ => pk2_29_29_5_0.initialMass) pk2_29_29_5_0_pointTab pk2_29_29_5_0_pointRun]; decide +kernel
theorem pk2_29_29_5_0_valid : pk2_29_29_5_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_5_0 W102 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_5_0

section Prof_pk2_29_29_8_0
def pk2_29_29_8_0 : Profile := ⟨HS338, ML662, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_29_29_8_0_seedTab (i : ℕ) : Mass := ML640.getD i (fun _ => 0)
private theorem pk2_29_29_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_8_0.cutWeight 0) i k = pk2_29_29_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_8_0.cutWeight 0) pk2_29_29_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_8_0_seedLimit_eq : pk2_29_29_8_0.seedLimit = (64658863391400 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_8_0.cutWeight 0) pk2_29_29_8_0.history pk2_29_29_8_0_seedTab pk2_29_29_8_0_seedRun]; decide +kernel
private def pk2_29_29_8_0_pointTab (i : ℕ) : Mass := ML641.getD i (fun _ => 0)
private theorem pk2_29_29_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_8_0.cutWeight 2) i k = pk2_29_29_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_8_0.cutWeight 2) pk2_29_29_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_8_0_pointLimit_eq : pk2_29_29_8_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_8_0.cutWeight 2) (fun _ => pk2_29_29_8_0.initialMass) pk2_29_29_8_0_pointTab pk2_29_29_8_0_pointRun]; decide +kernel
theorem pk2_29_29_8_0_valid : pk2_29_29_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_8_0 W196 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_8_0

section Prof_pk2_29_29_9_0
def pk2_29_29_9_0 : Profile := ⟨HS339, ML663, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_29_29_9_0_seedTab (i : ℕ) : Mass := ML640.getD i (fun _ => 0)
private theorem pk2_29_29_9_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_9_0.cutWeight 0) i k = pk2_29_29_9_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_9_0.cutWeight 0) pk2_29_29_9_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_9_0_seedLimit_eq : pk2_29_29_9_0.seedLimit = (64488749673120 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_9_0.cutWeight 0) pk2_29_29_9_0.history pk2_29_29_9_0_seedTab pk2_29_29_9_0_seedRun]; decide +kernel
private def pk2_29_29_9_0_pointTab (i : ℕ) : Mass := ML641.getD i (fun _ => 0)
private theorem pk2_29_29_9_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_9_0.cutWeight 2) i k = pk2_29_29_9_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_9_0.cutWeight 2) pk2_29_29_9_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_9_0_pointLimit_eq : pk2_29_29_9_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_9_0.cutWeight 2) (fun _ => pk2_29_29_9_0.initialMass) pk2_29_29_9_0_pointTab pk2_29_29_9_0_pointRun]; decide +kernel
theorem pk2_29_29_9_0_valid : pk2_29_29_9_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_9_0 W196 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_9_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_9_0

section Prof_pk2_29_4_0_0
def pk2_29_4_0_0 : Profile := ⟨HS340, ML664, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_29_4_0_0_seedTab (i : ℕ) : Mass := ML665.getD i (fun _ => 0)
private theorem pk2_29_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_0_0.cutWeight 0) i k = pk2_29_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_4_0_0.cutWeight 0) pk2_29_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_4_0_0_seedLimit_eq : pk2_29_4_0_0.seedLimit = (67851911208915 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_0_0.cutWeight 0) pk2_29_4_0_0.history pk2_29_4_0_0_seedTab pk2_29_4_0_0_seedRun]; decide +kernel
private def pk2_29_4_0_0_pointTab (i : ℕ) : Mass := ML666.getD i (fun _ => 0)
private theorem pk2_29_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_0_0.cutWeight 2) i k = pk2_29_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_4_0_0.cutWeight 2) pk2_29_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_4_0_0_pointLimit_eq : pk2_29_4_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_0_0.cutWeight 2) (fun _ => pk2_29_4_0_0.initialMass) pk2_29_4_0_0_pointTab pk2_29_4_0_0_pointRun]; decide +kernel
theorem pk2_29_4_0_0_valid : pk2_29_4_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_4_0_0 W200 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_4_0_0

section Prof_pk2_29_4_4_0
def pk2_29_4_4_0 : Profile := ⟨HS341, ML667, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_29_4_4_0_seedTab (i : ℕ) : Mass := ML668.getD i (fun _ => 0)
private theorem pk2_29_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_4_0.cutWeight 0) i k = pk2_29_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_4_4_0.cutWeight 0) pk2_29_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_4_4_0_seedLimit_eq : pk2_29_4_4_0.seedLimit = (61373743350569 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_4_0.cutWeight 0) pk2_29_4_4_0.history pk2_29_4_4_0_seedTab pk2_29_4_4_0_seedRun]; decide +kernel
private def pk2_29_4_4_0_pointTab (i : ℕ) : Mass := ML669.getD i (fun _ => 0)
private theorem pk2_29_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_4_0.cutWeight 2) i k = pk2_29_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_4_4_0.cutWeight 2) pk2_29_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_4_4_0_pointLimit_eq : pk2_29_4_4_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_4_0.cutWeight 2) (fun _ => pk2_29_4_4_0.initialMass) pk2_29_4_4_0_pointTab pk2_29_4_4_0_pointRun]; decide +kernel
theorem pk2_29_4_4_0_valid : pk2_29_4_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_4_4_0 W201 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_4_4_0

section Prof_pk2_29_5_0_0
def pk2_29_5_0_0 : Profile := ⟨HS342, ML670, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_29_5_0_0_seedTab (i : ℕ) : Mass := ML665.getD i (fun _ => 0)
private theorem pk2_29_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_0_0.cutWeight 0) i k = pk2_29_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_5_0_0.cutWeight 0) pk2_29_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_5_0_0_seedLimit_eq : pk2_29_5_0_0.seedLimit = (67424674788579 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_0_0.cutWeight 0) pk2_29_5_0_0.history pk2_29_5_0_0_seedTab pk2_29_5_0_0_seedRun]; decide +kernel
private def pk2_29_5_0_0_pointTab (i : ℕ) : Mass := ML666.getD i (fun _ => 0)
private theorem pk2_29_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_0_0.cutWeight 2) i k = pk2_29_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_5_0_0.cutWeight 2) pk2_29_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_5_0_0_pointLimit_eq : pk2_29_5_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_0_0.cutWeight 2) (fun _ => pk2_29_5_0_0.initialMass) pk2_29_5_0_0_pointTab pk2_29_5_0_0_pointRun]; decide +kernel
theorem pk2_29_5_0_0_valid : pk2_29_5_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_5_0_0 W200 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_5_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_5_0_0

section Prof_pk2_29_5_4_0
def pk2_29_5_4_0 : Profile := ⟨HS343, ML671, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_29_5_4_0_seedTab (i : ℕ) : Mass := ML668.getD i (fun _ => 0)
private theorem pk2_29_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_4_0.cutWeight 0) i k = pk2_29_5_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_5_4_0.cutWeight 0) pk2_29_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_5_4_0_seedLimit_eq : pk2_29_5_4_0.seedLimit = (60946506930233 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_4_0.cutWeight 0) pk2_29_5_4_0.history pk2_29_5_4_0_seedTab pk2_29_5_4_0_seedRun]; decide +kernel
private def pk2_29_5_4_0_pointTab (i : ℕ) : Mass := ML669.getD i (fun _ => 0)
private theorem pk2_29_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_4_0.cutWeight 2) i k = pk2_29_5_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_5_4_0.cutWeight 2) pk2_29_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_5_4_0_pointLimit_eq : pk2_29_5_4_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_4_0.cutWeight 2) (fun _ => pk2_29_5_4_0.initialMass) pk2_29_5_4_0_pointTab pk2_29_5_4_0_pointRun]; decide +kernel
theorem pk2_29_5_4_0_valid : pk2_29_5_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_5_4_0 W201 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_5_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_5_4_0

section Prof_pk2_29_8_0_0
def pk2_29_8_0_0 : Profile := ⟨HS344, ML672, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_29_8_0_0_seedTab (i : ℕ) : Mass := ML593.getD i (fun _ => 0)
private theorem pk2_29_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_0_0.cutWeight 0) i k = pk2_29_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_8_0_0.cutWeight 0) pk2_29_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_8_0_0_seedLimit_eq : pk2_29_8_0_0.seedLimit = (72137337807659 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_0_0.cutWeight 0) pk2_29_8_0_0.history pk2_29_8_0_0_seedTab pk2_29_8_0_0_seedRun]; decide +kernel
private def pk2_29_8_0_0_pointTab (i : ℕ) : Mass := ML594.getD i (fun _ => 0)
private theorem pk2_29_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_0_0.cutWeight 2) i k = pk2_29_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_8_0_0.cutWeight 2) pk2_29_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_8_0_0_pointLimit_eq : pk2_29_8_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_0_0.cutWeight 2) (fun _ => pk2_29_8_0_0.initialMass) pk2_29_8_0_0_pointTab pk2_29_8_0_0_pointRun]; decide +kernel
theorem pk2_29_8_0_0_valid : pk2_29_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_8_0_0 W190 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_8_0_0

section Prof_pk2_29_8_8_0
def pk2_29_8_8_0 : Profile := ⟨HS345, ML673, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_29_8_8_0_seedTab (i : ℕ) : Mass := ML596.getD i (fun _ => 0)
private theorem pk2_29_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_8_0.cutWeight 0) i k = pk2_29_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_8_8_0.cutWeight 0) pk2_29_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_8_8_0_seedLimit_eq : pk2_29_8_8_0.seedLimit = (70560166568138 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_8_0.cutWeight 0) pk2_29_8_8_0.history pk2_29_8_8_0_seedTab pk2_29_8_8_0_seedRun]; decide +kernel
private def pk2_29_8_8_0_pointTab (i : ℕ) : Mass := ML597.getD i (fun _ => 0)
private theorem pk2_29_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_8_0.cutWeight 2) i k = pk2_29_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_8_8_0.cutWeight 2) pk2_29_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_8_8_0_pointLimit_eq : pk2_29_8_8_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_8_0.cutWeight 2) (fun _ => pk2_29_8_8_0.initialMass) pk2_29_8_8_0_pointTab pk2_29_8_8_0_pointRun]; decide +kernel
theorem pk2_29_8_8_0_valid : pk2_29_8_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_8_8_0 W191 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_8_8_0

section Prof_pk2_29_9_0_0
def pk2_29_9_0_0 : Profile := ⟨HS346, ML674, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_29_9_0_0_seedTab (i : ℕ) : Mass := ML593.getD i (fun _ => 0)
private theorem pk2_29_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_0_0.cutWeight 0) i k = pk2_29_9_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_9_0_0.cutWeight 0) pk2_29_9_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_9_0_0_seedLimit_eq : pk2_29_9_0_0.seedLimit = (71710101387323 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_0_0.cutWeight 0) pk2_29_9_0_0.history pk2_29_9_0_0_seedTab pk2_29_9_0_0_seedRun]; decide +kernel
private def pk2_29_9_0_0_pointTab (i : ℕ) : Mass := ML594.getD i (fun _ => 0)
private theorem pk2_29_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_0_0.cutWeight 2) i k = pk2_29_9_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_9_0_0.cutWeight 2) pk2_29_9_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_9_0_0_pointLimit_eq : pk2_29_9_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_0_0.cutWeight 2) (fun _ => pk2_29_9_0_0.initialMass) pk2_29_9_0_0_pointTab pk2_29_9_0_0_pointRun]; decide +kernel
theorem pk2_29_9_0_0_valid : pk2_29_9_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_9_0_0 W190 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_9_0_0

section Prof_pk2_29_9_1_0
def pk2_29_9_1_0 : Profile := ⟨HS347, ML675, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_29_9_1_0_seedTab (i : ℕ) : Mass := ML593.getD i (fun _ => 0)
private theorem pk2_29_9_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_1_0.cutWeight 0) i k = pk2_29_9_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_9_1_0.cutWeight 0) pk2_29_9_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_9_1_0_seedLimit_eq : pk2_29_9_1_0.seedLimit = (71539987669043 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_1_0.cutWeight 0) pk2_29_9_1_0.history pk2_29_9_1_0_seedTab pk2_29_9_1_0_seedRun]; decide +kernel
private def pk2_29_9_1_0_pointTab (i : ℕ) : Mass := ML594.getD i (fun _ => 0)
private theorem pk2_29_9_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_1_0.cutWeight 2) i k = pk2_29_9_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_9_1_0.cutWeight 2) pk2_29_9_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_9_1_0_pointLimit_eq : pk2_29_9_1_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_1_0.cutWeight 2) (fun _ => pk2_29_9_1_0.initialMass) pk2_29_9_1_0_pointTab pk2_29_9_1_0_pointRun]; decide +kernel
theorem pk2_29_9_1_0_valid : pk2_29_9_1_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_9_1_0 W190 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_9_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_9_1_0

section Prof_pk2_29_9_8_0
def pk2_29_9_8_0 : Profile := ⟨HS348, ML676, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_29_9_8_0_seedTab (i : ℕ) : Mass := ML596.getD i (fun _ => 0)
private theorem pk2_29_9_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_8_0.cutWeight 0) i k = pk2_29_9_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_9_8_0.cutWeight 0) pk2_29_9_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_9_8_0_seedLimit_eq : pk2_29_9_8_0.seedLimit = (70132930147802 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_8_0.cutWeight 0) pk2_29_9_8_0.history pk2_29_9_8_0_seedTab pk2_29_9_8_0_seedRun]; decide +kernel
private def pk2_29_9_8_0_pointTab (i : ℕ) : Mass := ML597.getD i (fun _ => 0)
private theorem pk2_29_9_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_8_0.cutWeight 2) i k = pk2_29_9_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_9_8_0.cutWeight 2) pk2_29_9_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_9_8_0_pointLimit_eq : pk2_29_9_8_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_8_0.cutWeight 2) (fun _ => pk2_29_9_8_0.initialMass) pk2_29_9_8_0_pointTab pk2_29_9_8_0_pointRun]; decide +kernel
theorem pk2_29_9_8_0_valid : pk2_29_9_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_9_8_0 W191 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_9_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_9_8_0

section Prof_pk2_4_0_0_0
def pk2_4_0_0_0 : Profile := ⟨HS349, ML677, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_4_0_0_0_seedTab (i : ℕ) : Mass := ML678.getD i (fun _ => 0)
private theorem pk2_4_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_0_0_0.cutWeight 0) i k = pk2_4_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_4_0_0_0.cutWeight 0) pk2_4_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_4_0_0_0_seedLimit_eq : pk2_4_0_0_0.seedLimit = (75260182618632 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_4_0_0_0.cutWeight 0) pk2_4_0_0_0.history pk2_4_0_0_0_seedTab pk2_4_0_0_0_seedRun]; decide +kernel
private def pk2_4_0_0_0_pointTab (i : ℕ) : Mass := ML679.getD i (fun _ => 0)
private theorem pk2_4_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_0_0_0.cutWeight 2) i k = pk2_4_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_4_0_0_0.cutWeight 2) pk2_4_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_4_0_0_0_pointLimit_eq : pk2_4_0_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_4_0_0_0.cutWeight 2) (fun _ => pk2_4_0_0_0.initialMass) pk2_4_0_0_0_pointTab pk2_4_0_0_0_pointRun]; decide +kernel
theorem pk2_4_0_0_0_valid : pk2_4_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_4_0_0_0 W202 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_4_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_4_0_0_0

section Prof_pk2_4_4_0_0
def pk2_4_4_0_0 : Profile := ⟨HS350, ML680, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_4_4_0_0_seedTab (i : ℕ) : Mass := ML681.getD i (fun _ => 0)
private theorem pk2_4_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_4_0_0.cutWeight 0) i k = pk2_4_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_4_4_0_0.cutWeight 0) pk2_4_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_4_4_0_0_seedLimit_eq : pk2_4_4_0_0.seedLimit = (69905599761560 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_4_4_0_0.cutWeight 0) pk2_4_4_0_0.history pk2_4_4_0_0_seedTab pk2_4_4_0_0_seedRun]; decide +kernel
private def pk2_4_4_0_0_pointTab (i : ℕ) : Mass := ML682.getD i (fun _ => 0)
private theorem pk2_4_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_4_0_0.cutWeight 2) i k = pk2_4_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_4_4_0_0.cutWeight 2) pk2_4_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_4_4_0_0_pointLimit_eq : pk2_4_4_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_4_4_0_0.cutWeight 2) (fun _ => pk2_4_4_0_0.initialMass) pk2_4_4_0_0_pointTab pk2_4_4_0_0_pointRun]; decide +kernel
theorem pk2_4_4_0_0_valid : pk2_4_4_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_4_4_0_0 W203 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_4_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_4_4_0_0

section Prof_pk2_5_0_0_0
def pk2_5_0_0_0 : Profile := ⟨HS351, ML683, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_5_0_0_0_seedTab (i : ℕ) : Mass := ML678.getD i (fun _ => 0)
private theorem pk2_5_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_0_0_0.cutWeight 0) i k = pk2_5_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_5_0_0_0.cutWeight 0) pk2_5_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_5_0_0_0_seedLimit_eq : pk2_5_0_0_0.seedLimit = (74766573960672 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_5_0_0_0.cutWeight 0) pk2_5_0_0_0.history pk2_5_0_0_0_seedTab pk2_5_0_0_0_seedRun]; decide +kernel
private def pk2_5_0_0_0_pointTab (i : ℕ) : Mass := ML679.getD i (fun _ => 0)
private theorem pk2_5_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_0_0_0.cutWeight 2) i k = pk2_5_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_5_0_0_0.cutWeight 2) pk2_5_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_5_0_0_0_pointLimit_eq : pk2_5_0_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_5_0_0_0.cutWeight 2) (fun _ => pk2_5_0_0_0.initialMass) pk2_5_0_0_0_pointTab pk2_5_0_0_0_pointRun]; decide +kernel
theorem pk2_5_0_0_0_valid : pk2_5_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_5_0_0_0 W202 (by decide +kernel)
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
![1837642941656,426445983044,0,371367391],
![6100235842148,0,76038346880,1106027315],
![0,0,0,159019405],
![42432093660913,641655874324,53074464400,0],
![17337171977006,216013199201,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1676369425043,114076184153,19814944096,513442927]
  | some i => match i.val with
    | 1 => ![440467522996,117018697117,19844951584,406651362]
    | 3 => ![440467522996,117018697117,19844951584,406651362]
    | 4 => ![440467522996,117018697117,19844951584,406651362]
    | 5 => ![1873480893743,114076184153,19814944096,456117151]
    | 7 => ![1889593583943,114076184153,19814944096,451602855]
    | 9 => ![1726134147417,114076184153,21023479146,497796253]
    | 10 => ![2050184499803,116196620658,20516102596,424811502]
    | 12 => ![1986492947417,115356301959,23134681994,429083471]
    | 13 => ![2036922567263,114076184153,19814944096,450094490]
    | 15 => ![1967954823823,115005595246,19814944096,450094490]
    | 16 => ![2274467747417,119981905739,22760131418,371174179]
    | 17 => ![2124119467483,117267490306,21255952996,399750941]
    | 18 => ![2448001424563,123497054623,28570161018,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2863339,100334165,3946792,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199362, 123599381, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,116696752892,19843875872,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199363, 123599381, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,116696752892,19843875872,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 127199362, 123599381, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨53888,113974958739,12086937594,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 127199362, 123599381, 161643121, 175429710],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 2514971, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5161538, 3067106, 3167899, 2377056, 2170225]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 127199362, 123599381, 161691791, 175429710],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 2501881, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5144180, 3067106, 3167899, 2376246, 2170225]⟩,
⟨53272,113974958739,13144901788,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 127199362, 125024915, 161198045, 176758492],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 2638775, 3749341, 1842234, 1842234, 1842234, 1842234, 3749341, 3749341, 3749341, 3749341, 5320267, 3067106, 3127987, 2384468, 2154176]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619601, 138619601, 138619601, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 161981780, 106025487, 199155982, 199155982, 199155982, 199155982, 106025487, 106025487, 106025487, 106025487, 80326816, 128050282, 124426218, 162176872, 176208775],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2371417, 3721878, 1883666, 1883666, 1883666, 1883666, 3721878, 3721878, 3721878, 3721878, 4971183, 3043281, 3144749, 2368168, 2160816]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115445983, 216851237, 216851237, 216851237, 216851237, 115445983, 115445983, 115445983, 115445983, 79334919, 129001832, 127514541, 161984485, 177409389],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2423160, 3396181, 1723467, 1723467, 1723467, 1723467, 3396181, 3396181, 3396181, 3396181, 5039795, 3016639, 3058281, 2371372, 2146315]⟩,
⟨46746,114027927428,7948159370,0,61995776,0,61995776,[128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 161334797, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 80120283, 127199362, 123599381, 162136813, 175429710],[3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 2382191, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 4985470, 3067106, 3167899, 2368835, 2170225]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 127199362, 123599381, 161928489, 175429710],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2438220, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5059765, 3067106, 3167899, 2372304, 2170225]⟩,
⟨48940,119966944847,9248530741,0,61995776,0,61995776,[153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 172923486, 114098680, 214320492, 214320492, 214320492, 214320492, 114098680, 114098680, 114098680, 114098680, 83819669, 130774005, 127072854, 162854341, 178129326],[2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2200495, 3441180, 1744307, 1744307, 1744307, 1744307, 3441180, 3441180, 3441180, 3441180, 4762702, 2976927, 3070648, 2356886, 2137620]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 165588722, 108686821, 204154974, 204154974, 204154974, 204154974, 108686821, 108686821, 108686821, 108686821, 81478237, 128948160, 125298683, 162400200, 177030831],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2311351, 3629346, 1828018, 1828018, 1828018, 1828018, 3629346, 3629346, 3629346, 3629346, 4901956, 3018142, 3120322, 2364449, 2150887]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134998067, 251394156, 251394156, 202924354, 202924354, 134998067, 134998067, 134998067, 134998067, 86522185, 135816729, 133924304, 163378518, 178563160],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2098246, 2884169, 1441261, 1441261, 1838152, 1838152, 2884169, 2884169, 2884169, 2884169, 4601973, 2866191, 2907748, 2348157, 2132380]⟩,
⟨45067,113974958739,10048144943,0,61995776,0,61995776,[113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 143745129, 103503336, 194418429, 170456466, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74505242, 127199362, 123599381, 161047726, 175429710],[3467393, 3467393, 3467393, 3467393, 3467393, 3467393, 3467393, 3467393, 3467393, 3467393, 2692087, 3812824, 1940884, 2230291, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5376550, 3067106, 3167899, 2386971, 2170225]⟩]
private theorem success : checkAll pk2_29_1_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_1_1_0 lg mn ≤ 116714028558977334 := by decide +kernel
theorem cert : Cert pk2_29_1_1_0 ![5000000000000,1490000000000,0,0] 116714028558977334 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_1_1_0 116714028558977334 ≤ 119060469004638311 := by decide +kernel
end pk2_29_1_1_0_v

namespace pk2_29_21_0_0_v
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
![1497439715917,99923802902,3274801440,0],
![0,0,5602854605,574663408],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1901900098776,389614782151,0,1520586057],
![4478572147332,0,73818943780,0],
![0,0,0,159019405],
![42317568607083,690458521803,28012905612,0],
![16790647291951,203458595319,23209558299,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394321934872,103802972819,18831971464,512814471]
  | some i => match i.val with
    | 1 => ![440467429085,121053098501,18861978427,406673145]
    | 3 => ![415725206354,121053098501,18861978427,431240375]
    | 4 => ![415725206354,121053098501,18861978427,431240375]
    | 5 => ![1429347420752,104137327143,18831971464,499246719]
    | 7 => ![1448792229852,104181321455,18831971464,498311063]
    | 9 => ![1329850979412,104140303166,18831971464,539799755]
    | 10 => ![1564293104772,106275429295,18831971464,462188682]
    | 12 => ![1446249338941,104479438187,20935874307,493549903]
    | 13 => ![1850476597532,103927946329,18831971464,503765455]
    | 15 => ![1485476988452,105026666597,18831971464,480328027]
    | 16 => ![1651501261032,108043241379,19881815164,429016279]
    | 17 => ![1604608267332,107017083970,19317300064,442352848]
    | 18 => ![1736394938941,109973847663,24991983811,406574003]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 118315194, 89557786, 187224499, 187224499, 187224499, 187224499, 89557786, 89557786, 89557786, 89557786, 67388104, 123213798, 119726616, 154422962, 169722927],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 3315848, 4444661, 2027771, 2027771, 2027771, 2027771, 4444661, 4444661, 4444661, 4444661, 5970682, 3178695, 3276330, 2497291, 2242506]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 123213798, 119726616, 154348225, 169722927],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 3349644, 4490808, 2027771, 2027771, 2027771, 2027771, 4490808, 4490808, 4490808, 4490808, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002778, 123213798, 119726616, 154348225, 169722927],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 3349644, 4490808, 2027771, 2027771, 2027771, 2027771, 4490808, 4490808, 4490808, 4490808, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨53888,104120602478,14272972297,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 142784005, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75199132, 123213798, 119726616, 155937980, 169722927],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3677275, 3373284, 3373284, 2713193, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5325878, 3178695, 3276330, 2472062, 2242506]⟩,
⟨49888,104164620824,12130393371,0,61995776,0,61995776,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 143732625, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75501954, 123213798, 119726616, 155996715, 169722927],[3366962, 3366962, 3366962, 3366962, 3366962, 3366962, 3366962, 3626518, 3329001, 3329001, 2692362, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5304931, 3178695, 3276330, 2471084, 2242506]⟩,
⟨53272,103809270410,15287960098,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 137930049, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 73649633, 123213798, 119726616, 155637441, 169722927],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 2819784, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5444660, 3178695, 3276330, 2477067, 2242506]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 149367373, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 77300700, 123213798, 119726616, 156345597, 169722927],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3340369, 3065958, 3065958, 2581480, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5180507, 3178695, 3276330, 2465274, 2242506]⟩,
⟨51784,104388589030,12594097761,0,61995776,0,61995776,[117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 108577229, 117638579, 117638579, 143608567, 107242667, 201442306, 201442306, 201442306, 201442306, 107242667, 107242667, 107242667, 107242667, 75462352, 123887122, 122208025, 155989033, 171080942],[3334792, 3334792, 3334792, 3334792, 3334792, 3334792, 3334792, 3633156, 3334792, 3334792, 2695086, 3679558, 1856052, 1856052, 1856052, 1856052, 3679558, 3679558, 3679558, 3679558, 5307670, 3159843, 3206855, 2471212, 2222748]⟩,
⟨46746,103908040080,10129908286,0,61995776,0,61995776,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240337, 127240337, 149367373, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 81757553, 123213798, 119726616, 157210043, 169722927],[3403816, 3403816, 3403816, 3403816, 3403816, 3403816, 3403816, 3704691, 3065958, 3065958, 2581480, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 4885344, 3178695, 3276330, 2450879, 2242506]⟩,
⟨49416,105010563687,11774075901,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 145522308, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 76073263, 123213798, 119726616, 156107525, 169722927],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3530760, 3245455, 3245455, 2653061, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5265412, 3178695, 3276330, 2469238, 2242506]⟩,
⟨48940,108028863112,11731783261,0,61995776,0,61995776,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 153621836, 103449891, 194318038, 194318038, 194318038, 194318038, 103449891, 103449891, 103449891, 103449891, 78658826, 124487881, 120964639, 156609018, 170889420],[2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 3157060, 2898754, 2898754, 2510632, 3815084, 1942097, 1942097, 1942097, 1942097, 3815084, 3815084, 3815084, 3815084, 5086562, 3143023, 3241668, 2460887, 2225062]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 120466049, 130519585, 130519585, 151334154, 101419261, 190503747, 190503747, 190503747, 190503747, 101419261, 101419261, 101419261, 101419261, 77928543, 123802790, 120298937, 156467373, 170262181],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3255628, 2982514, 2982514, 2548728, 3900923, 1988165, 1988165, 1988165, 1988165, 3900923, 3900923, 3900923, 3900923, 5137078, 3162204, 3260306, 2463246, 2233526]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 157763386, 119417795, 228848452, 228848452, 228848452, 228848452, 119417795, 119417795, 119417795, 119417795, 79980907, 129289351, 126991173, 156865447, 171806306],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 2441664, 3284977, 1624672, 1624672, 1624672, 1624672, 3284977, 3284977, 3284977, 3284977, 4995111, 3009529, 3072935, 2456617, 2213988]⟩,
⟨51867,103711580830,16957365854,0,61995776,0,61995776,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 141075285, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 74653668, 123213798, 119726616, 155832182, 169722927],[3464958, 3464958, 3464958, 3464958, 3464958, 3464958, 3464958, 3794498, 3464958, 3464958, 2750716, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5364735, 3178695, 3276330, 2473824, 2242506]⟩]
private theorem success : checkAll pk2_29_21_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_21_0_0 lg mn ≤ 108856476310025350 := by decide +kernel
theorem cert : Cert pk2_29_21_0_0 ![5000000000000,1490000000000,0,0] 108856476310025350 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_21_0_0 108856476310025350 ≤ 111231517764702797 := by decide +kernel
end pk2_29_21_0_0_v

namespace pk2_29_21_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165988811484,0,0,511247368],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,192271513],
![112502033677,15408121839,0,0],
![0,0,0,0],
![0,0,0,0],
![1605823504520,99853419587,7825247461,0],
![0,0,0,538652233],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1977601047257,221525019417,76627026784,1542296051],
![4478572147332,165409182164,0,0],
![42317568607083,0,0,0],
![0,691052494075,27218598520,0],
![16790647291951,202864623047,24003865390,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036033856611,93978531863,17076297045,526484195]
  | some i => match i.val with
    | 1 => ![440467756696,128832512484,17106304006,408005147]
    | 3 => ![440467756696,128832512484,17106304006,408005147]
    | 4 => ![440467756696,128832512484,17106304006,408005147]
    | 5 => ![972853704091,94180222218,17076297045,561241107]
    | 7 => ![1042478601631,95715843941,18500882581,522938855]
    | 9 => ![917749098151,95243934484,17100539285,598022363]
    | 10 => ![1064830779651,99418893596,18889187285,510642423]
    | 12 => ![849604568180,97668908057,20530231999,648316611]
    | 13 => ![1234759573871,93978531863,17076297045,505111891]
    | 15 => ![995484965691,94008555938,17076297045,548791199]
    | 16 => ![966371880351,94229410778,17076297045,565501879]
    | 17 => ![1076556593791,93978531863,17101068729,505111891]
    | 18 => ![1025091768180,93978531863,21043112575,532503651]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002778, 123213798, 119726616, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 3464950, 4642031, 2267018, 2267018, 2267018, 2267018, 4642031, 4642031, 4642031, 4642031, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,128831732481,17105228294,135946601,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 123213798, 119726616, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 3464950, 4642031, 2267018, 2267018, 2267018, 2267018, 4642031, 4642031, 4642031, 4642031, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,128831732481,17105228294,135946601,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 123213798, 119726616, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 3464950, 4642031, 2267018, 2267018, 2267018, 2267018, 4642031, 4642031, 4642031, 4642031, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨53888,93887139874,16543105809,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 131289819, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72708836, 123213798, 119726616, 155454965, 169722927],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3398094, 3398094, 2965600, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5519550, 3178695, 3276330, 2480105, 2242506]⟩,
⟨49888,95625867753,13980298324,0,61995776,0,61995776,[111447301, 111447301, 111447301, 111447301, 111447301, 111447301, 111447301, 86710217, 123474458, 123474458, 134686486, 94698049, 177878768, 177878768, 177878768, 177878768, 94698049, 94698049, 94698049, 94698049, 73793133, 124943064, 121406940, 155665274, 170812982],[3533366, 3533366, 3533366, 3533366, 3533366, 3533366, 3533366, 4590790, 3171397, 3171397, 2891011, 4185042, 2140646, 2140646, 2140646, 2140646, 4185042, 4185042, 4185042, 4185042, 5433236, 3130278, 3229284, 2476603, 2225985]⟩,
⟨53272,95216122534,17099506583,0,61995776,0,61995776,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 128601524, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 71850668, 123213798, 119726616, 155288516, 169722927],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 3027847, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5587863, 3178695, 3276330, 2482877, 2242506]⟩,
⟨58946,99418113593,18888140929,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 135776939, 95997898, 180320376, 180320376, 180320376, 180320376, 95997898, 95997898, 95997898, 95997898, 74141231, 125381605, 121833069, 155732791, 170868862],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 2867065, 4130095, 2111157, 2111157, 2111157, 2111157, 4130095, 4130095, 4130095, 4130095, 5405527, 3118000, 3217353, 2475479, 2225310]⟩,
⟨51784,97522022397,14126175052,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 125277070, 94827526, 191590608, 191590608, 191590608, 191590608, 94827526, 94827526, 94827526, 94827526, 70789423, 126625636, 123800044, 155082678, 170330797],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 3120927, 4179569, 1975038, 1975038, 1975038, 1975038, 4179569, 4179569, 4179569, 4179569, 5672341, 3083169, 3162281, 2486305, 2232383]⟩,
⟨46746,93887139874,12290316541,0,61995776,0,61995776,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 144066968, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 76787606, 123213798, 119726616, 156246078, 169722927],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3912485, 3398094, 3398094, 2685020, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5215999, 3178695, 3276330, 2466931, 2242506]⟩,
⟨49416,93887139874,14170051382,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 132393890, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 73061282, 123213798, 119726616, 155523325, 169722927],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 4800617, 3398094, 3398094, 2941355, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5491494, 3178695, 3276330, 2478967, 2242506]⟩,
⟨48940,93898177097,14671121628,0,61995776,0,61995776,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 130973597, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72607890, 123213798, 119726616, 155435386, 169722927],[3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 4930607, 3399200, 3399200, 2972544, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5527586, 3178695, 3276330, 2480431, 2242506]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 136348997, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74323846, 123213798, 119726616, 155768210, 169722927],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3398094, 3398094, 2854503, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5390990, 3178695, 3276330, 2474889, 2242506]⟩,
⟨50132,93887139874,14361042953,0,61995776,0,61995776,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 133838269, 101307860, 195056021, 195056021, 195056021, 195056021, 101307860, 101307860, 101307860, 101307860, 73522362, 123213798, 124404856, 155612755, 170769515],[3597993, 3597993, 3597993, 3597993, 3597993, 3597993, 3597993, 4668422, 3223439, 3223439, 2909637, 3905632, 1933184, 1933184, 1933184, 1933184, 3905632, 3905632, 3905632, 3905632, 5454791, 3178695, 3145347, 2477478, 2226510]⟩,
⟨45067,93887139874,13881537132,0,61995776,0,61995776,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 134372083, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 73692768, 123213798, 119726616, 155645807, 169722927],[3557321, 3557321, 3557321, 3557321, 3557321, 3557321, 3557321, 4619566, 3398094, 3398094, 2897915, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5441226, 3178695, 3276330, 2476927, 2242506]⟩]
private theorem success : checkAll pk2_29_21_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_21_5_0 lg mn ≤ 102220082202565798 := by decide +kernel
theorem cert : Cert pk2_29_21_5_0 ![5000000000000,1490000000000,0,0] 102220082202565798 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_21_5_0 102220082202565798 ≤ 104566522648226775 := by decide +kernel
end pk2_29_21_5_0_v

namespace pk2_29_24_0_0_v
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
![722160811492,20753741900,7442460492,26755096],
![0,52488712759,0,637311038],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219180465841,274604489033,0,373000947],
![4092688924309,125932105034,67869671208,1321271244],
![42869872125291,0,0,166459420],
![0,901709411838,35184257545,0],
![16790647291951,0,22424114078,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935070168627,114609143888,19830531877,459364828]
  | some i => match i.val with
    | 1 => ![440467756695,117667006924,19860538839,406651362]
    | 3 => ![440467756695,117667006924,19860538839,406651362]
    | 4 => ![440467756695,117667006924,19860538839,406651362]
    | 5 => ![1873480759407,114609143888,19830531877,459364828]
    | 7 => ![1889593449607,114609143888,19830531877,459364828]
    | 9 => ![1726133981116,114609143888,21026434777,497818893]
    | 10 => ![2050184365467,116196620658,20516102377,430384440]
    | 12 => ![1961298381116,116405114322,23439363824,434619855]
    | 13 => ![2457624211247,114609143888,19830531877,459364828]
    | 15 => ![1967954689487,115005595246,19830531877,459364828]
    | 16 => ![2274882781116,119990125844,22764274238,371105063]
    | 17 => ![2124119333147,117267489767,21255952777,399863127]
    | 18 => ![2448001581116,123492990140,28570147120,342267459]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,114511539438,11967905564,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 115463910, 112196064, 156398788, 169722927],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3083075, 4041114, 2169379, 2169379, 2169379, 2169379, 4041114, 4041114, 4041114, 4041114, 5340814, 3395679, 3507332, 2464388, 2242506]⟩,
⟨49888,114511539438,9888752721,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 115463910, 112196064, 156447458, 169722927],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3061067, 4041114, 2156222, 2156222, 2156222, 2156222, 4041114, 4041114, 4041114, 4041114, 5323457, 3395679, 3507332, 2463578, 2242506]⟩,
⟨53272,114511539438,13031783651,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102844, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 115463910, 113606328, 155953712, 171051708],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3284337, 4041114, 2312210, 2312210, 2312210, 2312210, 4041114, 4041114, 4041114, 4041114, 5521168, 3395679, 3458298, 2471800, 2223102]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 116295914, 113004520, 156932539, 170484672],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2878647, 3936868, 2025081, 2025081, 2025081, 2025081, 3936868, 3936868, 3936868, 3936868, 5150460, 3372385, 3479223, 2455500, 2229950]⟩,
⟨51784,116308955319,9934410107,0,61995776,0,61995776,[132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 130913186, 111085450, 181437355, 181437355, 181437355, 181437355, 111085450, 111085450, 111085450, 111085450, 76350822, 117251545, 116452154, 156664049, 171639619],[2936616, 2936616, 2936616, 2936616, 2936616, 2936616, 2936616, 2936616, 2936616, 2936616, 2973871, 3545947, 2097666, 2097666, 2097666, 2097666, 3545947, 3545947, 3545947, 3545947, 5246213, 3345628, 3368010, 2459971, 2216001]⟩,
⟨46746,114511539438,7843897342,0,61995776,0,61995776,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 155126578, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 115463910, 112196064, 158163252, 169722927],[2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2485574, 4041114, 2063403, 2063403, 2063403, 2063403, 4041114, 4041114, 4041114, 4041114, 4747201, 3395679, 3507332, 2435005, 2242506]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 115463910, 112196064, 156684156, 169722927],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2966739, 4041114, 2092230, 2092230, 2092230, 2092230, 4041114, 4041114, 4041114, 4041114, 5239042, 3395679, 3507332, 2459636, 2242506]⟩,
⟨48940,119975162320,9246821416,0,61995776,0,61995776,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 119024677, 115656054, 157611262, 172423580],[2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2637928, 3630381, 1841589, 1841589, 1841589, 1841589, 3630381, 3630381, 3630381, 3630381, 4916457, 3295984, 3390300, 2444197, 2206532]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 138856464, 103230260, 192446234, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 117193791, 113876986, 157155867, 171306728],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2799440, 3824368, 1964704, 1964704, 1964704, 1964704, 3824368, 3824368, 3824368, 3824368, 5070813, 3347245, 3448888, 2451781, 2220021]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 214344946, 129541505, 129541505, 129541505, 129541505, 83930453, 124306490, 122502606, 158134185, 172856377],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2493391, 3003992, 1744106, 1744106, 1744106, 1744106, 3003992, 3003992, 3003992, 3003992, 4756113, 3148101, 3198607, 2435489, 2201305]⟩,
⟨57995,114511539438,19353456226,0,61995776,0,61995776,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 129633641, 98102844, 179663987, 179663987, 179663987, 179663987, 98102844, 98102844, 98102844, 98102844, 75942360, 115463910, 112196064, 156584825, 169722927],[2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 3001969, 4041114, 2119085, 2119085, 2119085, 2119085, 4041114, 4041114, 4041114, 4041114, 5274467, 3395679, 3507332, 2461290, 2242506]⟩]
private theorem success : checkAll pk2_29_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_0_0 lg mn ≤ 113918689161175285 := by decide +kernel
theorem cert : Cert pk2_29_24_0_0 ![5000000000000,1490000000000,0,0] 113918689161175285 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_0_0 113918689161175285 ≤ 116365561346694096 := by decide +kernel
end pk2_29_24_0_0_v

namespace pk2_29_24_16_0_v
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
![722160811492,73242454658,0,26755096],
![0,0,7442460492,637311038],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219180465841,400536594067,67869671208,1694272191],
![4092688924309,0,0,0],
![0,0,0,166459420],
![40782397446694,715300975406,29988585657,0],
![16133335159506,186408436433,21444015641,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935070184604,114609143889,19830531902,459364828]
  | some i => match i.val with
    | 1 => ![440467767737,116975332089,19860538839,406651362]
    | 3 => ![440467767737,116975332089,19860538839,406651362]
    | 4 => ![440467767737,116975332089,19860538839,406651362]
    | 5 => ![1873480775384,114609143889,19830531902,459364828]
    | 7 => ![1889593465584,114609143889,19830531902,459364828]
    | 9 => ![1726133992158,114609146889,21739240826,497399827]
    | 10 => ![2050184381444,116196620658,20516102402,430384440]
    | 12 => ![1961298392158,116405114323,23439347690,434619855]
    | 13 => ![2457624227224,114609143889,19830531902,459364828]
    | 15 => ![1967954705464,115005595246,19830531902,459364828]
    | 16 => ![2274882792158,119990125844,22764274238,371105063]
    | 17 => ![2124119349124,117267490306,21255952802,399863127]
    | 18 => ![2448001592158,123492990141,28570130986,342267459]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411047, 115463910, 112196064, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨53888,114511539438,11967905564,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 115463910, 112196064, 150093361, 162860960],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3083075, 4041114, 2169379, 2169379, 2169379, 2169379, 4041114, 4041114, 4041114, 4041114, 5340814, 3395679, 3507332, 2569390, 2356776]⟩,
⟨49888,114511539438,9888752721,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 115463910, 112196064, 150142031, 162860960],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3061067, 4041114, 2156222, 2156222, 2156222, 2156222, 4041114, 4041114, 4041114, 4041114, 5323457, 3395679, 3507332, 2568580, 2356776]⟩,
⟨53272,114511539438,13031783651,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102844, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 115463911, 114447311, 149648285, 164189741],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3284337, 4041114, 2312210, 2312210, 2312210, 2312210, 4041114, 4041114, 4041114, 4041114, 5521168, 3395679, 3429058, 2576802, 2334648]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 116295914, 113004520, 150627112, 163622705],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2878647, 3936868, 2025081, 2025081, 2025081, 2025081, 3936868, 3936868, 3936868, 3936868, 5150460, 3372385, 3479223, 2560502, 2344091]⟩,
⟨51784,116308955319,9934410107,0,61995776,0,61995776,[132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 130913186, 111085450, 181437355, 181437355, 181437355, 181437355, 111085450, 111085450, 111085450, 111085450, 76350822, 117251545, 116452154, 150358622, 164777652],[2936616, 2936616, 2936616, 2936616, 2936616, 2936616, 2936616, 2936616, 2936616, 2936616, 2973871, 3545947, 2097666, 2097666, 2097666, 2097666, 3545947, 3545947, 3545947, 3545947, 5246213, 3345628, 3368010, 2564973, 2324858]⟩,
⟨46746,114511539438,7843897342,0,61995776,0,61995776,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 133987366, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 115463910, 112196064, 151857825, 162860960],[2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2906363, 4041114, 2063403, 2063403, 2063403, 2063403, 4041114, 4041114, 4041114, 4041114, 4747201, 3395679, 3507332, 2540007, 2356776]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059793, 133059793, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 115463910, 112196064, 150378729, 162860960],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2966739, 4041114, 2092230, 2092230, 2092230, 2092230, 4041114, 4041114, 4041114, 4041114, 5239042, 3395679, 3507332, 2564638, 2356776]⟩,
⟨48940,119975162320,9246821416,0,61995776,0,61995776,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 119024677, 115656054, 151305835, 165561613],[2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2637928, 3630381, 1841589, 1841589, 1841589, 1841589, 3630381, 3630381, 3630381, 3630381, 4916457, 3295984, 3390300, 2549199, 2311803]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 143618593, 138856464, 103230260, 192446234, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 117193791, 113876986, 150850440, 164444761],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2799440, 3824368, 1964704, 1964704, 1964704, 1964704, 3824368, 3824368, 3824368, 3824368, 5070813, 3347245, 3448888, 2556783, 2330401]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 202924354, 129541505, 129541505, 129541505, 129541505, 83930453, 124306490, 122502606, 151828758, 165994410],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2493391, 3003992, 1744106, 1744106, 1744106, 1838152, 3003992, 3003992, 3003992, 3003992, 4756113, 3148101, 3198607, 2540491, 2304596]⟩,
⟨57995,114511539438,19353456226,0,61995776,0,61995776,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 129633641, 98102844, 179663987, 179663987, 179663987, 179663987, 98102844, 98102844, 98102844, 98102844, 75942360, 115463910, 112196064, 150279398, 162860960],[2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 3001969, 4041114, 2119085, 2119085, 2119085, 2119085, 4041114, 4041114, 4041114, 4041114, 5274467, 3395679, 3507332, 2566292, 2356776]⟩]
private theorem success : checkAll pk2_29_24_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_16_0 lg mn ≤ 111783505524856350 := by decide +kernel
theorem cert : Cert pk2_29_24_16_0 ![5000000000000,1490000000000,0,0] 111783505524856350 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_16_0 111783505524856350 ≤ 114230377710375161 := by decide +kernel
end pk2_29_24_16_0_v

namespace pk2_29_24_24_0_v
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
![148113896893,49840202810,0,737916067],
![0,0,5694740656,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,322735347441,0,2145162273],
![3490506966796,95039697365,59642290948,0],
![41645122547958,0,0,0],
![0,907873212948,61407701393,0],
![16133335159506,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935070184605,114621308478,19830531903,465992281]
  | some i => match i.val with
    | 1 => ![440467767738,116800907393,19860538839,406651362]
    | 3 => ![440467767738,116800907393,19860538839,406651362]
    | 4 => ![440467767738,116800907393,19860538839,406651362]
    | 5 => ![1873480775385,114621308478,19830531903,465992281]
    | 7 => ![1889593465585,114621308478,19830531903,465992281]
    | 9 => ![1726133992159,114620602610,21739240602,497399827]
    | 10 => ![2050184381445,116196620658,20516102403,431366269]
    | 12 => ![1933617192159,117490858274,23774132382,440702507]
    | 13 => ![2457624227225,114621308478,19830531903,465992281]
    | 15 => ![1967954705465,115005595246,19830531903,465992281]
    | 16 => ![2274882792159,119990125844,22764274238,371105063]
    | 17 => ![2124119349125,117267490306,21255952803,400007540]
    | 18 => ![2448001592159,123425223490,28570150222,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 100432974, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 100432974, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 100432974, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,114511539438,11967905564,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816083, 91816083, 91816083, 91816083, 70925659, 103358207, 100432974, 150093361, 162860960],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 4019085, 4330601, 2847090, 2847090, 2847090, 2847090, 4330601, 4330601, 4330601, 4330601, 5661497, 3818959, 3942615, 2569390, 2356776]⟩,
⟨49888,114511539438,9888752721,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816083, 91816083, 91816083, 71176589, 103358207, 100432974, 150142031, 162860960],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3985857, 4330601, 2823167, 2823167, 2823167, 2823167, 4330601, 4330601, 4330601, 4330601, 5641522, 3818959, 3942615, 2568580, 2356776]⟩,
⟨53272,114511539438,13031783651,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816082, 91816082, 91816082, 91816082, 68630968, 103949432, 102684221, 149648285, 164189741],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 4349817, 4330601, 3080416, 3080416, 3080416, 3080416, 4330601, 4330601, 4330601, 4330601, 5857872, 3794061, 3847450, 2576802, 2334648]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 104190210, 101241430, 150627112, 163622705],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 3679494, 4206047, 2593691, 2593691, 2593691, 2593691, 4206047, 4206047, 4206047, 4206047, 5442438, 3785690, 3908440, 2560502, 2344091]⟩,
⟨51784,117464940737,9676485135,0,61995776,0,61995776,[130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 101557746, 103936882, 140752582, 140752582, 140752582, 140752582, 103936882, 103936882, 103936882, 103936882, 71862190, 108144529, 105083834, 150275009, 164708449],[2977715, 2977715, 2977715, 2977715, 2977715, 2977715, 2977715, 2977715, 2977715, 2977715, 3895069, 3794498, 2757802, 2757802, 2757802, 2757802, 3794498, 3794498, 3794498, 3794498, 5586946, 3648201, 3754619, 2566365, 2326010]⟩,
⟨46746,114511539438,7843897342,0,61995776,0,61995776,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 127121557, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80022767, 103358207, 100432974, 151857825, 162860960],[2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 3069284, 4330601, 2206028, 2206028, 2206028, 2206028, 4330601, 4330601, 4330601, 4330601, 4992215, 3818959, 3942615, 2540007, 2356776]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059793, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 103358207, 100432974, 150378729, 162860960],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 3824256, 4330601, 2706820, 2706820, 2706820, 2706820, 4330601, 4330601, 4330601, 4330601, 5544378, 3818959, 3942615, 2564638, 2356776]⟩,
⟨48940,119975162320,9246821416,0,61995776,0,61995776,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 106918973, 103892964, 151305835, 165561613],[2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 3318892, 3860720, 2340695, 2340695, 2340695, 2340695, 3860720, 3860720, 3860720, 3860720, 5189074, 3690813, 3796354, 2549199, 2311803]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 143618593, 143618593, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 105088087, 102113896, 150850440, 164444761],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 3554084, 4090122, 2510445, 2510445, 2510445, 2510445, 4090122, 4090122, 4090122, 4090122, 5351484, 3754471, 3871559, 2556783, 2330401]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 117876509, 175531767, 175531767, 175531767, 175531767, 117876509, 117876509, 117876509, 117876509, 79872907, 113964939, 110739516, 151828758, 165994410],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 3082428, 3328130, 2168993, 2168993, 2168993, 2168993, 3328130, 3328130, 3328130, 3328130, 5002581, 3445830, 3557975, 2540491, 2304596]⟩,
⟨57995,114511539438,19353456226,0,61995776,0,61995776,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 101628620, 91816082, 140850808, 140850808, 140850808, 140850808, 91816082, 91816082, 91816082, 91816082, 71884814, 103358207, 100432974, 150279398, 162860960],[2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 3892073, 4330601, 2755645, 2755645, 2755645, 2755645, 4330601, 4330601, 4330601, 4330601, 5585145, 3818959, 3942615, 2566292, 2356776]⟩]
private theorem success : checkAll pk2_29_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_24_0 lg mn ≤ 109417619816659708 := by decide +kernel
theorem cert : Cert pk2_29_24_24_0 ![5000000000000,1490000000000,0,0] 109417619816659708 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_24_0 109417619816659708 ≤ 111864492002178519 := by decide +kernel
end pk2_29_24_24_0_v

namespace pk2_29_24_8_0_v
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
![148113896893,44518472250,5694740656,177173157],
![0,5321730561,0,560742910],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,322735347441,61188182878,392717102],
![3490506966797,95033131668,0,1687123481],
![0,0,0,0],
![43732597226555,907879778645,43613465711,0],
![16790647291951,0,22424114078,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935070168627,114620661548,19830531877,465992281]
  | some i => match i.val with
    | 1 => ![440467756695,116800907392,19860538839,406818909]
    | 3 => ![440467756695,116800907392,19860538839,406818909]
    | 4 => ![440467756695,116800907392,19860538839,406818909]
    | 5 => ![1873480759407,114620661548,19830531877,465992281]
    | 7 => ![1889593449607,114620661548,19830531877,465992281]
    | 9 => ![1726133981116,114620661548,21739256934,497856517]
    | 10 => ![2050184365467,116196620658,20516102377,431366269]
    | 12 => ![1933617181116,117568381610,23774128758,440702507]
    | 13 => ![2457624211247,114620661548,19830531877,465992281]
    | 15 => ![1967954689487,115096347732,19830531877,465992281]
    | 16 => ![2274882781116,119990125844,22764274700,371105063]
    | 17 => ![2124119333147,117267490306,21255952777,399981502]
    | 18 => ![2448001581116,123425223489,28570150684,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358207, 102255960, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3865554, 2498535, 2242506]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 102255960, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3865554, 2498535, 2242506]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 102255960, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3865554, 2498535, 2242506]⟩,
⟨53888,114511539438,11967905564,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 103936882, 102255960, 156398788, 169722927],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 4019085, 4330601, 2847090, 2847090, 2847090, 2847090, 4330601, 4330601, 4330601, 4330601, 5661497, 3794498, 3865554, 2464388, 2242506]⟩,
⟨49888,114511539438,9888752721,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 103936882, 102255960, 156447458, 169722927],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3985857, 4330601, 2823167, 2823167, 2823167, 2823167, 4330601, 4330601, 4330601, 4330601, 5641522, 3794498, 3865554, 2463578, 2242506]⟩,
⟨53272,114511539438,13031783651,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 103936882, 104507207, 155953712, 171051708],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 4349817, 4330601, 3080416, 3080416, 3080416, 3080416, 4330601, 4330601, 4330601, 4330601, 5857872, 3794498, 3774668, 2471800, 2223102]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 106066292, 103064416, 156932539, 170484672],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 3679494, 4206047, 2593691, 2593691, 2593691, 2593691, 4206047, 4206047, 4206047, 4206047, 5442438, 3720460, 3831378, 2455500, 2229950]⟩,
⟨51784,117464940737,9676485135,0,61995776,0,61995776,[130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 101557746, 103936882, 140752582, 140752582, 140752582, 140752582, 103936882, 103936882, 103936882, 103936882, 71862190, 109582461, 106906820, 156580436, 171570416],[2977715, 2977715, 2977715, 2977715, 2977715, 2977715, 2977715, 2977715, 2977715, 2977715, 3895069, 3794498, 2757802, 2757802, 2757802, 2757802, 3794498, 3794498, 3794498, 3794498, 5586946, 3598205, 3691235, 2461363, 2216837]⟩,
⟨46746,114511539438,7843897342,0,61995776,0,61995776,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 127121557, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80022767, 103936882, 102255960, 158163252, 169722927],[2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 3069284, 4330601, 2206028, 2206028, 2206028, 2206028, 4330601, 4330601, 4330601, 4330601, 4992215, 3794498, 3865554, 2435005, 2242506]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 104847918, 102255960, 156684156, 169722927],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 3824256, 4330601, 2706820, 2706820, 2706820, 2706820, 4330601, 4330601, 4330601, 4330601, 5544378, 3762822, 3865554, 2459636, 2242506]⟩,
⟨48940,119975162320,9246821416,0,61995776,0,61995776,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 108795056, 105715950, 157611262, 172423580],[2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 3318892, 3860720, 2340695, 2340695, 2340695, 2340695, 3860720, 3860720, 3860720, 3860720, 5189074, 3625583, 3732641, 2444197, 2206532]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618593, 143618593, 143618592, 143618592, 143618593, 143618593, 143618592, 143618593, 143618593, 143618593, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 106964169, 103936882, 157155867, 171306728],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 3554084, 4090122, 2510445, 2510445, 2510445, 2510445, 4090122, 4090122, 4090122, 4090122, 5351484, 3689241, 3794498, 2451781, 2220021]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 117876509, 175531767, 175531767, 175531767, 175531767, 117876509, 117876509, 117876509, 117876509, 79872907, 115841022, 112562502, 158134185, 172856377],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 3082428, 3328130, 2168993, 2168993, 2168993, 2168993, 3328130, 3328130, 3328130, 3328130, 5002581, 3385121, 3494591, 2435489, 2201305]⟩,
⟨57995,114511539438,19353456226,0,61995776,0,61995776,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 101628620, 91816082, 140850808, 140850808, 140850808, 140850808, 91816082, 91816082, 91816082, 91816082, 71884814, 103936882, 102255960, 156584825, 169722927],[2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 3892073, 4330601, 2755645, 2755645, 2755645, 2755645, 4330601, 4330601, 4330601, 4330601, 5585145, 3794498, 3865554, 2461290, 2242506]⟩]
private theorem success : checkAll pk2_29_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_8_0 lg mn ≤ 111510192133457914 := by decide +kernel
theorem cert : Cert pk2_29_24_8_0 ![5000000000000,1490000000000,0,0] 111510192133457914 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_8_0 111510192133457914 ≤ 113957064318976725 := by decide +kernel
end pk2_29_24_8_0_v

namespace pk2_29_25_0_0_v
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
![722160811492,74431451135,3128603332,26755096],
![0,0,4313857161,637311038],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219180465841,273415492557,67869671208,373000947],
![4092688924309,127121101511,0,1321271244],
![42869872125291,0,0,166459420],
![0,901709411838,35184257545,0],
![16790647291951,0,22424114078,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812443558267,113420147411,19830531876,473218255]
  | some i => match i.val with
    | 1 => ![440467756696,117667006924,19860538839,406651362]
    | 3 => ![440467756696,117667006924,19860538839,406651362]
    | 4 => ![440467756696,117667006924,19860538839,406651362]
    | 5 => ![1873480759407,113857086386,19830531876,459364828]
    | 7 => ![1889593449607,113993167810,19830531876,459364828]
    | 9 => ![1726133981116,113420150411,21026434776,497818893]
    | 10 => ![2050184365467,116196620658,20516102376,430384440]
    | 12 => ![1986492781116,115352888385,23134668095,429083471]
    | 13 => ![2457624211247,113767292341,19830531876,459364828]
    | 15 => ![1967954689487,115005595246,19830531876,459364828]
    | 16 => ![2274882781116,119990125844,22764274237,371105063]
    | 17 => ![2124119333147,117267489767,21255952776,399863127]
    | 18 => ![2448001581116,123492096935,28570147119,342267459]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772199, 80772199, 80772199, 80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,113838701985,12117164022,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 126672092, 126672092, 126672093, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 115463910, 112196064, 156398788, 169722927],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3083075, 4041114, 2169379, 2169379, 2169379, 2169379, 4041114, 4041114, 4041114, 4041114, 5340814, 3395679, 3507332, 2464388, 2242506]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761529, 127761528, 127761528, 127761529, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 115463910, 112196064, 156447458, 169722927],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3061067, 4041114, 2156222, 2156222, 2156222, 2156222, 4041114, 4041114, 4041114, 4041114, 5323457, 3395679, 3507332, 2463578, 2242506]⟩,
⟨53272,113322542962,13282439455,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102845, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 115463911, 113606328, 155953712, 171051708],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3284337, 4041114, 2312210, 2312210, 2312210, 2312210, 4041114, 4041114, 4041114, 4041114, 5521168, 3395679, 3458298, 2471800, 2223102]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619600, 138619600, 138619601, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 116295914, 113004520, 156932539, 170484672],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2878647, 3936868, 2025081, 2025081, 2025081, 2025081, 3936868, 3936868, 3936868, 3936868, 5150460, 3372385, 3479223, 2455500, 2229950]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 132142308, 109989421, 183140840, 183140840, 183140840, 183140840, 109989421, 109989421, 109989421, 109989421, 76743187, 117387643, 116092843, 156740152, 171702605],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2946880, 3584055, 2077092, 2077092, 2077092, 2077092, 3584055, 3584055, 3584055, 3584055, 5219072, 3341818, 3378070, 2458703, 2215240]⟩,
⟨46746,113748781668,8008340471,0,61995776,0,61995776,[125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 155126578, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 115463910, 112196064, 158163252, 169722927],[3101998, 3101998, 3101998, 3101998, 3101998, 3101998, 3101998, 3101998, 3101998, 3101998, 2485574, 4041114, 2063403, 2063403, 2063403, 2063403, 4041114, 4041114, 4041114, 4041114, 4747201, 3395679, 3507332, 2435005, 2242506]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 115463910, 112196064, 156684156, 169722927],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2966739, 4041114, 2092230, 2092230, 2092230, 2092230, 4041114, 4041114, 4041114, 4041114, 5239042, 3395679, 3507332, 2459636, 2242506]⟩,
⟨48940,119975162320,9246821416,0,61995776,0,61995776,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 119024677, 115656054, 157611262, 172423580],[2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2637928, 3630381, 1841589, 1841589, 1841589, 1841589, 3630381, 3630381, 3630381, 3630381, 4916457, 3295984, 3390300, 2444197, 2206532]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 138856464, 103230260, 170456466, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 117193791, 113876986, 157155867, 171306728],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2799440, 3824368, 2230291, 1964704, 1964704, 1964704, 3824368, 3824368, 3824368, 3824368, 5070813, 3347245, 3448888, 2451781, 2220021]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 202924354, 129541505, 129541505, 129541505, 129541505, 83930453, 125489016, 122502606, 158134185, 172856377],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2493391, 3003992, 1744106, 1744106, 1744106, 1838152, 3003992, 3003992, 3003992, 3003992, 4756113, 3114993, 3198607, 2435489, 2201305]⟩,
⟨51867,113322542962,15135133252,0,61995776,0,61995776,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 123651271, 98102844, 171372803, 171372803, 171372803, 171372803, 98102844, 98102844, 98102844, 98102844, 74032646, 115463910, 112196064, 156214419, 169722927],[3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3166446, 4041114, 2219223, 2219223, 2219223, 2219223, 4041114, 4041114, 4041114, 4041114, 5414170, 3395679, 3507332, 2467458, 2242506]⟩]
private theorem success : checkAll pk2_29_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_0_0 lg mn ≤ 113013702120569820 := by decide +kernel
theorem cert : Cert pk2_29_25_0_0 ![5000000000000,1490000000000,0,0] 113013702120569820 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_0_0 113013702120569820 ≤ 115388743575247267 := by decide +kernel
end pk2_29_25_0_0_v

namespace pk2_29_25_16_0_v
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
![722160811492,74431451135,114088933,26755096],
![0,0,7328371560,637311038],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219180465841,273415492557,0,373000947],
![4092688924308,127121101511,67869671208,1487730664],
![40782397446694,0,0,0],
![0,901709411838,51432601297,0],
![16133335159506,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812443574245,113420147411,19830531902,473218255]
  | some i => match i.val with
    | 1 => ![440467767739,117667006924,19860538839,406651362]
    | 3 => ![440467767739,117667006924,19860538839,406651362]
    | 4 => ![440467767739,117667006924,19860538839,406651362]
    | 5 => ![1873480775385,113857086386,19830531902,459364828]
    | 7 => ![1889593465585,113993167810,19830531902,459364828]
    | 9 => ![1726133992159,113420147411,21026434802,497818893]
    | 10 => ![2050184381445,116196620658,20516102402,430384440]
    | 12 => ![1986492792159,115352888385,23134651961,429083471]
    | 13 => ![2040113867305,113767292341,19830531902,459364828]
    | 15 => ![1967954705465,115005595246,19830531902,459364828]
    | 16 => ![2274882792159,119990125844,22764274237,371105063]
    | 17 => ![2124119349125,117267489767,21255952802,399863127]
    | 18 => ![2448001592159,123492096935,28570130985,342267459]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨53888,113838701985,12117164022,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 126672093, 126672093, 126672093, 126672093, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 115463910, 112196064, 150093361, 162860960],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3083075, 4041114, 2169379, 2169379, 2169379, 2169379, 4041114, 4041114, 4041114, 4041114, 5340814, 3395679, 3507332, 2569390, 2356776]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761529, 127761528, 127761528, 127761529, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 115463910, 112196064, 150142031, 162860960],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3061067, 4041114, 2156222, 2156222, 2156222, 2156222, 4041114, 4041114, 4041114, 4041114, 5323457, 3395679, 3507332, 2568580, 2356776]⟩,
⟨53272,113322542962,13282439455,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102845, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 115463910, 113606328, 149648285, 164189741],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3284337, 4041114, 2312210, 2312210, 2312210, 2312210, 4041114, 4041114, 4041114, 4041114, 5521168, 3395679, 3458298, 2576802, 2334648]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619600, 138619601, 138619601, 138619601, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 116295914, 113004520, 150627112, 163622705],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2878647, 3936868, 2025081, 2025081, 2025081, 2025081, 3936868, 3936868, 3936868, 3936868, 5150460, 3372385, 3479223, 2560502, 2344091]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 132142308, 109989421, 183140840, 183140840, 183140840, 183140840, 109989421, 109989421, 109989421, 109989421, 76743187, 117387643, 116092843, 150434725, 164840638],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2946880, 3584055, 2077092, 2077092, 2077092, 2077092, 3584055, 3584055, 3584055, 3584055, 5219072, 3341818, 3378070, 2563705, 2323809]⟩,
⟨46746,113748781668,8008340471,0,61995776,0,61995776,[125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 134758237, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 77578254, 115463910, 112196064, 150596693, 162860960],[3101998, 3101998, 3101998, 3101998, 3101998, 3101998, 3101998, 3101998, 3101998, 3101998, 2889435, 4041114, 2063403, 2063403, 2063403, 2063403, 4041114, 4041114, 4041114, 4041114, 5161308, 3395679, 3507332, 2561008, 2356776]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059793, 133059792, 133059793, 133059793, 133059793, 133059792, 133059792, 133059792, 133059792, 133059793, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 115463910, 112196064, 150378729, 162860960],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2966739, 4041114, 2092230, 2092230, 2092230, 2092230, 4041114, 4041114, 4041114, 4041114, 5239042, 3395679, 3507332, 2564638, 2356776]⟩,
⟨48940,119975162320,9246821416,0,61995776,0,61995776,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 119024677, 115656054, 151305835, 165561613],[2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2637928, 3630381, 1841589, 1841589, 1841589, 1841589, 3630381, 3630381, 3630381, 3630381, 4916457, 3295984, 3390300, 2549199, 2311803]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 138856464, 103230260, 192446234, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 117193791, 113876986, 150850440, 164444761],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2799440, 3824368, 1964704, 1964704, 1964704, 1964704, 3824368, 3824368, 3824368, 3824368, 5070813, 3347245, 3448888, 2556783, 2330401]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 202924354, 129541505, 129541505, 129541505, 129541505, 83930453, 125489016, 122502606, 151828758, 165994410],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2493391, 3003992, 1744106, 1744106, 1744106, 1838152, 3003992, 3003992, 3003992, 3003992, 4756113, 3114993, 3198607, 2540491, 2304596]⟩,
⟨51867,113322542962,15135133252,0,61995776,0,61995776,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 123651271, 98102844, 171372803, 171372803, 171372803, 171372803, 98102844, 98102844, 98102844, 98102844, 74032646, 115463910, 112196064, 149908992, 162860960],[3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3166446, 4041114, 2219223, 2219223, 2219223, 2219223, 4041114, 4041114, 4041114, 4041114, 5414170, 3395679, 3507332, 2572460, 2356776]⟩]
private theorem success : checkAll pk2_29_25_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_16_0 lg mn ≤ 110970819598354385 := by decide +kernel
theorem cert : Cert pk2_29_25_16_0 ![5000000000000,1490000000000,0,0] 110970819598354385 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_16_0 110970819598354385 ≤ 113345861053031832 := by decide +kernel
end pk2_29_25_16_0_v

namespace pk2_29_25_1_0_v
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
![722160811492,20753741900,3128603332,26755096],
![0,51743000603,4313857161,637311038],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219180465841,400536594067,0,374375952],
![4092688924308,0,67869671208,1319896240],
![42869872125291,0,0,166459420],
![0,901709411838,57608371622,0],
![16790647291951,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1676369621768,115354856044,19830531877,513594542]
  | some i => match i.val with
    | 1 => ![440467756697,116669724229,19860538839,406651362]
    | 3 => ![440467756697,116669724229,19860538839,406651362]
    | 4 => ![440467756697,116669724229,19860538839,406651362]
    | 5 => ![1873480759408,115354856044,19830531877,459364828]
    | 7 => ![1889593449608,115354856044,19830531877,459364828]
    | 9 => ![1726133981117,115354856044,21026434777,497399827]
    | 10 => ![2050184365468,116196620119,20516102377,430384440]
    | 12 => ![1938322171008,117364481980,23717231375,439668727]
    | 13 => ![2457624211248,115354856044,19830531877,459364828]
    | 15 => ![1967954689488,115354856044,19830531877,459364828]
    | 16 => ![2274882781117,119990125844,22764274237,371105063]
    | 17 => ![2124119333148,117267490306,21255952777,399863126]
    | 18 => ![2448001581117,123493650052,28570147119,342267459]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463911, 112196064, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,115257251594,11802480993,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 115463910, 112196064, 156398788, 169722927],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3083075, 4041114, 2169379, 2169379, 2169379, 2169379, 4041114, 4041114, 4041114, 4041114, 5340814, 3395679, 3507332, 2464388, 2242506]⟩,
⟨49888,115257251594,9727195571,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 115463910, 112196064, 156447458, 169722927],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3061067, 4041114, 2156222, 2156222, 2156222, 2156222, 4041114, 4041114, 4041114, 4041114, 5323457, 3395679, 3507332, 2463578, 2242506]⟩,
⟨53272,115257251594,12874577904,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102844, 165537144, 165537144, 165537144, 165537144, 98102844, 98102844, 98102844, 98102844, 72688514, 115463910, 113606328, 155953712, 171051708],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3284337, 4041114, 2312210, 2312210, 2312210, 2312210, 4041114, 4041114, 4041114, 4041114, 5521168, 3395679, 3458298, 2471800, 2223102]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 116295914, 113004520, 156932539, 170484672],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2878647, 3936868, 2025081, 2025081, 2025081, 2025081, 3936868, 3936868, 3936868, 3936868, 5150460, 3372385, 3479223, 2455500, 2229950]⟩,
⟨51784,117268465685,9720322904,0,61995776,0,61995776,[131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 129792289, 112084973, 179883863, 179883863, 179883863, 179883863, 112084973, 112084973, 112084973, 112084973, 75993005, 117464179, 116779828, 156594648, 171582178],[2970730, 2970730, 2970730, 2970730, 2970730, 2970730, 2970730, 2970730, 2970730, 2970730, 2998485, 3511195, 2116429, 2116429, 2116429, 2116429, 3511195, 3511195, 3511195, 3511195, 5270964, 3339675, 3358836, 2461126, 2216695]⟩,
⟨46746,115257251594,7683129082,0,61995776,0,61995776,[133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 155126578, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 115463910, 112196064, 158163252, 169722927],[2906363, 2906363, 2906363, 2906363, 2906363, 2906363, 2906363, 2906363, 2906363, 2906363, 2485574, 4041114, 2063403, 2063403, 2063403, 2063403, 4041114, 4041114, 4041114, 4041114, 4747201, 3395679, 3507332, 2435005, 2242506]⟩,
⟨49416,115257251594,9566948544,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 115463910, 112196064, 156684156, 169722927],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2966739, 4041114, 2092230, 2092230, 2092230, 2092230, 4041114, 4041114, 4041114, 4041114, 5239042, 3395679, 3507332, 2459636, 2242506]⟩,
⟨48940,119975162320,9246821416,0,61995776,0,61995776,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 119024677, 115656054, 157611262, 172423580],[2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2637928, 3630381, 1841589, 1841589, 1841589, 1841589, 3630381, 3630381, 3630381, 3630381, 4916457, 3295984, 3390300, 2444197, 2206532]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618592, 138856464, 103230260, 170456466, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 117193791, 113876986, 157155867, 171306728],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2799440, 3824368, 2230291, 1964704, 1964704, 1964704, 3824368, 3824368, 3824368, 3824368, 5070813, 3347245, 3448888, 2451781, 2220021]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 214344946, 129541505, 129541505, 129541505, 129541505, 83930453, 123564836, 122502606, 158134185, 172856377],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2493391, 3003992, 1744106, 1744106, 1744106, 1744106, 3003992, 3003992, 3003992, 3003992, 4756113, 3168867, 3198607, 2435489, 2201305]⟩,
⟨45067,115257251594,9803442845,0,61995776,0,61995776,[113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 117012871, 98102844, 162172403, 162172403, 162172403, 162172403, 98102844, 98102845, 98102845, 98102845, 71913510, 115463910, 112196064, 155803394, 169722927],[3467393, 3467393, 3467393, 3467393, 3467393, 3467393, 3467393, 3467393, 3467393, 3467393, 3352311, 4041114, 2368242, 2368242, 2368242, 2368242, 4041114, 4041114, 4041114, 4041114, 5582861, 3395679, 3507332, 2474303, 2242506]⟩]
private theorem success : checkAll pk2_29_25_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_1_0 lg mn ≤ 112834521222664685 := by decide +kernel
theorem cert : Cert pk2_29_25_1_0 ![5000000000000,1490000000000,0,0] 112834521222664685 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_1_0 112834521222664685 ≤ 115180961668325662 := by decide +kernel
end pk2_29_25_1_0_v

namespace pk2_29_25_24_0_v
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
![148113896893,44518472250,5694740656,177173157],
![0,6510727037,0,560742910],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,417775044805,0,1955840820],
![3490506966796,0,59642290948,0],
![0,0,0,189321453],
![41645122547958,720275780039,39963685753,0],
![16133335159506,187597432910,21444015641,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812443574245,113432309002,19830531902,473218255]
  | some i => match i.val with
    | 1 => ![440467767738,116975332089,19860538839,406818909]
    | 3 => ![440467767738,116975332089,19860538839,406818909]
    | 4 => ![440467767738,116975332089,19860538839,406818909]
    | 5 => ![1873480775385,113857086386,19830531902,465992281]
    | 7 => ![1889593465585,113993167271,19830531902,465992281]
    | 9 => ![1726133992159,113431606134,21739240602,497399827]
    | 10 => ![2050184381445,116196620658,20516102402,431366269]
    | 12 => ![1986492792159,115283779947,23134671302,429083471]
    | 13 => ![2457624227225,113568414324,19830531902,465992281]
    | 15 => ![1967954705465,115005595246,19830531902,465992281]
    | 16 => ![2274882792159,119990125844,22764274238,371105063]
    | 17 => ![2124119349125,117267490306,21255952802,400007540]
    | 18 => ![2448001592159,123424790449,27712753502,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358207, 100432974, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 100432974, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,113838701985,12117164022,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 126672093, 126672093, 126672093, 126672093, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 103358207, 100432974, 150093361, 162860960],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 4019085, 4330601, 2847090, 2847090, 2847090, 2847090, 4330601, 4330601, 4330601, 4330601, 5661497, 3818959, 3942615, 2569390, 2356776]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 103358207, 100432974, 150142031, 162860960],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3985857, 4330601, 2823167, 2823167, 2823167, 2823167, 4330601, 4330601, 4330601, 4330601, 5641522, 3818959, 3942615, 2568580, 2356776]⟩,
⟨53272,113322542962,13282439455,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816083, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 103949432, 102684221, 149648285, 164189741],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 4349817, 4330601, 3080416, 3080416, 3080416, 3080416, 4330601, 4330601, 4330601, 4330601, 5857872, 3794061, 3847450, 2576802, 2334648]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619600, 138619600, 138619600, 138619600, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 104190210, 101241430, 150627112, 163622705],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 3679494, 4206047, 2593691, 2593691, 2593691, 2593691, 4206047, 4206047, 4206047, 4206047, 5442438, 3785690, 3908440, 2560502, 2344091]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 104137287, 100254897, 144327661, 144327661, 144327661, 144327661, 100254897, 100254897, 100254897, 100254897, 72685641, 107368484, 104329753, 150434725, 164840638],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 3787530, 3950143, 2679295, 2679295, 2679295, 2679295, 3950143, 3950143, 3950143, 3950143, 5521396, 3675183, 3780838, 2563705, 2323809]⟩,
⟨46746,113549645878,8051272203,0,61995776,0,61995776,[124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 127121557, 91816082, 170456466, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80022767, 103358207, 100432974, 151857825, 162860960],[3146576, 3146576, 3146576, 3146576, 3146576, 3146576, 3146576, 3146576, 3146576, 3146576, 3069284, 4330601, 2230291, 2206028, 2206028, 2206028, 4330601, 4330601, 4330601, 4330601, 4992215, 3818959, 3942615, 2540007, 2356776]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059793, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 103358207, 100432974, 150378729, 162860960],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 3824256, 4330601, 2706820, 2706820, 2706820, 2706820, 4330601, 4330601, 4330601, 4330601, 5544378, 3818959, 3942615, 2564638, 2356776]⟩,
⟨48940,119975162320,9246821416,0,61995776,0,61995776,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 106918973, 103892964, 151305835, 165561613],[2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 3318892, 3860720, 2340695, 2340695, 2340695, 2340695, 3860720, 3860720, 3860720, 3860720, 5189074, 3690813, 3796354, 2549199, 2311803]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 143618593, 143618593, 143618593, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 105088087, 102113896, 150850440, 164444761],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 3554084, 4090122, 2510445, 2510445, 2510445, 2510445, 4090122, 4090122, 4090122, 4090122, 5351484, 3754471, 3871559, 2556783, 2330401]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 120170582, 175531767, 175531767, 175531767, 175531767, 120170582, 120170582, 120170582, 120170582, 79872907, 112924409, 109728435, 151828758, 165994410],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 3082428, 3263900, 2168993, 2168993, 2168993, 2168993, 3263900, 3263900, 3263900, 3263900, 5002581, 3482008, 3593130, 2540491, 2304596]⟩,
⟨51867,113322542962,15135133252,0,61995776,0,61995776,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 95646250, 91816082, 132559624, 132559624, 132559624, 132559624, 91816082, 91816083, 91816083, 91816083, 69975100, 103358206, 100432974, 149908992, 162860960],[3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 4144960, 4330601, 2937716, 2937716, 2937716, 2937716, 4330601, 4330601, 4330601, 4330601, 5737164, 3818959, 3942615, 2572460, 2356776]⟩]
private theorem success : checkAll pk2_29_25_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_24_0 lg mn ≤ 108535283821052653 := by decide +kernel
theorem cert : Cert pk2_29_25_24_0 ![5000000000000,1490000000000,0,0] 108535283821052653 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_24_0 108535283821052653 ≤ 110910325275730100 := by decide +kernel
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
![0,3992392643,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,324064685358,0,396496162],
![3490506966796,93710359448,59642290948,1748666112],
![0,0,0,0],
![41645122547958,907873212948,61407701393,0],
![16133335159506,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1676369637745,115950646395,19830531903,513633089]
  | some i => match i.val with
    | 1 => ![440467767738,116800907393,19860538839,406651362]
    | 3 => ![440467767738,116800907393,19860538839,406651362]
    | 4 => ![440467767738,116800907393,19860538839,406651362]
    | 5 => ![1873480775385,115950646395,19830531903,465992281]
    | 7 => ![1889593465585,115950646395,19830531903,465992281]
    | 9 => ![1726133992159,115949940527,21739240602,497399827]
    | 10 => ![2050184381445,116208594309,20516102403,431366269]
    | 12 => ![1909887992159,118482171943,24061109334,445916843]
    | 13 => ![2457624227225,115950646395,19830531903,465992281]
    | 15 => ![1967954705465,115950646395,19830531903,465992281]
    | 16 => ![2274882792159,119990125844,22764274238,371105063]
    | 17 => ![2124119349125,117267490306,21255952803,400007539]
    | 18 => ![2448001592159,123425719127,28570150222,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 100432974, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 100432974, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 100432974, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,115840877355,11673012753,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 103358207, 100432974, 150093361, 162860960],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 4019085, 4330601, 2847090, 2847090, 2847090, 2847090, 4330601, 4330601, 4330601, 4330601, 5661497, 3818959, 3942615, 2569390, 2356776]⟩,
⟨49888,115840877355,9600754137,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 103358207, 100432974, 150142031, 162860960],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3985857, 4330601, 2823167, 2823167, 2823167, 2823167, 4330601, 4330601, 4330601, 4330601, 5641522, 3818959, 3942615, 2568580, 2356776]⟩,
⟨53272,115840877355,12751542060,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 103949432, 102684221, 149648285, 164189741],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 4349817, 4330601, 3080416, 3080416, 3080416, 3080416, 4330601, 4330601, 4330601, 4330601, 5857872, 3794061, 3847450, 2576802, 2334648]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619601, 138619601, 138619601, 138619601, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 104190210, 101241430, 150627112, 163622705],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 3679494, 4206047, 2593691, 2593691, 2593691, 2593691, 4206047, 4206047, 4206047, 4206047, 5442438, 3785690, 3908440, 2560502, 2344091]⟩,
⟨51784,118455908850,9455379039,0,61995776,0,61995776,[129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 100400100, 102714410, 139148158, 139148158, 139148158, 139148158, 102714410, 102714410, 102714410, 102714410, 71492642, 108492802, 105422251, 150203332, 164649126],[3012947, 3012947, 3012947, 3012947, 3012947, 3012947, 3012947, 3012947, 3012947, 3012947, 3944005, 3846174, 2793035, 2793035, 2793035, 2793035, 3846174, 3846174, 3846174, 3846174, 5616363, 3636092, 3742852, 2567559, 2326998]⟩,
⟨46746,115840877355,7557305065,0,61995776,0,61995776,[133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 127121557, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816083, 91816082, 80022767, 103358207, 100432974, 151857825, 162860960],[2906363, 2906363, 2906363, 2906363, 2906363, 2906363, 2906363, 2906363, 2906363, 2906363, 3069284, 4330601, 2206028, 2206028, 2206028, 2206028, 4330601, 4330601, 4330601, 4330601, 4992215, 3818959, 3942615, 2540007, 2356776]⟩,
⟨49416,115840877355,9441236080,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 103358207, 100432974, 150378729, 162860960],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 3824256, 4330601, 2706820, 2706820, 2706820, 2706820, 4330601, 4330601, 4330601, 4330601, 5544378, 3818959, 3942615, 2564638, 2356776]⟩,
⟨48940,119975162320,9246821416,0,61995776,0,61995776,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 106918973, 103892964, 151305835, 165561613],[2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 3318892, 3860720, 2340695, 2340695, 2340695, 2340695, 3860720, 3860720, 3860720, 3860720, 5189074, 3690813, 3796354, 2549199, 2311803]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 143618592, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 105088087, 102113896, 150850440, 164444761],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 3554084, 4090122, 2510445, 2510445, 2510445, 2510445, 4090122, 4090122, 4090122, 4090122, 5351484, 3754471, 3871559, 2556783, 2330401]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 115311658, 175531767, 175531767, 175531767, 175531767, 115311658, 115311658, 115311658, 115311658, 79872907, 113964939, 110739516, 151828758, 165994410],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 3082428, 3399942, 2168993, 2168993, 2168993, 2168993, 3399942, 3399942, 3399942, 3399942, 5002581, 3445830, 3557975, 2540491, 2304596]⟩,
⟨45067,115840877355,9692068561,0,61995776,0,61995776,[113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 89007851, 91816082, 123359224, 123359224, 123359224, 123359224, 91816082, 91816082, 91816082, 91816082, 67855964, 103358207, 100432974, 149497967, 162860960],[3467393, 3467393, 3467393, 3467393, 3467393, 3467393, 3467393, 3467393, 3467393, 3467393, 4472436, 4330601, 3174623, 3174623, 3174623, 3174623, 4330601, 4330601, 4330601, 4330601, 5928216, 3818959, 3942615, 2579305, 2356776]⟩]
private theorem success : checkAll pk2_29_25_25_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_25_0 lg mn ≤ 108463785945363465 := by decide +kernel
theorem cert : Cert pk2_29_25_25_0 ![5000000000000,1490000000000,0,0] 108463785945363465 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_25_0 108463785945363465 ≤ 110810226391024442 := by decide +kernel
end pk2_29_25_25_0_v

namespace pk2_29_25_8_0_v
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
![148113896893,51029199286,5694740656,177173157],
![0,0,0,560742910],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,417768479109,61188182878,392717102],
![3490506966796,0,0,1687123481],
![43732597226555,0,0,0],
![0,907879778645,43613465711,0],
![16790647291951,0,22424114078,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812443558268,113431665073,19830531877,473218255]
  | some i => match i.val with
    | 1 => ![440467756696,116657176601,19860538839,406818909]
    | 3 => ![440467756696,116657177140,19860538839,406818909]
    | 4 => ![440467756696,116657176601,19860538839,406818909]
    | 5 => ![1873480759408,113946805677,19830531877,465992281]
    | 7 => ![1889593449608,114082806781,19830531877,465992281]
    | 9 => ![1726133981117,113431665073,21739256934,497856517]
    | 10 => ![2050184365468,116196620119,20516102377,431366269]
    | 12 => ![1962088781117,116379385135,23413096420,434446103]
    | 13 => ![2457624211248,113658333069,19830531877,465992281]
    | 15 => ![1967954689488,115005594707,19830531877,465992281]
    | 16 => ![2274882781117,119990125844,22764274700,371105063]
    | 17 => ![2124119333148,117267490306,21255952777,399981502]
    | 18 => ![2448001581117,123424790450,28570150684,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 102255960, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3865554, 2498535, 2242506]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 102255960, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3865554, 2498535, 2242506]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 102255960, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3865554, 2498535, 2242506]⟩,
⟨53888,113838701985,12117164022,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 104923546, 102255960, 156398788, 169722927],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 4019085, 4330601, 2847090, 2847090, 2847090, 2847090, 4330601, 4330601, 4330601, 4330601, 5661497, 3760192, 3865554, 2464388, 2242506]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 105184008, 102255960, 156447458, 169722927],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3985857, 4330601, 2823167, 2823167, 2823167, 2823167, 4330601, 4330601, 4330601, 4330601, 5641522, 3751136, 3865554, 2463578, 2242506]⟩,
⟨53272,113322542962,13282439455,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816083, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 103936882, 104507207, 155953712, 171051708],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 4349817, 4330601, 3080416, 3080416, 3080416, 3080416, 4330601, 4330601, 4330601, 4330601, 5857872, 3794498, 3774668, 2471800, 2223102]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 106066292, 103064416, 156932539, 170484672],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 3679494, 4206047, 2593691, 2593691, 2593691, 2593691, 4206047, 4206047, 4206047, 4206047, 5442438, 3720460, 3831378, 2455500, 2229950]⟩,
⟨51784,116275944260,9941775577,0,61995776,0,61995776,[132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 102946729, 103936882, 142677623, 142677623, 142677623, 142677623, 103936882, 103936882, 103936882, 103936882, 72305586, 109582461, 106481071, 156666437, 171641595],[2935442, 2935442, 2935442, 2935442, 2935442, 2935442, 2935442, 2935442, 2935442, 2935442, 3836353, 3794498, 2715529, 2715529, 2715529, 2715529, 3794498, 3794498, 3794498, 3794498, 5551650, 3598205, 3706038, 2459931, 2215977]⟩,
⟨46746,113549645878,8051272203,0,61995776,0,61995776,[124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 127121557, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80022767, 104371001, 102255960, 158163252, 169722927],[3146576, 3146576, 3146576, 3146576, 3146576, 3146576, 3146576, 3146576, 3146576, 3146576, 3069284, 4330601, 2206028, 2206028, 2206028, 2206028, 4330601, 4330601, 4330601, 4330601, 4992215, 3779404, 3865554, 2435005, 2242506]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 105234289, 102255960, 156684156, 169722927],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 3824256, 4330601, 2706820, 2706820, 2706820, 2706820, 4330601, 4330601, 4330601, 4330601, 5544378, 3749388, 3865554, 2459636, 2242506]⟩,
⟨48940,119975162320,9246821416,0,61995776,0,61995776,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 108795056, 105715950, 157611262, 172423580],[2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 3318892, 3860720, 2340695, 2340695, 2340695, 2340695, 3860720, 3860720, 3860720, 3860720, 5189074, 3625583, 3732641, 2444197, 2206532]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 143618592, 143618593, 143618593, 143618593, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 106964169, 103936882, 157155867, 171306728],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 3554084, 4090122, 2510445, 2510445, 2510445, 2510445, 4090122, 4090122, 4090122, 4090122, 5351484, 3689241, 3794498, 2451781, 2220021]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 120170582, 175531767, 175531767, 175531767, 175531767, 120170582, 120170582, 120170582, 120170582, 79872907, 115841022, 112562502, 158134185, 172856377],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 3082428, 3263900, 2168993, 2168993, 2168993, 2168993, 3263900, 3263900, 3263900, 3263900, 5002581, 3385121, 3494591, 2435489, 2201305]⟩,
⟨51867,113322542962,15135133252,0,61995776,0,61995776,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 95646250, 91816082, 132559624, 132559624, 132559624, 132559624, 91816082, 91816082, 91816082, 91816082, 69975100, 103936882, 102255960, 156214419, 169722927],[3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 4144960, 4330601, 2937716, 2937716, 2937716, 2937716, 4330601, 4330601, 4330601, 4330601, 5737164, 3794498, 3865554, 2467458, 2242506]⟩]
private theorem success : checkAll pk2_29_25_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_8_0 lg mn ≤ 110585676307056252 := by decide +kernel
theorem cert : Cert pk2_29_25_8_0 ![5000000000000,1490000000000,0,0] 110585676307056252 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_8_0 110585676307056252 ≤ 112960717761733699 := by decide +kernel
end pk2_29_25_8_0_v

namespace pk2_29_28_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165988811485,0,0,511247368],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112502033677,18419140053,0,192271513],
![0,0,0,0],
![0,0,0,0],
![536297891832,38926849916,4296024151,643199164],
![0,12994822006,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620163221008,417892269508,66486388994,1788071206],
![3490506966797,0,0,0],
![43732597226555,0,0,0],
![0,705394953408,64612158312,0],
![16790647291951,202484825237,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1037840568180,114649388025,19328672365,526552157]
  | some i => match i.val with
    | 1 => ![440467756695,127591090553,17386470705,408005147]
    | 3 => ![440467756695,127591090553,17386470705,408005147]
    | 4 => ![440467756695,127591090553,17386470705,408005147]
    | 5 => ![972853704091,93996261985,17356463743,594196269]
    | 7 => ![1058808568180,96322429319,18532663649,553288749]
    | 9 => ![917749098151,94218775729,17380705983,598022363]
    | 10 => ![1064830779651,95609052851,19755624678,511704525]
    | 12 => ![849604568180,94736135409,21196596523,648316611]
    | 13 => ![1234424541151,93996261985,17356463743,594196269]
    | 15 => ![995484965691,93996261985,17356463743,594196269]
    | 16 => ![953078828171,95576877623,17356463743,594196269]
    | 17 => ![1076556593791,93996261985,17356463743,594196269]
    | 18 => ![1021407368180,94140006769,21269927323,534530659]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127590310550,17385394993,135946600,2863339,100334165,3946792,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 103936882, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502177, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,127590310550,17385394993,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 103936882, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,127590310550,17385394993,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 103936882, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨53888,93887139874,16543105809,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 103936882, 103936882, 155454965, 169722927],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3379798, 3379798, 5055164, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6091269, 3794498, 3794498, 2480105, 2242506]⟩,
⟨49888,96217766742,13852064510,0,61995776,0,61995776,[113193052, 113193052, 113193052, 113193052, 113193052, 113193052, 113193052, 87936174, 125220209, 125220209, 83306066, 82117321, 154247399, 154247399, 154247399, 154247399, 82117321, 82117321, 82117321, 82117321, 67398165, 108391996, 105324298, 155714599, 170853807],[3472668, 3472668, 3472668, 3472668, 3472668, 3472668, 3472668, 4526563, 3122519, 3122519, 4793248, 4863947, 2500214, 2500214, 2500214, 2500214, 4863947, 4863947, 4863947, 4863947, 5969769, 3639597, 3746258, 2475782, 2225492]⟩,
⟨53272,93887139874,17379673281,0,61995776,0,61995776,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 103936882, 103936882, 155288516, 169722927],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 5241120, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6173429, 3794498, 3794498, 2482877, 2242506]⟩,
⟨58946,95503050106,19754578322,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 86419532, 162328579, 162328579, 162328579, 162328579, 86419532, 86419532, 86419532, 86419532, 67491953, 107025778, 106734692, 155732791, 170868862],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 4775774, 4608079, 2365641, 2365641, 2365641, 2365641, 4608079, 4608079, 4608079, 4608079, 5961256, 3687099, 3697220, 2475479, 2225310]⟩,
⟨51784,94511004182,14797997359,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 88526750, 160188558, 160188558, 160188558, 160188558, 88526750, 88526750, 88526750, 88526750, 64140145, 105129431, 108465732, 155082678, 170330797],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 5488412, 4496735, 2401278, 2401278, 2401278, 2401278, 4496735, 4496735, 4496735, 4496735, 6282377, 3753034, 3637033, 2486305, 2232383]⟩,
⟨46746,93887139874,12290316541,0,61995776,0,61995776,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101120587, 117270690, 117270690, 91873554, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70133112, 103936882, 103936882, 156245066, 169722927],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3913548, 3345092, 3345092, 4327699, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5724586, 3794498, 3794498, 2466948, 2242506]⟩,
⟨49416,93887139874,14170051382,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 117270690, 117270690, 80216818, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66412004, 103936882, 103936882, 155523325, 169722927],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 4800617, 3345092, 3345092, 4978792, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6059279, 3794498, 3794498, 2478967, 2242506]⟩,
⟨48940,95470820578,14343994459,0,61995776,0,61995776,[101889930, 101889930, 101889930, 101889930, 101889930, 101889930, 101889930, 79998532, 113917088, 113917088, 78148031, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65751598, 106964169, 103936882, 155395233, 169722927],[3881026, 3881026, 3881026, 3881026, 3881026, 3881026, 3881026, 4993892, 3447493, 3447493, 5121895, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6119221, 3689241, 3794498, 2481100, 2242506]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 117270690, 117270690, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 103936882, 103936882, 155768210, 169722927],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3345092, 3345092, 4741752, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5944681, 3794498, 3794498, 2474889, 2242506]⟩,
⟨50132,94031209662,14329620120,0,61995776,0,61995776,[109194658, 109194658, 109194658, 109194658, 109194658, 109194658, 109194658, 85128293, 121221816, 121221816, 81481450, 91963606, 172742449, 172742449, 172742449, 172742449, 91963606, 91963606, 91963606, 91963606, 66815704, 104212278, 108552207, 155601626, 170760304],[3611689, 3611689, 3611689, 3611689, 3611689, 3611689, 3611689, 4684873, 3234467, 3234467, 4901764, 4323150, 2202681, 2202681, 2202681, 2202681, 4323150, 4323150, 4323150, 4323150, 6022636, 3784922, 3634026, 2477663, 2226621]⟩,
⟨57995,114648608022,19327585096,0,61995776,0,61995776,[110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 86362010, 122978615, 122978615, 82283143, 84883409, 159443160, 159443160, 159443160, 159443160, 84883409, 84883409, 84883409, 84883409, 67071624, 109325215, 106231105, 155651264, 170801387],[3550606, 3550606, 3550606, 3550606, 3550606, 3550606, 3550606, 4611500, 3185280, 3185280, 4854085, 4699437, 2413691, 2413691, 2413691, 2413691, 4699437, 4699437, 4699437, 4699437, 5999408, 3607149, 3714729, 2476836, 2226125]⟩]
private theorem success : checkAll pk2_29_28_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_12_0 lg mn ≤ 101718300477480508 := by decide +kernel
theorem cert : Cert pk2_29_28_12_0 ![5000000000000,1490000000000,0,0] 101718300477480508 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_12_0 101718300477480508 ≤ 104165172662999319 := by decide +kernel
end pk2_29_28_12_0_v

namespace pk2_29_28_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165988811485,0,0,511247368],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112502033677,18419140053,0,724780647],
![0,0,0,0],
![0,0,0,0],
![1082115442592,77307778997,182144902,0],
![0,0,5861599085,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2334888814001,255932386867,71742455848,1655343155],
![4092688924308,142744142374,0,0],
![42869872125291,0,0,0],
![0,901709411838,33603672471,0],
![16790647291951,0,24004699152,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1037840568180,114649388025,19328672365,526454318]
  | some i => match i.val with
    | 1 => ![440467756695,127591090553,17386470705,408005147]
    | 3 => ![440467756695,127591090553,17386470705,408005147]
    | 4 => ![440467756695,127591090553,17386470705,408005147]
    | 5 => ![972853704091,93984744323,17356463742,594097582]
    | 7 => ![1048677038011,95738435903,18794415383,544090174]
    | 9 => ![917749098151,93984747323,17380705983,598022363]
    | 10 => ![1064830779651,95599410387,19755624678,511605838]
    | 12 => ![849604568180,94663746735,21196596169,648316611]
    | 13 => ![1234424541151,93984747323,17356463742,594097582]
    | 15 => ![995484965691,93984744323,17356463742,594097582]
    | 16 => ![953078828171,93984747323,17356463742,594097582]
    | 17 => ![1076556593791,93984744323,17356463742,594097582]
    | 18 => ![1025091768180,93984744323,21229390873,532503651]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127590310550,17385394993,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463911, 112196064, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,127590310550,17385394993,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,127590310550,17385394993,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833847, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,93887139874,16543105809,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 105740591, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70117104, 115463910, 112196064, 155454965, 169722927],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3379798, 3379798, 3731784, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5725860, 3395679, 3507332, 2480105, 2242506]⟩,
⟨49888,95642177318,13976764887,0,61995776,0,61995776,[112109950, 112109950, 112109950, 112109950, 112109950, 112109950, 112109950, 87175563, 124137107, 124137107, 109439650, 89345636, 167824911, 167824911, 167824911, 167824911, 89345636, 89345636, 89345636, 89345636, 71297932, 117209397, 113892150, 155683997, 170828478],[3510326, 3510326, 3510326, 3510326, 3510326, 3510326, 3510326, 4564979, 3152844, 3152844, 3603171, 4455376, 2274113, 2274113, 2274113, 2274113, 4455376, 4455376, 4455376, 4455376, 5631863, 3346809, 3448361, 2476291, 2225798]⟩,
⟨53272,93887139874,17379673281,0,61995776,0,61995776,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 103052297, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69258936, 115463911, 112196064, 155288516, 169722927],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 3831891, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5800874, 3395679, 3507332, 2482877, 2242506]⟩,
⟨58946,95503050106,19754578322,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 110227711, 92706294, 174137497, 174137497, 174137497, 174137497, 92706294, 92706294, 92706294, 92706294, 71549499, 117071027, 114993875, 155732791, 170868862],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 3575770, 4285639, 2185832, 2185832, 2185832, 2185832, 4285639, 4285639, 4285639, 4285639, 5611837, 3350683, 3410054, 2475479, 2225310]⟩,
⟨51784,94511004182,14797997359,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 99727843, 91308796, 184055884, 184055884, 184055884, 184055884, 91308796, 91308796, 91308796, 91308796, 68197691, 116084380, 116724914, 155082678, 170330797],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 3972422, 4356223, 2066041, 2066041, 2066041, 2066041, 4356223, 4356223, 4356223, 4356223, 5897199, 3378307, 3360373, 2486305, 2232383]⟩,
⟨46746,93887139874,12290316541,0,61995776,0,61995776,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101120587, 117270690, 117270690, 118501399, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 74190658, 115463911, 112196064, 156245066, 169722927],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3913548, 3345092, 3345092, 3310635, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5401592, 3395679, 3507332, 2466948, 2242506]⟩,
⟨49416,93887139874,14170051382,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 117270690, 117270690, 106844663, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70469550, 115463910, 112196064, 155523325, 169722927],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 4800617, 3345092, 3345092, 3693396, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5697804, 3395679, 3507332, 2478967, 2242506]⟩,
⟨48940,93887139874,14673417492,0,61995776,0,61995776,[101889930, 101889930, 101889930, 101889930, 101889930, 101889930, 101889930, 79998532, 113917088, 113917088, 104775875, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69809144, 115463911, 112196064, 155395233, 169722927],[3881026, 3881026, 3881026, 3881026, 3881026, 3881026, 3881026, 4993892, 3447493, 3447493, 3765326, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5750934, 3395679, 3507332, 2481100, 2242506]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 117270690, 117270690, 110799770, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 71732114, 115463910, 112196064, 155768210, 169722927],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3345092, 3345092, 3555880, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5597300, 3395679, 3507332, 2474889, 2242506]⟩,
⟨50132,93887139874,14361042953,0,61995776,0,61995776,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 108289041, 98104553, 184277470, 184277470, 184277470, 170456466, 98104553, 98104553, 98104553, 98104553, 70930630, 115463910, 116763587, 155612755, 170769515],[3597993, 3597993, 3597993, 3597993, 3597993, 3597993, 3597993, 4668422, 3223439, 3223439, 3643176, 4041042, 2063364, 2063364, 2063364, 2230291, 4041042, 4041042, 4041042, 4041042, 5661101, 3395679, 3359290, 2477478, 2226510]⟩,
⟨57995,114648608022,19327585096,0,61995776,0,61995776,[110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 86362010, 122978615, 122978615, 108910987, 91170171, 171252078, 171252078, 171252078, 171252078, 91170171, 91170171, 91170171, 91170171, 71129170, 117824956, 114490287, 155651264, 170801387],[3550606, 3550606, 3550606, 3550606, 3550606, 3550606, 3550606, 4611500, 3185280, 3185280, 3621552, 4363224, 2220682, 2220682, 2220682, 2220682, 4363224, 4363224, 4363224, 4363224, 5645297, 3329574, 3427564, 2476836, 2226125]⟩]
private theorem success : checkAll pk2_29_28_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_4_0 lg mn ≤ 103858948575519787 := by decide +kernel
theorem cert : Cert pk2_29_28_4_0 ![5000000000000,1490000000000,0,0] 103858948575519787 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_4_0 103858948575519787 ≤ 106305820761038598 := by decide +kernel
end pk2_29_28_4_0_v

namespace pk2_29_28_8_0_v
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
![399529043004,56874316879,0,92885916],
![0,0,5628599433,630430507],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2572847332752,310585875938,63192977286,1983763889],
![3490506966797,107709076224,0,0],
![43732597226555,0,0,0],
![0,704518872906,41887928718,0],
![16790647291951,203360905740,23209558299,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1496253653572,117139475511,18858678634,476695663]
  | some i => match i.val with
    | 1 => ![440467429085,121053098501,18861978427,406673145]
    | 3 => ![415725206354,121225540310,18861978427,431240375]
    | 4 => ![415725206354,121225540310,18861978427,431240375]
    | 5 => ![1429347420752,106369349910,18831971464,499311729]
    | 7 => ![1448792229852,106369349910,18831971464,492692835]
    | 9 => ![1329850979412,106591260556,18831971464,539799755]
    | 10 => ![1564293104772,106369349910,18831971464,466245237]
    | 12 => ![1379338159272,107290216258,20697527413,519086119]
    | 13 => ![1850476597532,106369349910,18831971464,466245237]
    | 15 => ![1485476988452,106369349910,18831971464,480328027]
    | 16 => ![1651501261032,108307685428,19881815164,429016279]
    | 17 => ![1604608267332,107109980790,19317300064,442536222]
    | 18 => ![1736394938941,109989494290,23367307013,406574003]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103705392, 103364560, 154422962, 169722927],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 6219425, 5103176, 3654464, 3654464, 3654464, 3654464, 5103176, 5103176, 5103176, 5103176, 6644448, 3804283, 3818691, 2497291, 2242506]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956849, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 103358206, 103364560, 154348225, 169722927],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3818959, 3818691, 2498535, 2242506]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 103358206, 103364560, 154348225, 169722927],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3818959, 3818691, 2498535, 2242506]⟩,
⟨53888,106260227800,13798329907,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 103936882, 103364560, 155937980, 169722927],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3677275, 3373284, 3373284, 4461612, 4524036, 2591566, 2591566, 2591566, 2591566, 4524036, 4524036, 4524036, 4524036, 5865235, 3794498, 3818691, 2472062, 2242506]⟩,
⟨49888,106260227800,11676384022,0,61995776,0,61995776,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986220, 87986220, 87986220, 68852676, 103936882, 103364560, 155996715, 169722927],[3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3626518, 3329001, 3329001, 4413700, 4524036, 2565228, 2565228, 2565228, 2565228, 4524036, 4524036, 4524036, 4524036, 5837749, 3794498, 3818691, 2471084, 2242506]⟩,
⟨53272,106260227800,14771266645,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986221, 87986221, 67000355, 103936882, 103364560, 155637441, 169722927],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 4730079, 4524036, 2759647, 2759647, 2759647, 2759647, 4524036, 4524036, 4524036, 4524036, 6005876, 3794498, 3818691, 2477067, 2242506]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 103936882, 103364560, 156345597, 169722927],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3608605, 3065958, 3065958, 4138227, 4524036, 2408778, 2408778, 2408778, 2408778, 4524036, 4524036, 4524036, 4524036, 5683327, 3794498, 3818691, 2465274, 2242506]⟩,
⟨51784,107182871207,11970633882,0,61995776,0,61995776,[112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 103553878, 112196002, 112196002, 86782452, 94698049, 144693891, 144693891, 144693891, 144693891, 94698049, 94698049, 94698049, 94698049, 67771040, 105700562, 105564900, 155786922, 170913664],[3507334, 3507334, 3507334, 3507334, 3507334, 3507334, 3507334, 3810688, 3507334, 3507334, 4586494, 4185042, 2671253, 2671253, 2671253, 2671253, 4185042, 4185042, 4185042, 4185042, 5935924, 3733176, 3737893, 2474577, 2224769]⟩,
⟨46746,106260227800,9622799577,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986220, 75108275, 103936882, 103364560, 157210043, 169722927],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3608605, 3065958, 3065958, 3591787, 4524036, 2316635, 2316635, 2316635, 2316635, 4524036, 4524036, 4524036, 4524036, 5332163, 3794498, 3818691, 2450879, 2242506]⟩,
⟨49416,106260227800,11504899375,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109283336, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986220, 87986220, 87986220, 69423985, 103936882, 103364560, 156107525, 169722927],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3608605, 3245455, 3245455, 4323309, 4524036, 2515537, 2515537, 2515537, 2515537, 4524036, 4524036, 4524036, 4524036, 5785893, 3794498, 3818691, 2469238, 2242506]⟩,
⟨48940,108202303795,11695705689,0,61995776,0,61995776,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 107649261, 104602583, 156609018, 170889420],[2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 3157060, 2898754, 2898754, 3958382, 4333301, 2290652, 2290652, 2290652, 2290652, 4333301, 4333301, 4333301, 4333301, 5575216, 3665421, 3771352, 2460887, 2225062]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 116942536, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 105355372, 103936882, 156467373, 170262181],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3354280, 2982514, 2982514, 4055087, 4435861, 2354170, 2354170, 2354170, 2354170, 4435861, 4435861, 4435861, 4435861, 5633348, 3745178, 3794498, 2463246, 2233526]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 104301572, 173737043, 173737043, 173737043, 173737043, 104301572, 104301572, 104301572, 104301572, 73331629, 110870295, 108713225, 156865447, 171806306],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 3785296, 3781818, 2190669, 2190669, 2190669, 2190669, 3781818, 3781818, 3781818, 3781818, 5469974, 3553428, 3628428, 2456617, 2213988]⟩,
⟨57995,117138695508,18857591365,0,61995776,0,61995776,[121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 112331328, 121705977, 121705977, 92486210, 87986220, 154203866, 154203866, 154203866, 154203866, 87986220, 87986220, 87986220, 87986220, 69591816, 106375178, 103364560, 156140077, 169722927],[3220912, 3220912, 3220912, 3220912, 3220912, 3220912, 3220912, 3502629, 3220912, 3220912, 4296755, 4524036, 2500939, 2500939, 2500939, 2500939, 4524036, 4524036, 4524036, 4524036, 5770660, 3709720, 3818691, 2468696, 2242506]⟩]
private theorem success : checkAll pk2_29_28_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_8_0 lg mn ≤ 106550951660810546 := by decide +kernel
theorem cert : Cert pk2_29_28_8_0 ![5000000000000,1490000000000,0,0] 106550951660810546 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_8_0 106550951660810546 ≤ 108997823846329357 := by decide +kernel
end pk2_29_28_8_0_v

namespace pk2_29_29_0_0_v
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
![960615374436,81111877189,1465120041,0],
![0,0,5911199228,638102420],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272304145073,259477716589,68934372844,1808692110],
![4092688924308,141156696559,0,0],
![0,0,0,0],
![42869872125291,698250816519,34398813324,0],
![16790647291951,203458595319,23209558299,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394321934872,103809185279,18831971464,512814471]
  | some i => match i.val with
    | 1 => ![440467429085,121053098501,18861978427,406673145]
    | 3 => ![415725206354,122091639840,18861978427,431240375]
    | 4 => ![415725206354,122091639840,18861978427,431240375]
    | 5 => ![1429347420752,104137327143,18831971464,499246719]
    | 7 => ![1448792229852,104181321455,18831971464,498311063]
    | 9 => ![1329850979412,104140303166,18831971464,539799755]
    | 10 => ![1564293104772,106275429295,18831971464,463187290]
    | 12 => ![1446249338941,104485650647,20935874771,493549903]
    | 13 => ![1850476597532,103927946329,18831971464,503765455]
    | 15 => ![1485476988452,105026666597,18831971464,480328027]
    | 16 => ![1651501261032,108043241379,19881815164,429016279]
    | 17 => ![1604608267332,107017083970,19317300064,442430884]
    | 18 => ![1736394938941,109980021259,24991984275,406574003]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 115463910, 112196064, 154422962, 169722927],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 4314944, 4731234, 2510938, 2510938, 2510938, 2510938, 4731234, 4731234, 4731234, 4731234, 6215008, 3395679, 3507332, 2497291, 2242506]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,104120602478,14272972297,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 116594897, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72607400, 115463910, 112196064, 155937980, 169722927],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3677275, 3373284, 3373284, 3364014, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5527625, 3395679, 3507332, 2472062, 2242506]⟩,
⟨49888,104164620824,12130393371,0,61995776,0,61995776,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 117543516, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 72910222, 115463910, 112196064, 155996715, 169722927],[3366962, 3366962, 3366962, 3366962, 3366962, 3366962, 3366962, 3626518, 3329001, 3329001, 3337454, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5503519, 3395679, 3507332, 2471084, 2242506]⟩,
⟨53272,103809270410,15287960098,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 111740941, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71057901, 115463910, 112196064, 155637441, 169722927],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 3523156, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5650970, 3395679, 3507332, 2477067, 2242506]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 123178265, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 74708968, 115463910, 112196064, 156345597, 169722927],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3340369, 3065958, 3065958, 3179690, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5360333, 3395679, 3507332, 2465274, 2242506]⟩,
⟨51784,104388589030,12594097761,0,61995776,0,61995776,[117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 108577229, 117638579, 117638579, 117419459, 101842175, 191298138, 191298138, 191298138, 191298138, 101842175, 101842175, 101842175, 101842175, 72870620, 116137234, 114677474, 155989033, 171080942],[3334792, 3334792, 3334792, 3334792, 3334792, 3334792, 3334792, 3633156, 3334792, 3334792, 3340927, 3883045, 1978570, 1978570, 1978570, 1978570, 3883045, 3883045, 3883045, 3883045, 5506671, 3376827, 3421055, 2471212, 2222748]⟩,
⟨46746,103908040080,10129908286,0,61995776,0,61995776,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240336, 127240336, 137139796, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 79165821, 115463910, 112196064, 157210043, 169722927],[3403816, 3403816, 3403816, 3403816, 3403816, 3403816, 3403816, 3704691, 3065958, 3065958, 2837137, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5051492, 3395679, 3507332, 2450879, 2242506]⟩,
⟨49416,105010563687,11774075901,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 119333200, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 73481531, 115463910, 112196064, 156107525, 169722927],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3530760, 3245455, 3245455, 3287345, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5458041, 3395679, 3507332, 2469238, 2242506]⟩,
⟨48940,108028863112,11731783261,0,61995776,0,61995776,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 127432728, 98049399, 184173871, 184173871, 184173871, 184173871, 98049399, 98049399, 98049399, 98049399, 76067094, 116737993, 113434087, 156609018, 170889420],[2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 3157060, 2898754, 2898754, 3060572, 4043374, 2064615, 2064615, 2064615, 2064615, 4043374, 4043374, 4043374, 4043374, 5265839, 3360007, 3464287, 2460887, 2225062]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 120466049, 130519585, 130519585, 125145046, 96018769, 180359580, 180359580, 180359580, 180359580, 96018769, 96018769, 96018769, 96018769, 75336811, 116052902, 112768386, 156467373, 170262181],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3255628, 2982514, 2982514, 3124623, 4129213, 2110683, 2110683, 2110683, 2110683, 4129213, 4129213, 4129213, 4129213, 5316354, 3379189, 3487433, 2463246, 2233526]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 131574278, 116432497, 218704285, 218704285, 218704285, 202924354, 116432497, 116432497, 116432497, 116432497, 77389175, 121606060, 119460622, 156865447, 171806306],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 2959353, 3368560, 1708207, 1708207, 1708207, 1838152, 3368560, 3368560, 3368560, 3368560, 5174387, 3223709, 3283778, 2456617, 2213988]⟩,
⟨51867,103711580830,16957365854,0,61995776,0,61995776,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 114886177, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 72061936, 115463910, 112196064, 155832182, 169722927],[3464958, 3464958, 3464958, 3464958, 3464958, 3464958, 3464958, 3794498, 3464958, 3464958, 3413799, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5571045, 3395679, 3507332, 2473824, 2242506]⟩]
private theorem success : checkAll pk2_29_29_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_0_0 lg mn ≤ 107157286142952043 := by decide +kernel
theorem cert : Cert pk2_29_29_0_0 ![5000000000000,1490000000000,0,0] 107157286142952043 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_0_0 107157286142952043 ≤ 109532327597629490 := by decide +kernel
end pk2_29_29_0_0_v

namespace pk2_29_29_12_0_v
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
![536297891832,38926849916,4576190849,5237083],
![0,16005840221,0,726868499],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620163221008,297921307598,66486388994,223589942],
![3490506966797,119970961911,0,1564481265],
![43732597226555,0,0,0],
![0,704977033184,40608292923,0],
![16790647291951,202902745462,24003865390,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960284680131,102964517903,17100209986,569573063]
  | some i => match i.val with
    | 1 => ![440467756695,128832512484,17106304006,408005147]
    | 3 => ![440467756695,128832512484,17106304006,408005147]
    | 4 => ![440467756695,128832512484,17106304006,408005147]
    | 5 => ![972853704091,94218344631,17076297044,561241107]
    | 7 => ![1047917917431,96390779751,18360353607,519946591]
    | 9 => ![917749098151,95322664469,17100539285,598022363]
    | 10 => ![1064830779651,99418893596,18889187285,510642423]
    | 12 => ![849604568180,98768897182,20530231969,648316611]
    | 13 => ![1234759573871,93996261983,17076297044,505289850]
    | 15 => ![995484965691,94046678351,17076297044,548791199]
    | 16 => ![966371880351,95576877621,17076297044,565501879]
    | 17 => ![1076556593791,93996261983,17101068729,505289850]
    | 18 => ![1020028168180,94193856423,21098823601,535289307]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 103936882, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502177, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 103936882, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975814, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 103936882, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502177, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨53888,93887139874,16543105809,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 103936882, 103936882, 155454965, 169722927],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3398094, 3398094, 5055164, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6091269, 3794498, 3794498, 2480105, 2242506]⟩,
⟨49888,96286242075,13837229456,0,61995776,0,61995776,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 82774772, 82505295, 154976162, 154976162, 154976162, 154976162, 82505295, 82505295, 82505295, 82505295, 67228564, 108522890, 105451487, 155681704, 170826580],[3513148, 3513148, 3513148, 3513148, 3513148, 3513148, 3513148, 4567858, 3155116, 3155116, 4824846, 4840873, 2488079, 2488079, 2488079, 2488079, 4840873, 4840873, 4840873, 4840873, 5985163, 3635046, 3741836, 2476329, 2225821]⟩,
⟨53272,95216122534,17099506583,0,61995776,0,61995776,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 106477301, 103936882, 155288516, 169722927],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 5241120, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6173429, 3706169, 3794498, 2482877, 2242506]⟩,
⟨58946,99418113593,18888140929,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 84310644, 158367291, 158367291, 158367291, 158367291, 84310644, 84310644, 84310644, 84310644, 67491953, 109131976, 106043335, 155732791, 170868862],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 4775774, 4733502, 2431607, 2431607, 2431607, 2431607, 4733502, 4733502, 4733502, 4733502, 5961256, 3613868, 3721258, 2475479, 2225310]⟩,
⟨51784,97522022397,14126175052,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 88526750, 160188558, 160188558, 160188558, 160188558, 88526750, 88526750, 88526750, 88526750, 64140145, 106770044, 108010310, 155082678, 170330797],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 5488412, 4496735, 2401278, 2401278, 2401278, 2401278, 4496735, 4496735, 4496735, 4496735, 6282377, 3695991, 3652868, 2486305, 2232383]⟩,
⟨46746,93887139874,12290316541,0,61995776,0,61995776,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 91889896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70138328, 103936882, 103936882, 156246078, 169722927],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3912485, 3398094, 3398094, 4326873, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5724171, 3794498, 3794498, 2466931, 2242506]⟩,
⟨49416,93887139874,14170051382,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 80216818, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66412004, 103936882, 103936882, 155523325, 169722927],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 4800617, 3398094, 3398094, 4978792, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6059279, 3794498, 3794498, 2478967, 2242506]⟩,
⟨48940,95470820578,14343994459,0,61995776,0,61995776,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 78796525, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65958612, 106964169, 103936882, 155435386, 169722927],[3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 4930607, 3399200, 3399200, 5077037, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6100431, 3689241, 3794498, 2480431, 2242506]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 103936882, 103936882, 155768210, 169722927],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3398094, 3398094, 4741752, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5944681, 3794498, 3794498, 2474889, 2242506]⟩,
⟨50132,94085138959,14317857687,0,61995776,0,61995776,[109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 85024750, 121074371, 121074371, 81414166, 92355918, 173479360, 173479360, 173479360, 173479360, 92355918, 92355918, 92355918, 92355918, 66794225, 104315367, 108680819, 155597460, 170756856],[3616815, 3616815, 3616815, 3616815, 3616815, 3616815, 3616815, 4691031, 3238596, 3238596, 4905766, 4303336, 2193781, 2193781, 2193781, 2193781, 4303336, 4303336, 4303336, 4303336, 6024586, 3781338, 3629555, 2477732, 2226663]⟩,
⟨51867,102963737900,17099156421,0,61995776,0,61995776,[102660274, 102660273, 102660274, 102660274, 102660274, 102660274, 102660274, 80539507, 114687431, 114687431, 78499567, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65863816, 106964169, 103936882, 155416999, 169722927],[3848462, 3848462, 3848462, 3848462, 3848462, 3848462, 3848462, 4957785, 3420709, 3420709, 5097579, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6109035, 3689241, 3794498, 2480737, 2242506]⟩]
private theorem success : checkAll pk2_29_29_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_12_0 lg mn ≤ 99301822797205353 := by decide +kernel
theorem cert : Cert pk2_29_29_12_0 ![5000000000000,1490000000000,0,0] 99301822797205353 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_12_0 99301822797205353 ≤ 101676864251882800 := by decide +kernel
end pk2_29_29_12_0_v

namespace pk2_29_29_13_0_v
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
![2620163221008,297921307598,0,223589942],
![3490506966796,119970961911,66486388994,1473450060],
![43732597226555,0,0,91031206],
![0,907879778645,64612158312,0],
![16790647291951,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036033856612,93996261984,17076297045,526484195]
  | some i => match i.val with
    | 1 => ![440467756697,128832512484,17106304006,408005147]
    | 3 => ![440467756697,128832512484,17106304006,408005147]
    | 4 => ![440467756697,128832512484,17106304006,408005147]
    | 5 => ![972853704092,93996261984,17076297045,561241107]
    | 7 => ![1047917917432,96390779752,18360353607,519946591]
    | 9 => ![917749098152,95322664470,17100539285,598022363]
    | 10 => ![1064830779652,99418893596,18889187285,510642423]
    | 12 => ![849604568181,98768897183,20034314785,648316611]
    | 13 => ![1234759573872,93996261984,17076297045,505289850]
    | 15 => ![995484965692,93996261984,17076297045,548791199]
    | 16 => ![966371880352,95576877622,17076297045,565501879]
    | 17 => ![1076556593792,93996261984,17101068729,505289850]
    | 18 => ![1020028168181,94193856424,21098823601,535289307]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 103936882, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,128831732481,17105228294,135946601,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 103936882, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,128831732481,17105228294,135946601,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975814, 76861004, 76861004, 61237961, 74161393, 134194540, 134194540, 134194540, 134194540, 74161393, 74161393, 74161393, 74161393, 60353500, 103358206, 103936882, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502177, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨53888,93887139874,16543105809,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 103936882, 103936882, 155454965, 169722927],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3398094, 3398094, 5055164, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6091269, 3794498, 3794498, 2480105, 2242506]⟩,
⟨49888,96286242075,13837229456,0,61995776,0,61995776,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 82774772, 82505295, 154976162, 154976162, 154976162, 154976162, 82505295, 82505295, 82505295, 82505295, 67228564, 108522890, 105451487, 155681704, 170826580],[3513148, 3513148, 3513148, 3513148, 3513148, 3513148, 3513148, 4567858, 3155116, 3155116, 4824846, 4840873, 2488079, 2488079, 2488079, 2488079, 4840873, 4840873, 4840873, 4840873, 5985163, 3635046, 3741836, 2476329, 2225821]⟩,
⟨53272,95216122534,17099506583,0,61995776,0,61995776,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 106477301, 103936882, 155288516, 169722927],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 5241120, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6173429, 3706169, 3794498, 2482877, 2242506]⟩,
⟨58946,99418113593,18888140929,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 84310644, 158367291, 158367291, 158367291, 158367291, 84310644, 84310644, 84310644, 84310644, 67491953, 109131976, 106043335, 155732791, 170868862],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 4775774, 4733502, 2431607, 2431607, 2431607, 2431607, 4733502, 4733502, 4733502, 4733502, 5961256, 3613868, 3721258, 2475479, 2225310]⟩,
⟨51784,97522022397,14126175052,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 88526750, 160188558, 160188558, 160188558, 160188558, 88526750, 88526750, 88526750, 88526750, 64140145, 106770044, 107425502, 155082678, 170330797],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 5488412, 4496735, 2401278, 2401278, 2401278, 2401278, 4496735, 4496735, 4496735, 4496735, 6282377, 3695991, 3673201, 2486305, 2232383]⟩,
⟨46746,93887139874,12290316541,0,61995776,0,61995776,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 91889896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70138328, 103936882, 103936882, 156246078, 169722927],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3912485, 3398094, 3398094, 4326873, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5724171, 3794498, 3794498, 2466931, 2242506]⟩,
⟨49416,93887139874,14170051382,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 80216818, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66412004, 103936882, 103936882, 155523325, 169722927],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 4800617, 3398094, 3398094, 4978792, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6059279, 3794498, 3794498, 2478967, 2242506]⟩,
⟨48940,95470820578,14343994459,0,61995776,0,61995776,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 78796525, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65958612, 106964169, 103936882, 155435386, 169722927],[3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 4930607, 3399200, 3399200, 5077037, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6100431, 3689241, 3794498, 2480431, 2242506]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 103936882, 103936882, 155768210, 169722927],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3398094, 3398094, 4741752, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5944681, 3794498, 3794498, 2474889, 2242506]⟩,
⟨50132,94085138959,14317857687,0,61995776,0,61995776,[109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 85024750, 121074371, 121074371, 81414166, 92355918, 173479360, 173479360, 173479360, 173479360, 92355918, 92355918, 92355918, 92355918, 66794225, 104315367, 108680819, 155597460, 170756856],[3616815, 3616815, 3616815, 3616815, 3616815, 3616815, 3616815, 4691031, 3238596, 3238596, 4905766, 4303336, 2193781, 2193781, 2193781, 2193781, 4303336, 4303336, 4303336, 4303336, 6024586, 3781338, 3629555, 2477732, 2226663]⟩,
⟨45067,93887139874,13881537132,0,61995776,0,61995776,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 82195011, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67043490, 103936882, 103936882, 155645807, 169722927],[3557321, 3557321, 3557321, 3557321, 3557321, 3557321, 3557321, 4619566, 3398094, 3398094, 4859326, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6001961, 3794498, 3794498, 2476927, 2242506]⟩]
private theorem success : checkAll pk2_29_29_13_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_13_0 lg mn ≤ 98417079777721729 := by decide +kernel
theorem cert : Cert pk2_29_29_13_0 ![5000000000000,1490000000000,0,0] 98417079777721729 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_13_0 98417079777721729 ≤ 100763520223382706 := by decide +kernel
end pk2_29_29_13_0_v

namespace pk2_29_29_16_0_v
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
![960615374436,81111877189,7376319269,0],
![0,0,0,638102420],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272304145073,400634413147,68934372844,330791090],
![4092688924308,0,0,1305078941],
![40782397446694,0,0,172822080],
![0,901709411838,29203141436,0],
![16133335159506,0,22229459862,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394321950849,103809185280,18831971489,512814471]
  | some i => match i.val with
    | 1 => ![440467445062,121053098501,18861978427,406673145]
    | 3 => ![415725217396,121053098501,18861978427,431240375]
    | 4 => ![415725217396,121053098501,18861978427,431240375]
    | 5 => ![1429347436729,104137327143,18831971489,499665892]
    | 7 => ![1448792245829,104181321455,18831971489,498311063]
    | 9 => ![1329850995389,103830596521,18831971489,539799755]
    | 10 => ![1564293120749,106275429295,18831971489,463187290]
    | 12 => ![1446249349983,104485650648,20935858637,493840680]
    | 13 => ![1850476613509,103927946329,18831971489,503765455]
    | 15 => ![1485477004429,105026666597,18831971489,480328027]
    | 16 => ![1651501277009,108043241379,19881815189,429016279]
    | 17 => ![1604608283309,107017083970,19317300089,442430883]
    | 18 => ![1736394949983,109980021260,24991968141,406574003]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 115463911, 112196064, 148117535, 162860960],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 4314944, 4731234, 2510938, 2510938, 2510938, 2510938, 4731234, 4731234, 4731234, 4731234, 6215008, 3395679, 3507332, 2602293, 2356776]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 148042798, 162860960],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 148042798, 162860960],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨53888,104120602478,14272972297,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 116594897, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72607400, 115463911, 112196064, 149632553, 162860960],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3677275, 3373284, 3373284, 3364014, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5527625, 3395679, 3507332, 2577064, 2356776]⟩,
⟨49888,104164620824,12130393371,0,61995776,0,61995776,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 117543516, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72910222, 115463911, 112196064, 149691288, 162860960],[3366962, 3366962, 3366962, 3366962, 3366962, 3366962, 3366962, 3626518, 3329001, 3329001, 3337454, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5503519, 3395679, 3507332, 2576086, 2356776]⟩,
⟨53272,103809270410,15287960098,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 111740941, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 71057901, 115463911, 112196064, 149332014, 162860960],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 3523156, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5650970, 3395679, 3507332, 2582068, 2356776]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 123178265, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 74708968, 115463911, 112196064, 150040170, 162860960],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3340369, 3065958, 3065958, 3179690, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5360333, 3395679, 3507332, 2570276, 2356776]⟩,
⟨51784,104388589030,12594097761,0,61995776,0,61995776,[117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 108577229, 117638579, 117638579, 117419459, 101842175, 191298138, 191298138, 191298138, 191298138, 101842175, 101842175, 101842175, 101842175, 72870620, 116137234, 114677474, 149683606, 164218975],[3334792, 3334792, 3334792, 3334792, 3334792, 3334792, 3334792, 3633156, 3334792, 3334792, 3340927, 3883045, 1978570, 1978570, 1978570, 1978570, 3883045, 3883045, 3883045, 3883045, 5506671, 3376827, 3421055, 2576214, 2334161]⟩,
⟨46746,103908040080,10129908286,0,61995776,0,61995776,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240336, 127240336, 137139796, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 79165821, 115463911, 112196064, 150904616, 162860960],[3403816, 3403816, 3403816, 3403816, 3403816, 3403816, 3403816, 3704691, 3065958, 3065958, 2837137, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5051492, 3395679, 3507332, 2555881, 2356776]⟩,
⟨49416,105010563687,11774075901,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 119333200, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73481531, 115463910, 112196064, 149802098, 162860960],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3530760, 3245455, 3245455, 3287345, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5458041, 3395679, 3507332, 2574240, 2356776]⟩,
⟨48940,108028863112,11731783261,0,61995776,0,61995776,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 127432728, 98049399, 184173871, 184173871, 184173871, 184173871, 98049399, 98049399, 98049399, 98049399, 76067094, 116737993, 113434087, 150303591, 164027453],[2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 3157060, 2898754, 2898754, 3060572, 4043374, 2064615, 2064615, 2064615, 2064615, 4043374, 4043374, 4043374, 4043374, 5265839, 3360007, 3464287, 2565889, 2337351]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519585, 130519584, 130519584, 130519584, 130519584, 130519585, 120466049, 130519585, 130519585, 125145046, 96018769, 180359580, 180359580, 180359580, 180359580, 96018769, 96018769, 96018769, 96018769, 75336811, 116052902, 112768386, 150161946, 163400214],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3255628, 2982514, 2982514, 3124623, 4129213, 2110683, 2110683, 2110683, 2110683, 4129213, 4129213, 4129213, 4129213, 5316354, 3379189, 3487433, 2568248, 2347796]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 131574278, 116432497, 218704285, 218704285, 202924354, 202924354, 116432497, 116432497, 116432497, 116432497, 77389175, 121606060, 119460622, 150560020, 164944339],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 2959353, 3368560, 1708207, 1708207, 1838152, 1838152, 3368560, 3368560, 3368560, 3368560, 5174387, 3223709, 3283778, 2561619, 2322082]⟩,
⟨51867,103711580830,16957365854,0,61995776,0,61995776,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 114886177, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72061936, 115463910, 112196064, 149526755, 162860960],[3464958, 3464958, 3464958, 3464958, 3464958, 3464958, 3464958, 3794498, 3464958, 3464958, 3413799, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5571045, 3395679, 3507332, 2578826, 2356776]⟩]
private theorem success : checkAll pk2_29_29_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_16_0 lg mn ≤ 105049477268787155 := by decide +kernel
theorem cert : Cert pk2_29_29_16_0 ![5000000000000,1490000000000,0,0] 105049477268787155 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_16_0 105049477268787155 ≤ 107424518723464602 := by decide +kernel
end pk2_29_29_16_0_v

namespace pk2_29_29_17_0_v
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
![960615374436,25832733041,7376319269,0],
![0,54827799451,0,638102420],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272304145072,400634413147,0,1635870030],
![4092688924309,0,68934372844,0],
![40782397446694,0,0,172822080],
![0,714549041841,51432601297,0],
![16133335159506,187160369998,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1281212322309,106605424694,18831971490,560158339]
  | some i => match i.val with
    | 1 => ![440467445062,121053098501,18861978427,406673145]
    | 3 => ![415725217396,121053098501,18861978427,431240375]
    | 4 => ![415725217396,121053098501,18861978427,431240375]
    | 5 => ![1429347436729,106357832249,18831971490,499246719]
    | 7 => ![1448792245829,106357835249,18831971490,492692835]
    | 9 => ![1329850995389,106357835249,18831971490,539799755]
    | 10 => ![1564293120749,106357832249,18831971490,463187290]
    | 12 => ![1392663749983,106723690113,21518187021,513508591]
    | 13 => ![1850476613509,106357832249,18831971490,463187290]
    | 15 => ![1485477004429,106357832249,18831971490,480328027]
    | 16 => ![1651501277009,108145368456,19881815190,429016279]
    | 17 => ![1604608283309,107020272982,19317300090,442430884]
    | 18 => ![1736394949983,109982085249,24991968141,406574003]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 115463910, 112196064, 148117535, 162860960],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 4314944, 4731234, 2510938, 2510938, 2510938, 2510938, 4731234, 4731234, 4731234, 4731234, 6215008, 3395679, 3507332, 2602293, 2356776]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 148042798, 162860960],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 148042798, 162860960],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨53888,106260227800,13798329907,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 116594897, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72607400, 115463910, 112196064, 149632553, 162860960],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3677275, 3373284, 3373284, 3364014, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5527625, 3395679, 3507332, 2577064, 2356776]⟩,
⟨49888,106260227800,11676384022,0,61995776,0,61995776,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 117543516, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72910222, 115463911, 112196064, 149691288, 162860960],[3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3626518, 3329001, 3329001, 3337454, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5503519, 3395679, 3507332, 2576086, 2356776]⟩,
⟨53272,106260227800,14771266645,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 111740941, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 71057901, 115463911, 112196064, 149332014, 162860960],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 3523156, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5650970, 3395679, 3507332, 2582068, 2356776]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109870896, 127240336, 127240336, 123178265, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 74708968, 115463910, 112196064, 150040170, 162860960],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3588176, 3065958, 3065958, 3179690, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5360333, 3395679, 3507332, 2570276, 2356776]⟩,
⟨51784,106626381464,12094798598,0,61995776,0,61995776,[113279908, 113279908, 113279908, 113279908, 113279908, 113279908, 113279908, 104554293, 113279908, 113279908, 114805277, 103936882, 191416834, 191416834, 191416834, 191416834, 103936882, 103936882, 103936882, 103936882, 72036111, 115828072, 115364182, 149521746, 164085011],[3469648, 3469648, 3469648, 3469648, 3469648, 3469648, 3469648, 3773031, 3469648, 3469648, 3416612, 3794498, 1977137, 1977137, 1977137, 1977137, 3794498, 3794498, 3794498, 3794498, 5573101, 3385483, 3398472, 2578909, 2336392]⟩,
⟨46746,106260227800,9622799577,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109870896, 127240336, 127240336, 137139796, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 79165821, 115463910, 112196064, 150904616, 162860960],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3588176, 3065958, 3065958, 2837137, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5051492, 3395679, 3507332, 2555881, 2356776]⟩,
⟨49416,106260227800,11504899375,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109870896, 120829392, 120829392, 119333200, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73481531, 115463910, 112196064, 149802098, 162860960],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3588176, 3245455, 3245455, 3287345, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5458041, 3395679, 3507332, 2574240, 2356776]⟩,
⟨48940,108128397050,11711079106,0,61995776,0,61995776,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 127432728, 98049399, 184173871, 184173871, 184173871, 184173871, 98049399, 98049399, 98049399, 98049399, 76067094, 116737993, 113434087, 150303591, 164027453],[2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 3157060, 2898754, 2898754, 3060572, 4043374, 2064615, 2064615, 2064615, 2064615, 4043374, 4043374, 4043374, 4043374, 5265839, 3360007, 3464287, 2565889, 2337351]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 117211411, 130519585, 130519585, 125145046, 96018769, 180359580, 180359580, 180359580, 180359580, 96018769, 96018769, 96018769, 96018769, 75336811, 116052902, 112768386, 150161946, 163400214],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3346752, 2982514, 2982514, 3124623, 4129213, 2110683, 2110683, 2110683, 2110683, 4129213, 4129213, 4129213, 4129213, 5316354, 3379189, 3487433, 2568248, 2347796]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 131574278, 116432497, 218704285, 218704285, 218704285, 218704285, 116432497, 116432497, 116432497, 116432497, 77389175, 119071283, 119460622, 150560020, 164944339],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 2959353, 3368560, 1708207, 1708207, 1708207, 1708207, 3368560, 3368560, 3368560, 3368560, 5174387, 3294679, 3283778, 2561619, 2322082]⟩,
⟨45067,106260227800,11520359996,0,61995776,0,61995776,[104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 96187069, 104214393, 104214393, 109368091, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70300431, 115463910, 112196064, 149185096, 162860960],[3784849, 3784849, 3784849, 3784849, 3784849, 3784849, 3784849, 4122098, 3784849, 3784849, 3605659, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5711267, 3395679, 3507332, 2584515, 2356776]⟩]
private theorem success : checkAll pk2_29_29_17_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_17_0 lg mn ≤ 104765582117667912 := by decide +kernel
theorem cert : Cert pk2_29_29_17_0 ![5000000000000,1490000000000,0,0] 104765582117667912 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_17_0 104765582117667912 ≤ 107112022563328889 := by decide +kernel
end pk2_29_29_17_0_v

namespace pk2_29_29_1_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487318132587,0,0,378820374],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,735414726,0,68121618],
![0,0,0,0],
![0,0,0,0],
![960615374436,80660532491,7376319269,0],
![0,0,0,638102420],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272304145073,262026363558,0,330791090],
![4092688924308,138608049590,68934372844,1305078941],
![0,0,0,172822080],
![42869872125291,698717387484,57608371622,0],
![16790647291951,202992024355,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1281212306332,106591397931,18831971465,560158339]
  | some i => match i.val with
    | 1 => ![440467429085,121053098501,18861978427,406673145]
    | 3 => ![415725206354,122091639841,18861978427,431240375]
    | 4 => ![415725206354,122091639841,18861978427,431240375]
    | 5 => ![1429347420752,106357832249,18831971465,499665892]
    | 7 => ![1448792229852,106357835249,18831971465,492964424]
    | 9 => ![1329850979412,106357835249,18831971465,539799755]
    | 10 => ![1564293104772,106357832249,18831971465,463187290]
    | 12 => ![1391105738941,106788757387,21602764867,514160679]
    | 13 => ![1850476597532,106357832249,18831971465,463187290]
    | 15 => ![1485476988452,106357835249,18831971465,480328027]
    | 16 => ![1651501261032,108145368456,19881815165,429016279]
    | 17 => ![1604608267332,107020272982,19317300065,442430883]
    | 18 => ![1736394938941,109982085249,24991984275,406574003]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 115463910, 112196064, 154422962, 169722927],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 4314944, 4731234, 2510938, 2510938, 2510938, 2510938, 4731234, 4731234, 4731234, 4731234, 6215008, 3395679, 3507332, 2497291, 2242506]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,106260227800,13798329907,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 116594897, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72607400, 115463910, 112196064, 155937980, 169722927],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3677275, 3373284, 3373284, 3364014, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5527625, 3395679, 3507332, 2472062, 2242506]⟩,
⟨49888,106260227800,11676384022,0,61995776,0,61995776,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 117543516, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72910222, 115463911, 112196064, 155996715, 169722927],[3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3626518, 3329001, 3329001, 3337454, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5503519, 3395679, 3507332, 2471084, 2242506]⟩,
⟨53272,106260227800,14771266645,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 111740941, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71057901, 115463911, 112196064, 155637441, 169722927],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 3523156, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5650970, 3395679, 3507332, 2477067, 2242506]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109870896, 127240336, 127240336, 123178265, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 74708968, 115463910, 112196064, 156345597, 169722927],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3588176, 3065958, 3065958, 3179690, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5360333, 3395679, 3507332, 2465274, 2242506]⟩,
⟨51784,106691445693,12080281383,0,61995776,0,61995776,[113153179, 113153179, 113153179, 113153179, 113153179, 113153179, 113153179, 104437326, 113153179, 113153179, 114729269, 104241062, 191290105, 191290105, 191290105, 191290105, 104241062, 104241062, 104241062, 104241062, 72011847, 115892782, 115463901, 155822467, 170943083],[3474054, 3474054, 3474054, 3474054, 3474054, 3474054, 3474054, 3777098, 3474054, 3474054, 3419255, 3783921, 1978667, 1978667, 1978667, 1978667, 3783921, 3783921, 3783921, 3783921, 5575033, 3383672, 3395680, 2473985, 2224413]⟩,
⟨46746,106260227800,9622799577,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109870896, 127240336, 127240336, 137139796, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 79165821, 115463910, 112196064, 157210043, 169722927],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3588176, 3065958, 3065958, 2837137, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5051492, 3395679, 3507332, 2450879, 2242506]⟩,
⟨49416,106260227800,11504899375,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109870896, 120829392, 120829392, 119333200, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73481531, 115463911, 112196064, 156107525, 169722927],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3588176, 3245455, 3245455, 3287345, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5458041, 3395679, 3507332, 2469238, 2242506]⟩,
⟨48940,108128397050,11711079106,0,61995776,0,61995776,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 127432728, 98049399, 184173871, 184173871, 184173871, 184173871, 98049399, 98049399, 98049399, 98049399, 76067094, 116737993, 113434087, 156609018, 170889420],[2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 3157060, 2898754, 2898754, 3060572, 4043374, 2064615, 2064615, 2064615, 2064615, 4043374, 4043374, 4043374, 4043374, 5265839, 3360007, 3464287, 2460887, 2225062]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 117211411, 130519585, 130519585, 125145046, 96018769, 180359580, 180359580, 180359580, 180359580, 96018769, 96018769, 96018769, 96018769, 75336811, 116052902, 112768386, 156467373, 170262181],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3346752, 2982514, 2982514, 3124623, 4129213, 2110683, 2110683, 2110683, 2110683, 4129213, 4129213, 4129213, 4129213, 5316354, 3379189, 3487433, 2463246, 2233526]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 131574278, 116432497, 218704285, 218704285, 218704285, 218704285, 116432497, 116432497, 116432497, 116432497, 77389175, 119071283, 119460622, 156865447, 171806306],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 2959353, 3368560, 1708207, 1708207, 1708207, 1708207, 3368560, 3368560, 3368560, 3368560, 5174387, 3294679, 3283778, 2456617, 2213988]⟩,
⟨45067,106260227800,11520359996,0,61995776,0,61995776,[104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 96187069, 104214393, 104214393, 109368091, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70300431, 115463910, 112196064, 155490523, 169722927],[3784849, 3784849, 3784849, 3784849, 3784849, 3784849, 3784849, 4122098, 3784849, 3784849, 3605659, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5711267, 3395679, 3507332, 2479513, 2242506]⟩]
private theorem success : checkAll pk2_29_29_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_1_0 lg mn ≤ 106872102243453258 := by decide +kernel
theorem cert : Cert pk2_29_29_1_0 ![5000000000000,1490000000000,0,0] 106872102243453258 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_1_0 106872102243453258 ≤ 109218542689114235 := by decide +kernel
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
![1082115442592,24205966530,0,621415552],
![0,56112830683,6323910685,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2334888814000,252921368652,0,237747139],
![4092688924308,145755160588,71742455848,1417596016],
![0,0,0,0],
![40782397446694,901709411838,28408834344,0],
![16133335159506,0,23023766953,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960284696109,102964517903,17100209986,569573063]
  | some i => match i.val with
    | 1 => ![440467767738,128832512484,17106304006,408005147]
    | 3 => ![440467767738,128832512484,17106304006,408005147]
    | 4 => ![440467767738,128832512484,17106304006,408005147]
    | 5 => ![972853720069,93984744322,17076297070,561241107]
    | 7 => ![1047917933409,95550787816,18360353501,519946591]
    | 9 => ![917749114129,95243934484,17100539285,598022363]
    | 10 => ![1064830795629,99418893596,18889187285,510642423]
    | 12 => ![849604579223,97674764948,20530215481,648316611]
    | 13 => ![1234759589849,93984747322,17076297070,505191164]
    | 15 => ![995484981669,93984747322,17076297070,548791199]
    | 16 => ![966371896329,93984747322,17076297070,565501879]
    | 17 => ![1076556609769,93984744322,17101068729,505191164]
    | 18 => ![1025091779223,93984747322,21043096905,532503651]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 87865806, 80448155, 158106798, 158106798, 158106798, 158106798, 80448155, 80448155, 80448155, 80448155, 64411046, 115463910, 112196064, 148042798, 162860960],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502177, 5210922, 5210922, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 148042798, 162860960],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 148042798, 162860960],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨53888,93887139874,16543105809,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 105740591, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70117104, 115463910, 112196064, 149149538, 162860960],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3398094, 3398094, 3731784, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5725860, 3395679, 3507332, 2585107, 2356776]⟩,
⟨49888,95454389539,14017448759,0,61995776,0,61995776,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 109402617, 88792057, 166785079, 166785079, 166785079, 166785079, 88792057, 88792057, 88792057, 88792057, 71286110, 117022631, 113710670, 149376277, 163964613],[3513148, 3513148, 3513148, 3513148, 3513148, 3513148, 3513148, 4567858, 3155116, 3155116, 3604458, 4483335, 2291429, 2291429, 2291429, 2291429, 4483335, 4483335, 4483335, 4483335, 5632804, 3352038, 3454670, 2581331, 2338397]⟩,
⟨53272,95216122534,17099506583,0,61995776,0,61995776,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 103052297, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69258936, 115463911, 112196064, 148983089, 162860960],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 3831891, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5800874, 3395679, 3507332, 2587879, 2356776]⟩,
⟨58946,99418113593,18888140929,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 110227711, 90597406, 170176208, 170176208, 170176208, 170176208, 90597406, 90597406, 90597406, 90597406, 71549499, 117631717, 114302518, 149427364, 164006895],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 3575770, 4392153, 2234958, 2234958, 2234958, 2234958, 4392153, 4392153, 4392153, 4392153, 5611837, 3334984, 3434092, 2580481, 2337693]⟩,
⟨51784,97522022397,14126175052,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 99727843, 91308796, 181446440, 181446440, 181446440, 181446440, 91308796, 91308796, 91308796, 91308796, 68197691, 118875748, 116269492, 148777251, 163468830],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 3972422, 4356223, 2097557, 2097557, 2097557, 2097557, 4356223, 4356223, 4356223, 4356223, 5897199, 3300153, 3373124, 2591307, 2346653]⟩,
⟨46746,93887139874,12290316541,0,61995776,0,61995776,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 115377671, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 74195874, 115463911, 112196064, 149940651, 162860960],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3912485, 3398094, 3398094, 3398094, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5401177, 3395679, 3507332, 2571933, 2356776]⟩,
⟨49416,93887139874,14170051382,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 106844663, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70469550, 115463911, 112196064, 149217898, 162860960],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 4800617, 3398094, 3398094, 3693396, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5697804, 3395679, 3507332, 2583969, 2356776]⟩,
⟨48940,93898177097,14671121628,0,61995776,0,61995776,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 105424369, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70016158, 115463911, 112196064, 149129959, 162860960],[3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 4930607, 3399200, 3399200, 3742779, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5733896, 3395679, 3507332, 2585433, 2356776]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 110799770, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 71732114, 115463910, 112196064, 149462783, 162860960],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3398094, 3398094, 3555880, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5597300, 3395679, 3507332, 2579891, 2356776]⟩,
⟨50132,93887139874,14361042953,0,61995776,0,61995776,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 108289041, 98442282, 184911853, 184911853, 184911853, 184911853, 98442282, 98442282, 98442282, 98442282, 70930630, 115463911, 116874305, 149307328, 163907548],[3597993, 3597993, 3597993, 3597993, 3597993, 3597993, 3597993, 4668422, 3223439, 3223439, 3643176, 4026766, 2055702, 2055702, 2055702, 2055702, 4026766, 4026766, 4026766, 4026766, 5661101, 3395679, 3356191, 2582480, 2339347]⟩,
⟨51867,102963737900,17099156421,0,61995776,0,61995776,[102660274, 102660273, 102660274, 102660274, 102660273, 102660274, 102660274, 80539507, 114687431, 114687431, 105127411, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69921362, 115463910, 112196064, 149111572, 162860960],[3848462, 3848462, 3848462, 3848462, 3848462, 3848462, 3848462, 4957785, 3420709, 3420709, 3753104, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5741442, 3395679, 3507332, 2585739, 2356776]⟩]
private theorem success : checkAll pk2_29_29_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_20_0 lg mn ≤ 99393152692842664 := by decide +kernel
theorem cert : Cert pk2_29_29_20_0 ![5000000000000,1490000000000,0,0] 99393152692842664 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_20_0 99393152692842664 ≤ 101768194147520111 := by decide +kernel
end pk2_29_29_20_0_v

namespace pk2_29_29_21_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165988811484,0,0,511247368],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112502033677,15408121839,0,192271513],
![0,0,0,0],
![0,0,0,621415552],
![1082115442592,24205966530,464730242,0],
![0,56112830683,5859180443,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2334888814000,398676529240,71742455848,1479236313],
![4092688924308,0,0,0],
![0,0,0,176106842],
![40782397446694,901709411838,28408834344,0],
![16133335159506,0,23023766953,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036033872589,93984744322,17076297070,526484195]
  | some i => match i.val with
    | 1 => ![440467767739,128832512484,17106304006,408005147]
    | 3 => ![440467767739,128832512484,17106304006,408005147]
    | 4 => ![440467767739,128832512484,17106304006,408005147]
    | 5 => ![972853720069,93984744322,17076297070,561241107]
    | 7 => ![1047917933409,95550787816,18360353501,519946591]
    | 9 => ![917749114129,95243934484,17100539285,598022363]
    | 10 => ![1064830795629,99418893596,18889187285,510642423]
    | 12 => ![849604579223,97551878829,20530215481,648316611]
    | 13 => ![1234759589849,93984744322,17076297070,505191164]
    | 15 => ![995484981669,93984744322,17076297070,548791199]
    | 16 => ![966371896329,93984744322,17076297070,565501879]
    | 17 => ![1076556609769,93984744322,17101068729,505191164]
    | 18 => ![1025091779223,93984744322,21043096905,532503651]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 148042798, 162860960],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨66736,128831732481,17105228294,135946601,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 148042798, 162860960],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨66736,128831732481,17105228294,135946601,2863339,100334165,3946792,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463911, 112196064, 148042798, 162860960],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨53888,93887139874,16543105809,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 105740591, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70117104, 115463910, 112196064, 149149538, 162860960],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3398094, 3398094, 3731784, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5725860, 3395679, 3507332, 2585107, 2356776]⟩,
⟨49888,95454389539,14017448759,0,61995776,0,61995776,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 109402617, 88792057, 166785079, 166785079, 166785079, 166785079, 88792057, 88792057, 88792057, 88792057, 71286110, 117022631, 113710670, 149376277, 163964613],[3513148, 3513148, 3513148, 3513148, 3513148, 3513148, 3513148, 4567858, 3155116, 3155116, 3604458, 4483335, 2291429, 2291429, 2291429, 2291429, 4483335, 4483335, 4483335, 4483335, 5632804, 3352038, 3454670, 2581331, 2338397]⟩,
⟨53272,95216122534,17099506583,0,61995776,0,61995776,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 103052297, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 69258936, 115463910, 112196064, 148983089, 162860960],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 3831891, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5800874, 3395679, 3507332, 2587879, 2356776]⟩,
⟨58946,99418113593,18888140929,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 110227711, 90597406, 170176208, 170176208, 170176208, 170176208, 90597406, 90597406, 90597406, 90597406, 71549499, 117631717, 114302518, 149427364, 164006895],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 3575770, 4392153, 2234958, 2234958, 2234958, 2234958, 4392153, 4392153, 4392153, 4392153, 5611837, 3334984, 3434092, 2580481, 2337693]⟩,
⟨51784,97522022397,14126175052,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 99727843, 91308796, 181446440, 181446440, 181446440, 181446440, 91308796, 91308796, 91308796, 91308796, 68197691, 118875748, 116269492, 148777251, 163468830],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 3972422, 4356223, 2097557, 2097557, 2097557, 2097557, 4356223, 4356223, 4356223, 4356223, 5897199, 3300153, 3373124, 2591307, 2346653]⟩,
⟨46746,93887139874,12290316541,0,61995776,0,61995776,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 118517741, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 74195874, 115463910, 112196064, 149940651, 162860960],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3912485, 3398094, 3398094, 3310177, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5401177, 3395679, 3507332, 2571933, 2356776]⟩,
⟨49416,93887139874,14170051382,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 106844663, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70469550, 115463910, 112196064, 149217898, 162860960],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 4800617, 3398094, 3398094, 3693396, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5697804, 3395679, 3507332, 2583969, 2356776]⟩,
⟨48940,93898177097,14671121628,0,61995776,0,61995776,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 105424369, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70016158, 115463910, 112196064, 149129959, 162860960],[3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 4930607, 3399200, 3399200, 3742779, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5733896, 3395679, 3507332, 2585433, 2356776]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 110799770, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 71732114, 115463910, 112196064, 149462783, 162860960],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3398094, 3398094, 3555880, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5597300, 3395679, 3507332, 2579891, 2356776]⟩,
⟨50132,93887139874,14361042953,0,61995776,0,61995776,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 108289041, 98442282, 184911853, 184911853, 184911853, 184911853, 98442282, 98442282, 98442282, 98442282, 70930630, 115463910, 116874305, 149307328, 163907548],[3597993, 3597993, 3597993, 3597993, 3597993, 3597993, 3597993, 4668422, 3223439, 3223439, 3643176, 4026766, 2055702, 2055702, 2055702, 2055702, 4026766, 4026766, 4026766, 4026766, 5661101, 3395679, 3356191, 2582480, 2339347]⟩,
⟨45067,93887139874,13881537132,0,61995776,0,61995776,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 108822855, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 71101036, 115463910, 112196064, 149340380, 162860960],[3557321, 3557321, 3557321, 3557321, 3557321, 3557321, 3557321, 4619566, 3398094, 3398094, 3624616, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5647536, 3395679, 3507332, 2581929, 2356776]⟩]
private theorem success : checkAll pk2_29_29_21_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_21_0 lg mn ≤ 98509035681610397 := by decide +kernel
theorem cert : Cert pk2_29_29_21_0 ![5000000000000,1490000000000,0,0] 98509035681610397 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_21_0 98509035681610397 ≤ 100855476127271374 := by decide +kernel
end pk2_29_29_21_0_v

namespace pk2_29_29_24_0_v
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
![399529043004,39877581301,0,723316423],
![0,17403390067,5628599433,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2572847332752,418301517858,0,2088809216],
![3490506966797,0,60706992584,0],
![41645122547958,0,0,0],
![0,907873212948,61407701393,0],
![16133335159506,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394321950849,103821349870,18831971490,512814471]
  | some i => match i.val with
    | 1 => ![440467445062,121053098501,18861978427,406673145]
    | 3 => ![415725217396,121567011933,18861978427,431240375]
    | 4 => ![415725217396,121567011933,18861978427,431240375]
    | 5 => ![1429347436729,104137327143,18831971490,499246719]
    | 7 => ![1448792245829,104181321455,18831971490,498311063]
    | 9 => ![1329850995389,103830596521,18831971490,539799755]
    | 10 => ![1564293120749,106275429295,18831971490,466245237]
    | 12 => ![1440367430949,104741513350,21006992893,495532511]
    | 13 => ![1850476613509,103927946329,18831971490,503765455]
    | 15 => ![1485477004429,105026666597,18831971490,480328027]
    | 16 => ![1651501277009,108043241379,19881815190,429016279]
    | 17 => ![1604608283309,107017083970,19317300090,442578447]
    | 18 => ![1736394949983,109900961482,24991986945,406574003]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103358207, 100432974, 148117535, 162860960],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 6219425, 5103176, 3654464, 3654464, 3654464, 3654464, 5103176, 5103176, 5103176, 5103176, 6644448, 3818959, 3942615, 2602293, 2356776]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358207, 100432974, 148042798, 162860960],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956849, 105951815, 105951815, 105951815, 105951815, 76956848, 76956849, 76956849, 76956849, 60353500, 103358206, 100432974, 148042798, 162860960],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,104120602478,14272972297,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 103358207, 100432974, 149632553, 162860960],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3677275, 3373284, 3373284, 4461612, 4524036, 2591566, 2591566, 2591566, 2591566, 4524036, 4524036, 4524036, 4524036, 5865235, 3818959, 3942615, 2577064, 2356776]⟩,
⟨49888,104164620824,12130393371,0,61995776,0,61995776,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986220, 87986220, 87986220, 68852676, 103358207, 100432974, 149691288, 162860960],[3366962, 3366962, 3366962, 3366962, 3366962, 3366962, 3366962, 3626518, 3329001, 3329001, 4413700, 4524036, 2565228, 2565228, 2565228, 2565228, 4524036, 4524036, 4524036, 4524036, 5837749, 3818959, 3942615, 2576086, 2356776]⟩,
⟨53272,103809270410,15287960098,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986220, 87986220, 67000355, 103358206, 100432974, 149332014, 162860960],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 4730079, 4524036, 2759647, 2759647, 2759647, 2759647, 4524036, 4524036, 4524036, 4524036, 6005876, 3818959, 3942615, 2582068, 2356776]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 103358207, 100432974, 150040170, 162860960],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3340369, 3065958, 3065958, 4138227, 4524036, 2408778, 2408778, 2408778, 2408778, 4524036, 4524036, 4524036, 4524036, 5683327, 3818959, 3942615, 2570276, 2356776]⟩,
⟨51784,104634224238,12539291313,0,61995776,0,61995776,[117160142, 117160142, 117160142, 117160142, 117160142, 117160142, 117160142, 108135645, 117160142, 117160142, 89759773, 94698049, 149658031, 149658031, 149658031, 149658031, 94698049, 94698049, 94698049, 94698049, 68721472, 105713113, 102998269, 149665840, 164204270],[3348188, 3348188, 3348188, 3348188, 3348188, 3348188, 3348188, 3648510, 3348188, 3348188, 4434459, 4185042, 2576639, 2576639, 2576639, 2576639, 4185042, 4185042, 4185042, 4185042, 5849657, 3732739, 3834175, 2576509, 2334406]⟩,
⟨46746,103908040080,10129908286,0,61995776,0,61995776,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986220, 75108275, 103358207, 100432974, 150904616, 162860960],[3403816, 3403816, 3403816, 3403816, 3403816, 3403816, 3403816, 3704691, 3065958, 3065958, 3591787, 4524036, 2316635, 2316635, 2316635, 2316635, 4524036, 4524036, 4524036, 4524036, 5332163, 3818959, 3942615, 2555881, 2356776]⟩,
⟨49416,105010563687,11774075901,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986220, 87986220, 87986220, 69423985, 103358207, 100432974, 149802098, 162860960],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3530760, 3245455, 3245455, 4323309, 4524036, 2515537, 2515537, 2515537, 2515537, 4524036, 4524036, 4524036, 4524036, 5785893, 3818959, 3942615, 2574240, 2356776]⟩,
⟨48940,108028863112,11731783261,0,61995776,0,61995776,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 104632289, 101670998, 150303591, 164027453],[2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 3157060, 2898754, 2898754, 3958382, 4333301, 2290652, 2290652, 2290652, 2290652, 4333301, 4333301, 4333301, 4333301, 5575216, 3770319, 3890281, 2565889, 2337351]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519585, 130519585, 130519585, 130519584, 130519584, 130519584, 120466049, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 103947198, 101005296, 150161946, 163400214],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3255628, 2982514, 2982514, 4055087, 4435861, 2354170, 2354170, 2354170, 2354170, 4435861, 4435861, 4435861, 4435861, 5633348, 3794139, 3918422, 2568248, 2347796]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 110145735, 173737043, 173737043, 173737043, 173737043, 110145735, 110145735, 110145735, 110145735, 73331629, 110834353, 107697532, 150560020, 164944339],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 3785296, 3578621, 2190669, 2190669, 2190669, 2190669, 3578621, 3578621, 3578621, 3578621, 5469974, 3554678, 3663743, 2561619, 2322082]⟩,
⟨51867,103711580830,16957365854,0,61995776,0,61995776,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 87513441, 87986220, 145912682, 145912682, 145912682, 145912682, 87986220, 87986220, 87986220, 87986220, 68004390, 103358207, 100432974, 149526755, 162860960],[3464958, 3464958, 3464958, 3464958, 3464958, 3464958, 3464958, 3794498, 3464958, 3464958, 4547914, 4524036, 2644489, 2644489, 2644489, 2644489, 4524036, 4524036, 4524036, 4524036, 5914744, 3818959, 3942615, 2578826, 2356776]⟩]
private theorem success : checkAll pk2_29_29_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_24_0 lg mn ≤ 102795046384002289 := by decide +kernel
theorem cert : Cert pk2_29_29_24_0 ![5000000000000,1490000000000,0,0] 102795046384002289 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_24_0 102795046384002289 ≤ 105170087838679736 := by decide +kernel
end pk2_29_29_24_0_v

namespace pk2_29_29_25_0_v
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
![399529043004,56874316879,5628599433,723316423],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2572847332753,418301517858,60706992584,1892437249],
![3490506966796,0,0,0],
![0,0,0,196371968],
![41645122547958,720712842951,39178241532,0],
![16133335159506,187160369998,22229459862,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1281212322309,106605424695,18831971489,560158339]
  | some i => match i.val with
    | 1 => ![440467445062,121053098501,18861978427,406673145]
    | 3 => ![415725217396,121053098501,18861978427,431240375]
    | 4 => ![415725217396,121053098501,18861978427,431240375]
    | 5 => ![1429347436729,106369996840,18831971489,499246719]
    | 7 => ![1448792245829,106369996840,18831971489,492692835]
    | 9 => ![1329850995389,106369996840,18831971489,539799755]
    | 10 => ![1564293120749,106369996840,18831971489,466245237]
    | 12 => ![1379338175249,107290160320,21745062413,519086119]
    | 13 => ![1850476613509,106369996840,18831971489,466245237]
    | 15 => ![1485477004429,106369996840,18831971489,480328027]
    | 16 => ![1651501277009,108190058665,19881815189,429016279]
    | 17 => ![1604608283309,107020312526,19317300089,442578446]
    | 18 => ![1736394949983,109964185094,24991986945,406574003]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103358206, 100432974, 148117535, 162860960],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 6219425, 5103176, 3654464, 3654464, 3654464, 3654464, 5103176, 5103176, 5103176, 5103176, 6644448, 3818959, 3942615, 2602293, 2356776]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,106260227800,13798329907,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 103358207, 100432974, 149632553, 162860960],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3677275, 3373284, 3373284, 4461612, 4524036, 2591566, 2591566, 2591566, 2591566, 4524036, 4524036, 4524036, 4524036, 5865235, 3818959, 3942615, 2577064, 2356776]⟩,
⟨49888,106260227800,11676384022,0,61995776,0,61995776,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 90170781, 87986221, 150343311, 150343311, 150343311, 150343311, 87986221, 87986221, 87986221, 87986221, 68852676, 103358207, 100432974, 149691288, 162860960],[3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3626518, 3329001, 3329001, 4413700, 4524036, 2565228, 2565228, 2565228, 2565228, 4524036, 4524036, 4524036, 4524036, 5837749, 3818959, 3942615, 2576086, 2356776]⟩,
⟨53272,106260227800,14771266645,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986220, 87986220, 67000355, 103358207, 100432974, 149332014, 162860960],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 4730079, 4524036, 2759647, 2759647, 2759647, 2759647, 4524036, 4524036, 4524036, 4524036, 6005876, 3818959, 3942615, 2582068, 2356776]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 103358207, 100432974, 150040170, 162860960],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3608605, 3065958, 3065958, 4138227, 4524036, 2408778, 2408778, 2408778, 2408778, 4524036, 4524036, 4524036, 4524036, 5683327, 3818959, 3942615, 2570276, 2356776]⟩,
⟨51784,107182871207,11970633882,0,61995776,0,61995776,[112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 103553878, 112196002, 112196002, 86782452, 94698049, 144693891, 144693891, 144693891, 144693891, 94698049, 94698049, 94698049, 94698049, 67771040, 105713113, 103868634, 149481495, 164051697],[3507334, 3507334, 3507334, 3507334, 3507334, 3507334, 3507334, 3810688, 3507334, 3507334, 4586494, 4185042, 2671253, 2671253, 2671253, 2671253, 4185042, 4185042, 4185042, 4185042, 5935924, 3732739, 3797383, 2579579, 2336947]⟩,
⟨46746,106260227800,9622799577,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240337, 127240337, 109283336, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986220, 75108275, 103358207, 100432974, 150904616, 162860960],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3608605, 3065958, 3065958, 3591787, 4524036, 2316635, 2316635, 2316635, 2316635, 4524036, 4524036, 4524036, 4524036, 5332163, 3818959, 3942615, 2555881, 2356776]⟩,
⟨49416,106260227800,11504899375,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109283336, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986220, 87986220, 87986220, 69423985, 103358207, 100432974, 149802098, 162860960],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3608605, 3245455, 3245455, 4323309, 4524036, 2515537, 2515537, 2515537, 2515537, 4524036, 4524036, 4524036, 4524036, 5785893, 3818959, 3942615, 2574240, 2356776]⟩,
⟨48940,108173087259,11701783050,0,61995776,0,61995776,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 104632289, 101670998, 150303591, 164027453],[2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 3157060, 2898754, 2898754, 3958382, 4333301, 2290652, 2290652, 2290652, 2290652, 4333301, 4333301, 4333301, 4333301, 5575216, 3770319, 3890281, 2565889, 2337351]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519585, 130519585, 130519585, 130519585, 130519584, 130519585, 116942536, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 103947198, 101005296, 150161946, 163400214],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3354280, 2982514, 2982514, 4055087, 4435861, 2354170, 2354170, 2354170, 2354170, 4435861, 4435861, 4435861, 4435861, 5633348, 3794139, 3918422, 2568248, 2347796]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 104301572, 173737043, 173737043, 173737043, 173737043, 104301572, 104301572, 104301572, 104301572, 73331629, 110834353, 107697532, 150560020, 164944339],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 3785296, 3781818, 2190669, 2190669, 2190669, 2190669, 3781818, 3781818, 3781818, 3781818, 5469974, 3554678, 3663743, 2561619, 2322082]⟩,
⟨45067,106260227800,11520359996,0,61995776,0,61995776,[104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 96187069, 104214393, 104214393, 81995356, 87986220, 136712282, 136712282, 136712282, 136712282, 87986220, 87986220, 87986220, 87986220, 66242885, 103358207, 100432974, 149185096, 162860960],[3784849, 3784849, 3784849, 3784849, 3784849, 3784849, 3784849, 4122098, 3784849, 3784849, 4871201, 4524036, 2846525, 2846525, 2846525, 2846525, 4524036, 4524036, 4524036, 4524036, 6074629, 3818959, 3942615, 2584515, 2356776]⟩]
private theorem success : checkAll pk2_29_29_25_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_25_0 lg mn ≤ 102479741371615587 := by decide +kernel
theorem cert : Cert pk2_29_29_25_0 ![5000000000000,1490000000000,0,0] 102479741371615587 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_25_0 102479741371615587 ≤ 104826181817276564 := by decide +kernel
end pk2_29_29_25_0_v

namespace pk2_29_29_28_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165988811484,0,0,511247368],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112502033677,15408121839,0,192271513],
![0,0,0,0],
![0,0,0,732105581],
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
![3490506966796,119977527607,63515075588,1493598447],
![41645122547958,0,0,196435720],
![0,720840244259,61407701393,0],
![16133335159506,187032968690,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960284696109,102964517903,17100209986,569573063]
  | some i => match i.val with
    | 1 => ![440467767739,128832512484,17106304006,408005147]
    | 3 => ![440467767739,128832512484,17106304006,408005147]
    | 4 => ![440467767739,128832512484,17106304006,408005147]
    | 5 => ![972853720069,94194248980,17076297070,561241107]
    | 7 => ![1047917933409,94501371071,18360353501,519946591]
    | 9 => ![917749114129,95243934484,17100539285,598022363]
    | 10 => ![1064830795629,99418893596,18889187285,510642423]
    | 12 => ![849604579223,98768897182,20047262297,648316611]
    | 13 => ![1234759589849,93996908913,17076297070,505340165]
    | 15 => ![995484981669,94022582700,17076297070,548791199]
    | 16 => ![966371896329,94243437540,17076297070,565501879]
    | 17 => ![1076556609769,93996908913,17101068729,505340165]
    | 18 => ![1020028179223,94193871751,21098807737,535289307]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 100432974, 148042798, 162860960],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,128831732481,17105228294,135946601,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,128831732481,17105228294,135946601,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 100432974, 148042798, 162860960],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,93887139874,16543105809,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 103358207, 100432974, 149149538, 162860960],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3398094, 3398094, 5055164, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6091269, 3818959, 3942615, 2585107, 2356776]⟩,
⟨49888,94393270395,14247338246,0,61995776,0,61995776,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 82774772, 82505295, 154976162, 154976162, 154976162, 154976162, 82505295, 82505295, 82505295, 82505295, 67228564, 104916927, 101947580, 149376277, 163964613],[3513148, 3513148, 3513148, 3513148, 3513148, 3513148, 3513148, 4567858, 3155116, 3155116, 4824846, 4840873, 2488079, 2488079, 2488079, 2488079, 4840873, 4840873, 4840873, 4840873, 5985163, 3760422, 3878589, 2581331, 2338397]⟩,
⟨53272,95216122534,17099506583,0,61995776,0,61995776,[98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 103358207, 100432974, 148983089, 162860960],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 5241120, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6173429, 3818959, 3942615, 2587879, 2356776]⟩,
⟨58946,99418113593,18888140929,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 84310644, 158367291, 158367291, 158367291, 158367291, 84310644, 84310644, 84310644, 84310644, 67491953, 105526013, 102539428, 149427364, 164006895],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 4775774, 4733502, 2431607, 2431607, 2431607, 2431607, 4733502, 4733502, 4733502, 4733502, 5961256, 3739245, 3853571, 2580481, 2337693]⟩,
⟨51784,97522022397,14126175052,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 88526750, 160188558, 160188558, 160188558, 160188558, 88526750, 88526750, 88526750, 88526750, 64140145, 106770044, 103936882, 148777251, 163468830],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 5488412, 4496735, 2401278, 2401278, 2401278, 2401278, 4496735, 4496735, 4496735, 4496735, 6282377, 3695991, 3794498, 2591307, 2346653]⟩,
⟨46746,93887139874,12290316541,0,61995776,0,61995776,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 91889896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70138328, 103358207, 100432974, 149940651, 162860960],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3912485, 3398094, 3398094, 4326873, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5724171, 3818959, 3942615, 2571933, 2356776]⟩,
⟨49416,93887139874,14170051382,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 80216818, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66412004, 103358207, 100432974, 149217898, 162860960],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 4800617, 3398094, 3398094, 4978792, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6059279, 3818959, 3942615, 2583969, 2356776]⟩,
⟨48940,93898177097,14671121628,0,61995776,0,61995776,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 78796525, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65958612, 103358207, 100432974, 149129959, 162860960],[3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 4930607, 3399200, 3399200, 5077037, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6100431, 3818959, 3942615, 2585433, 2356776]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 103358207, 100432974, 149462783, 162860960],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3398094, 3398094, 4741752, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5944681, 3818959, 3942615, 2579891, 2356776]⟩,
⟨50132,94085138959,14317857687,0,61995776,0,61995776,[109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 85024750, 121074371, 121074371, 81414166, 92355918, 173479360, 173479360, 173479360, 173479360, 92355918, 92355918, 92355918, 92355918, 66794225, 104327918, 105176912, 149292033, 163894889],[3616815, 3616815, 3616815, 3616815, 3616815, 3616815, 3616815, 4691031, 3238596, 3238596, 4905766, 4303336, 2193781, 2193781, 2193781, 2193781, 4303336, 4303336, 4303336, 4303336, 6024586, 3780902, 3751383, 2582734, 2339558]⟩,
⟨51867,102963737900,17099156421,0,61995776,0,61995776,[102660274, 102660274, 102660273, 102660274, 102660274, 102660274, 102660274, 80539507, 114687431, 114687431, 78499567, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 65863816, 103358206, 100432974, 149111572, 162860960],[3848462, 3848462, 3848462, 3848462, 3848462, 3848462, 3848462, 4957785, 3420709, 3420709, 5097579, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6109035, 3818959, 3942615, 2585739, 2356776]⟩]
private theorem success : checkAll pk2_29_29_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_28_0 lg mn ≤ 97213768066328782 := by decide +kernel
theorem cert : Cert pk2_29_29_28_0 ![5000000000000,1490000000000,0,0] 97213768066328782 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_28_0 97213768066328782 ≤ 99588809521006229 := by decide +kernel
end pk2_29_29_28_0_v

namespace pk2_29_29_29_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165988811485,0,0,511247368],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112502033677,15408121839,0,192271513],
![0,0,0,0],
![0,0,0,5237083],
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
![2620163221008,297921307598,0,1717188388],
![3490506966797,119977527607,63515075588,0],
![0,0,0,196435720],
![41645122547958,720840244259,61407701393,0],
![16133335159506,187032968690,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036033872588,93996908913,17076297070,526484195]
  | some i => match i.val with
    | 1 => ![440467767737,128832512484,17106304006,408005147]
    | 3 => ![440467767737,128832512484,17106304006,408005147]
    | 4 => ![440467767737,128832512484,17106304006,408005147]
    | 5 => ![972853720068,94194248980,17076297070,561241107]
    | 7 => ![1047917933408,94501371071,18360353501,519946591]
    | 9 => ![917749114128,95243934484,17100539285,598022363]
    | 10 => ![1064830795628,99418893596,18889187285,510642423]
    | 12 => ![849604579222,98768897182,20530215257,648316611]
    | 13 => ![1234759589848,93996908913,17076297070,505340165]
    | 15 => ![995484981668,94022582700,17076297070,548791199]
    | 16 => ![966371896328,94243437540,17076297070,565501879]
    | 17 => ![1076556609768,93996908913,17101068729,505340165]
    | 18 => ![1020028179222,94193871751,21098807737,535289307]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 61237961, 74161393, 134194540, 134194540, 134194540, 134194540, 74161393, 74161393, 74161393, 74161393, 60353500, 103358207, 100432974, 148042798, 162860960],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502177, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 100432974, 148042798, 162860960],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,93887139874,16543105809,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 103358207, 100432974, 149149538, 162860960],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3398094, 3398094, 5055164, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6091269, 3818959, 3942615, 2585107, 2356776]⟩,
⟨49888,94393270395,14247338246,0,61995776,0,61995776,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 82774772, 82505295, 154976162, 154976162, 154976162, 154976162, 82505295, 82505295, 82505295, 82505295, 67228564, 104916927, 101947580, 149376277, 163964613],[3513148, 3513148, 3513148, 3513148, 3513148, 3513148, 3513148, 4567858, 3155116, 3155116, 4824846, 4840873, 2488079, 2488079, 2488079, 2488079, 4840873, 4840873, 4840873, 4840873, 5985163, 3760422, 3878589, 2581331, 2338397]⟩,
⟨53272,95216122534,17099506583,0,61995776,0,61995776,[98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 103358207, 100432974, 148983089, 162860960],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 5241120, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6173429, 3818959, 3942615, 2587879, 2356776]⟩,
⟨58946,99418113593,18888140929,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 84310644, 158367291, 158367291, 158367291, 158367291, 84310644, 84310644, 84310644, 84310644, 67491953, 105526013, 102539428, 149427364, 164006895],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 4775774, 4733502, 2431607, 2431607, 2431607, 2431607, 4733502, 4733502, 4733502, 4733502, 5961256, 3739245, 3853571, 2580481, 2337693]⟩,
⟨51784,97522022397,14126175052,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 88526750, 160188558, 160188558, 160188558, 160188558, 88526750, 88526750, 88526750, 88526750, 64140145, 106770044, 104506402, 148777251, 163468830],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 5488412, 4496735, 2401278, 2401278, 2401278, 2401278, 4496735, 4496735, 4496735, 4496735, 6282377, 3695991, 3774696, 2591307, 2346653]⟩,
⟨46746,93887139874,12290316541,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 101145736, 115377671, 115377671, 91889896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70138328, 103358207, 100432974, 149940651, 162860960],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3912485, 3398094, 3398094, 4326873, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5724171, 3818959, 3942615, 2571933, 2356776]⟩,
⟨49416,93887139874,14170051382,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 80216818, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66412004, 103358207, 100432974, 149217898, 162860960],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 4800617, 3398094, 3398094, 4978792, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6059279, 3818959, 3942615, 2583969, 2356776]⟩,
⟨48940,93898177097,14671121628,0,61995776,0,61995776,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 78796525, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65958612, 103358207, 100432974, 149129959, 162860960],[3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 4930607, 3399200, 3399200, 5077037, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6100431, 3818959, 3942615, 2585433, 2356776]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 103358207, 100432974, 149462783, 162860960],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3398094, 3398094, 4741752, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5944681, 3818959, 3942615, 2579891, 2356776]⟩,
⟨50132,94085138959,14317857687,0,61995776,0,61995776,[109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 85024750, 121074371, 121074371, 81414166, 92355918, 173479360, 173479360, 173479360, 173479360, 92355918, 92355918, 92355918, 92355918, 66794225, 104327918, 105176912, 149292033, 163894889],[3616815, 3616815, 3616815, 3616815, 3616815, 3616815, 3616815, 4691031, 3238596, 3238596, 4905766, 4303336, 2193781, 2193781, 2193781, 2193781, 4303336, 4303336, 4303336, 4303336, 6024586, 3780902, 3751383, 2582734, 2339558]⟩,
⟨45067,93887139874,13881537132,0,61995776,0,61995776,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 82195011, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67043490, 103358207, 100432974, 149340380, 162860960],[3557321, 3557321, 3557321, 3557321, 3557321, 3557321, 3557321, 4619566, 3398094, 3398094, 4859326, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6001961, 3818959, 3942615, 2581929, 2356776]⟩]
private theorem success : checkAll pk2_29_29_29_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_29_0 lg mn ≤ 96330603578937853 := by decide +kernel
theorem cert : Cert pk2_29_29_29_0 ![5000000000000,1490000000000,0,0] 96330603578937853 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_29_0 96330603578937853 ≤ 98677044024598830 := by decide +kernel
end pk2_29_29_29_0_v

namespace pk2_29_29_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165988811484,0,0,511247368],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112502033677,15408121839,0,192271513],
![0,0,0,0],
![0,0,0,621415552],
![1082115442592,24205966530,464730242,0],
![0,56112830683,5859180443,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2334888814000,398676529240,71742455848,1655343155],
![4092688924308,0,0,0],
![0,0,0,0],
![42869872125291,901709411838,33604506232,0],
![16790647291951,0,24003865390,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960284680132,102964517903,17100209986,569573063]
  | some i => match i.val with
    | 1 => ![440467756697,128832512484,17106304006,408005147]
    | 3 => ![440467756697,128832512484,17106304006,408005147]
    | 4 => ![440467756697,128832512484,17106304006,408005147]
    | 5 => ![972853704092,93984747322,17076297045,561241107]
    | 7 => ![1047917917432,95550787816,18360353501,519946591]
    | 9 => ![917749098152,95243934484,17100539285,598022363]
    | 10 => ![1064830779652,99418893596,18889187285,510642423]
    | 12 => ![849604568181,97551878829,20530231615,648316611]
    | 13 => ![1234759573872,93984747322,17076297045,505191164]
    | 15 => ![995484965692,93984747322,17076297045,548791199]
    | 16 => ![966371880352,93984747322,17076297045,565501879]
    | 17 => ![1076556593792,93984744322,17101068729,505191164]
    | 18 => ![1025091768181,93984744322,21043113039,532503651]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463911, 112196064, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,128831732481,17105228294,135946601,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,128831732481,17105228294,135946601,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,93887139874,16543105809,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 105740591, 84171964, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70117104, 115463911, 112196064, 155454965, 169722927],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3398094, 3398094, 3731784, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5725860, 3395679, 3507332, 2480105, 2242506]⟩,
⟨49888,95454389539,14017448759,0,61995776,0,61995776,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 109402617, 88792057, 166785079, 166785079, 166785079, 166785079, 88792057, 88792057, 88792057, 88792057, 71286110, 117022631, 113710670, 155681704, 170826580],[3513148, 3513148, 3513148, 3513148, 3513148, 3513148, 3513148, 4567858, 3155116, 3155116, 3604458, 4483335, 2291429, 2291429, 2291429, 2291429, 4483335, 4483335, 4483335, 4483335, 5632804, 3352038, 3454670, 2476329, 2225821]⟩,
⟨53272,95216122534,17099506583,0,61995776,0,61995776,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 103052297, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69258936, 115463910, 112196064, 155288516, 169722927],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 3831891, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5800874, 3395679, 3507332, 2482877, 2242506]⟩,
⟨58946,99418113593,18888140929,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 110227711, 90597406, 170176208, 170176208, 170176208, 170176208, 90597406, 90597406, 90597406, 90597406, 71549499, 117631717, 114302518, 155732791, 170868862],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 3575770, 4392153, 2234958, 2234958, 2234958, 2234958, 4392153, 4392153, 4392153, 4392153, 5611837, 3334984, 3434092, 2475479, 2225310]⟩,
⟨51784,97522022397,14126175052,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 99727843, 91308796, 181446440, 181446440, 181446440, 181446440, 91308796, 91308796, 91308796, 91308796, 68197691, 118875748, 116269492, 155082678, 170330797],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 3972422, 4356223, 2097557, 2097557, 2097557, 2097557, 4356223, 4356223, 4356223, 4356223, 5897199, 3300153, 3373124, 2486305, 2232383]⟩,
⟨46746,93887139874,12290316541,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 101145736, 115377671, 115377671, 118517741, 84171964, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 74195874, 115463911, 112196064, 156246078, 169722927],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3912485, 3398094, 3398094, 3310177, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5401177, 3395679, 3507332, 2466931, 2242506]⟩,
⟨49416,93887139874,14170051382,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 106844663, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70469550, 115463911, 112196064, 155523325, 169722927],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 4800617, 3398094, 3398094, 3693396, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5697804, 3395679, 3507332, 2478967, 2242506]⟩,
⟨48940,93898177097,14671121628,0,61995776,0,61995776,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 105424369, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70016158, 115463911, 112196064, 155435386, 169722927],[3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 4930607, 3399200, 3399200, 3742779, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5733896, 3395679, 3507332, 2480431, 2242506]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 110799770, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 71732114, 115463910, 112196064, 155768210, 169722927],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3398094, 3398094, 3555880, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5597300, 3395679, 3507332, 2474889, 2242506]⟩,
⟨50132,93887139874,14361042953,0,61995776,0,61995776,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 108289041, 98442282, 184911853, 184911853, 184911853, 184911853, 98442282, 98442282, 98442282, 98442282, 70930630, 115463910, 116874305, 155612755, 170769515],[3597993, 3597993, 3597993, 3597993, 3597993, 3597993, 3597993, 4668422, 3223439, 3223439, 3643176, 4026766, 2055702, 2055702, 2055702, 2055702, 4026766, 4026766, 4026766, 4026766, 5661101, 3395679, 3356191, 2477478, 2226510]⟩,
⟨51867,102963737900,17099156421,0,61995776,0,61995776,[102660274, 102660273, 102660274, 102660274, 102660274, 102660274, 102660274, 80539507, 114687431, 114687431, 105127411, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 69921362, 115463911, 112196064, 155416999, 169722927],[3848462, 3848462, 3848462, 3848462, 3848462, 3848462, 3848462, 4957785, 3420709, 3420709, 3753104, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5741442, 3395679, 3507332, 2480737, 2242506]⟩]
private theorem success : checkAll pk2_29_29_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_4_0 lg mn ≤ 101435384826194772 := by decide +kernel
theorem cert : Cert pk2_29_29_4_0 ![5000000000000,1490000000000,0,0] 101435384826194772 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_4_0 101435384826194772 ≤ 103810426280872219 := by decide +kernel
end pk2_29_29_4_0_v

namespace pk2_29_29_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165988811484,0,0,511247368],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112502033677,15408121839,0,813687064],
![0,0,0,0],
![0,0,0,0],
![1082115442592,24205966530,464730242,0],
![0,56112830683,5859180443,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2334888814000,252921368652,0,237747139],
![4092688924308,145755160588,71742455848,1241489175],
![42869872125291,0,0,176106842],
![0,901709411838,33604506232,0],
![16790647291951,0,24003865390,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036033856612,93984744322,17076297045,526484195]
  | some i => match i.val with
    | 1 => ![440467756697,128832512484,17106304006,408005147]
    | 3 => ![440467756697,128832512484,17106304006,408005147]
    | 4 => ![440467756697,128832512484,17106304006,408005147]
    | 5 => ![972853704092,93984744322,17076297045,561241107]
    | 7 => ![1058282568181,95224249884,18092905545,514244743]
    | 9 => ![917749098152,95243934484,17100539285,598022363]
    | 10 => ![1064830779652,99418893596,18889187285,510642423]
    | 12 => ![849604568181,97674764948,20530231615,648316611]
    | 13 => ![1234759573872,93984744322,17076297045,505191164]
    | 15 => ![995484965692,93984747322,17076297045,548791199]
    | 16 => ![966371880352,93984747322,17076297045,565501879]
    | 17 => ![1076556593792,93984747322,17101068729,505191164]
    | 18 => ![1025091768181,93984744322,21043113039,532503651]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463911, 112196064, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,128831732481,17105228294,135946601,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,128831732481,17105228294,135946601,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463911, 112196064, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,93887139874,16543105809,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 105740591, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70117104, 115463910, 112196064, 155454965, 169722927],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3398094, 3398094, 3731784, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5725860, 3395679, 3507332, 2480105, 2242506]⟩,
⟨49888,95127639278,14088238595,0,61995776,0,61995776,[113136829, 113136829, 113136829, 113136829, 113136829, 113136829, 113136829, 87896692, 122246649, 122246649, 109908253, 87828830, 164975776, 164975776, 164975776, 164975776, 87828830, 87828830, 87828830, 87828830, 71447521, 116697659, 113394895, 155713011, 170852492],[3474622, 3474622, 3474622, 3474622, 3474622, 3474622, 3474622, 4528557, 3205774, 3205774, 3586878, 4531985, 2321559, 2321559, 2321559, 2321559, 4531985, 4531985, 4531985, 4531985, 5619955, 3361136, 3465650, 2475808, 2225508]⟩,
⟨53272,95216122534,17099506583,0,61995776,0,61995776,[98112947, 98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 103052297, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 69258936, 115463911, 112196064, 155288516, 169722927],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 3831891, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5800874, 3395679, 3507332, 2482877, 2242506]⟩,
⟨58946,99418113593,18888140929,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 110227711, 90597406, 170176208, 170176208, 170176208, 170176208, 90597406, 90597406, 90597406, 90597406, 71549499, 117631717, 114302518, 155732791, 170868862],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 3575770, 4392153, 2234958, 2234958, 2234958, 2234958, 4392153, 4392153, 4392153, 4392153, 5611837, 3334984, 3434092, 2475479, 2225310]⟩,
⟨51784,97522022397,14126175052,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 99727843, 91308796, 181446440, 181446440, 181446440, 181446440, 91308796, 91308796, 91308796, 91308796, 68197691, 118875748, 116269492, 155082678, 170330797],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 3972422, 4356223, 2097557, 2097557, 2097557, 2097557, 4356223, 4356223, 4356223, 4356223, 5897199, 3300153, 3373124, 2486305, 2232383]⟩,
⟨46746,93887139874,12290316541,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 101145736, 115377671, 115377671, 118517741, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 74195874, 115463910, 112196064, 156246078, 169722927],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3912485, 3398094, 3398094, 3310177, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5401177, 3395679, 3507332, 2466931, 2242506]⟩,
⟨49416,93887139874,14170051382,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 106844663, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70469550, 115463911, 112196064, 155523325, 169722927],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 4800617, 3398094, 3398094, 3693396, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5697804, 3395679, 3507332, 2478967, 2242506]⟩,
⟨48940,93898177097,14671121628,0,61995776,0,61995776,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 105424369, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70016158, 115463911, 112196064, 155435386, 169722927],[3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 4930607, 3399200, 3399200, 3742779, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5733896, 3395679, 3507332, 2480431, 2242506]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 110799770, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 71732114, 115463911, 112196064, 155768210, 169722927],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3398094, 3398094, 3555880, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5597300, 3395679, 3507332, 2474889, 2242506]⟩,
⟨50132,93887139874,14361042953,0,61995776,0,61995776,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 108289041, 98442282, 184911853, 184911853, 184911853, 184911853, 98442282, 98442282, 98442282, 98442282, 70930630, 115463910, 116874305, 155612755, 170769515],[3597993, 3597993, 3597993, 3597993, 3597993, 3597993, 3597993, 4668422, 3223439, 3223439, 3643176, 4026766, 2055702, 2055702, 2055702, 2055702, 4026766, 4026766, 4026766, 4026766, 5661101, 3395679, 3356191, 2477478, 2226510]⟩,
⟨45067,93887139874,13881537132,0,61995776,0,61995776,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 108822855, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 71101036, 115463910, 112196064, 155645807, 169722927],[3557321, 3557321, 3557321, 3557321, 3557321, 3557321, 3557321, 4619566, 3398094, 3398094, 3624616, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5647536, 3395679, 3507332, 2476927, 2242506]⟩]
private theorem success : checkAll pk2_29_29_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_5_0 lg mn ≤ 100552568549637304 := by decide +kernel
theorem cert : Cert pk2_29_29_5_0 ![5000000000000,1490000000000,0,0] 100552568549637304 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_5_0 100552568549637304 ≤ 102899008995298281 := by decide +kernel
end pk2_29_29_5_0_v

namespace pk2_29_29_8_0_v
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
![399529043004,39877581301,0,92885916],
![0,17403390067,5628599433,630430507],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2572847332753,418294952161,0,1821359786],
![3490506966796,0,63192977286,0],
![43732597226555,0,0,162404104],
![0,704421183326,41887928718,0],
![16790647291951,203458595319,23209558299,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394321934872,103820702941,18831971464,513872349]
  | some i => match i.val with
    | 1 => ![440467429085,121053098501,18861978427,406673145]
    | 3 => ![415725206354,121567011933,18861978427,431240375]
    | 4 => ![415725206354,121567011933,18861978427,431240375]
    | 5 => ![1429347420752,104228934731,18831971464,499311729]
    | 7 => ![1448792229852,104272839415,18831971464,498311063]
    | 9 => ![1329850979412,104140303167,18831971464,539799755]
    | 10 => ![1564293104772,106275429295,18831971464,466245237]
    | 12 => ![1440367414972,104741569289,20697527413,495532511]
    | 13 => ![1850476597532,104016737513,18831971464,503765455]
    | 15 => ![1485476988452,105093801993,18831971464,480328027]
    | 16 => ![1651501261032,108043241379,19881815164,429016279]
    | 17 => ![1604608267332,107017083970,19317300064,442536221]
    | 18 => ![1736394938941,109900961482,24991987171,406574003]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103705392, 103364560, 154422962, 169722927],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 6219425, 5103176, 3654464, 3654464, 3654464, 3654464, 5103176, 5103176, 5103176, 5103176, 6644448, 3804283, 3818691, 2497291, 2242506]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 103364560, 154348225, 169722927],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3818959, 3818691, 2498535, 2242506]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 103364560, 154348225, 169722927],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3818959, 3818691, 2498535, 2242506]⟩,
⟨53888,104120602478,14272972297,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 104718748, 103364560, 155937980, 169722927],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3677275, 3373284, 3373284, 4461612, 4524036, 2591566, 2591566, 2591566, 2591566, 4524036, 4524036, 4524036, 4524036, 5865235, 3767313, 3818691, 2472062, 2242506]⟩,
⟨49888,104164620824,12130393371,0,61995776,0,61995776,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986220, 87986220, 87986220, 68852676, 104802891, 103364560, 155996715, 169722927],[3366962, 3366962, 3366962, 3366962, 3366962, 3366962, 3366962, 3626518, 3329001, 3329001, 4413700, 4524036, 2565228, 2565228, 2565228, 2565228, 4524036, 4524036, 4524036, 4524036, 5837749, 3764387, 3818691, 2471084, 2242506]⟩,
⟨53272,103809270410,15287960098,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986221, 140668575, 140668575, 140668575, 140668575, 87986221, 87986221, 87986221, 87986221, 67000355, 104123620, 103364560, 155637441, 169722927],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 4730079, 4524036, 2759647, 2759647, 2759647, 2759647, 4524036, 4524036, 4524036, 4524036, 6005876, 3788005, 3818691, 2477067, 2242506]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 106375178, 103364560, 156345597, 169722927],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3340369, 3065958, 3065958, 4138227, 4524036, 2408778, 2408778, 2408778, 2408778, 4524036, 4524036, 4524036, 4524036, 5683327, 3709720, 3818691, 2465274, 2242506]⟩,
⟨51784,104634224238,12539291313,0,61995776,0,61995776,[117160142, 117160142, 117160142, 117160142, 117160142, 117160142, 117160142, 108135645, 117160142, 117160142, 89759773, 94698049, 149658031, 149658031, 149658031, 149658031, 94698049, 94698049, 94698049, 94698049, 68721472, 105700562, 105564900, 155971267, 171066237],[3348188, 3348188, 3348188, 3348188, 3348188, 3348188, 3348188, 3648510, 3348188, 3348188, 4434459, 4185042, 2576639, 2576639, 2576639, 2576639, 4185042, 4185042, 4185042, 4185042, 5849657, 3733176, 3737893, 2471507, 2222926]⟩,
⟨46746,103908040080,10129908286,0,61995776,0,61995776,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986220, 75108275, 104312424, 103364560, 157210043, 169722927],[3403816, 3403816, 3403816, 3403816, 3403816, 3403816, 3403816, 3704691, 3065958, 3065958, 3591787, 4524036, 2316635, 2316635, 2316635, 2316635, 4524036, 4524036, 4524036, 4524036, 5332163, 3781440, 3818691, 2450879, 2242506]⟩,
⟨49416,105010563687,11774075901,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986220, 87986220, 87986220, 69423985, 106375178, 103364560, 156107525, 169722927],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3530760, 3245455, 3245455, 4323309, 4524036, 2515537, 2515537, 2515537, 2515537, 4524036, 4524036, 4524036, 4524036, 5785893, 3709720, 3818691, 2469238, 2242506]⟩,
⟨48940,108028863112,11731783261,0,61995776,0,61995776,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 107649261, 104602583, 156609018, 170889420],[2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 3157060, 2898754, 2898754, 3958382, 4333301, 2290652, 2290652, 2290652, 2290652, 4333301, 4333301, 4333301, 4333301, 5575216, 3665421, 3771352, 2460887, 2225062]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 120466049, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 106964169, 103936882, 156467373, 170262181],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3255628, 2982514, 2982514, 4055087, 4435861, 2354170, 2354170, 2354170, 2354170, 4435861, 4435861, 4435861, 4435861, 5633348, 3689241, 3794498, 2463246, 2233526]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 110145735, 173737043, 173737043, 173737043, 173737043, 110145735, 110145735, 110145735, 110145735, 73331629, 113851325, 110629118, 156865447, 171806306],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 3785296, 3578621, 2190669, 2190669, 2190669, 2190669, 3578621, 3578621, 3578621, 3578621, 5469974, 3449780, 3561814, 2456617, 2213988]⟩,
⟨51867,103711580830,16957365854,0,61995776,0,61995776,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 87513441, 87986220, 145912682, 145912682, 145912682, 145912682, 87986220, 87986220, 87986220, 87986220, 68004390, 103936882, 103364560, 155832182, 169722927],[3464958, 3464958, 3464958, 3464958, 3464958, 3464958, 3464958, 3794498, 3464958, 3464958, 4547914, 4524036, 2644489, 2644489, 2644489, 2644489, 4524036, 4524036, 4524036, 4524036, 5914744, 3794498, 3818691, 2473824, 2242506]⟩]
private theorem success : checkAll pk2_29_29_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_8_0 lg mn ≤ 104886605304298604 := by decide +kernel
theorem cert : Cert pk2_29_29_8_0 ![5000000000000,1490000000000,0,0] 104886605304298604 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_8_0 104886605304298604 ≤ 107261646758976051 := by decide +kernel
end pk2_29_29_8_0_v

namespace pk2_29_29_9_0_v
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
![399529043004,56874316879,5628599433,723316423],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2572847332752,310585875938,0,339394789],
![3490506966796,107709076224,63192977286,1644369101],
![43732597226555,0,0,0],
![0,907879778645,41887928718,0],
![16790647291951,0,23209558299,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1281212306333,106369349910,18831971464,560158339]
  | some i => match i.val with
    | 1 => ![440467429086,121053098501,18861978427,406673145]
    | 3 => ![415725206355,121225540310,18861978427,431240375]
    | 4 => ![415725206355,121225540310,18861978427,431240375]
    | 5 => ![1429347420753,106369349910,18831971464,499703770]
    | 7 => ![1448792229853,106369349910,18831971464,492692835]
    | 9 => ![1329850979413,106369349910,18831971464,539799755]
    | 10 => ![1564293104773,106369349910,18831971464,466245237]
    | 12 => ![1379338159273,107290216258,21745078773,519355312]
    | 13 => ![1850476597533,106369349910,18831971464,466245237]
    | 15 => ![1485476988453,106369349910,18831971464,480328027]
    | 16 => ![1651501261033,108307685428,19881815164,429016279]
    | 17 => ![1604608267333,107109980790,19317300064,442536221]
    | 18 => ![1736394938942,109989494290,23367307013,406574003]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103705392, 103364560, 154422962, 169722927],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 6219425, 5103176, 3654464, 3654464, 3654464, 3654464, 5103176, 5103176, 5103176, 5103176, 6644448, 3804283, 3818691, 2497291, 2242506]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 103364560, 154348225, 169722927],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3818959, 3818691, 2498535, 2242506]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 103358206, 103364560, 154348225, 169722927],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3818959, 3818691, 2498535, 2242506]⟩,
⟨53888,106260227800,13798329907,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 103936882, 103364560, 155937980, 169722927],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3677275, 3373284, 3373284, 4461612, 4524036, 2591566, 2591566, 2591566, 2591566, 4524036, 4524036, 4524036, 4524036, 5865235, 3794498, 3818691, 2472062, 2242506]⟩,
⟨49888,106260227800,11676384022,0,61995776,0,61995776,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986220, 87986220, 87986220, 68852676, 103936882, 103364560, 155996715, 169722927],[3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3626518, 3329001, 3329001, 4413700, 4524036, 2565228, 2565228, 2565228, 2565228, 4524036, 4524036, 4524036, 4524036, 5837749, 3794498, 3818691, 2471084, 2242506]⟩,
⟨53272,106260227800,14771266645,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986220, 87986220, 67000355, 103936882, 103364560, 155637441, 169722927],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 4730079, 4524036, 2759647, 2759647, 2759647, 2759647, 4524036, 4524036, 4524036, 4524036, 6005876, 3794498, 3818691, 2477067, 2242506]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 103936882, 103364560, 156345597, 169722927],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3608605, 3065958, 3065958, 4138227, 4524036, 2408778, 2408778, 2408778, 2408778, 4524036, 4524036, 4524036, 4524036, 5683327, 3794498, 3818691, 2465274, 2242506]⟩,
⟨51784,107182871207,11970633882,0,61995776,0,61995776,[112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 103553878, 112196002, 112196002, 86782452, 94698049, 144693891, 144693891, 144693891, 144693891, 94698049, 94698049, 94698049, 94698049, 67771040, 105700562, 106800220, 155786922, 170913664],[3507334, 3507334, 3507334, 3507334, 3507334, 3507334, 3507334, 3810688, 3507334, 3507334, 4586494, 4185042, 2671253, 2671253, 2671253, 2671253, 4185042, 4185042, 4185042, 4185042, 5935924, 3733176, 3694942, 2474577, 2224769]⟩,
⟨46746,106260227800,9622799577,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986220, 75108275, 103936882, 103364560, 157210043, 169722927],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3608605, 3065958, 3065958, 3591787, 4524036, 2316635, 2316635, 2316635, 2316635, 4524036, 4524036, 4524036, 4524036, 5332163, 3794498, 3818691, 2450879, 2242506]⟩,
⟨49416,106260227800,11504899375,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109283336, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986220, 87986220, 87986220, 69423985, 103936882, 103364560, 156107525, 169722927],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3608605, 3245455, 3245455, 4323309, 4524036, 2515537, 2515537, 2515537, 2515537, 4524036, 4524036, 4524036, 4524036, 5785893, 3794498, 3818691, 2469238, 2242506]⟩,
⟨48940,108202303795,11695705689,0,61995776,0,61995776,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 107649261, 104602583, 156609018, 170889420],[2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 3157060, 2898754, 2898754, 3958382, 4333301, 2290652, 2290652, 2290652, 2290652, 4333301, 4333301, 4333301, 4333301, 5575216, 3665421, 3771352, 2460887, 2225062]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 116942536, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 105355372, 103936882, 156467373, 170262181],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3354280, 2982514, 2982514, 4055087, 4435861, 2354170, 2354170, 2354170, 2354170, 4435861, 4435861, 4435861, 4435861, 5633348, 3745178, 3794498, 2463246, 2233526]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 104301572, 173737043, 173737043, 173737043, 173737043, 104301572, 104301572, 104301572, 104301572, 73331629, 110870295, 108713225, 156865447, 171806306],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 3785296, 3781818, 2190669, 2190669, 2190669, 2190669, 3781818, 3781818, 3781818, 3781818, 5469974, 3553428, 3628428, 2456617, 2213988]⟩,
⟨45067,106260227800,11520359996,0,61995776,0,61995776,[104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 96187069, 104214393, 104214393, 81995356, 87986220, 136712282, 136712282, 136712282, 136712282, 87986220, 87986220, 87986220, 87986220, 66242885, 103936882, 103364560, 155490523, 169722927],[3784849, 3784849, 3784849, 3784849, 3784849, 3784849, 3784849, 4122098, 3784849, 3784849, 4871201, 4524036, 2846525, 2846525, 2846525, 2846525, 4524036, 4524036, 4524036, 4524036, 6074629, 3794498, 3818691, 2479513, 2242506]⟩]
private theorem success : checkAll pk2_29_29_9_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_9_0 lg mn ≤ 104582798273527026 := by decide +kernel
theorem cert : Cert pk2_29_29_9_0 ![5000000000000,1490000000000,0,0] 104582798273527026 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_9_0 104582798273527026 ≤ 106929238719188003 := by decide +kernel
end pk2_29_29_9_0_v

namespace pk2_29_4_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487318132587,0,0,378820374],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,749798031,0,68121618],
![0,0,0,0],
![0,0,0,0],
![1497439715917,26392809025,8877656045,574663408],
![0,73065265875,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1901900098776,425862825748,0,343512596],
![6100235842148,0,77103048516,1085160921],
![42432093660913,0,0,159019405],
![0,857669073525,53074464400,0],
![17337171977006,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1496253787906,117139475511,18858678634,476695663]
  | some i => match i.val with
    | 1 => ![440467563419,121053098501,18861978427,406673145]
    | 3 => ![415724972653,121053098501,18861978427,431240375]
    | 4 => ![415724972653,121053098501,18861978427,431240375]
    | 5 => ![1429347224026,106361456213,18831970939,499246719]
    | 7 => ![1448792033126,106361453213,18831970939,492692835]
    | 9 => ![1329850782686,106361453213,18831970939,539799755]
    | 10 => ![1564293239106,106361456213,18831970939,462188682]
    | 12 => ![1401431582706,106361453213,21477901605,509838635]
    | 13 => ![1564293239106,106361456213,18831970939,462188682]
    | 15 => ![1485477122786,106361456213,18831970939,480328027]
    | 16 => ![1651501064306,108130985151,19881814639,429016279]
    | 17 => ![1604608401666,107020257682,19317299539,442315900]
    | 18 => ![1736394780106,109985377723,24991997493,406574003]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 118315194, 89557786, 187224499, 187224499, 187224499, 187224499, 89557786, 89557786, 89557786, 89557786, 67388104, 127199363, 123599381, 159667295, 175429710],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 3315848, 4444661, 2027771, 2027771, 2027771, 2027771, 4444661, 4444661, 4444661, 4444661, 5970682, 3067106, 3167899, 2409959, 2170225]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002778, 127199362, 123599381, 159592557, 175429710],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 3349644, 4490808, 2027771, 2027771, 2027771, 2027771, 4490808, 4490808, 4490808, 4490808, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 127199363, 123599381, 159592557, 175429710],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 3349644, 4490808, 2027771, 2027771, 2027771, 2027771, 4490808, 4490808, 4490808, 4490808, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨53888,106260227800,13798329907,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 142784005, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 75199132, 127199363, 123599381, 161182312, 175429710],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3677275, 3373284, 3373284, 2713193, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5325878, 3067106, 3167899, 2384730, 2170225]⟩,
⟨49888,106260227800,11676384022,0,61995776,0,61995776,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 143732625, 99673474, 187224499, 170456466, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75501954, 127199362, 123599381, 161241047, 175429710],[3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3626518, 3329001, 3329001, 2692362, 3974721, 2027771, 2230291, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5304931, 3067106, 3167899, 2383752, 2170225]⟩,
⟨53272,106260227800,14771266645,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 137930049, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 73649633, 127199362, 123599381, 160881773, 175429710],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 2819784, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5444660, 3067106, 3167899, 2389735, 2170225]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 110060000, 127240336, 127240336, 149367373, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 77300700, 127199363, 123599381, 161589930, 175429710],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3581601, 3065958, 3065958, 2581480, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5180507, 3067106, 3167899, 2377942, 2170225]⟩,
⟨51784,106260227800,12176495281,0,61995776,0,61995776,[113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 105212537, 113993085, 113993085, 141422125, 107048402, 205104556, 205104556, 205104556, 205104556, 107048402, 107048402, 107048402, 107048402, 74764387, 127199362, 126719957, 161097990, 176675681],[3444851, 3444851, 3444851, 3444851, 3444851, 3444851, 3444851, 3750144, 3444851, 3444851, 2743099, 3686312, 1820199, 1820199, 1820199, 1820199, 3686312, 3686312, 3686312, 3686312, 5355950, 3067106, 3080528, 2386134, 2155177]⟩,
⟨46746,106260227800,9622799577,0,61995776,0,61995776,[127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 110060000, 127240337, 127240337, 149367373, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 77300700, 127199363, 123599381, 161589930, 175429710],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3581601, 3065958, 3065958, 2581480, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5180507, 3067106, 3167899, 2377942, 2170225]⟩,
⟨49416,106260227800,11504899375,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 110060000, 120829392, 120829392, 145522308, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 76073263, 127199363, 123599381, 161351858, 175429710],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3581601, 3245455, 3245455, 2653061, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5265412, 3067106, 3167899, 2381906, 2170225]⟩,
⟨48940,108114013745,11714070992,0,61995776,0,61995776,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 153621836, 103449891, 194318038, 194318038, 194318038, 194318038, 103449891, 103449891, 103449891, 103449891, 78658826, 128473445, 124837404, 161853350, 176596203],[2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 3157060, 2898754, 2898754, 2510632, 3815084, 1942097, 1942097, 1942097, 1942097, 3815084, 3815084, 3815084, 3815084, 5086562, 3031433, 3133237, 2373555, 2156137]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 117297946, 130519585, 130519585, 151334154, 101419261, 190503747, 190503747, 190503747, 190503747, 101419261, 101419261, 101419261, 101419261, 77928543, 127788354, 124171702, 161711706, 175968964],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3344329, 2982514, 2982514, 2548728, 3900923, 1988165, 1988165, 1988165, 1988165, 3900923, 3900923, 3900923, 3900923, 5137078, 3050615, 3151875, 2375914, 2163712]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 157763386, 119417795, 228848452, 228848452, 228848452, 228848452, 119417795, 119417795, 119417795, 119417795, 79980907, 131002416, 130863938, 162109780, 177513089],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 2441664, 3284977, 1624672, 1624672, 1624672, 1624672, 3284977, 3284977, 3284977, 3284977, 4995111, 2971911, 2974952, 2369285, 2145063]⟩,
⟨57995,117138695508,18857591365,0,61995776,0,61995776,[121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 112331328, 121705977, 121705977, 146048054, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 76241094, 127199363, 123599381, 161384410, 175429710],[3220912, 3220912, 3220912, 3220912, 3220912, 3220912, 3220912, 3502629, 3220912, 3220912, 2641516, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5253803, 3067106, 3167899, 2381364, 2170225]⟩]
private theorem success : checkAll pk2_29_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_4_0_0 lg mn ≤ 112568736645327886 := by decide +kernel
theorem cert : Cert pk2_29_4_0_0 ![5000000000000,1490000000000,0,0] 112568736645327886 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_4_0_0 112568736645327886 ≤ 115015608830846697 := by decide +kernel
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
![1605823504520,22040476109,7303561277,0],
![0,76483960818,0,476882585],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1977601047257,423182245178,0,322540399],
![6100235842148,0,79911131520,999665219],
![42432093660913,0,0,128177894],
![0,857669073525,28254271331,0],
![17337171977006,0,24820193069,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1037840585365,116014277411,19071055130,526349198]
  | some i => match i.val with
    | 1 => ![440467522994,126520914872,17627990191,408005147]
    | 3 => ![440467522994,126520914872,17627990191,408005147]
    | 4 => ![440467522994,126520914872,17627990191,408005147]
    | 5 => ![972853507365,92842707321,17597982703,566844590]
    | 7 => ![1067768740425,93786186395,18692264873,536197870]
    | 9 => ![917748901425,92842707321,17622225469,598022363]
    | 10 => ![1064830734479,96201252762,19601279016,511500718]
    | 12 => ![849604334479,95146239173,21077904409,648316611]
    | 13 => ![1234135991165,92842707321,17597982703,566844590]
    | 15 => ![995484768965,92842707321,17597982703,566844590]
    | 16 => ![941619651665,92842707321,17597982703,582056863]
    | 17 => ![1076556728125,93899995019,17597982703,566844590]
    | 18 => ![1044082734479,93245251763,21180972373,522863396]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126520134869,17626914479,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 127199362, 123599381, 159592557, 175429710],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 3464950, 4642031, 2267018, 2267018, 2267018, 2267018, 4642031, 4642031, 4642031, 4642031, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,126520134869,17626914479,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 127199362, 123599381, 159592557, 175429710],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 3464950, 4642031, 2267018, 2267018, 2267018, 2267018, 4642031, 4642031, 4642031, 4642031, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,126520134869,17626914479,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 127199362, 123599381, 159592557, 175429710],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 3464950, 4642031, 2267018, 2267018, 2267018, 2267018, 4642031, 4642031, 4642031, 4642031, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨53888,92741481908,16797252098,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 131289819, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72708836, 127199362, 123599381, 160699297, 175429710],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3379798, 3379798, 2965600, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5519550, 3067106, 3167899, 2392773, 2170225]⟩,
⟨49888,93686185048,14400526970,0,61995776,0,61995776,[114150983, 114150983, 114150983, 114150983, 114150983, 114150983, 114150983, 88608884, 126178141, 126178141, 135920277, 93509867, 175646911, 175646911, 175646911, 175646911, 93509867, 93509867, 93509867, 93509867, 74186989, 128527761, 124890182, 160985998, 176582991],[3439361, 3439361, 3439361, 3439361, 3439361, 3439361, 3439361, 4492587, 3095698, 3095698, 2863917, 4245053, 2167602, 2167602, 2167602, 2167602, 4245053, 4245053, 4245053, 4245053, 5401884, 3029913, 3131759, 2387999, 2156296]⟩,
⟨53272,92741481908,17621192767,0,61995776,0,61995776,[98112947, 98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 128601524, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 71850668, 127199362, 123599381, 160532848, 175429710],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 3027847, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5587863, 3067106, 3167899, 2395545, 2170225]⟩,
⟨58946,96200472759,19600232660,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 135776939, 96682810, 181606900, 181606900, 181606900, 181606900, 96682810, 96682810, 96682810, 96682810, 74141231, 129598244, 125930369, 160977123, 176575646],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 2867065, 4101142, 2095619, 2095619, 2095619, 2095619, 4101142, 4101142, 4101142, 4101142, 5405527, 3002746, 3102635, 2388147, 2156385]⟩,
⟨51784,95047381770,14678320093,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 125277070, 94827526, 191766102, 191766102, 191766102, 191766102, 94827526, 94827526, 94827526, 94827526, 70789423, 129905821, 127703437, 160327010, 176037580],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 3120927, 4179569, 1972919, 1972919, 1972919, 1972919, 4179569, 4179569, 4179569, 4179569, 5672341, 2995992, 3052992, 2398973, 2162883]⟩,
⟨46746,92741481908,12537309214,0,61995776,0,61995776,[109734414, 109734414, 109734414, 109734414, 109734414, 109734414, 109734414, 101098907, 118902578, 118902578, 144036538, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 76777892, 127199362, 123599381, 161488527, 175429710],[3592922, 3592922, 3592922, 3592922, 3592922, 3592922, 3592922, 3914465, 3299402, 3299402, 2685688, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5216671, 3067106, 3167899, 2379631, 2170225]⟩,
⟨49416,92741481908,14416825078,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 118450550, 118450550, 132393890, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 73061282, 127199362, 123599381, 160767657, 175429710],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 4800617, 3312058, 3312058, 2941355, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5491494, 3067106, 3167899, 2391635, 2170225]⟩,
⟨48940,92741481908,14911726971,0,61995776,0,61995776,[100664875, 100664875, 100664875, 100664875, 100664875, 100664875, 100664875, 79138234, 112692032, 112692032, 129766064, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72222417, 127199362, 123599381, 160604952, 175429710],[3932812, 3932812, 3932812, 3932812, 3932812, 3932812, 3932812, 5053401, 3490088, 3490088, 2999061, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5558271, 3067106, 3167899, 2394344, 2170225]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 118902578, 118902578, 136348997, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74323846, 127199362, 123599381, 161012543, 175429710],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3299402, 3299402, 2854503, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5390990, 3067106, 3167899, 2387557, 2170225]⟩,
⟨50132,93144553019,14523007391,0,61995776,0,61995776,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 134764751, 102009153, 192463001, 192463001, 192463001, 192463001, 102009153, 102009153, 102009153, 102009153, 73818117, 127766143, 127766143, 160914452, 176523776],[3527403, 3527403, 3527403, 3527403, 3527403, 3527403, 3527403, 4583627, 3166595, 3166595, 2889292, 3875987, 1964502, 1964502, 1964502, 1964502, 3875987, 3875987, 3875987, 3875987, 5431248, 3051237, 3051237, 2389190, 2157011]⟩,
⟨57995,116013497408,19069967861,0,61995776,0,61995776,[110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 86362010, 122978615, 122978615, 134460215, 94775207, 178023700, 178023700, 178023700, 178023700, 94775207, 94775207, 94775207, 94775207, 73720902, 128954660, 125304999, 160895597, 176508170],[3550606, 3550606, 3550606, 3550606, 3550606, 3550606, 3550606, 4611500, 3185280, 3185280, 2895980, 4181780, 2138896, 2138896, 2138896, 2138896, 4181780, 4181780, 4181780, 4181780, 5438986, 3017960, 3120145, 2389504, 2157200]⟩]
private theorem success : checkAll pk2_29_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_4_4_0 lg mn ≤ 107558737110026618 := by decide +kernel
theorem cert : Cert pk2_29_4_4_0 ![5000000000000,1490000000000,0,0] 107558737110026618 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_4_4_0 107558737110026618 ≤ 110005609295545429 := by decide +kernel
end pk2_29_4_4_0_v

namespace pk2_29_5_0_0_v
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
![1497439715917,26662077778,3274801440,574663408],
![0,73261725125,5602854605,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1901900098776,228137579070,77103048516,1587692920],
![6100235842148,197725246678,0,0],
![0,0,0,0],
![42432093660913,641043017805,53074464400,0],
![17337171977006,216626055720,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394322069206,103812806243,18831970939,512814471]
  | some i => match i.val with
    | 1 => ![440467563419,121053098501,18861978427,406673145]
    | 3 => ![415724972653,121207841861,18861978427,431240375]
    | 4 => ![415724972653,121207840869,18861978427,431240375]
    | 5 => ![1429347224026,104137327143,18831970939,499246719]
    | 7 => ![1448792033126,104181321455,18831970939,498311063]
    | 9 => ![1329850782686,104128627646,18831970939,539799755]
    | 10 => ![1564293239106,106275429295,18831970939,462188682]
    | 12 => ![1446249161266,104488922815,20935887989,493549903]
    | 13 => ![1850476731866,103929396850,18831970939,503765455]
    | 15 => ![1485477122786,105026666597,18831970939,480328027]
    | 16 => ![1651501064306,108043241379,19881814639,429016279]
    | 17 => ![1604608401666,107017083970,19317299539,442315902]
    | 18 => ![1736394780106,109983864289,24320573989,406574003]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 118315194, 89557786, 187224499, 187224499, 187224499, 187224499, 89557786, 89557786, 89557786, 89557786, 67388104, 127199362, 123599381, 159667295, 175429710],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 3315848, 4444661, 2027771, 2027771, 2027771, 2027771, 4444661, 4444661, 4444661, 4444661, 5970682, 3067106, 3167899, 2409959, 2170225]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 127199362, 123599381, 159592557, 175429710],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 3349644, 4490808, 2027771, 2027771, 2027771, 2027771, 4490808, 4490808, 4490808, 4490808, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002778, 127199362, 123599381, 159592557, 175429710],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 3349644, 4490808, 2027771, 2027771, 2027771, 2027771, 4490808, 4490808, 4490808, 4490808, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨53888,104120602478,14272972297,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 142784005, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 75199132, 127199362, 123599381, 161182312, 175429710],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3677275, 3373284, 3373284, 2713193, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5325878, 3067106, 3167899, 2384730, 2170225]⟩,
⟨49888,104164620824,12130393371,0,61995776,0,61995776,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 143732625, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75501954, 127199362, 123599381, 161241047, 175429710],[3366962, 3366962, 3366962, 3366962, 3366962, 3366962, 3366962, 3626518, 3329001, 3329001, 2692362, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5304931, 3067106, 3167899, 2383752, 2170225]⟩,
⟨53272,103809270410,15287960098,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 137930049, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 73649633, 127199362, 123599381, 160881773, 175429710],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 2819784, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5444660, 3067106, 3167899, 2389735, 2170225]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 149367373, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 77300700, 127199362, 123599381, 161589930, 175429710],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3340369, 3065958, 3065958, 2581480, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5180507, 3067106, 3167899, 2377942, 2170225]⟩,
⟨51784,104388589030,12594097761,0,61995776,0,61995776,[117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 108577229, 117638579, 117638579, 143608567, 107242667, 201442306, 201442306, 201442306, 201442306, 107242667, 107242667, 107242667, 107242667, 75462352, 128151340, 126080790, 161233366, 176787725],[3334792, 3334792, 3334792, 3334792, 3334792, 3334792, 3334792, 3633156, 3334792, 3334792, 2695086, 3679558, 1856052, 1856052, 1856052, 1856052, 3679558, 3679558, 3679558, 3679558, 5307670, 3040452, 3098424, 2383880, 2153823]⟩,
⟨46746,103908040080,10129908286,0,61995776,0,61995776,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240337, 127240337, 149367373, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 81757553, 127199362, 123599381, 162454376, 175429710],[3403816, 3403816, 3403816, 3403816, 3403816, 3403816, 3403816, 3704691, 3065958, 3065958, 2581480, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 4885344, 3067106, 3167899, 2363547, 2170225]⟩,
⟨49416,105010563687,11774075901,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 145522308, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 76073263, 127199362, 123599381, 161351858, 175429710],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3530760, 3245455, 3245455, 2653061, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5265412, 3067106, 3167899, 2381906, 2170225]⟩,
⟨48940,108028863112,11731783261,0,61995776,0,61995776,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 153621836, 103449891, 194318038, 194318038, 194318038, 194318038, 103449891, 103449891, 103449891, 103449891, 78658826, 128473445, 124837404, 161853350, 176596203],[2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 3157060, 2898754, 2898754, 2510632, 3815084, 1942097, 1942097, 1942097, 1942097, 3815084, 3815084, 3815084, 3815084, 5086562, 3031433, 3133237, 2373555, 2156137]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 120466049, 130519585, 130519585, 151334154, 101419261, 190503747, 190503747, 190503747, 190503747, 101419261, 101419261, 101419261, 101419261, 77928543, 127788354, 124171702, 161711706, 175968964],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3255628, 2982514, 2982514, 2548728, 3900923, 1988165, 1988165, 1988165, 1988165, 3900923, 3900923, 3900923, 3900923, 5137078, 3050615, 3151875, 2375914, 2163712]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 157763386, 119417795, 224311804, 224311804, 224311804, 224311804, 119417795, 119417795, 119417795, 119417795, 79980907, 133117773, 130072165, 162109780, 177513089],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 2441664, 3284977, 1662030, 1662030, 1662030, 1662030, 3284977, 3284977, 3284977, 3284977, 4995111, 2925459, 2992339, 2369285, 2145063]⟩,
⟨51867,103711580830,16957365854,0,61995776,0,61995776,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 141075285, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 74653668, 127199362, 123599381, 161076515, 175429710],[3464958, 3464958, 3464958, 3464958, 3464958, 3464958, 3464958, 3794498, 3464958, 3464958, 2750716, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5364735, 3067106, 3167899, 2386492, 2170225]⟩]
private theorem success : checkAll pk2_29_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_5_0_0 lg mn ≤ 110896075151438039 := by decide +kernel
theorem cert : Cert pk2_29_5_0_0 ![5000000000000,1490000000000,0,0] 110896075151438039 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_5_0_0 110896075151438039 ≤ 113271116606115486 := by decide +kernel
end pk2_29_5_0_0_v

namespace pk2_29_5_4_0_v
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
![1605823504520,23372168728,4246015888,0],
![0,76481250860,3579231573,538652233],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1977601047257,221525019417,0,1291364106],
![6100235842148,201657225761,79911131520,0],
![0,0,0,159019405],
![42432093660913,857669073525,28255823842,0],
![17337171977006,0,24818640558,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960284814465,102964517903,17100209986,569573063]
  | some i => match i.val with
    | 1 => ![440467522994,128832512484,17106304006,408005147]
    | 3 => ![440467522994,128832512484,17106304006,408005147]
    | 4 => ![440467522994,128832512484,17106304006,408005147]
    | 5 => ![972853507365,93988365287,17076296519,561241107]
    | 7 => ![1042478734479,95216524193,18500893489,522938855]
    | 9 => ![917748901425,95243934484,17100539285,598022363]
    | 10 => ![1064830734479,99418893596,18889187285,510642423]
    | 12 => ![849604334479,97668908056,20530245681,648316611]
    | 13 => ![1234759708205,93988365287,17076296519,505074943]
    | 15 => ![995484768965,93988365287,17076296519,548791199]
    | 16 => ![966371683625,93988365287,17076296519,565501879]
    | 17 => ![1076556728125,93988365287,17101068729,505074943]
    | 18 => ![1025091934479,93988368287,20338364977,532503651]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 113415033, 85848647, 168250965, 168250965, 168250965, 168250965, 85848647, 85848647, 85848647, 85848647, 67002779, 127199362, 123599381, 159592557, 175429710],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502177, 5210922, 5210922, 3464950, 4642031, 2267018, 2267018, 2267018, 2267018, 4642031, 4642031, 4642031, 4642031, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 127199362, 123599381, 159592557, 175429710],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 3464950, 4642031, 2267018, 2267018, 2267018, 2267018, 4642031, 4642031, 4642031, 4642031, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 127199362, 123599381, 159592557, 175429710],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 3464950, 4642031, 2267018, 2267018, 2267018, 2267018, 4642031, 4642031, 4642031, 4642031, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨53888,93887139874,16543105809,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 131289819, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72708836, 127199362, 123599381, 160699297, 175429710],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3398094, 3398094, 2965600, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5519550, 3067106, 3167899, 2392773, 2170225]⟩,
⟨49888,95116923723,14090560100,0,61995776,0,61995776,[111447301, 111447301, 111447301, 111447301, 111447301, 111447301, 111447301, 86710217, 123474458, 123474458, 134686486, 94698049, 177878768, 177878768, 177878768, 177878768, 94698049, 94698049, 94698049, 94698049, 73793133, 128928628, 125279705, 160909606, 176519766],[3533366, 3533366, 3533366, 3533366, 3533366, 3533366, 3533366, 4590790, 3171397, 3171397, 2891011, 4185042, 2140646, 2140646, 2140646, 2140646, 4185042, 4185042, 4185042, 4185042, 5433236, 3018689, 3120853, 2389271, 2157060]⟩,
⟨53272,95216122534,17099506583,0,61995776,0,61995776,[98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 128601524, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 71850668, 127199362, 123599381, 160532848, 175429710],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 3027847, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5587863, 3067106, 3167899, 2395545, 2170225]⟩,
⟨58946,99418113593,18888140929,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 135776939, 95997898, 180320376, 180320376, 180320376, 180320376, 95997898, 95997898, 95997898, 95997898, 74141231, 129367169, 125705834, 160977123, 176575646],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 2867065, 4130095, 2111157, 2111157, 2111157, 2111157, 4130095, 4130095, 4130095, 4130095, 5405527, 3007820, 3108922, 2388147, 2156385]⟩,
⟨51784,97522022397,14126175052,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 125277070, 94827526, 191590608, 191590608, 191590608, 191590608, 94827526, 94827526, 94827526, 94827526, 70789423, 130172487, 127672809, 160327010, 176037580],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 3120927, 4179569, 1975038, 1975038, 1975038, 1975038, 4179569, 4179569, 4179569, 4179569, 5672341, 2990136, 3053850, 2398973, 2162883]⟩,
⟨46746,93887139874,12290316541,0,61995776,0,61995776,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 144066968, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 76787606, 127199362, 123599381, 161490411, 175429710],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3912485, 3398094, 3398094, 2685020, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5215999, 3067106, 3167899, 2379599, 2170225]⟩,
⟨49416,93887139874,14170051382,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 132393890, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 73061282, 127199362, 123599381, 160767657, 175429710],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 4800617, 3398094, 3398094, 2941355, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5491494, 3067106, 3167899, 2391635, 2170225]⟩,
⟨48940,93898177097,14671121628,0,61995776,0,61995776,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 130973597, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72607890, 127199362, 123599381, 160679718, 175429710],[3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 4930607, 3399200, 3399200, 2972544, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5527586, 3067106, 3167899, 2393099, 2170225]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 136348997, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74323846, 127199362, 123599381, 161012543, 175429710],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3398094, 3398094, 2854503, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5390990, 3067106, 3167899, 2387557, 2170225]⟩,
⟨50132,93887139874,14361042953,0,61995776,0,61995776,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 133838269, 101307860, 190294493, 190294493, 190294493, 190294493, 101307860, 101307860, 101307860, 101307860, 73522362, 127199362, 127199363, 160857088, 176476299],[3597993, 3597993, 3597993, 3597993, 3597993, 3597993, 3597993, 4668422, 3223439, 3223439, 2909637, 3905632, 1990692, 1990692, 1990692, 1990692, 3905632, 3905632, 3905632, 3905632, 5454791, 3067106, 3067106, 2390146, 2157585]⟩,
⟨51867,102963737900,17099156421,0,61995776,0,61995776,[102660274, 102660273, 102660274, 102660274, 102660274, 102660274, 102660274, 80539507, 114687431, 114687431, 130676639, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72513094, 127199362, 123599381, 160661332, 175429710],[3848462, 3848462, 3848462, 3848462, 3848462, 3848462, 3848462, 4957785, 3420709, 3420709, 2979065, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5535132, 3067106, 3167899, 2393405, 2170225]⟩]
private theorem success : checkAll pk2_29_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_5_4_0 lg mn ≤ 105132600223277615 := by decide +kernel
theorem cert : Cert pk2_29_5_4_0 ![5000000000000,1490000000000,0,0] 105132600223277615 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_5_4_0 105132600223277615 ≤ 107507641677955062 := by decide +kernel
end pk2_29_5_4_0_v

namespace pk2_29_8_0_0_v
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
![722160811493,73242454658,7442460492,664066134],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219180465841,439065524698,0,373000947],
![5632854796916,0,71153775944,1388378108],
![43065895001329,0,0,0],
![0,647772930017,36221482866,0],
![17337171977006,215407551191,23238889246,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935069971901,114619894024,19830531352,459364828]
  | some i => match i.val with
    | 1 => ![440467522995,116949629807,19860538839,406651362]
    | 3 => ![440467522995,116949629807,19860538839,406651362]
    | 4 => ![440467522995,116949629807,19860538839,406651362]
    | 5 => ![1873480893741,114619897024,19830531352,459364828]
    | 7 => ![1889593583941,114619897024,19830531352,459364828]
    | 9 => ![1726134147415,114619897024,21739270642,497818893]
    | 10 => ![2050184499801,116196620658,20516101852,430384440]
    | 12 => ![1961298200401,116415004576,23439377506,434619855]
    | 13 => ![2457624345581,114619897024,19830531352,459364828]
    | 15 => ![1967954823821,115005595246,19830531352,459364828]
    | 16 => ![2274882547415,119990125844,22764284754,371105063]
    | 17 => ![2124119467481,117267490306,21255953152,399822451]
    | 18 => ![2448001424561,123416309324,28570160802,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616475, 129599840, 129599840, 129599840, 129599840, 85616475, 85616475, 85616475, 85616475, 64411046, 119449474, 116068829, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616475, 129599840, 129599840, 129599840, 129599840, 85616475, 85616475, 85616475, 85616475, 64411047, 119449475, 116068829, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨53888,114511539438,11967905564,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 119449475, 116068829, 161643121, 175429710],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3083075, 4041114, 2169379, 2169379, 2169379, 2169379, 4041114, 4041114, 4041114, 4041114, 5340814, 3284090, 3378743, 2377056, 2170225]⟩,
⟨49888,114511539438,9888752721,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102845, 98102844, 98102844, 98102844, 75234135, 119449475, 116068829, 161691791, 175429710],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3061067, 4041114, 2156222, 2156222, 2156222, 2156222, 4041114, 4041114, 4041114, 4041114, 5323457, 3284090, 3378743, 2376246, 2170225]⟩,
⟨53272,114511539438,13031783651,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102845, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 119449475, 118320076, 161198045, 176758492],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3284337, 4041114, 2312210, 2312210, 2312210, 2312210, 4041114, 4041114, 4041114, 4041114, 5521168, 3284090, 3315711, 2384468, 2154176]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 120281478, 116877285, 162176872, 176191455],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2878647, 3936868, 2025081, 2025081, 2025081, 2025081, 3936868, 3936868, 3936868, 3936868, 5150460, 3260795, 3356107, 2368168, 2161025]⟩,
⟨51784,116308955319,9934410107,0,61995776,0,61995776,[132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 130913186, 111085450, 181437355, 181437355, 181437355, 181437355, 111085450, 111085450, 111085450, 111085450, 76350822, 121976918, 120324919, 161908382, 177346402],[2936616, 2936616, 2936616, 2936616, 2936616, 2936616, 2936616, 2936616, 2936616, 2936616, 2973871, 3545947, 2097666, 2097666, 2097666, 2097666, 3545947, 3545947, 3545947, 3545947, 5246213, 3213326, 3259579, 2372639, 2147076]⟩,
⟨46746,114511539438,7843897342,0,61995776,0,61995776,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 155126578, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 119449475, 116068829, 163407585, 175429710],[2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2485574, 4041114, 2063403, 2063403, 2063403, 2063403, 4041114, 4041114, 4041114, 4041114, 4747201, 3284090, 3378743, 2347673, 2170225]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059793, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 131237933, 98102844, 181887434, 181887434, 181887434, 170456466, 98102844, 98102844, 98102844, 98102844, 76454489, 119449475, 116068829, 161928489, 175429710],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2966739, 4041114, 2092230, 2092230, 2092230, 2230291, 4041114, 4041114, 4041114, 4041114, 5239042, 3284090, 3378743, 2372304, 2170225]⟩,
⟨48940,119975162320,9246821416,0,61995776,0,61995776,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 123010241, 119528819, 162855595, 178130363],[2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2637928, 3630381, 1841589, 1841589, 1841589, 1841589, 3630381, 3630381, 3630381, 3630381, 4916457, 3184394, 3281868, 2356865, 2137607]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 143618593, 143618593, 138856464, 103230260, 192446234, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 121179355, 117749751, 162400200, 177013512],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2799440, 3824368, 1964704, 1964704, 1964704, 1964704, 3824368, 3824368, 3824368, 3824368, 5070813, 3235656, 3331679, 2364449, 2151096]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 214344946, 129541505, 129541505, 129541505, 129541505, 83930453, 130056207, 126375371, 163378518, 178563160],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2493391, 3003992, 1744106, 1744106, 1744106, 1744106, 3003992, 3003992, 3003992, 3003992, 4756113, 2992690, 3090176, 2348157, 2132380]⟩,
⟨57995,114511539438,19353456226,0,61995776,0,61995776,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 129633641, 98102844, 179663987, 179663987, 179663987, 179663987, 98102845, 98102844, 98102844, 98102844, 75942360, 119449474, 116068829, 161829157, 175429710],[2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 3001969, 4041114, 2119085, 2119085, 2119085, 2119085, 4041114, 4041114, 4041114, 4041114, 5274467, 3284090, 3378743, 2373958, 2170225]⟩]
private theorem success : checkAll pk2_29_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_8_0_0 lg mn ≤ 115824853171441632 := by decide +kernel
theorem cert : Cert pk2_29_8_0_0 ![5000000000000,1490000000000,0,0] 115824853171441632 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_8_0_0 115824853171441632 ≤ 118271725356960443 := by decide +kernel
end pk2_29_8_0_0_v

namespace pk2_29_8_8_0_v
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
![148113896892,49840202810,5694740656,737916067],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,462314698864,0,389431225],
![4903369256140,0,76548078861,1196040642],
![1065232991527,0,0,0],
![42990690694330,863333558890,55813789031,0],
![17337171977006,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935069971903,114620121820,19830531352,466635130]
  | some i => match i.val with
    | 1 => ![440467522996,116657177140,19860538839,407106783]
    | 3 => ![440467522996,116657176601,19860538839,407106783]
    | 4 => ![440467522996,116657176601,19860538839,407106783]
    | 5 => ![1873480893743,114620121820,19830531352,470486770]
    | 7 => ![1889593583943,114620121820,19830531352,466635130]
    | 9 => ![1726134147417,114620121820,21026435152,519476042]
    | 10 => ![2050184499803,116196620658,20516101852,431366269]
    | 12 => ![1933617347417,117569648988,23199729744,453522258]
    | 13 => ![2457624345583,114620121820,19830531352,466635130]
    | 15 => ![1967954823823,115096062372,19830531352,465992281]
    | 16 => ![2274882547417,119990125844,22764284793,371105063]
    | 17 => ![2124119467483,117267490306,21255953152,399781802]
    | 18 => ![2448001424563,123425223490,27262637321,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 107343770, 120369045, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3258343, 2411203, 2170225]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 120369045, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3258343, 2411203, 2170225]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 120369045, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3258343, 2411203, 2170225]⟩,
⟨53888,114511539438,11967905564,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 115644612, 119234224, 161643121, 175429710],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 4019085, 4330601, 2847090, 2847090, 2847090, 2847090, 4330601, 4330601, 4330601, 4330601, 5661497, 3390620, 3290117, 2377056, 2170225]⟩,
⟨49888,114511539438,9888752721,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 115841633, 119234224, 161691791, 175429710],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3985857, 4330601, 2823167, 2823167, 2823167, 2823167, 4330601, 4330601, 4330601, 4330601, 5641522, 3385104, 3290117, 2376246, 2170225]⟩,
⟨53272,114511539438,13031783651,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 113842911, 119234224, 161198045, 176758492],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 4349817, 4330601, 3080416, 3080416, 3080416, 3080416, 4330601, 4330601, 4330601, 4330601, 5857872, 3450073, 3290117, 2384468, 2154176]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 117805279, 121177501, 162176872, 176191455],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 3679494, 4206047, 2593691, 2593691, 2593691, 2593691, 4206047, 4206047, 4206047, 4206047, 5442438, 3330125, 3235708, 2368168, 2161025]⟩,
⟨51784,117464940737,9676485135,0,61995776,0,61995776,[130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 101557746, 103936882, 140752582, 140752582, 140752582, 140752582, 103936882, 103936882, 103936882, 103936882, 71862190, 116379939, 123387161, 161824769, 177277200],[2977715, 2977715, 2977715, 2977715, 2977715, 2977715, 2977715, 2977715, 2977715, 2977715, 3895069, 3794498, 2757802, 2757802, 2757802, 2757802, 3794498, 3794498, 3794498, 3794498, 5586946, 3370032, 3173841, 2374031, 2147912]⟩,
⟨46746,114511539438,7843897342,0,61995776,0,61995776,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 127121557, 91816082, 172465344, 172465344, 172465344, 172465344, 91816083, 91816082, 91816082, 91816082, 80022767, 119234224, 119234224, 163407585, 175429710],[2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 3069284, 4330601, 2206028, 2206028, 2206028, 2206028, 4330601, 4330601, 4330601, 4330601, 4992215, 3290117, 3290117, 2347673, 2170225]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 116799806, 119904390, 161928489, 175429710],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 3824256, 4330601, 2706820, 2706820, 2706820, 2706820, 4330601, 4330601, 4330601, 4330601, 5544378, 3358276, 3271353, 2372304, 2170225]⟩,
⟨48940,119975162320,9246821416,0,61995776,0,61995776,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 120552805, 123829035, 162855595, 178130363],[2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 3318892, 3860720, 2340695, 2340695, 2340695, 2340695, 3860720, 3860720, 3860720, 3860720, 5189074, 3253199, 3161469, 2356865, 2137607]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618592, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 118709330, 122049966, 162400200, 177013512],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 3554084, 4090122, 2510445, 2510445, 2510445, 2510445, 4090122, 4090122, 4090122, 4090122, 5351484, 3304813, 3211280, 2364449, 2151096]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 117876509, 175531767, 175531767, 175531767, 175531767, 117876509, 117876509, 117876509, 117876509, 79872907, 122669638, 129133696, 163378518, 178563160],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 3082428, 3328130, 2168993, 2168993, 2168993, 2168993, 3328130, 3328130, 3328130, 3328130, 5002581, 3193931, 3012947, 2348157, 2132380]⟩,
⟨57995,114511539438,19353456226,0,61995776,0,61995776,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 101628620, 91816082, 140850808, 140850808, 140850808, 140850808, 91816083, 91816082, 91816082, 91816082, 71884814, 116397703, 119234224, 161829157, 175429710],[2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 3892073, 4330601, 2755645, 2755645, 2755645, 2755645, 4330601, 4330601, 4330601, 4330601, 5585145, 3369535, 3290117, 2373958, 2170225]⟩]
private theorem success : checkAll pk2_29_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_8_8_0 lg mn ≤ 113410667426710246 := by decide +kernel
theorem cert : Cert pk2_29_8_8_0 ![5000000000000,1490000000000,0,0] 113410667426710246 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_8_8_0 113410667426710246 ≤ 115857539612229057 := by decide +kernel
end pk2_29_8_8_0_v

namespace pk2_29_9_0_0_v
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
![722160811493,74431451135,3128603332,664066134],
![0,0,4313857161,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219180465841,439065524698,71153775944,373000947],
![5632854796916,0,0,1388378108],
![0,0,0,0],
![43065895001329,863180481207,36221482866,0],
![17337171977006,0,23238889246,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812443361541,113430897547,19830531351,473218255]
  | some i => match i.val with
    | 1 => ![440467522995,116657176601,19860538839,406651362]
    | 3 => ![440467522995,116657176601,19860538839,406651362]
    | 4 => ![440467522995,116657176601,19860538839,406651362]
    | 5 => ![1873480893741,113857086386,19830531351,459364828]
    | 7 => ![1889593583941,113993167810,19830531351,459364828]
    | 9 => ![1726134147415,113430900547,21739270641,497818893]
    | 10 => ![2050184499801,116196620658,20516101851,430384440]
    | 12 => ![1986492947415,115362635683,23134681777,429083471]
    | 13 => ![2457624345581,113767292341,19830531351,459364828]
    | 15 => ![1967954823821,115005595246,19830531351,459364828]
    | 16 => ![2274882547415,119990125844,22764284753,371105063]
    | 17 => ![2124119467481,117267490306,21255953151,399822451]
    | 18 => ![2448001424561,123416309324,28570160801,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616475, 129599840, 129599840, 129599840, 129599840, 85616475, 85616475, 85616475, 85616475, 64411047, 119449474, 116068829, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616475, 129599840, 129599840, 129599840, 129599840, 85616475, 85616475, 85616475, 85616475, 64411047, 119449475, 116068829, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨53888,113838701985,12117164022,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672093, 126672093, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 119449474, 116068829, 161643121, 175429710],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3083075, 4041114, 2169379, 2169379, 2169379, 2169379, 4041114, 4041114, 4041114, 4041114, 5340814, 3284090, 3378743, 2377056, 2170225]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761529, 127761529, 127761529, 127761529, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 119449474, 116068829, 161691791, 175429710],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3061067, 4041114, 2156222, 2156222, 2156222, 2156222, 4041114, 4041114, 4041114, 4041114, 5323457, 3284090, 3378743, 2376246, 2170225]⟩,
⟨53272,113322542962,13282439455,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102845, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 119449475, 118320076, 161198045, 176758492],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3284337, 4041114, 2312210, 2312210, 2312210, 2312210, 4041114, 4041114, 4041114, 4041114, 5521168, 3284090, 3315711, 2384468, 2154176]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619601, 138619601, 138619601, 138619600, 138619601, 138619601, 138619600, 138619600, 138619601, 138619601, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 120281478, 116877285, 162176872, 176191455],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2878647, 3936868, 2025081, 2025081, 2025081, 2025081, 3936868, 3936868, 3936868, 3936868, 5150460, 3260795, 3356107, 2368168, 2161025]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 132142308, 109989421, 183140840, 183140840, 183140840, 183140840, 109989421, 109989421, 109989421, 109989421, 76743187, 122169341, 119965608, 161984485, 177409389],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2946880, 3584055, 2077092, 2077092, 2077092, 2077092, 3584055, 3584055, 3584055, 3584055, 5219072, 3207938, 3269639, 2371372, 2146315]⟩,
⟨46746,113748781668,8008340471,0,61995776,0,61995776,[125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 155126578, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 119449474, 116068829, 163407585, 175429710],[3101998, 3101998, 3101998, 3101998, 3101998, 3101998, 3101998, 3101998, 3101998, 3101998, 2485574, 4041114, 2063403, 2063403, 2063403, 2063403, 4041114, 4041114, 4041114, 4041114, 4747201, 3284090, 3378743, 2347673, 2170225]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059793, 133059792, 133059792, 133059792, 133059792, 133059793, 133059792, 133059793, 133059793, 133059793, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 119449474, 116068829, 161928489, 175429710],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2966739, 4041114, 2092230, 2092230, 2092230, 2092230, 4041114, 4041114, 4041114, 4041114, 5239042, 3284090, 3378743, 2372304, 2170225]⟩,
⟨48940,119975162320,9246821416,0,61995776,0,61995776,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 123010241, 119528819, 162855595, 178130363],[2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2637928, 3630381, 1841589, 1841589, 1841589, 1841589, 3630381, 3630381, 3630381, 3630381, 4916457, 3184394, 3281868, 2356865, 2137607]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 143618592, 143618592, 143618592, 143618592, 138856464, 103230260, 192446234, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 121179355, 117749751, 162400200, 177013512],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2799440, 3824368, 1964704, 1964704, 1964704, 1964704, 3824368, 3824368, 3824368, 3824368, 5070813, 3235656, 3331679, 2364449, 2151096]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 170456466, 214344946, 129541505, 129541505, 129541505, 129541505, 83930453, 130056207, 126375371, 163378518, 178563160],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2493391, 3003992, 1744106, 1744106, 2230291, 1744106, 3003992, 3003992, 3003992, 3003992, 4756113, 2992690, 3090176, 2348157, 2132380]⟩,
⟨51867,113322542962,15135133252,0,61995776,0,61995776,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 123651271, 98102844, 171372803, 171372803, 171372803, 171372803, 98102845, 98102845, 98102845, 98102845, 74032646, 119449474, 116068829, 161458751, 175429710],[3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3166446, 4041114, 2219223, 2219223, 2219223, 2219223, 4041114, 4041114, 4041114, 4041114, 5414170, 3284090, 3378743, 2380126, 2170225]⟩]
private theorem success : checkAll pk2_29_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_0_0 lg mn ≤ 114880638680671553 := by decide +kernel
theorem cert : Cert pk2_29_9_0_0 ![5000000000000,1490000000000,0,0] 114880638680671553 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_0_0 114880638680671553 ≤ 117255680135349000 := by decide +kernel
end pk2_29_9_0_0_v

namespace pk2_29_9_1_0_v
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
![722160811492,20753741900,7442460492,26755096],
![0,51743000603,0,637311038],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219180465841,439065524698,0,374375952],
![5632854796916,0,71153775944,1227983699],
![0,0,0,159019405],
![43065895001329,863180481207,36221482866,0],
![17337171977006,0,23238889246,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1676369425042,115365606179,19830531352,513594542]
  | some i => match i.val with
    | 1 => ![440467522995,116669724229,19860538839,406651362]
    | 3 => ![440467522995,116669724229,19860538839,406651362]
    | 4 => ![440467522995,116669724229,19860538839,406651362]
    | 5 => ![1873480893742,115365606179,19830531352,459364828]
    | 7 => ![1889593583942,115365606179,19830531352,459364828]
    | 9 => ![1726134147416,115365609179,21739270642,497399827]
    | 10 => ![2050184499802,116196620119,20516101852,430384440]
    | 12 => ![1938322147416,117374174855,23717245058,439668727]
    | 13 => ![2457624345582,115365606179,19830531352,459364828]
    | 15 => ![1967954823822,115365606179,19830531352,459364828]
    | 16 => ![2274882547416,119990125844,22764284754,371105063]
    | 17 => ![2124119467482,117267489767,21255953152,399822450]
    | 18 => ![2448001424562,123416309324,28570160802,342267459]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772199, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨53888,115257251594,11802480993,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 119449474, 116068829, 161643121, 175429710],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3083075, 4041114, 2169379, 2169379, 2169379, 2169379, 4041114, 4041114, 4041114, 4041114, 5340814, 3284090, 3378743, 2377056, 2170225]⟩,
⟨49888,115257251594,9727195571,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 119449474, 116068829, 161691791, 175429710],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3061067, 4041114, 2156222, 2156222, 2156222, 2156222, 4041114, 4041114, 4041114, 4041114, 5323457, 3284090, 3378743, 2376246, 2170225]⟩,
⟨53272,115257251594,12874577904,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102844, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 119449475, 118320076, 161198045, 176758492],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3284337, 4041114, 2312210, 2312210, 2312210, 2312210, 4041114, 4041114, 4041114, 4041114, 5521168, 3284090, 3315711, 2384468, 2154176]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 120281478, 116877285, 162176872, 176191455],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2878647, 3936868, 2025081, 2025081, 2025081, 2025081, 3936868, 3936868, 3936868, 3936868, 5150460, 3260795, 3356107, 2368168, 2161025]⟩,
⟨51784,117268465685,9720322904,0,61995776,0,61995776,[131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 129792289, 112084973, 179883863, 179883863, 170456466, 179883863, 112084973, 112084973, 112084973, 112084973, 75993005, 122277551, 120652593, 161838980, 177288962],[2970730, 2970730, 2970730, 2970730, 2970730, 2970730, 2970730, 2970730, 2970730, 2970730, 2998485, 3511195, 2116429, 2116429, 2230291, 2116429, 3511195, 3511195, 3511195, 3511195, 5270964, 3204908, 3250405, 2373795, 2147770]⟩,
⟨46746,115257251594,7683129082,0,61995776,0,61995776,[133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 155126578, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 119449474, 116068829, 163407585, 175429710],[2906363, 2906363, 2906363, 2906363, 2906363, 2906363, 2906363, 2906363, 2906363, 2906363, 2485574, 4041114, 2063403, 2063403, 2063403, 2063403, 4041114, 4041114, 4041114, 4041114, 4747201, 3284090, 3378743, 2347673, 2170225]⟩,
⟨49416,115257251594,9566948544,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102845, 98102844, 98102844, 76454489, 119449474, 116068829, 161928489, 175429710],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2966739, 4041114, 2092230, 2092230, 2092230, 2092230, 4041114, 4041114, 4041114, 4041114, 5239042, 3284090, 3378743, 2372304, 2170225]⟩,
⟨48940,119975162320,9246821416,0,61995776,0,61995776,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 123010241, 119528819, 162855595, 178130363],[2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2637928, 3630381, 1841589, 1841589, 1841589, 1841589, 3630381, 3630381, 3630381, 3630381, 4916457, 3184394, 3281868, 2356865, 2137607]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 138856464, 103230260, 192446234, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 121179355, 117749751, 162400200, 177013512],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2799440, 3824368, 1964704, 1964704, 1964704, 1964704, 3824368, 3824368, 3824368, 3824368, 5070813, 3235656, 3331679, 2364449, 2151096]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 214344946, 129541505, 129541505, 129541505, 129541505, 83930453, 130056207, 126375371, 163378518, 178563160],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2493391, 3003992, 1744106, 1744106, 1744106, 1744106, 3003992, 3003992, 3003992, 3003992, 4756113, 2992690, 3090176, 2348157, 2132380]⟩,
⟨45067,115257251594,9803442845,0,61995776,0,61995776,[113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 117012871, 98102844, 162172403, 162172403, 162172403, 162172403, 98102844, 98102844, 98102844, 98102844, 71913510, 119449474, 116068829, 161047726, 175429710],[3467393, 3467393, 3467393, 3467393, 3467393, 3467393, 3467393, 3467393, 3467393, 3467393, 3352311, 4041114, 2368242, 2368242, 2368242, 2368242, 4041114, 4041114, 4041114, 4041114, 5582861, 3284090, 3378743, 2386971, 2170225]⟩]
private theorem success : checkAll pk2_29_9_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_1_0 lg mn ≤ 114833983747506023 := by decide +kernel
theorem cert : Cert pk2_29_9_1_0 ![5000000000000,1490000000000,0,0] 114833983747506023 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_1_0 114833983747506023 ≤ 117180424193167000 := by decide +kernel
end pk2_29_9_1_0_v

namespace pk2_29_9_8_0_v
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
![148113896892,44518472250,5694740656,737916067],
![0,6510727037,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,461637615095,72202749403,389431225],
![4903369256141,0,0,1211115326],
![1013286967053,0,3806699580,0],
![43042636718804,647414094993,33113529664,0],
![17337171977006,216596547667,23238889246,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812443361542,113431938104,19830531351,474164734]
  | some i => match i.val with
    | 1 => ![440467522995,116949629805,19860538839,407106783]
    | 3 => ![440467522995,116949629805,19860538839,407106783]
    | 4 => ![440467522995,116949629805,19860538839,407106783]
    | 5 => ![1873480893742,113947443082,19830531351,465992281]
    | 7 => ![1889593583942,114083558434,19830531351,465992281]
    | 9 => ![1726134147416,113431938104,21026435151,504401358]
    | 10 => ![2050184499802,116196620119,20516101851,431366269]
    | 12 => ![1962088771682,116381547054,23199729744,434446103]
    | 13 => ![2457624345582,113658748242,19830531351,466582766]
    | 15 => ![1967954823822,115005595246,19830531351,465992281]
    | 16 => ![2274882547416,119990125844,22764284575,371105063]
    | 17 => ![2124119467482,117267490306,21255953151,399787502]
    | 18 => ![2448001424562,123424790449,27712763983,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 107343771, 119733868, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3276127, 2411203, 2170225]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 119733868, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3276127, 2411203, 2170225]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 119733868, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3276127, 2411203, 2170225]⟩,
⟨53888,113838701985,12117164022,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 115644612, 119007939, 161643121, 175429710],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 4019085, 4330601, 2847090, 2847090, 2847090, 2847090, 4330601, 4330601, 4330601, 4330601, 5661497, 3390620, 3296452, 2377056, 2170225]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761529, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 115841633, 119199537, 161691791, 175429710],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3985857, 4330601, 2823167, 2823167, 2823167, 2823167, 4330601, 4330601, 4330601, 4330601, 5641522, 3385104, 3291088, 2376246, 2170225]⟩,
⟨53272,113322542962,13282439455,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 113842911, 118282140, 161198045, 176758492],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 4349817, 4330601, 3080416, 3080416, 3080416, 3080416, 4330601, 4330601, 4330601, 4330601, 5857872, 3450073, 3316773, 2384468, 2154176]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 117805279, 120542324, 162176872, 176191455],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 3679494, 4206047, 2593691, 2593691, 2593691, 2593691, 4206047, 4206047, 4206047, 4206047, 5442438, 3330125, 3253492, 2368168, 2161025]⟩,
⟨51784,116275944260,9941775577,0,61995776,0,61995776,[132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 102946729, 103936882, 142677623, 142677623, 142677623, 142677623, 103936882, 103936882, 103936882, 103936882, 72305586, 116728077, 122435077, 161910770, 177348378],[2935442, 2935442, 2935442, 2935442, 2935442, 2935442, 2935442, 2935442, 2935442, 2935442, 3836353, 3794498, 2715529, 2715529, 2715529, 2715529, 3794498, 3794498, 3794498, 3794498, 5551650, 3360285, 3200498, 2372599, 2147052]⟩,
⟨46746,113549645878,8051272203,0,61995776,0,61995776,[124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 127121557, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80022767, 118601481, 118601481, 163407585, 175429710],[3146576, 3146576, 3146576, 3146576, 3146576, 3146576, 3146576, 3146576, 3146576, 3146576, 3069284, 4330601, 2206028, 2206028, 2206028, 2206028, 4330601, 4330601, 4330601, 4330601, 4992215, 3307832, 3307832, 2347673, 2170225]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059793, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 116799806, 119733868, 161928489, 175429710],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 3824256, 4330601, 2706820, 2706820, 2706820, 2706820, 4330601, 4330601, 4330601, 4330601, 5544378, 3358276, 3276127, 2372304, 2170225]⟩,
⟨48940,119975162320,9246821416,0,61995776,0,61995776,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 120552805, 123193858, 162855595, 178130363],[2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 3318892, 3860720, 2340695, 2340695, 2340695, 2340695, 3860720, 3860720, 3860720, 3860720, 5189074, 3253199, 3179253, 2356865, 2137607]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 143618592, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 118709330, 121414790, 162400200, 177013512],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 3554084, 4090122, 2510445, 2510445, 2510445, 2510445, 4090122, 4090122, 4090122, 4090122, 5351484, 3304813, 3229064, 2364449, 2151096]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 120170582, 175531767, 175531767, 175531767, 175531767, 120170582, 120170582, 120170582, 120170582, 79872907, 122669638, 129029329, 163378518, 178563160],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 3082428, 3263900, 2168993, 2168993, 2168993, 2168993, 3263900, 3263900, 3263900, 3263900, 5002581, 3193931, 3015870, 2348157, 2132380]⟩,
⟨51867,113322542962,15135133252,0,61995776,0,61995776,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 95646250, 91816082, 132559624, 132559624, 132559624, 132559624, 91816082, 91816083, 91816083, 91816083, 69975100, 114898271, 118282140, 161458751, 175429710],[3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 4144960, 4330601, 2937716, 2937716, 2937716, 2937716, 4330601, 4330601, 4330601, 4330601, 5737164, 3413378, 3316773, 2380126, 2170225]⟩]
private theorem success : checkAll pk2_29_9_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_8_0 lg mn ≤ 112544511062909983 := by decide +kernel
theorem cert : Cert pk2_29_9_8_0 ![5000000000000,1490000000000,0,0] 112544511062909983 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_8_0 112544511062909983 ≤ 114919552517587430 := by decide +kernel
end pk2_29_9_8_0_v

namespace pk2_4_0_0_0_v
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
![2053651791652,34649441329,10884783816,543780977],
![0,79976095352,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268190020385,204919255591,0,373372252],
![9768778871604,265070868261,87789455212,1009293325],
![40821032811375,0,0,0],
![0,558237451329,46102773647,0],
![18052455836401,233171929402,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2076746910384,133946494200,20811843696,414715921]
  | some i => match i.val with
    | 1 => ![440467644162,116934629658,19860538839,406651362]
    | 3 => ![440467644162,116934629658,19860538839,406651362]
    | 4 => ![440467644162,116934629658,19860538839,406651362]
    | 5 => ![1873480705224,114082832027,19830531625,456117151]
    | 7 => ![1889593395424,114082835027,19830531625,451602855]
    | 9 => ![1726134268583,114082835027,21739287470,497770463]
    | 10 => ![2050184311284,116196620119,20516102125,423957753]
    | 12 => ![1986492671064,115363268837,23134699454,429083471]
    | 13 => ![2457624157064,114114591660,19830531625,447794585]
    | 15 => ![1967954966364,115005594707,19830531625,447794585]
    | 16 => ![2274882678724,119990125844,22764302382,371105063]
    | 17 => ![2124119610024,117267490306,21255952525,399621294]
    | 18 => ![2448001567104,123504150317,26871289342,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336739, 143815982, 139745719, 166454040, 182896826],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2690532, 2779913, 2296942, 2080039]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 158467783, 97998932, 207533203, 207533203, 207533203, 170456466, 97998933, 97998933, 97998933, 97998933, 70336738, 143815982, 139745719, 166454040, 182896826],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 2230291, 4045507, 4045507, 4045507, 4045507, 5708377, 2690532, 2779913, 2296942, 2080039]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 170456466, 207533203, 97998933, 97998933, 97998933, 97998933, 70336739, 143815982, 139745719, 166454040, 182896826],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 2230291, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2690532, 2779913, 2296942, 2080039]⟩,
⟨53888,113974958739,12086937594,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 143815982, 139745719, 168504603, 182896826],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 1975092, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4935816, 2690532, 2779913, 2262794, 2080039]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 192372173, 110485302, 207533203, 207533203, 170456466, 207533203, 110485302, 110485302, 110485302, 110485302, 81159827, 143815983, 139745719, 168553273, 182896826],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 1965599, 3566814, 1800199, 1800199, 2230291, 1800199, 3566814, 3566814, 3566814, 3566814, 4920893, 2690532, 2779913, 2261984, 2080039]⟩,
⟨53272,113974958739,13144901788,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 202924354, 220432238, 220432238, 202924354, 114034434, 114034434, 114034434, 114034434, 78614206, 143815983, 141996965, 168059528, 184225608],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 2061911, 3443413, 1838152, 1693978, 1693978, 1838152, 3443413, 3443413, 3443413, 3443413, 5089649, 2690532, 2730476, 2270206, 2063991]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 200206639, 112951384, 212165437, 212165437, 212165437, 212165437, 112951384, 112951384, 112951384, 112951384, 83660776, 144647986, 140554175, 169038354, 183658571],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 1870976, 3481070, 1762053, 1762053, 1762053, 1762053, 3481070, 3481070, 3481070, 3481070, 4772152, 2672261, 2762159, 2253906, 2070839]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 170456466, 121889339, 202924354, 229860692, 202924354, 202924354, 121889339, 121889339, 121889339, 121889339, 82668879, 145379891, 143642498, 168845967, 184876504],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2230291, 3215778, 1838152, 1616336, 1838152, 1838152, 3215778, 3215778, 3215778, 3215778, 4831144, 2656189, 2694341, 2257110, 2056129]⟩,
⟨46746,114096544022,7933366303,0,61995776,0,61995776,[128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 207533203, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 90006005, 143815982, 139745719, 170269067, 182896826],[3024148, 3024148, 3024148, 3024148, 3024148, 3024148, 3024148, 3024148, 3024148, 3024148, 1800199, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4422023, 2690532, 2779913, 2233411, 2080039]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 196195050, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82380181, 143815982, 139745719, 168789972, 182896826],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 1919427, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4848314, 2690532, 2779913, 2258042, 2080039]⟩,
⟨48940,119975162320,9246821416,0,61995776,0,61995776,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 170456466, 121039517, 227358011, 227358011, 227358011, 202924354, 121039517, 121039517, 121039517, 121039517, 87160093, 147376749, 143205709, 169717078, 185597479],[2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2230291, 3239571, 1636945, 1636945, 1636945, 1838152, 3239571, 3239571, 3239571, 3239571, 4565761, 2614629, 2703933, 2242603, 2047422]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618593, 143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 143618592, 143618592, 143618592, 203813581, 115612718, 202924354, 217164429, 202924354, 217164429, 115612718, 115612718, 115612718, 115612718, 84812197, 145545863, 141426640, 169261683, 184480627],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 1830829, 3391513, 1838152, 1720888, 1838152, 1720888, 3391513, 3391513, 3391513, 3391513, 4703673, 2652544, 2743000, 2250187, 2060911]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 170456466, 135812850, 250671240, 202924354, 250671240, 202924354, 135812850, 135812850, 135812850, 135812850, 89856145, 152041687, 148048854, 170240001, 186030276],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2230291, 2866276, 1444965, 1838152, 1444965, 1838152, 2866276, 2866276, 2866276, 2866276, 4429592, 2536945, 2603436, 2233895, 2042194]⟩,
⟨65075,133945714197,20810717487,0,61995776,0,61995776,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 201502503, 113907520, 202924354, 213961422, 213961422, 213961422, 113907520, 113907520, 113907520, 113907520, 84074446, 144970566, 140867625, 169118589, 183953911],[2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 1855325, 3447826, 1838152, 1747264, 1747264, 1747264, 3447826, 3447826, 3447826, 3447826, 4747549, 2665177, 2755276, 2252570, 2067272]⟩]
private theorem success : checkAll pk2_4_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_4_0_0_0 lg mn ≤ 125935636854072186 := by decide +kernel
theorem cert : Cert pk2_4_0_0_0 ![5000000000000,1490000000000,0,0] 125935636854072186 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_4_0_0_0 125935636854072186 ≤ 128465498852638787 := by decide +kernel
end pk2_4_0_0_0_v

namespace pk2_4_4_0_0_v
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
![2266579083684,121847809498,10333313888,449105095],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1346840970528,470198511945,0,1328236551],
![9768778871604,0,88854156848,0],
![40821032811375,0,0,0],
![0,557555527499,20985761375,0],
![18052455836401,233853853232,25117012273,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1614021226408,124238355938,22636650089,439672472]
  | some i => match i.val with
    | 1 => ![440467374902,118902601312,19347307131,406673145]
    | 3 => ![415725093821,118902601312,19347307131,431240375]
    | 4 => ![415725093821,118902601312,19347307131,431240375]
    | 5 => ![1429347366569,106368101088,19317299916,511906808]
    | 7 => ![1460425624069,106368101088,19317299916,511906808]
    | 9 => ![1329850925229,106661943409,19317299916,539799755]
    | 10 => ![1564293050589,106368101088,19317299916,511906808]
    | 12 => ![1401431626408,106368101088,21851177618,509838635]
    | 13 => ![1839975982269,106368101088,19317299916,511906808]
    | 15 => ![1485476934269,106368101088,19317299916,511906808]
    | 16 => ![1663228345229,108742906057,20022990816,496409608]
    | 17 => ![1604608213149,107020857409,19317299916,511906808]
    | 18 => ![1736394826408,109991885268,24079596114,407322120]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118901821309,19346231419,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 155837848, 96372540, 200339273, 200339273, 200339273, 200339273, 96372540, 96372540, 96372540, 96372540, 70722064, 143815982, 139745719, 166528777, 182896826],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 2473729, 4114258, 1869374, 1869374, 1869374, 1869374, 4114258, 4114258, 4114258, 4114258, 5677703, 2690532, 2779913, 2295697, 2080039]⟩,
⟨66736,118901821309,19346231419,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 143815982, 139745719, 166454040, 182896826],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 2493830, 4145813, 1869374, 1869374, 1869374, 1869374, 4145813, 4145813, 4145813, 4145813, 5708377, 2690532, 2779913, 2296942, 2080039]⟩,
⟨66736,118901821309,19346231419,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 143815982, 139745719, 166454040, 182896826],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 2493830, 4145813, 1869374, 1869374, 1869374, 1869374, 4145813, 4145813, 4145813, 4145813, 5708377, 2690532, 2779913, 2296942, 2080039]⟩,
⟨53888,106260227800,13798329907,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 103936882, 116263772, 116263772, 180306660, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 78533092, 143815982, 139745719, 168043795, 182896826],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3794498, 3373284, 3373284, 2111323, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5095260, 2690532, 2779913, 2270468, 2080039]⟩,
⟨49888,106260227800,11676384022,0,61995776,0,61995776,[118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 103936882, 118791706, 118791706, 181822828, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 79017089, 143815982, 139745719, 168137670, 182896826],[3302506, 3302506, 3302506, 3302506, 3302506, 3302506, 3302506, 3794498, 3302506, 3302506, 2093011, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5061780, 2690532, 2779913, 2268905, 2080039]⟩,
⟨53272,106357917379,14750672421,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 175452703, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 76983593, 143815982, 139745719, 167743256, 182896826],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 2169947, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5202442, 2690532, 2779913, 2275473, 2080039]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 127240336, 127240336, 186890028, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80634660, 143815982, 139745719, 168451412, 182896826],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3794498, 3065958, 3065958, 2031810, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 4952126, 2690532, 2779913, 2263680, 2080039]⟩,
⟨51784,106260227800,12176495281,0,61995776,0,61995776,[113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 103936882, 113993085, 113993085, 178944779, 110662224, 217462104, 217462104, 217462104, 217462104, 110662224, 110662224, 110662224, 110662224, 78098347, 143815982, 142734137, 167959472, 184142797],[3444851, 3444851, 3444851, 3444851, 3444851, 3444851, 3444851, 3794498, 3444851, 3444851, 2127771, 3560663, 1718436, 1718436, 1718436, 1718436, 3560663, 3560663, 3560663, 3560663, 5125332, 2690532, 2714288, 2271872, 2064991]⟩,
⟨46746,106260227800,9622799577,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 128697654, 128697654, 200339273, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 84927979, 143815982, 139745719, 169284140, 182896826],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3794498, 3025156, 3025156, 1869374, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 4696787, 2690532, 2779913, 2249813, 2080039]⟩,
⟨49416,106260227800,11504899375,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 103936882, 120829392, 120829392, 183044962, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 79407223, 143815982, 139745719, 168213340, 182896826],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3794498, 3245455, 3245455, 2078250, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5034794, 2690532, 2779913, 2267645, 2080039]⟩,
⟨48940,108726077475,11586754993,0,61995776,0,61995776,[135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 124866953, 135287768, 135287768, 191716602, 109193898, 205107456, 205107456, 205107456, 205107456, 109193898, 109193898, 109193898, 109193898, 82175417, 144672404, 140577902, 168750256, 183680927],[2877807, 2877807, 2877807, 2877807, 2877807, 2877807, 2877807, 3132409, 2877807, 2877807, 1973516, 3611715, 1820175, 1820175, 1820175, 1820175, 3611715, 3611715, 3611715, 3611715, 4860492, 2671725, 2761638, 2258704, 2070569]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 113693081, 130519585, 130519585, 188856808, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 81262503, 143815982, 139745719, 168573188, 182896826],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3455282, 2982514, 2982514, 2008056, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 4914786, 2690532, 2779913, 2261652, 2080039]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 170456466, 120767914, 232518984, 232518984, 202924354, 232518984, 120767914, 120767914, 120767914, 120767914, 83314867, 147734096, 145361989, 168971262, 184980205],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 2230291, 3247176, 1594446, 1594446, 1838152, 1594446, 3247176, 3247176, 3247176, 3247176, 4792724, 2608678, 2656582, 2255023, 2054877]⟩,
⟨65075,124237575935,22635523880,0,61995776,0,61995776,[131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 121172708, 131285217, 131285217, 189316009, 117075954, 202924354, 222565047, 202924354, 222565047, 117075954, 117075954, 117075954, 117075954, 81409091, 147807990, 143624745, 168601620, 184674271],[2965701, 2965701, 2965701, 2965701, 2965701, 2965701, 2965701, 3235842, 2965701, 2965701, 2002510, 3350545, 1838152, 1676415, 1838152, 1676415, 3350545, 3350545, 3350545, 3350545, 4906068, 2607448, 2694731, 2261179, 2058572]⟩]
private theorem success : checkAll pk2_4_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_4_4_0_0 lg mn ≤ 120950598611683880 := by decide +kernel
theorem cert : Cert pk2_4_4_0_0 ![5000000000000,1490000000000,0,0] 120950598611683880 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_4_4_0_0 120950598611683880 ≤ 123480460610250481 := by decide +kernel
end pk2_4_4_0_0_v

namespace pk2_5_0_0_0_v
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
![2053651791652,114017243294,11022064741,0],
![0,0,0,539938883],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268190020385,204919255591,87789455212,377214346],
![9768778871604,265679161648,0,1006279918],
![0,0,0,0],
![40821032811375,557629157942,21797750453,0],
![18052455836401,233780222790,24305023195,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935070114444,114529293314,19693250699,451636679]
  | some i => match i.val with
    | 1 => ![440467644163,117542923045,19723257915,406651362]
    | 3 => ![440467644163,117542923045,19723257915,406651362]
    | 4 => ![440467644163,117542923045,19723257915,406651362]
    | 5 => ![1873480705224,114082832027,19693250699,456117151]
    | 7 => ![1889593395424,114082832027,19693250699,451636679]
    | 9 => ![1726134268583,114082832027,21654509617,497770463]
    | 10 => ![2050184311284,116196620658,20516101799,423026865]
    | 12 => ![1986492671064,115363268837,23134699553,429083471]
    | 13 => ![2457788362824,114082832027,19693250699,451636679]
    | 15 => ![1967954966364,115005595246,19693250699,451636679]
    | 16 => ![2173320668583,118973703467,23697239169,388029307]
    | 17 => ![2124119610024,117267490306,21255953099,399620061]
    | 18 => ![2448001567104,123504150317,26734008417,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,117235978969,19722182203,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998932, 97998932, 97998932, 97998932, 70336738, 143815982, 139745719, 166454040, 182896826],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2690532, 2779913, 2296942, 2080039]⟩,
⟨66736,117235978969,19722182203,135946601,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 143815982, 139745719, 166454040, 182896826],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2690532, 2779913, 2296942, 2080039]⟩,
⟨66736,117235978969,19722182203,135946601,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998933, 97998932, 97998933, 97998933, 70336738, 143815982, 139745719, 166454040, 182896826],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2690532, 2779913, 2296942, 2080039]⟩,
⟨53888,113974958739,12086937594,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 143815982, 139745719, 168504603, 182896826],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 1975092, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4935816, 2690532, 2779913, 2262794, 2080039]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 192372173, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81159827, 143815982, 139745719, 168553273, 182896826],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 1965599, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4920893, 2690532, 2779913, 2261984, 2080039]⟩,
⟨53272,113974958739,13144901788,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 220786988, 220786988, 220786988, 220786988, 114034434, 114034434, 114034434, 114034434, 78614206, 143815982, 142058879, 168059528, 184225608],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 2061911, 3443413, 1691057, 1691057, 1691057, 1691057, 3443413, 3443413, 3443413, 3443413, 5089649, 2690532, 2729117, 2270206, 2063991]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619601, 138619601, 138619601, 138619601, 200206639, 113445200, 202924354, 213093011, 213093011, 213093011, 113445200, 113445200, 113445200, 113445200, 83660776, 144814589, 140716063, 169038354, 183811105],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 1870976, 3463901, 1838152, 1754415, 1754415, 1754415, 3463901, 3463901, 3463901, 3463901, 4772152, 2668603, 2758604, 2253906, 2068997]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 197099425, 121889339, 230788266, 230788266, 230788266, 230788266, 121889339, 121889339, 121889339, 121889339, 82668879, 145379891, 143804386, 168845967, 184876504],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 1908504, 3215778, 1608698, 1608698, 1608698, 1608698, 3215778, 3215778, 3215778, 3215778, 4831144, 2656189, 2690786, 2257110, 2056129]⟩,
⟨46746,113980531520,7958377465,0,61995776,0,61995776,[127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 170456466, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 90008562, 143815982, 139745719, 170269563, 182896826],[3050118, 3050118, 3050118, 3050118, 3050118, 3050118, 3050118, 3050118, 3050118, 3050118, 2230291, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4421893, 2690532, 2779913, 2233403, 2080039]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 196195050, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82380181, 143815982, 139745719, 168789972, 182896826],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 1919427, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4848314, 2690532, 2779913, 2258042, 2080039]⟩,
⟨48940,118869804592,9476748001,0,61995776,0,61995776,[146945236, 146945236, 146945236, 146945236, 146945236, 146945236, 146945236, 146945236, 146945236, 146945236, 206213866, 124889220, 234589210, 234589210, 234589210, 234589210, 124889220, 124889220, 124889220, 124889220, 85578426, 148675557, 144467758, 169410299, 185343574],[2621815, 2621815, 2621815, 2621815, 2621815, 2621815, 2621815, 2621815, 2621815, 2621815, 1811064, 3131786, 1577398, 1577398, 1577398, 1577398, 3131786, 3131786, 3131786, 3131786, 4658102, 2593000, 2676219, 2247712, 2050488]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 170456466, 116106534, 218092003, 218092003, 218092003, 218092003, 116106534, 116106534, 116106534, 116106534, 84812197, 145712466, 141588528, 169261683, 184633162],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2230291, 3377687, 1713249, 1713249, 1713249, 1713249, 3377687, 3377687, 3377687, 3377687, 4703673, 2648886, 2739445, 2250187, 2059068]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 219614242, 135812850, 250671240, 255107921, 250671240, 255107921, 135812850, 135812850, 135812850, 135812850, 89856145, 152041687, 148048854, 170240001, 186030276],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 1700714, 2866276, 1444965, 1422232, 1444965, 1422232, 2866276, 2866276, 2866276, 2866276, 4429592, 2536945, 2603436, 2233895, 2042194]⟩,
⟨57995,114511539438,19353456226,0,61995776,0,61995776,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 194590757, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81868052, 143815982, 139745719, 168690640, 182896826],[2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 1938803, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4878772, 2690532, 2779913, 2259696, 2080039]⟩]
private theorem success : checkAll pk2_5_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_5_0_0_0 lg mn ≤ 122853164806089711 := by decide +kernel
theorem cert : Cert pk2_5_0_0_0 ![5000000000000,1490000000000,0,0] 122853164806089711 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_5_0_0_0 122853164806089711 ≤ 125300036991608522 := by decide +kernel
end pk2_5_0_0_0_v
end
end Band78A1.Early80

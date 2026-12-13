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
  | none => ![1676369425043,113975738742,19814944096,512967947]
  | some i => match i.val with
    | 1 => ![440467522996,116697532895,19844951584,406356250]
    | 3 => ![440467522996,116697532895,19844951584,406356398]
    | 4 => ![440467522996,116697532895,19844951584,406356398]
    | 5 => ![1873480893743,113975738742,19814944096,455933335]
    | 7 => ![1889593583943,113975738742,19814944096,451420667]
    | 9 => ![1726134147417,113975738742,21023479146,497199943]
    | 10 => ![2050184499803,116180657944,20516102596,424394224]
    | 12 => ![1986492947417,115257582050,23134681994,428910459]
    | 13 => ![2036922567263,114028707431,19814944096,449667204]
    | 15 => ![1967954823823,114988914675,19814944096,449667204]
    | 16 => ![2274467747417,119967724850,22760131418,371024551]
    | 17 => ![2124119467483,117252190462,21255952996,398683466]
    | 18 => ![2448001424563,123403284524,28570161018,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2862185,100334165,3945200,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199362, 123599381, 159592557, 175429710],[4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,116696752892,19843875872,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199363, 123599381, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,116696752892,19843875872,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 127199362, 123599381, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003235, 3065869, 3166622, 2410231, 2169350]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 127199362, 123599381, 161643121, 175429710],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 2513957, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5159456, 3065869, 3166622, 2376098, 2169350]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 127199362, 123599381, 161691791, 175429710],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 2500872, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5142106, 3065869, 3166622, 2375287, 2169350]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 127199362, 125024915, 161198045, 176758492],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 2637711, 3747829, 1841491, 1841491, 1841491, 1841491, 3747829, 3747829, 3747829, 3747829, 5318122, 3065869, 3126725, 2383506, 2153308]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619601, 138619601, 138619601, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 161981780, 106025487, 199155982, 199155982, 199155982, 199155982, 106025487, 106025487, 106025487, 106025487, 80326816, 128050282, 124426218, 162176872, 176208775],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2370460, 3720377, 1882906, 1882906, 1882906, 1882906, 3720377, 3720377, 3720377, 3720377, 4969179, 3042054, 3143481, 2367213, 2159944]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115445983, 216851237, 216851237, 216851237, 216851237, 115445983, 115445983, 115445983, 115445983, 79334919, 129001832, 127514541, 161984485, 177409389],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2422183, 3394812, 1722772, 1722772, 1722772, 1722772, 3394812, 3394812, 3394812, 3394812, 5037763, 3015423, 3057048, 2370415, 2145450]⟩,
⟨46746,114027927428,7948159370,0,0,0,0,[128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 161334797, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 80120283, 127199362, 123599381, 162136813, 175429710],[3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 2381230, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 4983459, 3065869, 3166622, 2367880, 2169350]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 127199362, 123599381, 161928489, 175429710],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2437237, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5057725, 3065869, 3166622, 2371347, 2169350]⟩,
⟨48940,119966944847,9248530741,0,0,0,0,[153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 172923486, 114098680, 214320492, 214320492, 214320492, 214320492, 114098680, 114098680, 114098680, 114098680, 83819669, 130774005, 127072854, 162854341, 178129326],[2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2199607, 3439792, 1743604, 1743604, 1743604, 1743604, 3439792, 3439792, 3439792, 3439792, 4760781, 2975727, 3069409, 2355936, 2136758]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 165588722, 108686821, 204154974, 204154974, 204154974, 204154974, 108686821, 108686821, 108686821, 108686821, 81478237, 128948160, 125298683, 162400200, 177030831],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2310419, 3627882, 1827281, 1827281, 1827281, 1827281, 3627882, 3627882, 3627882, 3627882, 4899979, 3016925, 3119063, 2363495, 2150020]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134998067, 251394156, 251394156, 202924354, 202924354, 134998067, 134998067, 134998067, 134998067, 86522185, 135816729, 133924304, 163378518, 178563160],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2097400, 2883006, 1440680, 1440680, 1837411, 1837411, 2883006, 2883006, 2883006, 2883006, 4600118, 2865035, 2906575, 2347210, 2131520]⟩,
⟨45067,113974958739,10048144943,0,0,0,0,[113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 143745129, 103503336, 194418429, 170456466, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74505242, 127199362, 123599381, 161047726, 175429710],[3465995, 3465995, 3465995, 3465995, 3465995, 3465995, 3465995, 3465995, 3465995, 3465995, 2691002, 3811287, 1940102, 2229391, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5374382, 3065869, 3166622, 2386008, 2169350]⟩]
private theorem success : checkAll pk2_29_1_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_1_1_0 lg mn ≤ 116662715326688215 := by decide +kernel
theorem cert : Cert pk2_29_1_1_0 ![5000000000000,1490000000000,0,0] 116662715326688215 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_1_1_0 116662715326688215 ≤ 119009134673102636 := by decide +kernel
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
  | none => ![1394321934872,103712360833,18831971464,512607715]
  | some i => match i.val with
    | 1 => ![440467429085,121053098501,18861978427,406356277]
    | 3 => ![415725206354,121053098501,18861978427,430886211]
    | 4 => ![415725206354,121053098501,18861978427,430886211]
    | 5 => ![1429347420752,104121382481,18831971464,499045439]
    | 7 => ![1448792229852,104165400827,18831971464,498110079]
    | 9 => ![1329850979412,103810050413,18831971464,539582195]
    | 10 => ![1564293104772,106261007803,18831971464,461743048]
    | 12 => ![1446249338941,104389369033,20935874307,493350843]
    | 13 => ![1850476597532,103908820083,18831971464,503562251]
    | 15 => ![1485476988452,105011343690,18831971464,480134295]
    | 16 => ![1651501261032,108029643115,19881815164,428843267]
    | 17 => ![1604608267332,107003070172,19317300064,441238576]
    | 18 => ![1736394938941,109888119938,24991983811,406410167]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 118315194, 89557786, 187224499, 187224499, 187224499, 187224499, 89557786, 89557786, 89557786, 89557786, 67388104, 123213798, 119726616, 154422962, 169722927],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 3314511, 4442868, 2026953, 2026953, 2026953, 2026953, 4442868, 4442868, 4442868, 4442868, 5968274, 3177413, 3275009, 2496284, 2241602]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 123213798, 119726616, 154348225, 169722927],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 3348293, 4488997, 2026953, 2026953, 2026953, 2026953, 4488997, 4488997, 4488997, 4488997, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002778, 123213798, 119726616, 154348225, 169722927],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 3348293, 4488997, 2026953, 2026953, 2026953, 2026953, 4488997, 4488997, 4488997, 4488997, 6003235, 3177413, 3275009, 2497528, 2241602]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 142784005, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75199132, 123213798, 119726616, 155937980, 169722927],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3675792, 3371924, 3371924, 2712099, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5323730, 3177413, 3275009, 2471065, 2241602]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 143732625, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75501954, 123213798, 119726616, 155996715, 169722927],[3365604, 3365604, 3365604, 3365604, 3365604, 3365604, 3365604, 3625056, 3327658, 3327658, 2691276, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5302792, 3177413, 3275009, 2470087, 2241602]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 137930049, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 73649633, 123213798, 119726616, 155637441, 169722927],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 2818647, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5442464, 3177413, 3275009, 2476068, 2241602]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 149367373, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 77300700, 123213798, 119726616, 156345597, 169722927],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3339022, 3064722, 3064722, 2580439, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5178418, 3177413, 3275009, 2464280, 2241602]⟩,
⟨51784,104388589030,12594097761,0,0,0,0,[117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 108577229, 117638579, 117638579, 143608567, 107242667, 201442306, 201442306, 201442306, 201442306, 107242667, 107242667, 107242667, 107242667, 75462352, 123887122, 122208025, 155989033, 171080942],[3333447, 3333447, 3333447, 3333447, 3333447, 3333447, 3333447, 3631691, 3333447, 3333447, 2693999, 3678074, 1855303, 1855303, 1855303, 1855303, 3678074, 3678074, 3678074, 3678074, 5305530, 3158569, 3205562, 2470215, 2221852]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240337, 127240337, 149367373, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 81757553, 123213798, 119726616, 157210043, 169722927],[3402443, 3402443, 3402443, 3402443, 3402443, 3402443, 3402443, 3703197, 3064722, 3064722, 2580439, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 4883373, 3177413, 3275009, 2449890, 2241602]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 145522308, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 76073263, 123213798, 119726616, 156107525, 169722927],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3529336, 3244146, 3244146, 2651992, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5263289, 3177413, 3275009, 2468243, 2241602]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 153621836, 103449891, 194318038, 194318038, 194318038, 194318038, 103449891, 103449891, 103449891, 103449891, 78658826, 124487881, 120964639, 156609018, 170889420],[2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 3155786, 2897585, 2897585, 2509619, 3813545, 1941314, 1941314, 1941314, 1941314, 3813545, 3813545, 3813545, 3813545, 5084511, 3141755, 3240361, 2459895, 2224164]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 120466049, 130519585, 130519585, 151334154, 101419261, 190503747, 190503747, 190503747, 190503747, 101419261, 101419261, 101419261, 101419261, 77928543, 123802790, 120298937, 156467373, 170262181],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3254315, 2981311, 2981311, 2547700, 3899349, 1987363, 1987363, 1987363, 1987363, 3899349, 3899349, 3899349, 3899349, 5135006, 3160929, 3258992, 2462253, 2232625]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 157763386, 119417795, 228848452, 228848452, 228848452, 228848452, 119417795, 119417795, 119417795, 119417795, 79980907, 129289351, 126991173, 156865447, 171806306],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 2440679, 3283652, 1624017, 1624017, 1624017, 1624017, 3283652, 3283652, 3283652, 3283652, 4993096, 3008316, 3071695, 2455626, 2213095]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 141075285, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 74653668, 123213798, 119726616, 155832182, 169722927],[3463561, 3463561, 3463561, 3463561, 3463561, 3463561, 3463561, 3792967, 3463561, 3463561, 2749607, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5362572, 3177413, 3275009, 2472826, 2241602]⟩]
private theorem success : checkAll pk2_29_21_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_21_0_0 lg mn ≤ 108847840559573752 := by decide +kernel
theorem cert : Cert pk2_29_21_0_0 ![5000000000000,1490000000000,0,0] 108847840559573752 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_21_0_0 108847840559573752 ≤ 111222860915004643 := by decide +kernel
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
  | none => ![1036033856611,93887919877,17076297045,526271963]
  | some i => match i.val with
    | 1 => ![440467756696,128832512484,17106304006,407634555]
    | 3 => ![440467756696,128832512484,17106304006,407634555]
    | 4 => ![440467756696,128832512484,17106304006,407634555]
    | 5 => ![972853704091,93887919877,17076297045,561014815]
    | 7 => ![1042478601631,95626647756,18500882581,522727955]
    | 9 => ![917749098151,95216902537,17100539285,597781271]
    | 10 => ![1064830779651,99418893596,18889187285,510436555]
    | 12 => ![849604568180,97522802400,20530231999,648055243]
    | 13 => ![1234759573871,93887919877,17076297045,503991683]
    | 15 => ![995484965691,93887919877,17076297045,548569791]
    | 16 => ![966371880351,93898957100,17076297045,565273811]
    | 17 => ![1076556593791,93887919877,17101068729,503991683]
    | 18 => ![1025091768180,93887919877,21043112575,532288903]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002778, 123213798, 119726616, 154348225, 169722927],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 3463552, 4640159, 2266104, 2266104, 2266104, 2266104, 4640159, 4640159, 4640159, 4640159, 6003235, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,128831732481,17105228294,135946601,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 123213798, 119726616, 154348225, 169722927],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 3463552, 4640159, 2266104, 2266104, 2266104, 2266104, 4640159, 4640159, 4640159, 4640159, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,128831732481,17105228294,135946601,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 123213798, 119726616, 154348225, 169722927],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 3463552, 4640159, 2266104, 2266104, 2266104, 2266104, 4640159, 4640159, 4640159, 4640159, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 131289819, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72708836, 123213798, 119726616, 155454965, 169722927],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3396724, 3396724, 2964404, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5517324, 3177413, 3275009, 2479105, 2241602]⟩,
⟨49888,95625867753,13980298324,0,0,0,0,[111447301, 111447301, 111447301, 111447301, 111447301, 111447301, 111447301, 86710217, 123474458, 123474458, 134686486, 94698049, 177878768, 177878768, 177878768, 177878768, 94698049, 94698049, 94698049, 94698049, 73793133, 124943064, 121406940, 155665274, 170812982],[3531941, 3531941, 3531941, 3531941, 3531941, 3531941, 3531941, 4588939, 3170118, 3170118, 2889845, 4183354, 2139783, 2139783, 2139783, 2139783, 4183354, 4183354, 4183354, 4183354, 5431045, 3129016, 3227982, 2475604, 2225087]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 128601524, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 71850668, 123213798, 119726616, 155288516, 169722927],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 3026626, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5585610, 3177413, 3275009, 2481876, 2241602]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 135776939, 95997898, 180320376, 180320376, 180320376, 180320376, 95997898, 95997898, 95997898, 95997898, 74141231, 125381605, 121833069, 155732791, 170868862],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 2865909, 4128429, 2110306, 2110306, 2110306, 2110306, 4128429, 4128429, 4128429, 4128429, 5403347, 3116743, 3216056, 2474480, 2224412]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 125277070, 94827526, 191590608, 191590608, 191590608, 191590608, 94827526, 94827526, 94827526, 94827526, 70789423, 126625636, 123800044, 155082678, 170330797],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 3119668, 4177883, 1974242, 1974242, 1974242, 1974242, 4177883, 4177883, 4177883, 4177883, 5670054, 3081926, 3161006, 2485302, 2231483]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 144066968, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 76787606, 123213798, 119726616, 156246078, 169722927],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3910907, 3396724, 3396724, 2683937, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5213896, 3177413, 3275009, 2465936, 2241602]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 132393890, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 73061282, 123213798, 119726616, 155523325, 169722927],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3396724, 3396724, 2940169, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5489280, 3177413, 3275009, 2477967, 2241602]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 130973597, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72607890, 123213798, 119726616, 155435386, 169722927],[3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 4928618, 3397829, 3397829, 2971345, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5525357, 3177413, 3275009, 2479431, 2241602]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 136348997, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74323846, 123213798, 119726616, 155768210, 169722927],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3396724, 3396724, 2853352, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5388816, 3177413, 3275009, 2473891, 2241602]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 133838269, 101307860, 195056021, 195056021, 195056021, 195056021, 101307860, 101307860, 101307860, 101307860, 73522362, 123213798, 124404856, 155612755, 170769515],[3596542, 3596542, 3596542, 3596542, 3596542, 3596542, 3596542, 4666540, 3222139, 3222139, 2908464, 3904057, 1932404, 1932404, 1932404, 1932404, 3904057, 3904057, 3904057, 3904057, 5452591, 3177413, 3144079, 2476479, 2225612]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 134372083, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 73692768, 123213798, 119726616, 155645807, 169722927],[3555887, 3555887, 3555887, 3555887, 3555887, 3555887, 3555887, 4617703, 3396724, 3396724, 2896746, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5439032, 3177413, 3275009, 2475928, 2241602]⟩]
private theorem success : checkAll pk2_29_21_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_21_5_0 lg mn ≤ 102207760481954902 := by decide +kernel
theorem cert : Cert pk2_29_21_5_0 ![5000000000000,1490000000000,0,0] 102207760481954902 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_21_5_0 102207760481954902 ≤ 104554179828369323 := by decide +kernel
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
  | none => ![1935070168627,114512319441,19830531877,458911966]
  | some i => match i.val with
    | 1 => ![440467756695,117505064260,19860538839,406356398]
    | 3 => ![440467756695,117505064260,19860538839,406356398]
    | 4 => ![440467756695,117505064260,19860538839,406356398]
    | 5 => ![1873480759407,114512319441,19830531877,458911966]
    | 7 => ![1889593449607,114512319441,19830531877,458911966]
    | 9 => ![1726133981116,114512319441,21026434777,497199787]
    | 10 => ![2050184365467,116180657944,20516102377,429942976]
    | 12 => ![1961298381116,116309735322,23439363824,434444623]
    | 13 => ![2457624211247,114512319441,19830531877,458911966]
    | 15 => ![1967954689487,114988914675,19830531877,458911966]
    | 16 => ![2274882781116,119975942323,22764274238,370955435]
    | 17 => ![2124119333147,117252190462,21255952777,398683803]
    | 18 => ![2448001581116,123403284524,28570147120,342118719]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,114511539438,11967905564,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 115463910, 112196064, 156398788, 169722927],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3081832, 4039485, 2168505, 2168505, 2168505, 2168505, 4039485, 4039485, 4039485, 4039485, 5338660, 3394310, 3505918, 2463394, 2241602]⟩,
⟨49888,114511539438,9888752721,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 115463910, 112196064, 156447458, 169722927],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3059832, 4039485, 2155352, 2155352, 2155352, 2155352, 4039485, 4039485, 4039485, 4039485, 5321310, 3394310, 3505918, 2462584, 2241602]⟩,
⟨53272,114511539438,13031783651,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102844, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 115463910, 113606328, 155953712, 171051708],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3283013, 4039485, 2311278, 2311278, 2311278, 2311278, 4039485, 4039485, 4039485, 4039485, 5518941, 3394310, 3456904, 2470803, 2222205]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 116295914, 113004520, 156932539, 170484672],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2877486, 3935280, 2024264, 2024264, 2024264, 2024264, 3935280, 3935280, 3935280, 3935280, 5148383, 3371025, 3477820, 2454509, 2229051]⟩,
⟨51784,116308955319,9934410107,0,0,0,0,[132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 130913186, 111085450, 181437355, 181437355, 181437355, 181437355, 111085450, 111085450, 111085450, 111085450, 76350822, 117251545, 116452154, 156664049, 171639619],[2935432, 2935432, 2935432, 2935432, 2935432, 2935432, 2935432, 2935432, 2935432, 2935432, 2972671, 3544517, 2096820, 2096820, 2096820, 2096820, 3544517, 3544517, 3544517, 3544517, 5244097, 3344279, 3366652, 2458979, 2215107]⟩,
⟨46746,114511539438,7843897342,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 155126578, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 115463910, 112196064, 158163252, 169722927],[2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2484571, 4039485, 2062571, 2062571, 2062571, 2062571, 4039485, 4039485, 4039485, 4039485, 4745286, 3394310, 3505918, 2434023, 2241602]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 115463910, 112196064, 156684156, 169722927],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2965543, 4039485, 2091387, 2091387, 2091387, 2091387, 4039485, 4039485, 4039485, 4039485, 5236929, 3394310, 3505918, 2458644, 2241602]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 119024677, 115656054, 157611262, 172423580],[2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2636864, 3628917, 1840846, 1840846, 1840846, 1840846, 3628917, 3628917, 3628917, 3628917, 4914475, 3294654, 3388932, 2443212, 2205643]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 138856464, 103230260, 192446234, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 117193791, 113876986, 157155867, 171306728],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2798311, 3822826, 1963912, 1963912, 1963912, 1963912, 3822826, 3822826, 3822826, 3822826, 5068768, 3345896, 3447497, 2450792, 2219126]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 214344946, 129541505, 129541505, 129541505, 129541505, 83930453, 124306490, 122502606, 158134185, 172856377],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2492386, 3002781, 1743402, 1743402, 1743402, 1743402, 3002781, 3002781, 3002781, 3002781, 4754195, 3146832, 3197317, 2434507, 2200417]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 129633641, 98102844, 179663987, 179663987, 179663987, 179663987, 98102844, 98102844, 98102844, 98102844, 75942360, 115463910, 112196064, 156584825, 169722927],[2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 3000758, 4039485, 2118230, 2118230, 2118230, 2118230, 4039485, 4039485, 4039485, 4039485, 5272340, 3394310, 3505918, 2460298, 2241602]⟩]
private theorem success : checkAll pk2_29_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_0_0 lg mn ≤ 113887470865266786 := by decide +kernel
theorem cert : Cert pk2_29_24_0_0 ![5000000000000,1490000000000,0,0] 113887470865266786 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_0_0 113887470865266786 ≤ 116334321951539041 := by decide +kernel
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
  | none => ![1935070184604,114512319441,19830531902,458911966]
  | some i => match i.val with
    | 1 => ![440467767737,116628465585,19860538839,406356250]
    | 3 => ![440467767737,116628465585,19860538839,406356398]
    | 4 => ![440467767737,116628465585,19860538839,406356398]
    | 5 => ![1873480775384,114512319441,19830531902,458911966]
    | 7 => ![1889593465584,114512319441,19830531902,458911966]
    | 9 => ![1726133992158,114512319441,21739240826,497199139]
    | 10 => ![2050184381444,116180657944,20516102402,429942976]
    | 12 => ![1961298392158,116309735322,23439347690,434444623]
    | 13 => ![2457624227224,114512319441,19830531902,458911966]
    | 15 => ![1967954705464,114988914675,19830531902,458911966]
    | 16 => ![2274882792158,119975942323,22764274238,370955435]
    | 17 => ![2124119349124,117252190462,21255952802,398683803]
    | 18 => ![2448001592158,123403284524,28570130986,342118719]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411047, 115463910, 112196064, 148042798, 162860960],[4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 148042798, 162860960],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 148042798, 162860960],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨53888,114511539438,11967905564,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 115463910, 112196064, 150093361, 162860960],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3081832, 4039485, 2168505, 2168505, 2168505, 2168505, 4039485, 4039485, 4039485, 4039485, 5338660, 3394310, 3505918, 2568354, 2355825]⟩,
⟨49888,114511539438,9888752721,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 115463910, 112196064, 150142031, 162860960],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3059832, 4039485, 2155352, 2155352, 2155352, 2155352, 4039485, 4039485, 4039485, 4039485, 5321310, 3394310, 3505918, 2567544, 2355825]⟩,
⟨53272,114511539438,13031783651,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102844, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 115463911, 114447311, 149648285, 164189741],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3283013, 4039485, 2311278, 2311278, 2311278, 2311278, 4039485, 4039485, 4039485, 4039485, 5518941, 3394310, 3427675, 2575763, 2333707]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 116295914, 113004520, 150627112, 163622705],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2877486, 3935280, 2024264, 2024264, 2024264, 2024264, 3935280, 3935280, 3935280, 3935280, 5148383, 3371025, 3477820, 2559469, 2343146]⟩,
⟨51784,116308955319,9934410107,0,0,0,0,[132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 130913186, 111085450, 181437355, 181437355, 181437355, 181437355, 111085450, 111085450, 111085450, 111085450, 76350822, 117251545, 116452154, 150358622, 164777652],[2935432, 2935432, 2935432, 2935432, 2935432, 2935432, 2935432, 2935432, 2935432, 2935432, 2972671, 3544517, 2096820, 2096820, 2096820, 2096820, 3544517, 3544517, 3544517, 3544517, 5244097, 3344279, 3366652, 2563938, 2323920]⟩,
⟨46746,114511539438,7843897342,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 133987366, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 115463910, 112196064, 151857825, 162860960],[2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2905191, 4039485, 2062571, 2062571, 2062571, 2062571, 4039485, 4039485, 4039485, 4039485, 4745286, 3394310, 3505918, 2538983, 2355825]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059793, 133059793, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 115463910, 112196064, 150378729, 162860960],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2965543, 4039485, 2091387, 2091387, 2091387, 2091387, 4039485, 4039485, 4039485, 4039485, 5236929, 3394310, 3505918, 2563604, 2355825]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 119024677, 115656054, 151305835, 165561613],[2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2636864, 3628917, 1840846, 1840846, 1840846, 1840846, 3628917, 3628917, 3628917, 3628917, 4914475, 3294654, 3388932, 2548171, 2310871]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 143618593, 138856464, 103230260, 192446234, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 117193791, 113876986, 150850440, 164444761],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2798311, 3822826, 1963912, 1963912, 1963912, 1963912, 3822826, 3822826, 3822826, 3822826, 5068768, 3345896, 3447497, 2555752, 2329462]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 202924354, 129541505, 129541505, 129541505, 129541505, 83930453, 124306490, 122502606, 151828758, 165994410],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2492386, 3002781, 1743402, 1743402, 1743402, 1837411, 3002781, 3002781, 3002781, 3002781, 4754195, 3146832, 3197317, 2539467, 2303666]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 129633641, 98102844, 179663987, 179663987, 179663987, 179663987, 98102844, 98102844, 98102844, 98102844, 75942360, 115463910, 112196064, 150279398, 162860960],[2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 3000758, 4039485, 2118230, 2118230, 2118230, 2118230, 4039485, 4039485, 4039485, 4039485, 5272340, 3394310, 3505918, 2565257, 2355825]⟩]
private theorem success : checkAll pk2_29_24_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_16_0 lg mn ≤ 111727609568561168 := by decide +kernel
theorem cert : Cert pk2_29_24_16_0 ![5000000000000,1490000000000,0,0] 111727609568561168 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_16_0 111727609568561168 ≤ 114174460654833423 := by decide +kernel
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
  | none => ![1935070184605,114512319441,19830531903,465506893]
  | some i => match i.val with
    | 1 => ![440467767738,116628465585,19860538839,406356398]
    | 3 => ![440467767738,116628465585,19860538839,406356398]
    | 4 => ![440467767738,116628465585,19860538839,406356398]
    | 5 => ![1873480775385,114512319441,19830531903,465506893]
    | 7 => ![1889593465585,114512319441,19830531903,465506893]
    | 9 => ![1726133992159,114512319441,21739240602,497199139]
    | 10 => ![2050184381445,116180657944,20516102403,430894781]
    | 12 => ![1933617192159,117465720740,23774132382,440524759]
    | 13 => ![2457624227225,114512319441,19830531903,465506893]
    | 15 => ![1967954705465,114988914675,19830531903,465506893]
    | 16 => ![2274882792159,119975942323,22764274238,370955435]
    | 17 => ![2124119349125,117252190462,21255952803,398683812]
    | 18 => ![2448001592159,123403284524,28570150222,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 100432974, 148042798, 162860960],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 100432974, 148042798, 162860960],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 100432974, 148042798, 162860960],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,114511539438,11967905564,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816083, 91816083, 91816083, 91816083, 70925659, 103358207, 100432974, 150093361, 162860960],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 4017464, 4328855, 2845942, 2845942, 2845942, 2845942, 4328855, 4328855, 4328855, 4328855, 5659214, 3817419, 3941025, 2568354, 2355825]⟩,
⟨49888,114511539438,9888752721,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816083, 91816083, 91816083, 71176589, 103358207, 100432974, 150142031, 162860960],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3984249, 4328855, 2822028, 2822028, 2822028, 2822028, 4328855, 4328855, 4328855, 4328855, 5639247, 3817419, 3941025, 2567544, 2355825]⟩,
⟨53272,114511539438,13031783651,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816082, 91816082, 91816082, 91816082, 68630968, 103949432, 102684221, 149648285, 164189741],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 4348063, 4328855, 3079174, 3079174, 3079174, 3079174, 4328855, 4328855, 4328855, 4328855, 5855510, 3792531, 3845899, 2575763, 2333707]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 104190210, 101241430, 150627112, 163622705],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 3678010, 4204351, 2592645, 2592645, 2592645, 2592645, 4204351, 4204351, 4204351, 4204351, 5440243, 3784163, 3906864, 2559469, 2343146]⟩,
⟨51784,117464940737,9676485135,0,0,0,0,[130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 101557746, 103936882, 140752582, 140752582, 140752582, 140752582, 103936882, 103936882, 103936882, 103936882, 71862190, 108144529, 105083834, 150275009, 164708449],[2976514, 2976514, 2976514, 2976514, 2976514, 2976514, 2976514, 2976514, 2976514, 2976514, 3893498, 3792967, 2756690, 2756690, 2756690, 2756690, 3792967, 3792967, 3792967, 3792967, 5584693, 3646730, 3753105, 2565330, 2325072]⟩,
⟨46746,114511539438,7843897342,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 127121557, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80022767, 103358207, 100432974, 151857825, 162860960],[2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 3068046, 4328855, 2205138, 2205138, 2205138, 2205138, 4328855, 4328855, 4328855, 4328855, 4990202, 3817419, 3941025, 2538983, 2355825]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059793, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 103358207, 100432974, 150378729, 162860960],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 3822714, 4328855, 2705728, 2705728, 2705728, 2705728, 4328855, 4328855, 4328855, 4328855, 5542142, 3817419, 3941025, 2563604, 2355825]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 106918973, 103892964, 151305835, 165561613],[2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 3317554, 3859163, 2339751, 2339751, 2339751, 2339751, 3859163, 3859163, 3859163, 3859163, 5186981, 3689324, 3794823, 2548171, 2310871]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 143618593, 143618593, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 105088087, 102113896, 150850440, 164444761],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 3552650, 4088473, 2509432, 2509432, 2509432, 2509432, 4088473, 4088473, 4088473, 4088473, 5349326, 3752957, 3869998, 2555752, 2329462]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 117876509, 175531767, 175531767, 175531767, 175531767, 117876509, 117876509, 117876509, 117876509, 79872907, 113964939, 110739516, 151828758, 165994410],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 3081185, 3326788, 2168118, 2168118, 2168118, 2168118, 3326788, 3326788, 3326788, 3326788, 5000564, 3444440, 3556540, 2539467, 2303666]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 101628620, 91816082, 140850808, 140850808, 140850808, 140850808, 91816082, 91816082, 91816082, 91816082, 71884814, 103358207, 100432974, 150279398, 162860960],[2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 3890503, 4328855, 2754534, 2754534, 2754534, 2754534, 4328855, 4328855, 4328855, 4328855, 5582893, 3817419, 3941025, 2565257, 2355825]⟩]
private theorem success : checkAll pk2_29_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_24_0 lg mn ≤ 109385005254058797 := by decide +kernel
theorem cert : Cert pk2_29_24_24_0 ![5000000000000,1490000000000,0,0] 109385005254058797 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_24_0 109385005254058797 ≤ 111831856340331052 := by decide +kernel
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
  | none => ![1935070168627,114512319441,19830531877,465506893]
  | some i => match i.val with
    | 1 => ![440467756695,116640990010,19860538839,406452313]
    | 3 => ![440467756695,116640990010,19860538839,406452313]
    | 4 => ![440467756695,116640990010,19860538839,406452313]
    | 5 => ![1873480759407,114512319441,19830531877,465506893]
    | 7 => ![1889593449607,114512319441,19830531877,465506893]
    | 9 => ![1726133981116,114512319441,21739256934,497199881]
    | 10 => ![2050184365467,116180657944,20516102377,430894781]
    | 12 => ![1933617181116,117465720740,23774128758,440524759]
    | 13 => ![2457624211247,114512319441,19830531877,465506893]
    | 15 => ![1967954689487,114988914675,19830531877,465506893]
    | 16 => ![2274882781116,119975942323,22764274700,370955435]
    | 17 => ![2124119333147,117252190462,21255952777,398683214]
    | 18 => ![2448001581116,123403284524,28570150684,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358207, 102255960, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3863995, 2497528, 2241602]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 102255960, 154348225, 169722927],[4941952, 4941952, 4941953, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3863995, 2497528, 2241602]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 102255960, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3863995, 2497528, 2241602]⟩,
⟨53888,114511539438,11967905564,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 103936882, 102255960, 156398788, 169722927],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 4017464, 4328855, 2845942, 2845942, 2845942, 2845942, 4328855, 4328855, 4328855, 4328855, 5659214, 3792967, 3863995, 2463394, 2241602]⟩,
⟨49888,114511539438,9888752721,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 103936882, 102255960, 156447458, 169722927],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3984249, 4328855, 2822028, 2822028, 2822028, 2822028, 4328855, 4328855, 4328855, 4328855, 5639247, 3792967, 3863995, 2462584, 2241602]⟩,
⟨53272,114511539438,13031783651,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 103936882, 104507207, 155953712, 171051708],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 4348063, 4328855, 3079174, 3079174, 3079174, 3079174, 4328855, 4328855, 4328855, 4328855, 5855510, 3792967, 3773146, 2470803, 2222205]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 106066292, 103064416, 156932539, 170484672],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 3678010, 4204351, 2592645, 2592645, 2592645, 2592645, 4204351, 4204351, 4204351, 4204351, 5440243, 3718959, 3829833, 2454509, 2229051]⟩,
⟨51784,117464940737,9676485135,0,0,0,0,[130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 101557746, 103936882, 140752582, 140752582, 140752582, 140752582, 103936882, 103936882, 103936882, 103936882, 71862190, 109582461, 106906820, 156580436, 171570416],[2976514, 2976514, 2976514, 2976514, 2976514, 2976514, 2976514, 2976514, 2976514, 2976514, 3893498, 3792967, 2756690, 2756690, 2756690, 2756690, 3792967, 3792967, 3792967, 3792967, 5584693, 3596754, 3689747, 2460371, 2215943]⟩,
⟨46746,114511539438,7843897342,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 127121557, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80022767, 103936882, 102255960, 158163252, 169722927],[2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 3068046, 4328855, 2205138, 2205138, 2205138, 2205138, 4328855, 4328855, 4328855, 4328855, 4990202, 3792967, 3863995, 2434023, 2241602]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 104847918, 102255960, 156684156, 169722927],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 3822714, 4328855, 2705728, 2705728, 2705728, 2705728, 4328855, 4328855, 4328855, 4328855, 5542142, 3761304, 3863995, 2458644, 2241602]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 108795056, 105715950, 157611262, 172423580],[2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 3317554, 3859163, 2339751, 2339751, 2339751, 2339751, 3859163, 3859163, 3859163, 3859163, 5186981, 3624120, 3731135, 2443212, 2205643]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618593, 143618593, 143618592, 143618592, 143618593, 143618593, 143618592, 143618593, 143618593, 143618593, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 106964169, 103936882, 157155867, 171306728],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 3552650, 4088473, 2509432, 2509432, 2509432, 2509432, 4088473, 4088473, 4088473, 4088473, 5349326, 3687753, 3792967, 2450792, 2219126]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 117876509, 175531767, 175531767, 175531767, 175531767, 117876509, 117876509, 117876509, 117876509, 79872907, 115841022, 112562502, 158134185, 172856377],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 3081185, 3326788, 2168118, 2168118, 2168118, 2168118, 3326788, 3326788, 3326788, 3326788, 5000564, 3383756, 3493182, 2434507, 2200417]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 101628620, 91816082, 140850808, 140850808, 140850808, 140850808, 91816082, 91816082, 91816082, 91816082, 71884814, 103936882, 102255960, 156584825, 169722927],[2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 3890503, 4328855, 2754534, 2754534, 2754534, 2754534, 4328855, 4328855, 4328855, 4328855, 5582893, 3792967, 3863995, 2460298, 2241602]⟩]
private theorem success : checkAll pk2_29_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_8_0 lg mn ≤ 111478344552546327 := by decide +kernel
theorem cert : Cert pk2_29_24_8_0 ![5000000000000,1490000000000,0,0] 111478344552546327 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_8_0 111478344552546327 ≤ 113925195638818582 := by decide +kernel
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
  | none => ![1812443558267,113323322965,19830531876,473027335]
  | some i => match i.val with
    | 1 => ![440467756696,117505064260,19860538839,406356398]
    | 3 => ![440467756696,117505064260,19860538839,406356398]
    | 4 => ![440467756696,117505064260,19860538839,406356398]
    | 5 => ![1873480759407,113839481988,19830531876,458911966]
    | 7 => ![1889593449607,113975738742,19830531876,458911966]
    | 9 => ![1726133981116,113323322965,21026434776,497199787]
    | 10 => ![2050184365467,116180657944,20516102376,429942976]
    | 12 => ![1986492781116,115257582050,23134668095,428910459]
    | 13 => ![2457624211247,113749561671,19830531876,458911966]
    | 15 => ![1967954689487,114988914675,19830531876,458911966]
    | 16 => ![2274882781116,119975942323,22764274237,370955435]
    | 17 => ![2124119333147,117252190462,21255952776,398683803]
    | 18 => ![2448001581116,123403284524,28570147119,342118719]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772199, 80772199, 80772199, 80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4941952, 4941952, 4941952, 4941952, 4941952, 4941953, 4941952, 4941952, 4941952, 4941952, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4941952, 4941952, 4941953, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 126672092, 126672092, 126672093, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 115463910, 112196064, 156398788, 169722927],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3081832, 4039485, 2168505, 2168505, 2168505, 2168505, 4039485, 4039485, 4039485, 4039485, 5338660, 3394310, 3505918, 2463394, 2241602]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761529, 127761528, 127761528, 127761529, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 115463910, 112196064, 156447458, 169722927],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3059832, 4039485, 2155352, 2155352, 2155352, 2155352, 4039485, 4039485, 4039485, 4039485, 5321310, 3394310, 3505918, 2462584, 2241602]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102845, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 115463911, 113606328, 155953712, 171051708],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3283013, 4039485, 2311278, 2311278, 2311278, 2311278, 4039485, 4039485, 4039485, 4039485, 5518941, 3394310, 3456904, 2470803, 2222205]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619600, 138619600, 138619601, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 116295914, 113004520, 156932539, 170484672],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2877486, 3935280, 2024264, 2024264, 2024264, 2024264, 3935280, 3935280, 3935280, 3935280, 5148383, 3371025, 3477820, 2454509, 2229051]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 132142308, 109989421, 183140840, 183140840, 183140840, 183140840, 109989421, 109989421, 109989421, 109989421, 76743187, 117387643, 116092843, 156740152, 171702605],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2945691, 3582610, 2076255, 2076255, 2076255, 2076255, 3582610, 3582610, 3582610, 3582610, 5216967, 3340470, 3376708, 2457712, 2214347]⟩,
⟨46746,113748781668,8008340471,0,0,0,0,[125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 155126578, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 115463910, 112196064, 158163252, 169722927],[3100747, 3100747, 3100747, 3100747, 3100747, 3100747, 3100747, 3100747, 3100747, 3100747, 2484571, 4039485, 2062571, 2062571, 2062571, 2062571, 4039485, 4039485, 4039485, 4039485, 4745286, 3394310, 3505918, 2434023, 2241602]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 115463910, 112196064, 156684156, 169722927],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2965543, 4039485, 2091387, 2091387, 2091387, 2091387, 4039485, 4039485, 4039485, 4039485, 5236929, 3394310, 3505918, 2458644, 2241602]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 119024677, 115656054, 157611262, 172423580],[2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2636864, 3628917, 1840846, 1840846, 1840846, 1840846, 3628917, 3628917, 3628917, 3628917, 4914475, 3294654, 3388932, 2443212, 2205643]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 138856464, 103230260, 170456466, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 117193791, 113876986, 157155867, 171306728],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2798311, 3822826, 2229391, 1963912, 1963912, 1963912, 3822826, 3822826, 3822826, 3822826, 5068768, 3345896, 3447497, 2450792, 2219126]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 202924354, 129541505, 129541505, 129541505, 129541505, 83930453, 125489016, 122502606, 158134185, 172856377],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2492386, 3002781, 1743402, 1743402, 1743402, 1837411, 3002781, 3002781, 3002781, 3002781, 4754195, 3113736, 3197317, 2434507, 2200417]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 123651271, 98102844, 171372803, 171372803, 171372803, 171372803, 98102844, 98102844, 98102844, 98102844, 74032646, 115463910, 112196064, 156214419, 169722927],[3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3165170, 4039485, 2218328, 2218328, 2218328, 2218328, 4039485, 4039485, 4039485, 4039485, 5411987, 3394310, 3505918, 2466463, 2241602]⟩]
private theorem success : checkAll pk2_29_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_0_0 lg mn ≤ 112984129425480090 := by decide +kernel
theorem cert : Cert pk2_29_25_0_0 ![5000000000000,1490000000000,0,0] 112984129425480090 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_0_0 112984129425480090 ≤ 115359149780910981 := by decide +kernel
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
  | none => ![1812443574245,113323322965,19830531902,473027335]
  | some i => match i.val with
    | 1 => ![440467767739,117505064260,19860538839,406356398]
    | 3 => ![440467767739,117505064260,19860538839,406356398]
    | 4 => ![440467767739,117505064260,19860538839,406356398]
    | 5 => ![1873480775385,113839481988,19830531902,458911966]
    | 7 => ![1889593465585,113975738742,19830531902,458911966]
    | 9 => ![1726133992159,113323322965,21026434802,497199787]
    | 10 => ![2050184381445,116180657944,20516102402,429942976]
    | 12 => ![1986492792159,115257582050,23134651961,428910459]
    | 13 => ![2040113867305,113749561671,19830531902,458911966]
    | 15 => ![1967954705465,114988914675,19830531902,458911966]
    | 16 => ![2274882792159,119975942323,22764274237,370955435]
    | 17 => ![2124119349125,117252190462,21255952802,398683559]
    | 18 => ![2448001592159,123403284524,28570130985,342118719]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 148042798, 162860960],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 148042798, 162860960],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 148042798, 162860960],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 126672093, 126672093, 126672093, 126672093, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 115463910, 112196064, 150093361, 162860960],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3081832, 4039485, 2168505, 2168505, 2168505, 2168505, 4039485, 4039485, 4039485, 4039485, 5338660, 3394310, 3505918, 2568354, 2355825]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761529, 127761528, 127761528, 127761529, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 115463910, 112196064, 150142031, 162860960],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3059832, 4039485, 2155352, 2155352, 2155352, 2155352, 4039485, 4039485, 4039485, 4039485, 5321310, 3394310, 3505918, 2567544, 2355825]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102845, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 115463910, 113606328, 149648285, 164189741],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3283013, 4039485, 2311278, 2311278, 2311278, 2311278, 4039485, 4039485, 4039485, 4039485, 5518941, 3394310, 3456904, 2575763, 2333707]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619600, 138619601, 138619601, 138619601, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 116295914, 113004520, 150627112, 163622705],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2877486, 3935280, 2024264, 2024264, 2024264, 2024264, 3935280, 3935280, 3935280, 3935280, 5148383, 3371025, 3477820, 2559469, 2343146]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 132142308, 109989421, 183140840, 183140840, 183140840, 183140840, 109989421, 109989421, 109989421, 109989421, 76743187, 117387643, 116092843, 150434725, 164840638],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2945691, 3582610, 2076255, 2076255, 2076255, 2076255, 3582610, 3582610, 3582610, 3582610, 5216967, 3340470, 3376708, 2562672, 2322872]⟩,
⟨46746,113748781668,8008340471,0,0,0,0,[125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 134758237, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 77578254, 115463910, 112196064, 150596693, 162860960],[3100747, 3100747, 3100747, 3100747, 3100747, 3100747, 3100747, 3100747, 3100747, 3100747, 2888270, 4039485, 2062571, 2062571, 2062571, 2062571, 4039485, 4039485, 4039485, 4039485, 5159227, 3394310, 3505918, 2559975, 2355825]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793, 133059792, 133059793, 133059793, 133059793, 133059792, 133059792, 133059792, 133059792, 133059793, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 115463910, 112196064, 150378729, 162860960],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2965543, 4039485, 2091387, 2091387, 2091387, 2091387, 4039485, 4039485, 4039485, 4039485, 5236929, 3394310, 3505918, 2563604, 2355825]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 119024677, 115656054, 151305835, 165561613],[2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2636864, 3628917, 1840846, 1840846, 1840846, 1840846, 3628917, 3628917, 3628917, 3628917, 4914475, 3294654, 3388932, 2548171, 2310871]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 138856464, 103230260, 192446234, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 117193791, 113876986, 150850440, 164444761],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2798311, 3822826, 1963912, 1963912, 1963912, 1963912, 3822826, 3822826, 3822826, 3822826, 5068768, 3345896, 3447497, 2555752, 2329462]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 202924354, 129541505, 129541505, 129541505, 129541505, 83930453, 125489016, 122502606, 151828758, 165994410],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2492386, 3002781, 1743402, 1743402, 1743402, 1837411, 3002781, 3002781, 3002781, 3002781, 4754195, 3113736, 3197317, 2539467, 2303666]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 123651271, 98102844, 171372803, 171372803, 171372803, 171372803, 98102844, 98102844, 98102844, 98102844, 74032646, 115463910, 112196064, 149908992, 162860960],[3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3165170, 4039485, 2218328, 2218328, 2218328, 2218328, 4039485, 4039485, 4039485, 4039485, 5411987, 3394310, 3505918, 2571423, 2355825]⟩]
private theorem success : checkAll pk2_29_25_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_16_0 lg mn ≤ 110941246645440991 := by decide +kernel
theorem cert : Cert pk2_29_25_16_0 ![5000000000000,1490000000000,0,0] 110941246645440991 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_16_0 110941246645440991 ≤ 113316267000871882 := by decide +kernel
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
  | none => ![1676369621768,115258031597,19830531877,512968486]
  | some i => match i.val with
    | 1 => ![440467756697,116628465585,19860538839,406356398]
    | 3 => ![440467756697,116628465585,19860538839,406356398]
    | 4 => ![440467756697,116628465585,19860538839,406356250]
    | 5 => ![1873480759408,115258031597,19830531877,458911966]
    | 7 => ![1889593449608,115258031597,19830531877,458911966]
    | 9 => ![1726133981117,115258031597,21026434777,497199139]
    | 10 => ![2050184365468,116180657944,20516102377,429942976]
    | 12 => ![1938322171008,117269245688,23717231375,439491423]
    | 13 => ![2457624211248,115258031597,19830531877,458911966]
    | 15 => ![1967954689488,115258031597,19830531877,458911966]
    | 16 => ![2274882781117,119975942323,22764274237,370955435]
    | 17 => ![2124119333148,117252190462,21255952777,398683802]
    | 18 => ![2448001581117,123403284524,28570147119,342118719]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463911, 112196064, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4941952, 4941953, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,115257251594,11802480993,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 115463910, 112196064, 156398788, 169722927],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3081832, 4039485, 2168505, 2168505, 2168505, 2168505, 4039485, 4039485, 4039485, 4039485, 5338660, 3394310, 3505918, 2463394, 2241602]⟩,
⟨49888,115257251594,9727195571,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 115463910, 112196064, 156447458, 169722927],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3059832, 4039485, 2155352, 2155352, 2155352, 2155352, 4039485, 4039485, 4039485, 4039485, 5321310, 3394310, 3505918, 2462584, 2241602]⟩,
⟨53272,115257251594,12874577904,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102844, 165537144, 165537144, 165537144, 165537144, 98102844, 98102844, 98102844, 98102844, 72688514, 115463910, 113606328, 155953712, 171051708],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3283013, 4039485, 2311278, 2311278, 2311278, 2311278, 4039485, 4039485, 4039485, 4039485, 5518941, 3394310, 3456904, 2470803, 2222205]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 116295914, 113004520, 156932539, 170484672],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2877486, 3935280, 2024264, 2024264, 2024264, 2024264, 3935280, 3935280, 3935280, 3935280, 5148383, 3371025, 3477820, 2454509, 2229051]⟩,
⟨51784,117268465685,9720322904,0,0,0,0,[131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 129792289, 112084973, 179883863, 179883863, 179883863, 179883863, 112084973, 112084973, 112084973, 112084973, 75993005, 117464179, 116779828, 156594648, 171582178],[2969532, 2969532, 2969532, 2969532, 2969532, 2969532, 2969532, 2969532, 2969532, 2969532, 2997276, 3509779, 2115576, 2115576, 2115576, 2115576, 3509779, 3509779, 3509779, 3509779, 5268838, 3338328, 3357481, 2460134, 2215801]⟩,
⟨46746,115257251594,7683129082,0,0,0,0,[133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 155126578, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 115463910, 112196064, 158163252, 169722927],[2905191, 2905191, 2905191, 2905191, 2905191, 2905191, 2905191, 2905191, 2905191, 2905191, 2484571, 4039485, 2062571, 2062571, 2062571, 2062571, 4039485, 4039485, 4039485, 4039485, 4745286, 3394310, 3505918, 2434023, 2241602]⟩,
⟨49416,115257251594,9566948544,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 115463910, 112196064, 156684156, 169722927],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2965543, 4039485, 2091387, 2091387, 2091387, 2091387, 4039485, 4039485, 4039485, 4039485, 5236929, 3394310, 3505918, 2458644, 2241602]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 119024677, 115656054, 157611262, 172423580],[2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2636864, 3628917, 1840846, 1840846, 1840846, 1840846, 3628917, 3628917, 3628917, 3628917, 4914475, 3294654, 3388932, 2443212, 2205643]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618592, 138856464, 103230260, 170456466, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 117193791, 113876986, 157155867, 171306728],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2798311, 3822826, 2229391, 1963912, 1963912, 1963912, 3822826, 3822826, 3822826, 3822826, 5068768, 3345896, 3447497, 2450792, 2219126]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 214344946, 129541505, 129541505, 129541505, 129541505, 83930453, 123564836, 122502606, 158134185, 172856377],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2492386, 3002781, 1743402, 1743402, 1743402, 1743402, 3002781, 3002781, 3002781, 3002781, 4754195, 3167589, 3197317, 2434507, 2200417]⟩,
⟨45067,115257251594,9803442845,0,0,0,0,[113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 117012871, 98102844, 162172403, 162172403, 162172403, 162172403, 98102844, 98102845, 98102845, 98102845, 71913510, 115463910, 112196064, 155803394, 169722927],[3465995, 3465995, 3465995, 3465995, 3465995, 3465995, 3465995, 3465995, 3465995, 3465995, 3350959, 4039485, 2367287, 2367287, 2367287, 2367287, 4039485, 4039485, 4039485, 4039485, 5580609, 3394310, 3505918, 2473305, 2241602]⟩]
private theorem success : checkAll pk2_29_25_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_1_0 lg mn ≤ 112820138322881655 := by decide +kernel
theorem cert : Cert pk2_29_25_1_0 ![5000000000000,1490000000000,0,0] 112820138322881655 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_1_0 112820138322881655 ≤ 115166557669296076 := by decide +kernel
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
  | none => ![1812443574245,113323322965,19830531902,473027335]
  | some i => match i.val with
    | 1 => ![440467767738,116640990010,19860538839,406452313]
    | 3 => ![440467767738,116640990010,19860538839,406452313]
    | 4 => ![440467767738,116640990010,19860538839,406452313]
    | 5 => ![1873480775385,113839481988,19830531902,465506893]
    | 7 => ![1889593465585,113975738742,19830531902,465506893]
    | 9 => ![1726133992159,113323322965,21739240602,497199139]
    | 10 => ![2050184381445,116180657944,20516102402,430894781]
    | 12 => ![1986492792159,115257582050,23134671302,428910459]
    | 13 => ![2457624227225,113550425881,19830531902,465506893]
    | 15 => ![1967954705465,114988914675,19830531902,465506893]
    | 16 => ![2274882792159,119975942323,22764274238,370955435]
    | 17 => ![2124119349125,117252190462,21255952802,398683812]
    | 18 => ![2448001592159,123403284524,27712753502,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358207, 100432974, 148042798, 162860960],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 100432974, 148042798, 162860960],[4941952, 4941953, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 126672093, 126672093, 126672093, 126672093, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 103358207, 100432974, 150093361, 162860960],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 4017464, 4328855, 2845942, 2845942, 2845942, 2845942, 4328855, 4328855, 4328855, 4328855, 5659214, 3817419, 3941025, 2568354, 2355825]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 103358207, 100432974, 150142031, 162860960],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3984249, 4328855, 2822028, 2822028, 2822028, 2822028, 4328855, 4328855, 4328855, 4328855, 5639247, 3817419, 3941025, 2567544, 2355825]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816083, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 103949432, 102684221, 149648285, 164189741],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 4348063, 4328855, 3079174, 3079174, 3079174, 3079174, 4328855, 4328855, 4328855, 4328855, 5855510, 3792531, 3845899, 2575763, 2333707]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619600, 138619600, 138619600, 138619600, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 104190210, 101241430, 150627112, 163622705],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 3678010, 4204351, 2592645, 2592645, 2592645, 2592645, 4204351, 4204351, 4204351, 4204351, 5440243, 3784163, 3906864, 2559469, 2343146]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 104137287, 100254897, 144327661, 144327661, 144327661, 144327661, 100254897, 100254897, 100254897, 100254897, 72685641, 107368484, 104329753, 150434725, 164840638],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 3786002, 3948550, 2678215, 2678215, 2678215, 2678215, 3948550, 3948550, 3948550, 3948550, 5519170, 3673701, 3779313, 2562672, 2322872]⟩,
⟨46746,113549645878,8051272203,0,0,0,0,[124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 127121557, 91816082, 170456466, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80022767, 103358207, 100432974, 151857825, 162860960],[3145308, 3145308, 3145308, 3145308, 3145308, 3145308, 3145308, 3145308, 3145308, 3145308, 3068046, 4328855, 2229391, 2205138, 2205138, 2205138, 4328855, 4328855, 4328855, 4328855, 4990202, 3817419, 3941025, 2538983, 2355825]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 103358207, 100432974, 150378729, 162860960],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 3822714, 4328855, 2705728, 2705728, 2705728, 2705728, 4328855, 4328855, 4328855, 4328855, 5542142, 3817419, 3941025, 2563604, 2355825]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 106918973, 103892964, 151305835, 165561613],[2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 3317554, 3859163, 2339751, 2339751, 2339751, 2339751, 3859163, 3859163, 3859163, 3859163, 5186981, 3689324, 3794823, 2548171, 2310871]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 143618593, 143618593, 143618593, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 105088087, 102113896, 150850440, 164444761],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 3552650, 4088473, 2509432, 2509432, 2509432, 2509432, 4088473, 4088473, 4088473, 4088473, 5349326, 3752957, 3869998, 2555752, 2329462]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 120170582, 175531767, 175531767, 175531767, 175531767, 120170582, 120170582, 120170582, 120170582, 79872907, 112924409, 109728435, 151828758, 165994410],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 3081185, 3262584, 2168118, 2168118, 2168118, 2168118, 3262584, 3262584, 3262584, 3262584, 5000564, 3480604, 3591681, 2539467, 2303666]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 95646250, 91816082, 132559624, 132559624, 132559624, 132559624, 91816082, 91816083, 91816083, 91816083, 69975100, 103358206, 100432974, 149908992, 162860960],[3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 4143288, 4328855, 2936531, 2936531, 2936531, 2936531, 4328855, 4328855, 4328855, 4328855, 5734851, 3817419, 3941025, 2571423, 2355825]⟩]
private theorem success : checkAll pk2_29_25_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_24_0 lg mn ≤ 108482675966063322 := by decide +kernel
theorem cert : Cert pk2_29_25_24_0 ![5000000000000,1490000000000,0,0] 108482675966063322 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_24_0 108482675966063322 ≤ 110857696321494213 := by decide +kernel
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
  | none => ![1676369637745,115841657358,19830531903,512968391]
  | some i => match i.val with
    | 1 => ![440467767738,116640990010,19860538839,406356398]
    | 3 => ![440467767738,116640990010,19860538839,406356398]
    | 4 => ![440467767738,116640990010,19860538839,406356398]
    | 5 => ![1873480775385,115841657358,19830531903,465506893]
    | 7 => ![1889593465585,115841657358,19830531903,465506893]
    | 9 => ![1726133992159,115841657358,21739240602,497199139]
    | 10 => ![2050184381445,116180657944,20516102403,430894781]
    | 12 => ![1909887992159,118456688853,24061109334,445737023]
    | 13 => ![2457624227225,115841657358,19830531903,465506893]
    | 15 => ![1967954705465,115841657358,19830531903,465506893]
    | 16 => ![2274882792159,119975942323,22764274238,370955435]
    | 17 => ![2124119349125,117252190462,21255952803,398683811]
    | 18 => ![2448001592159,123403284524,28570150222,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 100432974, 148042798, 162860960],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 100432974, 148042798, 162860960],[4941952, 4941953, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 100432974, 148042798, 162860960],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,115840877355,11673012753,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 103358207, 100432974, 150093361, 162860960],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 4017464, 4328855, 2845942, 2845942, 2845942, 2845942, 4328855, 4328855, 4328855, 4328855, 5659214, 3817419, 3941025, 2568354, 2355825]⟩,
⟨49888,115840877355,9600754137,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 103358207, 100432974, 150142031, 162860960],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3984249, 4328855, 2822028, 2822028, 2822028, 2822028, 4328855, 4328855, 4328855, 4328855, 5639247, 3817419, 3941025, 2567544, 2355825]⟩,
⟨53272,115840877355,12751542060,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 103949432, 102684221, 149648285, 164189741],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 4348063, 4328855, 3079174, 3079174, 3079174, 3079174, 4328855, 4328855, 4328855, 4328855, 5855510, 3792531, 3845899, 2575763, 2333707]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619601, 138619601, 138619601, 138619601, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 104190210, 101241430, 150627112, 163622705],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 3678010, 4204351, 2592645, 2592645, 2592645, 2592645, 4204351, 4204351, 4204351, 4204351, 5440243, 3784163, 3906864, 2559469, 2343146]⟩,
⟨51784,118455908850,9455379039,0,0,0,0,[129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 100400100, 102714410, 139148158, 139148158, 139148158, 139148158, 102714410, 102714410, 102714410, 102714410, 71492642, 108492802, 105422251, 150203332, 164649126],[3011732, 3011732, 3011732, 3011732, 3011732, 3011732, 3011732, 3011732, 3011732, 3011732, 3942414, 3844623, 2791908, 2791908, 2791908, 2791908, 3844623, 3844623, 3844623, 3844623, 5614098, 3634625, 3741343, 2566523, 2326060]⟩,
⟨46746,115840877355,7557305065,0,0,0,0,[133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 127121557, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816083, 91816082, 80022767, 103358207, 100432974, 151857825, 162860960],[2905191, 2905191, 2905191, 2905191, 2905191, 2905191, 2905191, 2905191, 2905191, 2905191, 3068046, 4328855, 2205138, 2205138, 2205138, 2205138, 4328855, 4328855, 4328855, 4328855, 4990202, 3817419, 3941025, 2538983, 2355825]⟩,
⟨49416,115840877355,9441236080,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 103358207, 100432974, 150378729, 162860960],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 3822714, 4328855, 2705728, 2705728, 2705728, 2705728, 4328855, 4328855, 4328855, 4328855, 5542142, 3817419, 3941025, 2563604, 2355825]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 106918973, 103892964, 151305835, 165561613],[2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 3317554, 3859163, 2339751, 2339751, 2339751, 2339751, 3859163, 3859163, 3859163, 3859163, 5186981, 3689324, 3794823, 2548171, 2310871]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 143618592, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 105088087, 102113896, 150850440, 164444761],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 3552650, 4088473, 2509432, 2509432, 2509432, 2509432, 4088473, 4088473, 4088473, 4088473, 5349326, 3752957, 3869998, 2555752, 2329462]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 115311658, 175531767, 175531767, 175531767, 175531767, 115311658, 115311658, 115311658, 115311658, 79872907, 113964939, 110739516, 151828758, 165994410],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 3081185, 3398571, 2168118, 2168118, 2168118, 2168118, 3398571, 3398571, 3398571, 3398571, 5000564, 3444440, 3556540, 2539467, 2303666]⟩,
⟨45067,115840877355,9692068561,0,0,0,0,[113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 89007851, 91816082, 123359224, 123359224, 123359224, 123359224, 91816082, 91816082, 91816082, 91816082, 67855964, 103358207, 100432974, 149497967, 162860960],[3465995, 3465995, 3465995, 3465995, 3465995, 3465995, 3465995, 3465995, 3465995, 3465995, 4470633, 4328855, 3173343, 3173343, 3173343, 3173343, 4328855, 4328855, 4328855, 4328855, 5925825, 3817419, 3941025, 2578265, 2355825]⟩]
private theorem success : checkAll pk2_29_25_25_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_25_0 lg mn ≤ 108435681464300461 := by decide +kernel
theorem cert : Cert pk2_29_25_25_0 ![5000000000000,1490000000000,0,0] 108435681464300461 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_25_0 108435681464300461 ≤ 110782100810714882 := by decide +kernel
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
  | none => ![1812443558268,113323322965,19830531877,473027335]
  | some i => match i.val with
    | 1 => ![440467756696,116628465585,19860538839,406452313]
    | 3 => ![440467756696,116628465585,19860538839,406452313]
    | 4 => ![440467756696,116628465585,19860538839,406452313]
    | 5 => ![1873480759408,113839481988,19830531877,465506893]
    | 7 => ![1889593449608,113975738742,19830531877,465506893]
    | 9 => ![1726133981117,113323322965,21739256934,497199881]
    | 10 => ![2050184365468,116180657944,20516102377,430894781]
    | 12 => ![1962088781117,116276724263,23413096420,434270871]
    | 13 => ![2457624211248,113550425881,19830531877,465506893]
    | 15 => ![1967954689488,114988914675,19830531877,465506893]
    | 16 => ![2274882781117,119975942323,22764274700,370955435]
    | 17 => ![2124119333148,117252190462,21255952777,398683214]
    | 18 => ![2448001581117,123403284524,28570150684,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 102255960, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3863995, 2497528, 2241602]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 102255960, 154348225, 169722927],[4941952, 4941952, 4941953, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3863995, 2497528, 2241602]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 102255960, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3863995, 2497528, 2241602]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 104923546, 102255960, 156398788, 169722927],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 4017464, 4328855, 2845942, 2845942, 2845942, 2845942, 4328855, 4328855, 4328855, 4328855, 5659214, 3758676, 3863995, 2463394, 2241602]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 105184008, 102255960, 156447458, 169722927],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3984249, 4328855, 2822028, 2822028, 2822028, 2822028, 4328855, 4328855, 4328855, 4328855, 5639247, 3749623, 3863995, 2462584, 2241602]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816083, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 103936882, 104507207, 155953712, 171051708],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 4348063, 4328855, 3079174, 3079174, 3079174, 3079174, 4328855, 4328855, 4328855, 4328855, 5855510, 3792967, 3773146, 2470803, 2222205]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 106066292, 103064416, 156932539, 170484672],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 3678010, 4204351, 2592645, 2592645, 2592645, 2592645, 4204351, 4204351, 4204351, 4204351, 5440243, 3718959, 3829833, 2454509, 2229051]⟩,
⟨51784,116275944260,9941775577,0,0,0,0,[132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 102946729, 103936882, 142677623, 142677623, 142677623, 142677623, 103936882, 103936882, 103936882, 103936882, 72305586, 109582461, 106481071, 156666437, 171641595],[2934258, 2934258, 2934258, 2934258, 2934258, 2934258, 2934258, 2934258, 2934258, 2934258, 3834806, 3792967, 2714434, 2714434, 2714434, 2714434, 3792967, 3792967, 3792967, 3792967, 5549411, 3596754, 3704544, 2458939, 2215083]⟩,
⟨46746,113549645878,8051272203,0,0,0,0,[124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 127121557, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80022767, 104371001, 102255960, 158163252, 169722927],[3145308, 3145308, 3145308, 3145308, 3145308, 3145308, 3145308, 3145308, 3145308, 3145308, 3068046, 4328855, 2205138, 2205138, 2205138, 2205138, 4328855, 4328855, 4328855, 4328855, 4990202, 3777879, 3863995, 2434023, 2241602]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 105234289, 102255960, 156684156, 169722927],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 3822714, 4328855, 2705728, 2705728, 2705728, 2705728, 4328855, 4328855, 4328855, 4328855, 5542142, 3747876, 3863995, 2458644, 2241602]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 108795056, 105715950, 157611262, 172423580],[2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 3317554, 3859163, 2339751, 2339751, 2339751, 2339751, 3859163, 3859163, 3859163, 3859163, 5186981, 3624120, 3731135, 2443212, 2205643]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 143618592, 143618593, 143618593, 143618593, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 106964169, 103936882, 157155867, 171306728],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 3552650, 4088473, 2509432, 2509432, 2509432, 2509432, 4088473, 4088473, 4088473, 4088473, 5349326, 3687753, 3792967, 2450792, 2219126]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 120170582, 175531767, 175531767, 175531767, 175531767, 120170582, 120170582, 120170582, 120170582, 79872907, 115841022, 112562502, 158134185, 172856377],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 3081185, 3262584, 2168118, 2168118, 2168118, 2168118, 3262584, 3262584, 3262584, 3262584, 5000564, 3383756, 3493182, 2434507, 2200417]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 95646250, 91816082, 132559624, 132559624, 132559624, 132559624, 91816082, 91816082, 91816082, 91816082, 69975100, 103936882, 102255960, 156214419, 169722927],[3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 4143288, 4328855, 2936531, 2936531, 2936531, 2936531, 4328855, 4328855, 4328855, 4328855, 5734851, 3792967, 3863995, 2466463, 2241602]⟩]
private theorem success : checkAll pk2_29_25_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_8_0 lg mn ≤ 110572326048138160 := by decide +kernel
theorem cert : Cert pk2_29_25_8_0 ![5000000000000,1490000000000,0,0] 110572326048138160 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_8_0 110572326048138160 ≤ 112947346403569051 := by decide +kernel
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
  | none => ![1037840568180,114649388025,19328672365,525281853]
  | some i => match i.val with
    | 1 => ![440467756695,127591090553,17386470705,407634407]
    | 3 => ![440467756695,127591090553,17386470705,407634555]
    | 4 => ![440467756695,127591090553,17386470705,407634555]
    | 5 => ![972853704091,93887919877,17356463743,592897981]
    | 7 => ![1058808568180,96218546745,18532663649,552007421]
    | 9 => ![917749098151,93887919877,17380705983,597781271]
    | 10 => ![1064830779651,95503830109,19755624678,510440157]
    | 12 => ![849604568180,94511784185,21196596523,648055243]
    | 13 => ![1234424541151,93887919877,17356463743,592897981]
    | 15 => ![995484965691,93887919877,17356463743,592897981]
    | 16 => ![953078828171,95471600581,17356463743,592897981]
    | 17 => ![1076556593791,93887919877,17356463743,592897981]
    | 18 => ![1021407368180,94031989665,21269927323,534315023]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127590310550,17385394993,135946600,2862185,100334165,3945200,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 103936882, 154348225, 169722927],[6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,127590310550,17385394993,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 103936882, 154348225, 169722927],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,127590310550,17385394993,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 103936882, 154348225, 169722927],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 103936882, 103936882, 155454965, 169722927],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3378435, 3378435, 5053125, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6088812, 3792967, 3792967, 2479105, 2241602]⟩,
⟨49888,96217766742,13852064510,0,0,0,0,[113193052, 113193052, 113193052, 113193052, 113193052, 113193052, 113193052, 87936174, 125220209, 125220209, 83306066, 82117321, 154247399, 154247399, 154247399, 154247399, 82117321, 82117321, 82117321, 82117321, 67398165, 108391996, 105324298, 155714599, 170853807],[3471267, 3471267, 3471267, 3471267, 3471267, 3471267, 3471267, 4524738, 3121260, 3121260, 4791315, 4861985, 2499206, 2499206, 2499206, 2499206, 4861985, 4861985, 4861985, 4861985, 5967361, 3638129, 3744747, 2474783, 2224594]⟩,
⟨53272,93887139874,17379673281,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 103936882, 103936882, 155288516, 169722927],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 5239006, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6170939, 3792967, 3792967, 2481876, 2241602]⟩,
⟨58946,95503050106,19754578322,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 86419532, 162328579, 162328579, 162328579, 162328579, 86419532, 86419532, 86419532, 86419532, 67491953, 107025778, 106734692, 155732791, 170868862],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 4773848, 4606220, 2364687, 2364687, 2364687, 2364687, 4606220, 4606220, 4606220, 4606220, 5958852, 3685612, 3695729, 2474480, 2224412]⟩,
⟨51784,94511004182,14797997359,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 88526750, 160188558, 160188558, 160188558, 160188558, 88526750, 88526750, 88526750, 88526750, 64140145, 105129431, 108465732, 155082678, 170330797],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 5486199, 4494922, 2400310, 2400310, 2400310, 2400310, 4494922, 4494922, 4494922, 4494922, 6279844, 3751520, 3635566, 2485302, 2231483]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101120587, 117270690, 117270690, 91873554, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70133112, 103936882, 103936882, 156245066, 169722927],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3911970, 3343743, 3343743, 4325953, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5722277, 3792967, 3792967, 2465953, 2241602]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 117270690, 117270690, 80216818, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66412004, 103936882, 103936882, 155523325, 169722927],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3343743, 3343743, 4976784, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6056835, 3792967, 3792967, 2477967, 2241602]⟩,
⟨48940,95470820578,14343994459,0,0,0,0,[101889930, 101889930, 101889930, 101889930, 101889930, 101889930, 101889930, 79998532, 113917088, 113917088, 78148031, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65751598, 106964169, 103936882, 155395233, 169722927],[3879461, 3879461, 3879461, 3879461, 3879461, 3879461, 3879461, 4991878, 3446103, 3446103, 5119830, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6116753, 3687753, 3792967, 2480099, 2241602]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 117270690, 117270690, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 103936882, 103936882, 155768210, 169722927],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3343743, 3343743, 4739840, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5942283, 3792967, 3792967, 2473891, 2241602]⟩,
⟨50132,94031209662,14329620120,0,0,0,0,[109194658, 109194658, 109194658, 109194658, 109194658, 109194658, 109194658, 85128293, 121221816, 121221816, 81481450, 91963606, 172742449, 172742449, 172742449, 172742449, 91963606, 91963606, 91963606, 91963606, 66815704, 104212278, 108552207, 155601626, 170760304],[3610232, 3610232, 3610232, 3610232, 3610232, 3610232, 3610232, 4682984, 3233163, 3233163, 4899788, 4321407, 2201793, 2201793, 2201793, 2201793, 4321407, 4321407, 4321407, 4321407, 6020208, 3783396, 3632561, 2476664, 2225723]⟩,
⟨57995,114648608022,19327585096,0,0,0,0,[110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 86362010, 122978615, 122978615, 82283143, 84883409, 159443160, 159443160, 159443160, 159443160, 84883409, 84883409, 84883409, 84883409, 67071624, 109325215, 106231105, 155651264, 170801387],[3549174, 3549174, 3549174, 3549174, 3549174, 3549174, 3549174, 4609640, 3183995, 3183995, 4852127, 4697542, 2412718, 2412718, 2412718, 2412718, 4697542, 4697542, 4697542, 4697542, 5996988, 3605695, 3713231, 2475837, 2225227]⟩]
private theorem success : checkAll pk2_29_28_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_12_0 lg mn ≤ 101707517779812098 := by decide +kernel
theorem cert : Cert pk2_29_28_12_0 ![5000000000000,1490000000000,0,0] 101707517779812098 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_12_0 101707517779812098 ≤ 104154368866084353 := by decide +kernel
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
  | none => ![1037840568180,114649388025,19328672365,525282382]
  | some i => match i.val with
    | 1 => ![440467756695,127591090553,17386470705,407634555]
    | 3 => ![440467756695,127591090553,17386470705,407634555]
    | 4 => ![440467756695,127591090553,17386470705,407634555]
    | 5 => ![972853704091,93887919877,17356463742,592898510]
    | 7 => ![1048677038011,95642957321,18794415383,542910606]
    | 9 => ![917749098151,93887919877,17380705983,597781271]
    | 10 => ![1064830779651,95503830109,19755624678,510439838]
    | 12 => ![849604568180,94511784185,21196596169,648055243]
    | 13 => ![1234424541151,93887919877,17356463742,592898510]
    | 15 => ![995484965691,93887919877,17356463742,592898510]
    | 16 => ![953078828171,93887919877,17356463742,592898510]
    | 17 => ![1076556593791,93887919877,17356463742,592898510]
    | 18 => ![1025091768180,93887919877,21229390873,532288903]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127590310550,17385394993,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463911, 112196064, 154348225, 169722927],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,127590310550,17385394993,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,127590310550,17385394993,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833847, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208656, 7499152, 5208821, 5208821, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 105740591, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70117104, 115463910, 112196064, 155454965, 169722927],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3378435, 3378435, 3730279, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5723551, 3394310, 3505918, 2479105, 2241602]⟩,
⟨49888,95642177318,13976764887,0,0,0,0,[112109950, 112109950, 112109950, 112109950, 112109950, 112109950, 112109950, 87175563, 124137107, 124137107, 109439650, 89345636, 167824911, 167824911, 167824911, 167824911, 89345636, 89345636, 89345636, 89345636, 71297932, 117209397, 113892150, 155683997, 170828478],[3508911, 3508911, 3508911, 3508911, 3508911, 3508911, 3508911, 4563138, 3151572, 3151572, 3601717, 4453579, 2273196, 2273196, 2273196, 2273196, 4453579, 4453579, 4453579, 4453579, 5629591, 3345459, 3446970, 2475293, 2224900]⟩,
⟨53272,93887139874,17379673281,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 103052297, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69258936, 115463911, 112196064, 155288516, 169722927],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 3830346, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5798535, 3394310, 3505918, 2481876, 2241602]⟩,
⟨58946,95503050106,19754578322,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 110227711, 92706294, 174137497, 174137497, 174137497, 174137497, 92706294, 92706294, 92706294, 92706294, 71549499, 117071027, 114993875, 155732791, 170868862],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 3574328, 4283911, 2184951, 2184951, 2184951, 2184951, 4283911, 4283911, 4283911, 4283911, 5609574, 3349331, 3408679, 2474480, 2224412]⟩,
⟨51784,94511004182,14797997359,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 99727843, 91308796, 184055884, 184055884, 184055884, 184055884, 91308796, 91308796, 91308796, 91308796, 68197691, 116084380, 116724914, 155082678, 170330797],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 3970820, 4354466, 2065207, 2065207, 2065207, 2065207, 4354466, 4354466, 4354466, 4354466, 5894821, 3376945, 3359018, 2485302, 2231483]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101120587, 117270690, 117270690, 118501399, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 74190658, 115463911, 112196064, 156245066, 169722927],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3911970, 3343743, 3343743, 3309299, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5399414, 3394310, 3505918, 2465953, 2241602]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 117270690, 117270690, 106844663, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70469550, 115463910, 112196064, 155523325, 169722927],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3343743, 3343743, 3691907, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5695507, 3394310, 3505918, 2477967, 2241602]⟩,
⟨48940,93887139874,14673417492,0,0,0,0,[101889930, 101889930, 101889930, 101889930, 101889930, 101889930, 101889930, 79998532, 113917088, 113917088, 104775875, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69809144, 115463911, 112196064, 155395233, 169722927],[3879461, 3879461, 3879461, 3879461, 3879461, 3879461, 3879461, 4991878, 3446103, 3446103, 3763808, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5748615, 3394310, 3505918, 2480099, 2241602]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 117270690, 117270690, 110799770, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 71732114, 115463910, 112196064, 155768210, 169722927],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3343743, 3343743, 3554446, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5595043, 3394310, 3505918, 2473891, 2241602]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 108289041, 98104553, 184277470, 184277470, 184277470, 170456466, 98104553, 98104553, 98104553, 98104553, 70930630, 115463910, 116763587, 155612755, 170769515],[3596542, 3596542, 3596542, 3596542, 3596542, 3596542, 3596542, 4666540, 3222139, 3222139, 3641707, 4039413, 2062532, 2062532, 2062532, 2229391, 4039413, 4039413, 4039413, 4039413, 5658818, 3394310, 3357936, 2476479, 2225612]⟩,
⟨57995,114648608022,19327585096,0,0,0,0,[110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 86362010, 122978615, 122978615, 108910987, 91170171, 171252078, 171252078, 171252078, 171252078, 91170171, 91170171, 91170171, 91170171, 71129170, 117824956, 114490287, 155651264, 170801387],[3549174, 3549174, 3549174, 3549174, 3549174, 3549174, 3549174, 4609640, 3183995, 3183995, 3620091, 4361465, 2219786, 2219786, 2219786, 2219786, 4361465, 4361465, 4361465, 4361465, 5643020, 3328231, 3426182, 2475837, 2225227]⟩]
private theorem success : checkAll pk2_29_28_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_4_0 lg mn ≤ 103850156655396651 := by decide +kernel
theorem cert : Cert pk2_29_28_4_0 ![5000000000000,1490000000000,0,0] 103850156655396651 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_4_0 103850156655396651 ≤ 106297007741668906 := by decide +kernel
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
  | none => ![1496253653572,117139475511,18858678634,476503411]
  | some i => match i.val with
    | 1 => ![440467429085,121053098501,18861978427,406356277]
    | 3 => ![415725206354,121053098501,18861978427,430886211]
    | 4 => ![415725206354,121053098501,18861978427,430886211]
    | 5 => ![1429347420752,106261007803,18831971464,499045477]
    | 7 => ![1448792229852,106261007803,18831971464,492494071]
    | 9 => ![1329850979412,106261007803,18831971464,539582195]
    | 10 => ![1564293104772,106261007803,18831971464,465737887]
    | 12 => ![1379338159272,107183651210,20697527413,518876847]
    | 13 => ![1850476597532,106261007803,18831971464,465737887]
    | 15 => ![1485476988452,106261007803,18831971464,480134295]
    | 16 => ![1651501261032,108203083798,19881815164,428843267]
    | 17 => ![1604608267332,107003070172,19317300064,441237934]
    | 18 => ![1736394938941,109888119938,23367307013,406410167]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103705392, 103364560, 154422962, 169722927],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 6216917, 5101118, 3652991, 3652991, 3652991, 3652991, 5101118, 5101118, 5101118, 5101118, 6641769, 3802749, 3817151, 2496284, 2241602]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956849, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 103358206, 103364560, 154348225, 169722927],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3817419, 3817151, 2497528, 2241602]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 103358206, 103364560, 154348225, 169722927],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3817419, 3817151, 2497528, 2241602]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 103936882, 103364560, 155937980, 169722927],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3675792, 3371924, 3371924, 4459813, 4522211, 2590521, 2590521, 2590521, 2590521, 4522211, 4522211, 4522211, 4522211, 5862869, 3792967, 3817151, 2471065, 2241602]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986220, 87986220, 87986220, 68852676, 103936882, 103364560, 155996715, 169722927],[3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3625056, 3327658, 3327658, 4411920, 4522211, 2564193, 2564193, 2564193, 2564193, 4522211, 4522211, 4522211, 4522211, 5835394, 3792967, 3817151, 2470087, 2241602]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986221, 87986221, 67000355, 103936882, 103364560, 155637441, 169722927],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 4728171, 4522211, 2758534, 2758534, 2758534, 2758534, 4522211, 4522211, 4522211, 4522211, 6003454, 3792967, 3817151, 2476068, 2241602]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 103936882, 103364560, 156345597, 169722927],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3607150, 3064722, 3064722, 4136558, 4522211, 2407806, 2407806, 2407806, 2407806, 4522211, 4522211, 4522211, 4522211, 5681035, 3792967, 3817151, 2464280, 2241602]⟩,
⟨51784,107182871207,11970633882,0,0,0,0,[112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 103553878, 112196002, 112196002, 86782452, 94698049, 144693891, 144693891, 144693891, 144693891, 94698049, 94698049, 94698049, 94698049, 67771040, 105700562, 105564900, 155786922, 170913664],[3505920, 3505920, 3505920, 3505920, 3505920, 3505920, 3505920, 3809151, 3505920, 3505920, 4584645, 4183354, 2670176, 2670176, 2670176, 2670176, 4183354, 4183354, 4183354, 4183354, 5933531, 3731670, 3736385, 2473579, 2223872]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986220, 75108275, 103936882, 103364560, 157210043, 169722927],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3607150, 3064722, 3064722, 3590338, 4522211, 2315701, 2315701, 2315701, 2315701, 4522211, 4522211, 4522211, 4522211, 5330012, 3792967, 3817151, 2449890, 2241602]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109283336, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986220, 87986220, 87986220, 69423985, 103936882, 103364560, 156107525, 169722927],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3607150, 3244146, 3244146, 4321566, 4522211, 2514522, 2514522, 2514522, 2514522, 4522211, 4522211, 4522211, 4522211, 5783560, 3792967, 3817151, 2468243, 2241602]⟩,
⟨48940,108202303795,11695705689,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 107649261, 104602583, 156609018, 170889420],[2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 3155786, 2897585, 2897585, 3956785, 4331553, 2289728, 2289728, 2289728, 2289728, 4331553, 4331553, 4331553, 4331553, 5572967, 3663943, 3769831, 2459895, 2224164]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 116942536, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 105355372, 103936882, 156467373, 170262181],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3352928, 2981311, 2981311, 4053451, 4434073, 2353220, 2353220, 2353220, 2353220, 4434073, 4434073, 4434073, 4434073, 5631077, 3743667, 3792967, 2462253, 2232625]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 104301572, 173737043, 173737043, 173737043, 173737043, 104301572, 104301572, 104301572, 104301572, 73331629, 110870295, 108713225, 156865447, 171806306],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 3783769, 3780292, 2189785, 2189785, 2189785, 2189785, 3780292, 3780292, 3780292, 3780292, 5467768, 3551995, 3626965, 2455626, 2213095]⟩,
⟨57995,117138695508,18857591365,0,0,0,0,[121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 112331328, 121705977, 121705977, 92486210, 87986220, 154203866, 154203866, 154203866, 154203866, 87986220, 87986220, 87986220, 87986220, 69591816, 106375178, 103364560, 156140077, 169722927],[3219613, 3219613, 3219613, 3219613, 3219613, 3219613, 3219613, 3501217, 3219613, 3219613, 4295022, 4522211, 2499931, 2499931, 2499931, 2499931, 4522211, 4522211, 4522211, 4522211, 5768333, 3708224, 3817151, 2467701, 2241602]⟩]
private theorem success : checkAll pk2_29_28_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_8_0 lg mn ≤ 106528606388325231 := by decide +kernel
theorem cert : Cert pk2_29_28_8_0 ![5000000000000,1490000000000,0,0] 106528606388325231 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_8_0 106528606388325231 ≤ 108975457474597486 := by decide +kernel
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
  | none => ![1394321934872,103712360833,18831971464,512607715]
  | some i => match i.val with
    | 1 => ![440467429085,121053098501,18861978427,406356277]
    | 3 => ![415725206354,121929697176,18861978427,430886211]
    | 4 => ![415725206354,121929697176,18861978427,430886211]
    | 5 => ![1429347420752,104121382481,18831971464,499045439]
    | 7 => ![1448792229852,104165400827,18831971464,498110079]
    | 9 => ![1329850979412,103810050413,18831971464,539582195]
    | 10 => ![1564293104772,106261007803,18831971464,462715802]
    | 12 => ![1446249338941,104389369033,20935874771,493350843]
    | 13 => ![1850476597532,103908820083,18831971464,503562251]
    | 15 => ![1485476988452,105011343690,18831971464,480134295]
    | 16 => ![1651501261032,108029643115,19881815164,428843267]
    | 17 => ![1604608267332,107003070172,19317300064,441238596]
    | 18 => ![1736394938941,109888119938,24991984275,406410167]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 115463910, 112196064, 154422962, 169722927],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 4313204, 4729326, 2509926, 2509926, 2509926, 2509926, 4729326, 4729326, 4729326, 4729326, 6212502, 3394310, 3505918, 2496284, 2241602]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 116594897, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72607400, 115463910, 112196064, 155937980, 169722927],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3675792, 3371924, 3371924, 3362657, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5525396, 3394310, 3505918, 2471065, 2241602]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 117543516, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 72910222, 115463910, 112196064, 155996715, 169722927],[3365604, 3365604, 3365604, 3365604, 3365604, 3365604, 3365604, 3625056, 3327658, 3327658, 3336108, 4204814, 2149422, 2149422, 2149422, 2149422, 4204814, 4204814, 4204814, 4204814, 5501300, 3394310, 3505918, 2470087, 2241602]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 111740941, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71057901, 115463910, 112196064, 155637441, 169722927],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 3521736, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5648691, 3394310, 3505918, 2476068, 2241602]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 123178265, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 74708968, 115463910, 112196064, 156345597, 169722927],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3339022, 3064722, 3064722, 3178408, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5358171, 3394310, 3505918, 2464280, 2241602]⟩,
⟨51784,104388589030,12594097761,0,0,0,0,[117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 108577229, 117638579, 117638579, 117419459, 101842175, 191298138, 191298138, 191298138, 191298138, 101842175, 101842175, 101842175, 101842175, 72870620, 116137234, 114677474, 155989033, 171080942],[3333447, 3333447, 3333447, 3333447, 3333447, 3333447, 3333447, 3631691, 3333447, 3333447, 3339580, 3881479, 1977773, 1977773, 1977773, 1977773, 3881479, 3881479, 3881479, 3881479, 5504451, 3375466, 3419676, 2470215, 2221852]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240336, 127240336, 137139796, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 79165821, 115463910, 112196064, 157210043, 169722927],[3402443, 3402443, 3402443, 3402443, 3402443, 3402443, 3402443, 3703197, 3064722, 3064722, 2835993, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5049455, 3394310, 3505918, 2449890, 2241602]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 119333200, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 73481531, 115463910, 112196064, 156107525, 169722927],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3529336, 3244146, 3244146, 3286020, 4204814, 2149422, 2149422, 2149422, 2149422, 4204814, 4204814, 4204814, 4204814, 5455840, 3394310, 3505918, 2468243, 2241602]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 127432728, 98049399, 184173871, 184173871, 184173871, 184173871, 98049399, 98049399, 98049399, 98049399, 76067094, 116737993, 113434087, 156609018, 170889420],[2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 3155786, 2897585, 2897585, 3059338, 4041743, 2063783, 2063783, 2063783, 2063783, 4041743, 4041743, 4041743, 4041743, 5263715, 3358652, 3462890, 2459895, 2224164]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 120466049, 130519585, 130519585, 125145046, 96018769, 180359580, 180359580, 180359580, 180359580, 96018769, 96018769, 96018769, 96018769, 75336811, 116052902, 112768386, 156467373, 170262181],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3254315, 2981311, 2981311, 3123363, 4127547, 2109832, 2109832, 2109832, 2109832, 4127547, 4127547, 4127547, 4127547, 5314210, 3377826, 3486027, 2462253, 2232625]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 131574278, 116432497, 218704285, 218704285, 218704285, 202924354, 116432497, 116432497, 116432497, 116432497, 77389175, 121606060, 119460622, 156865447, 171806306],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 2958160, 3367202, 1707518, 1707518, 1707518, 1837411, 3367202, 3367202, 3367202, 3367202, 5172301, 3222409, 3282454, 2455626, 2213095]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 114886177, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 72061936, 115463910, 112196064, 155832182, 169722927],[3463561, 3463561, 3463561, 3463561, 3463561, 3463561, 3463561, 3792967, 3463561, 3463561, 3412422, 4204814, 2149422, 2149422, 2149422, 2149422, 4204814, 4204814, 4204814, 4204814, 5568799, 3394310, 3505918, 2472826, 2241602]⟩]
private theorem success : checkAll pk2_29_29_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_0_0 lg mn ≤ 107138380815014229 := by decide +kernel
theorem cert : Cert pk2_29_29_0_0 ![5000000000000,1490000000000,0,0] 107138380815014229 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_0_0 107138380815014229 ≤ 109513401170445120 := by decide +kernel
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
  | none => ![960284680131,102964517903,17100209986,569343367]
  | some i => match i.val with
    | 1 => ![440467756695,128832512484,17106304006,407634407]
    | 3 => ![440467756695,128832512484,17106304006,407634555]
    | 4 => ![440467756695,128832512484,17106304006,407634555]
    | 5 => ![972853704091,93887919877,17076297044,561014815]
    | 7 => ![1047917917431,96287022078,18360353607,519736875]
    | 9 => ![917749098151,95216902537,17100539285,597781271]
    | 10 => ![1064830779651,99418893596,18889187285,510436555]
    | 12 => ![849604568180,98606248186,20530231969,648055243]
    | 13 => ![1234759573871,93887919877,17076297044,503991562]
    | 15 => ![995484965691,93887919877,17076297044,548569791]
    | 16 => ![966371880351,95471600581,17076297044,565273811]
    | 17 => ![1076556593791,93887919877,17101068729,503991562]
    | 18 => ![1020028168180,94085918962,21098823601,535073523]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 103936882, 154348225, 169722927],[6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 103936882, 154348225, 169722927],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975814, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 103936882, 154348225, 169722927],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 103936882, 103936882, 155454965, 169722927],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3396724, 3396724, 5053125, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6088812, 3792967, 3792967, 2479105, 2241602]⟩,
⟨49888,96286242075,13837229456,0,0,0,0,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 82774772, 82505295, 154976162, 154976162, 154976162, 154976162, 82505295, 82505295, 82505295, 82505295, 67228564, 108522890, 105451487, 155681704, 170826580],[3511731, 3511731, 3511731, 3511731, 3511731, 3511731, 3511731, 4566016, 3153844, 3153844, 4822900, 4838920, 2487075, 2487075, 2487075, 2487075, 4838920, 4838920, 4838920, 4838920, 5982749, 3633580, 3740327, 2475331, 2224923]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 106477301, 103936882, 155288516, 169722927],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 5239006, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6170939, 3704675, 3792967, 2481876, 2241602]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 84310644, 158367291, 158367291, 158367291, 158367291, 84310644, 84310644, 84310644, 84310644, 67491953, 109131976, 106043335, 155732791, 170868862],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 4773848, 4731593, 2430627, 2430627, 2430627, 2430627, 4731593, 4731593, 4731593, 4731593, 5958852, 3612411, 3719757, 2474480, 2224412]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 88526750, 160188558, 160188558, 160188558, 160188558, 88526750, 88526750, 88526750, 88526750, 64140145, 106770044, 108010310, 155082678, 170330797],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 5486199, 4494922, 2400310, 2400310, 2400310, 2400310, 4494922, 4494922, 4494922, 4494922, 6279844, 3694500, 3651395, 2485302, 2231483]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 91889896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70138328, 103936882, 103936882, 156246078, 169722927],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3910907, 3396724, 3396724, 4325128, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5721862, 3792967, 3792967, 2465936, 2241602]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 80216818, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66412004, 103936882, 103936882, 155523325, 169722927],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3396724, 3396724, 4976784, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6056835, 3792967, 3792967, 2477967, 2241602]⟩,
⟨48940,95470820578,14343994459,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 78796525, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65958612, 106964169, 103936882, 155435386, 169722927],[3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 4928618, 3397829, 3397829, 5074990, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6097971, 3687753, 3792967, 2479431, 2241602]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 103936882, 103936882, 155768210, 169722927],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3396724, 3396724, 4739840, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5942283, 3792967, 3792967, 2473891, 2241602]⟩,
⟨50132,94085138959,14317857687,0,0,0,0,[109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 85024750, 121074371, 121074371, 81414166, 92355918, 173479360, 173479360, 173479360, 173479360, 92355918, 92355918, 92355918, 92355918, 66794225, 104315367, 108680819, 155597460, 170756856],[3615357, 3615357, 3615357, 3615357, 3615357, 3615357, 3615357, 4689140, 3237289, 3237289, 4903788, 4301600, 2192896, 2192896, 2192896, 2192896, 4301600, 4301600, 4301600, 4301600, 6022156, 3779813, 3628091, 2476733, 2225765]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274, 102660273, 102660274, 102660274, 102660274, 102660274, 102660274, 80539507, 114687431, 114687431, 78499567, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65863816, 106964169, 103936882, 155416999, 169722927],[3846910, 3846910, 3846910, 3846910, 3846910, 3846910, 3846910, 4955786, 3419330, 3419330, 5095523, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6106572, 3687753, 3792967, 2479737, 2241602]⟩]
private theorem success : checkAll pk2_29_29_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_12_0 lg mn ≤ 99290194220859187 := by decide +kernel
theorem cert : Cert pk2_29_29_12_0 ![5000000000000,1490000000000,0,0] 99290194220859187 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_12_0 99290194220859187 ≤ 101665214576290078 := by decide +kernel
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
  | none => ![1036033856612,93887919877,17076297045,526271963]
  | some i => match i.val with
    | 1 => ![440467756697,128832512484,17106304006,407634555]
    | 3 => ![440467756697,128832512484,17106304006,407634555]
    | 4 => ![440467756697,128832512484,17106304006,407634555]
    | 5 => ![972853704092,93887919877,17076297045,561014815]
    | 7 => ![1047917917432,96287022078,18360353607,519736875]
    | 9 => ![917749098152,95216902537,17100539285,597781271]
    | 10 => ![1064830779652,99418893596,18889187285,510436555]
    | 12 => ![849604568181,98606248187,20034314785,648055243]
    | 13 => ![1234759573872,93887919877,17076297045,503991562]
    | 15 => ![995484965692,93887919877,17076297045,548569791]
    | 16 => ![966371880352,95471600581,17076297045,565273811]
    | 17 => ![1076556593792,93887919877,17101068729,503991562]
    | 18 => ![1020028168181,94085918962,21098823601,535073523]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 103936882, 154348225, 169722927],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,128831732481,17105228294,135946601,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 103936882, 154348225, 169722927],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,128831732481,17105228294,135946601,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975814, 76861004, 76861004, 61237961, 74161393, 134194540, 134194540, 134194540, 134194540, 74161393, 74161393, 74161393, 74161393, 60353500, 103358206, 103936882, 154348225, 169722927],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 103936882, 103936882, 155454965, 169722927],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3396724, 3396724, 5053125, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6088812, 3792967, 3792967, 2479105, 2241602]⟩,
⟨49888,96286242075,13837229456,0,0,0,0,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 82774772, 82505295, 154976162, 154976162, 154976162, 154976162, 82505295, 82505295, 82505295, 82505295, 67228564, 108522890, 105451487, 155681704, 170826580],[3511731, 3511731, 3511731, 3511731, 3511731, 3511731, 3511731, 4566016, 3153844, 3153844, 4822900, 4838920, 2487075, 2487075, 2487075, 2487075, 4838920, 4838920, 4838920, 4838920, 5982749, 3633580, 3740327, 2475331, 2224923]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 106477301, 103936882, 155288516, 169722927],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 5239006, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6170939, 3704675, 3792967, 2481876, 2241602]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 84310644, 158367291, 158367291, 158367291, 158367291, 84310644, 84310644, 84310644, 84310644, 67491953, 109131976, 106043335, 155732791, 170868862],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 4773848, 4731593, 2430627, 2430627, 2430627, 2430627, 4731593, 4731593, 4731593, 4731593, 5958852, 3612411, 3719757, 2474480, 2224412]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 88526750, 160188558, 160188558, 160188558, 160188558, 88526750, 88526750, 88526750, 88526750, 64140145, 106770044, 107425502, 155082678, 170330797],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 5486199, 4494922, 2400310, 2400310, 2400310, 2400310, 4494922, 4494922, 4494922, 4494922, 6279844, 3694500, 3671720, 2485302, 2231483]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 91889896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70138328, 103936882, 103936882, 156246078, 169722927],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3910907, 3396724, 3396724, 4325128, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5721862, 3792967, 3792967, 2465936, 2241602]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 80216818, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66412004, 103936882, 103936882, 155523325, 169722927],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3396724, 3396724, 4976784, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6056835, 3792967, 3792967, 2477967, 2241602]⟩,
⟨48940,95470820578,14343994459,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 78796525, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65958612, 106964169, 103936882, 155435386, 169722927],[3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 4928618, 3397829, 3397829, 5074990, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6097971, 3687753, 3792967, 2479431, 2241602]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 103936882, 103936882, 155768210, 169722927],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3396724, 3396724, 4739840, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5942283, 3792967, 3792967, 2473891, 2241602]⟩,
⟨50132,94085138959,14317857687,0,0,0,0,[109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 85024750, 121074371, 121074371, 81414166, 92355918, 173479360, 173479360, 173479360, 173479360, 92355918, 92355918, 92355918, 92355918, 66794225, 104315367, 108680819, 155597460, 170756856],[3615357, 3615357, 3615357, 3615357, 3615357, 3615357, 3615357, 4689140, 3237289, 3237289, 4903788, 4301600, 2192896, 2192896, 2192896, 2192896, 4301600, 4301600, 4301600, 4301600, 6022156, 3779813, 3628091, 2476733, 2225765]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 82195011, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67043490, 103936882, 103936882, 155645807, 169722927],[3555887, 3555887, 3555887, 3555887, 3555887, 3555887, 3555887, 4617703, 3396724, 3396724, 4857367, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5999541, 3792967, 3792967, 2475928, 2241602]⟩]
private theorem success : checkAll pk2_29_29_13_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_13_0 lg mn ≤ 98404102217956542 := by decide +kernel
theorem cert : Cert pk2_29_29_13_0 ![5000000000000,1490000000000,0,0] 98404102217956542 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_13_0 98404102217956542 ≤ 100750521564370963 := by decide +kernel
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
  | none => ![1394321950849,103712360833,18831971489,512607715]
  | some i => match i.val with
    | 1 => ![440467445062,121053098501,18861978427,406356277]
    | 3 => ![415725217396,121053098501,18861978427,430886211]
    | 4 => ![415725217396,121053098501,18861978427,430886211]
    | 5 => ![1429347436729,104121382481,18831971489,499046230]
    | 7 => ![1448792245829,104165400827,18831971489,498110079]
    | 9 => ![1329850995389,103810050413,18831971489,539582195]
    | 10 => ![1564293120749,106261007803,18831971489,462715802]
    | 12 => ![1446249349983,104389369033,20935858637,493350843]
    | 13 => ![1850476613509,103908820083,18831971489,503562251]
    | 15 => ![1485477004429,105011343690,18831971489,480134295]
    | 16 => ![1651501277009,108029643115,19881815189,428843267]
    | 17 => ![1604608283309,107003070172,19317300089,441238595]
    | 18 => ![1736394949983,109888119938,24991968141,406410167]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 115463911, 112196064, 148117535, 162860960],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 4313204, 4729326, 2509926, 2509926, 2509926, 2509926, 4729326, 4729326, 4729326, 4729326, 6212502, 3394310, 3505918, 2601243, 2355825]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 148042798, 162860960],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 148042798, 162860960],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 116594897, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72607400, 115463911, 112196064, 149632553, 162860960],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3675792, 3371924, 3371924, 3362657, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5525396, 3394310, 3505918, 2576024, 2355825]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 117543516, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72910222, 115463911, 112196064, 149691288, 162860960],[3365604, 3365604, 3365604, 3365604, 3365604, 3365604, 3365604, 3625056, 3327658, 3327658, 3336108, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5501300, 3394310, 3505918, 2575047, 2355825]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 111740941, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 71057901, 115463911, 112196064, 149332014, 162860960],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 3521736, 4204814, 2149422, 2149422, 2149422, 2149422, 4204814, 4204814, 4204814, 4204814, 5648691, 3394310, 3505918, 2581027, 2355825]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 123178265, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 74708968, 115463911, 112196064, 150040170, 162860960],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3339022, 3064722, 3064722, 3178408, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5358171, 3394310, 3505918, 2569239, 2355825]⟩,
⟨51784,104388589030,12594097761,0,0,0,0,[117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 108577229, 117638579, 117638579, 117419459, 101842175, 191298138, 191298138, 191298138, 191298138, 101842175, 101842175, 101842175, 101842175, 72870620, 116137234, 114677474, 149683606, 164218975],[3333447, 3333447, 3333447, 3333447, 3333447, 3333447, 3333447, 3631691, 3333447, 3333447, 3339580, 3881479, 1977773, 1977773, 1977773, 1977773, 3881479, 3881479, 3881479, 3881479, 5504451, 3375466, 3419676, 2575175, 2333220]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240336, 127240336, 137139796, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 79165821, 115463911, 112196064, 150904616, 162860960],[3402443, 3402443, 3402443, 3402443, 3402443, 3402443, 3402443, 3703197, 3064722, 3064722, 2835993, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5049455, 3394310, 3505918, 2554850, 2355825]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 119333200, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73481531, 115463910, 112196064, 149802098, 162860960],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3529336, 3244146, 3244146, 3286020, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5455840, 3394310, 3505918, 2573202, 2355825]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 127432728, 98049399, 184173871, 184173871, 184173871, 184173871, 98049399, 98049399, 98049399, 98049399, 76067094, 116737993, 113434087, 150303591, 164027453],[2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 3155786, 2897585, 2897585, 3059338, 4041743, 2063783, 2063783, 2063783, 2063783, 4041743, 4041743, 4041743, 4041743, 5263715, 3358652, 3462890, 2564854, 2336408]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519584, 130519584, 130519584, 130519584, 130519585, 120466049, 130519585, 130519585, 125145046, 96018769, 180359580, 180359580, 180359580, 180359580, 96018769, 96018769, 96018769, 96018769, 75336811, 116052902, 112768386, 150161946, 163400214],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3254315, 2981311, 2981311, 3123363, 4127547, 2109832, 2109832, 2109832, 2109832, 4127547, 4127547, 4127547, 4127547, 5314210, 3377826, 3486027, 2567212, 2346849]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 131574278, 116432497, 218704285, 218704285, 202924354, 202924354, 116432497, 116432497, 116432497, 116432497, 77389175, 121606060, 119460622, 150560020, 164944339],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 2958160, 3367202, 1707518, 1707518, 1837411, 1837411, 3367202, 3367202, 3367202, 3367202, 5172301, 3222409, 3282454, 2560586, 2321146]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 114886177, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72061936, 115463910, 112196064, 149526755, 162860960],[3463561, 3463561, 3463561, 3463561, 3463561, 3463561, 3463561, 3792967, 3463561, 3463561, 3412422, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5568799, 3394310, 3505918, 2577786, 2355825]⟩]
private theorem success : checkAll pk2_29_29_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_16_0 lg mn ≤ 105041810250928090 := by decide +kernel
theorem cert : Cert pk2_29_29_16_0 ![5000000000000,1490000000000,0,0] 105041810250928090 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_16_0 105041810250928090 ≤ 107416830606358981 := by decide +kernel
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
  | none => ![1281212322309,106261007803,18831971490,559932343]
  | some i => match i.val with
    | 1 => ![440467445062,121053098501,18861978427,406356277]
    | 3 => ![415725217396,121053098501,18861978427,430886211]
    | 4 => ![415725217396,121053098501,18861978427,430886211]
    | 5 => ![1429347436729,106261007803,18831971490,499045439]
    | 7 => ![1448792245829,106261007803,18831971490,492494071]
    | 9 => ![1329850995389,106261007803,18831971490,539582195]
    | 10 => ![1564293120749,106261007803,18831971490,462715802]
    | 12 => ![1392663749983,106627161467,21518187021,513301539]
    | 13 => ![1850476613509,106261007803,18831971490,462715802]
    | 15 => ![1485477004429,106261007803,18831971490,480134295]
    | 16 => ![1651501277009,108129177053,19881815190,428843267]
    | 17 => ![1604608283309,107003070172,19317300090,441238596]
    | 18 => ![1736394949983,109888119938,24991968141,406410167]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 115463910, 112196064, 148117535, 162860960],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 4313204, 4729326, 2509926, 2509926, 2509926, 2509926, 4729326, 4729326, 4729326, 4729326, 6212502, 3394310, 3505918, 2601243, 2355825]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 148042798, 162860960],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 148042798, 162860960],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 116594897, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72607400, 115463910, 112196064, 149632553, 162860960],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3675792, 3371924, 3371924, 3362657, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5525396, 3394310, 3505918, 2576024, 2355825]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 117543516, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72910222, 115463911, 112196064, 149691288, 162860960],[3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3625056, 3327658, 3327658, 3336108, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5501300, 3394310, 3505918, 2575047, 2355825]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 111740941, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 71057901, 115463911, 112196064, 149332014, 162860960],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 3521736, 4204814, 2149422, 2149422, 2149422, 2149422, 4204814, 4204814, 4204814, 4204814, 5648691, 3394310, 3505918, 2581027, 2355825]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109870896, 127240336, 127240336, 123178265, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 74708968, 115463910, 112196064, 150040170, 162860960],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3586729, 3064722, 3064722, 3178408, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5358171, 3394310, 3505918, 2569239, 2355825]⟩,
⟨51784,106626381464,12094798598,0,0,0,0,[113279908, 113279908, 113279908, 113279908, 113279908, 113279908, 113279908, 104554293, 113279908, 113279908, 114805277, 103936882, 191416834, 191416834, 191416834, 191416834, 103936882, 103936882, 103936882, 103936882, 72036111, 115828072, 115364182, 149521746, 164085011],[3468249, 3468249, 3468249, 3468249, 3468249, 3468249, 3468249, 3771509, 3468249, 3468249, 3415234, 3792967, 1976340, 1976340, 1976340, 1976340, 3792967, 3792967, 3792967, 3792967, 5570854, 3384118, 3397101, 2577869, 2335450]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109870896, 127240336, 127240336, 137139796, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 79165821, 115463910, 112196064, 150904616, 162860960],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3586729, 3064722, 3064722, 2835993, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5049455, 3394310, 3505918, 2554850, 2355825]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109870896, 120829392, 120829392, 119333200, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73481531, 115463910, 112196064, 149802098, 162860960],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3586729, 3244146, 3244146, 3286020, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5455840, 3394310, 3505918, 2573202, 2355825]⟩,
⟨48940,108128397050,11711079106,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 127432728, 98049399, 184173871, 184173871, 184173871, 184173871, 98049399, 98049399, 98049399, 98049399, 76067094, 116737993, 113434087, 150303591, 164027453],[2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 3155786, 2897585, 2897585, 3059338, 4041743, 2063783, 2063783, 2063783, 2063783, 4041743, 4041743, 4041743, 4041743, 5263715, 3358652, 3462890, 2564854, 2336408]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 117211411, 130519585, 130519585, 125145046, 96018769, 180359580, 180359580, 180359580, 180359580, 96018769, 96018769, 96018769, 96018769, 75336811, 116052902, 112768386, 150161946, 163400214],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3345402, 2981311, 2981311, 3123363, 4127547, 2109832, 2109832, 2109832, 2109832, 4127547, 4127547, 4127547, 4127547, 5314210, 3377826, 3486027, 2567212, 2346849]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 131574278, 116432497, 218704285, 218704285, 218704285, 218704285, 116432497, 116432497, 116432497, 116432497, 77389175, 119071283, 119460622, 150560020, 164944339],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 2958160, 3367202, 1707518, 1707518, 1707518, 1707518, 3367202, 3367202, 3367202, 3367202, 5172301, 3293350, 3282454, 2560586, 2321146]⟩,
⟨45067,106260227800,11520359996,0,0,0,0,[104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 96187069, 104214393, 104214393, 109368091, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70300431, 115463910, 112196064, 149185096, 162860960],[3783322, 3783322, 3783322, 3783322, 3783322, 3783322, 3783322, 4120436, 3783322, 3783322, 3604205, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5708964, 3394310, 3505918, 2583473, 2355825]⟩]
private theorem success : checkAll pk2_29_29_17_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_17_0 lg mn ≤ 104755628636406243 := by decide +kernel
theorem cert : Cert pk2_29_29_17_0 ![5000000000000,1490000000000,0,0] 104755628636406243 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_17_0 104755628636406243 ≤ 107102047982820664 := by decide +kernel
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
  | none => ![1281212306332,106261007803,18831971465,559932343]
  | some i => match i.val with
    | 1 => ![440467429085,121053098501,18861978427,406356277]
    | 3 => ![415725206354,121929697177,18861978427,430886211]
    | 4 => ![415725206354,121929697177,18861978427,430886211]
    | 5 => ![1429347420752,106261007803,18831971465,499046230]
    | 7 => ![1448792229852,106261007803,18831971465,492494071]
    | 9 => ![1329850979412,106261007803,18831971465,539582195]
    | 10 => ![1564293104772,106261007803,18831971465,462715802]
    | 12 => ![1391105738941,106692225696,21602764867,513953331]
    | 13 => ![1850476597532,106261007803,18831971465,462715802]
    | 15 => ![1485476988452,106261007803,18831971465,480134295]
    | 16 => ![1651501261032,108129177053,19881815165,428843267]
    | 17 => ![1604608267332,107003070172,19317300065,441238595]
    | 18 => ![1736394938941,109888119938,24991984275,406410167]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 115463910, 112196064, 154422962, 169722927],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 4313204, 4729326, 2509926, 2509926, 2509926, 2509926, 4729326, 4729326, 4729326, 4729326, 6212502, 3394310, 3505918, 2496284, 2241602]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 116594897, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72607400, 115463910, 112196064, 155937980, 169722927],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3675792, 3371924, 3371924, 3362657, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5525396, 3394310, 3505918, 2471065, 2241602]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 117543516, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72910222, 115463911, 112196064, 155996715, 169722927],[3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3625056, 3327658, 3327658, 3336108, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5501300, 3394310, 3505918, 2470087, 2241602]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 111740941, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71057901, 115463911, 112196064, 155637441, 169722927],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 3521736, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5648691, 3394310, 3505918, 2476068, 2241602]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109870896, 127240336, 127240336, 123178265, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 74708968, 115463910, 112196064, 156345597, 169722927],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3586729, 3064722, 3064722, 3178408, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5358171, 3394310, 3505918, 2464280, 2241602]⟩,
⟨51784,106691445693,12080281383,0,0,0,0,[113153179, 113153179, 113153179, 113153179, 113153179, 113153179, 113153179, 104437326, 113153179, 113153179, 114729269, 104241062, 191290105, 191290105, 191290105, 191290105, 104241062, 104241062, 104241062, 104241062, 72011847, 115892782, 115463901, 155822467, 170943083],[3472653, 3472653, 3472653, 3472653, 3472653, 3472653, 3472653, 3775574, 3472653, 3472653, 3417876, 3782396, 1977870, 1977870, 1977870, 1977870, 3782396, 3782396, 3782396, 3782396, 5572784, 3382307, 3394310, 2472988, 2223516]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109870896, 127240336, 127240336, 137139796, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 79165821, 115463910, 112196064, 157210043, 169722927],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3586729, 3064722, 3064722, 2835993, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5049455, 3394310, 3505918, 2449890, 2241602]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109870896, 120829392, 120829392, 119333200, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73481531, 115463911, 112196064, 156107525, 169722927],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3586729, 3244146, 3244146, 3286020, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5455840, 3394310, 3505918, 2468243, 2241602]⟩,
⟨48940,108128397050,11711079106,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 127432728, 98049399, 184173871, 184173871, 184173871, 184173871, 98049399, 98049399, 98049399, 98049399, 76067094, 116737993, 113434087, 156609018, 170889420],[2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 3155786, 2897585, 2897585, 3059338, 4041743, 2063783, 2063783, 2063783, 2063783, 4041743, 4041743, 4041743, 4041743, 5263715, 3358652, 3462890, 2459895, 2224164]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 117211411, 130519585, 130519585, 125145046, 96018769, 180359580, 180359580, 180359580, 180359580, 96018769, 96018769, 96018769, 96018769, 75336811, 116052902, 112768386, 156467373, 170262181],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3345402, 2981311, 2981311, 3123363, 4127547, 2109832, 2109832, 2109832, 2109832, 4127547, 4127547, 4127547, 4127547, 5314210, 3377826, 3486027, 2462253, 2232625]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 131574278, 116432497, 218704285, 218704285, 218704285, 218704285, 116432497, 116432497, 116432497, 116432497, 77389175, 119071283, 119460622, 156865447, 171806306],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 2958160, 3367202, 1707518, 1707518, 1707518, 1707518, 3367202, 3367202, 3367202, 3367202, 5172301, 3293350, 3282454, 2455626, 2213095]⟩,
⟨45067,106260227800,11520359996,0,0,0,0,[104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 96187069, 104214393, 104214393, 109368091, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70300431, 115463910, 112196064, 155490523, 169722927],[3783322, 3783322, 3783322, 3783322, 3783322, 3783322, 3783322, 4120436, 3783322, 3783322, 3604205, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5708964, 3394310, 3505918, 2478513, 2241602]⟩]
private theorem success : checkAll pk2_29_29_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_1_0 lg mn ≤ 106852199212434350 := by decide +kernel
theorem cert : Cert pk2_29_29_1_0 ![5000000000000,1490000000000,0,0] 106852199212434350 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_1_0 106852199212434350 ≤ 109198618558848771 := by decide +kernel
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
  | none => ![960284696109,102964517903,17100209986,569343367]
  | some i => match i.val with
    | 1 => ![440467767738,128832512484,17106304006,407634407]
    | 3 => ![440467767738,128832512484,17106304006,407634555]
    | 4 => ![440467767738,128832512484,17106304006,407634555]
    | 5 => ![972853720069,93887919877,17076297070,561014815]
    | 7 => ![1047917933409,95455169542,18360353501,519736875]
    | 9 => ![917749114129,95216902537,17100539285,597781271]
    | 10 => ![1064830795629,99418893596,18889187285,510436555]
    | 12 => ![849604579223,97522802400,20530215481,648055243]
    | 13 => ![1234759589849,93887919877,17076297070,503992092]
    | 15 => ![995484981669,93887919877,17076297070,548569791]
    | 16 => ![966371896329,93898957100,17076297070,565273811]
    | 17 => ![1076556609769,93887919877,17101068729,503992092]
    | 18 => ![1025091779223,93887919877,21043096905,532288903]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 87865806, 80448155, 158106798, 158106798, 158106798, 158106798, 80448155, 80448155, 80448155, 80448155, 64411046, 115463910, 112196064, 148042798, 162860960],[6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 7499152, 5208821, 5208821, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 148042798, 162860960],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 148042798, 162860960],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 105740591, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70117104, 115463910, 112196064, 149149538, 162860960],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3396724, 3396724, 3730279, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5723551, 3394310, 3505918, 2584065, 2355825]⟩,
⟨49888,95454389539,14017448759,0,0,0,0,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 109402617, 88792057, 166785079, 166785079, 166785079, 166785079, 88792057, 88792057, 88792057, 88792057, 71286110, 117022631, 113710670, 149376277, 163964613],[3511731, 3511731, 3511731, 3511731, 3511731, 3511731, 3511731, 4566016, 3153844, 3153844, 3603005, 4481527, 2290505, 2290505, 2290505, 2290505, 4481527, 4481527, 4481527, 4481527, 5630532, 3350686, 3453277, 2580290, 2337454]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 103052297, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69258936, 115463911, 112196064, 148983089, 162860960],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 3830346, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5798535, 3394310, 3505918, 2586835, 2355825]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 110227711, 90597406, 170176208, 170176208, 170176208, 170176208, 90597406, 90597406, 90597406, 90597406, 71549499, 117631717, 114302518, 149427364, 164006895],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 3574328, 4390382, 2234056, 2234056, 2234056, 2234056, 4390382, 4390382, 4390382, 4390382, 5609574, 3333639, 3432707, 2579440, 2336750]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 99727843, 91308796, 181446440, 181446440, 181446440, 181446440, 91308796, 91308796, 91308796, 91308796, 68197691, 118875748, 116269492, 148777251, 163468830],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 3970820, 4354466, 2096711, 2096711, 2096711, 2096711, 4354466, 4354466, 4354466, 4354466, 5894821, 3298823, 3371764, 2590262, 2345707]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 115377671, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 74195874, 115463911, 112196064, 149940651, 162860960],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3910907, 3396724, 3396724, 3396724, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5398999, 3394310, 3505918, 2570896, 2355825]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 106844663, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70469550, 115463911, 112196064, 149217898, 162860960],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3396724, 3396724, 3691907, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5695507, 3394310, 3505918, 2582927, 2355825]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 105424369, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70016158, 115463911, 112196064, 149129959, 162860960],[3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 4928618, 3397829, 3397829, 3741269, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5731584, 3394310, 3505918, 2584391, 2355825]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 110799770, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 71732114, 115463910, 112196064, 149462783, 162860960],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3396724, 3396724, 3554446, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5595043, 3394310, 3505918, 2578850, 2355825]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 108289041, 98442282, 184911853, 184911853, 184911853, 184911853, 98442282, 98442282, 98442282, 98442282, 70930630, 115463911, 116874305, 149307328, 163907548],[3596542, 3596542, 3596542, 3596542, 3596542, 3596542, 3596542, 4666540, 3222139, 3222139, 3641707, 4025142, 2054873, 2054873, 2054873, 2054873, 4025142, 4025142, 4025142, 4025142, 5658818, 3394310, 3354837, 2581438, 2338404]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274, 102660273, 102660274, 102660274, 102660273, 102660274, 102660274, 80539507, 114687431, 114687431, 105127411, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69921362, 115463910, 112196064, 149111572, 162860960],[3846910, 3846910, 3846910, 3846910, 3846910, 3846910, 3846910, 4955786, 3419330, 3419330, 3751590, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5739127, 3394310, 3505918, 2584697, 2355825]⟩]
private theorem success : checkAll pk2_29_29_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_20_0 lg mn ≤ 99384216257730892 := by decide +kernel
theorem cert : Cert pk2_29_29_20_0 ![5000000000000,1490000000000,0,0] 99384216257730892 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_20_0 99384216257730892 ≤ 101759236613161783 := by decide +kernel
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
  | none => ![1036033872589,93887919877,17076297070,526271963]
  | some i => match i.val with
    | 1 => ![440467767739,128832512484,17106304006,407634555]
    | 3 => ![440467767739,128832512484,17106304006,407634555]
    | 4 => ![440467767739,128832512484,17106304006,407634407]
    | 5 => ![972853720069,93887919877,17076297070,561014815]
    | 7 => ![1047917933409,95455169542,18360353501,519736875]
    | 9 => ![917749114129,95216902537,17100539285,597781271]
    | 10 => ![1064830795629,99418893596,18889187285,510436555]
    | 12 => ![849604579223,97522802400,20530215481,648055243]
    | 13 => ![1234759589849,93887919877,17076297070,503992092]
    | 15 => ![995484981669,93887919877,17076297070,548569791]
    | 16 => ![966371896329,93898957100,17076297070,565273811]
    | 17 => ![1076556609769,93887919877,17101068729,503992092]
    | 18 => ![1025091779223,93887919877,21043096905,532288903]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 148042798, 162860960],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨66736,128831732481,17105228294,135946601,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 148042798, 162860960],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨66736,128831732481,17105228294,135946601,2862185,100334165,3945200,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463911, 112196064, 148042798, 162860960],[6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 7499152, 5208821, 5208821, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 105740591, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70117104, 115463910, 112196064, 149149538, 162860960],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3396724, 3396724, 3730279, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5723551, 3394310, 3505918, 2584065, 2355825]⟩,
⟨49888,95454389539,14017448759,0,0,0,0,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 109402617, 88792057, 166785079, 166785079, 166785079, 166785079, 88792057, 88792057, 88792057, 88792057, 71286110, 117022631, 113710670, 149376277, 163964613],[3511731, 3511731, 3511731, 3511731, 3511731, 3511731, 3511731, 4566016, 3153844, 3153844, 3603005, 4481527, 2290505, 2290505, 2290505, 2290505, 4481527, 4481527, 4481527, 4481527, 5630532, 3350686, 3453277, 2580290, 2337454]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 103052297, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 69258936, 115463910, 112196064, 148983089, 162860960],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 3830346, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5798535, 3394310, 3505918, 2586835, 2355825]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 110227711, 90597406, 170176208, 170176208, 170176208, 170176208, 90597406, 90597406, 90597406, 90597406, 71549499, 117631717, 114302518, 149427364, 164006895],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 3574328, 4390382, 2234056, 2234056, 2234056, 2234056, 4390382, 4390382, 4390382, 4390382, 5609574, 3333639, 3432707, 2579440, 2336750]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 99727843, 91308796, 181446440, 181446440, 181446440, 181446440, 91308796, 91308796, 91308796, 91308796, 68197691, 118875748, 116269492, 148777251, 163468830],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 3970820, 4354466, 2096711, 2096711, 2096711, 2096711, 4354466, 4354466, 4354466, 4354466, 5894821, 3298823, 3371764, 2590262, 2345707]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 118517741, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 74195874, 115463910, 112196064, 149940651, 162860960],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3910907, 3396724, 3396724, 3308842, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5398999, 3394310, 3505918, 2570896, 2355825]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 106844663, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70469550, 115463910, 112196064, 149217898, 162860960],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3396724, 3396724, 3691907, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5695507, 3394310, 3505918, 2582927, 2355825]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 105424369, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70016158, 115463910, 112196064, 149129959, 162860960],[3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 4928618, 3397829, 3397829, 3741269, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5731584, 3394310, 3505918, 2584391, 2355825]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 110799770, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 71732114, 115463910, 112196064, 149462783, 162860960],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3396724, 3396724, 3554446, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5595043, 3394310, 3505918, 2578850, 2355825]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 108289041, 98442282, 184911853, 184911853, 184911853, 184911853, 98442282, 98442282, 98442282, 98442282, 70930630, 115463910, 116874305, 149307328, 163907548],[3596542, 3596542, 3596542, 3596542, 3596542, 3596542, 3596542, 4666540, 3222139, 3222139, 3641707, 4025142, 2054873, 2054873, 2054873, 2054873, 4025142, 4025142, 4025142, 4025142, 5658818, 3394310, 3354837, 2581438, 2338404]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 108822855, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 71101036, 115463910, 112196064, 149340380, 162860960],[3555887, 3555887, 3555887, 3555887, 3555887, 3555887, 3555887, 4617703, 3396724, 3396724, 3623154, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5645259, 3394310, 3505918, 2580888, 2355825]⟩]
private theorem success : checkAll pk2_29_29_21_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_21_0 lg mn ≤ 98498124026693250 := by decide +kernel
theorem cert : Cert pk2_29_29_21_0 ![5000000000000,1490000000000,0,0] 98498124026693250 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_21_0 98498124026693250 ≤ 100844543373107671 := by decide +kernel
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
  | none => ![1394321950849,103712360833,18831971490,512607715]
  | some i => match i.val with
    | 1 => ![440467445062,121053098501,18861978427,406356277]
    | 3 => ![415725217396,121514578049,18861978427,430886211]
    | 4 => ![415725217396,121514578049,18861978427,430886211]
    | 5 => ![1429347436729,104121382481,18831971490,499045439]
    | 7 => ![1448792245829,104165400827,18831971490,498110079]
    | 9 => ![1329850995389,103810050413,18831971490,539582195]
    | 10 => ![1564293120749,106261007803,18831971490,465737887]
    | 12 => ![1440367430949,104635004241,21006992893,495332563]
    | 13 => ![1850476613509,103908820083,18831971490,503562251]
    | 15 => ![1485477004429,105011343690,18831971490,480134295]
    | 16 => ![1651501277009,108029643115,19881815190,428843267]
    | 17 => ![1604608283309,107003070172,19317300090,441238607]
    | 18 => ![1736394949983,109888119938,24991986945,406410167]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103358207, 100432974, 148117535, 162860960],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 6216917, 5101118, 3652991, 3652991, 3652991, 3652991, 5101118, 5101118, 5101118, 5101118, 6641769, 3817419, 3941025, 2601243, 2355825]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358207, 100432974, 148042798, 162860960],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956849, 105951815, 105951815, 105951815, 105951815, 76956848, 76956849, 76956849, 76956849, 60353500, 103358206, 100432974, 148042798, 162860960],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 103358207, 100432974, 149632553, 162860960],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3675792, 3371924, 3371924, 4459813, 4522211, 2590521, 2590521, 2590521, 2590521, 4522211, 4522211, 4522211, 4522211, 5862869, 3817419, 3941025, 2576024, 2355825]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986220, 87986220, 87986220, 68852676, 103358207, 100432974, 149691288, 162860960],[3365604, 3365604, 3365604, 3365604, 3365604, 3365604, 3365604, 3625056, 3327658, 3327658, 4411920, 4522211, 2564193, 2564193, 2564193, 2564193, 4522211, 4522211, 4522211, 4522211, 5835394, 3817419, 3941025, 2575047, 2355825]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986220, 87986220, 67000355, 103358206, 100432974, 149332014, 162860960],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 4728171, 4522211, 2758534, 2758534, 2758534, 2758534, 4522211, 4522211, 4522211, 4522211, 6003454, 3817419, 3941025, 2581027, 2355825]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 103358207, 100432974, 150040170, 162860960],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3339022, 3064722, 3064722, 4136558, 4522211, 2407806, 2407806, 2407806, 2407806, 4522211, 4522211, 4522211, 4522211, 5681035, 3817419, 3941025, 2569239, 2355825]⟩,
⟨51784,104634224238,12539291313,0,0,0,0,[117160142, 117160142, 117160142, 117160142, 117160142, 117160142, 117160142, 108135645, 117160142, 117160142, 89759773, 94698049, 149658031, 149658031, 149658031, 149658031, 94698049, 94698049, 94698049, 94698049, 68721472, 105713113, 102998269, 149665840, 164204270],[3346837, 3346837, 3346837, 3346837, 3346837, 3346837, 3346837, 3647038, 3346837, 3346837, 4432671, 4183354, 2575600, 2575600, 2575600, 2575600, 4183354, 4183354, 4183354, 4183354, 5847298, 3731234, 3832628, 2575470, 2333465]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986220, 75108275, 103358207, 100432974, 150904616, 162860960],[3402443, 3402443, 3402443, 3402443, 3402443, 3402443, 3402443, 3703197, 3064722, 3064722, 3590338, 4522211, 2315701, 2315701, 2315701, 2315701, 4522211, 4522211, 4522211, 4522211, 5330012, 3817419, 3941025, 2554850, 2355825]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986220, 87986220, 87986220, 69423985, 103358207, 100432974, 149802098, 162860960],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3529336, 3244146, 3244146, 4321566, 4522211, 2514522, 2514522, 2514522, 2514522, 4522211, 4522211, 4522211, 4522211, 5783560, 3817419, 3941025, 2573202, 2355825]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 104632289, 101670998, 150303591, 164027453],[2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 3155786, 2897585, 2897585, 3956785, 4331553, 2289728, 2289728, 2289728, 2289728, 4331553, 4331553, 4331553, 4331553, 5572967, 3768798, 3888712, 2564854, 2336408]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519584, 130519584, 130519584, 120466049, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 103947198, 101005296, 150161946, 163400214],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3254315, 2981311, 2981311, 4053451, 4434073, 2353220, 2353220, 2353220, 2353220, 4434073, 4434073, 4434073, 4434073, 5631077, 3792609, 3916842, 2567212, 2346849]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 110145735, 173737043, 173737043, 173737043, 173737043, 110145735, 110145735, 110145735, 110145735, 73331629, 110834353, 107697532, 150560020, 164944339],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 3783769, 3577177, 2189785, 2189785, 2189785, 2189785, 3577177, 3577177, 3577177, 3577177, 5467768, 3553244, 3662265, 2560586, 2321146]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 87513441, 87986220, 145912682, 145912682, 145912682, 145912682, 87986220, 87986220, 87986220, 87986220, 68004390, 103358207, 100432974, 149526755, 162860960],[3463561, 3463561, 3463561, 3463561, 3463561, 3463561, 3463561, 3792967, 3463561, 3463561, 4546080, 4522211, 2643423, 2643423, 2643423, 2643423, 4522211, 4522211, 4522211, 4522211, 5912359, 3817419, 3941025, 2577786, 2355825]⟩]
private theorem success : checkAll pk2_29_29_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_24_0 lg mn ≤ 102784113123413478 := by decide +kernel
theorem cert : Cert pk2_29_29_24_0 ![5000000000000,1490000000000,0,0] 102784113123413478 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_24_0 102784113123413478 ≤ 105159133478844369 := by decide +kernel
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
  | none => ![1281212322309,106261007803,18831971489,559932343]
  | some i => match i.val with
    | 1 => ![440467445062,121053098501,18861978427,406356277]
    | 3 => ![415725217396,121053098501,18861978427,430886211]
    | 4 => ![415725217396,121053098501,18861978427,430886211]
    | 5 => ![1429347436729,106261007803,18831971489,499045439]
    | 7 => ![1448792245829,106261007803,18831971489,492494071]
    | 9 => ![1329850995389,106261007803,18831971489,539582195]
    | 10 => ![1564293120749,106261007803,18831971489,465737887]
    | 12 => ![1379338175249,107183651210,21745062413,518876847]
    | 13 => ![1850476613509,106261007803,18831971489,465737887]
    | 15 => ![1485477004429,106261007803,18831971489,480134295]
    | 16 => ![1651501277009,108173867262,19881815189,428843267]
    | 17 => ![1604608283309,107003070172,19317300089,441238606]
    | 18 => ![1736394949983,109888119938,24991986945,406410167]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103358206, 100432974, 148117535, 162860960],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 6216917, 5101118, 3652991, 3652991, 3652991, 3652991, 5101118, 5101118, 5101118, 5101118, 6641769, 3817419, 3941025, 2601243, 2355825]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 103358207, 100432974, 149632553, 162860960],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3675792, 3371924, 3371924, 4459813, 4522211, 2590521, 2590521, 2590521, 2590521, 4522211, 4522211, 4522211, 4522211, 5862869, 3817419, 3941025, 2576024, 2355825]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 90170781, 87986221, 150343311, 150343311, 150343311, 150343311, 87986221, 87986221, 87986221, 87986221, 68852676, 103358207, 100432974, 149691288, 162860960],[3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3625056, 3327658, 3327658, 4411920, 4522211, 2564193, 2564193, 2564193, 2564193, 4522211, 4522211, 4522211, 4522211, 5835394, 3817419, 3941025, 2575047, 2355825]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986220, 87986220, 67000355, 103358207, 100432974, 149332014, 162860960],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 4728171, 4522211, 2758534, 2758534, 2758534, 2758534, 4522211, 4522211, 4522211, 4522211, 6003454, 3817419, 3941025, 2581027, 2355825]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 103358207, 100432974, 150040170, 162860960],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3607150, 3064722, 3064722, 4136558, 4522211, 2407806, 2407806, 2407806, 2407806, 4522211, 4522211, 4522211, 4522211, 5681035, 3817419, 3941025, 2569239, 2355825]⟩,
⟨51784,107182871207,11970633882,0,0,0,0,[112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 103553878, 112196002, 112196002, 86782452, 94698049, 144693891, 144693891, 144693891, 144693891, 94698049, 94698049, 94698049, 94698049, 67771040, 105713113, 103868634, 149481495, 164051697],[3505920, 3505920, 3505920, 3505920, 3505920, 3505920, 3505920, 3809151, 3505920, 3505920, 4584645, 4183354, 2670176, 2670176, 2670176, 2670176, 4183354, 4183354, 4183354, 4183354, 5933531, 3731234, 3795851, 2578539, 2336005]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240337, 127240337, 109283336, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986220, 75108275, 103358207, 100432974, 150904616, 162860960],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3607150, 3064722, 3064722, 3590338, 4522211, 2315701, 2315701, 2315701, 2315701, 4522211, 4522211, 4522211, 4522211, 5330012, 3817419, 3941025, 2554850, 2355825]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109283336, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986220, 87986220, 87986220, 69423985, 103358207, 100432974, 149802098, 162860960],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3607150, 3244146, 3244146, 4321566, 4522211, 2514522, 2514522, 2514522, 2514522, 4522211, 4522211, 4522211, 4522211, 5783560, 3817419, 3941025, 2573202, 2355825]⟩,
⟨48940,108173087259,11701783050,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 104632289, 101670998, 150303591, 164027453],[2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 3155786, 2897585, 2897585, 3956785, 4331553, 2289728, 2289728, 2289728, 2289728, 4331553, 4331553, 4331553, 4331553, 5572967, 3768798, 3888712, 2564854, 2336408]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519584, 130519585, 116942536, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 103947198, 101005296, 150161946, 163400214],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3352928, 2981311, 2981311, 4053451, 4434073, 2353220, 2353220, 2353220, 2353220, 4434073, 4434073, 4434073, 4434073, 5631077, 3792609, 3916842, 2567212, 2346849]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 104301572, 173737043, 173737043, 173737043, 173737043, 104301572, 104301572, 104301572, 104301572, 73331629, 110834353, 107697532, 150560020, 164944339],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 3783769, 3780292, 2189785, 2189785, 2189785, 2189785, 3780292, 3780292, 3780292, 3780292, 5467768, 3553244, 3662265, 2560586, 2321146]⟩,
⟨45067,106260227800,11520359996,0,0,0,0,[104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 96187069, 104214393, 104214393, 81995356, 87986220, 136712282, 136712282, 136712282, 136712282, 87986220, 87986220, 87986220, 87986220, 66242885, 103358207, 100432974, 149185096, 162860960],[3783322, 3783322, 3783322, 3783322, 3783322, 3783322, 3783322, 4120436, 3783322, 3783322, 4869236, 4522211, 2845377, 2845377, 2845377, 2845377, 4522211, 4522211, 4522211, 4522211, 6072179, 3817419, 3941025, 2583473, 2355825]⟩]
private theorem success : checkAll pk2_29_29_25_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_25_0 lg mn ≤ 102469796671987664 := by decide +kernel
theorem cert : Cert pk2_29_29_25_0 ![5000000000000,1490000000000,0,0] 102469796671987664 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_25_0 102469796671987664 ≤ 104816216018402085 := by decide +kernel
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
  | none => ![960284696109,102964517903,17100209986,569343367]
  | some i => match i.val with
    | 1 => ![440467767739,128832512484,17106304006,407634555]
    | 3 => ![440467767739,128832512484,17106304006,407634555]
    | 4 => ![440467767739,128832512484,17106304006,407634555]
    | 5 => ![972853720069,93887919877,17076297070,561014815]
    | 7 => ![1047917933409,94394050398,18360353501,519736875]
    | 9 => ![917749114129,95216902537,17100539285,597781271]
    | 10 => ![1064830795629,99418893596,18889187285,510436555]
    | 12 => ![849604579223,98606248186,20047262297,648055243]
    | 13 => ![1234759589849,93887919877,17076297070,503991845]
    | 15 => ![995484981669,93887919877,17076297070,548569791]
    | 16 => ![966371896329,93898957100,17076297070,565273811]
    | 17 => ![1076556609769,93887919877,17101068729,503991845]
    | 18 => ![1020028179223,94085918962,21098807737,535073523]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 100432974, 148042798, 162860960],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,128831732481,17105228294,135946601,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,128831732481,17105228294,135946601,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 100432974, 148042798, 162860960],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 103358207, 100432974, 149149538, 162860960],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3396724, 3396724, 5053125, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6088812, 3817419, 3941025, 2584065, 2355825]⟩,
⟨49888,94393270395,14247338246,0,0,0,0,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 82774772, 82505295, 154976162, 154976162, 154976162, 154976162, 82505295, 82505295, 82505295, 82505295, 67228564, 104916927, 101947580, 149376277, 163964613],[3511731, 3511731, 3511731, 3511731, 3511731, 3511731, 3511731, 4566016, 3153844, 3153844, 4822900, 4838920, 2487075, 2487075, 2487075, 2487075, 4838920, 4838920, 4838920, 4838920, 5982749, 3758906, 3877025, 2580290, 2337454]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 103358207, 100432974, 148983089, 162860960],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 5239006, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6170939, 3817419, 3941025, 2586835, 2355825]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 84310644, 158367291, 158367291, 158367291, 158367291, 84310644, 84310644, 84310644, 84310644, 67491953, 105526013, 102539428, 149427364, 164006895],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 4773848, 4731593, 2430627, 2430627, 2430627, 2430627, 4731593, 4731593, 4731593, 4731593, 5958852, 3737737, 3852017, 2579440, 2336750]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 88526750, 160188558, 160188558, 160188558, 160188558, 88526750, 88526750, 88526750, 88526750, 64140145, 106770044, 103936882, 148777251, 163468830],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 5486199, 4494922, 2400310, 2400310, 2400310, 2400310, 4494922, 4494922, 4494922, 4494922, 6279844, 3694500, 3792967, 2590262, 2345707]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 91889896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70138328, 103358207, 100432974, 149940651, 162860960],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3910907, 3396724, 3396724, 4325128, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5721862, 3817419, 3941025, 2570896, 2355825]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 80216818, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66412004, 103358207, 100432974, 149217898, 162860960],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3396724, 3396724, 4976784, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6056835, 3817419, 3941025, 2582927, 2355825]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 78796525, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65958612, 103358207, 100432974, 149129959, 162860960],[3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 4928618, 3397829, 3397829, 5074990, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6097971, 3817419, 3941025, 2584391, 2355825]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 103358207, 100432974, 149462783, 162860960],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3396724, 3396724, 4739840, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5942283, 3817419, 3941025, 2578850, 2355825]⟩,
⟨50132,94085138959,14317857687,0,0,0,0,[109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 85024750, 121074371, 121074371, 81414166, 92355918, 173479360, 173479360, 173479360, 173479360, 92355918, 92355918, 92355918, 92355918, 66794225, 104327918, 105176912, 149292033, 163894889],[3615357, 3615357, 3615357, 3615357, 3615357, 3615357, 3615357, 4689140, 3237289, 3237289, 4903788, 4301600, 2192896, 2192896, 2192896, 2192896, 4301600, 4301600, 4301600, 4301600, 6022156, 3779377, 3749870, 2581693, 2338615]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274, 102660274, 102660273, 102660274, 102660274, 102660274, 102660274, 80539507, 114687431, 114687431, 78499567, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 65863816, 103358206, 100432974, 149111572, 162860960],[3846910, 3846910, 3846910, 3846910, 3846910, 3846910, 3846910, 4955786, 3419330, 3419330, 5095523, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6106572, 3817419, 3941025, 2584697, 2355825]⟩]
private theorem success : checkAll pk2_29_29_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_28_0 lg mn ≤ 97202621567482662 := by decide +kernel
theorem cert : Cert pk2_29_29_28_0 ![5000000000000,1490000000000,0,0] 97202621567482662 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_28_0 97202621567482662 ≤ 99577641922913553 := by decide +kernel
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
  | none => ![1036033872588,93887919877,17076297070,526271963]
  | some i => match i.val with
    | 1 => ![440467767737,128832512484,17106304006,407634407]
    | 3 => ![440467767737,128832512484,17106304006,407634555]
    | 4 => ![440467767737,128832512484,17106304006,407634555]
    | 5 => ![972853720068,93887919877,17076297070,561014815]
    | 7 => ![1047917933408,94394050398,18360353501,519736875]
    | 9 => ![917749114128,95216902537,17100539285,597781271]
    | 10 => ![1064830795628,99418893596,18889187285,510436555]
    | 12 => ![849604579222,98606248186,20530215257,648055243]
    | 13 => ![1234759589848,93887919877,17076297070,503991845]
    | 15 => ![995484981668,93887919877,17076297070,548569791]
    | 16 => ![966371896328,93898957100,17076297070,565273811]
    | 17 => ![1076556609768,93887919877,17101068729,503991845]
    | 18 => ![1020028179222,94085918962,21098807737,535073523]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 61237961, 74161393, 134194540, 134194540, 134194540, 134194540, 74161393, 74161393, 74161393, 74161393, 60353500, 103358207, 100432974, 148042798, 162860960],[6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 100432974, 148042798, 162860960],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 103358207, 100432974, 149149538, 162860960],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3396724, 3396724, 5053125, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6088812, 3817419, 3941025, 2584065, 2355825]⟩,
⟨49888,94393270395,14247338246,0,0,0,0,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 82774772, 82505295, 154976162, 154976162, 154976162, 154976162, 82505295, 82505295, 82505295, 82505295, 67228564, 104916927, 101947580, 149376277, 163964613],[3511731, 3511731, 3511731, 3511731, 3511731, 3511731, 3511731, 4566016, 3153844, 3153844, 4822900, 4838920, 2487075, 2487075, 2487075, 2487075, 4838920, 4838920, 4838920, 4838920, 5982749, 3758906, 3877025, 2580290, 2337454]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 103358207, 100432974, 148983089, 162860960],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 5239006, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6170939, 3817419, 3941025, 2586835, 2355825]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 84310644, 158367291, 158367291, 158367291, 158367291, 84310644, 84310644, 84310644, 84310644, 67491953, 105526013, 102539428, 149427364, 164006895],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 4773848, 4731593, 2430627, 2430627, 2430627, 2430627, 4731593, 4731593, 4731593, 4731593, 5958852, 3737737, 3852017, 2579440, 2336750]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 88526750, 160188558, 160188558, 160188558, 160188558, 88526750, 88526750, 88526750, 88526750, 64140145, 106770044, 104506402, 148777251, 163468830],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 5486199, 4494922, 2400310, 2400310, 2400310, 2400310, 4494922, 4494922, 4494922, 4494922, 6279844, 3694500, 3773174, 2590262, 2345707]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 101145736, 115377671, 115377671, 91889896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70138328, 103358207, 100432974, 149940651, 162860960],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3910907, 3396724, 3396724, 4325128, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5721862, 3817419, 3941025, 2570896, 2355825]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 80216818, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66412004, 103358207, 100432974, 149217898, 162860960],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3396724, 3396724, 4976784, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6056835, 3817419, 3941025, 2582927, 2355825]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 78796525, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65958612, 103358207, 100432974, 149129959, 162860960],[3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 4928618, 3397829, 3397829, 5074990, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6097971, 3817419, 3941025, 2584391, 2355825]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 103358207, 100432974, 149462783, 162860960],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3396724, 3396724, 4739840, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5942283, 3817419, 3941025, 2578850, 2355825]⟩,
⟨50132,94085138959,14317857687,0,0,0,0,[109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 85024750, 121074371, 121074371, 81414166, 92355918, 173479360, 173479360, 173479360, 173479360, 92355918, 92355918, 92355918, 92355918, 66794225, 104327918, 105176912, 149292033, 163894889],[3615357, 3615357, 3615357, 3615357, 3615357, 3615357, 3615357, 4689140, 3237289, 3237289, 4903788, 4301600, 2192896, 2192896, 2192896, 2192896, 4301600, 4301600, 4301600, 4301600, 6022156, 3779377, 3749870, 2581693, 2338615]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 82195011, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67043490, 103358207, 100432974, 149340380, 162860960],[3555887, 3555887, 3555887, 3555887, 3555887, 3555887, 3555887, 4617703, 3396724, 3396724, 4857367, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5999541, 3817419, 3941025, 2580888, 2355825]⟩]
private theorem success : checkAll pk2_29_29_29_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_29_0 lg mn ≤ 96316528998896705 := by decide +kernel
theorem cert : Cert pk2_29_29_29_0 ![5000000000000,1490000000000,0,0] 96316528998896705 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_29_0 96316528998896705 ≤ 98662948345311126 := by decide +kernel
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
  | none => ![960284680132,102964517903,17100209986,569343367]
  | some i => match i.val with
    | 1 => ![440467756697,128832512484,17106304006,407634555]
    | 3 => ![440467756697,128832512484,17106304006,407634555]
    | 4 => ![440467756697,128832512484,17106304006,407634555]
    | 5 => ![972853704092,93887919877,17076297045,561014815]
    | 7 => ![1047917917432,95455169542,18360353501,519736875]
    | 9 => ![917749098152,95216902537,17100539285,597781271]
    | 10 => ![1064830779652,99418893596,18889187285,510436555]
    | 12 => ![849604568181,97522802400,20530231615,648055243]
    | 13 => ![1234759573872,93887919877,17076297045,503992092]
    | 15 => ![995484965692,93887919877,17076297045,548569791]
    | 16 => ![966371880352,93898957100,17076297045,565273811]
    | 17 => ![1076556593792,93887919877,17101068729,503992092]
    | 18 => ![1025091768181,93887919877,21043113039,532288903]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463911, 112196064, 154348225, 169722927],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,128831732481,17105228294,135946601,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,128831732481,17105228294,135946601,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 105740591, 84171964, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70117104, 115463911, 112196064, 155454965, 169722927],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3396724, 3396724, 3730279, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5723551, 3394310, 3505918, 2479105, 2241602]⟩,
⟨49888,95454389539,14017448759,0,0,0,0,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 109402617, 88792057, 166785079, 166785079, 166785079, 166785079, 88792057, 88792057, 88792057, 88792057, 71286110, 117022631, 113710670, 155681704, 170826580],[3511731, 3511731, 3511731, 3511731, 3511731, 3511731, 3511731, 4566016, 3153844, 3153844, 3603005, 4481527, 2290505, 2290505, 2290505, 2290505, 4481527, 4481527, 4481527, 4481527, 5630532, 3350686, 3453277, 2475331, 2224923]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 103052297, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69258936, 115463910, 112196064, 155288516, 169722927],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 3830346, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5798535, 3394310, 3505918, 2481876, 2241602]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 110227711, 90597406, 170176208, 170176208, 170176208, 170176208, 90597406, 90597406, 90597406, 90597406, 71549499, 117631717, 114302518, 155732791, 170868862],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 3574328, 4390382, 2234056, 2234056, 2234056, 2234056, 4390382, 4390382, 4390382, 4390382, 5609574, 3333639, 3432707, 2474480, 2224412]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 99727843, 91308796, 181446440, 181446440, 181446440, 181446440, 91308796, 91308796, 91308796, 91308796, 68197691, 118875748, 116269492, 155082678, 170330797],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 3970820, 4354466, 2096711, 2096711, 2096711, 2096711, 4354466, 4354466, 4354466, 4354466, 5894821, 3298823, 3371764, 2485302, 2231483]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 101145736, 115377671, 115377671, 118517741, 84171964, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 74195874, 115463911, 112196064, 156246078, 169722927],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3910907, 3396724, 3396724, 3308842, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5398999, 3394310, 3505918, 2465936, 2241602]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 106844663, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70469550, 115463911, 112196064, 155523325, 169722927],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3396724, 3396724, 3691907, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5695507, 3394310, 3505918, 2477967, 2241602]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 105424369, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70016158, 115463911, 112196064, 155435386, 169722927],[3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 4928618, 3397829, 3397829, 3741269, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5731584, 3394310, 3505918, 2479431, 2241602]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 110799770, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 71732114, 115463910, 112196064, 155768210, 169722927],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3396724, 3396724, 3554446, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5595043, 3394310, 3505918, 2473891, 2241602]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 108289041, 98442282, 184911853, 184911853, 184911853, 184911853, 98442282, 98442282, 98442282, 98442282, 70930630, 115463910, 116874305, 155612755, 170769515],[3596542, 3596542, 3596542, 3596542, 3596542, 3596542, 3596542, 4666540, 3222139, 3222139, 3641707, 4025142, 2054873, 2054873, 2054873, 2054873, 4025142, 4025142, 4025142, 4025142, 5658818, 3394310, 3354837, 2476479, 2225612]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274, 102660273, 102660274, 102660274, 102660274, 102660274, 102660274, 80539507, 114687431, 114687431, 105127411, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 69921362, 115463911, 112196064, 155416999, 169722927],[3846910, 3846910, 3846910, 3846910, 3846910, 3846910, 3846910, 4955786, 3419330, 3419330, 3751590, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5739127, 3394310, 3505918, 2479737, 2241602]⟩]
private theorem success : checkAll pk2_29_29_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_4_0 lg mn ≤ 101427098988770748 := by decide +kernel
theorem cert : Cert pk2_29_29_4_0 ![5000000000000,1490000000000,0,0] 101427098988770748 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_4_0 101427098988770748 ≤ 103802119344201639 := by decide +kernel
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
  | none => ![1036033856612,93887919877,17076297045,526271963]
  | some i => match i.val with
    | 1 => ![440467756697,128832512484,17106304006,407634555]
    | 3 => ![440467756697,128832512484,17106304006,407634555]
    | 4 => ![440467756697,128832512484,17106304006,407634555]
    | 5 => ![972853704092,93887919877,17076297045,561014815]
    | 7 => ![1058282568181,95128419281,18092905545,514037395]
    | 9 => ![917749098152,95216902537,17100539285,597781271]
    | 10 => ![1064830779652,99418893596,18889187285,510436555]
    | 12 => ![849604568181,97522802400,20530231615,648055243]
    | 13 => ![1234759573872,93887919877,17076297045,503992092]
    | 15 => ![995484965692,93887919877,17076297045,548569791]
    | 16 => ![966371880352,93898957100,17076297045,565273811]
    | 17 => ![1076556593792,93887919877,17101068729,503992092]
    | 18 => ![1025091768181,93887919877,21043113039,532288903]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463911, 112196064, 154348225, 169722927],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,128831732481,17105228294,135946601,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,128831732481,17105228294,135946601,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463911, 112196064, 154348225, 169722927],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 105740591, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70117104, 115463910, 112196064, 155454965, 169722927],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3396724, 3396724, 3730279, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5723551, 3394310, 3505918, 2479105, 2241602]⟩,
⟨49888,95127639278,14088238595,0,0,0,0,[113136829, 113136829, 113136829, 113136829, 113136829, 113136829, 113136829, 87896692, 122246649, 122246649, 109908253, 87828830, 164975776, 164975776, 164975776, 164975776, 87828830, 87828830, 87828830, 87828830, 71447521, 116697659, 113394895, 155713011, 170852492],[3473221, 3473221, 3473221, 3473221, 3473221, 3473221, 3473221, 4526731, 3204481, 3204481, 3585431, 4530157, 2320622, 2320622, 2320622, 2320622, 4530157, 4530157, 4530157, 4530157, 5617688, 3359781, 3464252, 2474810, 2224610]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 103052297, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 69258936, 115463911, 112196064, 155288516, 169722927],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 3830346, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5798535, 3394310, 3505918, 2481876, 2241602]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 110227711, 90597406, 170176208, 170176208, 170176208, 170176208, 90597406, 90597406, 90597406, 90597406, 71549499, 117631717, 114302518, 155732791, 170868862],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 3574328, 4390382, 2234056, 2234056, 2234056, 2234056, 4390382, 4390382, 4390382, 4390382, 5609574, 3333639, 3432707, 2474480, 2224412]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 99727843, 91308796, 181446440, 181446440, 181446440, 181446440, 91308796, 91308796, 91308796, 91308796, 68197691, 118875748, 116269492, 155082678, 170330797],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 3970820, 4354466, 2096711, 2096711, 2096711, 2096711, 4354466, 4354466, 4354466, 4354466, 5894821, 3298823, 3371764, 2485302, 2231483]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 101145736, 115377671, 115377671, 118517741, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 74195874, 115463910, 112196064, 156246078, 169722927],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3910907, 3396724, 3396724, 3308842, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5398999, 3394310, 3505918, 2465936, 2241602]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 106844663, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70469550, 115463911, 112196064, 155523325, 169722927],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3396724, 3396724, 3691907, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5695507, 3394310, 3505918, 2477967, 2241602]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 105424369, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70016158, 115463911, 112196064, 155435386, 169722927],[3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 4928618, 3397829, 3397829, 3741269, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5731584, 3394310, 3505918, 2479431, 2241602]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 110799770, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 71732114, 115463911, 112196064, 155768210, 169722927],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3396724, 3396724, 3554446, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5595043, 3394310, 3505918, 2473891, 2241602]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 108289041, 98442282, 184911853, 184911853, 184911853, 184911853, 98442282, 98442282, 98442282, 98442282, 70930630, 115463910, 116874305, 155612755, 170769515],[3596542, 3596542, 3596542, 3596542, 3596542, 3596542, 3596542, 4666540, 3222139, 3222139, 3641707, 4025142, 2054873, 2054873, 2054873, 2054873, 4025142, 4025142, 4025142, 4025142, 5658818, 3394310, 3354837, 2476479, 2225612]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 108822855, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 71101036, 115463910, 112196064, 155645807, 169722927],[3555887, 3555887, 3555887, 3555887, 3555887, 3555887, 3555887, 4617703, 3396724, 3396724, 3623154, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5645259, 3394310, 3505918, 2475928, 2241602]⟩]
private theorem success : checkAll pk2_29_29_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_5_0 lg mn ≤ 100541006642471273 := by decide +kernel
theorem cert : Cert pk2_29_29_5_0 ![5000000000000,1490000000000,0,0] 100541006642471273 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_5_0 100541006642471273 ≤ 102887425988885694 := by decide +kernel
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
  | none => ![1394321934872,103712360833,18831971464,512610805]
  | some i => match i.val with
    | 1 => ![440467429085,121053098501,18861978427,406356277]
    | 3 => ![415725206354,121514578049,18861978427,430886211]
    | 4 => ![415725206354,121514578049,18861978427,430886211]
    | 5 => ![1429347420752,104121382481,18831971464,499045477]
    | 7 => ![1448792229852,104165400827,18831971464,498110079]
    | 9 => ![1329850979412,103810050413,18831971464,539582195]
    | 10 => ![1564293104772,106261007803,18831971464,465737887]
    | 12 => ![1440367414972,104635004241,20697527413,495332563]
    | 13 => ![1850476597532,103908820083,18831971464,503562251]
    | 15 => ![1485476988452,105011343690,18831971464,480134295]
    | 16 => ![1651501261032,108029643115,19881815164,428843267]
    | 17 => ![1604608267332,107003070172,19317300064,441237933]
    | 18 => ![1736394938941,109888119938,24991987171,406410167]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103705392, 103364560, 154422962, 169722927],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 6216917, 5101118, 3652991, 3652991, 3652991, 3652991, 5101118, 5101118, 5101118, 5101118, 6641769, 3802749, 3817151, 2496284, 2241602]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 103364560, 154348225, 169722927],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3817419, 3817151, 2497528, 2241602]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 103364560, 154348225, 169722927],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3817419, 3817151, 2497528, 2241602]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 104718748, 103364560, 155937980, 169722927],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3675792, 3371924, 3371924, 4459813, 4522211, 2590521, 2590521, 2590521, 2590521, 4522211, 4522211, 4522211, 4522211, 5862869, 3765793, 3817151, 2471065, 2241602]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986220, 87986220, 87986220, 68852676, 104802891, 103364560, 155996715, 169722927],[3365604, 3365604, 3365604, 3365604, 3365604, 3365604, 3365604, 3625056, 3327658, 3327658, 4411920, 4522211, 2564193, 2564193, 2564193, 2564193, 4522211, 4522211, 4522211, 4522211, 5835394, 3762869, 3817151, 2470087, 2241602]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986221, 140668575, 140668575, 140668575, 140668575, 87986221, 87986221, 87986221, 87986221, 67000355, 104123620, 103364560, 155637441, 169722927],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 4728171, 4522211, 2758534, 2758534, 2758534, 2758534, 4522211, 4522211, 4522211, 4522211, 6003454, 3786477, 3817151, 2476068, 2241602]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 106375178, 103364560, 156345597, 169722927],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3339022, 3064722, 3064722, 4136558, 4522211, 2407806, 2407806, 2407806, 2407806, 4522211, 4522211, 4522211, 4522211, 5681035, 3708224, 3817151, 2464280, 2241602]⟩,
⟨51784,104634224238,12539291313,0,0,0,0,[117160142, 117160142, 117160142, 117160142, 117160142, 117160142, 117160142, 108135645, 117160142, 117160142, 89759773, 94698049, 149658031, 149658031, 149658031, 149658031, 94698049, 94698049, 94698049, 94698049, 68721472, 105700562, 105564900, 155971267, 171066237],[3346837, 3346837, 3346837, 3346837, 3346837, 3346837, 3346837, 3647038, 3346837, 3346837, 4432671, 4183354, 2575600, 2575600, 2575600, 2575600, 4183354, 4183354, 4183354, 4183354, 5847298, 3731670, 3736385, 2470511, 2222030]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986220, 75108275, 104312424, 103364560, 157210043, 169722927],[3402443, 3402443, 3402443, 3402443, 3402443, 3402443, 3402443, 3703197, 3064722, 3064722, 3590338, 4522211, 2315701, 2315701, 2315701, 2315701, 4522211, 4522211, 4522211, 4522211, 5330012, 3779915, 3817151, 2449890, 2241602]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986220, 87986220, 87986220, 69423985, 106375178, 103364560, 156107525, 169722927],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3529336, 3244146, 3244146, 4321566, 4522211, 2514522, 2514522, 2514522, 2514522, 4522211, 4522211, 4522211, 4522211, 5783560, 3708224, 3817151, 2468243, 2241602]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 107649261, 104602583, 156609018, 170889420],[2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 3155786, 2897585, 2897585, 3956785, 4331553, 2289728, 2289728, 2289728, 2289728, 4331553, 4331553, 4331553, 4331553, 5572967, 3663943, 3769831, 2459895, 2224164]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 120466049, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 106964169, 103936882, 156467373, 170262181],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3254315, 2981311, 2981311, 4053451, 4434073, 2353220, 2353220, 2353220, 2353220, 4434073, 4434073, 4434073, 4434073, 5631077, 3687753, 3792967, 2462253, 2232625]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 110145735, 173737043, 173737043, 173737043, 173737043, 110145735, 110145735, 110145735, 110145735, 73331629, 113851325, 110629118, 156865447, 171806306],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 3783769, 3577177, 2189785, 2189785, 2189785, 2189785, 3577177, 3577177, 3577177, 3577177, 5467768, 3448389, 3560377, 2455626, 2213095]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 87513441, 87986220, 145912682, 145912682, 145912682, 145912682, 87986220, 87986220, 87986220, 87986220, 68004390, 103936882, 103364560, 155832182, 169722927],[3463561, 3463561, 3463561, 3463561, 3463561, 3463561, 3463561, 3792967, 3463561, 3463561, 4546080, 4522211, 2643423, 2643423, 2643423, 2643423, 4522211, 4522211, 4522211, 4522211, 5912359, 3792967, 3817151, 2472826, 2241602]⟩]
private theorem success : checkAll pk2_29_29_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_8_0 lg mn ≤ 104872962162949188 := by decide +kernel
theorem cert : Cert pk2_29_29_8_0 ![5000000000000,1490000000000,0,0] 104872962162949188 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_8_0 104872962162949188 ≤ 107247982518380079 := by decide +kernel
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
  | none => ![1281212306333,106261007803,18831971464,559932343]
  | some i => match i.val with
    | 1 => ![440467429086,121053098501,18861978427,406356277]
    | 3 => ![415725206355,121053098501,18861978427,430886211]
    | 4 => ![415725206355,121053098501,18861978427,430886211]
    | 5 => ![1429347420753,106261007803,18831971464,499046022]
    | 7 => ![1448792229853,106261007803,18831971464,492494071]
    | 9 => ![1329850979413,106261007803,18831971464,539582195]
    | 10 => ![1564293104773,106261007803,18831971464,465737887]
    | 12 => ![1379338159273,107183651210,21745078773,518876847]
    | 13 => ![1850476597533,106261007803,18831971464,465737887]
    | 15 => ![1485476988453,106261007803,18831971464,480134295]
    | 16 => ![1651501261033,108203083798,19881815164,428843267]
    | 17 => ![1604608267333,107003070172,19317300064,441237933]
    | 18 => ![1736394938942,109888119938,23367307013,406410167]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103705392, 103364560, 154422962, 169722927],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 6216917, 5101118, 3652991, 3652991, 3652991, 3652991, 5101118, 5101118, 5101118, 5101118, 6641769, 3802749, 3817151, 2496284, 2241602]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 103364560, 154348225, 169722927],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3817419, 3817151, 2497528, 2241602]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 103358206, 103364560, 154348225, 169722927],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3817419, 3817151, 2497528, 2241602]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 103936882, 103364560, 155937980, 169722927],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3675792, 3371924, 3371924, 4459813, 4522211, 2590521, 2590521, 2590521, 2590521, 4522211, 4522211, 4522211, 4522211, 5862869, 3792967, 3817151, 2471065, 2241602]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986220, 87986220, 87986220, 68852676, 103936882, 103364560, 155996715, 169722927],[3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3625056, 3327658, 3327658, 4411920, 4522211, 2564193, 2564193, 2564193, 2564193, 4522211, 4522211, 4522211, 4522211, 5835394, 3792967, 3817151, 2470087, 2241602]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986220, 87986220, 67000355, 103936882, 103364560, 155637441, 169722927],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 4728171, 4522211, 2758534, 2758534, 2758534, 2758534, 4522211, 4522211, 4522211, 4522211, 6003454, 3792967, 3817151, 2476068, 2241602]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 103936882, 103364560, 156345597, 169722927],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3607150, 3064722, 3064722, 4136558, 4522211, 2407806, 2407806, 2407806, 2407806, 4522211, 4522211, 4522211, 4522211, 5681035, 3792967, 3817151, 2464280, 2241602]⟩,
⟨51784,107182871207,11970633882,0,0,0,0,[112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 103553878, 112196002, 112196002, 86782452, 94698049, 144693891, 144693891, 144693891, 144693891, 94698049, 94698049, 94698049, 94698049, 67771040, 105700562, 106800220, 155786922, 170913664],[3505920, 3505920, 3505920, 3505920, 3505920, 3505920, 3505920, 3809151, 3505920, 3505920, 4584645, 4183354, 2670176, 2670176, 2670176, 2670176, 4183354, 4183354, 4183354, 4183354, 5933531, 3731670, 3693451, 2473579, 2223872]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986220, 75108275, 103936882, 103364560, 157210043, 169722927],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3607150, 3064722, 3064722, 3590338, 4522211, 2315701, 2315701, 2315701, 2315701, 4522211, 4522211, 4522211, 4522211, 5330012, 3792967, 3817151, 2449890, 2241602]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109283336, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986220, 87986220, 87986220, 69423985, 103936882, 103364560, 156107525, 169722927],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3607150, 3244146, 3244146, 4321566, 4522211, 2514522, 2514522, 2514522, 2514522, 4522211, 4522211, 4522211, 4522211, 5783560, 3792967, 3817151, 2468243, 2241602]⟩,
⟨48940,108202303795,11695705689,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 107649261, 104602583, 156609018, 170889420],[2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 3155786, 2897585, 2897585, 3956785, 4331553, 2289728, 2289728, 2289728, 2289728, 4331553, 4331553, 4331553, 4331553, 5572967, 3663943, 3769831, 2459895, 2224164]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 116942536, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 105355372, 103936882, 156467373, 170262181],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3352928, 2981311, 2981311, 4053451, 4434073, 2353220, 2353220, 2353220, 2353220, 4434073, 4434073, 4434073, 4434073, 5631077, 3743667, 3792967, 2462253, 2232625]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 104301572, 173737043, 173737043, 173737043, 173737043, 104301572, 104301572, 104301572, 104301572, 73331629, 110870295, 108713225, 156865447, 171806306],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 3783769, 3780292, 2189785, 2189785, 2189785, 2189785, 3780292, 3780292, 3780292, 3780292, 5467768, 3551995, 3626965, 2455626, 2213095]⟩,
⟨45067,106260227800,11520359996,0,0,0,0,[104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 96187069, 104214393, 104214393, 81995356, 87986220, 136712282, 136712282, 136712282, 136712282, 87986220, 87986220, 87986220, 87986220, 66242885, 103936882, 103364560, 155490523, 169722927],[3783322, 3783322, 3783322, 3783322, 3783322, 3783322, 3783322, 4120436, 3783322, 3783322, 4869236, 4522211, 2845377, 2845377, 2845377, 2845377, 4522211, 4522211, 4522211, 4522211, 6072179, 3792967, 3817151, 2478513, 2241602]⟩]
private theorem success : checkAll pk2_29_29_9_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_9_0 lg mn ≤ 104558645570303518 := by decide +kernel
theorem cert : Cert pk2_29_29_9_0 ![5000000000000,1490000000000,0,0] 104558645570303518 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_9_0 104558645570303518 ≤ 106905064916717939 := by decide +kernel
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
  | none => ![1496253787906,117139475511,18858678634,476503411]
  | some i => match i.val with
    | 1 => ![440467563419,121053098501,18861978427,406356277]
    | 3 => ![415724972653,121053098501,18861978427,430886211]
    | 4 => ![415724972653,121053098501,18861978427,430886211]
    | 5 => ![1429347224026,106261007803,18831970939,499045439]
    | 7 => ![1448792033126,106261007803,18831970939,492494071]
    | 9 => ![1329850782686,106261007803,18831970939,539582195]
    | 10 => ![1564293239106,106261007803,18831970939,461743048]
    | 12 => ![1401431582706,106261007803,21477901605,509633063]
    | 13 => ![1564293239106,106261007803,18831970939,461743048]
    | 15 => ![1485477122786,106261007803,18831970939,480134295]
    | 16 => ![1651501064306,108114793748,19881814639,428843267]
    | 17 => ![1604608401666,107003070172,19317299539,441238521]
    | 18 => ![1736394780106,109888119938,24991997493,406410167]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 118315194, 89557786, 187224499, 187224499, 187224499, 187224499, 89557786, 89557786, 89557786, 89557786, 67388104, 127199363, 123599381, 159667295, 175429710],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 3314511, 4442868, 2026953, 2026953, 2026953, 2026953, 4442868, 4442868, 4442868, 4442868, 5968274, 3065869, 3166622, 2408987, 2169350]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002778, 127199362, 123599381, 159592557, 175429710],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 3348293, 4488997, 2026953, 2026953, 2026953, 2026953, 4488997, 4488997, 4488997, 4488997, 6003235, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 127199363, 123599381, 159592557, 175429710],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 3348293, 4488997, 2026953, 2026953, 2026953, 2026953, 4488997, 4488997, 4488997, 4488997, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 142784005, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 75199132, 127199363, 123599381, 161182312, 175429710],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3675792, 3371924, 3371924, 2712099, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5323730, 3065869, 3166622, 2383768, 2169350]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 143732625, 99673474, 187224499, 170456466, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75501954, 127199362, 123599381, 161241047, 175429710],[3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3625056, 3327658, 3327658, 2691276, 3973118, 2026953, 2229391, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5302792, 3065869, 3166622, 2382790, 2169350]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 137930049, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 73649633, 127199362, 123599381, 160881773, 175429710],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 2818647, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5442464, 3065869, 3166622, 2388771, 2169350]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 110060000, 127240336, 127240336, 149367373, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 77300700, 127199363, 123599381, 161589930, 175429710],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3580157, 3064722, 3064722, 2580439, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5178418, 3065869, 3166622, 2376983, 2169350]⟩,
⟨51784,106260227800,12176495281,0,0,0,0,[113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 105212537, 113993085, 113993085, 141422125, 107048402, 205104556, 205104556, 205104556, 205104556, 107048402, 107048402, 107048402, 107048402, 74764387, 127199362, 126719957, 161097990, 176675681],[3443462, 3443462, 3443462, 3443462, 3443462, 3443462, 3443462, 3748632, 3443462, 3443462, 2741993, 3684826, 1819464, 1819464, 1819464, 1819464, 3684826, 3684826, 3684826, 3684826, 5353790, 3065869, 3079286, 2385172, 2154308]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 110060000, 127240337, 127240337, 149367373, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 77300700, 127199363, 123599381, 161589930, 175429710],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3580157, 3064722, 3064722, 2580439, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5178418, 3065869, 3166622, 2376983, 2169350]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 110060000, 120829392, 120829392, 145522308, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 76073263, 127199363, 123599381, 161351858, 175429710],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3580157, 3244146, 3244146, 2651992, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5263289, 3065869, 3166622, 2380946, 2169350]⟩,
⟨48940,108114013745,11714070992,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 153621836, 103449891, 194318038, 194318038, 194318038, 194318038, 103449891, 103449891, 103449891, 103449891, 78658826, 128473445, 124837404, 161853350, 176596203],[2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 3155786, 2897585, 2897585, 2509619, 3813545, 1941314, 1941314, 1941314, 1941314, 3813545, 3813545, 3813545, 3813545, 5084511, 3030211, 3131973, 2372598, 2155267]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 117297946, 130519585, 130519585, 151334154, 101419261, 190503747, 190503747, 190503747, 190503747, 101419261, 101419261, 101419261, 101419261, 77928543, 127788354, 124171702, 161711706, 175968964],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3342981, 2981311, 2981311, 2547700, 3899349, 1987363, 1987363, 1987363, 1987363, 3899349, 3899349, 3899349, 3899349, 5135006, 3049385, 3150604, 2374956, 2162840]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 157763386, 119417795, 228848452, 228848452, 228848452, 228848452, 119417795, 119417795, 119417795, 119417795, 79980907, 131002416, 130863938, 162109780, 177513089],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 2440679, 3283652, 1624017, 1624017, 1624017, 1624017, 3283652, 3283652, 3283652, 3283652, 4993096, 2970713, 2973752, 2368330, 2144198]⟩,
⟨57995,117138695508,18857591365,0,0,0,0,[121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 112331328, 121705977, 121705977, 146048054, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 76241094, 127199363, 123599381, 161384410, 175429710],[3219613, 3219613, 3219613, 3219613, 3219613, 3219613, 3219613, 3501217, 3219613, 3219613, 2640451, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5251684, 3065869, 3166622, 2380404, 2169350]⟩]
private theorem success : checkAll pk2_29_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_4_0_0 lg mn ≤ 112561377162683366 := by decide +kernel
theorem cert : Cert pk2_29_4_0_0 ![5000000000000,1490000000000,0,0] 112561377162683366 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_4_0_0 112561377162683366 ≤ 115008228248955621 := by decide +kernel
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
  | none => ![1037840585365,116014277411,19071055130,525282414]
  | some i => match i.val with
    | 1 => ![440467522994,126520914872,17627990191,407634555]
    | 3 => ![440467522994,126520914872,17627990191,407634555]
    | 4 => ![440467522994,126520914872,17627990191,407634555]
    | 5 => ![972853507365,92742261911,17597982703,565761694]
    | 7 => ![1067768740425,93686965051,18692264873,535126846]
    | 9 => ![917748901425,92742261911,17622225469,597781271]
    | 10 => ![1064830734479,96201252762,19601279016,510439870]
    | 12 => ![849604334479,95048161773,21077904409,648055243]
    | 13 => ![1234135991165,92742261911,17597982703,565761694]
    | 15 => ![995484768965,92742261911,17597982703,565761694]
    | 16 => ![941619651665,92742261911,17597982703,581822135]
    | 17 => ![1076556728125,93887919877,17597982703,565761694]
    | 18 => ![1044082734479,93145333022,21180972373,521849052]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126520134869,17626914479,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 127199362, 123599381, 159592557, 175429710],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 3463552, 4640159, 2266104, 2266104, 2266104, 2266104, 4640159, 4640159, 4640159, 4640159, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,126520134869,17626914479,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 127199362, 123599381, 159592557, 175429710],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 3463552, 4640159, 2266104, 2266104, 2266104, 2266104, 4640159, 4640159, 4640159, 4640159, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,126520134869,17626914479,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 127199362, 123599381, 159592557, 175429710],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 3463552, 4640159, 2266104, 2266104, 2266104, 2266104, 4640159, 4640159, 4640159, 4640159, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨53888,92741481908,16797252098,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 131289819, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72708836, 127199362, 123599381, 160699297, 175429710],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3378435, 3378435, 2964404, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5517324, 3065869, 3166622, 2391808, 2169350]⟩,
⟨49888,93686185048,14400526970,0,0,0,0,[114150983, 114150983, 114150983, 114150983, 114150983, 114150983, 114150983, 88608884, 126178141, 126178141, 135920277, 93509867, 175646911, 175646911, 175646911, 175646911, 93509867, 93509867, 93509867, 93509867, 74186989, 128527761, 124890182, 160985998, 176582991],[3437974, 3437974, 3437974, 3437974, 3437974, 3437974, 3437974, 4490775, 3094450, 3094450, 2862762, 4243342, 2166728, 2166728, 2166728, 2166728, 4243342, 4243342, 4243342, 4243342, 5399706, 3028691, 3130496, 2387036, 2155427]⟩,
⟨53272,92741481908,17621192767,0,0,0,0,[98112947, 98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 128601524, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 71850668, 127199362, 123599381, 160532848, 175429710],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 3026626, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5585610, 3065869, 3166622, 2394579, 2169350]⟩,
⟨58946,96200472759,19600232660,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 135776939, 96682810, 181606900, 181606900, 181606900, 181606900, 96682810, 96682810, 96682810, 96682810, 74141231, 129598244, 125930369, 160977123, 176575646],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 2865909, 4099488, 2094774, 2094774, 2094774, 2094774, 4099488, 4099488, 4099488, 4099488, 5403347, 3001535, 3101384, 2387184, 2155515]⟩,
⟨51784,95047381770,14678320093,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 125277070, 94827526, 191766102, 191766102, 191766102, 191766102, 94827526, 94827526, 94827526, 94827526, 70789423, 129905821, 127703437, 160327010, 176037580],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 3119668, 4177883, 1972123, 1972123, 1972123, 1972123, 4177883, 4177883, 4177883, 4177883, 5670054, 2994784, 3051761, 2398005, 2162011]⟩,
⟨46746,92741481908,12537309214,0,0,0,0,[109734414, 109734414, 109734414, 109734414, 109734414, 109734414, 109734414, 101098907, 118902578, 118902578, 144036538, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 76777892, 127199362, 123599381, 161488527, 175429710],[3591473, 3591473, 3591473, 3591473, 3591473, 3591473, 3591473, 3912886, 3298072, 3298072, 2684605, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5214568, 3065869, 3166622, 2378671, 2169350]⟩,
⟨49416,92741481908,14416825078,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 118450550, 118450550, 132393890, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 73061282, 127199362, 123599381, 160767657, 175429710],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3310723, 3310723, 2940169, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5489280, 3065869, 3166622, 2390670, 2169350]⟩,
⟨48940,92741481908,14911726971,0,0,0,0,[100664875, 100664875, 100664875, 100664875, 100664875, 100664875, 100664875, 79138234, 112692032, 112692032, 129766064, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72222417, 127199362, 123599381, 160604952, 175429710],[3931226, 3931226, 3931226, 3931226, 3931226, 3931226, 3931226, 5051363, 3488680, 3488680, 2997852, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5556029, 3065869, 3166622, 2393379, 2169350]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 118902578, 118902578, 136348997, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74323846, 127199362, 123599381, 161012543, 175429710],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3298072, 3298072, 2853352, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5388816, 3065869, 3166622, 2386594, 2169350]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 134764751, 102009153, 192463001, 192463001, 192463001, 192463001, 102009153, 102009153, 102009153, 102009153, 73818117, 127766143, 127766143, 160914452, 176523776],[3525980, 3525980, 3525980, 3525980, 3525980, 3525980, 3525980, 4581779, 3165318, 3165318, 2888127, 3874424, 1963709, 1963709, 1963709, 1963709, 3874424, 3874424, 3874424, 3874424, 5429057, 3050006, 3050006, 2388227, 2156141]⟩,
⟨57995,116013497408,19069967861,0,0,0,0,[110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 86362010, 122978615, 122978615, 134460215, 94775207, 178023700, 178023700, 178023700, 178023700, 94775207, 94775207, 94775207, 94775207, 73720902, 128954660, 125304999, 160895597, 176508170],[3549174, 3549174, 3549174, 3549174, 3549174, 3549174, 3549174, 4609640, 3183995, 3183995, 2894812, 4180094, 2138033, 2138033, 2138033, 2138033, 4180094, 4180094, 4180094, 4180094, 5436793, 3016743, 3118887, 2388541, 2156330]⟩]
private theorem success : checkAll pk2_29_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_4_4_0 lg mn ≤ 107551581171510134 := by decide +kernel
theorem cert : Cert pk2_29_4_4_0 ![5000000000000,1490000000000,0,0] 107551581171510134 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_4_4_0 107551581171510134 ≤ 109998432257782389 := by decide +kernel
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
  | none => ![1394322069206,103712360833,18831970939,512607715]
  | some i => match i.val with
    | 1 => ![440467563419,121053098501,18861978427,406356277]
    | 3 => ![415724972653,121053098501,18861978427,430886211]
    | 4 => ![415724972653,121053098501,18861978427,430886211]
    | 5 => ![1429347224026,104121382481,18831970939,499045439]
    | 7 => ![1448792033126,104165400827,18831970939,498110079]
    | 9 => ![1329850782686,103810050413,18831970939,539582195]
    | 10 => ![1564293239106,106261007803,18831970939,461743048]
    | 12 => ![1446249161266,104389369033,20935887989,493350843]
    | 13 => ![1850476731866,103908820083,18831970939,503562251]
    | 15 => ![1485477122786,105011343690,18831970939,480134295]
    | 16 => ![1651501064306,108029643115,19881814639,428843267]
    | 17 => ![1604608401666,107003070172,19317299539,441238094]
    | 18 => ![1736394780106,109888119938,24320573989,406410167]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 118315194, 89557786, 187224499, 187224499, 187224499, 187224499, 89557786, 89557786, 89557786, 89557786, 67388104, 127199362, 123599381, 159667295, 175429710],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 3314511, 4442868, 2026953, 2026953, 2026953, 2026953, 4442868, 4442868, 4442868, 4442868, 5968274, 3065869, 3166622, 2408987, 2169350]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 127199362, 123599381, 159592557, 175429710],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 3348293, 4488997, 2026953, 2026953, 2026953, 2026953, 4488997, 4488997, 4488997, 4488997, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002778, 127199362, 123599381, 159592557, 175429710],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 3348293, 4488997, 2026953, 2026953, 2026953, 2026953, 4488997, 4488997, 4488997, 4488997, 6003235, 3065869, 3166622, 2410231, 2169350]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 142784005, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 75199132, 127199362, 123599381, 161182312, 175429710],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3675792, 3371924, 3371924, 2712099, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5323730, 3065869, 3166622, 2383768, 2169350]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 143732625, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75501954, 127199362, 123599381, 161241047, 175429710],[3365604, 3365604, 3365604, 3365604, 3365604, 3365604, 3365604, 3625056, 3327658, 3327658, 2691276, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5302792, 3065869, 3166622, 2382790, 2169350]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 137930049, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 73649633, 127199362, 123599381, 160881773, 175429710],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 2818647, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5442464, 3065869, 3166622, 2388771, 2169350]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 149367373, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 77300700, 127199362, 123599381, 161589930, 175429710],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3339022, 3064722, 3064722, 2580439, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5178418, 3065869, 3166622, 2376983, 2169350]⟩,
⟨51784,104388589030,12594097761,0,0,0,0,[117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 108577229, 117638579, 117638579, 143608567, 107242667, 201442306, 201442306, 201442306, 201442306, 107242667, 107242667, 107242667, 107242667, 75462352, 128151340, 126080790, 161233366, 176787725],[3333447, 3333447, 3333447, 3333447, 3333447, 3333447, 3333447, 3631691, 3333447, 3333447, 2693999, 3678074, 1855303, 1855303, 1855303, 1855303, 3678074, 3678074, 3678074, 3678074, 5305530, 3039226, 3097174, 2382918, 2152955]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240337, 127240337, 149367373, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 81757553, 127199362, 123599381, 162454376, 175429710],[3402443, 3402443, 3402443, 3402443, 3402443, 3402443, 3402443, 3703197, 3064722, 3064722, 2580439, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 4883373, 3065869, 3166622, 2362593, 2169350]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 145522308, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 76073263, 127199362, 123599381, 161351858, 175429710],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3529336, 3244146, 3244146, 2651992, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5263289, 3065869, 3166622, 2380946, 2169350]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 153621836, 103449891, 194318038, 194318038, 194318038, 194318038, 103449891, 103449891, 103449891, 103449891, 78658826, 128473445, 124837404, 161853350, 176596203],[2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 3155786, 2897585, 2897585, 2509619, 3813545, 1941314, 1941314, 1941314, 1941314, 3813545, 3813545, 3813545, 3813545, 5084511, 3030211, 3131973, 2372598, 2155267]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 120466049, 130519585, 130519585, 151334154, 101419261, 190503747, 190503747, 190503747, 190503747, 101419261, 101419261, 101419261, 101419261, 77928543, 127788354, 124171702, 161711706, 175968964],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3254315, 2981311, 2981311, 2547700, 3899349, 1987363, 1987363, 1987363, 1987363, 3899349, 3899349, 3899349, 3899349, 5135006, 3049385, 3150604, 2374956, 2162840]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 157763386, 119417795, 224311804, 224311804, 224311804, 224311804, 119417795, 119417795, 119417795, 119417795, 79980907, 133117773, 130072165, 162109780, 177513089],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 2440679, 3283652, 1661360, 1661360, 1661360, 1661360, 3283652, 3283652, 3283652, 3283652, 4993096, 2924279, 2991132, 2368330, 2144198]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 141075285, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 74653668, 127199362, 123599381, 161076515, 175429710],[3463561, 3463561, 3463561, 3463561, 3463561, 3463561, 3463561, 3792967, 3463561, 3463561, 2749607, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5362572, 3065869, 3166622, 2385529, 2169350]⟩]
private theorem success : checkAll pk2_29_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_5_0_0 lg mn ≤ 110877638978184241 := by decide +kernel
theorem cert : Cert pk2_29_5_0_0 ![5000000000000,1490000000000,0,0] 110877638978184241 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_5_0_0 110877638978184241 ≤ 113252659333615132 := by decide +kernel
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
  | none => ![960284814465,102964517903,17100209986,569343367]
  | some i => match i.val with
    | 1 => ![440467522994,128832512484,17106304006,407634407]
    | 3 => ![440467522994,128832512484,17106304006,407634555]
    | 4 => ![440467522994,128832512484,17106304006,407634555]
    | 5 => ![972853507365,93887919877,17076296519,561014815]
    | 7 => ![1042478734479,95117703726,18500893489,522727955]
    | 9 => ![917748901425,95216902537,17100539285,597781271]
    | 10 => ![1064830734479,99418893596,18889187285,510436555]
    | 12 => ![849604334479,97522802400,20530245681,648055243]
    | 13 => ![1234759708205,93887919877,17076296519,503992047]
    | 15 => ![995484768965,93887919877,17076296519,548569791]
    | 16 => ![966371683625,93898957100,17076296519,565273811]
    | 17 => ![1076556728125,93887919877,17101068729,503992047]
    | 18 => ![1025091934479,93887919877,20338364977,532288903]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 113415033, 85848647, 168250965, 168250965, 168250965, 168250965, 85848647, 85848647, 85848647, 85848647, 67002779, 127199362, 123599381, 159592557, 175429710],[6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 7499152, 5208821, 5208821, 3463552, 4640159, 2266104, 2266104, 2266104, 2266104, 4640159, 4640159, 4640159, 4640159, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 127199362, 123599381, 159592557, 175429710],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 3463552, 4640159, 2266104, 2266104, 2266104, 2266104, 4640159, 4640159, 4640159, 4640159, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 127199362, 123599381, 159592557, 175429710],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 3463552, 4640159, 2266104, 2266104, 2266104, 2266104, 4640159, 4640159, 4640159, 4640159, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 131289819, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72708836, 127199362, 123599381, 160699297, 175429710],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3396724, 3396724, 2964404, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5517324, 3065869, 3166622, 2391808, 2169350]⟩,
⟨49888,95116923723,14090560100,0,0,0,0,[111447301, 111447301, 111447301, 111447301, 111447301, 111447301, 111447301, 86710217, 123474458, 123474458, 134686486, 94698049, 177878768, 177878768, 177878768, 177878768, 94698049, 94698049, 94698049, 94698049, 73793133, 128928628, 125279705, 160909606, 176519766],[3531941, 3531941, 3531941, 3531941, 3531941, 3531941, 3531941, 4588939, 3170118, 3170118, 2889845, 4183354, 2139783, 2139783, 2139783, 2139783, 4183354, 4183354, 4183354, 4183354, 5431045, 3017472, 3119594, 2388308, 2156190]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 128601524, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 71850668, 127199362, 123599381, 160532848, 175429710],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 3026626, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5585610, 3065869, 3166622, 2394579, 2169350]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 135776939, 95997898, 180320376, 180320376, 180320376, 180320376, 95997898, 95997898, 95997898, 95997898, 74141231, 129367169, 125705834, 160977123, 176575646],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 2865909, 4128429, 2110306, 2110306, 2110306, 2110306, 4128429, 4128429, 4128429, 4128429, 5403347, 3006608, 3107668, 2387184, 2155515]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 125277070, 94827526, 191590608, 191590608, 191590608, 191590608, 94827526, 94827526, 94827526, 94827526, 70789423, 130172487, 127672809, 160327010, 176037580],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 3119668, 4177883, 1974242, 1974242, 1974242, 1974242, 4177883, 4177883, 4177883, 4177883, 5670054, 2988930, 3052618, 2398005, 2162011]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 144066968, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 76787606, 127199362, 123599381, 161490411, 175429710],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3910907, 3396724, 3396724, 2683937, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5213896, 3065869, 3166622, 2378640, 2169350]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 132393890, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 73061282, 127199362, 123599381, 160767657, 175429710],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3396724, 3396724, 2940169, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5489280, 3065869, 3166622, 2390670, 2169350]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 130973597, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72607890, 127199362, 123599381, 160679718, 175429710],[3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 4928618, 3397829, 3397829, 2971345, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5525357, 3065869, 3166622, 2392134, 2169350]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 136348997, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74323846, 127199362, 123599381, 161012543, 175429710],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3396724, 3396724, 2853352, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5388816, 3065869, 3166622, 2386594, 2169350]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 133838269, 101307860, 190294493, 190294493, 190294493, 190294493, 101307860, 101307860, 101307860, 101307860, 73522362, 127199362, 127199363, 160857088, 176476299],[3596542, 3596542, 3596542, 3596542, 3596542, 3596542, 3596542, 4666540, 3222139, 3222139, 2908464, 3904057, 1989889, 1989889, 1989889, 1989889, 3904057, 3904057, 3904057, 3904057, 5452591, 3065869, 3065869, 2389182, 2156715]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274, 102660273, 102660274, 102660274, 102660274, 102660274, 102660274, 80539507, 114687431, 114687431, 130676639, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72513094, 127199362, 123599381, 160661332, 175429710],[3846910, 3846910, 3846910, 3846910, 3846910, 3846910, 3846910, 4955786, 3419330, 3419330, 2977864, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5532900, 3065869, 3166622, 2392440, 2169350]⟩]
private theorem success : checkAll pk2_29_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_5_4_0 lg mn ≤ 105123649942656433 := by decide +kernel
theorem cert : Cert pk2_29_5_4_0 ![5000000000000,1490000000000,0,0] 105123649942656433 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_5_4_0 105123649942656433 ≤ 107498670298087324 := by decide +kernel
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
  | none => ![1935069971901,114512319441,19830531352,458911966]
  | some i => match i.val with
    | 1 => ![440467522995,116628465585,19860538839,406356398]
    | 3 => ![440467522995,116628465585,19860538839,406356398]
    | 4 => ![440467522995,116628465585,19860538839,406356398]
    | 5 => ![1873480893741,114512319441,19830531352,458911966]
    | 7 => ![1889593583941,114512319441,19830531352,458911966]
    | 9 => ![1726134147415,114512319441,21739270642,497199787]
    | 10 => ![2050184499801,116180657944,20516101852,429942976]
    | 12 => ![1961298200401,116309735322,23439377506,434444623]
    | 13 => ![2457624345581,114512319441,19830531352,458911966]
    | 15 => ![1967954823821,114988914675,19830531352,458911966]
    | 16 => ![2274882547415,119975942323,22764284754,370955435]
    | 17 => ![2124119467481,117252190462,21255953152,398683587]
    | 18 => ![2448001424561,123403284524,28570160802,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616475, 129599840, 129599840, 129599840, 129599840, 85616475, 85616475, 85616475, 85616475, 64411046, 119449474, 116068829, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616475, 129599840, 129599840, 129599840, 129599840, 85616475, 85616475, 85616475, 85616475, 64411047, 119449475, 116068829, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨53888,114511539438,11967905564,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 119449475, 116068829, 161643121, 175429710],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3081832, 4039485, 2168505, 2168505, 2168505, 2168505, 4039485, 4039485, 4039485, 4039485, 5338660, 3282766, 3377380, 2376098, 2169350]⟩,
⟨49888,114511539438,9888752721,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102845, 98102844, 98102844, 98102844, 75234135, 119449475, 116068829, 161691791, 175429710],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3059832, 4039485, 2155352, 2155352, 2155352, 2155352, 4039485, 4039485, 4039485, 4039485, 5321310, 3282766, 3377380, 2375287, 2169350]⟩,
⟨53272,114511539438,13031783651,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102845, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 119449475, 118320076, 161198045, 176758492],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3283013, 4039485, 2311278, 2311278, 2311278, 2311278, 4039485, 4039485, 4039485, 4039485, 5518941, 3282766, 3314374, 2383506, 2153308]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 120281478, 116877285, 162176872, 176191455],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2877486, 3935280, 2024264, 2024264, 2024264, 2024264, 3935280, 3935280, 3935280, 3935280, 5148383, 3259480, 3354754, 2367213, 2160154]⟩,
⟨51784,116308955319,9934410107,0,0,0,0,[132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 130913186, 111085450, 181437355, 181437355, 181437355, 181437355, 111085450, 111085450, 111085450, 111085450, 76350822, 121976918, 120324919, 161908382, 177346402],[2935432, 2935432, 2935432, 2935432, 2935432, 2935432, 2935432, 2935432, 2935432, 2935432, 2972671, 3544517, 2096820, 2096820, 2096820, 2096820, 3544517, 3544517, 3544517, 3544517, 5244097, 3212030, 3258264, 2371682, 2146210]⟩,
⟨46746,114511539438,7843897342,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 155126578, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 119449475, 116068829, 163407585, 175429710],[2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2484571, 4039485, 2062571, 2062571, 2062571, 2062571, 4039485, 4039485, 4039485, 4039485, 4745286, 3282766, 3377380, 2346726, 2169350]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 131237933, 98102844, 181887434, 181887434, 181887434, 170456466, 98102844, 98102844, 98102844, 98102844, 76454489, 119449475, 116068829, 161928489, 175429710],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2965543, 4039485, 2091387, 2091387, 2091387, 2229391, 4039485, 4039485, 4039485, 4039485, 5236929, 3282766, 3377380, 2371347, 2169350]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 123010241, 119528819, 162855595, 178130363],[2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2636864, 3628917, 1840846, 1840846, 1840846, 1840846, 3628917, 3628917, 3628917, 3628917, 4914475, 3183110, 3280545, 2355915, 2136745]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 143618593, 143618593, 138856464, 103230260, 192446234, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 121179355, 117749751, 162400200, 177013512],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2798311, 3822826, 1963912, 1963912, 1963912, 1963912, 3822826, 3822826, 3822826, 3822826, 5068768, 3234351, 3330336, 2363495, 2150229]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 214344946, 129541505, 129541505, 129541505, 129541505, 83930453, 130056207, 126375371, 163378518, 178563160],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2492386, 3002781, 1743402, 1743402, 1743402, 1743402, 3002781, 3002781, 3002781, 3002781, 4754195, 2991483, 3088930, 2347210, 2131520]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 129633641, 98102844, 179663987, 179663987, 179663987, 179663987, 98102845, 98102844, 98102844, 98102844, 75942360, 119449474, 116068829, 161829157, 175429710],[2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 3000758, 4039485, 2118230, 2118230, 2118230, 2118230, 4039485, 4039485, 4039485, 4039485, 5272340, 3282766, 3377380, 2373001, 2169350]⟩]
private theorem success : checkAll pk2_29_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_8_0_0 lg mn ≤ 115772325932492193 := by decide +kernel
theorem cert : Cert pk2_29_8_0_0 ![5000000000000,1490000000000,0,0] 115772325932492193 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_8_0_0 115772325932492193 ≤ 118219177018764448 := by decide +kernel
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
  | none => ![1935069971903,114512319441,19830531352,465509834]
  | some i => match i.val with
    | 1 => ![440467522996,116628465585,19860538839,406357017]
    | 3 => ![440467522996,116628465585,19860538839,406357017]
    | 4 => ![440467522996,116628465585,19860538839,406357017]
    | 5 => ![1873480893743,114512319441,19830531352,469360362]
    | 7 => ![1889593583943,114512319441,19830531352,465509834]
    | 9 => ![1726134147417,114512319441,21026435152,518329034]
    | 10 => ![2050184499803,116180657944,20516101852,430894781]
    | 12 => ![1933617347417,117465720740,23199729744,452402442]
    | 13 => ![2457624345583,114512319441,19830531352,465509834]
    | 15 => ![1967954823823,114988914675,19830531352,465506893]
    | 16 => ![2274882547417,119975942323,22764284793,370955435]
    | 17 => ![2124119467483,117252190462,21255953152,398683410]
    | 18 => ![2448001424563,123403284524,27262637321,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 107343770, 120369045, 159592557, 175429710],[4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3257029, 2410231, 2169350]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 120369045, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3257029, 2410231, 2169350]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 120369045, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3257029, 2410231, 2169350]⟩,
⟨53888,114511539438,11967905564,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 115644612, 119234224, 161643121, 175429710],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 4017464, 4328855, 2845942, 2845942, 2845942, 2845942, 4328855, 4328855, 4328855, 4328855, 5659214, 3389253, 3288790, 2376098, 2169350]⟩,
⟨49888,114511539438,9888752721,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 115841633, 119234224, 161691791, 175429710],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3984249, 4328855, 2822028, 2822028, 2822028, 2822028, 4328855, 4328855, 4328855, 4328855, 5639247, 3383739, 3288790, 2375287, 2169350]⟩,
⟨53272,114511539438,13031783651,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 113842911, 119234224, 161198045, 176758492],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 4348063, 4328855, 3079174, 3079174, 3079174, 3079174, 4328855, 4328855, 4328855, 4328855, 5855510, 3448681, 3288790, 2383506, 2153308]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 117805279, 121177501, 162176872, 176191455],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 3678010, 4204351, 2592645, 2592645, 2592645, 2592645, 4204351, 4204351, 4204351, 4204351, 5440243, 3328782, 3234403, 2367213, 2160154]⟩,
⟨51784,117464940737,9676485135,0,0,0,0,[130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 101557746, 103936882, 140752582, 140752582, 140752582, 140752582, 103936882, 103936882, 103936882, 103936882, 71862190, 116379939, 123387161, 161824769, 177277200],[2976514, 2976514, 2976514, 2976514, 2976514, 2976514, 2976514, 2976514, 2976514, 2976514, 3893498, 3792967, 2756690, 2756690, 2756690, 2756690, 3792967, 3792967, 3792967, 3792967, 5584693, 3368673, 3172561, 2373074, 2147045]⟩,
⟨46746,114511539438,7843897342,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 127121557, 91816082, 172465344, 172465344, 172465344, 172465344, 91816083, 91816082, 91816082, 91816082, 80022767, 119234224, 119234224, 163407585, 175429710],[2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 3068046, 4328855, 2205138, 2205138, 2205138, 2205138, 4328855, 4328855, 4328855, 4328855, 4990202, 3288790, 3288790, 2346726, 2169350]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 116799806, 119904390, 161928489, 175429710],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 3822714, 4328855, 2705728, 2705728, 2705728, 2705728, 4328855, 4328855, 4328855, 4328855, 5542142, 3356922, 3270034, 2371347, 2169350]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 120552805, 123829035, 162855595, 178130363],[2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 3317554, 3859163, 2339751, 2339751, 2339751, 2339751, 3859163, 3859163, 3859163, 3859163, 5186981, 3251887, 3160194, 2355915, 2136745]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618592, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 118709330, 122049966, 162400200, 177013512],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 3552650, 4088473, 2509432, 2509432, 2509432, 2509432, 4088473, 4088473, 4088473, 4088473, 5349326, 3303480, 3209985, 2363495, 2150229]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 117876509, 175531767, 175531767, 175531767, 175531767, 117876509, 117876509, 117876509, 117876509, 79872907, 122669638, 129133696, 163378518, 178563160],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 3081185, 3326788, 2168118, 2168118, 2168118, 2168118, 3326788, 3326788, 3326788, 3326788, 5000564, 3192643, 3011732, 2347210, 2131520]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 101628620, 91816082, 140850808, 140850808, 140850808, 140850808, 91816083, 91816082, 91816082, 91816082, 71884814, 116397703, 119234224, 161829157, 175429710],[2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 3890503, 4328855, 2754534, 2754534, 2754534, 2754534, 4328855, 4328855, 4328855, 4328855, 5582893, 3368176, 3288790, 2373001, 2169350]⟩]
private theorem success : checkAll pk2_29_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_8_8_0 lg mn ≤ 113394991137290873 := by decide +kernel
theorem cert : Cert pk2_29_8_8_0 ![5000000000000,1490000000000,0,0] 113394991137290873 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_8_8_0 113394991137290873 ≤ 115841842223563128 := by decide +kernel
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
  | none => ![1812443361541,113323322965,19830531351,473027335]
  | some i => match i.val with
    | 1 => ![440467522995,116628465585,19860538839,406356398]
    | 3 => ![440467522995,116628465585,19860538839,406356398]
    | 4 => ![440467522995,116628465585,19860538839,406356398]
    | 5 => ![1873480893741,113839481988,19830531351,458911966]
    | 7 => ![1889593583941,113975738742,19830531351,458911966]
    | 9 => ![1726134147415,113323322965,21739270641,497199787]
    | 10 => ![2050184499801,116180657944,20516101851,429942976]
    | 12 => ![1986492947415,115257582050,23134681777,428910459]
    | 13 => ![2457624345581,113749561671,19830531351,458911966]
    | 15 => ![1967954823821,114988914675,19830531351,458911966]
    | 16 => ![2274882547415,119975942323,22764284753,370955435]
    | 17 => ![2124119467481,117252190462,21255953151,398683587]
    | 18 => ![2448001424561,123403284524,28570160801,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616475, 129599840, 129599840, 129599840, 129599840, 85616475, 85616475, 85616475, 85616475, 64411047, 119449474, 116068829, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616475, 129599840, 129599840, 129599840, 129599840, 85616475, 85616475, 85616475, 85616475, 64411047, 119449475, 116068829, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672093, 126672093, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 119449474, 116068829, 161643121, 175429710],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3081832, 4039485, 2168505, 2168505, 2168505, 2168505, 4039485, 4039485, 4039485, 4039485, 5338660, 3282766, 3377380, 2376098, 2169350]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761529, 127761529, 127761529, 127761529, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 119449474, 116068829, 161691791, 175429710],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3059832, 4039485, 2155352, 2155352, 2155352, 2155352, 4039485, 4039485, 4039485, 4039485, 5321310, 3282766, 3377380, 2375287, 2169350]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102845, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 119449475, 118320076, 161198045, 176758492],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3283013, 4039485, 2311278, 2311278, 2311278, 2311278, 4039485, 4039485, 4039485, 4039485, 5518941, 3282766, 3314374, 2383506, 2153308]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619601, 138619601, 138619601, 138619600, 138619601, 138619601, 138619600, 138619600, 138619601, 138619601, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 120281478, 116877285, 162176872, 176191455],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2877486, 3935280, 2024264, 2024264, 2024264, 2024264, 3935280, 3935280, 3935280, 3935280, 5148383, 3259480, 3354754, 2367213, 2160154]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 132142308, 109989421, 183140840, 183140840, 183140840, 183140840, 109989421, 109989421, 109989421, 109989421, 76743187, 122169341, 119965608, 161984485, 177409389],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2945691, 3582610, 2076255, 2076255, 2076255, 2076255, 3582610, 3582610, 3582610, 3582610, 5216967, 3206644, 3268321, 2370415, 2145450]⟩,
⟨46746,113748781668,8008340471,0,0,0,0,[125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 155126578, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 119449474, 116068829, 163407585, 175429710],[3100747, 3100747, 3100747, 3100747, 3100747, 3100747, 3100747, 3100747, 3100747, 3100747, 2484571, 4039485, 2062571, 2062571, 2062571, 2062571, 4039485, 4039485, 4039485, 4039485, 4745286, 3282766, 3377380, 2346726, 2169350]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793, 133059792, 133059792, 133059792, 133059792, 133059793, 133059792, 133059793, 133059793, 133059793, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 119449474, 116068829, 161928489, 175429710],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2965543, 4039485, 2091387, 2091387, 2091387, 2091387, 4039485, 4039485, 4039485, 4039485, 5236929, 3282766, 3377380, 2371347, 2169350]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 123010241, 119528819, 162855595, 178130363],[2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2636864, 3628917, 1840846, 1840846, 1840846, 1840846, 3628917, 3628917, 3628917, 3628917, 4914475, 3183110, 3280545, 2355915, 2136745]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 143618592, 143618592, 143618592, 143618592, 138856464, 103230260, 192446234, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 121179355, 117749751, 162400200, 177013512],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2798311, 3822826, 1963912, 1963912, 1963912, 1963912, 3822826, 3822826, 3822826, 3822826, 5068768, 3234351, 3330336, 2363495, 2150229]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 170456466, 214344946, 129541505, 129541505, 129541505, 129541505, 83930453, 130056207, 126375371, 163378518, 178563160],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2492386, 3002781, 1743402, 1743402, 2229391, 1743402, 3002781, 3002781, 3002781, 3002781, 4754195, 2991483, 3088930, 2347210, 2131520]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 123651271, 98102844, 171372803, 171372803, 171372803, 171372803, 98102845, 98102845, 98102845, 98102845, 74032646, 119449474, 116068829, 161458751, 175429710],[3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3165170, 4039485, 2218328, 2218328, 2218328, 2218328, 4039485, 4039485, 4039485, 4039485, 5411987, 3282766, 3377380, 2379167, 2169350]⟩]
private theorem success : checkAll pk2_29_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_0_0 lg mn ≤ 114868984569395385 := by decide +kernel
theorem cert : Cert pk2_29_9_0_0 ![5000000000000,1490000000000,0,0] 114868984569395385 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_0_0 114868984569395385 ≤ 117244004924826276 := by decide +kernel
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
  | none => ![1676369425042,115258031597,19830531352,512968486]
  | some i => match i.val with
    | 1 => ![440467522995,116628465585,19860538839,406356398]
    | 3 => ![440467522995,116628465585,19860538839,406356398]
    | 4 => ![440467522995,116628465585,19860538839,406356398]
    | 5 => ![1873480893742,115258031597,19830531352,458911966]
    | 7 => ![1889593583942,115258031597,19830531352,458911966]
    | 9 => ![1726134147416,115258031597,21739270642,497199139]
    | 10 => ![2050184499802,116180657944,20516101852,429942976]
    | 12 => ![1938322147416,117269245688,23717245058,439491423]
    | 13 => ![2457624345582,115258031597,19830531352,458911966]
    | 15 => ![1967954823822,115258031597,19830531352,458911966]
    | 16 => ![2274882547416,119975942323,22764284754,370955435]
    | 17 => ![2124119467482,117252190462,21255953152,398683586]
    | 18 => ![2448001424562,123403284524,28570160802,342118719]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772199, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941952, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨53888,115257251594,11802480993,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 119449474, 116068829, 161643121, 175429710],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3081832, 4039485, 2168505, 2168505, 2168505, 2168505, 4039485, 4039485, 4039485, 4039485, 5338660, 3282766, 3377380, 2376098, 2169350]⟩,
⟨49888,115257251594,9727195571,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 119449474, 116068829, 161691791, 175429710],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3059832, 4039485, 2155352, 2155352, 2155352, 2155352, 4039485, 4039485, 4039485, 4039485, 5321310, 3282766, 3377380, 2375287, 2169350]⟩,
⟨53272,115257251594,12874577904,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102844, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 119449475, 118320076, 161198045, 176758492],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3283013, 4039485, 2311278, 2311278, 2311278, 2311278, 4039485, 4039485, 4039485, 4039485, 5518941, 3282766, 3314374, 2383506, 2153308]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 120281478, 116877285, 162176872, 176191455],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2877486, 3935280, 2024264, 2024264, 2024264, 2024264, 3935280, 3935280, 3935280, 3935280, 5148383, 3259480, 3354754, 2367213, 2160154]⟩,
⟨51784,117268465685,9720322904,0,0,0,0,[131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 129792289, 112084973, 179883863, 179883863, 170456466, 179883863, 112084973, 112084973, 112084973, 112084973, 75993005, 122277551, 120652593, 161838980, 177288962],[2969532, 2969532, 2969532, 2969532, 2969532, 2969532, 2969532, 2969532, 2969532, 2969532, 2997276, 3509779, 2115576, 2115576, 2229391, 2115576, 3509779, 3509779, 3509779, 3509779, 5268838, 3203616, 3249094, 2372837, 2146903]⟩,
⟨46746,115257251594,7683129082,0,0,0,0,[133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 155126578, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 119449474, 116068829, 163407585, 175429710],[2905191, 2905191, 2905191, 2905191, 2905191, 2905191, 2905191, 2905191, 2905191, 2905191, 2484571, 4039485, 2062571, 2062571, 2062571, 2062571, 4039485, 4039485, 4039485, 4039485, 4745286, 3282766, 3377380, 2346726, 2169350]⟩,
⟨49416,115257251594,9566948544,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102845, 98102844, 98102844, 76454489, 119449474, 116068829, 161928489, 175429710],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2965543, 4039485, 2091387, 2091387, 2091387, 2091387, 4039485, 4039485, 4039485, 4039485, 5236929, 3282766, 3377380, 2371347, 2169350]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 123010241, 119528819, 162855595, 178130363],[2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2636864, 3628917, 1840846, 1840846, 1840846, 1840846, 3628917, 3628917, 3628917, 3628917, 4914475, 3183110, 3280545, 2355915, 2136745]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 138856464, 103230260, 192446234, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 121179355, 117749751, 162400200, 177013512],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2798311, 3822826, 1963912, 1963912, 1963912, 1963912, 3822826, 3822826, 3822826, 3822826, 5068768, 3234351, 3330336, 2363495, 2150229]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 214344946, 129541505, 129541505, 129541505, 129541505, 83930453, 130056207, 126375371, 163378518, 178563160],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2492386, 3002781, 1743402, 1743402, 1743402, 1743402, 3002781, 3002781, 3002781, 3002781, 4754195, 2991483, 3088930, 2347210, 2131520]⟩,
⟨45067,115257251594,9803442845,0,0,0,0,[113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 117012871, 98102844, 162172403, 162172403, 162172403, 162172403, 98102844, 98102844, 98102844, 98102844, 71913510, 119449474, 116068829, 161047726, 175429710],[3465995, 3465995, 3465995, 3465995, 3465995, 3465995, 3465995, 3465995, 3465995, 3465995, 3350959, 4039485, 2367287, 2367287, 2367287, 2367287, 4039485, 4039485, 4039485, 4039485, 5580609, 3282766, 3377380, 2386008, 2169350]⟩]
private theorem success : checkAll pk2_29_9_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_1_0 lg mn ≤ 114821972279516398 := by decide +kernel
theorem cert : Cert pk2_29_9_1_0 ![5000000000000,1490000000000,0,0] 114821972279516398 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_1_0 114821972279516398 ≤ 117168391625930819 := by decide +kernel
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
  | none => ![1812443361542,113323322965,19830531351,473030958]
  | some i => match i.val with
    | 1 => ![440467522995,116640990010,19860538839,406357017]
    | 3 => ![440467522995,116640990010,19860538839,406357017]
    | 4 => ![440467522995,116640990010,19860538839,406357017]
    | 5 => ![1873480893742,113839481988,19830531351,465506893]
    | 7 => ![1889593583942,113975738742,19830531351,465506893]
    | 9 => ![1726134147416,113323322965,21026435151,503254350]
    | 10 => ![2050184499802,116180657944,20516101851,430894781]
    | 12 => ![1962088771682,116276724263,23199729744,434270871]
    | 13 => ![2457624345582,113550425881,19830531351,465506893]
    | 15 => ![1967954823822,114988914675,19830531351,465506893]
    | 16 => ![2274882547416,119975942323,22764284575,370955435]
    | 17 => ![2124119467482,117252190462,21255953151,398683406]
    | 18 => ![2448001424562,123403284524,27712763983,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 107343771, 119733868, 159592557, 175429710],[4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3274806, 2410231, 2169350]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 119733868, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3274806, 2410231, 2169350]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 119733868, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3274806, 2410231, 2169350]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 115644612, 119007939, 161643121, 175429710],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 4017464, 4328855, 2845942, 2845942, 2845942, 2845942, 4328855, 4328855, 4328855, 4328855, 5659214, 3389253, 3295123, 2376098, 2169350]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761529, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 115841633, 119199537, 161691791, 175429710],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3984249, 4328855, 2822028, 2822028, 2822028, 2822028, 4328855, 4328855, 4328855, 4328855, 5639247, 3383739, 3289761, 2375287, 2169350]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 113842911, 118282140, 161198045, 176758492],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 4348063, 4328855, 3079174, 3079174, 3079174, 3079174, 4328855, 4328855, 4328855, 4328855, 5855510, 3448681, 3315436, 2383506, 2153308]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 117805279, 120542324, 162176872, 176191455],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 3678010, 4204351, 2592645, 2592645, 2592645, 2592645, 4204351, 4204351, 4204351, 4204351, 5440243, 3328782, 3252180, 2367213, 2160154]⟩,
⟨51784,116275944260,9941775577,0,0,0,0,[132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 102946729, 103936882, 142677623, 142677623, 142677623, 142677623, 103936882, 103936882, 103936882, 103936882, 72305586, 116728077, 122435077, 161910770, 177348378],[2934258, 2934258, 2934258, 2934258, 2934258, 2934258, 2934258, 2934258, 2934258, 2934258, 3834806, 3792967, 2714434, 2714434, 2714434, 2714434, 3792967, 3792967, 3792967, 3792967, 5549411, 3358930, 3199207, 2371642, 2146186]⟩,
⟨46746,113549645878,8051272203,0,0,0,0,[124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 127121557, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80022767, 118601481, 118601481, 163407585, 175429710],[3145308, 3145308, 3145308, 3145308, 3145308, 3145308, 3145308, 3145308, 3145308, 3145308, 3068046, 4328855, 2205138, 2205138, 2205138, 2205138, 4328855, 4328855, 4328855, 4328855, 4990202, 3306498, 3306498, 2346726, 2169350]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 116799806, 119733868, 161928489, 175429710],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 3822714, 4328855, 2705728, 2705728, 2705728, 2705728, 4328855, 4328855, 4328855, 4328855, 5542142, 3356922, 3274806, 2371347, 2169350]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 120552805, 123193858, 162855595, 178130363],[2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 3317554, 3859163, 2339751, 2339751, 2339751, 2339751, 3859163, 3859163, 3859163, 3859163, 5186981, 3251887, 3177971, 2355915, 2136745]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 143618592, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 118709330, 121414790, 162400200, 177013512],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 3552650, 4088473, 2509432, 2509432, 2509432, 2509432, 4088473, 4088473, 4088473, 4088473, 5349326, 3303480, 3227762, 2363495, 2150229]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 120170582, 175531767, 175531767, 175531767, 175531767, 120170582, 120170582, 120170582, 120170582, 79872907, 122669638, 129029329, 163378518, 178563160],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 3081185, 3262584, 2168118, 2168118, 2168118, 2168118, 3262584, 3262584, 3262584, 3262584, 5000564, 3192643, 3014653, 2347210, 2131520]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 95646250, 91816082, 132559624, 132559624, 132559624, 132559624, 91816082, 91816083, 91816083, 91816083, 69975100, 114898271, 118282140, 161458751, 175429710],[3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 4143288, 4328855, 2936531, 2936531, 2936531, 2936531, 4328855, 4328855, 4328855, 4328855, 5734851, 3412002, 3315436, 2379167, 2169350]⟩]
private theorem success : checkAll pk2_29_9_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_8_0 lg mn ≤ 112492482398857507 := by decide +kernel
theorem cert : Cert pk2_29_9_8_0 ![5000000000000,1490000000000,0,0] 112492482398857507 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_8_0 112492482398857507 ≤ 114867502754288398 := by decide +kernel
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
  | none => ![2076746910384,133946494200,20811843696,414329501]
  | some i => match i.val with
    | 1 => ![440467644162,116628465585,19860538839,406356398]
    | 3 => ![440467644162,116628465585,19860538839,406356398]
    | 4 => ![440467644162,116628465585,19860538839,406356398]
    | 5 => ![1873480705224,113975738742,19830531625,455933335]
    | 7 => ![1889593395424,113975738742,19830531625,451420667]
    | 9 => ![1726134268583,113975738742,21739287470,497199729]
    | 10 => ![2050184311284,116180657944,20516102125,423567441]
    | 12 => ![1986492671064,115257582050,23134699454,428910459]
    | 13 => ![2457624157064,114097324025,19830531625,447394821]
    | 15 => ![1967954966364,114988914675,19830531625,447394821]
    | 16 => ![2274882678724,119975942323,22764302382,370955435]
    | 17 => ![2124119610024,117252190462,21255952525,398683406]
    | 18 => ![2448001567104,123403284524,26871289342,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336739, 143815982, 139745719, 166454040, 182896826],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 2428954, 4043875, 1799473, 1799473, 1799473, 1799473, 4043875, 4043875, 4043875, 4043875, 5706075, 2689447, 2778791, 2296015, 2079200]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 158467783, 97998932, 207533203, 207533203, 207533203, 170456466, 97998933, 97998933, 97998933, 97998933, 70336738, 143815982, 139745719, 166454040, 182896826],[4941952, 4941953, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 2428954, 4043876, 1799473, 1799473, 1799473, 2229391, 4043875, 4043875, 4043875, 4043875, 5706075, 2689447, 2778791, 2296015, 2079200]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 170456466, 207533203, 97998933, 97998933, 97998933, 97998933, 70336739, 143815982, 139745719, 166454040, 182896826],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 2428954, 4043875, 1799473, 1799473, 2229391, 1799473, 4043875, 4043875, 4043875, 4043875, 5706075, 2689447, 2778791, 2296015, 2079200]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 143815982, 139745719, 168504603, 182896826],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 1974296, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4933826, 2689447, 2778791, 2261882, 2079200]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 192372173, 110485302, 207533203, 207533203, 170456466, 207533203, 110485302, 110485302, 110485302, 110485302, 81159827, 143815983, 139745719, 168553273, 182896826],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 1964806, 3565376, 1799473, 1799473, 2229391, 1799473, 3565376, 3565376, 3565376, 3565376, 4918908, 2689446, 2778791, 2261072, 2079200]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 202924354, 220432238, 220432238, 202924354, 114034434, 114034434, 114034434, 114034434, 78614206, 143815983, 141996965, 168059528, 184225608],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 2061080, 3442025, 1837411, 1693295, 1693295, 1837411, 3442025, 3442025, 3442025, 3442025, 5087596, 2689446, 2729375, 2269291, 2063158]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 200206639, 112951384, 212165437, 212165437, 212165437, 212165437, 112951384, 112951384, 112951384, 112951384, 83660776, 144647986, 140554175, 169038354, 183658571],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 1870221, 3479666, 1761343, 1761343, 1761343, 1761343, 3479666, 3479666, 3479666, 3479666, 4770227, 2671183, 2761045, 2252997, 2070004]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 170456466, 121889339, 202924354, 229860692, 202924354, 202924354, 121889339, 121889339, 121889339, 121889339, 82668879, 145379891, 143642498, 168845967, 184876504],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2229391, 3214481, 1837411, 1615684, 1837411, 1837411, 3214481, 3214481, 3214481, 3214481, 4829195, 2655118, 2693255, 2256200, 2055300]⟩,
⟨46746,114096544022,7933366303,0,0,0,0,[128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 207533203, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 90006005, 143815982, 139745719, 170269067, 182896826],[3022928, 3022928, 3022928, 3022928, 3022928, 3022928, 3022928, 3022928, 3022928, 3022928, 1799473, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4420239, 2689447, 2778791, 2232511, 2079200]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 196195050, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82380181, 143815982, 139745719, 168789972, 182896826],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 1918653, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4846358, 2689447, 2778791, 2257132, 2079200]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 170456466, 121039517, 227358011, 227358011, 227358011, 202924354, 121039517, 121039517, 121039517, 121039517, 87160093, 147376749, 143205709, 169717078, 185597479],[2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2229391, 3238265, 1636285, 1636285, 1636285, 1837411, 3238265, 3238265, 3238265, 3238265, 4563920, 2613574, 2702842, 2241699, 2046596]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618593, 143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 143618592, 143618592, 143618592, 203813581, 115612718, 202924354, 217164429, 202924354, 217164429, 115612718, 115612718, 115612718, 115612718, 84812197, 145545863, 141426640, 169261683, 184480627],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 1830091, 3390145, 1837411, 1720194, 1837411, 1720194, 3390145, 3390145, 3390145, 3390145, 4701776, 2651474, 2741894, 2249280, 2060079]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 170456466, 135812850, 250671240, 202924354, 250671240, 202924354, 135812850, 135812850, 135812850, 135812850, 89856145, 152041687, 148048854, 170240001, 186030276],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2229391, 2865121, 1444382, 1837411, 1444382, 1837411, 2865121, 2865121, 2865121, 2865121, 4427805, 2535922, 2602387, 2232995, 2041371]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 201502503, 113907520, 202924354, 213961422, 213961422, 213961422, 113907520, 113907520, 113907520, 113907520, 84074446, 144970566, 140867625, 169118589, 183953911],[2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 1854577, 3446436, 1837411, 1746559, 1746559, 1746559, 3446436, 3446436, 3446436, 3446436, 4745635, 2664103, 2754165, 2251661, 2066438]⟩]
private theorem success : checkAll pk2_4_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_4_0_0_0 lg mn ≤ 125888958036023273 := by decide +kernel
theorem cert : Cert pk2_4_0_0_0 ![5000000000000,1490000000000,0,0] 125888958036023273 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_4_0_0_0 125888958036023273 ≤ 128418798935343318 := by decide +kernel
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
  | none => ![1614021226408,124238355938,22636650089,438750696]
  | some i => match i.val with
    | 1 => ![440467374902,118902601312,19347307131,406356277]
    | 3 => ![415725093821,118902601312,19347307131,430886211]
    | 4 => ![415725093821,118902601312,19347307131,430886211]
    | 5 => ![1429347366569,106261007803,19317299916,510955352]
    | 7 => ![1460425624069,106261007803,19317299916,510955352]
    | 9 => ![1329850925229,106358697382,19317299916,539582195]
    | 10 => ![1564293050589,106261007803,19317299916,510955352]
    | 12 => ![1401431626408,106261007803,21851177618,509633063]
    | 13 => ![1839975982269,106261007803,19317299916,510955352]
    | 15 => ![1485476934269,106261007803,19317299916,510955352]
    | 16 => ![1663228345229,108726857478,20022990816,495465784]
    | 17 => ![1604608213149,107003070172,19317299916,510955352]
    | 18 => ![1736394826408,109888119938,24079596114,406413912]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118901821309,19346231419,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 155837848, 96372540, 200339273, 200339273, 200339273, 200339273, 96372540, 96372540, 96372540, 96372540, 70722064, 143815982, 139745719, 166528777, 182896826],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 2472732, 4112599, 1868620, 1868620, 1868620, 1868620, 4112599, 4112599, 4112599, 4112599, 5675414, 2689447, 2778791, 2294771, 2079200]⟩,
⟨66736,118901821309,19346231419,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 143815982, 139745719, 166454040, 182896826],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 2492824, 4144141, 1868620, 1868620, 1868620, 1868620, 4144141, 4144141, 4144141, 4144141, 5706075, 2689447, 2778791, 2296015, 2079200]⟩,
⟨66736,118901821309,19346231419,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 143815982, 139745719, 166454040, 182896826],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 2492824, 4144141, 1868620, 1868620, 1868620, 1868620, 4144141, 4144141, 4144141, 4144141, 5706075, 2689447, 2778791, 2296015, 2079200]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 103936882, 116263772, 116263772, 180306660, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 78533092, 143815982, 139745719, 168043795, 182896826],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3792967, 3371924, 3371924, 2110471, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5093205, 2689447, 2778791, 2269552, 2079200]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 103936882, 118791706, 118791706, 181822828, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 79017089, 143815982, 139745719, 168137670, 182896826],[3301175, 3301175, 3301175, 3301175, 3301175, 3301175, 3301175, 3792967, 3301175, 3301175, 2092167, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5059739, 2689447, 2778791, 2267990, 2079200]⟩,
⟨53272,106357917379,14750672421,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 175452703, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 76983593, 143815982, 139745719, 167743256, 182896826],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 2169072, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5200344, 2689447, 2778791, 2274555, 2079200]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 127240336, 127240336, 186890028, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80634660, 143815982, 139745719, 168451412, 182896826],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3792967, 3064722, 3064722, 2030991, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 4950129, 2689447, 2778791, 2262767, 2079200]⟩,
⟨51784,106260227800,12176495281,0,0,0,0,[113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 103936882, 113993085, 113993085, 178944779, 110662224, 217462104, 217462104, 217462104, 217462104, 110662224, 110662224, 110662224, 110662224, 78098347, 143815982, 142734137, 167959472, 184142797],[3443462, 3443462, 3443462, 3443462, 3443462, 3443462, 3443462, 3792967, 3443462, 3443462, 2126913, 3559227, 1717743, 1717743, 1717743, 1717743, 3559227, 3559227, 3559227, 3559227, 5123265, 2689447, 2713194, 2270956, 2064158]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 128697654, 128697654, 200339273, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 84927979, 143815982, 139745719, 169284140, 182896826],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3792967, 3023936, 3023936, 1868620, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 4694893, 2689447, 2778791, 2248906, 2079200]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 103936882, 120829392, 120829392, 183044962, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 79407223, 143815982, 139745719, 168213340, 182896826],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3792967, 3244146, 3244146, 2077412, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5032764, 2689447, 2778791, 2266730, 2079200]⟩,
⟨48940,108726077475,11586754993,0,0,0,0,[135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 124866953, 135287768, 135287768, 191716602, 109193898, 205107456, 205107456, 205107456, 205107456, 109193898, 109193898, 109193898, 109193898, 82175417, 144672404, 140577902, 168750256, 183680927],[2876646, 2876646, 2876646, 2876646, 2876646, 2876646, 2876646, 3131146, 2876646, 2876646, 1972721, 3610259, 1819441, 1819441, 1819441, 1819441, 3610259, 3610259, 3610259, 3610259, 4858532, 2670647, 2760525, 2257793, 2069734]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 113693081, 130519585, 130519585, 188856808, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 81262503, 143815982, 139745719, 168573188, 182896826],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3453889, 2981311, 2981311, 2007246, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 4912804, 2689447, 2778791, 2260740, 2079200]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 170456466, 120767914, 232518984, 232518984, 202924354, 232518984, 120767914, 120767914, 120767914, 120767914, 83314867, 147734096, 145361989, 168971262, 184980205],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 2229391, 3245866, 1593803, 1593803, 1837411, 1593803, 3245866, 3245866, 3245866, 3245866, 4790792, 2607626, 2655511, 2254114, 2054048]⟩,
⟨65075,124237575935,22635523880,0,0,0,0,[131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 121172708, 131285217, 131285217, 189316009, 117075954, 202924354, 222565047, 202924354, 222565047, 117075954, 117075954, 117075954, 117075954, 81409091, 147807990, 143624745, 168601620, 184674271],[2964505, 2964505, 2964505, 2964505, 2964505, 2964505, 2964505, 3234537, 2964505, 2964505, 2001703, 3349194, 1837411, 1675738, 1837411, 1675738, 3349194, 3349194, 3349194, 3349194, 4904089, 2606396, 2693644, 2260267, 2057742]⟩]
private theorem success : checkAll pk2_4_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_4_4_0_0 lg mn ≤ 120941126515003818 := by decide +kernel
theorem cert : Cert pk2_4_4_0_0 ![5000000000000,1490000000000,0,0] 120941126515003818 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_4_4_0_0 120941126515003818 ≤ 123470967414323863 := by decide +kernel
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
  | none => ![1935070114444,114512319441,19693250699,451236915]
  | some i => match i.val with
    | 1 => ![440467644163,117236758972,19723257915,406356398]
    | 3 => ![440467644163,117236758972,19723257915,406356398]
    | 4 => ![440467644163,117236758972,19723257915,406356398]
    | 5 => ![1873480705224,113975738742,19693250699,455933335]
    | 7 => ![1889593395424,113975738742,19693250699,451420667]
    | 9 => ![1726134268583,113975738742,21654509617,497199729]
    | 10 => ![2050184311284,116180657944,20516101799,422638499]
    | 12 => ![1986492671064,115257582050,23134699553,428910459]
    | 13 => ![2457788362824,113981311523,19693250699,451236915]
    | 15 => ![1967954966364,114988914675,19693250699,451236915]
    | 16 => ![2173320668583,118870584595,23697239169,387872723]
    | 17 => ![2124119610024,117252190462,21255953099,398683869]
    | 18 => ![2448001567104,123403284524,26734008417,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,117235978969,19722182203,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998932, 97998932, 97998932, 97998932, 70336738, 143815982, 139745719, 166454040, 182896826],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 2428954, 4043876, 1799473, 1799473, 1799473, 1799473, 4043876, 4043876, 4043876, 4043876, 5706075, 2689447, 2778791, 2296015, 2079200]⟩,
⟨66736,117235978969,19722182203,135946601,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 143815982, 139745719, 166454040, 182896826],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 2428954, 4043876, 1799473, 1799473, 1799473, 1799473, 4043875, 4043875, 4043875, 4043875, 5706075, 2689447, 2778791, 2296015, 2079200]⟩,
⟨66736,117235978969,19722182203,135946601,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998933, 97998932, 97998933, 97998933, 70336738, 143815982, 139745719, 166454040, 182896826],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 2428954, 4043876, 1799473, 1799473, 1799473, 1799473, 4043875, 4043876, 4043875, 4043875, 5706075, 2689447, 2778791, 2296015, 2079200]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 143815982, 139745719, 168504603, 182896826],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 1974296, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4933826, 2689447, 2778791, 2261882, 2079200]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 192372173, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81159827, 143815982, 139745719, 168553273, 182896826],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 1964806, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4918908, 2689447, 2778791, 2261072, 2079200]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 220786988, 220786988, 220786988, 220786988, 114034434, 114034434, 114034434, 114034434, 78614206, 143815982, 142058879, 168059528, 184225608],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 2061080, 3442025, 1690375, 1690375, 1690375, 1690375, 3442025, 3442025, 3442025, 3442025, 5087596, 2689447, 2728016, 2269291, 2063158]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619601, 138619601, 138619601, 138619601, 200206639, 113445200, 202924354, 213093011, 213093011, 213093011, 113445200, 113445200, 113445200, 113445200, 83660776, 144814589, 140716063, 169038354, 183811105],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 1870221, 3462504, 1837411, 1753708, 1753708, 1753708, 3462504, 3462504, 3462504, 3462504, 4770227, 2667526, 2757492, 2252997, 2068163]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 197099425, 121889339, 230788266, 230788266, 230788266, 230788266, 121889339, 121889339, 121889339, 121889339, 82668879, 145379891, 143804386, 168845967, 184876504],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 1907734, 3214481, 1608049, 1608049, 1608049, 1608049, 3214481, 3214481, 3214481, 3214481, 4829195, 2655118, 2689701, 2256200, 2055300]⟩,
⟨46746,113980531520,7958377465,0,0,0,0,[127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 170456466, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 90008562, 143815982, 139745719, 170269563, 182896826],[3048888, 3048888, 3048888, 3048888, 3048888, 3048888, 3048888, 3048888, 3048888, 3048888, 2229391, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4420110, 2689447, 2778791, 2232502, 2079200]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 196195050, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82380181, 143815982, 139745719, 168789972, 182896826],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 1918653, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4846358, 2689447, 2778791, 2257132, 2079200]⟩,
⟨48940,118869804592,9476748001,0,0,0,0,[146945236, 146945236, 146945236, 146945236, 146945236, 146945236, 146945236, 146945236, 146945236, 146945236, 206213866, 124889220, 234589210, 234589210, 234589210, 234589210, 124889220, 124889220, 124889220, 124889220, 85578426, 148675557, 144467758, 169410299, 185343574],[2620757, 2620757, 2620757, 2620757, 2620757, 2620757, 2620757, 2620757, 2620757, 2620757, 1810333, 3130523, 1576762, 1576762, 1576762, 1576762, 3130523, 3130523, 3130523, 3130523, 4656224, 2591955, 2675140, 2246806, 2049661]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 170456466, 116106534, 218092003, 218092003, 218092003, 218092003, 116106534, 116106534, 116106534, 116106534, 84812197, 145712466, 141588528, 169261683, 184633162],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2229391, 3376325, 1712558, 1712558, 1712558, 1712558, 3376325, 3376325, 3376325, 3376325, 4701776, 2647817, 2738341, 2249280, 2058238]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 219614242, 135812850, 250671240, 255107921, 250671240, 255107921, 135812850, 135812850, 135812850, 135812850, 89856145, 152041687, 148048854, 170240001, 186030276],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 1700028, 2865121, 1444382, 1421658, 1444382, 1421658, 2865121, 2865121, 2865121, 2865121, 4427805, 2535922, 2602387, 2232995, 2041371]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 194590757, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81868052, 143815982, 139745719, 168690640, 182896826],[2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 1938021, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4876804, 2689447, 2778791, 2258785, 2079200]⟩]
private theorem success : checkAll pk2_5_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_5_0_0_0 lg mn ≤ 122805590767921264 := by decide +kernel
theorem cert : Cert pk2_5_0_0_0 ![5000000000000,1490000000000,0,0] 122805590767921264 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_5_0_0_0 122805590767921264 ≤ 125252441854193519 := by decide +kernel
end pk2_5_0_0_0_v
end
end Band78A1.Early80

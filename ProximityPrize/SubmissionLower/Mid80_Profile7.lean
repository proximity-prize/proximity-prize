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
![1838083975962,426548330080,0,371456520],
![6101699898751,0,76056596084,1106292762],
![0,0,0,159057570],
![42442277363392,641809871734,53087202272,0],
![17341332898281,216065042369,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1676771753706,114003092920,19819699683,513091060]
  | some i => match i.val with
    | 1 => ![440573235202,116725540303,19849714373,406453776]
    | 3 => ![440573235202,116725540303,19849714373,406453924]
    | 4 => ![440573235202,116725540303,19849714373,406453924]
    | 5 => ![1873930529158,114003092920,19819699683,456042760]
    | 7 => ![1890047086404,114003092920,19819699683,451529008]
    | 9 => ![1726548419613,114003092920,21028524781,497319271]
    | 10 => ![2050676544083,116208541302,20521026461,424496079]
    | 12 => ![1986969705725,115285243870,23140234318,429013398]
    | 13 => ![2037411428680,114056074321,19819699683,449775125]
    | 15 => ![1968427132981,115016512015,19819699683,449775125]
    | 16 => ![2275013619677,119996517104,22765593850,371113597]
    | 17 => ![2124629256156,117280330988,21261054425,398779151]
    | 18 => ![2448588944905,123432901313,28577017857,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2862858,100334165,3946129,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199362, 123599381, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,116696752892,19843875872,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199363, 123599381, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066590, 3167367, 2410798, 2169861]⟩,
⟨66736,116696752892,19843875872,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 127199362, 123599381, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 127199362, 123599381, 161643121, 175429710],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 2514549, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5160671, 3066591, 3167367, 2376657, 2169861]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 127199362, 123599381, 161691791, 175429710],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 2501461, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5143316, 3066591, 3167367, 2375847, 2169861]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 127199362, 125024915, 161198045, 176758492],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 2638331, 3748711, 1841925, 1841925, 1841925, 1841925, 3748711, 3748711, 3748711, 3748711, 5319374, 3066591, 3127461, 2384067, 2153815]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619601, 138619601, 138619601, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 161981780, 106025487, 199155982, 199155982, 199155982, 199155982, 106025487, 106025487, 106025487, 106025487, 80326816, 128050282, 124426218, 162176872, 176208775],[2804170, 2804170, 2804170, 2804171, 2804170, 2804170, 2804170, 2804170, 2804170, 2804170, 2371018, 3721253, 1883349, 1883349, 1883349, 1883349, 3721253, 3721253, 3721253, 3721253, 4970348, 3042770, 3144221, 2367770, 2160453]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115445983, 216851237, 216851237, 216851237, 216851237, 115445983, 115445983, 115445983, 115445983, 79334919, 129001832, 127514541, 161984485, 177409389],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2422753, 3395611, 1723177, 1723177, 1723177, 1723177, 3395611, 3395611, 3395611, 3395611, 5038949, 3016133, 3057767, 2370973, 2145955]⟩,
⟨46746,114027927428,7948159370,0,0,0,0,[128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 161334797, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 80120283, 127199362, 123599381, 162136813, 175429710],[3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 2381790, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 4984632, 3066591, 3167367, 2368437, 2169861]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 127199362, 123599381, 161928489, 175429710],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2437811, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5058916, 3066591, 3167367, 2371906, 2169861]⟩,
⟨48940,119966944847,9248530741,0,0,0,0,[153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 172923486, 114098680, 214320492, 214320492, 214320492, 214320492, 114098680, 114098680, 114098680, 114098680, 83819669, 130774005, 127072854, 162854341, 178129326],[2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2200125, 3440602, 1744014, 1744014, 1744014, 1744014, 3440602, 3440602, 3440602, 3440602, 4761902, 2976427, 3070132, 2356490, 2137261]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 165588722, 108686821, 204154974, 204154974, 204154974, 204154974, 108686821, 108686821, 108686821, 108686821, 81478237, 128948160, 125298683, 162400200, 177030831],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2310963, 3628736, 1827711, 1827711, 1827711, 1827711, 3628736, 3628736, 3628736, 3628736, 4901132, 3017635, 3119798, 2364052, 2150526]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134998067, 251394156, 251394156, 202924354, 202924354, 134998067, 134998067, 134998067, 134998067, 86522185, 135816729, 133924304, 163378518, 178563160],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2097893, 2883684, 1441019, 1441019, 1837843, 1837843, 2883684, 2883684, 2883684, 2883684, 4601200, 2865710, 2907260, 2347763, 2132022]⟩,
⟨45067,113974958739,10048144943,0,0,0,0,[113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 143745129, 103503336, 194418429, 170456466, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74505242, 127199362, 123599381, 161047726, 175429710],[3466810, 3466810, 3466810, 3466810, 3466810, 3466810, 3466810, 3466810, 3466810, 3466810, 2691635, 3812184, 1940558, 2229916, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5375647, 3066591, 3167367, 2386570, 2169861]⟩]
private theorem success : checkAll pk2_29_1_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_1_1_0 lg mn ≤ 116690714384250810 := by decide +kernel
theorem cert : Cert pk2_29_1_1_0 ![5000000000000,1490000000000,0,0] 116690714384250810 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_1_1_0 116690714384250810 ≤ 119037146042182236 := by decide +kernel
end pk2_29_1_1_0_v

namespace pk2_29_21_0_0_v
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
![1497799101449,99947784615,3275587393,0],
![0,0,5604199291,574801328],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1902356554800,389708289699,0,1520950998],
![4479647004648,0,73836660327,0],
![0,0,0,159057570],
![42327724823549,690624231849,28019628710,0],
![16794677047302,203507425382,23215128593,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394656572137,103737251800,18836491138,512730741]
  | some i => match i.val with
    | 1 => ![440573141268,121082151245,18866505302,406453803]
    | 3 => ![415824980404,121082151245,18866505302,430989624]
    | 4 => ![415824980404,121082151245,18866505302,430989624]
    | 5 => ![1429690464133,104146371613,18836491138,499165210]
    | 7 => ![1449139939988,104190400524,18836491138,498229626]
    | 9 => ![1330170143648,103834964826,18836491138,539711695]
    | 10 => ![1564668535118,106286510445,18836491138,461853867]
    | 12 => ![1446596438783,104414422482,20940898917,493469248]
    | 13 => ![1850920711916,103933758200,18836491138,503683106]
    | 15 => ![1485833502930,105036546413,18836491138,480249528]
    | 16 => ![1651897621335,108055570230,19886586800,428946190]
    | 17 => ![1604993373317,107028750909,19321936217,441344474]
    | 18 => ![1736811673727,109914493087,24997981888,406507706]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 118315194, 89557786, 187224499, 187224499, 187224499, 187224499, 89557786, 89557786, 89557786, 89557786, 67388104, 123213798, 119726616, 154422962, 169722927],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 3315291, 4443914, 2027430, 2027430, 2027430, 2027430, 4443914, 4443914, 4443914, 4443914, 5969679, 3178161, 3275780, 2496871, 2242129]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 123213798, 119726616, 154348225, 169722927],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 3349081, 4490054, 2027430, 2027430, 2027430, 2027430, 4490054, 4490054, 4490054, 4490054, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002778, 123213798, 119726616, 154348225, 169722927],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 3349081, 4490054, 2027430, 2027430, 2027430, 2027430, 4490054, 4490054, 4490054, 4490054, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 142784005, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75199132, 123213798, 119726616, 155937980, 169722927],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3676658, 3372718, 3372718, 2712738, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5324983, 3178161, 3275780, 2471647, 2242129]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 143732625, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75501954, 123213798, 119726616, 155996715, 169722927],[3366396, 3366396, 3366396, 3366396, 3366396, 3366396, 3366396, 3625909, 3328442, 3328442, 2691910, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5304040, 3178161, 3275780, 2470669, 2242129]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 137930049, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 73649633, 123213798, 119726616, 155637441, 169722927],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 2819310, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5443745, 3178161, 3275780, 2476650, 2242129]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 149367373, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 77300700, 123213798, 119726616, 156345597, 169722927],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3339808, 3065443, 3065443, 2581046, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5179637, 3178161, 3275780, 2464860, 2242129]⟩,
⟨51784,104388589030,12594097761,0,0,0,0,[117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 108577229, 117638579, 117638579, 143608567, 107242667, 201442306, 201442306, 201442306, 201442306, 107242667, 107242667, 107242667, 107242667, 75462352, 123887122, 122208025, 155989033, 171080942],[3334232, 3334232, 3334232, 3334232, 3334232, 3334232, 3334232, 3632546, 3334232, 3334232, 2694634, 3678940, 1855740, 1855740, 1855740, 1855740, 3678940, 3678940, 3678940, 3678940, 5306779, 3159312, 3206316, 2470797, 2222375]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240337, 127240337, 149367373, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 81757553, 123213798, 119726616, 157210043, 169722927],[3403244, 3403244, 3403244, 3403244, 3403244, 3403244, 3403244, 3704069, 3065443, 3065443, 2581046, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 4884523, 3178161, 3275780, 2450467, 2242129]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 145522308, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 76073263, 123213798, 119726616, 156107525, 169722927],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3530167, 3244909, 3244909, 2652616, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5264528, 3178161, 3275780, 2468824, 2242129]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 153621836, 103449891, 194318038, 194318038, 194318038, 194318038, 103449891, 103449891, 103449891, 103449891, 78658826, 124487881, 120964639, 156609018, 170889420],[2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 3156529, 2898267, 2898267, 2510210, 3814443, 1941771, 1941771, 1941771, 1941771, 3814443, 3814443, 3814443, 3814443, 5085708, 3142495, 3241123, 2460474, 2224688]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 120466049, 130519585, 130519585, 151334154, 101419261, 190503747, 190503747, 190503747, 190503747, 101419261, 101419261, 101419261, 101419261, 77928543, 123802790, 120298937, 156467373, 170262181],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3255081, 2982013, 2982013, 2548299, 3900267, 1987831, 1987831, 1987831, 1987831, 3900267, 3900267, 3900267, 3900267, 5136215, 3161673, 3259759, 2462832, 2233151]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 157763386, 119417795, 228848452, 228848452, 228848452, 228848452, 119417795, 119417795, 119417795, 119417795, 79980907, 129289351, 126991173, 156865447, 171806306],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 2441254, 3284425, 1624399, 1624399, 1624399, 1624399, 3284425, 3284425, 3284425, 3284425, 4994272, 3009024, 3072418, 2456204, 2213616]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 141075285, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 74653668, 123213798, 119726616, 155832182, 169722927],[3464376, 3464376, 3464376, 3464376, 3464376, 3464376, 3464376, 3793860, 3464376, 3464376, 2750254, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5363834, 3178161, 3275780, 2473408, 2242129]⟩]
private theorem success : checkAll pk2_29_21_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_21_0_0 lg mn ≤ 108873964047120088 := by decide +kernel
theorem cert : Cert pk2_29_21_0_0 ![5000000000000,1490000000000,0,0] 108873964047120088 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_21_0_0 108873964047120088 ≤ 111248996714067984 := by decide +kernel
end pk2_29_21_0_0_v

namespace pk2_29_21_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166028648799,0,0,511370068],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,192317659],
![112529034166,15411819789,0,0],
![0,0,0,0],
![0,0,0,0],
![1606208902162,99877384408,7827125521,0],
![0,0,0,538781510],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1978075671509,221578185422,76645417271,1542666203],
![4479647004648,165448880368,0,0],
![42327724823549,0,0,0],
![0,691218346674,27225130984,0],
![16794677047302,202913310557,24009626318,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036282504737,93910452978,17080395357,526398269]
  | some i => match i.val with
    | 1 => ![440573468958,128863432287,17110409519,407732388]
    | 3 => ![440573468958,128863432287,17110409519,407732388]
    | 4 => ![440573468958,128863432287,17110409519,407732388]
    | 5 => ![973087188980,93910452978,17080395357,561149459]
    | 7 => ![1042728796496,95649598152,18505322793,522853410]
    | 9 => ![917969357935,95239754594,17104643415,597924739]
    | 10 => ![1065086339039,99442754131,18893720690,510559060]
    | 12 => ![849808473277,97546207873,20535159255,648210777]
    | 13 => ![1235055916169,93910452978,17080395357,504112642]
    | 15 => ![995723882083,93910452978,17080395357,548701448]
    | 16 => ![966603809603,93921492850,17080395357,565409477]
    | 17 => ![1076814967374,93910452978,17105172986,504112642]
    | 18 => ![1025337790205,93910452978,21048162923,532416653]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002778, 123213798, 119726616, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 3464368, 4641252, 2266637, 2266637, 2266637, 2266637, 4641252, 4641252, 4641252, 4641252, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,128831732481,17105228294,135946601,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 123213798, 119726616, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 3464368, 4641252, 2266637, 2266637, 2266637, 2266637, 4641252, 4641252, 4641252, 4641252, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,128831732481,17105228294,135946601,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 123213798, 119726616, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 3464368, 4641252, 2266637, 2266637, 2266637, 2266637, 4641252, 4641252, 4641252, 4641252, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 131289819, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72708836, 123213798, 119726616, 155454965, 169722927],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3397523, 3397523, 2965102, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5518623, 3178161, 3275780, 2479689, 2242129]⟩,
⟨49888,95625867753,13980298324,0,0,0,0,[111447301, 111447301, 111447301, 111447301, 111447301, 111447301, 111447301, 86710217, 123474458, 123474458, 134686486, 94698049, 177878768, 177878768, 177878768, 177878768, 94698049, 94698049, 94698049, 94698049, 73793133, 124943064, 121406940, 155665274, 170812982],[3532773, 3532773, 3532773, 3532773, 3532773, 3532773, 3532773, 4590019, 3170864, 3170864, 2890525, 4184339, 2140287, 2140287, 2140287, 2140287, 4184339, 4184339, 4184339, 4184339, 5432324, 3129753, 3228742, 2476187, 2225611]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 128601524, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 71850668, 123213798, 119726616, 155288516, 169722927],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 3027339, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5586924, 3178161, 3275780, 2482460, 2242129]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 135776939, 95997898, 180320376, 180320376, 180320376, 180320376, 95997898, 95997898, 95997898, 95997898, 74141231, 125381605, 121833069, 155732791, 170868862],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 2866583, 4129401, 2110802, 2110802, 2110802, 2110802, 4129401, 4129401, 4129401, 4129401, 5404619, 3117476, 3216813, 2475063, 2224936]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 125277070, 94827526, 191590608, 191590608, 191590608, 191590608, 94827526, 94827526, 94827526, 94827526, 70789423, 126625636, 123800044, 155082678, 170330797],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 3120403, 4178867, 1974706, 1974706, 1974706, 1974706, 4178867, 4178867, 4178867, 4178867, 5671389, 3082651, 3161750, 2485887, 2232008]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 144066968, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 76787606, 123213798, 119726616, 156246078, 169722927],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3911828, 3397523, 3397523, 2684569, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5215123, 3178161, 3275780, 2466517, 2242129]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 132393890, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 73061282, 123213798, 119726616, 155523325, 169722927],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3397523, 3397523, 2940861, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5490572, 3178161, 3275780, 2478550, 2242129]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 130973597, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72607890, 123213798, 119726616, 155435386, 169722927],[3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 4929779, 3398629, 3398629, 2972045, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5526657, 3178161, 3275780, 2480015, 2242129]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 136348997, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74323846, 123213798, 119726616, 155768210, 169722927],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3397523, 3397523, 2854023, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5390085, 3178161, 3275780, 2474473, 2242129]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 133838269, 101307860, 195056021, 195056021, 195056021, 195056021, 101307860, 101307860, 101307860, 101307860, 73522362, 123213798, 124404856, 155612755, 170769515],[3597389, 3597389, 3597389, 3597389, 3597389, 3597389, 3597389, 4667638, 3222898, 3222898, 2909149, 3904976, 1932859, 1932859, 1932859, 1932859, 3904976, 3904976, 3904976, 3904976, 5453875, 3178161, 3144819, 2477061, 2226136]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 134372083, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 73692768, 123213798, 119726616, 155645807, 169722927],[3556724, 3556724, 3556724, 3556724, 3556724, 3556724, 3556724, 4618790, 3397523, 3397523, 2897428, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5440312, 3178161, 3275780, 2476511, 2242129]⟩]
private theorem success : checkAll pk2_29_21_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_21_5_0 lg mn ≤ 102232290351034746 := by decide +kernel
theorem cert : Cert pk2_29_21_5_0 ![5000000000000,1490000000000,0,0] 102232290351034746 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_21_5_0 102232290351034746 ≤ 104578722008966172 := by decide +kernel
end pk2_29_21_5_0_v

namespace pk2_29_24_0_0_v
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
![722334130087,20758722799,7444246683,26761518],
![0,52501310051,0,637463993],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219713069153,274670394111,0,373090468],
![4093671169651,125962328740,67885959930,1321588350],
![42880160894602,0,0,166499371],
![0,901925822097,35192701767,0],
![16794677047302,0,22429495866,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935534585468,114539802398,19835291205,459022105]
  | some i => match i.val with
    | 1 => ![440573468957,117533265476,19865305369,406453924]
    | 3 => ![440573468957,117533265476,19865305369,406453924]
    | 4 => ![440573468957,117533265476,19865305369,406453924]
    | 5 => ![1873930394790,114539802398,19835291205,459022105]
    | 7 => ![1890046952035,114539802398,19835291205,459022105]
    | 9 => ![1726548253272,114539802398,21031481122,497319115]
    | 10 => ![2050676409715,116208541302,20521026242,430046163]
    | 12 => ![1961769092728,116337649659,23444989272,434548890]
    | 13 => ![2458214041058,114539802398,19835291205,459022105]
    | 15 => ![1968426998613,115016512015,19835291205,459022105]
    | 16 => ![2275428752984,120004736550,22769737664,371044465]
    | 17 => ![2124629121787,117280330988,21261054206,398779488]
    | 18 => ![2448589101496,123432901313,28577003956,342200828]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,114511539438,11967905564,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 115463910, 112196064, 156398788, 169722927],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3082557, 4040436, 2169015, 2169015, 2169015, 2169015, 4040436, 4040436, 4040436, 4040436, 5339917, 3395109, 3506743, 2463974, 2242129]⟩,
⟨49888,114511539438,9888752721,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 115463910, 112196064, 156447458, 169722927],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3060552, 4040436, 2155859, 2155859, 2155859, 2155859, 4040436, 4040436, 4040436, 4040436, 5322563, 3395109, 3506743, 2463164, 2242129]⟩,
⟨53272,114511539438,13031783651,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102844, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 115463910, 113606328, 155953712, 171051708],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3283786, 4040436, 2311822, 2311822, 2311822, 2311822, 4040436, 4040436, 4040436, 4040436, 5520240, 3395109, 3457717, 2471385, 2222728]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 116295914, 113004520, 156932539, 170484672],[2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804170, 2804170, 2804170, 2878163, 3936207, 2024740, 2024740, 2024740, 2024740, 3936207, 3936207, 3936207, 3936207, 5149595, 3371818, 3478638, 2455087, 2229575]⟩,
⟨51784,116308955319,9934410107,0,0,0,0,[132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 130913186, 111085450, 181437355, 181437355, 181437355, 181437355, 111085450, 111085450, 111085450, 111085450, 76350822, 117251545, 116452154, 156664049, 171639619],[2936123, 2936123, 2936123, 2936123, 2936123, 2936123, 2936123, 2936123, 2936123, 2936123, 2973371, 3545352, 2097314, 2097314, 2097314, 2097314, 3545352, 3545352, 3545352, 3545352, 5245332, 3345067, 3367444, 2459558, 2215629]⟩,
⟨46746,114511539438,7843897342,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 155126578, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 115463910, 112196064, 158163252, 169722927],[2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2485156, 4040436, 2063056, 2063056, 2063056, 2063056, 4040436, 4040436, 4040436, 4040436, 4746403, 3395109, 3506743, 2434596, 2242129]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 115463910, 112196064, 156684156, 169722927],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2966241, 4040436, 2091879, 2091879, 2091879, 2091879, 4040436, 4040436, 4040436, 4040436, 5238162, 3395109, 3506743, 2459223, 2242129]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 119024677, 115656054, 157611262, 172423580],[2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2637485, 3629771, 1841279, 1841279, 1841279, 1841279, 3629771, 3629771, 3629771, 3629771, 4915632, 3295430, 3389730, 2443787, 2206162]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 138856464, 103230260, 192446234, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 117193791, 113876986, 157155867, 171306728],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2798970, 3823726, 1964374, 1964374, 1964374, 1964374, 3823726, 3823726, 3823726, 3823726, 5069962, 3346683, 3448309, 2451369, 2219649]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 214344946, 129541505, 129541505, 129541505, 129541505, 83930453, 124306490, 122502606, 158134185, 172856377],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2492973, 3003488, 1743813, 1743813, 1743813, 1743813, 3003488, 3003488, 3003488, 3003488, 4755314, 3147573, 3198070, 2435080, 2200935]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 129633641, 98102844, 179663987, 179663987, 179663987, 179663987, 98102844, 98102844, 98102844, 98102844, 75942360, 115463910, 112196064, 156584825, 169722927],[2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 3001465, 4040436, 2118729, 2118729, 2118729, 2118729, 4040436, 4040436, 4040436, 4040436, 5273581, 3395109, 3506743, 2460877, 2242129]⟩]
private theorem success : checkAll pk2_29_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_0_0 lg mn ≤ 113914803864659809 := by decide +kernel
theorem cert : Cert pk2_29_24_0_0 ![5000000000000,1490000000000,0,0] 113914803864659809 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_0_0 113914803864659809 ≤ 116361667262449069 := by decide +kernel
end pk2_29_24_0_0_v

namespace pk2_29_24_16_0_v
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
![722334130087,73260032848,0,26761518],
![0,0,7444246683,637463993],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219713069153,400632722850,67885959930,1694678817],
![4093671169651,0,0,0],
![0,0,0,166499371],
![40792185222082,715472647641,29995782918,0],
![16137207159945,186453174458,21449162205,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935534601449,114539802398,19835291230,459022105]
  | some i => match i.val with
    | 1 => ![440573480002,116656456417,19865305369,406453776]
    | 3 => ![440573480002,116656456417,19865305369,406453924]
    | 4 => ![440573480002,116656456417,19865305369,406453924]
    | 5 => ![1873930410771,114539802398,19835291230,459022105]
    | 7 => ![1890046968016,114539802398,19835291230,459022105]
    | 9 => ![1726548264317,114539802398,21744458244,497318467]
    | 10 => ![2050676425696,116208541302,20521026267,430046163]
    | 12 => ![1961769103773,116337649659,23444973134,434548890]
    | 13 => ![2458214057039,114539802398,19835291230,459022105]
    | 15 => ![1968427014594,115016512015,19835291230,459022105]
    | 16 => ![2275428764029,120004736550,22769737664,371044465]
    | 17 => ![2124629137768,117280330988,21261054231,398779488]
    | 18 => ![2448589112541,123432901313,28576987818,342200828]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411047, 115463910, 112196064, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨53888,114511539438,11967905564,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 115463910, 112196064, 150093361, 162860960],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3082557, 4040436, 2169015, 2169015, 2169015, 2169015, 4040436, 4040436, 4040436, 4040436, 5339917, 3395109, 3506743, 2568959, 2356380]⟩,
⟨49888,114511539438,9888752721,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 115463910, 112196064, 150142031, 162860960],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3060552, 4040436, 2155859, 2155859, 2155859, 2155859, 4040436, 4040436, 4040436, 4040436, 5322563, 3395109, 3506743, 2568148, 2356380]⟩,
⟨53272,114511539438,13031783651,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102844, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 115463911, 114447311, 149648285, 164189741],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3283786, 4040436, 2311822, 2311822, 2311822, 2311822, 4040436, 4040436, 4040436, 4040436, 5520240, 3395109, 3428482, 2576369, 2334256]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 116295914, 113004520, 150627112, 163622705],[2804171, 2804171, 2804171, 2804171, 2804170, 2804170, 2804170, 2804170, 2804170, 2804170, 2878163, 3936207, 2024740, 2024740, 2024740, 2024740, 3936207, 3936207, 3936207, 3936207, 5149595, 3371818, 3478638, 2560072, 2343697]⟩,
⟨51784,116308955319,9934410107,0,0,0,0,[132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 130913186, 111085450, 181437355, 181437355, 181437355, 181437355, 111085450, 111085450, 111085450, 111085450, 76350822, 117251545, 116452154, 150358622, 164777652],[2936123, 2936123, 2936123, 2936123, 2936123, 2936123, 2936123, 2936123, 2936123, 2936123, 2973371, 3545352, 2097314, 2097314, 2097314, 2097314, 3545352, 3545352, 3545352, 3545352, 5245332, 3345067, 3367444, 2564542, 2324467]⟩,
⟨46746,114511539438,7843897342,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 133987366, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 115463910, 112196064, 151857825, 162860960],[2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2905875, 4040436, 2063056, 2063056, 2063056, 2063056, 4040436, 4040436, 4040436, 4040436, 4746403, 3395109, 3506743, 2539580, 2356380]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059793, 133059793, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 115463910, 112196064, 150378729, 162860960],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2966241, 4040436, 2091879, 2091879, 2091879, 2091879, 4040436, 4040436, 4040436, 4040436, 5238162, 3395109, 3506743, 2564207, 2356380]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 119024677, 115656054, 151305835, 165561613],[2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2637485, 3629771, 1841279, 1841279, 1841279, 1841279, 3629771, 3629771, 3629771, 3629771, 4915632, 3295430, 3389730, 2548771, 2311415]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 143618593, 138856464, 103230260, 192446234, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 117193791, 113876986, 150850440, 164444761],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2798970, 3823726, 1964374, 1964374, 1964374, 1964374, 3823726, 3823726, 3823726, 3823726, 5069962, 3346683, 3448309, 2556353, 2330010]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 202924354, 129541505, 129541505, 129541505, 129541505, 83930453, 124306490, 122502606, 151828758, 165994410],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2492973, 3003488, 1743813, 1743813, 1743813, 1837843, 3003488, 3003488, 3003488, 3003488, 4755314, 3147573, 3198070, 2540064, 2304209]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 129633641, 98102844, 179663987, 179663987, 179663987, 179663987, 98102844, 98102844, 98102844, 98102844, 75942360, 115463910, 112196064, 150279398, 162860960],[2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 3001465, 4040436, 2118729, 2118729, 2118729, 2118729, 4040436, 4040436, 4040436, 4040436, 5273581, 3395109, 3506743, 2565861, 2356380]⟩]
private theorem success : checkAll pk2_29_24_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_16_0 lg mn ≤ 111754424200788558 := by decide +kernel
theorem cert : Cert pk2_29_24_16_0 ![5000000000000,1490000000000,0,0] 111754424200788558 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_16_0 111754424200788558 ≤ 114201287598577818 := by decide +kernel
end pk2_29_24_16_0_v

namespace pk2_29_24_24_0_v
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
![148149444229,49852164459,0,738093167],
![0,0,5696107394,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,322812803925,0,2145677112],
![3491344688469,95062506893,59656605098,0],
![41655117377370,0,0,0],
![0,908091102520,61422439242,0],
![16137207159945,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935534601450,114539802398,19835291231,465618615]
  | some i => match i.val with
    | 1 => ![440573480003,116656456417,19865305369,406453924]
    | 3 => ![440573480003,116656456417,19865305369,406453924]
    | 4 => ![440573480003,116656456417,19865305369,406453924]
    | 5 => ![1873930410772,114539802398,19835291231,465618615]
    | 7 => ![1890046968017,114539802398,19835291231,465618615]
    | 9 => ![1726548264318,114539802398,21744458020,497318467]
    | 10 => ![2050676425697,116208541302,20521026268,430998196]
    | 12 => ![1934081260286,117493912513,23779838174,440630485]
    | 13 => ![2458214057040,114539802398,19835291231,465618615]
    | 15 => ![1968427014595,115016512015,19835291231,465618615]
    | 16 => ![2275428764030,120004736550,22769737664,371044465]
    | 17 => ![2124629137769,117280330988,21261054232,398779497]
    | 18 => ![2448589112542,123432901313,28577007059,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 100432974, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 100432974, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 100432974, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,114511539438,11967905564,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816083, 91816083, 91816083, 91816083, 70925659, 103358207, 100432974, 150093361, 162860960],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 4018410, 4329874, 2846612, 2846612, 2846612, 2846612, 4329874, 4329874, 4329874, 4329874, 5660546, 3818318, 3941953, 2568959, 2356380]⟩,
⟨49888,114511539438,9888752721,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816083, 91816083, 91816083, 71176589, 103358207, 100432974, 150142031, 162860960],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3985187, 4329874, 2822693, 2822693, 2822693, 2822693, 4329874, 4329874, 4329874, 4329874, 5640574, 3818318, 3941953, 2568148, 2356380]⟩,
⟨53272,114511539438,13031783651,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816082, 91816082, 91816082, 91816082, 68630968, 103949432, 102684221, 149648285, 164189741],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 4349086, 4329874, 3079899, 3079899, 3079899, 3079899, 4329874, 4329874, 4329874, 4329874, 5856888, 3793424, 3846804, 2576369, 2334256]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 104190210, 101241430, 150627112, 163622705],[2804171, 2804171, 2804171, 2804171, 2804170, 2804170, 2804170, 2804170, 2804170, 2804170, 3678876, 4205341, 2593256, 2593256, 2593256, 2593256, 4205341, 4205341, 4205341, 4205341, 5441524, 3785054, 3907783, 2560072, 2343697]⟩,
⟨51784,117464940737,9676485135,0,0,0,0,[130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 101557746, 103936882, 140752582, 140752582, 140752582, 140752582, 103936882, 103936882, 103936882, 103936882, 71862190, 108144529, 105083834, 150275009, 164708449],[2977215, 2977215, 2977215, 2977215, 2977215, 2977215, 2977215, 2977215, 2977215, 2977215, 3894414, 3793860, 2757339, 2757339, 2757339, 2757339, 3793860, 3793860, 3793860, 3793860, 5586007, 3647588, 3753988, 2565934, 2325620]⟩,
⟨46746,114511539438,7843897342,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 127121557, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80022767, 103358207, 100432974, 151857825, 162860960],[2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 3068769, 4329874, 2205657, 2205657, 2205657, 2205657, 4329874, 4329874, 4329874, 4329874, 4991377, 3818318, 3941953, 2539580, 2356380]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059793, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 103358207, 100432974, 150378729, 162860960],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 3823614, 4329874, 2706365, 2706365, 2706365, 2706365, 4329874, 4329874, 4329874, 4329874, 5543446, 3818318, 3941953, 2564207, 2356380]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 106918973, 103892964, 151305835, 165561613],[2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 3318335, 3860072, 2340302, 2340302, 2340302, 2340302, 3860072, 3860072, 3860072, 3860072, 5188202, 3690193, 3795716, 2548771, 2311415]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 143618593, 143618593, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 105088087, 102113896, 150850440, 164444761],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 3553487, 4089435, 2510023, 2510023, 2510023, 2510023, 4089435, 4089435, 4089435, 4089435, 5350585, 3753840, 3870909, 2556353, 2330010]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 117876509, 175531767, 175531767, 175531767, 175531767, 117876509, 117876509, 117876509, 117876509, 79872907, 113964939, 110739516, 151828758, 165994410],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 3081910, 3327571, 2168628, 2168628, 2168628, 2168628, 3327571, 3327571, 3327571, 3327571, 5001741, 3445251, 3557378, 2540064, 2304209]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 101628620, 91816082, 140850808, 140850808, 140850808, 140850808, 91816082, 91816082, 91816082, 91816082, 71884814, 103358207, 100432974, 150279398, 162860960],[2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 3891419, 4329874, 2755182, 2755182, 2755182, 2755182, 4329874, 4329874, 4329874, 4329874, 5584207, 3818318, 3941953, 2565861, 2356380]⟩]
private theorem success : checkAll pk2_29_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_24_0 lg mn ≤ 109411257659247918 := by decide +kernel
theorem cert : Cert pk2_29_24_24_0 ![5000000000000,1490000000000,0,0] 109411257659247918 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_24_0 109411257659247918 ≤ 111858121057037178 := by decide +kernel
end pk2_29_24_24_0_v

namespace pk2_29_24_8_0_v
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
![148149444229,44529156684,5696107394,177215679],
![0,5323007777,0,560877489],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,322812803925,61202868042,392811355],
![3491344688470,95055939620,0,1687528391],
![0,0,0,0],
![43743093049890,908097669792,43623932943,0],
![16794677047302,0,22429495866,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935534585468,114539802398,19835291205,465618615]
  | some i => match i.val with
    | 1 => ![440573468957,116668983848,19865305369,406549862]
    | 3 => ![440573468957,116668983848,19865305369,406549862]
    | 4 => ![440573468957,116668983848,19865305369,406549862]
    | 5 => ![1873930394790,114539802398,19835291205,465618615]
    | 7 => ![1890046952035,114539802398,19835291205,465618615]
    | 9 => ![1726548253272,114539802398,21744474356,497319209]
    | 10 => ![2050676409715,116208541302,20521026242,430998196]
    | 12 => ![1934081249240,117493912513,23779834549,440630485]
    | 13 => ![2458214041058,114539802398,19835291205,465618615]
    | 15 => ![1968426998613,115016512015,19835291205,465618615]
    | 16 => ![2275428752984,120004736550,22769738126,371044465]
    | 17 => ![2124629121787,117280330988,21261054206,398778898]
    | 18 => ![2448589101496,123432901313,28577007521,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358207, 102255960, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3864904, 2498116, 2242129]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 102255960, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3864904, 2498116, 2242129]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 102255960, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3864904, 2498116, 2242129]⟩,
⟨53888,114511539438,11967905564,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 103936882, 102255960, 156398788, 169722927],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 4018410, 4329874, 2846612, 2846612, 2846612, 2846612, 4329874, 4329874, 4329874, 4329874, 5660546, 3793860, 3864904, 2463974, 2242129]⟩,
⟨49888,114511539438,9888752721,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 103936882, 102255960, 156447458, 169722927],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3985187, 4329874, 2822693, 2822693, 2822693, 2822693, 4329874, 4329874, 4329874, 4329874, 5640574, 3793860, 3864904, 2463164, 2242129]⟩,
⟨53272,114511539438,13031783651,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 103936882, 104507207, 155953712, 171051708],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 4349086, 4329874, 3079899, 3079899, 3079899, 3079899, 4329874, 4329874, 4329874, 4329874, 5856888, 3793860, 3774034, 2471385, 2222728]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 106066292, 103064416, 156932539, 170484672],[2804171, 2804171, 2804171, 2804171, 2804170, 2804170, 2804170, 2804170, 2804170, 2804170, 3678876, 4205341, 2593256, 2593256, 2593256, 2593256, 4205341, 4205341, 4205341, 4205341, 5441524, 3719835, 3830735, 2455087, 2229575]⟩,
⟨51784,117464940737,9676485135,0,0,0,0,[130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 101557746, 103936882, 140752582, 140752582, 140752582, 140752582, 103936882, 103936882, 103936882, 103936882, 71862190, 109582461, 106906820, 156580436, 171570416],[2977215, 2977215, 2977215, 2977215, 2977215, 2977215, 2977215, 2977215, 2977215, 2977215, 3894414, 3793860, 2757339, 2757339, 2757339, 2757339, 3793860, 3793860, 3793860, 3793860, 5586007, 3597601, 3690615, 2460950, 2216464]⟩,
⟨46746,114511539438,7843897342,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 127121557, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80022767, 103936882, 102255960, 158163252, 169722927],[2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 3068769, 4329874, 2205657, 2205657, 2205657, 2205657, 4329874, 4329874, 4329874, 4329874, 4991377, 3793860, 3864904, 2434596, 2242129]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 104847918, 102255960, 156684156, 169722927],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 3823614, 4329874, 2706365, 2706365, 2706365, 2706365, 4329874, 4329874, 4329874, 4329874, 5543446, 3762190, 3864904, 2459223, 2242129]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 108795056, 105715950, 157611262, 172423580],[2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 3318335, 3860072, 2340302, 2340302, 2340302, 2340302, 3860072, 3860072, 3860072, 3860072, 5188202, 3624974, 3732014, 2443787, 2206162]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618593, 143618593, 143618592, 143618592, 143618593, 143618593, 143618592, 143618593, 143618593, 143618593, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 106964169, 103936882, 157155867, 171306728],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 3553487, 4089435, 2510023, 2510023, 2510023, 2510023, 4089435, 4089435, 4089435, 4089435, 5350585, 3688621, 3793860, 2451369, 2219649]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 117876509, 175531767, 175531767, 175531767, 175531767, 117876509, 117876509, 117876509, 117876509, 79872907, 115841022, 112562502, 158134185, 172856377],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 3081910, 3327571, 2168628, 2168628, 2168628, 2168628, 3327571, 3327571, 3327571, 3327571, 5001741, 3384552, 3494004, 2435080, 2200935]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 101628620, 91816082, 140850808, 140850808, 140850808, 140850808, 91816082, 91816082, 91816082, 91816082, 71884814, 103936882, 102255960, 156584825, 169722927],[2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 3891419, 4329874, 2755182, 2755182, 2755182, 2755182, 4329874, 4329874, 4329874, 4329874, 5584207, 3793860, 3864904, 2460877, 2242129]⟩]
private theorem success : checkAll pk2_29_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_8_0 lg mn ≤ 111505099359844055 := by decide +kernel
theorem cert : Cert pk2_29_24_8_0 ![5000000000000,1490000000000,0,0] 111505099359844055 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_8_0 111505099359844055 ≤ 113951962757633315 := by decide +kernel
end pk2_29_24_8_0_v

namespace pk2_29_25_0_0_v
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
![722334130087,74449314684,3129354197,26761518],
![0,0,4314892487,637463993],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219713069153,273481112276,67885959930,373090468],
![4093671169651,127151610576,0,1321588350],
![42880160894602,0,0,166499371],
![0,901925822097,35192701767,0],
![16794677047302,0,22429495866,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812878544721,113350520563,19835291204,473140862]
  | some i => match i.val with
    | 1 => ![440573468958,117533265476,19865305369,406453924]
    | 3 => ![440573468958,117533265476,19865305369,406453924]
    | 4 => ![440573468958,117533265476,19865305369,406453924]
    | 5 => ![1873930394790,113866803464,19835291204,459022105]
    | 7 => ![1890046952035,114003092920,19835291204,459022105]
    | 9 => ![1726548253272,113350520563,21031481121,497319115]
    | 10 => ![2050676409715,116208541302,20521026241,430046163]
    | 12 => ![1986969539384,115285243870,23140220416,429013398]
    | 13 => ![2458214041058,113776861566,19835291204,459022105]
    | 15 => ![1968426998613,115016512015,19835291204,459022105]
    | 16 => ![2275428752984,120004736550,22769737663,371044465]
    | 17 => ![2124629121787,117280330988,21261054205,398779488]
    | 18 => ![2448589101496,123432901313,28577003955,342200828]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772199, 80772199, 80772199, 80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 126672092, 126672092, 126672093, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 115463910, 112196064, 156398788, 169722927],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3082557, 4040436, 2169015, 2169015, 2169015, 2169015, 4040436, 4040436, 4040436, 4040436, 5339917, 3395109, 3506743, 2463974, 2242129]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761529, 127761528, 127761528, 127761529, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 115463910, 112196064, 156447458, 169722927],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3060552, 4040436, 2155859, 2155859, 2155859, 2155859, 4040436, 4040436, 4040436, 4040436, 5322563, 3395109, 3506743, 2463164, 2242129]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102845, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 115463911, 113606328, 155953712, 171051708],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3283786, 4040436, 2311822, 2311822, 2311822, 2311822, 4040436, 4040436, 4040436, 4040436, 5520240, 3395109, 3457717, 2471385, 2222728]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619600, 138619600, 138619601, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 116295914, 113004520, 156932539, 170484672],[2804171, 2804171, 2804171, 2804171, 2804171, 2804170, 2804171, 2804171, 2804171, 2804170, 2878163, 3936207, 2024740, 2024740, 2024740, 2024740, 3936207, 3936207, 3936207, 3936207, 5149595, 3371818, 3478638, 2455087, 2229575]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 132142308, 109989421, 183140840, 183140840, 183140840, 183140840, 109989421, 109989421, 109989421, 109989421, 76743187, 117387643, 116092843, 156740152, 171702605],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2946385, 3583453, 2076743, 2076743, 2076743, 2076743, 3583453, 3583453, 3583453, 3583453, 5218195, 3341257, 3377503, 2458291, 2214868]⟩,
⟨46746,113748781668,8008340471,0,0,0,0,[125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 155126578, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 115463910, 112196064, 158163252, 169722927],[3101477, 3101477, 3101477, 3101477, 3101477, 3101477, 3101477, 3101477, 3101477, 3101477, 2485156, 4040436, 2063056, 2063056, 2063056, 2063056, 4040436, 4040436, 4040436, 4040436, 4746403, 3395109, 3506743, 2434596, 2242129]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 115463910, 112196064, 156684156, 169722927],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2966241, 4040436, 2091879, 2091879, 2091879, 2091879, 4040436, 4040436, 4040436, 4040436, 5238162, 3395109, 3506743, 2459223, 2242129]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 119024677, 115656054, 157611262, 172423580],[2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2637485, 3629771, 1841279, 1841279, 1841279, 1841279, 3629771, 3629771, 3629771, 3629771, 4915632, 3295430, 3389730, 2443787, 2206162]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 138856464, 103230260, 170456466, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 117193791, 113876986, 157155867, 171306728],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2798970, 3823726, 2229916, 1964374, 1964374, 1964374, 3823726, 3823726, 3823726, 3823726, 5069962, 3346683, 3448309, 2451369, 2219649]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 202924354, 129541505, 129541505, 129541505, 129541505, 83930453, 125489016, 122502606, 158134185, 172856377],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2492973, 3003488, 1743813, 1743813, 1743813, 1837843, 3003488, 3003488, 3003488, 3003488, 4755314, 3114469, 3198070, 2435080, 2200935]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 123651271, 98102844, 171372803, 171372803, 171372803, 171372803, 98102844, 98102844, 98102844, 98102844, 74032646, 115463910, 112196064, 156214419, 169722927],[3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3165915, 4040436, 2218851, 2218851, 2218851, 2218851, 4040436, 4040436, 4040436, 4040436, 5413261, 3395109, 3506743, 2467044, 2242129]⟩]
private theorem success : checkAll pk2_29_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_0_0 lg mn ≤ 113011245622920460 := by decide +kernel
theorem cert : Cert pk2_29_25_0_0 ![5000000000000,1490000000000,0,0] 113011245622920460 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_0_0 113011245622920460 ≤ 115386278289868356 := by decide +kernel
end pk2_29_25_0_0_v

namespace pk2_29_25_16_0_v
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
![722334130087,74449314684,114116315,26761518],
![0,0,7330130370,637463993],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219713069153,273481112276,0,373090468],
![4093671169650,127151610576,67885959930,1488087720],
![40792185222082,0,0,0],
![0,901925822097,51444945122,0],
![16137207159945,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812878560703,113350520563,19835291230,473140862]
  | some i => match i.val with
    | 1 => ![440573480004,117533265476,19865305369,406453924]
    | 3 => ![440573480004,117533265476,19865305369,406453924]
    | 4 => ![440573480004,117533265476,19865305369,406453924]
    | 5 => ![1873930410772,113866803464,19835291230,459022105]
    | 7 => ![1890046968017,114003092920,19835291230,459022105]
    | 9 => ![1726548264318,113350520563,21031481147,497319115]
    | 10 => ![2050676425697,116208541302,20521026267,430046163]
    | 12 => ![1986969550430,115285243870,23140204278,429013398]
    | 13 => ![2040603494634,113776861566,19835291230,459022105]
    | 15 => ![1968427014595,115016512015,19835291230,459022105]
    | 16 => ![2275428764030,120004736550,22769737663,371044465]
    | 17 => ![2124629137769,117280330988,21261054231,398779244]
    | 18 => ![2448589112542,123432901313,28576987817,342200828]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 126672093, 126672093, 126672093, 126672093, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 115463910, 112196064, 150093361, 162860960],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3082557, 4040436, 2169015, 2169015, 2169015, 2169015, 4040436, 4040436, 4040436, 4040436, 5339917, 3395109, 3506743, 2568959, 2356380]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761529, 127761528, 127761528, 127761529, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 115463910, 112196064, 150142031, 162860960],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3060552, 4040436, 2155859, 2155859, 2155859, 2155859, 4040436, 4040436, 4040436, 4040436, 5322563, 3395109, 3506743, 2568148, 2356380]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102845, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 115463910, 113606328, 149648285, 164189741],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3283786, 4040436, 2311822, 2311822, 2311822, 2311822, 4040436, 4040436, 4040436, 4040436, 5520240, 3395109, 3457717, 2576369, 2334256]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619600, 138619601, 138619601, 138619601, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 116295914, 113004520, 150627112, 163622705],[2804171, 2804171, 2804171, 2804171, 2804170, 2804171, 2804171, 2804170, 2804170, 2804170, 2878163, 3936207, 2024740, 2024740, 2024740, 2024740, 3936207, 3936207, 3936207, 3936207, 5149595, 3371818, 3478638, 2560072, 2343697]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 132142308, 109989421, 183140840, 183140840, 183140840, 183140840, 109989421, 109989421, 109989421, 109989421, 76743187, 117387643, 116092843, 150434725, 164840638],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2946385, 3583453, 2076743, 2076743, 2076743, 2076743, 3583453, 3583453, 3583453, 3583453, 5218195, 3341257, 3377503, 2563275, 2323419]⟩,
⟨46746,113748781668,8008340471,0,0,0,0,[125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 134758237, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 77578254, 115463910, 112196064, 150596693, 162860960],[3101477, 3101477, 3101477, 3101477, 3101477, 3101477, 3101477, 3101477, 3101477, 3101477, 2888950, 4040436, 2063056, 2063056, 2063056, 2063056, 4040436, 4040436, 4040436, 4040436, 5160441, 3395109, 3506743, 2560578, 2356380]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793, 133059792, 133059793, 133059793, 133059793, 133059792, 133059792, 133059792, 133059792, 133059793, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 115463910, 112196064, 150378729, 162860960],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2966241, 4040436, 2091879, 2091879, 2091879, 2091879, 4040436, 4040436, 4040436, 4040436, 5238162, 3395109, 3506743, 2564207, 2356380]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 119024677, 115656054, 151305835, 165561613],[2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2637485, 3629771, 1841279, 1841279, 1841279, 1841279, 3629771, 3629771, 3629771, 3629771, 4915632, 3295430, 3389730, 2548771, 2311415]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 138856464, 103230260, 192446234, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 117193791, 113876986, 150850440, 164444761],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2798970, 3823726, 1964374, 1964374, 1964374, 1964374, 3823726, 3823726, 3823726, 3823726, 5069962, 3346683, 3448309, 2556353, 2330010]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 202924354, 129541505, 129541505, 129541505, 129541505, 83930453, 125489016, 122502606, 151828758, 165994410],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2492973, 3003488, 1743813, 1743813, 1743813, 1837843, 3003488, 3003488, 3003488, 3003488, 4755314, 3114469, 3198070, 2540064, 2304209]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 123651271, 98102844, 171372803, 171372803, 171372803, 171372803, 98102844, 98102844, 98102844, 98102844, 74032646, 115463910, 112196064, 149908992, 162860960],[3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3165915, 4040436, 2218851, 2218851, 2218851, 2218851, 4040436, 4040436, 4040436, 4040436, 5413261, 3395109, 3506743, 2572028, 2356380]⟩]
private theorem success : checkAll pk2_29_25_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_16_0 lg mn ≤ 110967872550807994 := by decide +kernel
theorem cert : Cert pk2_29_25_16_0 ![5000000000000,1490000000000,0,0] 110967872550807994 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_16_0 110967872550807994 ≤ 113342905217755890 := by decide +kernel
end pk2_29_25_16_0_v

namespace pk2_29_25_1_0_v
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
![722334130087,20758722799,3129354197,26761518],
![0,51755418924,4314892487,637463993],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219713069153,400632722850,0,374465803],
![4093671169650,0,67885959930,1320213016],
![42880160894602,0,0,166499371],
![0,901925822097,57622197632,0],
![16794677047302,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1676771950478,115285693525,19835291205,513091599]
  | some i => match i.val with
    | 1 => ![440573468959,116656456417,19865305369,406453924]
    | 3 => ![440573468959,116656456417,19865305369,406453924]
    | 4 => ![440573468959,116656456417,19865305369,406453776]
    | 5 => ![1873930394791,115285693525,19835291205,459022105]
    | 7 => ![1890046952036,115285693525,19835291205,459022105]
    | 9 => ![1726548253273,115285693525,21031481122,497318467]
    | 10 => ![2050676409716,116208541302,20521026242,430046163]
    | 12 => ![1938787368330,117297390307,23722923511,439596901]
    | 13 => ![2458214041059,115285693525,19835291205,459022105]
    | 15 => ![1968426998614,115285693525,19835291205,459022105]
    | 16 => ![2275428752985,120004736550,22769737663,371044465]
    | 17 => ![2124629121788,117280330988,21261054206,398779487]
    | 18 => ![2448589101497,123432901313,28577003955,342200828]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463911, 112196064, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,115257251594,11802480993,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 115463910, 112196064, 156398788, 169722927],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3082557, 4040436, 2169015, 2169015, 2169015, 2169015, 4040436, 4040436, 4040436, 4040436, 5339917, 3395109, 3506743, 2463974, 2242129]⟩,
⟨49888,115257251594,9727195571,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 115463910, 112196064, 156447458, 169722927],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3060552, 4040436, 2155859, 2155859, 2155859, 2155859, 4040436, 4040436, 4040436, 4040436, 5322563, 3395109, 3506743, 2463164, 2242129]⟩,
⟨53272,115257251594,12874577904,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102844, 165537144, 165537144, 165537144, 165537144, 98102844, 98102844, 98102844, 98102844, 72688514, 115463910, 113606328, 155953712, 171051708],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3283786, 4040436, 2311822, 2311822, 2311822, 2311822, 4040436, 4040436, 4040436, 4040436, 5520240, 3395109, 3457717, 2471385, 2222728]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 116295914, 113004520, 156932539, 170484672],[2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2878163, 3936207, 2024740, 2024740, 2024740, 2024740, 3936207, 3936207, 3936207, 3936207, 5149595, 3371818, 3478638, 2455087, 2229575]⟩,
⟨51784,117268465685,9720322904,0,0,0,0,[131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 129792289, 112084973, 179883863, 179883863, 179883863, 179883863, 112084973, 112084973, 112084973, 112084973, 75993005, 117464179, 116779828, 156594648, 171582178],[2970231, 2970231, 2970231, 2970231, 2970231, 2970231, 2970231, 2970231, 2970231, 2970231, 2997981, 3510605, 2116074, 2116074, 2116074, 2116074, 3510605, 3510605, 3510605, 3510605, 5270079, 3339114, 3358272, 2460713, 2216322]⟩,
⟨46746,115257251594,7683129082,0,0,0,0,[133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 155126578, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 115463910, 112196064, 158163252, 169722927],[2905875, 2905875, 2905875, 2905875, 2905875, 2905875, 2905875, 2905875, 2905875, 2905875, 2485156, 4040436, 2063056, 2063056, 2063056, 2063056, 4040436, 4040436, 4040436, 4040436, 4746403, 3395109, 3506743, 2434596, 2242129]⟩,
⟨49416,115257251594,9566948544,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 115463910, 112196064, 156684156, 169722927],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2966241, 4040436, 2091879, 2091879, 2091879, 2091879, 4040436, 4040436, 4040436, 4040436, 5238162, 3395109, 3506743, 2459223, 2242129]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 119024677, 115656054, 157611262, 172423580],[2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2637485, 3629771, 1841279, 1841279, 1841279, 1841279, 3629771, 3629771, 3629771, 3629771, 4915632, 3295430, 3389730, 2443787, 2206162]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618592, 138856464, 103230260, 170456466, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 117193791, 113876986, 157155867, 171306728],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2798970, 3823726, 2229916, 1964374, 1964374, 1964374, 3823726, 3823726, 3823726, 3823726, 5069962, 3346683, 3448309, 2451369, 2219649]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 214344946, 129541505, 129541505, 129541505, 129541505, 83930453, 123564836, 122502606, 158134185, 172856377],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2492973, 3003488, 1743813, 1743813, 1743813, 1743813, 3003488, 3003488, 3003488, 3003488, 4755314, 3168334, 3198070, 2435080, 2200935]⟩,
⟨45067,115257251594,9803442845,0,0,0,0,[113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 117012871, 98102844, 162172403, 162172403, 162172403, 162172403, 98102844, 98102845, 98102845, 98102845, 71913510, 115463910, 112196064, 155803394, 169722927],[3466810, 3466810, 3466810, 3466810, 3466810, 3466810, 3466810, 3466810, 3466810, 3466810, 3351748, 4040436, 2367844, 2367844, 2367844, 2367844, 4040436, 4040436, 4040436, 4040436, 5581923, 3395109, 3506743, 2473887, 2242129]⟩]
private theorem success : checkAll pk2_29_25_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_1_0 lg mn ≤ 112847215162475606 := by decide +kernel
theorem cert : Cert pk2_29_25_1_0 ![5000000000000,1490000000000,0,0] 112847215162475606 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_1_0 112847215162475606 ≤ 115193646820407032 := by decide +kernel
end pk2_29_25_1_0_v

namespace pk2_29_25_24_0_v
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
![148149444229,44529156684,5696107394,177215679],
![0,6512289612,0,560877489],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,417875310816,0,1956310222],
![3491344688469,0,59656605098,0],
![0,0,0,189366891],
![41655117377370,720448646227,39973277038,0],
![16137207159945,187642456294,21449162205,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812878560703,113350520563,19835291230,473140862]
  | some i => match i.val with
    | 1 => ![440573480003,116668983848,19865305369,406549862]
    | 3 => ![440573480003,116668983848,19865305369,406549862]
    | 4 => ![440573480003,116668983848,19865305369,406549862]
    | 5 => ![1873930410772,113866803464,19835291230,465618615]
    | 7 => ![1890046968017,114003092920,19835291230,465618615]
    | 9 => ![1726548264318,113350520563,21744458020,497318467]
    | 10 => ![2050676425697,116208541302,20521026267,430998196]
    | 12 => ![1986969550430,115285243870,23140223624,429013398]
    | 13 => ![2458214057040,113577677984,19835291230,465618615]
    | 15 => ![1968427014595,115016512015,19835291230,465618615]
    | 16 => ![2275428764030,120004736550,22769737664,371044465]
    | 17 => ![2124629137769,117280330988,21261054231,398779497]
    | 18 => ![2448589112542,123432901313,27719404563,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358207, 100432974, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 100432974, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 126672093, 126672093, 126672093, 126672093, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 103358207, 100432974, 150093361, 162860960],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 4018410, 4329874, 2846612, 2846612, 2846612, 2846612, 4329874, 4329874, 4329874, 4329874, 5660546, 3818318, 3941953, 2568959, 2356380]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 103358207, 100432974, 150142031, 162860960],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3985187, 4329874, 2822693, 2822693, 2822693, 2822693, 4329874, 4329874, 4329874, 4329874, 5640574, 3818318, 3941953, 2568148, 2356380]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816083, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 103949432, 102684221, 149648285, 164189741],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 4349086, 4329874, 3079899, 3079899, 3079899, 3079899, 4329874, 4329874, 4329874, 4329874, 5856888, 3793424, 3846804, 2576369, 2334256]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619600, 138619600, 138619600, 138619600, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 104190210, 101241430, 150627112, 163622705],[2804171, 2804171, 2804171, 2804171, 2804170, 2804170, 2804171, 2804171, 2804171, 2804171, 3678876, 4205341, 2593256, 2593256, 2593256, 2593256, 4205341, 4205341, 4205341, 4205341, 5441524, 3785054, 3907783, 2560072, 2343697]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 104137287, 100254897, 144327661, 144327661, 144327661, 144327661, 100254897, 100254897, 100254897, 100254897, 72685641, 107368484, 104329753, 150434725, 164840638],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 3786893, 3949479, 2678845, 2678845, 2678845, 2678845, 3949479, 3949479, 3949479, 3949479, 5520469, 3674566, 3780203, 2563275, 2323419]⟩,
⟨46746,113549645878,8051272203,0,0,0,0,[124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 127121557, 91816082, 170456466, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80022767, 103358207, 100432974, 151857825, 162860960],[3146048, 3146048, 3146048, 3146048, 3146048, 3146048, 3146048, 3146048, 3146048, 3146048, 3068769, 4329874, 2229916, 2205657, 2205657, 2205657, 4329874, 4329874, 4329874, 4329874, 4991377, 3818318, 3941953, 2539580, 2356380]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 103358207, 100432974, 150378729, 162860960],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 3823614, 4329874, 2706365, 2706365, 2706365, 2706365, 4329874, 4329874, 4329874, 4329874, 5543446, 3818318, 3941953, 2564207, 2356380]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 106918973, 103892964, 151305835, 165561613],[2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 3318335, 3860072, 2340302, 2340302, 2340302, 2340302, 3860072, 3860072, 3860072, 3860072, 5188202, 3690193, 3795716, 2548771, 2311415]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 143618593, 143618593, 143618593, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 105088087, 102113896, 150850440, 164444761],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 3553487, 4089435, 2510023, 2510023, 2510023, 2510023, 4089435, 4089435, 4089435, 4089435, 5350585, 3753840, 3870909, 2556353, 2330010]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 120170582, 175531767, 175531767, 175531767, 175531767, 120170582, 120170582, 120170582, 120170582, 79872907, 112924409, 109728435, 151828758, 165994410],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 3081910, 3263352, 2168628, 2168628, 2168628, 2168628, 3263352, 3263352, 3263352, 3263352, 5001741, 3481423, 3592526, 2540064, 2304209]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 95646250, 91816082, 132559624, 132559624, 132559624, 132559624, 91816082, 91816083, 91816083, 91816083, 69975100, 103358206, 100432974, 149908992, 162860960],[3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 4144264, 4329874, 2937222, 2937222, 2937222, 2937222, 4329874, 4329874, 4329874, 4329874, 5736201, 3818318, 3941953, 2572028, 2356380]⟩]
private theorem success : checkAll pk2_29_25_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_24_0 lg mn ≤ 108508711813772557 := by decide +kernel
theorem cert : Cert pk2_29_25_24_0 ![5000000000000,1490000000000,0,0] 108508711813772557 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_24_0 108508711813772557 ≤ 110883744480720453 := by decide +kernel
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
![0,3993350818,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,324142460883,0,396591322],
![3491344688469,93732849935,59656605098,1749085792],
![0,0,0,0],
![41655117377370,908091102520,61422439242,0],
![16137207159945,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1676771966459,115869459356,19835291231,513091504]
  | some i => match i.val with
    | 1 => ![440573480003,116668983848,19865305369,406453924]
    | 3 => ![440573480003,116668983848,19865305369,406453924]
    | 4 => ![440573480003,116668983848,19865305369,406453924]
    | 5 => ![1873930410772,115869459356,19835291231,465618615]
    | 7 => ![1890046968017,115869459356,19835291231,465618615]
    | 9 => ![1726548264318,115869459356,21744458020,497318467]
    | 10 => ![2050676425697,116208541302,20521026268,430998196]
    | 12 => ![1910346365278,118485118459,24066884001,445844000]
    | 13 => ![2458214057040,115869459356,19835291231,465618615]
    | 15 => ![1968427014595,115869459356,19835291231,465618615]
    | 16 => ![2275428764030,120004736550,22769737664,371044465]
    | 17 => ![2124629137769,117280330988,21261054232,398779496]
    | 18 => ![2448589112542,123432901313,28577007059,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 100432974, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 100432974, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 100432974, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,115840877355,11673012753,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 103358207, 100432974, 150093361, 162860960],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 4018410, 4329874, 2846612, 2846612, 2846612, 2846612, 4329874, 4329874, 4329874, 4329874, 5660546, 3818318, 3941953, 2568959, 2356380]⟩,
⟨49888,115840877355,9600754137,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 103358207, 100432974, 150142031, 162860960],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3985187, 4329874, 2822693, 2822693, 2822693, 2822693, 4329874, 4329874, 4329874, 4329874, 5640574, 3818318, 3941953, 2568148, 2356380]⟩,
⟨53272,115840877355,12751542060,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 103949432, 102684221, 149648285, 164189741],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 4349086, 4329874, 3079899, 3079899, 3079899, 3079899, 4329874, 4329874, 4329874, 4329874, 5856888, 3793424, 3846804, 2576369, 2334256]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619601, 138619601, 138619601, 138619601, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 104190210, 101241430, 150627112, 163622705],[2804171, 2804171, 2804171, 2804171, 2804170, 2804171, 2804170, 2804170, 2804170, 2804170, 3678876, 4205341, 2593256, 2593256, 2593256, 2593256, 4205341, 4205341, 4205341, 4205341, 5441524, 3785054, 3907783, 2560072, 2343697]⟩,
⟨51784,118455908850,9455379039,0,0,0,0,[129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 100400100, 102714410, 139148158, 139148158, 139148158, 139148158, 102714410, 102714410, 102714410, 102714410, 71492642, 108492802, 105422251, 150203332, 164649126],[3012441, 3012441, 3012441, 3012441, 3012441, 3012441, 3012441, 3012441, 3012441, 3012441, 3943342, 3845528, 2792566, 2792566, 2792566, 2792566, 3845528, 3845528, 3845528, 3845528, 5615420, 3635481, 3742224, 2567128, 2326607]⟩,
⟨46746,115840877355,7557305065,0,0,0,0,[133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 127121557, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816083, 91816082, 80022767, 103358207, 100432974, 151857825, 162860960],[2905875, 2905875, 2905875, 2905875, 2905875, 2905875, 2905875, 2905875, 2905875, 2905875, 3068769, 4329874, 2205657, 2205657, 2205657, 2205657, 4329874, 4329874, 4329874, 4329874, 4991377, 3818318, 3941953, 2539580, 2356380]⟩,
⟨49416,115840877355,9441236080,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 103358207, 100432974, 150378729, 162860960],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 3823614, 4329874, 2706365, 2706365, 2706365, 2706365, 4329874, 4329874, 4329874, 4329874, 5543446, 3818318, 3941953, 2564207, 2356380]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 106918973, 103892964, 151305835, 165561613],[2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 3318335, 3860072, 2340302, 2340302, 2340302, 2340302, 3860072, 3860072, 3860072, 3860072, 5188202, 3690193, 3795716, 2548771, 2311415]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 143618592, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 105088087, 102113896, 150850440, 164444761],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 3553487, 4089435, 2510023, 2510023, 2510023, 2510023, 4089435, 4089435, 4089435, 4089435, 5350585, 3753840, 3870909, 2556353, 2330010]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 115311658, 175531767, 175531767, 175531767, 175531767, 115311658, 115311658, 115311658, 115311658, 79872907, 113964939, 110739516, 151828758, 165994410],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 3081910, 3399371, 2168628, 2168628, 2168628, 2168628, 3399371, 3399371, 3399371, 3399371, 5001741, 3445251, 3557378, 2540064, 2304209]⟩,
⟨45067,115840877355,9692068561,0,0,0,0,[113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 89007851, 91816082, 123359224, 123359224, 123359224, 123359224, 91816082, 91816082, 91816082, 91816082, 67855964, 103358207, 100432974, 149497967, 162860960],[3466810, 3466810, 3466810, 3466810, 3466810, 3466810, 3466810, 3466810, 3466810, 3466810, 4471685, 4329874, 3174090, 3174090, 3174090, 3174090, 4329874, 4329874, 4329874, 4329874, 5927220, 3818318, 3941953, 2578872, 2356380]⟩]
private theorem success : checkAll pk2_29_25_25_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_25_0 lg mn ≤ 108461706032217717 := by decide +kernel
theorem cert : Cert pk2_29_25_25_0 ![5000000000000,1490000000000,0,0] 108461706032217717 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_25_0 108461706032217717 ≤ 110808137690149143 := by decide +kernel
end pk2_29_25_25_0_v

namespace pk2_29_25_8_0_v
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
![148149444229,51041446294,5696107394,177215679],
![0,0,0,560877489],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,417868743544,61202868042,392811355],
![3491344688469,0,0,1687528391],
![43743093049890,0,0,0],
![0,908097669792,43623932943,0],
![16794677047302,0,22429495866,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812878544722,113350520563,19835291205,473140862]
  | some i => match i.val with
    | 1 => ![440573468958,116656456417,19865305369,406549862]
    | 3 => ![440573468958,116656456417,19865305369,406549862]
    | 4 => ![440573468958,116656456417,19865305369,406549862]
    | 5 => ![1873930394791,113866803464,19835291205,465618615]
    | 7 => ![1890046952036,114003092920,19835291205,465618615]
    | 9 => ![1726548253273,113350520563,21744474356,497319209]
    | 10 => ![2050676409716,116208541302,20521026242,430998196]
    | 12 => ![1962559682425,116304630677,23418715564,434375097]
    | 13 => ![2458214041059,113577677984,19835291205,465618615]
    | 15 => ![1968426998614,115016512015,19835291205,465618615]
    | 16 => ![2275428752985,120004736550,22769738126,371044465]
    | 17 => ![2124629121788,117280330988,21261054206,398778898]
    | 18 => ![2448589101497,123432901313,28577007521,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 102255960, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3864904, 2498116, 2242129]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 102255960, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3864904, 2498116, 2242129]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 102255960, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3864904, 2498116, 2242129]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 104923546, 102255960, 156398788, 169722927],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 4018410, 4329874, 2846612, 2846612, 2846612, 2846612, 4329874, 4329874, 4329874, 4329874, 5660546, 3759560, 3864904, 2463974, 2242129]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 105184008, 102255960, 156447458, 169722927],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3985187, 4329874, 2822693, 2822693, 2822693, 2822693, 4329874, 4329874, 4329874, 4329874, 5640574, 3750506, 3864904, 2463164, 2242129]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816083, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 103936882, 104507207, 155953712, 171051708],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 4349086, 4329874, 3079899, 3079899, 3079899, 3079899, 4329874, 4329874, 4329874, 4329874, 5856888, 3793860, 3774034, 2471385, 2222728]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 106066292, 103064416, 156932539, 170484672],[2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 3678876, 4205341, 2593256, 2593256, 2593256, 2593256, 4205341, 4205341, 4205341, 4205341, 5441524, 3719835, 3830735, 2455087, 2229575]⟩,
⟨51784,116275944260,9941775577,0,0,0,0,[132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 102946729, 103936882, 142677623, 142677623, 142677623, 142677623, 103936882, 103936882, 103936882, 103936882, 72305586, 109582461, 106481071, 156666437, 171641595],[2934949, 2934949, 2934949, 2934949, 2934949, 2934949, 2934949, 2934949, 2934949, 2934949, 3835709, 3793860, 2715073, 2715073, 2715073, 2715073, 3793860, 3793860, 3793860, 3793860, 5550718, 3597601, 3705416, 2459518, 2215605]⟩,
⟨46746,113549645878,8051272203,0,0,0,0,[124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 127121557, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80022767, 104371001, 102255960, 158163252, 169722927],[3146048, 3146048, 3146048, 3146048, 3146048, 3146048, 3146048, 3146048, 3146048, 3146048, 3068769, 4329874, 2205657, 2205657, 2205657, 2205657, 4329874, 4329874, 4329874, 4329874, 4991377, 3778769, 3864904, 2434596, 2242129]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 105234289, 102255960, 156684156, 169722927],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 3823614, 4329874, 2706365, 2706365, 2706365, 2706365, 4329874, 4329874, 4329874, 4329874, 5543446, 3748758, 3864904, 2459223, 2242129]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 108795056, 105715950, 157611262, 172423580],[2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 3318335, 3860072, 2340302, 2340302, 2340302, 2340302, 3860072, 3860072, 3860072, 3860072, 5188202, 3624974, 3732014, 2443787, 2206162]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 143618592, 143618593, 143618593, 143618593, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 106964169, 103936882, 157155867, 171306728],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 3553487, 4089435, 2510023, 2510023, 2510023, 2510023, 4089435, 4089435, 4089435, 4089435, 5350585, 3688621, 3793860, 2451369, 2219649]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 120170582, 175531767, 175531767, 175531767, 175531767, 120170582, 120170582, 120170582, 120170582, 79872907, 115841022, 112562502, 158134185, 172856377],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 3081910, 3263352, 2168628, 2168628, 2168628, 2168628, 3263352, 3263352, 3263352, 3263352, 5001741, 3384552, 3494004, 2435080, 2200935]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 95646250, 91816082, 132559624, 132559624, 132559624, 132559624, 91816082, 91816082, 91816082, 91816082, 69975100, 103936882, 102255960, 156214419, 169722927],[3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 4144264, 4329874, 2937222, 2937222, 2937222, 2937222, 4329874, 4329874, 4329874, 4329874, 5736201, 3793860, 3864904, 2467044, 2242129]⟩]
private theorem success : checkAll pk2_29_25_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_8_0 lg mn ≤ 110598863410955281 := by decide +kernel
theorem cert : Cert pk2_29_25_8_0 ![5000000000000,1490000000000,0,0] 110598863410955281 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_8_0 110598863410955281 ≤ 112973896077903177 := by decide +kernel
end pk2_29_25_8_0_v

namespace pk2_29_28_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166028648800,0,0,511370068],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112529034166,18423560647,0,192317659],
![0,0,0,0],
![0,0,0,0],
![536426603327,38936192360,4297055197,643353532],
![0,12997940764,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620792060182,417992563653,66502345728,1788500344],
![3491344688470,0,0,0],
![43743093049890,0,0,0],
![0,705564248197,64627665230,0],
![16794677047302,202533421596,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1038089649917,114676903879,19333311247,525407921]
  | some i => match i.val with
    | 1 => ![440573468957,127621712415,17390643458,407732240]
    | 3 => ![440573468957,127621712415,17390643458,407732388]
    | 4 => ![440573468957,127621712415,17390643458,407732388]
    | 5 => ![973087188980,93910452978,17360629295,593040277]
    | 7 => ![1059062682237,96241639197,18537111489,552139903]
    | 9 => ![917969357935,93910452978,17384877353,597924739]
    | 10 => ![1065086339039,95526751029,19760366028,510562663]
    | 12 => ![849808473277,94534467014,21201683707,648210777]
    | 13 => ![1234720803041,93910452978,17360629295,593040277]
    | 15 => ![995723882083,93910452978,17360629295,593040277]
    | 16 => ![953307567090,95494513766,17360629295,593040277]
    | 17 => ![1076814967374,93910452978,17360629295,593040277]
    | 18 => ![1021652505949,94054557343,21275032106,534443259]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127590310550,17385394993,135946600,2862858,100334165,3946129,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 103936882, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500917, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,127590310550,17385394993,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 103936882, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,127590310550,17385394993,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 103936882, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 103936882, 103936882, 155454965, 169722927],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3379230, 3379230, 5054315, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6090246, 3793860, 3793860, 2479689, 2242129]⟩,
⟨49888,96217766742,13852064510,0,0,0,0,[113193052, 113193052, 113193052, 113193052, 113193052, 113193052, 113193052, 87936174, 125220209, 125220209, 83306066, 82117321, 154247399, 154247399, 154247399, 154247399, 82117321, 82117321, 82117321, 82117321, 67398165, 108391996, 105324298, 155714599, 170853807],[3472084, 3472084, 3472084, 3472084, 3472084, 3472084, 3472084, 4525803, 3121994, 3121994, 4792443, 4863130, 2499794, 2499794, 2499794, 2499794, 4863130, 4863130, 4863130, 4863130, 5968766, 3638985, 3745629, 2475366, 2225118]⟩,
⟨53272,93887139874,17379673281,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 103936882, 103936882, 155288516, 169722927],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 5240239, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6172392, 3793860, 3793860, 2482460, 2242129]⟩,
⟨58946,95503050106,19754578322,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 86419532, 162328579, 162328579, 162328579, 162328579, 86419532, 86419532, 86419532, 86419532, 67491953, 107025778, 106734692, 155732791, 170868862],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 4774972, 4607305, 2365244, 2365244, 2365244, 2365244, 4607305, 4607305, 4607305, 4607305, 5960255, 3686480, 3696599, 2475063, 2224936]⟩,
⟨51784,94511004182,14797997359,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 88526750, 160188558, 160188558, 160188558, 160188558, 88526750, 88526750, 88526750, 88526750, 64140145, 105129431, 108465732, 155082678, 170330797],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 5487490, 4495980, 2400875, 2400875, 2400875, 2400875, 4495980, 4495980, 4495980, 4495980, 6281322, 3752403, 3636422, 2485887, 2232008]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101120587, 117270690, 117270690, 91873554, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70133112, 103936882, 103936882, 156245066, 169722927],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3912891, 3344531, 3344531, 4326972, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5723624, 3793860, 3793860, 2466534, 2242129]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 117270690, 117270690, 80216818, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66412004, 103936882, 103936882, 155523325, 169722927],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3344531, 3344531, 4977956, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6058261, 3793860, 3793860, 2478550, 2242129]⟩,
⟨48940,95470820578,14343994459,0,0,0,0,[101889930, 101889930, 101889930, 101889930, 101889930, 101889930, 101889930, 79998532, 113917088, 113917088, 78148031, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65751598, 106964169, 103936882, 155395233, 169722927],[3880375, 3880375, 3880375, 3880375, 3880375, 3880375, 3880375, 4993053, 3446914, 3446914, 5121035, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6118193, 3688621, 3793860, 2480683, 2242129]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 117270690, 117270690, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 103936882, 103936882, 155768210, 169722927],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3344531, 3344531, 4740956, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5943682, 3793860, 3793860, 2474473, 2242129]⟩,
⟨50132,94031209662,14329620120,0,0,0,0,[109194658, 109194658, 109194658, 109194658, 109194658, 109194658, 109194658, 85128293, 121221816, 121221816, 81481450, 91963606, 172742449, 172742449, 172742449, 172742449, 91963606, 91963606, 91963606, 91963606, 66815704, 104212278, 108552207, 155601626, 170760304],[3611082, 3611082, 3611082, 3611082, 3611082, 3611082, 3611082, 4684086, 3233924, 3233924, 4900941, 4322424, 2202311, 2202311, 2202311, 2202311, 4322424, 4322424, 4322424, 4322424, 6021625, 3784287, 3633416, 2477247, 2226247]⟩,
⟨57995,114648608022,19327585096,0,0,0,0,[110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 86362010, 122978615, 122978615, 82283143, 84883409, 159443160, 159443160, 159443160, 159443160, 84883409, 84883409, 84883409, 84883409, 67071624, 109325215, 106231105, 155651264, 170801387],[3550010, 3550010, 3550010, 3550010, 3550010, 3550010, 3550010, 4610725, 3184745, 3184745, 4853270, 4698648, 2413286, 2413286, 2413286, 2413286, 4698648, 4698648, 4698648, 4698648, 5998400, 3606544, 3714105, 2476420, 2225751]⟩]
private theorem success : checkAll pk2_29_28_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_12_0 lg mn ≤ 101731927589986453 := by decide +kernel
theorem cert : Cert pk2_29_28_12_0 ![5000000000000,1490000000000,0,0] 101731927589986453 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_12_0 101731927589986453 ≤ 104178790987775713 := by decide +kernel
end pk2_29_28_12_0_v

namespace pk2_29_28_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166028648800,0,0,511370068],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112529034166,18423560647,0,724954595],
![0,0,0,0],
![0,0,0,0],
![1082375150299,77326332864,182188617,0],
![0,0,5863005869,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335449187317,255993810640,71759674038,1655740438],
![4093671169650,142778400969,0,0],
![42880160894602,0,0,0],
![0,901925822097,33611737353,0],
![16794677047302,0,24010460280,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1038089649917,114676903879,19333311247,525408450]
  | some i => match i.val with
    | 1 => ![440573468957,127621712415,17390643458,407732388]
    | 3 => ![440573468957,127621712415,17390643458,407732388]
    | 4 => ![440573468957,127621712415,17390643458,407732388]
    | 5 => ![973087188980,93910452978,17360629294,593040806]
    | 7 => ![1048928720501,95665911631,18798926043,543040905]
    | 9 => ![917969357935,93910452978,17384877353,597924739]
    | 10 => ![1065086339039,95526751029,19760366028,510562344]
    | 12 => ![849808473277,94534467014,21201683353,648210777]
    | 13 => ![1234720803041,93910452978,17360629294,593040806]
    | 15 => ![995723882083,93910452978,17360629294,593040806]
    | 16 => ![953307567090,93910452978,17360629294,593040806]
    | 17 => ![1076814967374,93910452978,17360629294,593040806]
    | 18 => ![1025337790205,93910452978,21234485927,532416653]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127590310550,17385394993,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463911, 112196064, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,127590310550,17385394993,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,127590310550,17385394993,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833847, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 105740591, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70117104, 115463910, 112196064, 155454965, 169722927],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3379230, 3379230, 3731157, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5724899, 3395109, 3506743, 2479689, 2242129]⟩,
⟨49888,95642177318,13976764887,0,0,0,0,[112109950, 112109950, 112109950, 112109950, 112109950, 112109950, 112109950, 87175563, 124137107, 124137107, 109439650, 89345636, 167824911, 167824911, 167824911, 167824911, 89345636, 89345636, 89345636, 89345636, 71297932, 117209397, 113892150, 155683997, 170828478],[3509737, 3509737, 3509737, 3509737, 3509737, 3509737, 3509737, 4564213, 3152314, 3152314, 3602565, 4454627, 2273731, 2273731, 2273731, 2273731, 4454627, 4454627, 4454627, 4454627, 5630917, 3346246, 3447781, 2475875, 2225424]⟩,
⟨53272,93887139874,17379673281,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 103052297, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69258936, 115463911, 112196064, 155288516, 169722927],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 3831247, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5799900, 3395109, 3506743, 2482460, 2242129]⟩,
⟨58946,95503050106,19754578322,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 110227711, 92706294, 174137497, 174137497, 174137497, 174137497, 92706294, 92706294, 92706294, 92706294, 71549499, 117071027, 114993875, 155732791, 170868862],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 3575170, 4284920, 2185465, 2185465, 2185465, 2185465, 4284920, 4284920, 4284920, 4284920, 5610894, 3350120, 3409482, 2475063, 2224936]⟩,
⟨51784,94511004182,14797997359,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 99727843, 91308796, 184055884, 184055884, 184055884, 184055884, 91308796, 91308796, 91308796, 91308796, 68197691, 116084380, 116724914, 155082678, 170330797],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 3971755, 4355491, 2065694, 2065694, 2065694, 2065694, 4355491, 4355491, 4355491, 4355491, 5896208, 3377740, 3359809, 2485887, 2232008]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101120587, 117270690, 117270690, 118501399, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 74190658, 115463911, 112196064, 156245066, 169722927],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3912891, 3344531, 3344531, 3310079, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5400685, 3395109, 3506743, 2466534, 2242129]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 117270690, 117270690, 106844663, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70469550, 115463910, 112196064, 155523325, 169722927],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3344531, 3344531, 3692776, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5696847, 3395109, 3506743, 2478550, 2242129]⟩,
⟨48940,93887139874,14673417492,0,0,0,0,[101889930, 101889930, 101889930, 101889930, 101889930, 101889930, 101889930, 79998532, 113917088, 113917088, 104775875, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69809144, 115463911, 112196064, 155395233, 169722927],[3880375, 3880375, 3880375, 3880375, 3880375, 3880375, 3880375, 4993053, 3446914, 3446914, 3764694, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5749968, 3395109, 3506743, 2480683, 2242129]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 117270690, 117270690, 110799770, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 71732114, 115463910, 112196064, 155768210, 169722927],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3344531, 3344531, 3555283, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5596360, 3395109, 3506743, 2474473, 2242129]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 108289041, 98104553, 184277470, 184277470, 184277470, 170456466, 98104553, 98104553, 98104553, 98104553, 70930630, 115463910, 116763587, 155612755, 170769515],[3597389, 3597389, 3597389, 3597389, 3597389, 3597389, 3597389, 4667638, 3222898, 3222898, 3642564, 4040363, 2063018, 2063018, 2063018, 2229916, 4040363, 4040363, 4040363, 4040363, 5660150, 3395109, 3358726, 2477061, 2226136]⟩,
⟨57995,114648608022,19327585096,0,0,0,0,[110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 86362010, 122978615, 122978615, 108910987, 91170171, 171252078, 171252078, 171252078, 171252078, 91170171, 91170171, 91170171, 91170171, 71129170, 117824956, 114490287, 155651264, 170801387],[3550010, 3550010, 3550010, 3550010, 3550010, 3550010, 3550010, 4610725, 3184745, 3184745, 3620943, 4362491, 2220309, 2220309, 2220309, 2220309, 4362491, 4362491, 4362491, 4362491, 5644348, 3329015, 3426988, 2476420, 2225751]⟩]
private theorem success : checkAll pk2_29_28_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_4_0 lg mn ≤ 103875080698207091 := by decide +kernel
theorem cert : Cert pk2_29_28_4_0 ![5000000000000,1490000000000,0,0] 103875080698207091 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_4_0 103875080698207091 ≤ 106321944095996351 := by decide +kernel
end pk2_29_28_4_0_v

namespace pk2_29_28_8_0_v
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
![399624929975,56887966716,0,92908209],
![0,0,5629950297,630581811],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2573464816112,310660416549,63208143601,1984239993],
![3491344688470,107734926403,0,0],
![43743093049890,0,0,0],
![0,704687957436,41897981821,0],
![16794677047302,203409712358,23215128593,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1496612754449,117167588986,18863204717,476617772]
  | some i => match i.val with
    | 1 => ![440573141268,121082151245,18866505302,406453803]
    | 3 => ![415824980404,121082151245,18866505302,430989624]
    | 4 => ![415824980404,121082151245,18866505302,430989624]
    | 5 => ![1429690464133,106286510445,18836491138,499165248]
    | 7 => ![1449139939988,106286510445,18836491138,492612270]
    | 9 => ![1330170143648,106286510445,18836491138,539711695]
    | 10 => ![1564668535118,106286510445,18836491138,465849665]
    | 12 => ![1379669200431,107209375287,20702494820,519001378]
    | 13 => ![1850920711916,106286510445,18836491138,465849665]
    | 15 => ![1485833502930,106286510445,18836491138,480249528]
    | 16 => ![1651897621335,108229052539,19886586800,428946190]
    | 17 => ![1604993373317,107028750909,19321936217,441343832]
    | 18 => ![1736811673727,109914493087,23372915167,406507706]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103705392, 103364560, 154422962, 169722927],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 6218380, 5102318, 3653851, 3653851, 3653851, 3653851, 5102318, 5102318, 5102318, 5102318, 6643332, 3803644, 3818049, 2496871, 2242129]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956849, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 103358206, 103364560, 154348225, 169722927],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3818318, 3818049, 2498116, 2242129]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 103358206, 103364560, 154348225, 169722927],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3818318, 3818049, 2498116, 2242129]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 103936882, 103364560, 155937980, 169722927],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3676658, 3372718, 3372718, 4460863, 4523276, 2591131, 2591131, 2591131, 2591131, 4523276, 4523276, 4523276, 4523276, 5864249, 3793860, 3818049, 2471647, 2242129]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986220, 87986220, 87986220, 68852676, 103936882, 103364560, 155996715, 169722927],[3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3625909, 3328442, 3328442, 4412959, 4523276, 2564797, 2564797, 2564797, 2564797, 4523276, 4523276, 4523276, 4523276, 5836768, 3793860, 3818049, 2470669, 2242129]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986221, 87986221, 67000355, 103936882, 103364560, 155637441, 169722927],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 4729284, 4523276, 2759184, 2759184, 2759184, 2759184, 4523276, 4523276, 4523276, 4523276, 6004868, 3793860, 3818049, 2476650, 2242129]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 103936882, 103364560, 156345597, 169722927],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3607999, 3065443, 3065443, 4137532, 4523276, 2408373, 2408373, 2408373, 2408373, 4523276, 4523276, 4523276, 4523276, 5682372, 3793860, 3818049, 2464860, 2242129]⟩,
⟨51784,107182871207,11970633882,0,0,0,0,[112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 103553878, 112196002, 112196002, 86782452, 94698049, 144693891, 144693891, 144693891, 144693891, 94698049, 94698049, 94698049, 94698049, 67771040, 105700562, 105564900, 155786922, 170913664],[3506745, 3506745, 3506745, 3506745, 3506745, 3506745, 3506745, 3810048, 3506745, 3506745, 4585724, 4184339, 2670804, 2670804, 2670804, 2670804, 4184339, 4184339, 4184339, 4184339, 5934927, 3732549, 3737265, 2474162, 2224395]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986220, 75108275, 103936882, 103364560, 157210043, 169722927],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3607999, 3065443, 3065443, 3591183, 4523276, 2316246, 2316246, 2316246, 2316246, 4523276, 4523276, 4523276, 4523276, 5331267, 3793860, 3818049, 2450467, 2242129]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109283336, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986220, 87986220, 87986220, 69423985, 103936882, 103364560, 156107525, 169722927],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3607999, 3244909, 3244909, 4322583, 4523276, 2515114, 2515114, 2515114, 2515114, 4523276, 4523276, 4523276, 4523276, 5784921, 3793860, 3818049, 2468824, 2242129]⟩,
⟨48940,108202303795,11695705689,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 107649261, 104602583, 156609018, 170889420],[2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 3156529, 2898267, 2898267, 3957717, 4332573, 2290267, 2290267, 2290267, 2290267, 4332573, 4332573, 4332573, 4332573, 5574279, 3664805, 3770718, 2460474, 2224688]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 116942536, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 105355372, 103936882, 156467373, 170262181],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3353717, 2982013, 2982013, 4054406, 4435116, 2353774, 2353774, 2353774, 2353774, 4435116, 4435116, 4435116, 4435116, 5632402, 3744549, 3793860, 2462832, 2233151]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 104301572, 173737043, 173737043, 173737043, 173737043, 104301572, 104301572, 104301572, 104301572, 73331629, 110870295, 108713225, 156865447, 171806306],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 3784660, 3781182, 2190301, 2190301, 2190301, 2190301, 3781182, 3781182, 3781182, 3781182, 5469055, 3552831, 3627818, 2456204, 2213616]⟩,
⟨57995,117138695508,18857591365,0,0,0,0,[121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 112331328, 121705977, 121705977, 92486210, 87986220, 154203866, 154203866, 154203866, 154203866, 87986220, 87986220, 87986220, 87986220, 69591816, 106375178, 103364560, 156140077, 169722927],[3220371, 3220371, 3220371, 3220371, 3220371, 3220371, 3220371, 3502041, 3220371, 3220371, 4296034, 4523276, 2500519, 2500519, 2500519, 2500519, 4523276, 4523276, 4523276, 4523276, 5769691, 3709097, 3818049, 2468282, 2242129]⟩]
private theorem success : checkAll pk2_29_28_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_8_0 lg mn ≤ 106554173259814088 := by decide +kernel
theorem cert : Cert pk2_29_28_8_0 ![5000000000000,1490000000000,0,0] 106554173259814088 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_8_0 106554173259814088 ≤ 109001036657603348 := by decide +kernel
end pk2_29_28_8_0_v

namespace pk2_29_29_0_0_v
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
![960845922126,81131344040,1465471670,0],
![0,0,5912617916,638255565],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272849498068,259539991241,68950917094,1809126197],
![4093671169650,141190574167,0,0],
![0,0,0,0],
![42880160894602,698418396715,34407069040,0],
![16794677047302,203507425382,23215128593,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394656572137,103737251800,18836491138,512730741]
  | some i => match i.val with
    | 1 => ![440573141268,121082151245,18866505302,406453803]
    | 3 => ![415824980404,121958960304,18866505302,430989624]
    | 4 => ![415824980404,121958960304,18866505302,430989624]
    | 5 => ![1429690464133,104146371613,18836491138,499165210]
    | 7 => ![1449139939988,104190400524,18836491138,498229626]
    | 9 => ![1330170143648,103834964826,18836491138,539711695]
    | 10 => ![1564668535118,106286510445,18836491138,462826854]
    | 12 => ![1446596438783,104414422482,20940899381,493469248]
    | 13 => ![1850920711916,103933758200,18836491138,503683106]
    | 15 => ![1485833502930,105036546413,18836491138,480249528]
    | 16 => ![1651897621335,108055570230,19886586800,428946190]
    | 17 => ![1604993373317,107028750909,19321936217,441344494]
    | 18 => ![1736811673727,109914493087,24997982352,406507706]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 115463910, 112196064, 154422962, 169722927],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 4314219, 4730439, 2510517, 2510517, 2510517, 2510517, 4730439, 4730439, 4730439, 4730439, 6213965, 3395109, 3506743, 2496871, 2242129]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 116594897, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72607400, 115463910, 112196064, 155937980, 169722927],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3676658, 3372718, 3372718, 3363449, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5526696, 3395109, 3506743, 2471647, 2242129]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 117543516, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 72910222, 115463910, 112196064, 155996715, 169722927],[3366396, 3366396, 3366396, 3366396, 3366396, 3366396, 3366396, 3625909, 3328442, 3328442, 3336893, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5502595, 3395109, 3506743, 2470669, 2242129]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 111740941, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71057901, 115463910, 112196064, 155637441, 169722927],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 3522565, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5650021, 3395109, 3506743, 2476650, 2242129]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 123178265, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 74708968, 115463910, 112196064, 156345597, 169722927],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3339808, 3065443, 3065443, 3179156, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5359433, 3395109, 3506743, 2464860, 2242129]⟩,
⟨51784,104388589030,12594097761,0,0,0,0,[117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 108577229, 117638579, 117638579, 117419459, 101842175, 191298138, 191298138, 191298138, 191298138, 101842175, 101842175, 101842175, 101842175, 72870620, 116137234, 114677474, 155989033, 171080942],[3334232, 3334232, 3334232, 3334232, 3334232, 3334232, 3334232, 3632546, 3334232, 3334232, 3340366, 3882393, 1978238, 1978238, 1978238, 1978238, 3882393, 3882393, 3882393, 3882393, 5505747, 3376260, 3420481, 2470797, 2222375]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240336, 127240336, 137139796, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 79165821, 115463910, 112196064, 157210043, 169722927],[3403244, 3403244, 3403244, 3403244, 3403244, 3403244, 3403244, 3704069, 3065443, 3065443, 2836661, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5050644, 3395109, 3506743, 2450467, 2242129]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 119333200, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 73481531, 115463910, 112196064, 156107525, 169722927],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3530167, 3244909, 3244909, 3286793, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5457124, 3395109, 3506743, 2468824, 2242129]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 127432728, 98049399, 184173871, 184173871, 184173871, 184173871, 98049399, 98049399, 98049399, 98049399, 76067094, 116737993, 113434087, 156609018, 170889420],[2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 3156529, 2898267, 2898267, 3060058, 4042694, 2064269, 2064269, 2064269, 2064269, 4042694, 4042694, 4042694, 4042694, 5264954, 3359443, 3463705, 2460474, 2224688]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 120466049, 130519585, 130519585, 125145046, 96018769, 180359580, 180359580, 180359580, 180359580, 96018769, 96018769, 96018769, 96018769, 75336811, 116052902, 112768386, 156467373, 170262181],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3255081, 2982013, 2982013, 3124098, 4128519, 2110329, 2110329, 2110329, 2110329, 4128519, 4128519, 4128519, 4128519, 5315461, 3378621, 3486847, 2462832, 2233151]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 131574278, 116432497, 218704285, 218704285, 218704285, 202924354, 116432497, 116432497, 116432497, 116432497, 77389175, 121606060, 119460622, 156865447, 171806306],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 2958856, 3367995, 1707920, 1707920, 1707920, 1837843, 3367995, 3367995, 3367995, 3367995, 5173518, 3223168, 3283226, 2456204, 2213616]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 114886177, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 72061936, 115463910, 112196064, 155832182, 169722927],[3464376, 3464376, 3464376, 3464376, 3464376, 3464376, 3464376, 3793860, 3464376, 3464376, 3413226, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5570110, 3395109, 3506743, 2473408, 2242129]⟩]
private theorem success : checkAll pk2_29_29_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_0_0 lg mn ≤ 107164094031581944 := by decide +kernel
theorem cert : Cert pk2_29_29_0_0 ![5000000000000,1490000000000,0,0] 107164094031581944 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_0_0 107164094031581944 ≤ 109539126698529840 := by decide +kernel
end pk2_29_29_0_0_v

namespace pk2_29_29_12_0_v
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
![536426603327,38936192360,4577289135,5238340],
![0,16009681623,0,727042948],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620792060182,297992808712,66502345728,223643604],
![3491344688470,119999754942,0,1564856741],
![43743093049890,0,0,0],
![0,705146227672,40618038914,0],
![16794677047302,202951442121,24009626318,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960515148455,102989229388,17104314037,569480010]
  | some i => match i.val with
    | 1 => ![440573468957,128863432287,17110409519,407732240]
    | 3 => ![440573468957,128863432287,17110409519,407732388]
    | 4 => ![440573468957,128863432287,17110409519,407732388]
    | 5 => ![973087188980,93910452978,17080395356,561149459]
    | 7 => ![1048169417732,96310130964,18364760092,519861612]
    | 9 => ![917969357935,95239754594,17104643415,597924739]
    | 10 => ![1065086339039,99442754131,18893720690,510559060]
    | 12 => ![849808473277,98629913686,20535159225,648210777]
    | 13 => ![1235055916169,93910452978,17080395356,504112520]
    | 15 => ![995723882083,93910452978,17080395356,548701448]
    | 16 => ![966603809603,95494513766,17080395356,565409477]
    | 17 => ![1076814967374,93910452978,17105172986,504112520]
    | 18 => ![1020272974941,94108499583,21103887319,535201941]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 103936882, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500917, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 103936882, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975814, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 103936882, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500917, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 103936882, 103936882, 155454965, 169722927],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3397523, 3397523, 5054315, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6090246, 3793860, 3793860, 2479689, 2242129]⟩,
⟨49888,96286242075,13837229456,0,0,0,0,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 82774772, 82505295, 154976162, 154976162, 154976162, 154976162, 82505295, 82505295, 82505295, 82505295, 67228564, 108522890, 105451487, 155681704, 170826580],[3512558, 3512558, 3512558, 3512558, 3512558, 3512558, 3512558, 4567091, 3154586, 3154586, 4824035, 4840060, 2487661, 2487661, 2487661, 2487661, 4840060, 4840060, 4840060, 4840060, 5984157, 3634435, 3741207, 2475913, 2225447]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 106477301, 103936882, 155288516, 169722927],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 5240239, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6172392, 3705547, 3793860, 2482460, 2242129]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 84310644, 158367291, 158367291, 158367291, 158367291, 84310644, 84310644, 84310644, 84310644, 67491953, 109131976, 106043335, 155732791, 170868862],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 4774972, 4732707, 2431199, 2431199, 2431199, 2431199, 4732707, 4732707, 4732707, 4732707, 5960255, 3613261, 3720633, 2475063, 2224936]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 88526750, 160188558, 160188558, 160188558, 160188558, 88526750, 88526750, 88526750, 88526750, 64140145, 106770044, 108010310, 155082678, 170330797],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 5487490, 4495980, 2400875, 2400875, 2400875, 2400875, 4495980, 4495980, 4495980, 4495980, 6281322, 3695370, 3652254, 2485887, 2232008]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 91889896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70138328, 103936882, 103936882, 156246078, 169722927],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3911828, 3397523, 3397523, 4326146, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5723209, 3793860, 3793860, 2466517, 2242129]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 80216818, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66412004, 103936882, 103936882, 155523325, 169722927],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3397523, 3397523, 4977956, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6058261, 3793860, 3793860, 2478550, 2242129]⟩,
⟨48940,95470820578,14343994459,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 78796525, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65958612, 106964169, 103936882, 155435386, 169722927],[3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 4929779, 3398629, 3398629, 5076185, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6099407, 3688621, 3793860, 2480015, 2242129]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 103936882, 103936882, 155768210, 169722927],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3397523, 3397523, 4740956, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5943682, 3793860, 3793860, 2474473, 2242129]⟩,
⟨50132,94085138959,14317857687,0,0,0,0,[109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 85024750, 121074371, 121074371, 81414166, 92355918, 173479360, 173479360, 173479360, 173479360, 92355918, 92355918, 92355918, 92355918, 66794225, 104315367, 108680819, 155597460, 170756856],[3616208, 3616208, 3616208, 3616208, 3616208, 3616208, 3616208, 4690243, 3238052, 3238052, 4904942, 4302613, 2193413, 2193413, 2193413, 2193413, 4302613, 4302613, 4302613, 4302613, 6023574, 3780703, 3628945, 2477316, 2226289]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274, 102660273, 102660274, 102660274, 102660274, 102660274, 102660274, 80539507, 114687431, 114687431, 78499567, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65863816, 106964169, 103936882, 155416999, 169722927],[3847816, 3847816, 3847816, 3847816, 3847816, 3847816, 3847816, 4956953, 3420135, 3420135, 5096723, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6108009, 3688621, 3793860, 2480321, 2242129]⟩]
private theorem success : checkAll pk2_29_29_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_12_0 lg mn ≤ 99314023872925662 := by decide +kernel
theorem cert : Cert pk2_29_29_12_0 ![5000000000000,1490000000000,0,0] 99314023872925662 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_12_0 99314023872925662 ≤ 101689056539873558 := by decide +kernel
end pk2_29_29_12_0_v

namespace pk2_29_29_13_0_v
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
![2620792060182,297992808712,0,223643604],
![3491344688469,119999754942,66502345728,1473803689],
![43743093049890,0,0,91053054],
![0,908097669792,64627665230,0],
![16794677047302,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036282504738,93910452978,17080395357,526398269]
  | some i => match i.val with
    | 1 => ![440573468959,128863432287,17110409519,407732388]
    | 3 => ![440573468959,128863432287,17110409519,407732388]
    | 4 => ![440573468959,128863432287,17110409519,407732388]
    | 5 => ![973087188981,93910452978,17080395357,561149459]
    | 7 => ![1048169417733,96310130964,18364760092,519861612]
    | 9 => ![917969357936,95239754594,17104643415,597924739]
    | 10 => ![1065086339040,99442754131,18893720690,510559060]
    | 12 => ![849808473278,98629913687,20039123021,648210777]
    | 13 => ![1235055916170,93910452978,17080395357,504112520]
    | 15 => ![995723882084,93910452978,17080395357,548701448]
    | 16 => ![966603809604,95494513766,17080395357,565409477]
    | 17 => ![1076814967375,93910452978,17105172986,504112520]
    | 18 => ![1020272974942,94108499583,21103887319,535201941]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 103936882, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,128831732481,17105228294,135946601,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 103936882, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,128831732481,17105228294,135946601,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975814, 76861004, 76861004, 61237961, 74161393, 134194540, 134194540, 134194540, 134194540, 74161393, 74161393, 74161393, 74161393, 60353500, 103358206, 103936882, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500917, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 103936882, 103936882, 155454965, 169722927],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3397523, 3397523, 5054315, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6090246, 3793860, 3793860, 2479689, 2242129]⟩,
⟨49888,96286242075,13837229456,0,0,0,0,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 82774772, 82505295, 154976162, 154976162, 154976162, 154976162, 82505295, 82505295, 82505295, 82505295, 67228564, 108522890, 105451487, 155681704, 170826580],[3512558, 3512558, 3512558, 3512558, 3512558, 3512558, 3512558, 4567091, 3154586, 3154586, 4824035, 4840060, 2487661, 2487661, 2487661, 2487661, 4840060, 4840060, 4840060, 4840060, 5984157, 3634435, 3741207, 2475913, 2225447]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 106477301, 103936882, 155288516, 169722927],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 5240239, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6172392, 3705547, 3793860, 2482460, 2242129]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 84310644, 158367291, 158367291, 158367291, 158367291, 84310644, 84310644, 84310644, 84310644, 67491953, 109131976, 106043335, 155732791, 170868862],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 4774972, 4732707, 2431199, 2431199, 2431199, 2431199, 4732707, 4732707, 4732707, 4732707, 5960255, 3613261, 3720633, 2475063, 2224936]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 88526750, 160188558, 160188558, 160188558, 160188558, 88526750, 88526750, 88526750, 88526750, 64140145, 106770044, 107425502, 155082678, 170330797],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 5487490, 4495980, 2400875, 2400875, 2400875, 2400875, 4495980, 4495980, 4495980, 4495980, 6281322, 3695370, 3672584, 2485887, 2232008]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 91889896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70138328, 103936882, 103936882, 156246078, 169722927],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3911828, 3397523, 3397523, 4326146, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5723209, 3793860, 3793860, 2466517, 2242129]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 80216818, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66412004, 103936882, 103936882, 155523325, 169722927],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3397523, 3397523, 4977956, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6058261, 3793860, 3793860, 2478550, 2242129]⟩,
⟨48940,95470820578,14343994459,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 78796525, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65958612, 106964169, 103936882, 155435386, 169722927],[3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 4929779, 3398629, 3398629, 5076185, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6099407, 3688621, 3793860, 2480015, 2242129]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 103936882, 103936882, 155768210, 169722927],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3397523, 3397523, 4740956, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5943682, 3793860, 3793860, 2474473, 2242129]⟩,
⟨50132,94085138959,14317857687,0,0,0,0,[109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 85024750, 121074371, 121074371, 81414166, 92355918, 173479360, 173479360, 173479360, 173479360, 92355918, 92355918, 92355918, 92355918, 66794225, 104315367, 108680819, 155597460, 170756856],[3616208, 3616208, 3616208, 3616208, 3616208, 3616208, 3616208, 4690243, 3238052, 3238052, 4904942, 4302613, 2193413, 2193413, 2193413, 2193413, 4302613, 4302613, 4302613, 4302613, 6023574, 3780703, 3628945, 2477316, 2226289]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 82195011, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67043490, 103936882, 103936882, 155645807, 169722927],[3556724, 3556724, 3556724, 3556724, 3556724, 3556724, 3556724, 4618790, 3397523, 3397523, 4858510, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6000953, 3793860, 3793860, 2476511, 2242129]⟩]
private theorem success : checkAll pk2_29_29_13_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_13_0 lg mn ≤ 98427719208147251 := by decide +kernel
theorem cert : Cert pk2_29_29_13_0 ![5000000000000,1490000000000,0,0] 98427719208147251 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_13_0 98427719208147251 ≤ 100774150866078677 := by decide +kernel
end pk2_29_29_13_0_v

namespace pk2_29_29_16_0_v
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
![960845922126,81131344040,7378089586,0],
![0,0,0,638255565],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272849498068,400730565407,68950917094,330870480],
![4093671169650,0,0,1305392160],
![40792185222082,0,0,172863558],
![0,901925822097,29210150190,0],
![16137207159945,0,22234794933,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394656588118,103737251800,18836491163,512730741]
  | some i => match i.val with
    | 1 => ![440573157249,121082151245,18866505302,406453803]
    | 3 => ![415824991449,121082151245,18866505302,430989624]
    | 4 => ![415824991449,121082151245,18866505302,430989624]
    | 5 => ![1429690480114,104146371613,18836491163,499166002]
    | 7 => ![1449139955968,104190400524,18836491163,498229626]
    | 9 => ![1330170159628,103834964826,18836491163,539711695]
    | 10 => ![1564668551098,106286510445,18836491163,462826854]
    | 12 => ![1446596449827,104414422482,20940883244,493469248]
    | 13 => ![1850920727897,103933758200,18836491163,503683106]
    | 15 => ![1485833518911,105036546413,18836491163,480249528]
    | 16 => ![1651897637316,108055570230,19886586825,428946190]
    | 17 => ![1604993389297,107028750909,19321936242,441344493]
    | 18 => ![1736811684771,109914493087,24997966214,406507706]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 115463911, 112196064, 148117535, 162860960],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 4314219, 4730439, 2510517, 2510517, 2510517, 2510517, 4730439, 4730439, 4730439, 4730439, 6213965, 3395109, 3506743, 2601856, 2356380]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 148042798, 162860960],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 148042798, 162860960],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 116594897, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72607400, 115463911, 112196064, 149632553, 162860960],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3676658, 3372718, 3372718, 3363449, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5526696, 3395109, 3506743, 2576631, 2356380]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 117543516, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72910222, 115463911, 112196064, 149691288, 162860960],[3366396, 3366396, 3366396, 3366396, 3366396, 3366396, 3366396, 3625909, 3328442, 3328442, 3336893, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5502595, 3395109, 3506743, 2575653, 2356380]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 111740941, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 71057901, 115463911, 112196064, 149332014, 162860960],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 3522565, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5650021, 3395109, 3506743, 2581635, 2356380]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 123178265, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 74708968, 115463911, 112196064, 150040170, 162860960],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3339808, 3065443, 3065443, 3179156, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5359433, 3395109, 3506743, 2569844, 2356380]⟩,
⟨51784,104388589030,12594097761,0,0,0,0,[117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 108577229, 117638579, 117638579, 117419459, 101842175, 191298138, 191298138, 191298138, 191298138, 101842175, 101842175, 101842175, 101842175, 72870620, 116137234, 114677474, 149683606, 164218975],[3334232, 3334232, 3334232, 3334232, 3334232, 3334232, 3334232, 3632546, 3334232, 3334232, 3340366, 3882393, 1978238, 1978238, 1978238, 1978238, 3882393, 3882393, 3882393, 3882393, 5505747, 3376260, 3420481, 2575781, 2333769]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240336, 127240336, 137139796, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 79165821, 115463911, 112196064, 150904616, 162860960],[3403244, 3403244, 3403244, 3403244, 3403244, 3403244, 3403244, 3704069, 3065443, 3065443, 2836661, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5050644, 3395109, 3506743, 2555451, 2356380]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 119333200, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73481531, 115463910, 112196064, 149802098, 162860960],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3530167, 3244909, 3244909, 3286793, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5457124, 3395109, 3506743, 2573808, 2356380]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 127432728, 98049399, 184173871, 184173871, 184173871, 184173871, 98049399, 98049399, 98049399, 98049399, 76067094, 116737993, 113434087, 150303591, 164027453],[2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 3156529, 2898267, 2898267, 3060058, 4042694, 2064269, 2064269, 2064269, 2064269, 4042694, 4042694, 4042694, 4042694, 5264954, 3359443, 3463705, 2565458, 2336958]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519584, 130519584, 130519584, 130519584, 130519585, 120466049, 130519585, 130519585, 125145046, 96018769, 180359580, 180359580, 180359580, 180359580, 96018769, 96018769, 96018769, 96018769, 75336811, 116052902, 112768386, 150161946, 163400214],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3255081, 2982013, 2982013, 3124098, 4128519, 2110329, 2110329, 2110329, 2110329, 4128519, 4128519, 4128519, 4128519, 5315461, 3378621, 3486847, 2567817, 2347402]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 131574278, 116432497, 218704285, 218704285, 202924354, 202924354, 116432497, 116432497, 116432497, 116432497, 77389175, 121606060, 119460622, 150560020, 164944339],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 2958856, 3367995, 1707920, 1707920, 1837843, 1837843, 3367995, 3367995, 3367995, 3367995, 5173518, 3223168, 3283226, 2561189, 2321692]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 114886177, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72061936, 115463910, 112196064, 149526755, 162860960],[3464376, 3464376, 3464376, 3464376, 3464376, 3464376, 3464376, 3793860, 3464376, 3464376, 3413226, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5570110, 3395109, 3506743, 2578392, 2356380]⟩]
private theorem success : checkAll pk2_29_29_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_16_0 lg mn ≤ 105067020290527325 := by decide +kernel
theorem cert : Cert pk2_29_29_16_0 ![5000000000000,1490000000000,0,0] 105067020290527325 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_16_0 105067020290527325 ≤ 107442052957475221 := by decide +kernel
end pk2_29_29_16_0_v

namespace pk2_29_29_17_0_v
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
![960845922126,25838932897,7378089586,0],
![0,54840958123,0,638255565],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272849498067,400730565407,0,1636262639],
![4093671169651,0,68950917094,0],
![40792185222082,0,0,172863558],
![0,714720533612,51444945122,0],
![16137207159945,187205288487,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1281519813267,106286510445,18836491164,560066727]
  | some i => match i.val with
    | 1 => ![440573157249,121082151245,18866505302,406453803]
    | 3 => ![415824991449,121082151245,18866505302,430989624]
    | 4 => ![415824991449,121082151245,18866505302,430989624]
    | 5 => ![1429690480114,106286510445,18836491164,499165210]
    | 7 => ![1449139955968,106286510445,18836491164,492612270]
    | 9 => ![1330170159628,106286510445,18836491164,539711695]
    | 10 => ![1564668551098,106286510445,18836491164,462826854]
    | 12 => ![1392997989283,106652751986,21523351386,513424732]
    | 13 => ![1850920727897,106286510445,18836491164,462826854]
    | 15 => ![1485833518911,106286510445,18836491164,480249528]
    | 16 => ![1651897637316,108155128056,19886586826,428946190]
    | 17 => ![1604993389297,107028750909,19321936243,441344494]
    | 18 => ![1736811684771,109914493087,24997966214,406507706]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 115463910, 112196064, 148117535, 162860960],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 4314219, 4730439, 2510517, 2510517, 2510517, 2510517, 4730439, 4730439, 4730439, 4730439, 6213965, 3395109, 3506743, 2601856, 2356380]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 148042798, 162860960],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 148042798, 162860960],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 116594897, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72607400, 115463910, 112196064, 149632553, 162860960],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3676658, 3372718, 3372718, 3363449, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5526696, 3395109, 3506743, 2576631, 2356380]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 117543516, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72910222, 115463911, 112196064, 149691288, 162860960],[3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3625909, 3328442, 3328442, 3336893, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5502595, 3395109, 3506743, 2575653, 2356380]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 111740941, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 71057901, 115463911, 112196064, 149332014, 162860960],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 3522565, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5650021, 3395109, 3506743, 2581635, 2356380]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109870896, 127240336, 127240336, 123178265, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 74708968, 115463910, 112196064, 150040170, 162860960],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3587574, 3065443, 3065443, 3179156, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5359433, 3395109, 3506743, 2569844, 2356380]⟩,
⟨51784,106626381464,12094798598,0,0,0,0,[113279908, 113279908, 113279908, 113279908, 113279908, 113279908, 113279908, 104554293, 113279908, 113279908, 114805277, 103936882, 191416834, 191416834, 191416834, 191416834, 103936882, 103936882, 103936882, 103936882, 72036111, 115828072, 115364182, 149521746, 164085011],[3469065, 3469065, 3469065, 3469065, 3469065, 3469065, 3469065, 3772397, 3469065, 3469065, 3416038, 3793860, 1976805, 1976805, 1976805, 1976805, 3793860, 3793860, 3793860, 3793860, 5572165, 3384915, 3397901, 2578476, 2336000]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109870896, 127240336, 127240336, 137139796, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 79165821, 115463910, 112196064, 150904616, 162860960],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3587574, 3065443, 3065443, 2836661, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5050644, 3395109, 3506743, 2555451, 2356380]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109870896, 120829392, 120829392, 119333200, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73481531, 115463910, 112196064, 149802098, 162860960],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3587574, 3244909, 3244909, 3286793, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5457124, 3395109, 3506743, 2573808, 2356380]⟩,
⟨48940,108128397050,11711079106,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 127432728, 98049399, 184173871, 184173871, 184173871, 184173871, 98049399, 98049399, 98049399, 98049399, 76067094, 116737993, 113434087, 150303591, 164027453],[2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 3156529, 2898267, 2898267, 3060058, 4042694, 2064269, 2064269, 2064269, 2064269, 4042694, 4042694, 4042694, 4042694, 5264954, 3359443, 3463705, 2565458, 2336958]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 117211411, 130519585, 130519585, 125145046, 96018769, 180359580, 180359580, 180359580, 180359580, 96018769, 96018769, 96018769, 96018769, 75336811, 116052902, 112768386, 150161946, 163400214],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3346190, 2982013, 2982013, 3124098, 4128519, 2110329, 2110329, 2110329, 2110329, 4128519, 4128519, 4128519, 4128519, 5315461, 3378621, 3486847, 2567817, 2347402]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 131574278, 116432497, 218704285, 218704285, 218704285, 218704285, 116432497, 116432497, 116432497, 116432497, 77389175, 119071283, 119460622, 150560020, 164944339],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 2958856, 3367995, 1707920, 1707920, 1707920, 1707920, 3367995, 3367995, 3367995, 3367995, 5173518, 3294125, 3283226, 2561189, 2321692]⟩,
⟨45067,106260227800,11520359996,0,0,0,0,[104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 96187069, 104214393, 104214393, 109368091, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70300431, 115463910, 112196064, 149185096, 162860960],[3784213, 3784213, 3784213, 3784213, 3784213, 3784213, 3784213, 4121406, 3784213, 3784213, 3605053, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5710308, 3395109, 3506743, 2584081, 2356380]⟩]
private theorem success : checkAll pk2_29_29_17_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_17_0 lg mn ≤ 104780769992394709 := by decide +kernel
theorem cert : Cert pk2_29_29_17_0 ![5000000000000,1490000000000,0,0] 104780769992394709 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_17_0 104780769992394709 ≤ 107127201650326135 := by decide +kernel
end pk2_29_29_17_0_v

namespace pk2_29_29_1_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487435088939,0,0,378911291],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,735591226,0,68137968],
![0,0,0,0],
![0,0,0,0],
![960845922126,80679891019,7378089586,0],
![0,0,0,638255565],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272849498068,262089249886,0,330870480],
![4093671169650,138641315522,68950917094,1305392160],
![0,0,0,172863558],
![42880160894602,698885079657,57622197632,0],
![16794677047302,203040742441,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1281519797286,106286510445,18836491139,560066727]
  | some i => match i.val with
    | 1 => ![440573141268,121082151245,18866505302,406453803]
    | 3 => ![415824980404,121958960305,18866505302,430989624]
    | 4 => ![415824980404,121958960305,18866505302,430989624]
    | 5 => ![1429690464133,106286510445,18836491139,499166002]
    | 7 => ![1449139939988,106286510445,18836491139,492612270]
    | 9 => ![1330170143648,106286510445,18836491139,539711695]
    | 10 => ![1564668535118,106286510445,18836491139,462826854]
    | 12 => ![1391439604319,106717831831,21607949531,514076680]
    | 13 => ![1850920711916,106286510445,18836491139,462826854]
    | 15 => ![1485833502930,106286510445,18836491139,480249528]
    | 16 => ![1651897621335,108155128056,19886586801,428946190]
    | 17 => ![1604993373317,107028750909,19321936218,441344493]
    | 18 => ![1736811673727,109914493087,24997982352,406507706]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 115463910, 112196064, 154422962, 169722927],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 4314219, 4730439, 2510517, 2510517, 2510517, 2510517, 4730439, 4730439, 4730439, 4730439, 6213965, 3395109, 3506743, 2496871, 2242129]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 116594897, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72607400, 115463910, 112196064, 155937980, 169722927],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3676658, 3372718, 3372718, 3363449, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5526696, 3395109, 3506743, 2471647, 2242129]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 117543516, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72910222, 115463911, 112196064, 155996715, 169722927],[3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3625909, 3328442, 3328442, 3336893, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5502595, 3395109, 3506743, 2470669, 2242129]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 111740941, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71057901, 115463911, 112196064, 155637441, 169722927],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 3522565, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5650021, 3395109, 3506743, 2476650, 2242129]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109870896, 127240336, 127240336, 123178265, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 74708968, 115463910, 112196064, 156345597, 169722927],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3587574, 3065443, 3065443, 3179156, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5359433, 3395109, 3506743, 2464860, 2242129]⟩,
⟨51784,106691445693,12080281383,0,0,0,0,[113153179, 113153179, 113153179, 113153179, 113153179, 113153179, 113153179, 104437326, 113153179, 113153179, 114729269, 104241062, 191290105, 191290105, 191290105, 191290105, 104241062, 104241062, 104241062, 104241062, 72011847, 115892782, 115463901, 155822467, 170943083],[3473470, 3473470, 3473470, 3473470, 3473470, 3473470, 3473470, 3776463, 3473470, 3473470, 3418680, 3783286, 1978335, 1978335, 1978335, 1978335, 3783286, 3783286, 3783286, 3783286, 5574096, 3383103, 3395109, 2473570, 2224040]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109870896, 127240336, 127240336, 137139796, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 79165821, 115463910, 112196064, 157210043, 169722927],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3587574, 3065443, 3065443, 2836661, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5050644, 3395109, 3506743, 2450467, 2242129]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109870896, 120829392, 120829392, 119333200, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73481531, 115463911, 112196064, 156107525, 169722927],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3587574, 3244909, 3244909, 3286793, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5457124, 3395109, 3506743, 2468824, 2242129]⟩,
⟨48940,108128397050,11711079106,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 127432728, 98049399, 184173871, 184173871, 184173871, 184173871, 98049399, 98049399, 98049399, 98049399, 76067094, 116737993, 113434087, 156609018, 170889420],[2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 3156529, 2898267, 2898267, 3060058, 4042694, 2064269, 2064269, 2064269, 2064269, 4042694, 4042694, 4042694, 4042694, 5264954, 3359443, 3463705, 2460474, 2224688]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 117211411, 130519585, 130519585, 125145046, 96018769, 180359580, 180359580, 180359580, 180359580, 96018769, 96018769, 96018769, 96018769, 75336811, 116052902, 112768386, 156467373, 170262181],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3346190, 2982013, 2982013, 3124098, 4128519, 2110329, 2110329, 2110329, 2110329, 4128519, 4128519, 4128519, 4128519, 5315461, 3378621, 3486847, 2462832, 2233151]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 131574278, 116432497, 218704285, 218704285, 218704285, 218704285, 116432497, 116432497, 116432497, 116432497, 77389175, 119071283, 119460622, 156865447, 171806306],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 2958856, 3367995, 1707920, 1707920, 1707920, 1707920, 3367995, 3367995, 3367995, 3367995, 5173518, 3294125, 3283226, 2456204, 2213616]⟩,
⟨45067,106260227800,11520359996,0,0,0,0,[104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 96187069, 104214393, 104214393, 109368091, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70300431, 115463910, 112196064, 155490523, 169722927],[3784213, 3784213, 3784213, 3784213, 3784213, 3784213, 3784213, 4121406, 3784213, 3784213, 3605053, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5710308, 3395109, 3506743, 2479097, 2242129]⟩]
private theorem success : checkAll pk2_29_29_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_1_0 lg mn ≤ 106877843745393525 := by decide +kernel
theorem cert : Cert pk2_29_29_1_0 ![5000000000000,1490000000000,0,0] 106877843745393525 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_1_0 106877843745393525 ≤ 109224275403324951 := by decide +kernel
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
![1082375150299,24211775962,0,621564692],
![0,56126297763,6325428424,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335449187316,252982069781,0,237804199],
![4093671169650,145790141827,71759674038,1417936240],
![0,0,0,0],
![40792185222082,901925822097,28415652465,0],
![16137207159945,0,23029292658,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960515164437,102989229388,17104314037,569480010]
  | some i => match i.val with
    | 1 => ![440573480003,128863432287,17110409519,407732240]
    | 3 => ![440573480003,128863432287,17110409519,407732388]
    | 4 => ![440573480003,128863432287,17110409519,407732388]
    | 5 => ![973087204962,93910452978,17080395382,561149459]
    | 7 => ![1048169433714,95478078783,18364759986,519861612]
    | 9 => ![917969373917,95239754594,17104643415,597924739]
    | 10 => ![1065086355020,99442754131,18893720690,510559060]
    | 12 => ![849808484323,97546207873,20535142733,648210777]
    | 13 => ![1235055932151,93910452978,17080395382,504113051]
    | 15 => ![995723898065,93910452978,17080395382,548701448]
    | 16 => ![966603825585,93921492850,17080395382,565409477]
    | 17 => ![1076814983356,93910452978,17105172986,504113051]
    | 18 => ![1025337801251,93910452978,21048147249,532416653]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 87865806, 80448155, 158106798, 158106798, 158106798, 158106798, 80448155, 80448155, 80448155, 80448155, 64411046, 115463910, 112196064, 148042798, 162860960],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500917, 5210047, 5210047, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 148042798, 162860960],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 148042798, 162860960],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 105740591, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70117104, 115463910, 112196064, 149149538, 162860960],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3397523, 3397523, 3731157, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5724899, 3395109, 3506743, 2584673, 2356380]⟩,
⟨49888,95454389539,14017448759,0,0,0,0,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 109402617, 88792057, 166785079, 166785079, 166785079, 166785079, 88792057, 88792057, 88792057, 88792057, 71286110, 117022631, 113710670, 149376277, 163964613],[3512558, 3512558, 3512558, 3512558, 3512558, 3512558, 3512558, 4567091, 3154586, 3154586, 3603853, 4482582, 2291044, 2291044, 2291044, 2291044, 4482582, 4482582, 4482582, 4482582, 5631858, 3351475, 3454090, 2580898, 2338004]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 103052297, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69258936, 115463911, 112196064, 148983089, 162860960],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 3831247, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5799900, 3395109, 3506743, 2587444, 2356380]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 110227711, 90597406, 170176208, 170176208, 170176208, 170176208, 90597406, 90597406, 90597406, 90597406, 71549499, 117631717, 114302518, 149427364, 164006895],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 3575170, 4391415, 2234582, 2234582, 2234582, 2234582, 4391415, 4391415, 4391415, 4391415, 5610894, 3334424, 3433516, 2580047, 2337300]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 99727843, 91308796, 181446440, 181446440, 181446440, 181446440, 91308796, 91308796, 91308796, 91308796, 68197691, 118875748, 116269492, 148777251, 163468830],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 3971755, 4355491, 2097204, 2097204, 2097204, 2097204, 4355491, 4355491, 4355491, 4355491, 5896208, 3299599, 3372558, 2590872, 2346259]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 115377671, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 74195874, 115463911, 112196064, 149940651, 162860960],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3911828, 3397523, 3397523, 3397523, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5400270, 3395109, 3506743, 2571501, 2356380]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 106844663, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70469550, 115463911, 112196064, 149217898, 162860960],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3397523, 3397523, 3692776, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5696847, 3395109, 3506743, 2583535, 2356380]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 105424369, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70016158, 115463911, 112196064, 149129959, 162860960],[3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 4929779, 3398629, 3398629, 3742150, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5732933, 3395109, 3506743, 2584999, 2356380]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 110799770, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 71732114, 115463910, 112196064, 149462783, 162860960],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3397523, 3397523, 3555283, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5596360, 3395109, 3506743, 2579458, 2356380]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 108289041, 98442282, 184911853, 184911853, 184911853, 184911853, 98442282, 98442282, 98442282, 98442282, 70930630, 115463911, 116874305, 149307328, 163907548],[3597389, 3597389, 3597389, 3597389, 3597389, 3597389, 3597389, 4667638, 3222898, 3222898, 3642564, 4026089, 2055357, 2055357, 2055357, 2055357, 4026089, 4026089, 4026089, 4026089, 5660150, 3395109, 3355627, 2582046, 2338955]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274, 102660273, 102660274, 102660274, 102660273, 102660274, 102660274, 80539507, 114687431, 114687431, 105127411, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69921362, 115463910, 112196064, 149111572, 162860960],[3847816, 3847816, 3847816, 3847816, 3847816, 3847816, 3847816, 4956953, 3420135, 3420135, 3752473, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5740478, 3395109, 3506743, 2585305, 2356380]⟩]
private theorem success : checkAll pk2_29_29_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_20_0 lg mn ≤ 99408068476283265 := by decide +kernel
theorem cert : Cert pk2_29_29_20_0 ![5000000000000,1490000000000,0,0] 99408068476283265 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_20_0 99408068476283265 ≤ 101783101143231161 := by decide +kernel
end pk2_29_29_20_0_v

namespace pk2_29_29_21_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166028648799,0,0,511370068],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112529034166,15411819789,0,192317659],
![0,0,0,0],
![0,0,0,621564692],
![1082375150299,24211775962,464841778,0],
![0,56126297763,5860586647,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335449187316,398772211608,71759674038,1479591330],
![4093671169650,0,0,0],
![0,0,0,176149108],
![40792185222082,901925822097,28415652465,0],
![16137207159945,0,23029292658,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036282520719,93910452978,17080395382,526398269]
  | some i => match i.val with
    | 1 => ![440573480004,128863432287,17110409519,407732388]
    | 3 => ![440573480004,128863432287,17110409519,407732388]
    | 4 => ![440573480004,128863432287,17110409519,407732240]
    | 5 => ![973087204962,93910452978,17080395382,561149459]
    | 7 => ![1048169433714,95478078783,18364759986,519861612]
    | 9 => ![917969373917,95239754594,17104643415,597924739]
    | 10 => ![1065086355020,99442754131,18893720690,510559060]
    | 12 => ![849808484323,97546207873,20535142733,648210777]
    | 13 => ![1235055932151,93910452978,17080395382,504113051]
    | 15 => ![995723898065,93910452978,17080395382,548701448]
    | 16 => ![966603825585,93921492850,17080395382,565409477]
    | 17 => ![1076814983356,93910452978,17105172986,504113051]
    | 18 => ![1025337801251,93910452978,21048147249,532416653]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 148042798, 162860960],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨66736,128831732481,17105228294,135946601,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 148042798, 162860960],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨66736,128831732481,17105228294,135946601,2862858,100334165,3946129,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463911, 112196064, 148042798, 162860960],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 105740591, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70117104, 115463910, 112196064, 149149538, 162860960],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3397523, 3397523, 3731157, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5724899, 3395109, 3506743, 2584673, 2356380]⟩,
⟨49888,95454389539,14017448759,0,0,0,0,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 109402617, 88792057, 166785079, 166785079, 166785079, 166785079, 88792057, 88792057, 88792057, 88792057, 71286110, 117022631, 113710670, 149376277, 163964613],[3512558, 3512558, 3512558, 3512558, 3512558, 3512558, 3512558, 4567091, 3154586, 3154586, 3603853, 4482582, 2291044, 2291044, 2291044, 2291044, 4482582, 4482582, 4482582, 4482582, 5631858, 3351475, 3454090, 2580898, 2338004]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 103052297, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 69258936, 115463910, 112196064, 148983089, 162860960],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 3831247, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5799900, 3395109, 3506743, 2587444, 2356380]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 110227711, 90597406, 170176208, 170176208, 170176208, 170176208, 90597406, 90597406, 90597406, 90597406, 71549499, 117631717, 114302518, 149427364, 164006895],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 3575170, 4391415, 2234582, 2234582, 2234582, 2234582, 4391415, 4391415, 4391415, 4391415, 5610894, 3334424, 3433516, 2580047, 2337300]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 99727843, 91308796, 181446440, 181446440, 181446440, 181446440, 91308796, 91308796, 91308796, 91308796, 68197691, 118875748, 116269492, 148777251, 163468830],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 3971755, 4355491, 2097204, 2097204, 2097204, 2097204, 4355491, 4355491, 4355491, 4355491, 5896208, 3299599, 3372558, 2590872, 2346259]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 118517741, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 74195874, 115463910, 112196064, 149940651, 162860960],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3911828, 3397523, 3397523, 3309621, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5400270, 3395109, 3506743, 2571501, 2356380]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 106844663, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70469550, 115463910, 112196064, 149217898, 162860960],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3397523, 3397523, 3692776, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5696847, 3395109, 3506743, 2583535, 2356380]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 105424369, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70016158, 115463910, 112196064, 149129959, 162860960],[3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 4929779, 3398629, 3398629, 3742150, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5732933, 3395109, 3506743, 2584999, 2356380]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 110799770, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 71732114, 115463910, 112196064, 149462783, 162860960],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3397523, 3397523, 3555283, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5596360, 3395109, 3506743, 2579458, 2356380]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 108289041, 98442282, 184911853, 184911853, 184911853, 184911853, 98442282, 98442282, 98442282, 98442282, 70930630, 115463910, 116874305, 149307328, 163907548],[3597389, 3597389, 3597389, 3597389, 3597389, 3597389, 3597389, 4667638, 3222898, 3222898, 3642564, 4026089, 2055357, 2055357, 2055357, 2055357, 4026089, 4026089, 4026089, 4026089, 5660150, 3395109, 3355627, 2582046, 2338955]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 108822855, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 71101036, 115463910, 112196064, 149340380, 162860960],[3556724, 3556724, 3556724, 3556724, 3556724, 3556724, 3556724, 4618790, 3397523, 3397523, 3624007, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5646588, 3395109, 3506743, 2581496, 2356380]⟩]
private theorem success : checkAll pk2_29_29_21_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_21_0 lg mn ≤ 98521763582732825 := by decide +kernel
theorem cert : Cert pk2_29_29_21_0 ![5000000000000,1490000000000,0,0] 98521763582732825 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_21_0 98521763582732825 ≤ 100868195240664251 := by decide +kernel
end pk2_29_29_21_0_v

namespace pk2_29_29_24_0_v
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
![399624929975,39887151921,0,723490019],
![0,17407566881,5629950297,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2573464816112,418401910223,0,2089310531],
![3491344688470,0,60721562263,0],
![41655117377370,0,0,0],
![0,908091102520,61422439242,0],
![16137207159945,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394656588118,103737251800,18836491164,512730741]
  | some i => match i.val with
    | 1 => ![440573157249,121082151245,18866505302,406453803]
    | 3 => ![415824991449,121543741548,18866505302,430989624]
    | 4 => ![415824991449,121543741548,18866505302,430989624]
    | 5 => ![1429690480114,104146371613,18836491164,499165210]
    | 7 => ![1449139955968,104190400524,18836491164,498229626]
    | 9 => ![1330170159628,103834964826,18836491164,539711695]
    | 10 => ![1564668551098,106286510445,18836491164,465849665]
    | 12 => ![1440713119133,104660116643,21012034572,495451443]
    | 13 => ![1850920727897,103933758200,18836491164,503683106]
    | 15 => ![1485833518911,105036546413,18836491164,480249528]
    | 16 => ![1651897637316,108055570230,19886586826,428946190]
    | 17 => ![1604993389297,107028750909,19321936243,441344505]
    | 18 => ![1736811684771,109914493087,24997985022,406507706]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103358207, 100432974, 148117535, 162860960],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 6218380, 5102318, 3653851, 3653851, 3653851, 3653851, 5102318, 5102318, 5102318, 5102318, 6643332, 3818318, 3941953, 2601856, 2356380]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358207, 100432974, 148042798, 162860960],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956849, 105951815, 105951815, 105951815, 105951815, 76956848, 76956849, 76956849, 76956849, 60353500, 103358206, 100432974, 148042798, 162860960],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 103358207, 100432974, 149632553, 162860960],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3676658, 3372718, 3372718, 4460863, 4523276, 2591131, 2591131, 2591131, 2591131, 4523276, 4523276, 4523276, 4523276, 5864249, 3818318, 3941953, 2576631, 2356380]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986220, 87986220, 87986220, 68852676, 103358207, 100432974, 149691288, 162860960],[3366396, 3366396, 3366396, 3366396, 3366396, 3366396, 3366396, 3625909, 3328442, 3328442, 4412959, 4523276, 2564797, 2564797, 2564797, 2564797, 4523276, 4523276, 4523276, 4523276, 5836768, 3818318, 3941953, 2575653, 2356380]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986220, 87986220, 67000355, 103358206, 100432974, 149332014, 162860960],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 4729284, 4523276, 2759184, 2759184, 2759184, 2759184, 4523276, 4523276, 4523276, 4523276, 6004868, 3818318, 3941953, 2581635, 2356380]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 103358207, 100432974, 150040170, 162860960],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3339808, 3065443, 3065443, 4137532, 4523276, 2408373, 2408373, 2408373, 2408373, 4523276, 4523276, 4523276, 4523276, 5682372, 3818318, 3941953, 2569844, 2356380]⟩,
⟨51784,104634224238,12539291313,0,0,0,0,[117160142, 117160142, 117160142, 117160142, 117160142, 117160142, 117160142, 108135645, 117160142, 117160142, 89759773, 94698049, 149658031, 149658031, 149658031, 149658031, 94698049, 94698049, 94698049, 94698049, 68721472, 105713113, 102998269, 149665840, 164204270],[3347625, 3347625, 3347625, 3347625, 3347625, 3347625, 3347625, 3647897, 3347625, 3347625, 4433714, 4184339, 2576207, 2576207, 2576207, 2576207, 4184339, 4184339, 4184339, 4184339, 5848675, 3732112, 3833531, 2576077, 2334014]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986220, 75108275, 103358207, 100432974, 150904616, 162860960],[3403244, 3403244, 3403244, 3403244, 3403244, 3403244, 3403244, 3704069, 3065443, 3065443, 3591183, 4523276, 2316246, 2316246, 2316246, 2316246, 4523276, 4523276, 4523276, 4523276, 5331267, 3818318, 3941953, 2555451, 2356380]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986220, 87986220, 87986220, 69423985, 103358207, 100432974, 149802098, 162860960],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3530167, 3244909, 3244909, 4322583, 4523276, 2515114, 2515114, 2515114, 2515114, 4523276, 4523276, 4523276, 4523276, 5784921, 3818318, 3941953, 2573808, 2356380]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 104632289, 101670998, 150303591, 164027453],[2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 3156529, 2898267, 2898267, 3957717, 4332573, 2290267, 2290267, 2290267, 2290267, 4332573, 4332573, 4332573, 4332573, 5574279, 3769686, 3889628, 2565458, 2336958]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519584, 130519584, 130519584, 120466049, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 103947198, 101005296, 150161946, 163400214],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3255081, 2982013, 2982013, 4054406, 4435116, 2353774, 2353774, 2353774, 2353774, 4435116, 4435116, 4435116, 4435116, 5632402, 3793502, 3917764, 2567817, 2347402]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 110145735, 173737043, 173737043, 173737043, 173737043, 110145735, 110145735, 110145735, 110145735, 73331629, 110834353, 107697532, 150560020, 164944339],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 3784660, 3578019, 2190301, 2190301, 2190301, 2190301, 3578019, 3578019, 3578019, 3578019, 5469055, 3554081, 3663127, 2561189, 2321692]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 87513441, 87986220, 145912682, 145912682, 145912682, 145912682, 87986220, 87986220, 87986220, 87986220, 68004390, 103358207, 100432974, 149526755, 162860960],[3464376, 3464376, 3464376, 3464376, 3464376, 3464376, 3464376, 3793860, 3464376, 3464376, 4547150, 4523276, 2644045, 2644045, 2644045, 2644045, 4523276, 4523276, 4523276, 4523276, 5913751, 3818318, 3941953, 2578392, 2356380]⟩]
private theorem success : checkAll pk2_29_29_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_24_0 lg mn ≤ 102808781315376754 := by decide +kernel
theorem cert : Cert pk2_29_29_24_0 ![5000000000000,1490000000000,0,0] 102808781315376754 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_24_0 102808781315376754 ≤ 105183813982324650 := by decide +kernel
end pk2_29_29_24_0_v

namespace pk2_29_29_25_0_v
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
![399624929975,56887966716,5629950297,723490019],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2573464816113,418401910223,60721562263,1892891434],
![3491344688469,0,0,0],
![0,0,0,196419098],
![41655117377370,720885814034,39187644310,0],
![16137207159945,187205288487,22234794933,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1281519813267,106286510445,18836491163,560066727]
  | some i => match i.val with
    | 1 => ![440573157249,121082151245,18866505302,406453803]
    | 3 => ![415824991449,121082151245,18866505302,430989624]
    | 4 => ![415824991449,121082151245,18866505302,430989624]
    | 5 => ![1429690480114,106286510445,18836491163,499165210]
    | 7 => ![1449139955968,106286510445,18836491163,492612270]
    | 9 => ![1330170159628,106286510445,18836491163,539711695]
    | 10 => ![1564668551098,106286510445,18836491163,465849665]
    | 12 => ![1379669216412,107209375287,21750281228,519001378]
    | 13 => ![1850920727897,106286510445,18836491163,465849665]
    | 15 => ![1485833518911,106286510445,18836491163,480249528]
    | 16 => ![1651897637316,108199828991,19886586825,428946190]
    | 17 => ![1604993389297,107028750909,19321936242,441344504]
    | 18 => ![1736811684771,109914493087,24997985022,406507706]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103358206, 100432974, 148117535, 162860960],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 6218380, 5102318, 3653851, 3653851, 3653851, 3653851, 5102318, 5102318, 5102318, 5102318, 6643332, 3818318, 3941953, 2601856, 2356380]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 103358207, 100432974, 149632553, 162860960],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3676658, 3372718, 3372718, 4460863, 4523276, 2591131, 2591131, 2591131, 2591131, 4523276, 4523276, 4523276, 4523276, 5864249, 3818318, 3941953, 2576631, 2356380]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 90170781, 87986221, 150343311, 150343311, 150343311, 150343311, 87986221, 87986221, 87986221, 87986221, 68852676, 103358207, 100432974, 149691288, 162860960],[3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3625909, 3328442, 3328442, 4412959, 4523276, 2564797, 2564797, 2564797, 2564797, 4523276, 4523276, 4523276, 4523276, 5836768, 3818318, 3941953, 2575653, 2356380]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986220, 87986220, 67000355, 103358207, 100432974, 149332014, 162860960],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 4729284, 4523276, 2759184, 2759184, 2759184, 2759184, 4523276, 4523276, 4523276, 4523276, 6004868, 3818318, 3941953, 2581635, 2356380]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 103358207, 100432974, 150040170, 162860960],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3607999, 3065443, 3065443, 4137532, 4523276, 2408373, 2408373, 2408373, 2408373, 4523276, 4523276, 4523276, 4523276, 5682372, 3818318, 3941953, 2569844, 2356380]⟩,
⟨51784,107182871207,11970633882,0,0,0,0,[112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 103553878, 112196002, 112196002, 86782452, 94698049, 144693891, 144693891, 144693891, 144693891, 94698049, 94698049, 94698049, 94698049, 67771040, 105713113, 103868634, 149481495, 164051697],[3506745, 3506745, 3506745, 3506745, 3506745, 3506745, 3506745, 3810048, 3506745, 3506745, 4585724, 4184339, 2670804, 2670804, 2670804, 2670804, 4184339, 4184339, 4184339, 4184339, 5934927, 3732112, 3796745, 2579146, 2336554]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240337, 127240337, 109283336, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986220, 75108275, 103358207, 100432974, 150904616, 162860960],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3607999, 3065443, 3065443, 3591183, 4523276, 2316246, 2316246, 2316246, 2316246, 4523276, 4523276, 4523276, 4523276, 5331267, 3818318, 3941953, 2555451, 2356380]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109283336, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986220, 87986220, 87986220, 69423985, 103358207, 100432974, 149802098, 162860960],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3607999, 3244909, 3244909, 4322583, 4523276, 2515114, 2515114, 2515114, 2515114, 4523276, 4523276, 4523276, 4523276, 5784921, 3818318, 3941953, 2573808, 2356380]⟩,
⟨48940,108173087259,11701783050,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 104632289, 101670998, 150303591, 164027453],[2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 3156529, 2898267, 2898267, 3957717, 4332573, 2290267, 2290267, 2290267, 2290267, 4332573, 4332573, 4332573, 4332573, 5574279, 3769686, 3889628, 2565458, 2336958]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519584, 130519585, 116942536, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 103947198, 101005296, 150161946, 163400214],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3353717, 2982013, 2982013, 4054406, 4435116, 2353774, 2353774, 2353774, 2353774, 4435116, 4435116, 4435116, 4435116, 5632402, 3793502, 3917764, 2567817, 2347402]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 104301572, 173737043, 173737043, 173737043, 173737043, 104301572, 104301572, 104301572, 104301572, 73331629, 110834353, 107697532, 150560020, 164944339],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 3784660, 3781182, 2190301, 2190301, 2190301, 2190301, 3781182, 3781182, 3781182, 3781182, 5469055, 3554081, 3663127, 2561189, 2321692]⟩,
⟨45067,106260227800,11520359996,0,0,0,0,[104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 96187069, 104214393, 104214393, 81995356, 87986220, 136712282, 136712282, 136712282, 136712282, 87986220, 87986220, 87986220, 87986220, 66242885, 103358207, 100432974, 149185096, 162860960],[3784213, 3784213, 3784213, 3784213, 3784213, 3784213, 3784213, 4121406, 3784213, 3784213, 4870382, 4523276, 2846047, 2846047, 2846047, 2846047, 4523276, 4523276, 4523276, 4523276, 6073609, 3818318, 3941953, 2584081, 2356380]⟩]
private theorem success : checkAll pk2_29_29_25_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_25_0 lg mn ≤ 102494389428070879 := by decide +kernel
theorem cert : Cert pk2_29_29_25_0 ![5000000000000,1490000000000,0,0] 102494389428070879 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_25_0 102494389428070879 ≤ 104840821086002305 := by decide +kernel
end pk2_29_29_25_0_v

namespace pk2_29_29_28_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166028648799,0,0,511370068],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112529034166,15411819789,0,192317659],
![0,0,0,0],
![0,0,0,732281287],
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
![3491344688469,120006322214,63530319207,1493956911],
![41655117377370,0,0,196482865],
![0,721013245918,61422439242,0],
![16137207159945,187077856603,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960515164437,102989229388,17104314037,569480010]
  | some i => match i.val with
    | 1 => ![440573480004,128863432287,17110409519,407732388]
    | 3 => ![440573480004,128863432287,17110409519,407732388]
    | 4 => ![440573480004,128863432287,17110409519,407732388]
    | 5 => ![973087204962,93910452978,17080395382,561149459]
    | 7 => ![1048169433714,94416704971,18364759986,519861612]
    | 9 => ![917969373917,95239754594,17104643415,597924739]
    | 10 => ![1065086355020,99442754131,18893720690,510559060]
    | 12 => ![849808484323,98629913686,20052073640,648210777]
    | 13 => ![1235055932151,93910452978,17080395382,504112804]
    | 15 => ![995723898065,93910452978,17080395382,548701448]
    | 16 => ![966603825585,93921492850,17080395382,565409477]
    | 17 => ![1076814983356,93910452978,17105172986,504112804]
    | 18 => ![1020272985987,94108499583,21103871451,535201941]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 100432974, 148042798, 162860960],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,128831732481,17105228294,135946601,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,128831732481,17105228294,135946601,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 100432974, 148042798, 162860960],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 103358207, 100432974, 149149538, 162860960],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3397523, 3397523, 5054315, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6090246, 3818318, 3941953, 2584673, 2356380]⟩,
⟨49888,94393270395,14247338246,0,0,0,0,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 82774772, 82505295, 154976162, 154976162, 154976162, 154976162, 82505295, 82505295, 82505295, 82505295, 67228564, 104916927, 101947580, 149376277, 163964613],[3512558, 3512558, 3512558, 3512558, 3512558, 3512558, 3512558, 4567091, 3154586, 3154586, 4824035, 4840060, 2487661, 2487661, 2487661, 2487661, 4840060, 4840060, 4840060, 4840060, 5984157, 3759791, 3877938, 2580898, 2338004]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 103358207, 100432974, 148983089, 162860960],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 5240239, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6172392, 3818318, 3941953, 2587444, 2356380]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 84310644, 158367291, 158367291, 158367291, 158367291, 84310644, 84310644, 84310644, 84310644, 67491953, 105526013, 102539428, 149427364, 164006895],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 4774972, 4732707, 2431199, 2431199, 2431199, 2431199, 4732707, 4732707, 4732707, 4732707, 5960255, 3738617, 3852924, 2580047, 2337300]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 88526750, 160188558, 160188558, 160188558, 160188558, 88526750, 88526750, 88526750, 88526750, 64140145, 106770044, 103936882, 148777251, 163468830],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 5487490, 4495980, 2400875, 2400875, 2400875, 2400875, 4495980, 4495980, 4495980, 4495980, 6281322, 3695370, 3793860, 2590872, 2346259]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 91889896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70138328, 103358207, 100432974, 149940651, 162860960],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3911828, 3397523, 3397523, 4326146, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5723209, 3818318, 3941953, 2571501, 2356380]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 80216818, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66412004, 103358207, 100432974, 149217898, 162860960],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3397523, 3397523, 4977956, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6058261, 3818318, 3941953, 2583535, 2356380]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 78796525, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65958612, 103358207, 100432974, 149129959, 162860960],[3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 4929779, 3398629, 3398629, 5076185, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6099407, 3818318, 3941953, 2584999, 2356380]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 103358207, 100432974, 149462783, 162860960],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3397523, 3397523, 4740956, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5943682, 3818318, 3941953, 2579458, 2356380]⟩,
⟨50132,94085138959,14317857687,0,0,0,0,[109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 85024750, 121074371, 121074371, 81414166, 92355918, 173479360, 173479360, 173479360, 173479360, 92355918, 92355918, 92355918, 92355918, 66794225, 104327918, 105176912, 149292033, 163894889],[3616208, 3616208, 3616208, 3616208, 3616208, 3616208, 3616208, 4690243, 3238052, 3238052, 4904942, 4302613, 2193413, 2193413, 2193413, 2193413, 4302613, 4302613, 4302613, 4302613, 6023574, 3780267, 3750753, 2582300, 2339165]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274, 102660274, 102660273, 102660274, 102660274, 102660274, 102660274, 80539507, 114687431, 114687431, 78499567, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 65863816, 103358206, 100432974, 149111572, 162860960],[3847816, 3847816, 3847816, 3847816, 3847816, 3847816, 3847816, 4956953, 3420135, 3420135, 5096723, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6108009, 3818318, 3941953, 2585305, 2356380]⟩]
private theorem success : checkAll pk2_29_29_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_28_0 lg mn ≤ 97225950203317798 := by decide +kernel
theorem cert : Cert pk2_29_29_28_0 ![5000000000000,1490000000000,0,0] 97225950203317798 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_28_0 97225950203317798 ≤ 99600982870265694 := by decide +kernel
end pk2_29_29_28_0_v

namespace pk2_29_29_29_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166028648800,0,0,511370068],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112529034166,15411819789,0,192317659],
![0,0,0,0],
![0,0,0,5238340],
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
![2620792060182,297992808712,0,1717600514],
![3491344688470,120006322214,63530319207,0],
![0,0,0,196482865],
![41655117377370,721013245918,61422439242,0],
![16137207159945,187077856603,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036282520718,93910452978,17080395382,526398269]
  | some i => match i.val with
    | 1 => ![440573480002,128863432287,17110409519,407732240]
    | 3 => ![440573480002,128863432287,17110409519,407732388]
    | 4 => ![440573480002,128863432287,17110409519,407732388]
    | 5 => ![973087204961,93910452978,17080395382,561149459]
    | 7 => ![1048169433713,94416704971,18364759986,519861612]
    | 9 => ![917969373916,95239754594,17104643415,597924739]
    | 10 => ![1065086355019,99442754131,18893720690,510559060]
    | 12 => ![849808484322,98629913686,20535142509,648210777]
    | 13 => ![1235055932150,93910452978,17080395382,504112804]
    | 15 => ![995723898064,93910452978,17080395382,548701448]
    | 16 => ![966603825584,93921492850,17080395382,565409477]
    | 17 => ![1076814983355,93910452978,17105172986,504112804]
    | 18 => ![1020272985986,94108499583,21103871451,535201941]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 61237961, 74161393, 134194540, 134194540, 134194540, 134194540, 74161393, 74161393, 74161393, 74161393, 60353500, 103358207, 100432974, 148042798, 162860960],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500917, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 100432974, 148042798, 162860960],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 103358207, 100432974, 149149538, 162860960],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3397523, 3397523, 5054315, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6090246, 3818318, 3941953, 2584673, 2356380]⟩,
⟨49888,94393270395,14247338246,0,0,0,0,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 82774772, 82505295, 154976162, 154976162, 154976162, 154976162, 82505295, 82505295, 82505295, 82505295, 67228564, 104916927, 101947580, 149376277, 163964613],[3512558, 3512558, 3512558, 3512558, 3512558, 3512558, 3512558, 4567091, 3154586, 3154586, 4824035, 4840060, 2487661, 2487661, 2487661, 2487661, 4840060, 4840060, 4840060, 4840060, 5984157, 3759791, 3877938, 2580898, 2338004]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 103358207, 100432974, 148983089, 162860960],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 5240239, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6172392, 3818318, 3941953, 2587444, 2356380]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 84310644, 158367291, 158367291, 158367291, 158367291, 84310644, 84310644, 84310644, 84310644, 67491953, 105526013, 102539428, 149427364, 164006895],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 4774972, 4732707, 2431199, 2431199, 2431199, 2431199, 4732707, 4732707, 4732707, 4732707, 5960255, 3738617, 3852924, 2580047, 2337300]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 88526750, 160188558, 160188558, 160188558, 160188558, 88526750, 88526750, 88526750, 88526750, 64140145, 106770044, 104506402, 148777251, 163468830],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 5487490, 4495980, 2400875, 2400875, 2400875, 2400875, 4495980, 4495980, 4495980, 4495980, 6281322, 3695370, 3774062, 2590872, 2346259]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 101145736, 115377671, 115377671, 91889896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70138328, 103358207, 100432974, 149940651, 162860960],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3911828, 3397523, 3397523, 4326146, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5723209, 3818318, 3941953, 2571501, 2356380]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 80216818, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66412004, 103358207, 100432974, 149217898, 162860960],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3397523, 3397523, 4977956, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6058261, 3818318, 3941953, 2583535, 2356380]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 78796525, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65958612, 103358207, 100432974, 149129959, 162860960],[3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 4929779, 3398629, 3398629, 5076185, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6099407, 3818318, 3941953, 2584999, 2356380]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 103358207, 100432974, 149462783, 162860960],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3397523, 3397523, 4740956, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5943682, 3818318, 3941953, 2579458, 2356380]⟩,
⟨50132,94085138959,14317857687,0,0,0,0,[109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 85024750, 121074371, 121074371, 81414166, 92355918, 173479360, 173479360, 173479360, 173479360, 92355918, 92355918, 92355918, 92355918, 66794225, 104327918, 105176912, 149292033, 163894889],[3616208, 3616208, 3616208, 3616208, 3616208, 3616208, 3616208, 4690243, 3238052, 3238052, 4904942, 4302613, 2193413, 2193413, 2193413, 2193413, 4302613, 4302613, 4302613, 4302613, 6023574, 3780267, 3750753, 2582300, 2339165]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 82195011, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67043490, 103358207, 100432974, 149340380, 162860960],[3556724, 3556724, 3556724, 3556724, 3556724, 3556724, 3556724, 4618790, 3397523, 3397523, 4858510, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6000953, 3818318, 3941953, 2581496, 2356380]⟩]
private theorem success : checkAll pk2_29_29_29_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_29_0 lg mn ≤ 96339644972534206 := by decide +kernel
theorem cert : Cert pk2_29_29_29_0 ![5000000000000,1490000000000,0,0] 96339644972534206 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_29_0 96339644972534206 ≤ 98686076630465632 := by decide +kernel
end pk2_29_29_29_0_v

namespace pk2_29_29_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166028648799,0,0,511370068],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112529034166,15411819789,0,192317659],
![0,0,0,0],
![0,0,0,621564692],
![1082375150299,24211775962,464841778,0],
![0,56126297763,5860586647,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335449187316,398772211608,71759674038,1655740438],
![4093671169650,0,0,0],
![0,0,0,0],
![42880160894602,901925822097,33612571314,0],
![16794677047302,0,24009626318,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960515148456,102989229388,17104314037,569480010]
  | some i => match i.val with
    | 1 => ![440573468959,128863432287,17110409519,407732388]
    | 3 => ![440573468959,128863432287,17110409519,407732388]
    | 4 => ![440573468959,128863432287,17110409519,407732388]
    | 5 => ![973087188981,93910452978,17080395357,561149459]
    | 7 => ![1048169417733,95478078783,18364759986,519861612]
    | 9 => ![917969357936,95239754594,17104643415,597924739]
    | 10 => ![1065086339040,99442754131,18893720690,510559060]
    | 12 => ![849808473278,97546207873,20535158871,648210777]
    | 13 => ![1235055916170,93910452978,17080395357,504113051]
    | 15 => ![995723882084,93910452978,17080395357,548701448]
    | 16 => ![966603809604,93921492850,17080395357,565409477]
    | 17 => ![1076814967375,93910452978,17105172986,504113051]
    | 18 => ![1025337790206,93910452978,21048163387,532416653]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463911, 112196064, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,128831732481,17105228294,135946601,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,128831732481,17105228294,135946601,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 105740591, 84171964, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70117104, 115463911, 112196064, 155454965, 169722927],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3397523, 3397523, 3731157, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5724899, 3395109, 3506743, 2479689, 2242129]⟩,
⟨49888,95454389539,14017448759,0,0,0,0,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 109402617, 88792057, 166785079, 166785079, 166785079, 166785079, 88792057, 88792057, 88792057, 88792057, 71286110, 117022631, 113710670, 155681704, 170826580],[3512558, 3512558, 3512558, 3512558, 3512558, 3512558, 3512558, 4567091, 3154586, 3154586, 3603853, 4482582, 2291044, 2291044, 2291044, 2291044, 4482582, 4482582, 4482582, 4482582, 5631858, 3351475, 3454090, 2475913, 2225447]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 103052297, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69258936, 115463910, 112196064, 155288516, 169722927],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 3831247, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5799900, 3395109, 3506743, 2482460, 2242129]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 110227711, 90597406, 170176208, 170176208, 170176208, 170176208, 90597406, 90597406, 90597406, 90597406, 71549499, 117631717, 114302518, 155732791, 170868862],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 3575170, 4391415, 2234582, 2234582, 2234582, 2234582, 4391415, 4391415, 4391415, 4391415, 5610894, 3334424, 3433516, 2475063, 2224936]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 99727843, 91308796, 181446440, 181446440, 181446440, 181446440, 91308796, 91308796, 91308796, 91308796, 68197691, 118875748, 116269492, 155082678, 170330797],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 3971755, 4355491, 2097204, 2097204, 2097204, 2097204, 4355491, 4355491, 4355491, 4355491, 5896208, 3299599, 3372558, 2485887, 2232008]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 101145736, 115377671, 115377671, 118517741, 84171964, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 74195874, 115463911, 112196064, 156246078, 169722927],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3911828, 3397523, 3397523, 3309621, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5400270, 3395109, 3506743, 2466517, 2242129]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 106844663, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70469550, 115463911, 112196064, 155523325, 169722927],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3397523, 3397523, 3692776, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5696847, 3395109, 3506743, 2478550, 2242129]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 105424369, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70016158, 115463911, 112196064, 155435386, 169722927],[3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 4929779, 3398629, 3398629, 3742150, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5732933, 3395109, 3506743, 2480015, 2242129]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 110799770, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 71732114, 115463910, 112196064, 155768210, 169722927],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3397523, 3397523, 3555283, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5596360, 3395109, 3506743, 2474473, 2242129]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 108289041, 98442282, 184911853, 184911853, 184911853, 184911853, 98442282, 98442282, 98442282, 98442282, 70930630, 115463910, 116874305, 155612755, 170769515],[3597389, 3597389, 3597389, 3597389, 3597389, 3597389, 3597389, 4667638, 3222898, 3222898, 3642564, 4026089, 2055357, 2055357, 2055357, 2055357, 4026089, 4026089, 4026089, 4026089, 5660150, 3395109, 3355627, 2477061, 2226136]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274, 102660273, 102660274, 102660274, 102660274, 102660274, 102660274, 80539507, 114687431, 114687431, 105127411, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 69921362, 115463911, 112196064, 155416999, 169722927],[3847816, 3847816, 3847816, 3847816, 3847816, 3847816, 3847816, 4956953, 3420135, 3420135, 3752473, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5740478, 3395109, 3506743, 2480321, 2242129]⟩]
private theorem success : checkAll pk2_29_29_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_4_0 lg mn ≤ 101451441498773820 := by decide +kernel
theorem cert : Cert pk2_29_29_4_0 ![5000000000000,1490000000000,0,0] 101451441498773820 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_4_0 101451441498773820 ≤ 103826474165721716 := by decide +kernel
end pk2_29_29_4_0_v

namespace pk2_29_29_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166028648799,0,0,511370068],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112529034166,15411819789,0,813882349],
![0,0,0,0],
![0,0,0,0],
![1082375150299,24211775962,464841778,0],
![0,56126297763,5860586647,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335449187316,252982069781,0,237804199],
![4093671169650,145790141827,71759674038,1241787133],
![42880160894602,0,0,176149108],
![0,901925822097,33612571314,0],
![16794677047302,0,24009626318,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036282504738,93910452978,17080395357,526398269]
  | some i => match i.val with
    | 1 => ![440573468959,128863432287,17110409519,407732388]
    | 3 => ![440573468959,128863432287,17110409519,407732388]
    | 4 => ![440573468959,128863432287,17110409519,407732388]
    | 5 => ![973087188981,93910452978,17080395357,561149459]
    | 7 => ![1058536555998,95151250102,18097247843,514160764]
    | 9 => ![917969357936,95239754594,17104643415,597924739]
    | 10 => ![1065086339040,99442754131,18893720690,510559060]
    | 12 => ![849808473278,97546207873,20535158871,648210777]
    | 13 => ![1235055916170,93910452978,17080395357,504113051]
    | 15 => ![995723882084,93910452978,17080395357,548701448]
    | 16 => ![966603809604,93921492850,17080395357,565409477]
    | 17 => ![1076814967375,93910452978,17105172986,504113051]
    | 18 => ![1025337790206,93910452978,21048163387,532416653]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463911, 112196064, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,128831732481,17105228294,135946601,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,128831732481,17105228294,135946601,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463911, 112196064, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 105740591, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70117104, 115463910, 112196064, 155454965, 169722927],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3397523, 3397523, 3731157, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5724899, 3395109, 3506743, 2479689, 2242129]⟩,
⟨49888,95127639278,14088238595,0,0,0,0,[113136829, 113136829, 113136829, 113136829, 113136829, 113136829, 113136829, 87896692, 122246649, 122246649, 109908253, 87828830, 164975776, 164975776, 164975776, 164975776, 87828830, 87828830, 87828830, 87828830, 71447521, 116697659, 113394895, 155713011, 170852492],[3474039, 3474039, 3474039, 3474039, 3474039, 3474039, 3474039, 4527797, 3205235, 3205235, 3586275, 4531224, 2321169, 2321169, 2321169, 2321169, 4531224, 4531224, 4531224, 4531224, 5619011, 3360572, 3465068, 2475392, 2225134]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 103052297, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 69258936, 115463911, 112196064, 155288516, 169722927],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 3831247, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5799900, 3395109, 3506743, 2482460, 2242129]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 110227711, 90597406, 170176208, 170176208, 170176208, 170176208, 90597406, 90597406, 90597406, 90597406, 71549499, 117631717, 114302518, 155732791, 170868862],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 3575170, 4391415, 2234582, 2234582, 2234582, 2234582, 4391415, 4391415, 4391415, 4391415, 5610894, 3334424, 3433516, 2475063, 2224936]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 99727843, 91308796, 181446440, 181446440, 181446440, 181446440, 91308796, 91308796, 91308796, 91308796, 68197691, 118875748, 116269492, 155082678, 170330797],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 3971755, 4355491, 2097204, 2097204, 2097204, 2097204, 4355491, 4355491, 4355491, 4355491, 5896208, 3299599, 3372558, 2485887, 2232008]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 101145736, 115377671, 115377671, 118517741, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 74195874, 115463910, 112196064, 156246078, 169722927],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3911828, 3397523, 3397523, 3309621, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5400270, 3395109, 3506743, 2466517, 2242129]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 106844663, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70469550, 115463911, 112196064, 155523325, 169722927],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3397523, 3397523, 3692776, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5696847, 3395109, 3506743, 2478550, 2242129]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 105424369, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70016158, 115463911, 112196064, 155435386, 169722927],[3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 4929779, 3398629, 3398629, 3742150, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5732933, 3395109, 3506743, 2480015, 2242129]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 110799770, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 71732114, 115463911, 112196064, 155768210, 169722927],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3397523, 3397523, 3555283, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5596360, 3395109, 3506743, 2474473, 2242129]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 108289041, 98442282, 184911853, 184911853, 184911853, 184911853, 98442282, 98442282, 98442282, 98442282, 70930630, 115463910, 116874305, 155612755, 170769515],[3597389, 3597389, 3597389, 3597389, 3597389, 3597389, 3597389, 4667638, 3222898, 3222898, 3642564, 4026089, 2055357, 2055357, 2055357, 2055357, 4026089, 4026089, 4026089, 4026089, 5660150, 3395109, 3355627, 2477061, 2226136]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 108822855, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 71101036, 115463910, 112196064, 155645807, 169722927],[3556724, 3556724, 3556724, 3556724, 3556724, 3556724, 3556724, 4618790, 3397523, 3397523, 3624007, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5646588, 3395109, 3506743, 2476511, 2242129]⟩]
private theorem success : checkAll pk2_29_29_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_5_0 lg mn ≤ 100565136489786985 := by decide +kernel
theorem cert : Cert pk2_29_29_5_0 ![5000000000000,1490000000000,0,0] 100565136489786985 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_5_0 100565136489786985 ≤ 102911568147718411 := by decide +kernel
end pk2_29_29_5_0_v

namespace pk2_29_29_8_0_v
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
![399624929975,39887151921,0,92908209],
![0,17407566881,5629950297,630581811],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2573464816113,418395342950,0,1821796913],
![3491344688469,0,63208143601,0],
![43743093049890,0,0,162443081],
![0,704590244410,41897981821,0],
![16794677047302,203507425382,23215128593,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394656572137,103737251800,18836491138,512733832]
  | some i => match i.val with
    | 1 => ![440573141268,121082151245,18866505302,406453803]
    | 3 => ![415824980404,121543741548,18866505302,430989624]
    | 4 => ![415824980404,121543741548,18866505302,430989624]
    | 5 => ![1429690464133,104146371613,18836491138,499165248]
    | 7 => ![1449139939988,104190400524,18836491138,498229626]
    | 9 => ![1330170143648,103834964826,18836491138,539711695]
    | 10 => ![1564668535118,106286510445,18836491138,465849665]
    | 12 => ![1440713103152,104660116643,20702494820,495451443]
    | 13 => ![1850920711916,103933758200,18836491138,503683106]
    | 15 => ![1485833502930,105036546413,18836491138,480249528]
    | 16 => ![1651897621335,108055570230,19886586800,428946190]
    | 17 => ![1604993373317,107028750909,19321936217,441343831]
    | 18 => ![1736811673727,109914493087,24997985248,406507706]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103705392, 103364560, 154422962, 169722927],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 6218380, 5102318, 3653851, 3653851, 3653851, 3653851, 5102318, 5102318, 5102318, 5102318, 6643332, 3803644, 3818049, 2496871, 2242129]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 103364560, 154348225, 169722927],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3818318, 3818049, 2498116, 2242129]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 103364560, 154348225, 169722927],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3818318, 3818049, 2498116, 2242129]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 104718748, 103364560, 155937980, 169722927],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3676658, 3372718, 3372718, 4460863, 4523276, 2591131, 2591131, 2591131, 2591131, 4523276, 4523276, 4523276, 4523276, 5864249, 3766680, 3818049, 2471647, 2242129]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986220, 87986220, 87986220, 68852676, 104802891, 103364560, 155996715, 169722927],[3366396, 3366396, 3366396, 3366396, 3366396, 3366396, 3366396, 3625909, 3328442, 3328442, 4412959, 4523276, 2564797, 2564797, 2564797, 2564797, 4523276, 4523276, 4523276, 4523276, 5836768, 3763755, 3818049, 2470669, 2242129]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986221, 140668575, 140668575, 140668575, 140668575, 87986221, 87986221, 87986221, 87986221, 67000355, 104123620, 103364560, 155637441, 169722927],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 4729284, 4523276, 2759184, 2759184, 2759184, 2759184, 4523276, 4523276, 4523276, 4523276, 6004868, 3787369, 3818049, 2476650, 2242129]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 106375178, 103364560, 156345597, 169722927],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3339808, 3065443, 3065443, 4137532, 4523276, 2408373, 2408373, 2408373, 2408373, 4523276, 4523276, 4523276, 4523276, 5682372, 3709097, 3818049, 2464860, 2242129]⟩,
⟨51784,104634224238,12539291313,0,0,0,0,[117160142, 117160142, 117160142, 117160142, 117160142, 117160142, 117160142, 108135645, 117160142, 117160142, 89759773, 94698049, 149658031, 149658031, 149658031, 149658031, 94698049, 94698049, 94698049, 94698049, 68721472, 105700562, 105564900, 155971267, 171066237],[3347625, 3347625, 3347625, 3347625, 3347625, 3347625, 3347625, 3647897, 3347625, 3347625, 4433714, 4184339, 2576207, 2576207, 2576207, 2576207, 4184339, 4184339, 4184339, 4184339, 5848675, 3732549, 3737265, 2471092, 2222553]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986220, 75108275, 104312424, 103364560, 157210043, 169722927],[3403244, 3403244, 3403244, 3403244, 3403244, 3403244, 3403244, 3704069, 3065443, 3065443, 3591183, 4523276, 2316246, 2316246, 2316246, 2316246, 4523276, 4523276, 4523276, 4523276, 5331267, 3780805, 3818049, 2450467, 2242129]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986220, 87986220, 87986220, 69423985, 106375178, 103364560, 156107525, 169722927],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3530167, 3244909, 3244909, 4322583, 4523276, 2515114, 2515114, 2515114, 2515114, 4523276, 4523276, 4523276, 4523276, 5784921, 3709097, 3818049, 2468824, 2242129]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 107649261, 104602583, 156609018, 170889420],[2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 3156529, 2898267, 2898267, 3957717, 4332573, 2290267, 2290267, 2290267, 2290267, 4332573, 4332573, 4332573, 4332573, 5574279, 3664805, 3770718, 2460474, 2224688]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 120466049, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 106964169, 103936882, 156467373, 170262181],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3255081, 2982013, 2982013, 4054406, 4435116, 2353774, 2353774, 2353774, 2353774, 4435116, 4435116, 4435116, 4435116, 5632402, 3688621, 3793860, 2462832, 2233151]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 110145735, 173737043, 173737043, 173737043, 173737043, 110145735, 110145735, 110145735, 110145735, 73331629, 113851325, 110629118, 156865447, 171806306],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 3784660, 3578019, 2190301, 2190301, 2190301, 2190301, 3578019, 3578019, 3578019, 3578019, 5469055, 3449201, 3561215, 2456204, 2213616]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 87513441, 87986220, 145912682, 145912682, 145912682, 145912682, 87986220, 87986220, 87986220, 87986220, 68004390, 103936882, 103364560, 155832182, 169722927],[3464376, 3464376, 3464376, 3464376, 3464376, 3464376, 3464376, 3793860, 3464376, 3464376, 4547150, 4523276, 2644045, 2644045, 2644045, 2644045, 4523276, 4523276, 4523276, 4523276, 5913751, 3793860, 3818049, 2473408, 2242129]⟩]
private theorem success : checkAll pk2_29_29_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_8_0 lg mn ≤ 104898131679814060 := by decide +kernel
theorem cert : Cert pk2_29_29_8_0 ![5000000000000,1490000000000,0,0] 104898131679814060 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_8_0 104898131679814060 ≤ 107273164346761956 := by decide +kernel
end pk2_29_29_8_0_v

namespace pk2_29_29_9_0_v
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
![399624929975,56887966716,5629950297,723490019],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2573464816112,310660416549,0,339476244],
![3491344688469,107734926403,63208143601,1644763750],
![43743093049890,0,0,0],
![0,908097669792,41897981821,0],
![16794677047302,0,23215128593,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1281519797287,106286510445,18836491138,560066727]
  | some i => match i.val with
    | 1 => ![440573141269,121082151245,18866505302,406453803]
    | 3 => ![415824980405,121082151245,18866505302,430989624]
    | 4 => ![415824980405,121082151245,18866505302,430989624]
    | 5 => ![1429690464134,106286510445,18836491138,499165794]
    | 7 => ![1449139939989,106286510445,18836491138,492612270]
    | 9 => ![1330170143649,106286510445,18836491138,539711695]
    | 10 => ![1564668535119,106286510445,18836491138,465849665]
    | 12 => ![1379669200432,107209375287,21750297592,519001378]
    | 13 => ![1850920711917,106286510445,18836491138,465849665]
    | 15 => ![1485833502931,106286510445,18836491138,480249528]
    | 16 => ![1651897621336,108229052539,19886586800,428946190]
    | 17 => ![1604993373318,107028750909,19321936217,441343831]
    | 18 => ![1736811673728,109914493087,23372915167,406507706]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103705392, 103364560, 154422962, 169722927],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 6218380, 5102318, 3653851, 3653851, 3653851, 3653851, 5102318, 5102318, 5102318, 5102318, 6643332, 3803644, 3818049, 2496871, 2242129]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 103364560, 154348225, 169722927],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3818318, 3818049, 2498116, 2242129]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 103358206, 103364560, 154348225, 169722927],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3818318, 3818049, 2498116, 2242129]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 103936882, 103364560, 155937980, 169722927],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3676658, 3372718, 3372718, 4460863, 4523276, 2591131, 2591131, 2591131, 2591131, 4523276, 4523276, 4523276, 4523276, 5864249, 3793860, 3818049, 2471647, 2242129]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986220, 87986220, 87986220, 68852676, 103936882, 103364560, 155996715, 169722927],[3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3625909, 3328442, 3328442, 4412959, 4523276, 2564797, 2564797, 2564797, 2564797, 4523276, 4523276, 4523276, 4523276, 5836768, 3793860, 3818049, 2470669, 2242129]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986220, 87986220, 67000355, 103936882, 103364560, 155637441, 169722927],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 4729284, 4523276, 2759184, 2759184, 2759184, 2759184, 4523276, 4523276, 4523276, 4523276, 6004868, 3793860, 3818049, 2476650, 2242129]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 103936882, 103364560, 156345597, 169722927],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3607999, 3065443, 3065443, 4137532, 4523276, 2408373, 2408373, 2408373, 2408373, 4523276, 4523276, 4523276, 4523276, 5682372, 3793860, 3818049, 2464860, 2242129]⟩,
⟨51784,107182871207,11970633882,0,0,0,0,[112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 103553878, 112196002, 112196002, 86782452, 94698049, 144693891, 144693891, 144693891, 144693891, 94698049, 94698049, 94698049, 94698049, 67771040, 105700562, 106800220, 155786922, 170913664],[3506745, 3506745, 3506745, 3506745, 3506745, 3506745, 3506745, 3810048, 3506745, 3506745, 4585724, 4184339, 2670804, 2670804, 2670804, 2670804, 4184339, 4184339, 4184339, 4184339, 5934927, 3732549, 3694321, 2474162, 2224395]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986220, 75108275, 103936882, 103364560, 157210043, 169722927],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3607999, 3065443, 3065443, 3591183, 4523276, 2316246, 2316246, 2316246, 2316246, 4523276, 4523276, 4523276, 4523276, 5331267, 3793860, 3818049, 2450467, 2242129]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109283336, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986220, 87986220, 87986220, 69423985, 103936882, 103364560, 156107525, 169722927],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3607999, 3244909, 3244909, 4322583, 4523276, 2515114, 2515114, 2515114, 2515114, 4523276, 4523276, 4523276, 4523276, 5784921, 3793860, 3818049, 2468824, 2242129]⟩,
⟨48940,108202303795,11695705689,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 107649261, 104602583, 156609018, 170889420],[2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 3156529, 2898267, 2898267, 3957717, 4332573, 2290267, 2290267, 2290267, 2290267, 4332573, 4332573, 4332573, 4332573, 5574279, 3664805, 3770718, 2460474, 2224688]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 116942536, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 105355372, 103936882, 156467373, 170262181],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3353717, 2982013, 2982013, 4054406, 4435116, 2353774, 2353774, 2353774, 2353774, 4435116, 4435116, 4435116, 4435116, 5632402, 3744549, 3793860, 2462832, 2233151]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 104301572, 173737043, 173737043, 173737043, 173737043, 104301572, 104301572, 104301572, 104301572, 73331629, 110870295, 108713225, 156865447, 171806306],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 3784660, 3781182, 2190301, 2190301, 2190301, 2190301, 3781182, 3781182, 3781182, 3781182, 5469055, 3552831, 3627818, 2456204, 2213616]⟩,
⟨45067,106260227800,11520359996,0,0,0,0,[104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 96187069, 104214393, 104214393, 81995356, 87986220, 136712282, 136712282, 136712282, 136712282, 87986220, 87986220, 87986220, 87986220, 66242885, 103936882, 103364560, 155490523, 169722927],[3784213, 3784213, 3784213, 3784213, 3784213, 3784213, 3784213, 4121406, 3784213, 3784213, 4870382, 4523276, 2846047, 2846047, 2846047, 2846047, 4523276, 4523276, 4523276, 4523276, 6073609, 3793860, 3818049, 2479097, 2242129]⟩]
private theorem success : checkAll pk2_29_29_9_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_9_0 lg mn ≤ 104583739650214060 := by decide +kernel
theorem cert : Cert pk2_29_29_9_0 ![5000000000000,1490000000000,0,0] 104583739650214060 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_9_0 104583739650214060 ≤ 106930171308145486 := by decide +kernel
end pk2_29_29_9_0_v

namespace pk2_29_4_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487435088939,0,0,378911291],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,749977983,0,68137968],
![0,0,0,0],
![0,0,0,0],
![1497799101449,26399143300,8879786683,574801328],
![0,73082801539,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1902356554800,425965032827,0,343595040],
![6101699898751,0,77121553248,1085421360],
![42442277363392,0,0,159057570],
![0,857874914103,53087202272,0],
![17341332898281,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1496612888816,117167588986,18863204717,476617772]
  | some i => match i.val with
    | 1 => ![440573275635,121082151245,18866505302,406453803]
    | 3 => ![415824746647,121082151245,18866505302,430989624]
    | 4 => ![415824746647,121082151245,18866505302,430989624]
    | 5 => ![1429690267360,106286510445,18836490613,499165210]
    | 7 => ![1449139743214,106286510445,18836490613,492612270]
    | 9 => ![1330169946874,106286510445,18836490613,539711695]
    | 10 => ![1564668669484,106286510445,18836490613,461853867]
    | 12 => ![1401767926286,106286510445,21483056302,509755375]
    | 13 => ![1564668669484,106286510445,18836490613,461853867]
    | 15 => ![1485833637296,106286510445,18836490613,480249528]
    | 16 => ![1651897424562,108140741299,19886586275,428946190]
    | 17 => ![1604993507683,107028750909,19321935691,441344419]
    | 18 => ![1736811514854,109914493087,24997995573,406507706]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 118315194, 89557786, 187224499, 187224499, 187224499, 187224499, 89557786, 89557786, 89557786, 89557786, 67388104, 127199363, 123599381, 159667295, 175429710],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 3315291, 4443914, 2027430, 2027430, 2027430, 2027430, 4443914, 4443914, 4443914, 4443914, 5969679, 3066590, 3167367, 2409554, 2169861]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002778, 127199362, 123599381, 159592557, 175429710],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 3349081, 4490054, 2027430, 2027430, 2027430, 2027430, 4490054, 4490054, 4490054, 4490054, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 127199363, 123599381, 159592557, 175429710],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 3349081, 4490054, 2027430, 2027430, 2027430, 2027430, 4490054, 4490054, 4490054, 4490054, 6004648, 3066590, 3167367, 2410798, 2169861]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 142784005, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 75199132, 127199363, 123599381, 161182312, 175429710],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3676658, 3372718, 3372718, 2712738, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5324983, 3066590, 3167367, 2384329, 2169861]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 143732625, 99673474, 187224499, 170456466, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75501954, 127199362, 123599381, 161241047, 175429710],[3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3625909, 3328442, 3328442, 2691910, 3974053, 2027430, 2229916, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5304040, 3066591, 3167367, 2383351, 2169861]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 137930049, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 73649633, 127199362, 123599381, 160881773, 175429710],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 2819310, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5443745, 3066591, 3167367, 2389333, 2169861]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 110060000, 127240336, 127240336, 149367373, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 77300700, 127199363, 123599381, 161589930, 175429710],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3581000, 3065443, 3065443, 2581046, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5179637, 3066590, 3167367, 2377542, 2169861]⟩,
⟨51784,106260227800,12176495281,0,0,0,0,[113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 105212537, 113993085, 113993085, 141422125, 107048402, 205104556, 205104556, 205104556, 205104556, 107048402, 107048402, 107048402, 107048402, 74764387, 127199362, 126719957, 161097990, 176675681],[3444273, 3444273, 3444273, 3444273, 3444273, 3444273, 3444273, 3749514, 3444273, 3444273, 2742639, 3685693, 1819893, 1819893, 1819893, 1819893, 3685693, 3685693, 3685693, 3685693, 5355051, 3066591, 3080011, 2385733, 2154815]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 110060000, 127240337, 127240337, 149367373, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 77300700, 127199363, 123599381, 161589930, 175429710],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3581000, 3065443, 3065443, 2581046, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5179637, 3066590, 3167367, 2377542, 2169861]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 110060000, 120829392, 120829392, 145522308, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 76073263, 127199363, 123599381, 161351858, 175429710],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3581000, 3244909, 3244909, 2652616, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5264528, 3066590, 3167367, 2381506, 2169861]⟩,
⟨48940,108114013745,11714070992,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 153621836, 103449891, 194318038, 194318038, 194318038, 194318038, 103449891, 103449891, 103449891, 103449891, 78658826, 128473445, 124837404, 161853350, 176596203],[2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 3156529, 2898267, 2898267, 2510210, 3814443, 1941771, 1941771, 1941771, 1941771, 3814443, 3814443, 3814443, 3814443, 5085708, 3030924, 3132710, 2373157, 2155774]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 117297946, 130519585, 130519585, 151334154, 101419261, 190503747, 190503747, 190503747, 190503747, 101419261, 101419261, 101419261, 101419261, 77928543, 127788354, 124171702, 161711706, 175968964],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3343768, 2982013, 2982013, 2548299, 3900267, 1987831, 1987831, 1987831, 1987831, 3900267, 3900267, 3900267, 3900267, 5136215, 3050102, 3151346, 2375515, 2163349]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 157763386, 119417795, 228848452, 228848452, 228848452, 228848452, 119417795, 119417795, 119417795, 119417795, 79980907, 131002416, 130863938, 162109780, 177513089],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 2441254, 3284425, 1624399, 1624399, 1624399, 1624399, 3284425, 3284425, 3284425, 3284425, 4994272, 2971412, 2974452, 2368887, 2144702]⟩,
⟨57995,117138695508,18857591365,0,0,0,0,[121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 112331328, 121705977, 121705977, 146048054, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 76241094, 127199363, 123599381, 161384410, 175429710],[3220371, 3220371, 3220371, 3220371, 3220371, 3220371, 3220371, 3502041, 3220371, 3220371, 2641073, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5252920, 3066590, 3167367, 2380964, 2169861]⟩]
private theorem success : checkAll pk2_29_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_4_0_0 lg mn ≤ 112588391899256423 := by decide +kernel
theorem cert : Cert pk2_29_4_0_0 ![5000000000000,1490000000000,0,0] 112588391899256423 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_4_0_0 112588391899256423 ≤ 115035255297045683 := by decide +kernel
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
![1606208902162,22045765824,7305314132,0],
![0,76502316969,0,476997037],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1978075671509,423283808917,0,322617809],
![6101699898751,0,79930310192,999905139],
![42442277363392,0,0,128208657],
![0,857874914103,28261052357,0],
![17341332898281,0,24826149916,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1038089667106,116042120838,19075632184,525408482]
  | some i => match i.val with
    | 1 => ![440573235200,126551279892,17632220909,407732388]
    | 3 => ![440573235200,126551279892,17632220909,407732388]
    | 4 => ![440573235200,126551279892,17632220909,407732388]
    | 5 => ![973086992207,92764520054,17602206219,565897477]
    | 7 => ![1068025004923,93709449923,18696751017,535255277]
    | 9 => ![917969161162,92764520054,17626454804,597924739]
    | 10 => ![1065086293856,96224341063,19605983323,510562376]
    | 12 => ![849808239520,95070973332,21082963107,648210777]
    | 13 => ![1234432183803,92764520054,17602206219,565897477]
    | 15 => ![995723685310,92764520054,17602206219,565897477]
    | 16 => ![941845640382,92764520054,17602206219,581961773]
    | 17 => ![1076815101740,93910452978,17602206219,565897477]
    | 18 => ![1044333314336,93167687902,21186055807,521974296]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126520134869,17626914479,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 127199362, 123599381, 159592557, 175429710],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 3464368, 4641252, 2266637, 2266637, 2266637, 2266637, 4641252, 4641252, 4641252, 4641252, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,126520134869,17626914479,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 127199362, 123599381, 159592557, 175429710],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 3464368, 4641252, 2266637, 2266637, 2266637, 2266637, 4641252, 4641252, 4641252, 4641252, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,126520134869,17626914479,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 127199362, 123599381, 159592557, 175429710],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 3464368, 4641252, 2266637, 2266637, 2266637, 2266637, 4641252, 4641252, 4641252, 4641252, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨53888,92741481908,16797252098,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 131289819, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72708836, 127199362, 123599381, 160699297, 175429710],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3379230, 3379230, 2965102, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5518623, 3066591, 3167367, 2392371, 2169861]⟩,
⟨49888,93686185048,14400526970,0,0,0,0,[114150983, 114150983, 114150983, 114150983, 114150983, 114150983, 114150983, 88608884, 126178141, 126178141, 135920277, 93509867, 175646911, 175646911, 175646911, 175646911, 93509867, 93509867, 93509867, 93509867, 74186989, 128527761, 124890182, 160985998, 176582991],[3438783, 3438783, 3438783, 3438783, 3438783, 3438783, 3438783, 4491832, 3095178, 3095178, 2863436, 4244340, 2167238, 2167238, 2167238, 2167238, 4244340, 4244340, 4244340, 4244340, 5400977, 3029404, 3131233, 2387598, 2155934]⟩,
⟨53272,92741481908,17621192767,0,0,0,0,[98112947, 98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 128601524, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 71850668, 127199362, 123599381, 160532848, 175429710],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 3027339, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5586924, 3066591, 3167367, 2395143, 2169861]⟩,
⟨58946,96200472759,19600232660,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 135776939, 96682810, 181606900, 181606900, 181606900, 181606900, 96682810, 96682810, 96682810, 96682810, 74141231, 129598244, 125930369, 160977123, 176575646],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 2866583, 4100453, 2095267, 2095267, 2095267, 2095267, 4100453, 4100453, 4100453, 4100453, 5404619, 3002242, 3102114, 2387746, 2156023]⟩,
⟨51784,95047381770,14678320093,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 125277070, 94827526, 191766102, 191766102, 191766102, 191766102, 94827526, 94827526, 94827526, 94827526, 70789423, 129905821, 127703437, 160327010, 176037580],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 3120403, 4178867, 1972587, 1972587, 1972587, 1972587, 4178867, 4178867, 4178867, 4178867, 5671389, 2995489, 3052480, 2398570, 2162520]⟩,
⟨46746,92741481908,12537309214,0,0,0,0,[109734414, 109734414, 109734414, 109734414, 109734414, 109734414, 109734414, 101098907, 118902578, 118902578, 144036538, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 76777892, 127199362, 123599381, 161488527, 175429710],[3592318, 3592318, 3592318, 3592318, 3592318, 3592318, 3592318, 3913807, 3298848, 3298848, 2685237, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5215795, 3066591, 3167367, 2379231, 2169861]⟩,
⟨49416,92741481908,14416825078,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 118450550, 118450550, 132393890, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 73061282, 127199362, 123599381, 160767657, 175429710],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3311502, 3311502, 2940861, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5490572, 3066591, 3167367, 2391233, 2169861]⟩,
⟨48940,92741481908,14911726971,0,0,0,0,[100664875, 100664875, 100664875, 100664875, 100664875, 100664875, 100664875, 79138234, 112692032, 112692032, 129766064, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72222417, 127199362, 123599381, 160604952, 175429710],[3932151, 3932151, 3932151, 3932151, 3932151, 3932151, 3932151, 5052552, 3489502, 3489502, 2998557, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5557337, 3066591, 3167367, 2393942, 2169861]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 118902578, 118902578, 136348997, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74323846, 127199362, 123599381, 161012543, 175429710],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3298848, 3298848, 2854023, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5390085, 3066591, 3167367, 2387156, 2169861]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 134764751, 102009153, 192463001, 192463001, 192463001, 192463001, 102009153, 102009153, 102009153, 102009153, 73818117, 127766143, 127766143, 160914452, 176523776],[3526811, 3526811, 3526811, 3526811, 3526811, 3526811, 3526811, 4582858, 3166063, 3166063, 2888807, 3875336, 1964172, 1964172, 1964172, 1964172, 3875336, 3875336, 3875336, 3875336, 5430335, 3050724, 3050724, 2388789, 2156649]⟩,
⟨57995,116013497408,19069967861,0,0,0,0,[110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 86362010, 122978615, 122978615, 134460215, 94775207, 178023700, 178023700, 178023700, 178023700, 94775207, 94775207, 94775207, 94775207, 73720902, 128954660, 125304999, 160895597, 176508170],[3550010, 3550010, 3550010, 3550010, 3550010, 3550010, 3550010, 4610725, 3184745, 3184745, 2895493, 4181078, 2138536, 2138536, 2138536, 2138536, 4181078, 4181078, 4181078, 4181078, 5438073, 3017453, 3119621, 2389103, 2156837]⟩]
private theorem success : checkAll pk2_29_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_4_4_0 lg mn ≤ 107577393556893645 := by decide +kernel
theorem cert : Cert pk2_29_4_4_0 ![5000000000000,1490000000000,0,0] 107577393556893645 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_4_4_0 107577393556893645 ≤ 110024256954682905 := by decide +kernel
end pk2_29_4_4_0_v

namespace pk2_29_5_0_0_v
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
![1497799101449,26668476677,3275587393,574801328],
![0,73279307940,5604199291,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1902356554800,228192332089,77121553248,1588073967],
![6101699898751,197772700738,0,0],
![0,0,0,0],
![42442277363392,641196868130,53087202272,0],
![17341332898281,216678045974,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394656706503,103737251800,18836490613,512730741]
  | some i => match i.val with
    | 1 => ![440573275635,121082151245,18866505302,406453803]
    | 3 => ![415824746647,121082151245,18866505302,430989624]
    | 4 => ![415824746647,121082151245,18866505302,430989624]
    | 5 => ![1429690267360,104146371613,18836490613,499165210]
    | 7 => ![1449139743214,104190400524,18836490613,498229626]
    | 9 => ![1330169946874,103834964826,18836490613,539711695]
    | 10 => ![1564668669484,106286510445,18836490613,461853867]
    | 12 => ![1446596261065,104414422482,20940912603,493469248]
    | 13 => ![1850920846282,103933758200,18836490613,503683106]
    | 15 => ![1485833637296,105036546413,18836490613,480249528]
    | 16 => ![1651897424562,108055570230,19886586275,428946190]
    | 17 => ![1604993507683,107028750909,19321935691,441343992]
    | 18 => ![1736811514854,109914493087,24326410927,406507706]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 118315194, 89557786, 187224499, 187224499, 187224499, 187224499, 89557786, 89557786, 89557786, 89557786, 67388104, 127199362, 123599381, 159667295, 175429710],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 3315291, 4443914, 2027430, 2027430, 2027430, 2027430, 4443914, 4443914, 4443914, 4443914, 5969679, 3066591, 3167367, 2409554, 2169861]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 127199362, 123599381, 159592557, 175429710],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 3349081, 4490054, 2027430, 2027430, 2027430, 2027430, 4490054, 4490054, 4490054, 4490054, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002778, 127199362, 123599381, 159592557, 175429710],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 3349081, 4490054, 2027430, 2027430, 2027430, 2027430, 4490054, 4490054, 4490054, 4490054, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 142784005, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 75199132, 127199362, 123599381, 161182312, 175429710],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3676658, 3372718, 3372718, 2712738, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5324983, 3066591, 3167367, 2384329, 2169861]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 143732625, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75501954, 127199362, 123599381, 161241047, 175429710],[3366396, 3366396, 3366396, 3366396, 3366396, 3366396, 3366396, 3625909, 3328442, 3328442, 2691910, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5304040, 3066591, 3167367, 2383351, 2169861]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 137930049, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 73649633, 127199362, 123599381, 160881773, 175429710],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 2819310, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5443745, 3066591, 3167367, 2389333, 2169861]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 149367373, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 77300700, 127199362, 123599381, 161589930, 175429710],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3339808, 3065443, 3065443, 2581046, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5179637, 3066591, 3167367, 2377542, 2169861]⟩,
⟨51784,104388589030,12594097761,0,0,0,0,[117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 108577229, 117638579, 117638579, 143608567, 107242667, 201442306, 201442306, 201442306, 201442306, 107242667, 107242667, 107242667, 107242667, 75462352, 128151340, 126080790, 161233366, 176787725],[3334232, 3334232, 3334232, 3334232, 3334232, 3334232, 3334232, 3632546, 3334232, 3334232, 2694634, 3678940, 1855740, 1855740, 1855740, 1855740, 3678940, 3678940, 3678940, 3678940, 5306779, 3039941, 3097903, 2383479, 2153462]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240337, 127240337, 149367373, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 81757553, 127199362, 123599381, 162454376, 175429710],[3403244, 3403244, 3403244, 3403244, 3403244, 3403244, 3403244, 3704069, 3065443, 3065443, 2581046, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 4884523, 3066591, 3167367, 2363150, 2169861]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 145522308, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 76073263, 127199362, 123599381, 161351858, 175429710],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3530167, 3244909, 3244909, 2652616, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5264528, 3066591, 3167367, 2381506, 2169861]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 153621836, 103449891, 194318038, 194318038, 194318038, 194318038, 103449891, 103449891, 103449891, 103449891, 78658826, 128473445, 124837404, 161853350, 176596203],[2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 3156529, 2898267, 2898267, 2510210, 3814443, 1941771, 1941771, 1941771, 1941771, 3814443, 3814443, 3814443, 3814443, 5085708, 3030924, 3132710, 2373157, 2155774]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 120466049, 130519585, 130519585, 151334154, 101419261, 190503747, 190503747, 190503747, 190503747, 101419261, 101419261, 101419261, 101419261, 77928543, 127788354, 124171702, 161711706, 175968964],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3255081, 2982013, 2982013, 2548299, 3900267, 1987831, 1987831, 1987831, 1987831, 3900267, 3900267, 3900267, 3900267, 5136215, 3050102, 3151346, 2375515, 2163349]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 157763386, 119417795, 224311804, 224311804, 224311804, 224311804, 119417795, 119417795, 119417795, 119417795, 79980907, 133117773, 130072165, 162109780, 177513089],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 2441254, 3284425, 1661751, 1661751, 1661751, 1661751, 3284425, 3284425, 3284425, 3284425, 4994272, 2924968, 2991837, 2368887, 2144702]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 141075285, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 74653668, 127199362, 123599381, 161076515, 175429710],[3464376, 3464376, 3464376, 3464376, 3464376, 3464376, 3464376, 3793860, 3464376, 3464376, 2750254, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5363834, 3066591, 3167367, 2386091, 2169861]⟩]
private theorem success : checkAll pk2_29_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_5_0_0 lg mn ≤ 110904249617305765 := by decide +kernel
theorem cert : Cert pk2_29_5_0_0 ![5000000000000,1490000000000,0,0] 110904249617305765 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_5_0_0 110904249617305765 ≤ 113279282284253661 := by decide +kernel
end pk2_29_5_0_0_v

namespace pk2_29_5_4_0_v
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
![1606208902162,23377778049,4247034932,0],
![0,76499606361,3580090589,538781510],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1978075671509,221578185422,0,1291674034],
![6101699898751,201705623496,79930310192,0],
![0,0,0,159057570],
![42442277363392,857874914103,28262605240,0],
![17341332898281,0,24824597032,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960515282821,102989229388,17104314037,569480010]
  | some i => match i.val with
    | 1 => ![440573235200,128863432287,17110409519,407732240]
    | 3 => ![440573235200,128863432287,17110409519,407732388]
    | 4 => ![440573235200,128863432287,17110409519,407732388]
    | 5 => ![973086992207,93910452978,17080394831,561149459]
    | 7 => ![1042728929376,95140531975,18505333704,522853410]
    | 9 => ![917969161162,95239754594,17104643415,597924739]
    | 10 => ![1065086293856,99442754131,18893720690,510559060]
    | 12 => ![849808239520,97546207873,20535172940,648210777]
    | 13 => ![1235056050535,93910452978,17080394831,504113006]
    | 15 => ![995723685310,93910452978,17080394831,548701448]
    | 16 => ![966603612830,93921492850,17080394831,565409477]
    | 17 => ![1076815101740,93910452978,17105172986,504113006]
    | 18 => ![1025337956544,93910452978,20343246185,532416653]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 113415033, 85848647, 168250965, 168250965, 168250965, 168250965, 85848647, 85848647, 85848647, 85848647, 67002779, 127199362, 123599381, 159592557, 175429710],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500917, 5210047, 5210047, 3464368, 4641252, 2266637, 2266637, 2266637, 2266637, 4641252, 4641252, 4641252, 4641252, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 127199362, 123599381, 159592557, 175429710],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 3464368, 4641252, 2266637, 2266637, 2266637, 2266637, 4641252, 4641252, 4641252, 4641252, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 127199362, 123599381, 159592557, 175429710],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 3464368, 4641252, 2266637, 2266637, 2266637, 2266637, 4641252, 4641252, 4641252, 4641252, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 131289819, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72708836, 127199362, 123599381, 160699297, 175429710],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3397523, 3397523, 2965102, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5518623, 3066591, 3167367, 2392371, 2169861]⟩,
⟨49888,95116923723,14090560100,0,0,0,0,[111447301, 111447301, 111447301, 111447301, 111447301, 111447301, 111447301, 86710217, 123474458, 123474458, 134686486, 94698049, 177878768, 177878768, 177878768, 177878768, 94698049, 94698049, 94698049, 94698049, 73793133, 128928628, 125279705, 160909606, 176519766],[3532773, 3532773, 3532773, 3532773, 3532773, 3532773, 3532773, 4590019, 3170864, 3170864, 2890525, 4184339, 2140287, 2140287, 2140287, 2140287, 4184339, 4184339, 4184339, 4184339, 5432324, 3018182, 3120329, 2388870, 2156697]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 128601524, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 71850668, 127199362, 123599381, 160532848, 175429710],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 3027339, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5586924, 3066591, 3167367, 2395143, 2169861]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 135776939, 95997898, 180320376, 180320376, 180320376, 180320376, 95997898, 95997898, 95997898, 95997898, 74141231, 129367169, 125705834, 160977123, 176575646],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 2866583, 4129401, 2110802, 2110802, 2110802, 2110802, 4129401, 4129401, 4129401, 4129401, 5404619, 3007315, 3108400, 2387746, 2156023]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 125277070, 94827526, 191590608, 191590608, 191590608, 191590608, 94827526, 94827526, 94827526, 94827526, 70789423, 130172487, 127672809, 160327010, 176037580],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 3120403, 4178867, 1974706, 1974706, 1974706, 1974706, 4178867, 4178867, 4178867, 4178867, 5671389, 2989634, 3053337, 2398570, 2162520]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 144066968, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 76787606, 127199362, 123599381, 161490411, 175429710],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3911828, 3397523, 3397523, 2684569, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5215123, 3066591, 3167367, 2379199, 2169861]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 132393890, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 73061282, 127199362, 123599381, 160767657, 175429710],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3397523, 3397523, 2940861, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5490572, 3066591, 3167367, 2391233, 2169861]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 130973597, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72607890, 127199362, 123599381, 160679718, 175429710],[3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 4929779, 3398629, 3398629, 2972045, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5526657, 3066591, 3167367, 2392697, 2169861]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 136348997, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74323846, 127199362, 123599381, 161012543, 175429710],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3397523, 3397523, 2854023, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5390085, 3066591, 3167367, 2387156, 2169861]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 133838269, 101307860, 190294493, 190294493, 190294493, 190294493, 101307860, 101307860, 101307860, 101307860, 73522362, 127199362, 127199363, 160857088, 176476299],[3597389, 3597389, 3597389, 3597389, 3597389, 3597389, 3597389, 4667638, 3222898, 3222898, 2909149, 3904976, 1990358, 1990358, 1990358, 1990358, 3904976, 3904976, 3904976, 3904976, 5453875, 3066591, 3066590, 2389744, 2157222]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274, 102660273, 102660274, 102660274, 102660274, 102660274, 102660274, 80539507, 114687431, 114687431, 130676639, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72513094, 127199362, 123599381, 160661332, 175429710],[3847816, 3847816, 3847816, 3847816, 3847816, 3847816, 3847816, 4956953, 3420135, 3420135, 2978565, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5534202, 3066591, 3167367, 2393003, 2169861]⟩]
private theorem success : checkAll pk2_29_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_5_4_0 lg mn ≤ 105148879625237474 := by decide +kernel
theorem cert : Cert pk2_29_5_4_0 ![5000000000000,1490000000000,0,0] 105148879625237474 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_5_4_0 105148879625237474 ≤ 107523912292185370 := by decide +kernel
end pk2_29_5_4_0_v

namespace pk2_29_8_0_0_v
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
![722334130088,73260032848,7444246683,664225510],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219713069153,439170900424,0,373090468],
![5634206682068,0,71170852851,1388711319],
![43076230816130,0,0,0],
![0,647928395521,36230176022,0],
![17341332898281,215459249004,23244466580,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935534388695,114539802398,19835290680,459022105]
  | some i => match i.val with
    | 1 => ![440573235201,116656456417,19865305369,406453924]
    | 3 => ![440573235201,116656456417,19865305369,406453924]
    | 4 => ![440573235201,116656456417,19865305369,406453924]
    | 5 => ![1873930529156,114539802398,19835290680,459022105]
    | 7 => ![1890047086402,114539802398,19835290680,459022105]
    | 9 => ![1726548419611,114539802398,21744488067,497319115]
    | 10 => ![2050676544081,116208541302,20521025717,430046163]
    | 12 => ![1961768911970,116337649659,23445002957,434548890]
    | 13 => ![2458214175424,114539802398,19835290680,459022105]
    | 15 => ![1968427132979,115016512015,19835290680,459022105]
    | 16 => ![2275428519227,120004736550,22769748183,371044465]
    | 17 => ![2124629256154,117280330988,21261054581,398779272]
    | 18 => ![2448588944903,123432901313,28577017641,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616475, 129599840, 129599840, 129599840, 129599840, 85616475, 85616475, 85616475, 85616475, 64411046, 119449474, 116068829, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616475, 129599840, 129599840, 129599840, 129599840, 85616475, 85616475, 85616475, 85616475, 64411047, 119449475, 116068829, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨53888,114511539438,11967905564,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 119449475, 116068829, 161643121, 175429710],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3082557, 4040436, 2169015, 2169015, 2169015, 2169015, 4040436, 4040436, 4040436, 4040436, 5339917, 3283538, 3378175, 2376657, 2169861]⟩,
⟨49888,114511539438,9888752721,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102845, 98102844, 98102844, 98102844, 75234135, 119449475, 116068829, 161691791, 175429710],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3060552, 4040436, 2155859, 2155859, 2155859, 2155859, 4040436, 4040436, 4040436, 4040436, 5322563, 3283538, 3378175, 2375847, 2169861]⟩,
⟨53272,114511539438,13031783651,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102845, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 119449475, 118320076, 161198045, 176758492],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3283786, 4040436, 2311822, 2311822, 2311822, 2311822, 4040436, 4040436, 4040436, 4040436, 5520240, 3283538, 3315154, 2384067, 2153815]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 120281478, 116877285, 162176872, 176191455],[2804171, 2804171, 2804171, 2804171, 2804170, 2804170, 2804170, 2804170, 2804170, 2804170, 2878163, 3936207, 2024740, 2024740, 2024740, 2024740, 3936207, 3936207, 3936207, 3936207, 5149595, 3260248, 3355543, 2367770, 2160662]⟩,
⟨51784,116308955319,9934410107,0,0,0,0,[132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 130913186, 111085450, 181437355, 181437355, 181437355, 181437355, 111085450, 111085450, 111085450, 111085450, 76350822, 121976918, 120324919, 161908382, 177346402],[2936123, 2936123, 2936123, 2936123, 2936123, 2936123, 2936123, 2936123, 2936123, 2936123, 2973371, 3545352, 2097314, 2097314, 2097314, 2097314, 3545352, 3545352, 3545352, 3545352, 5245332, 3212786, 3259031, 2372240, 2146715]⟩,
⟨46746,114511539438,7843897342,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 155126578, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 119449475, 116068829, 163407585, 175429710],[2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2485156, 4040436, 2063056, 2063056, 2063056, 2063056, 4040436, 4040436, 4040436, 4040436, 4746403, 3283538, 3378175, 2347279, 2169861]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 131237933, 98102844, 181887434, 181887434, 181887434, 170456466, 98102844, 98102844, 98102844, 98102844, 76454489, 119449475, 116068829, 161928489, 175429710],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2966241, 4040436, 2091879, 2091879, 2091879, 2229916, 4040436, 4040436, 4040436, 4040436, 5238162, 3283538, 3378175, 2371906, 2169861]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 123010241, 119528819, 162855595, 178130363],[2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2637485, 3629771, 1841279, 1841279, 1841279, 1841279, 3629771, 3629771, 3629771, 3629771, 4915632, 3183859, 3281317, 2356469, 2137248]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 143618593, 143618593, 138856464, 103230260, 192446234, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 121179355, 117749751, 162400200, 177013512],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2798970, 3823726, 1964374, 1964374, 1964374, 1964374, 3823726, 3823726, 3823726, 3823726, 5069962, 3235113, 3331120, 2364052, 2150735]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 214344946, 129541505, 129541505, 129541505, 129541505, 83930453, 130056207, 126375371, 163378518, 178563160],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2492973, 3003488, 1743813, 1743813, 1743813, 1743813, 3003488, 3003488, 3003488, 3003488, 4755314, 2992187, 3089657, 2347763, 2132022]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 129633641, 98102844, 179663987, 179663987, 179663987, 179663987, 98102845, 98102844, 98102844, 98102844, 75942360, 119449474, 116068829, 161829157, 175429710],[2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 3001465, 4040436, 2118729, 2118729, 2118729, 2118729, 4040436, 4040436, 4040436, 4040436, 5273581, 3283538, 3378175, 2373559, 2169861]⟩]
private theorem success : checkAll pk2_29_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_8_0_0 lg mn ≤ 115800111295254248 := by decide +kernel
theorem cert : Cert pk2_29_8_0_0 ![5000000000000,1490000000000,0,0] 115800111295254248 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_8_0_0 115800111295254248 ≤ 118246974693043508 := by decide +kernel
end pk2_29_8_0_0_v

namespace pk2_29_8_8_0_v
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
![148149444228,49852164459,5696107394,738093167],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,462425654392,0,389524689],
![4904546064762,0,76566450400,1196327692],
![1065488647445,0,0,0],
![43001008460097,863540758945,55827184341,0],
![17341332898281,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935534388697,114539802398,19835290680,465621557]
  | some i => match i.val with
    | 1 => ![440573235202,116656456417,19865305369,406454543]
    | 3 => ![440573235202,116656456417,19865305369,406454543]
    | 4 => ![440573235202,116656456417,19865305369,406454543]
    | 5 => ![1873930529158,114539802398,19835290680,469473009]
    | 7 => ![1890047086404,114539802398,19835290680,465621557]
    | 9 => ![1726548419613,114539802398,21031481497,518453433]
    | 10 => ![2050676544083,116208541302,20521025717,430998196]
    | 12 => ![1934081415581,117493912513,23205297680,452511019]
    | 13 => ![2458214175426,114539802398,19835290680,465621557]
    | 15 => ![1968427132981,115016512015,19835290680,465618615]
    | 16 => ![2275428519229,120004736550,22769748222,371044465]
    | 17 => ![2124629256156,117280330988,21261054581,398779095]
    | 18 => ![2448588944905,123432901313,27269180354,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 107343770, 120369045, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3257796, 2410798, 2169861]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 120369045, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3257796, 2410798, 2169861]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 120369045, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3257796, 2410798, 2169861]⟩,
⟨53888,114511539438,11967905564,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 115644612, 119234224, 161643121, 175429710],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 4018410, 4329874, 2846612, 2846612, 2846612, 2846612, 4329874, 4329874, 4329874, 4329874, 5660546, 3390050, 3289564, 2376657, 2169861]⟩,
⟨49888,114511539438,9888752721,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 115841633, 119234224, 161691791, 175429710],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3985187, 4329874, 2822693, 2822693, 2822693, 2822693, 4329874, 4329874, 4329874, 4329874, 5640574, 3384535, 3289564, 2375847, 2169861]⟩,
⟨53272,114511539438,13031783651,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 113842911, 119234224, 161198045, 176758492],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 4349086, 4329874, 3079899, 3079899, 3079899, 3079899, 4329874, 4329874, 4329874, 4329874, 5856888, 3449493, 3289564, 2384067, 2153815]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 117805279, 121177501, 162176872, 176191455],[2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804170, 3678876, 4205341, 2593256, 2593256, 2593256, 2593256, 4205341, 4205341, 4205341, 4205341, 5441524, 3329565, 3235165, 2367770, 2160662]⟩,
⟨51784,117464940737,9676485135,0,0,0,0,[130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 130738119, 101557746, 103936882, 140752582, 140752582, 140752582, 140752582, 103936882, 103936882, 103936882, 103936882, 71862190, 116379939, 123387161, 161824769, 177277200],[2977215, 2977215, 2977215, 2977215, 2977215, 2977215, 2977215, 2977215, 2977215, 2977215, 3894414, 3793860, 2757339, 2757339, 2757339, 2757339, 3793860, 3793860, 3793860, 3793860, 5586007, 3369466, 3173308, 2373632, 2147551]⟩,
⟨46746,114511539438,7843897342,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 127121557, 91816082, 172465344, 172465344, 172465344, 172465344, 91816083, 91816082, 91816082, 91816082, 80022767, 119234224, 119234224, 163407585, 175429710],[2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 3068769, 4329874, 2205657, 2205657, 2205657, 2205657, 4329874, 4329874, 4329874, 4329874, 4991377, 3289564, 3289564, 2347279, 2169861]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 116799806, 119904390, 161928489, 175429710],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 3823614, 4329874, 2706365, 2706365, 2706365, 2706365, 4329874, 4329874, 4329874, 4329874, 5543446, 3357712, 3270804, 2371906, 2169861]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 120552805, 123829035, 162855595, 178130363],[2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 3318335, 3860072, 2340302, 2340302, 2340302, 2340302, 3860072, 3860072, 3860072, 3860072, 5188202, 3252652, 3160938, 2356469, 2137248]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618592, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 118709330, 122049966, 162400200, 177013512],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 3553487, 4089435, 2510023, 2510023, 2510023, 2510023, 4089435, 4089435, 4089435, 4089435, 5350585, 3304258, 3210741, 2364052, 2150735]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 117876509, 175531767, 175531767, 175531767, 175531767, 117876509, 117876509, 117876509, 117876509, 79872907, 122669638, 129133696, 163378518, 178563160],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 3081910, 3327571, 2168628, 2168628, 2168628, 2168628, 3327571, 3327571, 3327571, 3327571, 5001741, 3193394, 3012441, 2347763, 2132022]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 101628620, 91816082, 140850808, 140850808, 140850808, 140850808, 91816083, 91816082, 91816082, 91816082, 71884814, 116397703, 119234224, 161829157, 175429710],[2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 3891419, 4329874, 2755182, 2755182, 2755182, 2755182, 4329874, 4329874, 4329874, 4329874, 5584207, 3368969, 3289564, 2373559, 2169861]⟩]
private theorem success : checkAll pk2_29_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_8_8_0 lg mn ≤ 113422205939003968 := by decide +kernel
theorem cert : Cert pk2_29_8_8_0 ![5000000000000,1490000000000,0,0] 113422205939003968 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_8_8_0 113422205939003968 ≤ 115869069336793228 := by decide +kernel
end pk2_29_8_8_0_v

namespace pk2_29_9_0_0_v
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
![722334130088,74449314684,3129354197,664225510],
![0,0,4314892487,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219713069153,439170900424,71170852851,373090468],
![5634206682068,0,0,1388711319],
![0,0,0,0],
![43076230816130,863387644523,36230176022,0],
![17341332898281,0,23244466580,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812878347948,113350520563,19835290679,473140862]
  | some i => match i.val with
    | 1 => ![440573235201,116656456417,19865305369,406453924]
    | 3 => ![440573235201,116656456417,19865305369,406453924]
    | 4 => ![440573235201,116656456417,19865305369,406453924]
    | 5 => ![1873930529156,113866803464,19835290679,459022105]
    | 7 => ![1890047086402,114003092920,19835290679,459022105]
    | 9 => ![1726548419611,113350520563,21744488066,497319115]
    | 10 => ![2050676544081,116208541302,20521025716,430046163]
    | 12 => ![1986969705723,115285243870,23140234101,429013398]
    | 13 => ![2458214175424,113776861566,19835290679,459022105]
    | 15 => ![1968427132979,115016512015,19835290679,459022105]
    | 16 => ![2275428519227,120004736550,22769748182,371044465]
    | 17 => ![2124629256154,117280330988,21261054580,398779272]
    | 18 => ![2448588944903,123432901313,28577017640,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616475, 129599840, 129599840, 129599840, 129599840, 85616475, 85616475, 85616475, 85616475, 64411047, 119449474, 116068829, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616475, 129599840, 129599840, 129599840, 129599840, 85616475, 85616475, 85616475, 85616475, 64411047, 119449475, 116068829, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672093, 126672093, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 119449474, 116068829, 161643121, 175429710],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3082557, 4040436, 2169015, 2169015, 2169015, 2169015, 4040436, 4040436, 4040436, 4040436, 5339917, 3283538, 3378175, 2376657, 2169861]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761529, 127761529, 127761529, 127761529, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 119449474, 116068829, 161691791, 175429710],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3060552, 4040436, 2155859, 2155859, 2155859, 2155859, 4040436, 4040436, 4040436, 4040436, 5322563, 3283538, 3378175, 2375847, 2169861]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102845, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 119449475, 118320076, 161198045, 176758492],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3283786, 4040436, 2311822, 2311822, 2311822, 2311822, 4040436, 4040436, 4040436, 4040436, 5520240, 3283538, 3315154, 2384067, 2153815]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619601, 138619601, 138619601, 138619600, 138619601, 138619601, 138619600, 138619600, 138619601, 138619601, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 120281478, 116877285, 162176872, 176191455],[2804170, 2804170, 2804170, 2804171, 2804170, 2804170, 2804171, 2804171, 2804170, 2804170, 2878163, 3936207, 2024740, 2024740, 2024740, 2024740, 3936207, 3936207, 3936207, 3936207, 5149595, 3260248, 3355543, 2367770, 2160662]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 132142308, 109989421, 183140840, 183140840, 183140840, 183140840, 109989421, 109989421, 109989421, 109989421, 76743187, 122169341, 119965608, 161984485, 177409389],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2946385, 3583453, 2076743, 2076743, 2076743, 2076743, 3583453, 3583453, 3583453, 3583453, 5218195, 3207399, 3269090, 2370973, 2145955]⟩,
⟨46746,113748781668,8008340471,0,0,0,0,[125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 155126578, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 119449474, 116068829, 163407585, 175429710],[3101477, 3101477, 3101477, 3101477, 3101477, 3101477, 3101477, 3101477, 3101477, 3101477, 2485156, 4040436, 2063056, 2063056, 2063056, 2063056, 4040436, 4040436, 4040436, 4040436, 4746403, 3283538, 3378175, 2347279, 2169861]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793, 133059792, 133059792, 133059792, 133059792, 133059793, 133059792, 133059793, 133059793, 133059793, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 119449474, 116068829, 161928489, 175429710],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2966241, 4040436, 2091879, 2091879, 2091879, 2091879, 4040436, 4040436, 4040436, 4040436, 5238162, 3283538, 3378175, 2371906, 2169861]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 123010241, 119528819, 162855595, 178130363],[2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2637485, 3629771, 1841279, 1841279, 1841279, 1841279, 3629771, 3629771, 3629771, 3629771, 4915632, 3183859, 3281317, 2356469, 2137248]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 143618592, 143618592, 143618592, 143618592, 138856464, 103230260, 192446234, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 121179355, 117749751, 162400200, 177013512],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2798970, 3823726, 1964374, 1964374, 1964374, 1964374, 3823726, 3823726, 3823726, 3823726, 5069962, 3235113, 3331120, 2364052, 2150735]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 170456466, 214344946, 129541505, 129541505, 129541505, 129541505, 83930453, 130056207, 126375371, 163378518, 178563160],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2492973, 3003488, 1743813, 1743813, 2229916, 1743813, 3003488, 3003488, 3003488, 3003488, 4755314, 2992187, 3089657, 2347763, 2132022]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 123651271, 98102844, 171372803, 171372803, 171372803, 171372803, 98102845, 98102845, 98102845, 98102845, 74032646, 119449474, 116068829, 161458751, 175429710],[3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3165915, 4040436, 2218851, 2218851, 2218851, 2218851, 4040436, 4040436, 4040436, 4040436, 5413261, 3283538, 3378175, 2379727, 2169861]⟩]
private theorem success : checkAll pk2_29_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_0_0 lg mn ≤ 114896553130238013 := by decide +kernel
theorem cert : Cert pk2_29_9_0_0 ![5000000000000,1490000000000,0,0] 114896553130238013 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_0_0 114896553130238013 ≤ 117271585797185909 := by decide +kernel
end pk2_29_9_0_0_v

namespace pk2_29_9_1_0_v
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
![722334130087,20758722799,7444246683,26761518],
![0,51755418924,0,637463993],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219713069153,439170900424,0,374465803],
![5634206682068,0,71170852851,1228278416],
![0,0,0,159057570],
![43076230816130,863387644523,36230176022,0],
![17341332898281,0,23244466580,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1676771753705,115285693525,19835290680,513091599]
  | some i => match i.val with
    | 1 => ![440573235201,116656456417,19865305369,406453924]
    | 3 => ![440573235201,116656456417,19865305369,406453924]
    | 4 => ![440573235201,116656456417,19865305369,406453924]
    | 5 => ![1873930529157,115285693525,19835290680,459022105]
    | 7 => ![1890047086403,115285693525,19835290680,459022105]
    | 9 => ![1726548419612,115285693525,21744488067,497318467]
    | 10 => ![2050676544082,116208541302,20521025717,430046163]
    | 12 => ![1938787344732,117297390307,23722937197,439596901]
    | 13 => ![2458214175425,115285693525,19835290680,459022105]
    | 15 => ![1968427132980,115285693525,19835290680,459022105]
    | 16 => ![2275428519228,120004736550,22769748183,371044465]
    | 17 => ![2124629256155,117280330988,21261054581,398779271]
    | 18 => ![2448588944904,123432901313,28577017641,342200828]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772199, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨53888,115257251594,11802480993,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 119449474, 116068829, 161643121, 175429710],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3082557, 4040436, 2169015, 2169015, 2169015, 2169015, 4040436, 4040436, 4040436, 4040436, 5339917, 3283538, 3378175, 2376657, 2169861]⟩,
⟨49888,115257251594,9727195571,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 119449474, 116068829, 161691791, 175429710],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3060552, 4040436, 2155859, 2155859, 2155859, 2155859, 4040436, 4040436, 4040436, 4040436, 5322563, 3283538, 3378175, 2375847, 2169861]⟩,
⟨53272,115257251594,12874577904,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102844, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 119449475, 118320076, 161198045, 176758492],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3283786, 4040436, 2311822, 2311822, 2311822, 2311822, 4040436, 4040436, 4040436, 4040436, 5520240, 3283538, 3315154, 2384067, 2153815]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 120281478, 116877285, 162176872, 176191455],[2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2878163, 3936207, 2024740, 2024740, 2024740, 2024740, 3936207, 3936207, 3936207, 3936207, 5149595, 3260248, 3355543, 2367770, 2160662]⟩,
⟨51784,117268465685,9720322904,0,0,0,0,[131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 131056222, 129792289, 112084973, 179883863, 179883863, 170456466, 179883863, 112084973, 112084973, 112084973, 112084973, 75993005, 122277551, 120652593, 161838980, 177288962],[2970231, 2970231, 2970231, 2970231, 2970231, 2970231, 2970231, 2970231, 2970231, 2970231, 2997981, 3510605, 2116074, 2116074, 2229916, 2116074, 3510605, 3510605, 3510605, 3510605, 5270079, 3204370, 3249859, 2373396, 2147409]⟩,
⟨46746,115257251594,7683129082,0,0,0,0,[133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 133987366, 155126578, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 119449474, 116068829, 163407585, 175429710],[2905875, 2905875, 2905875, 2905875, 2905875, 2905875, 2905875, 2905875, 2905875, 2905875, 2485156, 4040436, 2063056, 2063056, 2063056, 2063056, 4040436, 4040436, 4040436, 4040436, 4746403, 3283538, 3378175, 2347279, 2169861]⟩,
⟨49416,115257251594,9566948544,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102845, 98102844, 98102844, 76454489, 119449474, 116068829, 161928489, 175429710],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2966241, 4040436, 2091879, 2091879, 2091879, 2091879, 4040436, 4040436, 4040436, 4040436, 5238162, 3283538, 3378175, 2371906, 2169861]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 123010241, 119528819, 162855595, 178130363],[2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2637485, 3629771, 1841279, 1841279, 1841279, 1841279, 3629771, 3629771, 3629771, 3629771, 4915632, 3183859, 3281317, 2356469, 2137248]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 138856464, 103230260, 192446234, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 121179355, 117749751, 162400200, 177013512],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2798970, 3823726, 1964374, 1964374, 1964374, 1964374, 3823726, 3823726, 3823726, 3823726, 5069962, 3235113, 3331120, 2364052, 2150735]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 214344946, 129541505, 129541505, 129541505, 129541505, 83930453, 130056207, 126375371, 163378518, 178563160],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2492973, 3003488, 1743813, 1743813, 1743813, 1743813, 3003488, 3003488, 3003488, 3003488, 4755314, 2992187, 3089657, 2347763, 2132022]⟩,
⟨45067,115257251594,9803442845,0,0,0,0,[113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 113344761, 117012871, 98102844, 162172403, 162172403, 162172403, 162172403, 98102844, 98102844, 98102844, 98102844, 71913510, 119449474, 116068829, 161047726, 175429710],[3466810, 3466810, 3466810, 3466810, 3466810, 3466810, 3466810, 3466810, 3466810, 3466810, 3351748, 4040436, 2367844, 2367844, 2367844, 2367844, 4040436, 4040436, 4040436, 4040436, 5581923, 3283538, 3378175, 2386570, 2169861]⟩]
private theorem success : checkAll pk2_29_9_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_1_0 lg mn ≤ 114849529559093037 := by decide +kernel
theorem cert : Cert pk2_29_9_1_0 ![5000000000000,1490000000000,0,0] 114849529559093037 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_1_0 114849529559093037 ≤ 117195961217024463 := by decide +kernel
end pk2_29_9_1_0_v

namespace pk2_29_9_8_0_v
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
![148149444228,44529156684,5696107394,738093167],
![0,6512289612,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,461748408123,72220078063,389524689],
![4904546064763,0,0,1211405994],
![1013530155926,0,3807613188,0],
![43052966951617,647569474376,33121476912,0],
![17341332898281,216648530839,23244466580,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812878347949,113350520563,19835290679,473144486]
  | some i => match i.val with
    | 1 => ![440573235201,116668983848,19865305369,406454543]
    | 3 => ![440573235201,116668983848,19865305369,406454543]
    | 4 => ![440573235201,116668983848,19865305369,406454543]
    | 5 => ![1873930529157,113866803464,19835290679,465618615]
    | 7 => ![1890047086403,114003092920,19835290679,465618615]
    | 9 => ![1726548419612,113350520563,21031481496,503375132]
    | 10 => ![2050676544082,116208541302,20521025716,430998196]
    | 12 => ![1962559672988,116304630677,23205297680,434375097]
    | 13 => ![2458214175425,113577677984,19835290679,465618615]
    | 15 => ![1968427132980,115016512015,19835290679,465618615]
    | 16 => ![2275428519228,120004736550,22769748004,371044465]
    | 17 => ![2124629256155,117280330988,21261054580,398779091]
    | 18 => ![2448588944904,123432901313,27719415047,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 107343771, 119733868, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3275577, 2410798, 2169861]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 119733868, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3275577, 2410798, 2169861]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 119733868, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3275577, 2410798, 2169861]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 115644612, 119007939, 161643121, 175429710],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 4018410, 4329874, 2846612, 2846612, 2846612, 2846612, 4329874, 4329874, 4329874, 4329874, 5660546, 3390050, 3295899, 2376657, 2169861]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761529, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 115841633, 119199537, 161691791, 175429710],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3985187, 4329874, 2822693, 2822693, 2822693, 2822693, 4329874, 4329874, 4329874, 4329874, 5640574, 3384535, 3290535, 2375847, 2169861]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 113842911, 118282140, 161198045, 176758492],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 4349086, 4329874, 3079899, 3079899, 3079899, 3079899, 4329874, 4329874, 4329874, 4329874, 5856888, 3449493, 3316216, 2384067, 2153815]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 117805279, 120542324, 162176872, 176191455],[2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 3678876, 4205341, 2593256, 2593256, 2593256, 2593256, 4205341, 4205341, 4205341, 4205341, 5441524, 3329565, 3252946, 2367770, 2160662]⟩,
⟨51784,116275944260,9941775577,0,0,0,0,[132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 102946729, 103936882, 142677623, 142677623, 142677623, 142677623, 103936882, 103936882, 103936882, 103936882, 72305586, 116728077, 122435077, 161910770, 177348378],[2934949, 2934949, 2934949, 2934949, 2934949, 2934949, 2934949, 2934949, 2934949, 2934949, 3835709, 3793860, 2715073, 2715073, 2715073, 2715073, 3793860, 3793860, 3793860, 3793860, 5550718, 3359720, 3199960, 2372201, 2146691]⟩,
⟨46746,113549645878,8051272203,0,0,0,0,[124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 127121557, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80022767, 118601481, 118601481, 163407585, 175429710],[3146048, 3146048, 3146048, 3146048, 3146048, 3146048, 3146048, 3146048, 3146048, 3146048, 3068769, 4329874, 2205657, 2205657, 2205657, 2205657, 4329874, 4329874, 4329874, 4329874, 4991377, 3307277, 3307277, 2347279, 2169861]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 116799806, 119733868, 161928489, 175429710],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 3823614, 4329874, 2706365, 2706365, 2706365, 2706365, 4329874, 4329874, 4329874, 4329874, 5543446, 3357712, 3275577, 2371906, 2169861]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 120552805, 123193858, 162855595, 178130363],[2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 3318335, 3860072, 2340302, 2340302, 2340302, 2340302, 3860072, 3860072, 3860072, 3860072, 5188202, 3252652, 3178719, 2356469, 2137248]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 143618592, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 118709330, 121414790, 162400200, 177013512],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 3553487, 4089435, 2510023, 2510023, 2510023, 2510023, 4089435, 4089435, 4089435, 4089435, 5350585, 3304258, 3228522, 2364052, 2150735]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 120170582, 175531767, 175531767, 175531767, 175531767, 120170582, 120170582, 120170582, 120170582, 79872907, 122669638, 129029329, 163378518, 178563160],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 3081910, 3263352, 2168628, 2168628, 2168628, 2168628, 3263352, 3263352, 3263352, 3263352, 5001741, 3193394, 3015363, 2347763, 2132022]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 95646250, 91816082, 132559624, 132559624, 132559624, 132559624, 91816082, 91816083, 91816083, 91816083, 69975100, 114898271, 118282140, 161458751, 175429710],[3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 4144264, 4329874, 2937222, 2937222, 2937222, 2937222, 4329874, 4329874, 4329874, 4329874, 5736201, 3412805, 3316216, 2379727, 2169861]⟩]
private theorem success : checkAll pk2_29_9_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_8_0 lg mn ≤ 112519480598525021 := by decide +kernel
theorem cert : Cert pk2_29_9_8_0 ![5000000000000,1490000000000,0,0] 112519480598525021 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_8_0 112519480598525021 ≤ 114894513265472917 := by decide +kernel
end pk2_29_9_8_0_v

namespace pk2_4_0_0_0_v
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
![2054144668082,34657757195,10887396165,543911485],
![0,79995289615,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268494385990,204968436213,0,373461862],
![9771123378534,265134485270,87810524682,1009535556],
![40830829859250,0,0,0],
![0,558371428318,46113838313,0],
![18056788425802,233227890666,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2077245329643,133978641359,20816838539,414428941]
  | some i => match i.val with
    | 1 => ![440573356397,116656456417,19865305369,406453924]
    | 3 => ![440573356397,116656456417,19865305369,406453924]
    | 4 => ![440573356397,116656456417,19865305369,406453924]
    | 5 => ![1873930340594,114003092920,19835290953,456042760]
    | 7 => ![1890046897839,114003092920,19835290953,451529008]
    | 9 => ![1726548540808,114003092920,21744504899,497319057]
    | 10 => ![2050676355519,116208541302,20521025990,423669098]
    | 12 => ![1986969429306,115285243870,23140251782,429013398]
    | 13 => ![2458213986862,114124707383,19835290953,447502196]
    | 15 => ![1968427275556,115016512015,19835290953,447502196]
    | 16 => ![2275428650567,120004736550,22769765815,371044465]
    | 17 => ![2124629398731,117280330988,21261053954,398779091]
    | 18 => ![2448589087481,123432901313,26877738452,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336739, 143815982, 139745719, 166454040, 182896826],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2690080, 2779446, 2296556, 2079690]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 158467783, 97998932, 207533203, 207533203, 207533203, 170456466, 97998933, 97998933, 97998933, 97998933, 70336738, 143815982, 139745719, 166454040, 182896826],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 2229916, 4044827, 4044827, 4044827, 4044827, 5707418, 2690080, 2779446, 2296556, 2079690]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 170456466, 207533203, 97998933, 97998933, 97998933, 97998933, 70336739, 143815982, 139745719, 166454040, 182896826],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 2229916, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2690080, 2779446, 2296556, 2079690]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 143815982, 139745719, 168504603, 182896826],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 1974761, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4934987, 2690080, 2779446, 2262414, 2079690]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 192372173, 110485302, 207533203, 207533203, 170456466, 207533203, 110485302, 110485302, 110485302, 110485302, 81159827, 143815983, 139745719, 168553273, 182896826],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 1965268, 3566215, 1799897, 1799897, 2229916, 1799897, 3566215, 3566215, 3566215, 3566215, 4920066, 2690080, 2779446, 2261604, 2079690]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 202924354, 220432238, 220432238, 202924354, 114034434, 114034434, 114034434, 114034434, 78614206, 143815983, 141996965, 168059528, 184225608],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 2061565, 3442835, 1837843, 1693693, 1693693, 1837843, 3442835, 3442835, 3442835, 3442835, 5088794, 2690080, 2730018, 2269825, 2063644]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 200206639, 112951384, 212165437, 212165437, 212165437, 212165437, 112951384, 112951384, 112951384, 112951384, 83660776, 144647986, 140554175, 169038354, 183658571],[2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 1870662, 3480486, 1761757, 1761757, 1761757, 1761757, 3480486, 3480486, 3480486, 3480486, 4771350, 2671812, 2761695, 2253527, 2070491]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 170456466, 121889339, 202924354, 229860692, 202924354, 202924354, 121889339, 121889339, 121889339, 121889339, 82668879, 145379891, 143642498, 168845967, 184876504],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2229916, 3215238, 1837843, 1616065, 1837843, 1837843, 3215238, 3215238, 3215238, 3215238, 4830332, 2655743, 2693889, 2256731, 2055784]⟩,
⟨46746,114096544022,7933366303,0,0,0,0,[128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 207533203, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 90006005, 143815982, 139745719, 170269067, 182896826],[3023640, 3023640, 3023640, 3023640, 3023640, 3023640, 3023640, 3023640, 3023640, 3023640, 1799897, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4421280, 2690080, 2779446, 2233036, 2079690]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 196195050, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82380181, 143815982, 139745719, 168789972, 182896826],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 1919104, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4847499, 2690080, 2779446, 2257663, 2079690]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 170456466, 121039517, 227358011, 227358011, 227358011, 202924354, 121039517, 121039517, 121039517, 121039517, 87160093, 147376749, 143205709, 169717078, 185597479],[2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2229916, 3239027, 1636670, 1636670, 1636670, 1837843, 3239027, 3239027, 3239027, 3239027, 4564994, 2614190, 2703479, 2242227, 2047078]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618593, 143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 143618592, 143618592, 143618592, 203813581, 115612718, 202924354, 217164429, 202924354, 217164429, 115612718, 115612718, 115612718, 115612718, 84812197, 145545863, 141426640, 169261683, 184480627],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 1830522, 3390943, 1837843, 1720599, 1837843, 1720599, 3390943, 3390943, 3390943, 3390943, 4702883, 2652099, 2742540, 2249809, 2060564]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 170456466, 135812850, 250671240, 202924354, 250671240, 202924354, 135812850, 135812850, 135812850, 135812850, 89856145, 152041687, 148048854, 170240001, 186030276],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2229916, 2865795, 1444722, 1837843, 1444722, 1837843, 2865795, 2865795, 2865795, 2865795, 4428848, 2536519, 2602999, 2233520, 2041851]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 201502503, 113907520, 202924354, 213961422, 213961422, 213961422, 113907520, 113907520, 113907520, 113907520, 84074446, 144970566, 140867625, 169118589, 183953911],[2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 1855013, 3447247, 1837843, 1746970, 1746970, 1746970, 3447247, 3447247, 3447247, 3447247, 4746752, 2664730, 2754813, 2252192, 2066925]⟩]
private theorem success : checkAll pk2_4_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_4_0_0_0 lg mn ≤ 125919171391628469 := by decide +kernel
theorem cert : Cert pk2_4_0_0_0 ![5000000000000,1490000000000,0,0] 125919171391628469 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_4_0_0_0 125919171391628469 ≤ 128449024602465519 := by decide +kernel
end pk2_4_0_0_0_v

namespace pk2_4_4_0_0_v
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
![2267123062665,121877052973,10335793884,449212881],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1347164212361,470311359588,0,1328555328],
![9771123378534,0,88875481846,0],
![40830829859250,0,0,0],
![0,557689340826,20990797958,0],
![18056788425802,233909978157,25123040356,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1614408591503,124268173144,22642082886,438855997]
  | some i => match i.val with
    | 1 => ![440573087072,118931137937,19351950485,406453803]
    | 3 => ![415824867844,118931137937,19351950485,430989624]
    | 4 => ![415824867844,118931137937,19351950485,430989624]
    | 5 => ![1429690409937,106286510445,19321936068,511077982]
    | 7 => ![1460776126219,106286510445,19321936068,511077982]
    | 9 => ![1330170089452,106384223470,19321936068,539711695]
    | 10 => ![1564668480922,106286510445,19321936068,511077982]
    | 12 => ![1401767969999,106286510445,21856421901,509755375]
    | 13 => ![1840417576505,106286510445,19321936068,511077982]
    | 15 => ![1485833448734,106286510445,19321936068,511077982]
    | 16 => ![1663627520032,108752951924,20027796334,495584696]
    | 17 => ![1604993319121,107028750909,19321936068,511077982]
    | 18 => ![1736811561167,109914493087,24085375218,406511452]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118901821309,19346231419,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 155837848, 96372540, 200339273, 200339273, 200339273, 200339273, 96372540, 96372540, 96372540, 96372540, 70722064, 143815982, 139745719, 166528777, 182896826],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 2473314, 4113567, 1869060, 1869060, 1869060, 1869060, 4113567, 4113567, 4113567, 4113567, 5676750, 2690080, 2779446, 2295311, 2079690]⟩,
⟨66736,118901821309,19346231419,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 143815982, 139745719, 166454040, 182896826],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 2493411, 4145116, 1869060, 1869060, 1869060, 1869060, 4145116, 4145116, 4145116, 4145116, 5707418, 2690080, 2779446, 2296556, 2079690]⟩,
⟨66736,118901821309,19346231419,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 143815982, 139745719, 166454040, 182896826],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 2493411, 4145116, 1869060, 1869060, 1869060, 1869060, 4145116, 4145116, 4145116, 4145116, 5707418, 2690080, 2779446, 2296556, 2079690]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 103936882, 116263772, 116263772, 180306660, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 78533092, 143815982, 139745719, 168043795, 182896826],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3793860, 3372718, 3372718, 2110968, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5094404, 2690080, 2779446, 2270087, 2079690]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 103936882, 118791706, 118791706, 181822828, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 79017089, 143815982, 139745719, 168137670, 182896826],[3301952, 3301952, 3301952, 3301952, 3301952, 3301952, 3301952, 3793860, 3301952, 3301952, 2092659, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5060930, 2690080, 2779446, 2268524, 2079690]⟩,
⟨53272,106357917379,14750672421,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 175452703, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 76983593, 143815982, 139745719, 167743256, 182896826],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 2169583, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5201569, 2690080, 2779446, 2275091, 2079690]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 127240336, 127240336, 186890028, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80634660, 143815982, 139745719, 168451412, 182896826],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3793860, 3065443, 3065443, 2031469, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 4951294, 2690080, 2779446, 2263300, 2079690]⟩,
⟨51784,106260227800,12176495281,0,0,0,0,[113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 103936882, 113993085, 113993085, 178944779, 110662224, 217462104, 217462104, 217462104, 217462104, 110662224, 110662224, 110662224, 110662224, 78098347, 143815982, 142734137, 167959472, 184142797],[3444273, 3444273, 3444273, 3444273, 3444273, 3444273, 3444273, 3793860, 3444273, 3444273, 2127414, 3560065, 1718148, 1718148, 1718148, 1718148, 3560065, 3560065, 3560065, 3560065, 5124471, 2690080, 2713832, 2271491, 2064644]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 128697654, 128697654, 200339273, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 84927979, 143815982, 139745719, 169284140, 182896826],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3793860, 3024648, 3024648, 1869060, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 4695998, 2690080, 2779446, 2249435, 2079690]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 103936882, 120829392, 120829392, 183044962, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 79407223, 143815982, 139745719, 168213340, 182896826],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3793860, 3244909, 3244909, 2077901, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5033948, 2690080, 2779446, 2267264, 2079690]⟩,
⟨48940,108726077475,11586754993,0,0,0,0,[135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 124866953, 135287768, 135287768, 191716602, 109193898, 205107456, 205107456, 205107456, 205107456, 109193898, 109193898, 109193898, 109193898, 82175417, 144672404, 140577902, 168750256, 183680927],[2877324, 2877324, 2877324, 2877324, 2877324, 2877324, 2877324, 3131883, 2877324, 2877324, 1973185, 3611109, 1819869, 1819869, 1819869, 1819869, 3611109, 3611109, 3611109, 3611109, 4859675, 2671276, 2761174, 2258324, 2070221]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 113693081, 130519585, 130519585, 188856808, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 81262503, 143815982, 139745719, 168573188, 182896826],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3454702, 2982013, 2982013, 2007719, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 4913961, 2690080, 2779446, 2261272, 2079690]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 170456466, 120767914, 232518984, 232518984, 202924354, 232518984, 120767914, 120767914, 120767914, 120767914, 83314867, 147734096, 145361989, 168971262, 184980205],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 2229916, 3246630, 1594178, 1594178, 1837843, 1594178, 3246630, 3246630, 3246630, 3246630, 4791919, 2608240, 2656136, 2254645, 2054532]⟩,
⟨65075,124237575935,22635523880,0,0,0,0,[131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 121172708, 131285217, 131285217, 189316009, 117075954, 202924354, 222565047, 202924354, 222565047, 117075954, 117075954, 117075954, 117075954, 81409091, 147807990, 143624745, 168601620, 184674271],[2965203, 2965203, 2965203, 2965203, 2965203, 2965203, 2965203, 3235299, 2965203, 2965203, 2002174, 3349982, 1837843, 1676133, 1837843, 1676133, 3349982, 3349982, 3349982, 3349982, 4905244, 2607010, 2694278, 2260799, 2058226]⟩]
private theorem success : checkAll pk2_4_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_4_4_0_0 lg mn ≤ 120970152392226437 := by decide +kernel
theorem cert : Cert pk2_4_4_0_0 ![5000000000000,1490000000000,0,0] 120970152392226437 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_4_4_0_0 120970152392226437 ≤ 123500005603063487 := by decide +kernel
end pk2_4_4_0_0_v

namespace pk2_5_0_0_0_v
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
![2054144668082,114044607433,11024710037,0],
![0,0,0,540068469],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268494385990,204968436213,87810524682,377304878],
![9771123378534,265742924647,0,1006521426],
![0,0,0,0],
![40830829859250,557762988940,21802981914,0],
![18056788425802,233836330044,24310856401,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935534531272,114539802398,19697977080,451345212]
  | some i => match i.val with
    | 1 => ![440573356398,117264895795,19727991497,406453924]
    | 3 => ![440573356398,117264895795,19727991497,406453924]
    | 4 => ![440573356398,117264895795,19727991497,406453924]
    | 5 => ![1873930340594,114003092920,19697977080,456042760]
    | 7 => ![1890046897839,114003092920,19697977080,451529008]
    | 9 => ![1726548540808,114003092920,21659706700,497319057]
    | 10 => ![2050676355519,116208541302,20521025664,422739933]
    | 12 => ![1986969429306,115285243870,23140251881,429013398]
    | 13 => ![2458378232032,114008667038,19697977080,451345212]
    | 15 => ![1968427275556,115016512015,19697977080,451345212]
    | 16 => ![2173842265544,118899113536,23702926507,387965813]
    | 17 => ![2124629398731,117280330988,21261054528,398779554]
    | 18 => ![2448589087481,123432901313,26740424580,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,117235978969,19722182203,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998932, 97998932, 97998932, 97998932, 70336738, 143815982, 139745719, 166454040, 182896826],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2690080, 2779446, 2296556, 2079690]⟩,
⟨66736,117235978969,19722182203,135946601,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 143815982, 139745719, 166454040, 182896826],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2690080, 2779446, 2296556, 2079690]⟩,
⟨66736,117235978969,19722182203,135946601,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998933, 97998932, 97998933, 97998933, 70336738, 143815982, 139745719, 166454040, 182896826],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2690080, 2779446, 2296556, 2079690]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 143815982, 139745719, 168504603, 182896826],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 1974761, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4934987, 2690080, 2779446, 2262414, 2079690]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 192372173, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81159827, 143815982, 139745719, 168553273, 182896826],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 1965268, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4920066, 2690080, 2779446, 2261604, 2079690]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 220786988, 220786988, 220786988, 220786988, 114034434, 114034434, 114034434, 114034434, 78614206, 143815982, 142058879, 168059528, 184225608],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 2061565, 3442835, 1690772, 1690772, 1690772, 1690772, 3442835, 3442835, 3442835, 3442835, 5088794, 2690080, 2728658, 2269825, 2063644]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619601, 138619601, 138619601, 138619601, 200206639, 113445200, 202924354, 213093011, 213093011, 213093011, 113445200, 113445200, 113445200, 113445200, 83660776, 144814589, 140716063, 169038354, 183811105],[2804171, 2804171, 2804171, 2804171, 2804170, 2804171, 2804170, 2804170, 2804170, 2804170, 1870662, 3463319, 1837843, 1754120, 1754120, 1754120, 3463319, 3463319, 3463319, 3463319, 4771350, 2668154, 2758141, 2253527, 2068649]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 197099425, 121889339, 230788266, 230788266, 230788266, 230788266, 121889339, 121889339, 121889339, 121889339, 82668879, 145379891, 143804386, 168845967, 184876504],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 1908184, 3215238, 1608428, 1608428, 1608428, 1608428, 3215238, 3215238, 3215238, 3215238, 4830332, 2655743, 2690334, 2256731, 2055784]⟩,
⟨46746,113980531520,7958377465,0,0,0,0,[127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 170456466, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 90008562, 143815982, 139745719, 170269563, 182896826],[3049606, 3049606, 3049606, 3049606, 3049606, 3049606, 3049606, 3049606, 3049606, 3049606, 2229916, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4421151, 2690080, 2779446, 2233028, 2079690]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 196195050, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82380181, 143815982, 139745719, 168789972, 182896826],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 1919104, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4847499, 2690080, 2779446, 2257663, 2079690]⟩,
⟨48940,118869804592,9476748001,0,0,0,0,[146945236, 146945236, 146945236, 146945236, 146945236, 146945236, 146945236, 146945236, 146945236, 146945236, 206213866, 124889220, 234589210, 234589210, 234589210, 234589210, 124889220, 124889220, 124889220, 124889220, 85578426, 148675557, 144467758, 169410299, 185343574],[2621374, 2621374, 2621374, 2621374, 2621374, 2621374, 2621374, 2621374, 2621374, 2621374, 1810759, 3131260, 1577133, 1577133, 1577133, 1577133, 3131260, 3131260, 3131260, 3131260, 4657320, 2592565, 2675769, 2247335, 2050144]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 170456466, 116106534, 218092003, 218092003, 218092003, 218092003, 116106534, 116106534, 116106534, 116106534, 84812197, 145712466, 141588528, 169261683, 184633162],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2229916, 3377120, 1712961, 1712961, 1712961, 1712961, 3377120, 3377120, 3377120, 3377120, 4702883, 2648441, 2738985, 2249809, 2058722]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 219614242, 135812850, 250671240, 255107921, 250671240, 255107921, 135812850, 135812850, 135812850, 135812850, 89856145, 152041687, 148048854, 170240001, 186030276],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 1700428, 2865795, 1444722, 1421993, 1444722, 1421993, 2865795, 2865795, 2865795, 2865795, 4428848, 2536519, 2602999, 2233520, 2041851]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 194590757, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81868052, 143815982, 139745719, 168690640, 182896826],[2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 1938477, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4877952, 2690080, 2779446, 2259317, 2079690]⟩]
private theorem success : checkAll pk2_5_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_5_0_0_0 lg mn ≤ 122835064115010277 := by decide +kernel
theorem cert : Cert pk2_5_0_0_0 ![5000000000000,1490000000000,0,0] 122835064115010277 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_5_0_0_0 122835064115010277 ≤ 125281927512799537 := by decide +kernel
end pk2_5_0_0_0_v
end
end Band78A1.Early80

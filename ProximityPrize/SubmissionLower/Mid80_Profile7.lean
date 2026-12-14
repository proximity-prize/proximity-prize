import ProximityPrize.Benchmark.TargetLower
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
private def pk2_29_1_1_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML556).getD i (fun _ => 0)
private theorem pk2_29_1_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_1_0.cutWeight 0) i k = pk2_29_1_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_1_1_0.cutWeight 0) pk2_29_1_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_1_1_0_seedLimit_eq : pk2_29_1_1_0.seedLimit = (29863248916473749522301 / 21151034016008 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_1_0.cutWeight 0) pk2_29_1_1_0.history pk2_29_1_1_0_seedTab pk2_29_1_1_0_seedRun]; decide +kernel
private def pk2_29_1_1_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML557).getD i (fun _ => 0)
private theorem pk2_29_1_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_1_0.cutWeight 2) i k = pk2_29_1_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_1_1_0.cutWeight 2) pk2_29_1_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_1_1_0_pointLimit_eq : pk2_29_1_1_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_1_0.cutWeight 2) (fun _ => pk2_29_1_1_0.initialMass) pk2_29_1_1_0_pointTab pk2_29_1_1_0_pointRun]; decide +kernel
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
def pk2_29_21_0_0 : Profile := ⟨HS309, ML621, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_29_21_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML619).getD i (fun _ => 0)
private theorem pk2_29_21_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_0_0.cutWeight 0) i k = pk2_29_21_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_21_0_0.cutWeight 0) pk2_29_21_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_21_0_0_seedLimit_eq : pk2_29_21_0_0.seedLimit = (2338311819044056782206659 / 1784618495100675 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_0_0.cutWeight 0) pk2_29_21_0_0.history pk2_29_21_0_0_seedTab pk2_29_21_0_0_seedRun]; decide +kernel
private def pk2_29_21_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML620).getD i (fun _ => 0)
private theorem pk2_29_21_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_0_0.cutWeight 2) i k = pk2_29_21_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_21_0_0.cutWeight 2) pk2_29_21_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_21_0_0_pointLimit_eq : pk2_29_21_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_0_0.cutWeight 2) (fun _ => pk2_29_21_0_0.initialMass) pk2_29_21_0_0_pointTab pk2_29_21_0_0_pointRun]; decide +kernel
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
private def pk2_29_21_5_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML571).getD i (fun _ => 0)
private theorem pk2_29_21_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_5_0.cutWeight 0) i k = pk2_29_21_5_0_seedTab i k := running_eq_table_fast 25 (pk2_29_21_5_0.cutWeight 0) pk2_29_21_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_21_5_0_seedLimit_eq : pk2_29_21_5_0.seedLimit = (8432199272926282460929811 / 7138473980402700 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_5_0.cutWeight 0) pk2_29_21_5_0.history pk2_29_21_5_0_seedTab pk2_29_21_5_0_seedRun]; decide +kernel
private def pk2_29_21_5_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML572).getD i (fun _ => 0)
private theorem pk2_29_21_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_5_0.cutWeight 2) i k = pk2_29_21_5_0_pointTab i k := running_eq_table_fast 25 (pk2_29_21_5_0.cutWeight 2) pk2_29_21_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_21_5_0_pointLimit_eq : pk2_29_21_5_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_5_0.cutWeight 2) (fun _ => pk2_29_21_5_0.initialMass) pk2_29_21_5_0_pointTab pk2_29_21_5_0_pointRun]; decide +kernel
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
private def pk2_29_24_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML574).getD i (fun _ => 0)
private theorem pk2_29_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_0_0.cutWeight 0) i k = pk2_29_24_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_0_0.cutWeight 0) pk2_29_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_0_0_seedLimit_eq : pk2_29_24_0_0.seedLimit = (5397901629799899162353 / 3851072632225 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_0_0.cutWeight 0) pk2_29_24_0_0.history pk2_29_24_0_0_seedTab pk2_29_24_0_0_seedRun]; decide +kernel
private def pk2_29_24_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML575).getD i (fun _ => 0)
private theorem pk2_29_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_0_0.cutWeight 2) i k = pk2_29_24_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_0_0.cutWeight 2) pk2_29_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_0_0_pointLimit_eq : pk2_29_24_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_0_0.cutWeight 2) (fun _ => pk2_29_24_0_0.initialMass) pk2_29_24_0_0_pointTab pk2_29_24_0_0_pointRun]; decide +kernel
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
def pk2_29_24_16_0 : Profile := ⟨HS312, ML626, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_29_24_16_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML624).getD i (fun _ => 0)
private theorem pk2_29_24_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_16_0.cutWeight 0) i k = pk2_29_24_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_16_0.cutWeight 0) pk2_29_24_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_16_0_seedLimit_eq : pk2_29_24_16_0.seedLimit = (5397901629799899162353 / 3851072632225 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_16_0.cutWeight 0) pk2_29_24_16_0.history pk2_29_24_16_0_seedTab pk2_29_24_16_0_seedRun]; decide +kernel
private def pk2_29_24_16_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML625).getD i (fun _ => 0)
private theorem pk2_29_24_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_16_0.cutWeight 2) i k = pk2_29_24_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_16_0.cutWeight 2) pk2_29_24_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_16_0_pointLimit_eq : pk2_29_24_16_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_16_0.cutWeight 2) (fun _ => pk2_29_24_16_0.initialMass) pk2_29_24_16_0_pointTab pk2_29_24_16_0_pointRun]; decide +kernel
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
private def pk2_29_24_24_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML577).getD i (fun _ => 0)
private theorem pk2_29_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_24_0.cutWeight 0) i k = pk2_29_24_24_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_24_0.cutWeight 0) pk2_29_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_24_0_seedLimit_eq : pk2_29_24_24_0.seedLimit = (85347822121164284693779 / 62245908667800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_24_0.cutWeight 0) pk2_29_24_24_0.history pk2_29_24_24_0_seedTab pk2_29_24_24_0_seedRun]; decide +kernel
private def pk2_29_24_24_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML578).getD i (fun _ => 0)
private theorem pk2_29_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_24_0.cutWeight 2) i k = pk2_29_24_24_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_24_0.cutWeight 2) pk2_29_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_24_0_pointLimit_eq : pk2_29_24_24_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_24_0.cutWeight 2) (fun _ => pk2_29_24_24_0.initialMass) pk2_29_24_24_0_pointTab pk2_29_24_24_0_pointRun]; decide +kernel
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
private def pk2_29_24_8_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML580).getD i (fun _ => 0)
private theorem pk2_29_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_8_0.cutWeight 0) i k = pk2_29_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_8_0.cutWeight 0) pk2_29_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_8_0_seedLimit_eq : pk2_29_24_8_0.seedLimit = (85347822121164284693779 / 62245908667800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_8_0.cutWeight 0) pk2_29_24_8_0.history pk2_29_24_8_0_seedTab pk2_29_24_8_0_seedRun]; decide +kernel
private def pk2_29_24_8_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML581).getD i (fun _ => 0)
private theorem pk2_29_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_8_0.cutWeight 2) i k = pk2_29_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_8_0.cutWeight 2) pk2_29_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_8_0_pointLimit_eq : pk2_29_24_8_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_8_0.cutWeight 2) (fun _ => pk2_29_24_8_0.initialMass) pk2_29_24_8_0_pointTab pk2_29_24_8_0_pointRun]; decide +kernel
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
private def pk2_29_25_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML574).getD i (fun _ => 0)
private theorem pk2_29_25_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_0_0.cutWeight 0) i k = pk2_29_25_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_0_0.cutWeight 0) pk2_29_25_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_0_0_seedLimit_eq : pk2_29_25_0_0.seedLimit = (5365971678008757357953 / 3851072632225 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_0_0.cutWeight 0) pk2_29_25_0_0.history pk2_29_25_0_0_seedTab pk2_29_25_0_0_seedRun]; decide +kernel
private def pk2_29_25_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML575).getD i (fun _ => 0)
private theorem pk2_29_25_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_0_0.cutWeight 2) i k = pk2_29_25_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_0_0.cutWeight 2) pk2_29_25_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_0_0_pointLimit_eq : pk2_29_25_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_0_0.cutWeight 2) (fun _ => pk2_29_25_0_0.initialMass) pk2_29_25_0_0_pointTab pk2_29_25_0_0_pointRun]; decide +kernel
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
private def pk2_29_25_16_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML624).getD i (fun _ => 0)
private theorem pk2_29_25_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_16_0.cutWeight 0) i k = pk2_29_25_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_16_0.cutWeight 0) pk2_29_25_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_16_0_seedLimit_eq : pk2_29_25_16_0.seedLimit = (5365971678008757357953 / 3851072632225 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_16_0.cutWeight 0) pk2_29_25_16_0.history pk2_29_25_16_0_seedTab pk2_29_25_16_0_seedRun]; decide +kernel
private def pk2_29_25_16_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML625).getD i (fun _ => 0)
private theorem pk2_29_25_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_16_0.cutWeight 2) i k = pk2_29_25_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_16_0.cutWeight 2) pk2_29_25_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_16_0_pointLimit_eq : pk2_29_25_16_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_16_0.cutWeight 2) (fun _ => pk2_29_25_16_0.initialMass) pk2_29_25_16_0_pointTab pk2_29_25_16_0_pointRun]; decide +kernel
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
private def pk2_29_25_1_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML574).getD i (fun _ => 0)
private theorem pk2_29_25_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_1_0.cutWeight 0) i k = pk2_29_25_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_1_0.cutWeight 0) pk2_29_25_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_1_0_seedLimit_eq : pk2_29_25_1_0.seedLimit = (5353258054906540320953 / 3851072632225 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_1_0.cutWeight 0) pk2_29_25_1_0.history pk2_29_25_1_0_seedTab pk2_29_25_1_0_seedRun]; decide +kernel
private def pk2_29_25_1_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML575).getD i (fun _ => 0)
private theorem pk2_29_25_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_1_0.cutWeight 2) i k = pk2_29_25_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_1_0.cutWeight 2) pk2_29_25_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_1_0_pointLimit_eq : pk2_29_25_1_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_1_0.cutWeight 2) (fun _ => pk2_29_25_1_0.initialMass) pk2_29_25_1_0_pointTab pk2_29_25_1_0_pointRun]; decide +kernel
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
private def pk2_29_25_24_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML577).getD i (fun _ => 0)
private theorem pk2_29_25_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_24_0.cutWeight 0) i k = pk2_29_25_24_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_24_0.cutWeight 0) pk2_29_25_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_24_0_seedLimit_eq : pk2_29_25_24_0.seedLimit = (84831729839152360018579 / 62245908667800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_24_0.cutWeight 0) pk2_29_25_24_0.history pk2_29_25_24_0_seedTab pk2_29_25_24_0_seedRun]; decide +kernel
private def pk2_29_25_24_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML578).getD i (fun _ => 0)
private theorem pk2_29_25_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_24_0.cutWeight 2) i k = pk2_29_25_24_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_24_0.cutWeight 2) pk2_29_25_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_24_0_pointLimit_eq : pk2_29_25_24_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_24_0.cutWeight 2) (fun _ => pk2_29_25_24_0.initialMass) pk2_29_25_24_0_pointTab pk2_29_25_24_0_pointRun]; decide +kernel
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
private def pk2_29_25_25_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML577).getD i (fun _ => 0)
private theorem pk2_29_25_25_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_25_0.cutWeight 0) i k = pk2_29_25_25_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_25_0.cutWeight 0) pk2_29_25_25_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_25_0_seedLimit_eq : pk2_29_25_25_0.seedLimit = (84626236175949178522579 / 62245908667800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_25_0.cutWeight 0) pk2_29_25_25_0.history pk2_29_25_25_0_seedTab pk2_29_25_25_0_seedRun]; decide +kernel
private def pk2_29_25_25_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML578).getD i (fun _ => 0)
private theorem pk2_29_25_25_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_25_0.cutWeight 2) i k = pk2_29_25_25_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_25_0.cutWeight 2) pk2_29_25_25_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_25_0_pointLimit_eq : pk2_29_25_25_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_25_0.cutWeight 2) (fun _ => pk2_29_25_25_0.initialMass) pk2_29_25_25_0_pointTab pk2_29_25_25_0_pointRun]; decide +kernel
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
private def pk2_29_25_8_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML580).getD i (fun _ => 0)
private theorem pk2_29_25_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_8_0.cutWeight 0) i k = pk2_29_25_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_8_0.cutWeight 0) pk2_29_25_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_8_0_seedLimit_eq : pk2_29_25_8_0.seedLimit = (84831729839152360018579 / 62245908667800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_8_0.cutWeight 0) pk2_29_25_8_0.history pk2_29_25_8_0_seedTab pk2_29_25_8_0_seedRun]; decide +kernel
private def pk2_29_25_8_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML581).getD i (fun _ => 0)
private theorem pk2_29_25_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_8_0.cutWeight 2) i k = pk2_29_25_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_8_0.cutWeight 2) pk2_29_25_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_8_0_pointLimit_eq : pk2_29_25_8_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_8_0.cutWeight 2) (fun _ => pk2_29_25_8_0.initialMass) pk2_29_25_8_0_pointTab pk2_29_25_8_0_pointRun]; decide +kernel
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
private def pk2_29_28_12_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML583).getD i (fun _ => 0)
private theorem pk2_29_28_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_12_0.cutWeight 0) i k = pk2_29_28_12_0_seedTab i k := running_eq_table_fast 25 (pk2_29_28_12_0.cutWeight 0) pk2_29_28_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_28_12_0_seedLimit_eq : pk2_29_28_12_0.seedLimit = (9673391219476335388223 / 8488078454700 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_12_0.cutWeight 0) pk2_29_28_12_0.history pk2_29_28_12_0_seedTab pk2_29_28_12_0_seedRun]; decide +kernel
private def pk2_29_28_12_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML584).getD i (fun _ => 0)
private theorem pk2_29_28_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_12_0.cutWeight 2) i k = pk2_29_28_12_0_pointTab i k := running_eq_table_fast 25 (pk2_29_28_12_0.cutWeight 2) pk2_29_28_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_28_12_0_pointLimit_eq : pk2_29_28_12_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_12_0.cutWeight 2) (fun _ => pk2_29_28_12_0.initialMass) pk2_29_28_12_0_pointTab pk2_29_28_12_0_pointRun]; decide +kernel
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
def pk2_29_28_4_0 : Profile := ⟨HS322, ML638, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_29_28_4_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML636).getD i (fun _ => 0)
private theorem pk2_29_28_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_4_0.cutWeight 0) i k = pk2_29_28_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_28_4_0.cutWeight 0) pk2_29_28_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_28_4_0_seedLimit_eq : pk2_29_28_4_0.seedLimit = (487460925209134029970979 / 415915844280300 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_4_0.cutWeight 0) pk2_29_28_4_0.history pk2_29_28_4_0_seedTab pk2_29_28_4_0_seedRun]; decide +kernel
private def pk2_29_28_4_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML637).getD i (fun _ => 0)
private theorem pk2_29_28_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_4_0.cutWeight 2) i k = pk2_29_28_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_28_4_0.cutWeight 2) pk2_29_28_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_28_4_0_pointLimit_eq : pk2_29_28_4_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_4_0.cutWeight 2) (fun _ => pk2_29_28_4_0.initialMass) pk2_29_28_4_0_pointTab pk2_29_28_4_0_pointRun]; decide +kernel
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
def pk2_29_28_8_0 : Profile := ⟨HS323, ML641, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_29_28_8_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML639).getD i (fun _ => 0)
private theorem pk2_29_28_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_8_0.cutWeight 0) i k = pk2_29_28_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_28_8_0.cutWeight 0) pk2_29_28_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_28_8_0_seedLimit_eq : pk2_29_28_8_0.seedLimit = (21490634794425732717179 / 16976156909400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_8_0.cutWeight 0) pk2_29_28_8_0.history pk2_29_28_8_0_seedTab pk2_29_28_8_0_seedRun]; decide +kernel
private def pk2_29_28_8_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML640).getD i (fun _ => 0)
private theorem pk2_29_28_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_8_0.cutWeight 2) i k = pk2_29_28_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_28_8_0.cutWeight 2) pk2_29_28_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_28_8_0_pointLimit_eq : pk2_29_28_8_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_8_0.cutWeight 2) (fun _ => pk2_29_28_8_0.initialMass) pk2_29_28_8_0_pointTab pk2_29_28_8_0_pointRun]; decide +kernel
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
def pk2_29_29_0_0 : Profile := ⟨HS324, ML644, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_29_29_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML642).getD i (fun _ => 0)
private theorem pk2_29_29_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_0_0.cutWeight 0) i k = pk2_29_29_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_0_0.cutWeight 0) pk2_29_29_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_0_0_seedLimit_eq : pk2_29_29_0_0.seedLimit = (134075833424409931951801 / 103978961070075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_0_0.cutWeight 0) pk2_29_29_0_0.history pk2_29_29_0_0_seedTab pk2_29_29_0_0_seedRun]; decide +kernel
private def pk2_29_29_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML643).getD i (fun _ => 0)
private theorem pk2_29_29_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_0_0.cutWeight 2) i k = pk2_29_29_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_0_0.cutWeight 2) pk2_29_29_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_0_0_pointLimit_eq : pk2_29_29_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_0_0.cutWeight 2) (fun _ => pk2_29_29_0_0.initialMass) pk2_29_29_0_0_pointTab pk2_29_29_0_0_pointRun]; decide +kernel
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
private def pk2_29_29_12_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML583).getD i (fun _ => 0)
private theorem pk2_29_29_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_12_0.cutWeight 0) i k = pk2_29_29_12_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_12_0.cutWeight 0) pk2_29_29_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_12_0_seedLimit_eq : pk2_29_29_12_0.seedLimit = (9603014999201982023423 / 8488078454700 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_12_0.cutWeight 0) pk2_29_29_12_0.history pk2_29_29_12_0_seedTab pk2_29_29_12_0_seedRun]; decide +kernel
private def pk2_29_29_12_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML584).getD i (fun _ => 0)
private theorem pk2_29_29_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_12_0.cutWeight 2) i k = pk2_29_29_12_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_12_0.cutWeight 2) pk2_29_29_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_12_0_pointLimit_eq : pk2_29_29_12_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_12_0.cutWeight 2) (fun _ => pk2_29_29_12_0.initialMass) pk2_29_29_12_0_pointTab pk2_29_29_12_0_pointRun]; decide +kernel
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
private def pk2_29_29_13_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML583).getD i (fun _ => 0)
private theorem pk2_29_29_13_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_13_0.cutWeight 0) i k = pk2_29_29_13_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_13_0.cutWeight 0) pk2_29_29_13_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_13_0_seedLimit_eq : pk2_29_29_13_0.seedLimit = (9574993136037911819423 / 8488078454700 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_13_0.cutWeight 0) pk2_29_29_13_0.history pk2_29_29_13_0_seedTab pk2_29_29_13_0_seedRun]; decide +kernel
private def pk2_29_29_13_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML584).getD i (fun _ => 0)
private theorem pk2_29_29_13_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_13_0.cutWeight 2) i k = pk2_29_29_13_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_13_0.cutWeight 2) pk2_29_29_13_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_13_0_pointLimit_eq : pk2_29_29_13_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_13_0.cutWeight 2) (fun _ => pk2_29_29_13_0.initialMass) pk2_29_29_13_0_pointTab pk2_29_29_13_0_pointRun]; decide +kernel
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
def pk2_29_29_16_0 : Profile := ⟨HS327, ML649, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_29_29_16_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML647).getD i (fun _ => 0)
private theorem pk2_29_29_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_16_0.cutWeight 0) i k = pk2_29_29_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_16_0.cutWeight 0) pk2_29_29_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_16_0_seedLimit_eq : pk2_29_29_16_0.seedLimit = (134075833424409931951801 / 103978961070075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_16_0.cutWeight 0) pk2_29_29_16_0.history pk2_29_29_16_0_seedTab pk2_29_29_16_0_seedRun]; decide +kernel
private def pk2_29_29_16_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML648).getD i (fun _ => 0)
private theorem pk2_29_29_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_16_0.cutWeight 2) i k = pk2_29_29_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_16_0.cutWeight 2) pk2_29_29_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_16_0_pointLimit_eq : pk2_29_29_16_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_16_0.cutWeight 2) (fun _ => pk2_29_29_16_0.initialMass) pk2_29_29_16_0_pointTab pk2_29_29_16_0_pointRun]; decide +kernel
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
private def pk2_29_29_17_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML647).getD i (fun _ => 0)
private theorem pk2_29_29_17_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_17_0.cutWeight 0) i k = pk2_29_29_17_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_17_0.cutWeight 0) pk2_29_29_17_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_17_0_seedLimit_eq : pk2_29_29_17_0.seedLimit = (133732565600650071952801 / 103978961070075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_17_0.cutWeight 0) pk2_29_29_17_0.history pk2_29_29_17_0_seedTab pk2_29_29_17_0_seedRun]; decide +kernel
private def pk2_29_29_17_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML648).getD i (fun _ => 0)
private theorem pk2_29_29_17_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_17_0.cutWeight 2) i k = pk2_29_29_17_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_17_0.cutWeight 2) pk2_29_29_17_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_17_0_pointLimit_eq : pk2_29_29_17_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_17_0.cutWeight 2) (fun _ => pk2_29_29_17_0.initialMass) pk2_29_29_17_0_pointTab pk2_29_29_17_0_pointRun]; decide +kernel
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
private def pk2_29_29_1_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML642).getD i (fun _ => 0)
private theorem pk2_29_29_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_1_0.cutWeight 0) i k = pk2_29_29_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_1_0.cutWeight 0) pk2_29_29_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_1_0_seedLimit_eq : pk2_29_29_1_0.seedLimit = (133732565600650071952801 / 103978961070075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_1_0.cutWeight 0) pk2_29_29_1_0.history pk2_29_29_1_0_seedTab pk2_29_29_1_0_seedRun]; decide +kernel
private def pk2_29_29_1_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML643).getD i (fun _ => 0)
private theorem pk2_29_29_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_1_0.cutWeight 2) i k = pk2_29_29_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_1_0.cutWeight 2) pk2_29_29_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_1_0_pointLimit_eq : pk2_29_29_1_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_1_0.cutWeight 2) (fun _ => pk2_29_29_1_0.initialMass) pk2_29_29_1_0_pointTab pk2_29_29_1_0_pointRun]; decide +kernel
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
def pk2_29_29_20_0 : Profile := ⟨HS330, ML654, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_29_29_20_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML652).getD i (fun _ => 0)
private theorem pk2_29_29_20_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_20_0.cutWeight 0) i k = pk2_29_29_20_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_20_0.cutWeight 0) pk2_29_29_20_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_20_0_seedLimit_eq : pk2_29_29_20_0.seedLimit = (484012490415690715095779 / 415915844280300 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_20_0.cutWeight 0) pk2_29_29_20_0.history pk2_29_29_20_0_seedTab pk2_29_29_20_0_seedRun]; decide +kernel
private def pk2_29_29_20_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML653).getD i (fun _ => 0)
private theorem pk2_29_29_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_20_0.cutWeight 2) i k = pk2_29_29_20_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_20_0.cutWeight 2) pk2_29_29_20_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_20_0_pointLimit_eq : pk2_29_29_20_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_20_0.cutWeight 2) (fun _ => pk2_29_29_20_0.initialMass) pk2_29_29_20_0_pointTab pk2_29_29_20_0_pointRun]; decide +kernel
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
private def pk2_29_29_21_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML652).getD i (fun _ => 0)
private theorem pk2_29_29_21_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_21_0.cutWeight 0) i k = pk2_29_29_21_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_21_0.cutWeight 0) pk2_29_29_21_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_21_0_seedLimit_eq : pk2_29_29_21_0.seedLimit = (482639419120651275099779 / 415915844280300 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_21_0.cutWeight 0) pk2_29_29_21_0.history pk2_29_29_21_0_seedTab pk2_29_29_21_0_seedRun]; decide +kernel
private def pk2_29_29_21_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML653).getD i (fun _ => 0)
private theorem pk2_29_29_21_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_21_0.cutWeight 2) i k = pk2_29_29_21_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_21_0.cutWeight 2) pk2_29_29_21_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_21_0_pointLimit_eq : pk2_29_29_21_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_21_0.cutWeight 2) (fun _ => pk2_29_29_21_0.initialMass) pk2_29_29_21_0_pointTab pk2_29_29_21_0_pointRun]; decide +kernel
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
private def pk2_29_29_24_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML586).getD i (fun _ => 0)
private theorem pk2_29_29_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_24_0.cutWeight 0) i k = pk2_29_29_24_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_24_0.cutWeight 0) pk2_29_29_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_24_0_seedLimit_eq : pk2_29_29_24_0.seedLimit = (21349882353877025987579 / 16976156909400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_24_0.cutWeight 0) pk2_29_29_24_0.history pk2_29_29_24_0_seedTab pk2_29_29_24_0_seedRun]; decide +kernel
private def pk2_29_29_24_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML587).getD i (fun _ => 0)
private theorem pk2_29_29_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_24_0.cutWeight 2) i k = pk2_29_29_24_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_24_0.cutWeight 2) pk2_29_29_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_24_0_pointLimit_eq : pk2_29_29_24_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_24_0.cutWeight 2) (fun _ => pk2_29_29_24_0.initialMass) pk2_29_29_24_0_pointTab pk2_29_29_24_0_pointRun]; decide +kernel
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
private def pk2_29_29_25_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML586).getD i (fun _ => 0)
private theorem pk2_29_29_25_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_25_0.cutWeight 0) i k = pk2_29_29_25_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_25_0.cutWeight 0) pk2_29_29_25_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_25_0_seedLimit_eq : pk2_29_29_25_0.seedLimit = (21293838627548885579579 / 16976156909400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_25_0.cutWeight 0) pk2_29_29_25_0.history pk2_29_29_25_0_seedTab pk2_29_29_25_0_seedRun]; decide +kernel
private def pk2_29_29_25_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML587).getD i (fun _ => 0)
private theorem pk2_29_29_25_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_25_0.cutWeight 2) i k = pk2_29_29_25_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_25_0.cutWeight 2) pk2_29_29_25_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_25_0_pointLimit_eq : pk2_29_29_25_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_25_0.cutWeight 2) (fun _ => pk2_29_29_25_0.initialMass) pk2_29_29_25_0_pointTab pk2_29_29_25_0_pointRun]; decide +kernel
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
private def pk2_29_29_28_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML589).getD i (fun _ => 0)
private theorem pk2_29_29_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_28_0.cutWeight 0) i k = pk2_29_29_28_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_28_0.cutWeight 0) pk2_29_29_28_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_28_0_seedLimit_eq : pk2_29_29_28_0.seedLimit = (9603014999201982023423 / 8488078454700 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_28_0.cutWeight 0) pk2_29_29_28_0.history pk2_29_29_28_0_seedTab pk2_29_29_28_0_seedRun]; decide +kernel
private def pk2_29_29_28_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML590).getD i (fun _ => 0)
private theorem pk2_29_29_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_28_0.cutWeight 2) i k = pk2_29_29_28_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_28_0.cutWeight 2) pk2_29_29_28_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_28_0_pointLimit_eq : pk2_29_29_28_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_28_0.cutWeight 2) (fun _ => pk2_29_29_28_0.initialMass) pk2_29_29_28_0_pointTab pk2_29_29_28_0_pointRun]; decide +kernel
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
private def pk2_29_29_29_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML589).getD i (fun _ => 0)
private theorem pk2_29_29_29_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 0) i k = pk2_29_29_29_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_29_0_seedLimit_eq : pk2_29_29_29_0.seedLimit = (9574993136037911819423 / 8488078454700 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0.history pk2_29_29_29_0_seedTab pk2_29_29_29_0_seedRun]; decide +kernel
private def pk2_29_29_29_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML590).getD i (fun _ => 0)
private theorem pk2_29_29_29_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 2) i k = pk2_29_29_29_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_29_0.cutWeight 2) pk2_29_29_29_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_29_0_pointLimit_eq : pk2_29_29_29_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0.cutWeight 2) (fun _ => pk2_29_29_29_0.initialMass) pk2_29_29_29_0_pointTab pk2_29_29_29_0_pointRun]; decide +kernel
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
private def pk2_29_29_4_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML636).getD i (fun _ => 0)
private theorem pk2_29_29_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_4_0.cutWeight 0) i k = pk2_29_29_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_4_0.cutWeight 0) pk2_29_29_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_4_0_seedLimit_eq : pk2_29_29_4_0.seedLimit = (484012490415690715095779 / 415915844280300 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_4_0.cutWeight 0) pk2_29_29_4_0.history pk2_29_29_4_0_seedTab pk2_29_29_4_0_seedRun]; decide +kernel
private def pk2_29_29_4_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML637).getD i (fun _ => 0)
private theorem pk2_29_29_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_4_0.cutWeight 2) i k = pk2_29_29_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_4_0.cutWeight 2) pk2_29_29_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_4_0_pointLimit_eq : pk2_29_29_4_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_4_0.cutWeight 2) (fun _ => pk2_29_29_4_0.initialMass) pk2_29_29_4_0_pointTab pk2_29_29_4_0_pointRun]; decide +kernel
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
private def pk2_29_29_5_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML636).getD i (fun _ => 0)
private theorem pk2_29_29_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_5_0.cutWeight 0) i k = pk2_29_29_5_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_5_0.cutWeight 0) pk2_29_29_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_5_0_seedLimit_eq : pk2_29_29_5_0.seedLimit = (482639419120651275099779 / 415915844280300 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_5_0.cutWeight 0) pk2_29_29_5_0.history pk2_29_29_5_0_seedTab pk2_29_29_5_0_seedRun]; decide +kernel
private def pk2_29_29_5_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML637).getD i (fun _ => 0)
private theorem pk2_29_29_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_5_0.cutWeight 2) i k = pk2_29_29_5_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_5_0.cutWeight 2) pk2_29_29_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_5_0_pointLimit_eq : pk2_29_29_5_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_5_0.cutWeight 2) (fun _ => pk2_29_29_5_0.initialMass) pk2_29_29_5_0_pointTab pk2_29_29_5_0_pointRun]; decide +kernel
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
private def pk2_29_29_8_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML639).getD i (fun _ => 0)
private theorem pk2_29_29_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_8_0.cutWeight 0) i k = pk2_29_29_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_8_0.cutWeight 0) pk2_29_29_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_8_0_seedLimit_eq : pk2_29_29_8_0.seedLimit = (21349882353877025987579 / 16976156909400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_8_0.cutWeight 0) pk2_29_29_8_0.history pk2_29_29_8_0_seedTab pk2_29_29_8_0_seedRun]; decide +kernel
private def pk2_29_29_8_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML640).getD i (fun _ => 0)
private theorem pk2_29_29_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_8_0.cutWeight 2) i k = pk2_29_29_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_8_0.cutWeight 2) pk2_29_29_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_8_0_pointLimit_eq : pk2_29_29_8_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_8_0.cutWeight 2) (fun _ => pk2_29_29_8_0.initialMass) pk2_29_29_8_0_pointTab pk2_29_29_8_0_pointRun]; decide +kernel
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
private def pk2_29_29_9_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML639).getD i (fun _ => 0)
private theorem pk2_29_29_9_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_9_0.cutWeight 0) i k = pk2_29_29_9_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_9_0.cutWeight 0) pk2_29_29_9_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_9_0_seedLimit_eq : pk2_29_29_9_0.seedLimit = (21293838627548885579579 / 16976156909400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_9_0.cutWeight 0) pk2_29_29_9_0.history pk2_29_29_9_0_seedTab pk2_29_29_9_0_seedRun]; decide +kernel
private def pk2_29_29_9_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML640).getD i (fun _ => 0)
private theorem pk2_29_29_9_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_9_0.cutWeight 2) i k = pk2_29_29_9_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_9_0.cutWeight 2) pk2_29_29_9_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_9_0_pointLimit_eq : pk2_29_29_9_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_9_0.cutWeight 2) (fun _ => pk2_29_29_9_0.initialMass) pk2_29_29_9_0_pointTab pk2_29_29_9_0_pointRun]; decide +kernel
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
def pk2_29_4_0_0 : Profile := ⟨HS340, ML666, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_29_4_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML664).getD i (fun _ => 0)
private theorem pk2_29_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_0_0.cutWeight 0) i k = pk2_29_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_4_0_0.cutWeight 0) pk2_29_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_4_0_0_seedLimit_eq : pk2_29_4_0_0.seedLimit = (3767910152213340631423963 / 2855389592161080 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_0_0.cutWeight 0) pk2_29_4_0_0.history pk2_29_4_0_0_seedTab pk2_29_4_0_0_seedRun]; decide +kernel
private def pk2_29_4_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML665).getD i (fun _ => 0)
private theorem pk2_29_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_0_0.cutWeight 2) i k = pk2_29_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_4_0_0.cutWeight 2) pk2_29_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_4_0_0_pointLimit_eq : pk2_29_4_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_0_0.cutWeight 2) (fun _ => pk2_29_4_0_0.initialMass) pk2_29_4_0_0_pointTab pk2_29_4_0_0_pointRun]; decide +kernel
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
def pk2_29_4_4_0 : Profile := ⟨HS341, ML669, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_29_4_4_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML667).getD i (fun _ => 0)
private theorem pk2_29_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_4_0.cutWeight 0) i k = pk2_29_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_4_4_0.cutWeight 0) pk2_29_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_4_4_0_seedLimit_eq : pk2_29_4_4_0.seedLimit = (3408917505681755980890833 / 2855389592161080 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_4_0.cutWeight 0) pk2_29_4_4_0.history pk2_29_4_4_0_seedTab pk2_29_4_4_0_seedRun]; decide +kernel
private def pk2_29_4_4_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML668).getD i (fun _ => 0)
private theorem pk2_29_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_4_0.cutWeight 2) i k = pk2_29_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_4_4_0.cutWeight 2) pk2_29_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_4_4_0_pointLimit_eq : pk2_29_4_4_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_4_0.cutWeight 2) (fun _ => pk2_29_4_4_0.initialMass) pk2_29_4_4_0_pointTab pk2_29_4_4_0_pointRun]; decide +kernel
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
private def pk2_29_5_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML664).getD i (fun _ => 0)
private theorem pk2_29_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_0_0.cutWeight 0) i k = pk2_29_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_5_0_0.cutWeight 0) pk2_29_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_5_0_0_seedLimit_eq : pk2_29_5_0_0.seedLimit = (3744235591713048159505243 / 2855389592161080 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_0_0.cutWeight 0) pk2_29_5_0_0.history pk2_29_5_0_0_seedTab pk2_29_5_0_0_seedRun]; decide +kernel
private def pk2_29_5_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML665).getD i (fun _ => 0)
private theorem pk2_29_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_0_0.cutWeight 2) i k = pk2_29_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_5_0_0.cutWeight 2) pk2_29_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_5_0_0_pointLimit_eq : pk2_29_5_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_0_0.cutWeight 2) (fun _ => pk2_29_5_0_0.initialMass) pk2_29_5_0_0_pointTab pk2_29_5_0_0_pointRun]; decide +kernel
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
private def pk2_29_5_4_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML667).getD i (fun _ => 0)
private theorem pk2_29_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_4_0.cutWeight 0) i k = pk2_29_5_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_5_4_0.cutWeight 0) pk2_29_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_5_4_0_seedLimit_eq : pk2_29_5_4_0.seedLimit = (3385242945181463508972113 / 2855389592161080 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_4_0.cutWeight 0) pk2_29_5_4_0.history pk2_29_5_4_0_seedTab pk2_29_5_4_0_seedRun]; decide +kernel
private def pk2_29_5_4_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML668).getD i (fun _ => 0)
private theorem pk2_29_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_4_0.cutWeight 2) i k = pk2_29_5_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_5_4_0.cutWeight 2) pk2_29_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_5_4_0_pointLimit_eq : pk2_29_5_4_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_4_0.cutWeight 2) (fun _ => pk2_29_5_4_0.initialMass) pk2_29_5_4_0_pointTab pk2_29_5_4_0_pointRun]; decide +kernel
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
private def pk2_29_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML592).getD i (fun _ => 0)
private theorem pk2_29_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_0_0.cutWeight 0) i k = pk2_29_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_8_0_0.cutWeight 0) pk2_29_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_8_0_0_seedLimit_eq : pk2_29_8_0_0.seedLimit = (1728595949033085872533 / 1232343242312 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_0_0.cutWeight 0) pk2_29_8_0_0.history pk2_29_8_0_0_seedTab pk2_29_8_0_0_seedRun]; decide +kernel
private def pk2_29_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML593).getD i (fun _ => 0)
private theorem pk2_29_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_0_0.cutWeight 2) i k = pk2_29_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_8_0_0.cutWeight 2) pk2_29_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_8_0_0_pointLimit_eq : pk2_29_8_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_0_0.cutWeight 2) (fun _ => pk2_29_8_0_0.initialMass) pk2_29_8_0_0_pointTab pk2_29_8_0_0_pointRun]; decide +kernel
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
private def pk2_29_8_8_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML595).getD i (fun _ => 0)
private theorem pk2_29_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_8_0.cutWeight 0) i k = pk2_29_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_8_8_0.cutWeight 0) pk2_29_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_8_8_0_seedLimit_eq : pk2_29_8_8_0.seedLimit = (8541184014270239485573 / 6224590866780 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_8_0.cutWeight 0) pk2_29_8_8_0.history pk2_29_8_8_0_seedTab pk2_29_8_8_0_seedRun]; decide +kernel
private def pk2_29_8_8_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML596).getD i (fun _ => 0)
private theorem pk2_29_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_8_0.cutWeight 2) i k = pk2_29_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_8_8_0.cutWeight 2) pk2_29_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_8_8_0_pointLimit_eq : pk2_29_8_8_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_8_0.cutWeight 2) (fun _ => pk2_29_8_8_0.initialMass) pk2_29_8_8_0_pointTab pk2_29_8_8_0_pointRun]; decide +kernel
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
private def pk2_29_9_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML592).getD i (fun _ => 0)
private theorem pk2_29_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_0_0.cutWeight 0) i k = pk2_29_9_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_9_0_0.cutWeight 0) pk2_29_9_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_9_0_0_seedLimit_eq : pk2_29_9_0_0.seedLimit = (1718378364459920495125 / 1232343242312 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_0_0.cutWeight 0) pk2_29_9_0_0.history pk2_29_9_0_0_seedTab pk2_29_9_0_0_seedRun]; decide +kernel
private def pk2_29_9_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML593).getD i (fun _ => 0)
private theorem pk2_29_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_0_0.cutWeight 2) i k = pk2_29_9_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_9_0_0.cutWeight 2) pk2_29_9_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_9_0_0_pointLimit_eq : pk2_29_9_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_0_0.cutWeight 2) (fun _ => pk2_29_9_0_0.initialMass) pk2_29_9_0_0_pointTab pk2_29_9_0_0_pointRun]; decide +kernel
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
private def pk2_29_9_1_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML592).getD i (fun _ => 0)
private theorem pk2_29_9_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_1_0.cutWeight 0) i k = pk2_29_9_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_9_1_0.cutWeight 0) pk2_29_9_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_9_1_0_seedLimit_eq : pk2_29_9_1_0.seedLimit = (1714310005067211043285 / 1232343242312 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_1_0.cutWeight 0) pk2_29_9_1_0.history pk2_29_9_1_0_seedTab pk2_29_9_1_0_seedRun]; decide +kernel
private def pk2_29_9_1_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML593).getD i (fun _ => 0)
private theorem pk2_29_9_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_1_0.cutWeight 2) i k = pk2_29_9_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_9_1_0.cutWeight 2) pk2_29_9_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_9_1_0_pointLimit_eq : pk2_29_9_1_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_1_0.cutWeight 2) (fun _ => pk2_29_9_1_0.initialMass) pk2_29_9_1_0_pointTab pk2_29_9_1_0_pointRun]; decide +kernel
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
private def pk2_29_9_8_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML595).getD i (fun _ => 0)
private theorem pk2_29_9_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_8_0.cutWeight 0) i k = pk2_29_9_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_9_8_0.cutWeight 0) pk2_29_9_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_9_8_0_seedLimit_eq : pk2_29_9_8_0.seedLimit = (8489574786069047018053 / 6224590866780 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_8_0.cutWeight 0) pk2_29_9_8_0.history pk2_29_9_8_0_seedTab pk2_29_9_8_0_seedRun]; decide +kernel
private def pk2_29_9_8_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML596).getD i (fun _ => 0)
private theorem pk2_29_9_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_8_0.cutWeight 2) i k = pk2_29_9_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_9_8_0.cutWeight 2) pk2_29_9_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_9_8_0_pointLimit_eq : pk2_29_9_8_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_8_0.cutWeight 2) (fun _ => pk2_29_9_8_0.initialMass) pk2_29_9_8_0_pointTab pk2_29_9_8_0_pointRun]; decide +kernel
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
def pk2_4_0_0_0 : Profile := ⟨HS349, ML679, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_4_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML677).getD i (fun _ => 0)
private theorem pk2_4_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_0_0_0.cutWeight 0) i k = pk2_4_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_4_0_0_0.cutWeight 0) pk2_4_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_4_0_0_0_seedLimit_eq : pk2_4_0_0_0.seedLimit = (1353270920307721702050818 / 924807584967175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_4_0_0_0.cutWeight 0) pk2_4_0_0_0.history pk2_4_0_0_0_seedTab pk2_4_0_0_0_seedRun]; decide +kernel
private def pk2_4_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML678).getD i (fun _ => 0)
private theorem pk2_4_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_0_0_0.cutWeight 2) i k = pk2_4_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_4_0_0_0.cutWeight 2) pk2_4_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_4_0_0_0_pointLimit_eq : pk2_4_0_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_4_0_0_0.cutWeight 2) (fun _ => pk2_4_0_0_0.initialMass) pk2_4_0_0_0_pointTab pk2_4_0_0_0_pointRun]; decide +kernel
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
def pk2_4_4_0_0 : Profile := ⟨HS350, ML682, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_4_4_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML680).getD i (fun _ => 0)
private theorem pk2_4_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_4_0_0.cutWeight 0) i k = pk2_4_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_4_4_0_0.cutWeight 0) pk2_4_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_4_4_0_0_seedLimit_eq : pk2_4_4_0_0.seedLimit = (33943474767829861013309896 / 24969804794113725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_4_4_0_0.cutWeight 0) pk2_4_4_0_0.history pk2_4_4_0_0_seedTab pk2_4_4_0_0_seedRun]; decide +kernel
private def pk2_4_4_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML681).getD i (fun _ => 0)
private theorem pk2_4_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_4_0_0.cutWeight 2) i k = pk2_4_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_4_4_0_0.cutWeight 2) pk2_4_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_4_4_0_0_pointLimit_eq : pk2_4_4_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_4_4_0_0.cutWeight 2) (fun _ => pk2_4_4_0_0.initialMass) pk2_4_4_0_0_pointTab pk2_4_4_0_0_pointRun]; decide +kernel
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
private def pk2_5_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML677).getD i (fun _ => 0)
private theorem pk2_5_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_0_0_0.cutWeight 0) i k = pk2_5_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_5_0_0_0.cutWeight 0) pk2_5_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_5_0_0_0_seedLimit_eq : pk2_5_0_0_0.seedLimit = (1344411966497500740603818 / 924807584967175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_5_0_0_0.cutWeight 0) pk2_5_0_0_0.history pk2_5_0_0_0_seedTab pk2_5_0_0_0_seedRun]; decide +kernel
private def pk2_5_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML678).getD i (fun _ => 0)
private theorem pk2_5_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_0_0_0.cutWeight 2) i k = pk2_5_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_5_0_0_0.cutWeight 2) pk2_5_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_5_0_0_0_pointLimit_eq : pk2_5_0_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_5_0_0_0.cutWeight 2) (fun _ => pk2_5_0_0_0.initialMass) pk2_5_0_0_0_pointTab pk2_5_0_0_0_pointRun]; decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231652,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1270690248259,21751752340,8963416700,610146326],
![2712970603,70249689653,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973597,426637905230,0,371534526],
![6102981255730,0,76072567970,1106525084],
![0,0,0,159090973],
![42451190241639,641944651808,53098350585,0],
![21976075618938,216110416028,3949794325,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1677123875775,114027033570,19823861820,513198810]
  | some i => match i.val with
    | 1 => ![440665755582,116750052667,19853882814,406539132]
    | 3 => ![440665755582,116750052667,19853882814,406539280]
    | 4 => ![440665755582,116750052667,19853882814,406539280]
    | 5 => ![1874324054570,114027033570,19823861820,456138529]
    | 7 => ![1890443996293,114027033570,19823861820,451623830]
    | 9 => ![1726910994782,114027033570,21032940772,497423709]
    | 10 => ![2051107186158,116232945096,20525335877,424585224]
    | 12 => ![1987386969364,115309453772,23145093768,429103491]
    | 13 => ![2037839285081,114080026097,19823861820,449869578]
    | 15 => ![1968840502679,115040665483,19823861820,449869578]
    | 16 => ![2275491372538,120021716373,22770374625,371191531]
    | 17 => ![2125075428300,117304959858,21265519247,398862895]
    | 18 => ![2449103148584,123458822223,28583019031,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2863447,100334165,3946940,[80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,120242924,91016967,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002779,127199362,123599381,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,116696752892,19843875872,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,127199363,123599381,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,116696752892,19843875872,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002778,127199362,123599381,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,153361249,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77574937,127199362,123599381,161643121,179897305],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,2515065,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5161731,3067220,3168018,2377145,2116346]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,154147314,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77825867,127199362,123599381,161691791,179897305],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,2501975,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5144373,3067220,3168018,2376335,2116346]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,146172903,105235633,202586354,202586354,202586354,202586354,105235633,105235633,105235633,105235633,75280246,127199362,125024915,161198045,179897305],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,2638873,3749481,1842303,1842303,1842303,1842303,3749481,3749481,3749481,3749481,5320466,3067220,3128104,2384557,2116346]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619601,138619601,138619601,138619600,138619601,138619601,138619601,138619601,138619601,138619601,161981780,106025487,199155982,199155982,199155982,199155982,106025487,106025487,106025487,106025487,80326816,128050282,124426218,162176872,179897305],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2371505,3722018,1883736,1883736,1883736,1883736,3722018,3722018,3722018,3722018,4971370,3043395,3144867,2368256,2116346]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,158874566,115445983,216851237,216851237,216851237,216851237,115445983,115445983,115445983,115445983,79334919,129001832,127514541,161984485,179897305],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2423251,3396308,1723531,1723531,1723531,1723531,3396308,3396308,3396308,3396308,5039984,3016752,3058396,2371460,2116346]⟩,
⟨46746,114027927428,7948159370,0,0,0,0,[128185038,128185038,128185038,128185038,128185038,128185038,128185038,128185038,128185038,128185038,161334797,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,80120283,127199362,123599381,162136813,179897305],[3039622,3039622,3039622,3039622,3039622,3039622,3039622,3039622,3039622,3039622,2382280,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,4985656,3067220,3168018,2368924,2116346]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059793,133059793,133059793,157970190,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,79046221,127199362,123599381,161928489,179897305],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2438311,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5059955,3067220,3168018,2372393,2116346]⟩,
⟨48940,119966944847,9248530741,0,0,0,0,[153784110,153784110,153784110,153784110,153784110,153784110,153784110,153784110,153784110,153784110,172923486,114098680,214320492,214320492,214320492,214320492,114098680,114098680,114098680,114098680,83819669,130774005,127072854,162854341,179897305],[2508023,2508023,2508023,2508023,2508023,2508023,2508023,2508023,2508023,2508023,2200577,3441308,1744372,1744372,1744372,1744372,3441308,3441308,3441308,3441308,4762880,2977038,3070763,2356974,2116346]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618593,143618593,143618593,165588722,108686821,204154974,204154974,204154974,204154974,108686821,108686821,108686821,108686821,81478237,128948160,125298683,162400200,179897305],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2311438,3629482,1828087,1828087,1828087,1828087,3629482,3629482,3629482,3629482,4902139,3018255,3120438,2364537,2116346]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,181389383,134998067,251394156,251394156,202924354,202924354,134998067,134998067,134998067,134998067,86522185,135816729,133924304,163378518,179897305],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2098324,2884277,1441315,1441315,1838221,1838221,2884277,2884277,2884277,2884277,4602146,2866299,2907857,2348245,2116346]⟩,
⟨45067,113974958739,10048144943,0,0,0,0,[113344761,113344761,113344761,113344761,113344761,113344761,113344761,113344761,113344761,113344761,143745129,103503336,194418429,170456466,194418429,194418429,103503336,103503336,103503336,103503336,74505242,127199362,123599381,161047726,179897305],[3467523,3467523,3467523,3467523,3467523,3467523,3467523,3467523,3467523,3467523,2692188,3812967,1940957,2230374,1940957,1940957,3812967,3812967,3812967,3812967,5376752,3067220,3168018,2387060,2116346]⟩]
private theorem success : checkAll pk2_29_1_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_1_1_0 lg mn ≤ 118072178573035801 := by decide +kernel
theorem cert : Cert pk2_29_1_1_0 ![5000000000000,1490000000000,0,0] 118072178573035801 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_1_1_0 118072178573035801 ≤ 120433436130165998 := by decide +kernel
end pk2_29_1_1_0_v

namespace pk2_29_21_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487537450308,0,0,378990863],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68152277],
![0,2833991865,0,0],
![0,0,0,0],
![0,0,0,0],
![1498113639261,99968773650,3276275267,0],
![3559419672,20870026,5605376173,574922037],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,139570,0,0],
![0,0,0,0],
![0,0,0,0],
![1902756049677,389790128440,0,1521270398],
![4480587730519,0,73852166026,0],
![0,0,0,159090973],
![42336613645762,690769262938,28025512833,0],
![21288959537151,203550161942,27065628799,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394949450018,103759036623,18840446802,512838415]
  | some i => match i.val with
    | 1 => ![440665661628,121107578497,18870467269,406539159]
    | 3 => ![415912303650,121107578497,18870467269,431080132]
    | 4 => ![415912303650,121107578497,18870467269,431080132]
    | 5 => ![1429990699131,104168242352,18840446802,499270035]
    | 7 => ![1449444259376,104212280509,18840446802,498334255]
    | 9 => ![1330449479379,103856770169,18840446802,539825035]
    | 10 => ![1564997115511,106308830613,18840446802,461950857]
    | 12 => ![1446900224036,104436349511,20945296506,493572877]
    | 13 => ![1851309405266,103955584290,18840446802,503788880]
    | 15 => ![1486145527966,105058604088,18840446802,480350381]
    | 16 => ![1652244519836,108078261900,19890762984,429036269]
    | 17 => ![1605330421926,107051226947,19325993824,441437157]
    | 18 => ![1737176404179,109937575131,25003231465,406593073]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,118315194,89557786,187224499,187224499,187224499,187224499,89557786,89557786,89557786,89557786,67388104,123213798,119726616,154422962,174072210],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,3315972,4444827,2027847,2027847,2027847,2027847,4444827,4444827,4444827,4444827,5970905,3178814,3276453,2497384,2186703]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,117108122,88645417,187224499,187224499,187224499,187224499,88645417,88644102,88644102,88644102,67002779,123213798,119726616,154348225,174072210],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,3349769,4490910,2027847,2027847,2027847,2027847,4490910,4490976,4490976,4490976,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,117108122,88645417,187224499,187224499,187224499,187224499,88645417,88644102,88644102,88644102,67002778,123213798,119726616,154348225,174072210],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,3349769,4490910,2027847,2027847,2027847,2027847,4490910,4490976,4490976,4490976,6005881,3178814,3276453,2498629,2186703]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,107308320,116263772,116263772,142784005,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,75199132,123213798,119726616,155937980,174072210],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3677413,3373411,3373411,2713295,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5326077,3178814,3276453,2472154,2186703]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592,116489592,116489592,116489592,116489592,116489592,116489592,108768140,117845422,117845422,143732625,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,75501954,123213798,119726616,155996715,174072210],[3367088,3367088,3367088,3367088,3367088,3367088,3367088,3626654,3329125,3329125,2692463,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5305130,3178814,3276453,2471176,2186703]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,137930049,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,73649633,123213798,119726616,155637441,174072210],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,2819889,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5444863,3178814,3276453,2477159,2186703]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,117439392,127240336,127240336,149367373,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,77300700,123213798,119726616,156345597,174072210],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3340494,3066073,3066073,2581576,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5180701,3178814,3276453,2465366,2186703]⟩,
⟨51784,104388589030,12594097761,0,0,0,0,[117638579,117638579,117638579,117638579,117638579,117638579,117638579,108577229,117638579,117638579,143608567,107242667,201442306,201442306,201442306,201442306,107242667,107242667,107242667,107242667,75462352,123887122,122208025,155989033,174072210],[3334917,3334917,3334917,3334917,3334917,3334917,3334917,3633292,3334917,3334917,2695187,3679696,1856121,1856121,1856121,1856121,3679696,3679696,3679696,3679696,5307869,3159961,3206975,2471304,2186703]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299,115173299,115173299,115173299,115173299,115173299,115173299,106519812,127240337,127240337,149367373,99674511,187224499,187224499,187224499,187224499,99674511,99673475,99673475,99673475,81757553,123213798,119726616,157210043,174072210],[3403943,3403943,3403943,3403943,3403943,3403943,3403943,3704830,3066073,3066073,2581576,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,4885526,3178814,3276453,2450970,2186703]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,111522264,120829392,120829392,145522308,99674511,187224499,187224499,187224499,187224499,99674511,99673475,99673475,99673475,76073263,123213798,119726616,156107525,174072210],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3530892,3245576,3245576,2653161,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5265609,3178814,3276453,2469331,2186703]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876,134333876,134333876,134333876,134333876,134333876,134333876,123986537,134333876,134333876,153621836,103449891,194318038,194318038,194318038,194318038,103449891,103449891,103449891,103449891,78658826,124487881,120964639,156609018,174072210],[2898863,2898863,2898863,2898863,2898863,2898863,2898863,3157178,2898863,2898863,2510726,3815226,1942170,1942170,1942170,1942170,3815226,3815226,3815226,3815226,5086753,3143140,3241789,2460979,2186703]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519585,130519585,130519585,130519585,130519585,130519585,120466049,130519585,130519585,151334154,101419261,190503747,190503747,190503747,190503747,101419261,101419261,101419261,101419261,77928543,123802790,120298937,156467373,174072210],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3255749,2982626,2982626,2548823,3901069,1988239,1988239,1988239,1988239,3901069,3901069,3901069,3901069,5137270,3162323,3260428,2463338,2186703]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,157763386,119417795,228848452,228848452,228848452,228848452,119417795,119417795,119417795,119417795,79980907,129289351,126991173,156865447,174072210],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,2441755,3285100,1624733,1624733,1624733,1624733,3285100,3285100,3285100,3285100,4995298,3009642,3073050,2456709,2186703]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793,113414793,113414793,113414793,113414793,113414793,113414793,103936882,113414793,113414793,141075285,99674511,187224499,187224499,187224499,187224499,99674511,99673475,99673475,99673475,74653668,123213798,119726616,155832182,174072210],[3465088,3465088,3465088,3465088,3465088,3465088,3465088,3794640,3465088,3465088,2750819,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5364936,3178814,3276453,2473916,2186703]⟩]
private theorem success : checkAll pk2_29_21_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_21_0_0 lg mn ≤ 110190693285521326 := by decide +kernel
theorem cert : Cert pk2_29_21_0_0 ![5000000000000,1490000000000,0,0] 110190693285521326 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_21_0_0 110190693285521326 ≤ 112604844866019110 := by decide +kernel
end pk2_29_21_0_0_v

namespace pk2_29_21_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166063514816,0,0,511477456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,192358046],
![112552665264,15415056272,0,0],
![0,0,0,0],
![0,0,0,0],
![1606546206032,99898358659,7828769218,0],
![3019823605,53747789,0,538894655],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,1468485,0,0],
![0,0,0,0],
![0,0,0,0],
![1978491067401,221624716841,76661512809,1542990163],
![4480587730519,165483624633,0,0],
![42336613645762,0,0,0],
![0,691363502527,27230848262,0],
![21289499133214,202955922353,27860293370,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036500124063,93930174174,17083982241,526508813]
  | some i => match i.val with
    | 1 => ![440665989387,128890493608,17114002705,407818012]
    | 3 => ![440665989387,128890493608,17114002705,407818012]
    | 4 => ![440665989387,128890493608,17114002705,407818012]
    | 5 => ![973291537290,93930174174,17083982241,561267301]
    | 7 => ![1042947769544,95669684568,18509208911,522963210]
    | 9 => ![918162131501,95259754943,17108235391,598050304]
    | 10 => ![1065310007171,99463637110,18897688372,510666278]
    | 12 => ![849986933057,97566692577,20539471639,648346902]
    | 13 => ![1235315277912,93930174174,17083982241,504218506]
    | 15 => ![995932984099,93930174174,17083982241,548816676]
    | 16 => ![966806796404,93941216364,17083982241,565528213]
    | 17 => ![1077041098518,93930174174,17108765073,504218506]
    | 18 => ![1025553111141,93930174174,21052583038,532528461]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,113415033,85852779,168250965,168250965,168250965,168250965,85852779,85848646,85848646,85848646,67002778,123213798,119726616,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,3465079,4641959,2267103,2267103,2267103,2267103,4641959,4642205,4642205,4642205,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,128831732481,17105228294,135946601,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,113415033,85852779,168250965,168250965,168250965,168250965,85852779,85848646,85848646,85848646,67002779,123213798,119726616,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,3465079,4641959,2267103,2267103,2267103,2267103,4641959,4642205,4642205,4642205,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,128831732481,17105228294,135946601,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,113415033,85852779,168250965,168250965,168250965,168250965,85852779,85848646,85848646,85848646,67002779,123213798,119726616,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,3465079,4641959,2267103,2267103,2267103,2267103,4641959,4642205,4642205,4642205,6005881,3178814,3276453,2498629,2186703]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,115377671,115377671,131289819,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,72708836,123213798,119726616,155454965,174072210],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3398221,3398221,2965711,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5519757,3178814,3276453,2480198,2186703]⟩,
⟨49888,95625867753,13980298324,0,0,0,0,[111447301,111447301,111447301,111447301,111447301,111447301,111447301,86710217,123474458,123474458,134686486,94698049,177878768,177878768,177878768,177878768,94698049,94698049,94698049,94698049,73793133,124943064,121406940,155665274,174072210],[3533498,3533498,3533498,3533498,3533498,3533498,3533498,4590962,3171516,3171516,2891119,4185199,2140726,2140726,2140726,2140726,4185199,4185199,4185199,4185199,5433440,3130396,3229405,2476696,2186703]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947,98112946,98112947,98112947,98112947,98112947,98112947,77346136,110140104,110140104,128601524,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,71850668,123213798,119726616,155288516,174072210],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,3027961,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5588072,3178814,3276453,2482970,2186703]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,135776939,95997898,180320376,180320376,180320376,180320376,95997898,95997898,95997898,95997898,74141231,125381605,121833069,155732791,174072210],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,2867172,4130249,2111236,2111236,2111236,2111236,4130249,4130249,4130249,4130249,5405729,3118117,3217474,2475571,2186703]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,125277070,94827526,191590608,191590608,191590608,191590608,94827526,94827526,94827526,94827526,70789423,126625636,123800044,155082678,174072210],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,3121044,4179725,1975112,1975112,1975112,1975112,4179725,4179725,4179725,4179725,5672554,3083284,3162399,2486398,2186703]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465,115090465,115090465,115090465,115090465,115090465,115090465,101145736,115377671,115377671,144066968,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,76787606,123213798,119726616,156246078,174072210],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,3912632,3398221,3398221,2685121,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5216195,3178814,3276453,2467023,2186703]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423392,83182166,115377671,115377671,132393890,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,73061282,123213798,119726616,155523325,174072210],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3398221,3398221,2941465,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5491700,3178814,3276453,2479060,2186703]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016,103311016,103311016,103311016,103311016,103311016,103311016,80996492,115338173,115338173,130973597,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,72607890,123213798,119726616,155435386,174072210],[3821097,3821097,3821097,3821097,3821097,3821097,3821097,4930791,3399327,3399327,2972655,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5527793,3178814,3276453,2480524,2186703]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,115377671,115377671,136348997,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,74323846,123213798,119726616,155768210,174072210],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3398221,3398221,2854610,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5391192,3178814,3276453,2474982,2186703]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549,109588549,109588549,109588549,109588549,109588549,109588549,85404904,121615707,121615707,133838269,101307860,195056021,195056021,195056021,195056021,101307860,101307860,101307860,101307860,73522362,123213798,124404856,155612755,174072210],[3598128,3598128,3598128,3598128,3598128,3598128,3598128,4668597,3223560,3223560,2909746,3905778,1933256,1933256,1933256,1933256,3905778,3905778,3905778,3905778,5454995,3178814,3145465,2477570,2186703]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329,110758329,110758329,110758329,110758329,110758329,110758329,86226384,115377671,115377671,134372083,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,73692768,123213798,119726616,155645807,174072210],[3557454,3557454,3557454,3557454,3557454,3557454,3557454,4619739,3398221,3398221,2898023,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5441430,3178814,3276453,2477020,2186703]⟩]
private theorem success : checkAll pk2_29_21_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_21_5_0 lg mn ≤ 103547368186609033 := by decide +kernel
theorem cert : Cert pk2_29_21_5_0 ![5000000000000,1490000000000,0,0] 103547368186609033 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_21_5_0 103547368186609033 ≤ 105933175192281661 := by decide +kernel
end pk2_29_21_5_0_v

namespace pk2_29_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231652,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722485820255,20763082131,7445809975,26767138],
![1362629357,52512335327,0,637597861],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2220179208898,274728074894,0,373168817],
![4094530840597,125988780830,67900215982,1321865884],
![42889165728390,0,0,166534336],
![0,902115226520,35200092235,0],
![21291156327465,0,26279831091,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935941047731,114563855757,19839456617,459118500]
  | some i => match i.val with
    | 1 => ![440665989386,117557947462,19869477084,406539280]
    | 3 => ![440665989386,117557947462,19869477084,406539280]
    | 4 => ![440665989386,117557947462,19869477084,406539280]
    | 5 => ![1874323920173,114563855757,19839456617,459118500]
    | 7 => ![1890443861895,114563855757,19839456617,459118500]
    | 9 => ![1726910828406,114563855757,21035897734,497423553]
    | 10 => ![2051107051762,116232945096,20525335658,430136473]
    | 12 => ![1962181064238,116362080566,23449912720,434640146]
    | 13 => ![2458730266007,114563855757,19839456617,459118500]
    | 15 => ![1968840368283,115040665483,19839456617,459118500]
    | 16 => ![2275906593023,120029937545,22774519309,371122385]
    | 17 => ![2125075293903,117304959858,21265519028,398863232]
    | 18 => ![2449103305208,123458822223,28583005127,342272691]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463910,112196064,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463910,112196064,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463910,112196064,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,114511539438,11967905564,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126628991,98102844,175499734,175499734,175499734,175499734,98102844,98102844,98102844,98102844,74983205,115463910,112196064,156398788,174072210],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3083191,4041266,2169461,2169461,2169461,2169461,4041266,4041266,4041266,4041266,5341014,3395806,3507463,2464480,2186703]⟩,
⟨49888,114511539438,9888752721,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127415056,98102844,176589170,176589170,176589170,176589170,98102844,98102844,98102844,98102844,75234135,115463910,112196064,156447458,174072210],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3061181,4041266,2156302,2156302,2156302,2156302,4041266,4041266,4041266,4041266,5323656,3395806,3507463,2463670,2186703]⟩,
⟨53272,114511539438,13031783651,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,119440646,98102844,165537144,165537144,165537144,165537144,98102845,98102845,98102845,98102845,72688514,115463910,113606328,155953712,174072210],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3284460,4041266,2312297,2312297,2312297,2312297,4041266,4041266,4041266,4041266,5521374,3395806,3458428,2471892,2186703]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619601,138619601,138619601,135249522,100568926,187447242,187447242,187447242,187447242,100568926,100568926,100568926,100568926,77735084,116295914,113004520,156932539,174072210],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2878755,3937015,2025156,2025156,2025156,2025156,3937015,3937015,3937015,3937015,5150653,3372511,3479353,2455592,2186703]⟩,
⟨51784,116308955319,9934410107,0,0,0,0,[132609714,132609714,132609714,132609714,132609714,132609714,132609714,132609714,132609714,132609714,130913186,111085450,181437355,181437355,181437355,181437355,111085450,111085450,111085450,111085450,76350822,117251545,116452154,156664049,174072210],[2936726,2936726,2936726,2936726,2936726,2936726,2936726,2936726,2936726,2936726,2973982,3546080,2097745,2097745,2097745,2097745,3546080,3546080,3546080,3546080,5246409,3345754,3368136,2460063,2186703]⟩,
⟨46746,114511539438,7843897342,0,0,0,0,[130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,155126578,98102844,184274262,184274262,184274262,184274262,98102844,98102844,98102844,98102844,84080313,115463910,112196064,158163252,174072210],[2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2485667,4041266,2063480,2063480,2063480,2063480,4041266,4041266,4041266,4041266,4747378,3395806,3507463,2435096,2186703]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059793,131237933,98102844,181887434,181887434,181887434,181887434,98102844,98102844,98102844,98102844,76454489,115463910,112196064,156684156,174072210],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2966850,4041266,2092309,2092309,2092309,2092309,4041266,4041266,4041266,4041266,5239238,3395806,3507463,2459728,2186703]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,146211478,108657059,202639816,202639816,202639816,202639816,108657059,108657059,108657059,108657059,81234401,119024677,115656054,157611262,174072210],[2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2638026,3630517,1841658,1841658,1841658,1841658,3630517,3630517,3630517,3630517,4916641,3296107,3390427,2444289,2186703]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,138856464,103230260,192446234,192446234,192446234,192446234,103230260,103230260,103230260,103230260,78886505,117193791,113876986,157155867,174072210],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2799545,3824511,1964778,1964778,1964778,1964778,3824511,3824511,3824511,3824511,5071003,3347371,3449017,2451872,2186703]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,154657125,129541505,214344946,214344946,214344946,214344946,129541505,129541505,129541505,129541505,83930453,124306490,122502606,158134185,174072210],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2493485,3004105,1744171,1744171,1744171,1744171,3004105,3004105,3004105,3004105,4756291,3148219,3198727,2435580,2186703]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,129633641,98102844,179663987,179663987,179663987,179663987,98102844,98102844,98102844,98102844,75942360,115463910,112196064,156584825,174072210],[2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,3002081,4041266,2119164,2119164,2119164,2119164,4041266,4041266,4041266,4041266,5274665,3395806,3507463,2461382,2186703]⟩]
private theorem success : checkAll pk2_29_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_0_0 lg mn ≤ 115228845470113192 := by decide +kernel
theorem cert : Cert pk2_29_24_0_0 ![5000000000000,1490000000000,0,0] 115228845470113192 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_0_0 115228845470113192 ≤ 117718574529619278 := by decide +kernel
end pk2_29_24_0_0_v

namespace pk2_29_24_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231652,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722485820255,73275417455,0,26767138],
![1362618310,0,7445809975,637597861],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2220179208898,400716855722,67900215982,1695034700],
![4094530840597,0,0,0],
![0,0,0,166534336],
![40800751580979,715622896898,30002082033,0],
![20481421194876,189128805138,25207806768,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935941063716,114563855757,19839456642,459118500]
  | some i => match i.val with
    | 1 => ![440666000433,116680954273,19869477084,406539132]
    | 3 => ![440666000433,116680954273,19869477084,406539280]
    | 4 => ![440666000433,116680954273,19869477084,406539280]
    | 5 => ![1874323936158,114563855757,19839456642,459118500]
    | 7 => ![1890443877880,114563855757,19839456642,459118500]
    | 9 => ![1726910839453,114563855757,21749024581,497422904]
    | 10 => ![2051107067746,116232945096,20525335683,430136473]
    | 12 => ![1962181075285,116362080566,23449896579,434640146]
    | 13 => ![2458730281991,114563855757,19839456642,459118500]
    | 15 => ![1968840384268,115040665483,19839456642,459118500]
    | 16 => ![2275906604070,120029937545,22774519309,371122385]
    | 17 => ![2125075309887,117304959858,21265519053,398863232]
    | 18 => ![2449103316255,123458822223,28582988986,342272691]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411047,115463910,112196064,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2603635,2286179]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463910,112196064,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2603635,2286179]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463910,112196064,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2603635,2286179]⟩,
⟨53888,114511539438,11967905564,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126628991,98102844,175499734,175499734,175499734,175499734,98102844,98102844,98102844,98102844,74983205,115463910,112196064,150093361,167105505],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3083191,4041266,2169461,2169461,2169461,2169461,4041266,4041266,4041266,4041266,5341014,3395806,3507463,2569486,2286179]⟩,
⟨49888,114511539438,9888752721,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127415056,98102844,176589170,176589170,176589170,176589170,98102844,98102844,98102844,98102844,75234135,115463910,112196064,150142031,167105505],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3061181,4041266,2156302,2156302,2156302,2156302,4041266,4041266,4041266,4041266,5323656,3395806,3507463,2568676,2286179]⟩,
⟨53272,114511539438,13031783651,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,119440646,98102844,165537144,165537144,165537144,165537144,98102845,98102845,98102845,98102845,72688514,115463911,114447311,149648285,167105505],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3284460,4041266,2312297,2312297,2312297,2312297,4041266,4041266,4041266,4041266,5521374,3395806,3429186,2576898,2286179]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619601,138619601,138619601,138619601,138619601,138619601,135249522,100568926,187447242,187447242,187447242,187447242,100568926,100568926,100568926,100568926,77735084,116295914,113004520,150627112,167105505],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2878755,3937015,2025156,2025156,2025156,2025156,3937015,3937015,3937015,3937015,5150653,3372511,3479353,2560598,2286179]⟩,
⟨51784,116308955319,9934410107,0,0,0,0,[132609714,132609714,132609714,132609714,132609714,132609714,132609714,132609714,132609714,132609714,130913186,111085450,181437355,181437355,181437355,181437355,111085450,111085450,111085450,111085450,76350822,117251545,116452154,150358622,167105505],[2936726,2936726,2936726,2936726,2936726,2936726,2936726,2936726,2936726,2936726,2973982,3546080,2097745,2097745,2097745,2097745,3546080,3546080,3546080,3546080,5246409,3345754,3368136,2565069,2286179]⟩,
⟨46746,114511539438,7843897342,0,0,0,0,[130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,133987366,98102844,184274262,184274262,184274262,184274262,98102844,98102844,98102844,98102844,84080313,115463910,112196064,151857825,167105505],[2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2906472,4041266,2063480,2063480,2063480,2063480,4041266,4041266,4041266,4041266,4747378,3395806,3507463,2540102,2286179]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792,133059792,133059792,133059792,133059793,133059793,133059793,133059793,133059793,133059793,131237933,98102844,181887434,181887434,181887434,181887434,98102844,98102844,98102844,98102844,76454489,115463910,112196064,150378729,167105505],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2966850,4041266,2092309,2092309,2092309,2092309,4041266,4041266,4041266,4041266,5239238,3395806,3507463,2564734,2286179]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,146211478,108657059,202639816,202639816,202639816,202639816,108657059,108657059,108657059,108657059,81234401,119024677,115656054,151305835,167105505],[2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2638026,3630517,1841658,1841658,1841658,1841658,3630517,3630517,3630517,3630517,4916641,3296107,3390427,2549295,2286179]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618593,143618593,143618593,143618593,143618593,138856464,103230260,192446234,192446234,192446234,192446234,103230260,103230260,103230260,103230260,78886505,117193791,113876986,150850440,167105505],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2799545,3824511,1964778,1964778,1964778,1964778,3824511,3824511,3824511,3824511,5071003,3347371,3449017,2556878,2286179]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,154657125,129541505,214344946,214344946,214344946,202924354,129541505,129541505,129541505,129541505,83930453,124306490,122502606,151828758,167105505],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2493485,3004105,1744171,1744171,1744171,1838221,3004105,3004105,3004105,3004105,4756291,3148219,3198727,2540586,2286179]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,129633641,98102844,179663987,179663987,179663987,179663987,98102844,98102844,98102844,98102844,75942360,115463910,112196064,150279398,167105505],[2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,3002081,4041266,2119164,2119164,2119164,2119164,4041266,4041266,4041266,4041266,5274665,3395806,3507463,2566388,2286179]⟩]
private theorem success : checkAll pk2_29_24_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_16_0 lg mn ≤ 113011761018802317 := by decide +kernel
theorem cert : Cert pk2_29_24_16_0 ![5000000000000,1490000000000,0,0] 113011761018802317 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_16_0 113011761018802317 ≤ 115524204786927153 := by decide +kernel
end pk2_29_24_16_0_v

namespace pk2_29_24_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231652,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148180555613,49862633414,0,738248167],
![0,0,5697303577,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,322880594614,0,2146127705],
![3492077870854,95082470020,59669132986,0],
![41663864952020,0,0,0],
![0,908281801652,61435337955,0],
![20482783813185,2636475513,3754140239,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935941063717,114563855757,19839456643,465716395]
  | some i => match i.val with
    | 1 => ![440666000434,116680954273,19869477084,406539280]
    | 3 => ![440666000434,116680954273,19869477084,406539280]
    | 4 => ![440666000434,116680954273,19869477084,406539280]
    | 5 => ![1874323936159,114563855757,19839456643,465716395]
    | 7 => ![1890443877881,114563855757,19839456643,465716395]
    | 9 => ![1726910839454,114563855757,21749024357,497422904]
    | 10 => ![2051107067747,116232945096,20525335684,431088706]
    | 12 => ![1934487417351,117518586235,23784831941,440723018]
    | 13 => ![2458730281992,114563855757,19839456643,465716395]
    | 15 => ![1968840384269,115040665483,19839456643,465716395]
    | 16 => ![2275906604071,120029937545,22774519309,371122385]
    | 17 => ![2125075309888,117304959858,21265519054,398863241]
    | 18 => ![2449103316256,123458822223,28583008231,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329713,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,103358206,100432974,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329712,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,103358206,100432974,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329713,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,103358206,100432974,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,114511539438,11967905564,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,98623971,91816082,136686555,136686555,136686555,136686555,91816083,91816083,91816083,91816083,70925659,103358207,100432974,150093361,167105505],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,4019236,4330763,2847197,2847197,2847197,2847197,4330763,4330763,4330763,4330763,5661709,3819102,3942763,2569486,2286179]⟩,
⟨49888,114511539438,9888752721,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,99410035,91816082,137775991,137775991,137775991,137775991,91816082,91816083,91816083,91816083,71176589,103358207,100432974,150142031,167105505],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3986006,4330763,2823272,2823272,2823272,2823272,4330763,4330763,4330763,4330763,5641733,3819102,3942763,2568676,2286179]⟩,
⟨53272,114511539438,13031783651,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,91435625,91816082,126723965,126723965,126723965,126723965,91816082,91816082,91816082,91816082,68630968,103949432,102684221,149648285,167105505],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,4349980,4330763,3080531,3080531,3080531,3080531,4330763,4330763,4330763,4330763,5858091,3794203,3847594,2576898,2286179]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619601,138619601,138619601,138619601,138619601,138619601,107244501,94282164,148634063,148634063,148634063,148634063,94282164,94282164,94282164,94282164,73677538,104190210,101241430,150627112,167105505],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,3679632,4206205,2593788,2593788,2593788,2593788,4206205,4206205,4206205,4206205,5442642,3785831,3908586,2560598,2286179]⟩,
⟨51784,117464940737,9676485135,0,0,0,0,[130738119,130738119,130738119,130738119,130738119,130738119,130738119,130738119,130738119,130738119,101557746,103936882,140752582,140752582,140752582,140752582,103936882,103936882,103936882,103936882,71862190,108144529,105083834,150275009,167105505],[2977827,2977827,2977827,2977827,2977827,2977827,2977827,2977827,2977827,2977827,3895214,3794640,2757906,2757906,2757906,2757906,3794640,3794640,3794640,3794640,5587155,3648337,3754759,2566461,2286179]⟩,
⟨46746,114511539438,7843897342,0,0,0,0,[130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,127121557,91816082,172465344,172465344,172465344,172465344,91816082,91816082,91816082,91816082,80022767,103358207,100432974,151857825,167105505],[2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,3069399,4330763,2206111,2206111,2206111,2206111,4330763,4330763,4330763,4330763,4992402,3819102,3942763,2540102,2286179]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059793,133059793,133059793,133059793,133059793,103232912,91816082,143074255,143074255,143074255,143074255,91816082,91816082,91816082,91816082,72396943,103358207,100432974,150378729,167105505],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,3824399,4330763,2706921,2706921,2706921,2706921,4330763,4330763,4330763,4330763,5544585,3819102,3942763,2564734,2286179]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,118206457,102370297,163826637,163826637,163826637,163826637,102370297,102370297,102370297,102370297,77176855,106918973,103892964,151305835,167105505],[2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,3319017,3860865,2340782,2340782,2340782,2340782,3860865,3860865,3860865,3860865,5189268,3690951,3796496,2549295,2286179]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618593,143618593,143618593,143618593,143618593,143618593,110851443,96943498,153633055,153633055,153633055,153633055,96943498,96943498,96943498,96943498,74828959,105088087,102113896,150850440,167105505],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,3554217,4090275,2510539,2510539,2510539,2510539,4090275,4090275,4090275,4090275,5351684,3754612,3871704,2556878,2286179]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,126652104,117876509,175531767,175531767,175531767,175531767,117876509,117876509,117876509,117876509,79872907,113964939,110739516,151828758,167105505],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,3082543,3328255,2169074,2169074,2169074,2169074,3328255,3328255,3328255,3328255,5002769,3445959,3558108,2540586,2286179]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,101628620,91816082,140850808,140850808,140850808,140850808,91816082,91816082,91816082,91816082,71884814,103358207,100432974,150279398,167105505],[2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,3892218,4330763,2755748,2755748,2755748,2755748,4330763,4330763,4330763,4330763,5585354,3819102,3942763,2566388,2286179]⟩]
private theorem success : checkAll pk2_29_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_24_0 lg mn ≤ 110672485049927010 := by decide +kernel
theorem cert : Cert pk2_29_24_24_0 ![5000000000000,1490000000000,0,0] 110672485049927010 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_24_0 110672485049927010 ≤ 113180546180099087 := by decide +kernel
end pk2_29_24_24_0_v

namespace pk2_29_24_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231652,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148180555613,44538507807,5697303577,177252895],
![0,5324125609,0,560995274],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,322880594614,61215720645,392893846],
![3492077870855,95075901368,0,1687882772],
![0,0,0,0],
![43752279099431,908288370303,43633093969,0],
![21292518956821,0,26279831092,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935941047731,114563855757,19839456617,465716395]
  | some i => match i.val with
    | 1 => ![440665989386,116693484335,19869477084,406635238]
    | 3 => ![440665989386,116693484335,19869477084,406635238]
    | 4 => ![440665989386,116693484335,19869477084,406635238]
    | 5 => ![1874323920173,114563855757,19839456617,465716395]
    | 7 => ![1890443861895,114563855757,19839456617,465716395]
    | 9 => ![1726910828406,114563855757,21749040696,497423647]
    | 10 => ![2051107051762,116232945096,20525335658,431088706]
    | 12 => ![1934487406303,117518586235,23784828315,440723018]
    | 13 => ![2458730266007,114563855757,19839456617,465716395]
    | 15 => ![1968840368283,115040665483,19839456617,465716395]
    | 16 => ![2275906593023,120029937545,22774519772,371122385]
    | 17 => ![2125075293903,117304959858,21265519028,398862642]
    | 18 => ![2449103305208,123458822223,28583008693,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329713,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,103358207,102255960,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3865698,2498629,2186703]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772199,80772199,80772198,80772199,80772199,80772199,80772199,80772199,80772199,80772199,65505645,79329712,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,103358206,102255960,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3865698,2498629,2186703]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329713,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,103358206,102255960,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3865698,2498629,2186703]⟩,
⟨53888,114511539438,11967905564,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,98623971,91816082,136686555,136686555,136686555,136686555,91816082,91816082,91816082,91816082,70925659,103936882,102255960,156398788,174072210],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,4019236,4330763,2847197,2847197,2847197,2847197,4330763,4330763,4330763,4330763,5661709,3794640,3865698,2464480,2186703]⟩,
⟨49888,114511539438,9888752721,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,99410035,91816082,137775991,137775991,137775991,137775991,91816082,91816082,91816082,91816082,71176589,103936882,102255960,156447458,174072210],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3986006,4330763,2823272,2823272,2823272,2823272,4330763,4330763,4330763,4330763,5641733,3794640,3865698,2463670,2186703]⟩,
⟨53272,114511539438,13031783651,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,91435625,91816082,126723965,126723965,126723965,126723965,91816083,91816083,91816083,91816083,68630968,103936882,104507207,155953712,174072210],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,4349980,4330763,3080531,3080531,3080531,3080531,4330763,4330763,4330763,4330763,5858091,3794640,3774809,2471892,2186703]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619601,138619601,138619601,138619601,138619601,138619601,107244501,94282164,148634063,148634063,148634063,148634063,94282164,94282164,94282164,94282164,73677538,106066292,103064416,156932539,174072210],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,3679632,4206205,2593788,2593788,2593788,2593788,4206205,4206205,4206205,4206205,5442642,3720599,3831522,2455592,2186703]⟩,
⟨51784,117464940737,9676485135,0,0,0,0,[130738119,130738119,130738119,130738119,130738119,130738119,130738119,130738119,130738119,130738119,101557746,103936882,140752582,140752582,140752582,140752582,103936882,103936882,103936882,103936882,71862190,109582461,106906820,156580436,174072210],[2977827,2977827,2977827,2977827,2977827,2977827,2977827,2977827,2977827,2977827,3895214,3794640,2757906,2757906,2757906,2757906,3794640,3794640,3794640,3794640,5587155,3598340,3691373,2461455,2186703]⟩,
⟨46746,114511539438,7843897342,0,0,0,0,[130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,127121557,91816082,172465344,172465344,172465344,172465344,91816082,91816082,91816082,91816082,80022767,103936882,102255960,158163252,174072210],[2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,3069399,4330763,2206111,2206111,2206111,2206111,4330763,4330763,4330763,4330763,4992402,3794640,3865698,2435096,2186703]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059792,133059793,133059793,133059793,133059793,103232912,91816082,143074255,143074255,143074255,143074255,91816082,91816082,91816082,91816082,72396943,104847918,102255960,156684156,174072210],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,3824399,4330763,2706921,2706921,2706921,2706921,4330763,4330763,4330763,4330763,5544585,3762962,3865698,2459728,2186703]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,118206457,102370297,163826637,163826637,163826637,163826637,102370297,102370297,102370297,102370297,77176855,108795056,105715950,157611262,174072210],[2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,3319017,3860865,2340782,2340782,2340782,2340782,3860865,3860865,3860865,3860865,5189268,3625718,3732780,2444289,2186703]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618593,143618593,143618592,143618592,143618593,143618593,143618592,143618593,143618593,143618593,110851443,96943498,153633055,153633055,153633055,153633055,96943498,96943498,96943498,96943498,74828959,106964169,103936882,157155867,174072210],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,3554217,4090275,2510539,2510539,2510539,2510539,4090275,4090275,4090275,4090275,5351684,3689379,3794640,2451872,2186703]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,126652104,117876509,175531767,175531767,175531767,175531767,117876509,117876509,117876509,117876509,79872907,115841022,112562502,158134185,174072210],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,3082543,3328255,2169074,2169074,2169074,2169074,3328255,3328255,3328255,3328255,5002769,3385248,3494722,2435580,2186703]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,101628620,91816082,140850808,140850808,140850808,140850808,91816082,91816082,91816082,91816082,71884814,103936882,102255960,156584825,174072210],[2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,3892218,4330763,2755748,2755748,2755748,2755748,4330763,4330763,4330763,4330763,5585354,3794640,3865698,2461382,2186703]⟩]
private theorem success : checkAll pk2_29_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_8_0 lg mn ≤ 112822765815170808 := by decide +kernel
theorem cert : Cert pk2_29_24_8_0 ![5000000000000,1490000000000,0,0] 112822765815170808 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_8_0 112822765815170808 ≤ 115308363987345912 := by decide +kernel
end pk2_29_24_8_0_v

namespace pk2_29_25_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231651,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722485820255,74464949041,3130011362,26767138],
![1362629357,0,4315798615,637597861],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2220179208898,273538543310,67900215982,373168817],
![4094530840597,127178312415,0,1321865884],
![42889165728390,0,0,166534336],
![0,902115226520,35200092235,0],
![21291156327465,0,26279831090,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1813259249216,113374324173,19839456616,473240222]
  | some i => match i.val with
    | 1 => ![440665989387,117557947462,19869477084,406539280]
    | 3 => ![440665989387,117557947462,19869477084,406539280]
    | 4 => ![440665989387,117557947462,19869477084,406539280]
    | 5 => ![1874323920173,113890715493,19839456616,459118500]
    | 7 => ![1890443861895,114027033570,19839456616,459118500]
    | 9 => ![1726910828406,113374324173,21035897733,497423553]
    | 10 => ![2051107051762,116232945096,20525335657,430136473]
    | 12 => ![1987386802988,115309453772,23145079863,429103491]
    | 13 => ![2458730266007,113800754707,19839456616,459118500]
    | 15 => ![1968840368283,115040665483,19839456616,459118500]
    | 16 => ![2275906593023,120029937545,22774519308,371122385]
    | 17 => ![2125075293903,117304959858,21265519027,398863232]
    | 18 => ![2449103305208,123458822223,28583005126,342272691]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463910,112196064,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772199,80772199,80772199,80772199,80772199,80772198,80772199,80772199,80772199,80772199,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463910,112196064,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772199,80772199,80772198,80772199,80772199,80772199,80772199,80772199,80772199,80772199,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463910,112196064,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672093,126672092,126672092,126672093,126628991,98102844,175499734,175499734,175499734,175499734,98102844,98102844,98102844,98102844,74983205,115463910,112196064,156398788,174072210],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3083191,4041266,2169461,2169461,2169461,2169461,4041266,4041266,4041266,4041266,5341014,3395806,3507463,2464480,2186703]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761529,127761528,127761528,127761529,127415056,98102844,176589170,176589170,176589170,176589170,98102844,98102844,98102844,98102844,75234135,115463910,112196064,156447458,174072210],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3061181,4041266,2156302,2156302,2156302,2156302,4041266,4041266,4041266,4041266,5323656,3395806,3507463,2463670,2186703]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,119440646,98102845,165537144,165537144,165537144,165537144,98102845,98102845,98102845,98102845,72688514,115463911,113606328,155953712,174072210],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3284460,4041266,2312297,2312297,2312297,2312297,4041266,4041266,4041266,4041266,5521374,3395806,3458428,2471892,2186703]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619600,138619601,138619600,138619600,138619600,138619601,135249522,100568926,187447242,187447242,187447242,187447242,100568926,100568926,100568926,100568926,77735084,116295914,113004520,156932539,174072210],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2878755,3937015,2025156,2025156,2025156,2025156,3937015,3937015,3937015,3937015,5150653,3372511,3479353,2455592,2186703]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,132142308,109989421,183140840,183140840,183140840,183140840,109989421,109989421,109989421,109989421,76743187,117387643,116092843,156740152,174072210],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2946990,3584190,2077170,2077170,2077170,2077170,3584190,3584190,3584190,3584190,5219267,3341943,3378197,2458796,2186703]⟩,
⟨46746,113748781668,8008340471,0,0,0,0,[125953138,125953138,125953138,125953138,125953138,125953138,125953138,125953138,125953138,125953138,155126578,98102844,184274262,184274262,184274262,184274262,98102844,98102844,98102844,98102844,84080313,115463910,112196064,158163252,174072210],[3102114,3102114,3102114,3102114,3102114,3102114,3102114,3102114,3102114,3102114,2485667,4041266,2063480,2063480,2063480,2063480,4041266,4041266,4041266,4041266,4747378,3395806,3507463,2435096,2186703]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059793,131237933,98102844,181887434,181887434,181887434,181887434,98102844,98102844,98102844,98102844,76454489,115463910,112196064,156684156,174072210],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2966850,4041266,2092309,2092309,2092309,2092309,4041266,4041266,4041266,4041266,5239238,3395806,3507463,2459728,2186703]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,146211478,108657059,202639816,202639816,202639816,202639816,108657059,108657059,108657059,108657059,81234401,119024677,115656054,157611262,174072210],[2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2638026,3630517,1841658,1841658,1841658,1841658,3630517,3630517,3630517,3630517,4916641,3296107,3390427,2444289,2186703]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,138856464,103230260,170456466,192446234,192446234,192446234,103230260,103230260,103230260,103230260,78886505,117193791,113876986,157155867,174072210],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2799545,3824511,2230374,1964778,1964778,1964778,3824511,3824511,3824511,3824511,5071003,3347371,3449017,2451872,2186703]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,154657125,129541505,214344946,214344946,214344946,202924354,129541505,129541505,129541505,129541505,83930453,125489016,122502606,158134185,174072210],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2493485,3004105,1744171,1744171,1744171,1838221,3004105,3004105,3004105,3004105,4756291,3115109,3198727,2435580,2186703]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,123651271,98102844,171372803,171372803,171372803,171372803,98102844,98102844,98102844,98102844,74032646,115463910,112196064,156214419,174072210],[3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3166565,4041266,2219306,2219306,2219306,2219306,4041266,4041266,4041266,4041266,5414373,3395806,3507463,2467551,2186703]⟩]
private theorem success : checkAll pk2_29_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_0_0 lg mn ≤ 114325096291742724 := by decide +kernel
theorem cert : Cert pk2_29_25_0_0 ![5000000000000,1490000000000,0,0] 114325096291742724 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_0_0 114325096291742724 ≤ 116742995270729421 := by decide +kernel
end pk2_29_25_0_0_v

namespace pk2_29_25_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231651,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722485820255,74464949041,114140280,26767138],
![1362618309,0,7331669698,637597861],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2220179208898,273538543310,0,373168817],
![4094530840596,127178312415,67900215982,1488400219],
![40800751580979,0,0,0],
![0,902115226520,51455748561,0],
![20481421194877,2636475511,3754140237,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1813259265201,113374324173,19839456642,473240222]
  | some i => match i.val with
    | 1 => ![440666000435,117557947462,19869477084,406539280]
    | 3 => ![440666000435,117557947462,19869477084,406539280]
    | 4 => ![440666000435,117557947462,19869477084,406539280]
    | 5 => ![1874323936159,113890715493,19839456642,459118500]
    | 7 => ![1890443877881,114027033570,19839456642,459118500]
    | 9 => ![1726910839454,113374324173,21035897759,497423553]
    | 10 => ![2051107067747,116232945096,20525335683,430136473]
    | 12 => ![1987386814036,115309453772,23145063721,429103491]
    | 13 => ![2041032021368,113800754707,19839456642,459118500]
    | 15 => ![1968840384269,115040665483,19839456642,459118500]
    | 16 => ![2275906604071,120029937545,22774519308,371122385]
    | 17 => ![2125075309888,117304959858,21265519053,398862988]
    | 18 => ![2449103316256,123458822223,28582988985,342272691]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463910,112196064,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2603635,2286179]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463910,112196064,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2603635,2286179]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463910,112196064,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2603635,2286179]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672093,126672093,126672093,126672093,126672093,126628991,98102844,175499734,175499734,175499734,175499734,98102844,98102844,98102844,98102844,74983205,115463910,112196064,150093361,167105505],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3083191,4041266,2169461,2169461,2169461,2169461,4041266,4041266,4041266,4041266,5341014,3395806,3507463,2569486,2286179]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761529,127761528,127761528,127761529,127415056,98102844,176589170,176589170,176589170,176589170,98102844,98102844,98102844,98102844,75234135,115463910,112196064,150142031,167105505],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3061181,4041266,2156302,2156302,2156302,2156302,4041266,4041266,4041266,4041266,5323656,3395806,3507463,2568676,2286179]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,119440646,98102845,165537144,165537144,165537144,165537144,98102845,98102845,98102845,98102845,72688514,115463910,113606328,149648285,167105505],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3284460,4041266,2312297,2312297,2312297,2312297,4041266,4041266,4041266,4041266,5521374,3395806,3458428,2576898,2286179]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619601,138619600,138619600,138619601,138619601,138619601,135249522,100568926,187447242,187447242,187447242,187447242,100568926,100568926,100568926,100568926,77735084,116295914,113004520,150627112,167105505],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2878755,3937015,2025156,2025156,2025156,2025156,3937015,3937015,3937015,3937015,5150653,3372511,3479353,2560598,2286179]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,132142308,109989421,183140840,183140840,183140840,183140840,109989421,109989421,109989421,109989421,76743187,117387643,116092843,150434725,167105505],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2946990,3584190,2077170,2077170,2077170,2077170,3584190,3584190,3584190,3584190,5219267,3341943,3378197,2563801,2286179]⟩,
⟨46746,113748781668,8008340471,0,0,0,0,[125953138,125953138,125953138,125953138,125953138,125953138,125953138,125953138,125953138,125953138,134758237,98102844,184274262,184274262,184274262,184274262,98102844,98102844,98102844,98102844,77578254,115463910,112196064,150596693,167105505],[3102114,3102114,3102114,3102114,3102114,3102114,3102114,3102114,3102114,3102114,2889543,4041266,2063480,2063480,2063480,2063480,4041266,4041266,4041266,4041266,5161501,3395806,3507463,2561104,2286179]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793,133059792,133059793,133059793,133059793,133059792,133059792,133059792,133059792,133059793,131237933,98102844,181887434,181887434,181887434,181887434,98102844,98102844,98102844,98102844,76454489,115463910,112196064,150378729,167105505],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2966850,4041266,2092309,2092309,2092309,2092309,4041266,4041266,4041266,4041266,5239238,3395806,3507463,2564734,2286179]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,146211478,108657059,202639816,202639816,202639816,202639816,108657059,108657059,108657059,108657059,81234401,119024677,115656054,151305835,167105505],[2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2638026,3630517,1841658,1841658,1841658,1841658,3630517,3630517,3630517,3630517,4916641,3296107,3390427,2549295,2286179]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,138856464,103230260,192446234,192446234,192446234,192446234,103230260,103230260,103230260,103230260,78886505,117193791,113876986,150850440,167105505],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2799545,3824511,1964778,1964778,1964778,1964778,3824511,3824511,3824511,3824511,5071003,3347371,3449017,2556878,2286179]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,154657125,129541505,214344946,214344946,214344946,202924354,129541505,129541505,129541505,129541505,83930453,125489016,122502606,151828758,167105505],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2493485,3004105,1744171,1744171,1744171,1838221,3004105,3004105,3004105,3004105,4756291,3115109,3198727,2540586,2286179]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,123651271,98102844,171372803,171372803,171372803,171372803,98102844,98102844,98102844,98102844,74032646,115463910,112196064,149908992,167105505],[3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3166565,4041266,2219306,2219306,2219306,2219306,4041266,4041266,4041266,4041266,5414373,3395806,3507463,2572557,2286179]⟩]
private theorem success : checkAll pk2_29_25_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_16_0 lg mn ≤ 112225043003552361 := by decide +kernel
theorem cert : Cert pk2_29_25_16_0 ![5000000000000,1490000000000,0,0] 112225043003552361 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_16_0 112225043003552361 ≤ 114665656691155364 := by decide +kernel
end pk2_29_25_16_0_v

namespace pk2_29_25_1_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231651,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722485820255,20763082131,3130011362,26767138],
![1362629356,51766287562,4315798615,637597861],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2220179208898,400716855722,0,374544441],
![4094530840596,0,67900215982,1320490261],
![42889165728390,0,0,166534336],
![0,902115226520,57634298294,0],
![21291156327466,0,3845625030,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1677124072588,115309903521,19839456617,513199349]
  | some i => match i.val with
    | 1 => ![440665989388,116680954273,19869477084,406539280]
    | 3 => ![440665989388,116680954273,19869477084,406539280]
    | 4 => ![440665989388,116680954273,19869477084,406539132]
    | 5 => ![1874323920174,115309903521,19839456617,459118500]
    | 7 => ![1890443861896,115309903521,19839456617,459118500]
    | 9 => ![1726910828407,115309903521,21035897734,497422904]
    | 10 => ![2051107051763,116232945096,20525335658,430136473]
    | 12 => ![1939194513678,117322022759,23727905325,439689217]
    | 13 => ![2458730266008,115309903521,19839456617,459118500]
    | 15 => ![1968840368284,115309903521,19839456617,459118500]
    | 16 => ![2275906593024,120029937545,22774519308,371122385]
    | 17 => ![2125075293904,117304959858,21265519028,398863231]
    | 18 => ![2449103305209,123458822223,28583005126,342272691]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463911,112196064,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772199,80772198,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463910,112196064,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463910,112196064,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,115257251594,11802480993,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126628991,98102844,175499734,175499734,175499734,175499734,98102844,98102844,98102844,98102844,74983205,115463910,112196064,156398788,174072210],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3083191,4041266,2169461,2169461,2169461,2169461,4041266,4041266,4041266,4041266,5341014,3395806,3507463,2464480,2186703]⟩,
⟨49888,115257251594,9727195571,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127415056,98102844,176589170,176589170,176589170,176589170,98102844,98102844,98102844,98102844,75234135,115463910,112196064,156447458,174072210],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3061181,4041266,2156302,2156302,2156302,2156302,4041266,4041266,4041266,4041266,5323656,3395806,3507463,2463670,2186703]⟩,
⟨53272,115257251594,12874577904,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,119440646,98102844,165537144,165537144,165537144,165537144,98102844,98102844,98102844,98102844,72688514,115463910,113606328,155953712,174072210],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3284460,4041266,2312297,2312297,2312297,2312297,4041266,4041266,4041266,4041266,5521374,3395806,3458428,2471892,2186703]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,135249522,100568926,187447242,187447242,187447242,187447242,100568926,100568926,100568926,100568926,77735084,116295914,113004520,156932539,174072210],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2878755,3937015,2025156,2025156,2025156,2025156,3937015,3937015,3937015,3937015,5150653,3372511,3479353,2455592,2186703]⟩,
⟨51784,117268465685,9720322904,0,0,0,0,[131056222,131056222,131056222,131056222,131056222,131056222,131056222,131056222,131056222,131056222,129792289,112084973,179883863,179883863,179883863,179883863,112084973,112084973,112084973,112084973,75993005,117464179,116779828,156594648,174072210],[2970841,2970841,2970841,2970841,2970841,2970841,2970841,2970841,2970841,2970841,2998597,3511326,2116508,2116508,2116508,2116508,3511326,3511326,3511326,3511326,5271161,3339800,3358961,2461219,2186703]⟩,
⟨46746,115257251594,7683129082,0,0,0,0,[133987366,133987366,133987366,133987366,133987366,133987366,133987366,133987366,133987366,133987366,155126578,98102844,184274262,184274262,184274262,184274262,98102844,98102844,98102844,98102844,84080313,115463910,112196064,158163252,174072210],[2906472,2906472,2906472,2906472,2906472,2906472,2906472,2906472,2906472,2906472,2485667,4041266,2063480,2063480,2063480,2063480,4041266,4041266,4041266,4041266,4747378,3395806,3507463,2435096,2186703]⟩,
⟨49416,115257251594,9566948544,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,131237933,98102844,181887434,181887434,181887434,181887434,98102844,98102844,98102844,98102844,76454489,115463910,112196064,156684156,174072210],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2966850,4041266,2092309,2092309,2092309,2092309,4041266,4041266,4041266,4041266,5239238,3395806,3507463,2459728,2186703]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,146211478,108657059,202639816,202639816,202639816,202639816,108657059,108657059,108657059,108657059,81234401,119024677,115656054,157611262,174072210],[2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2638026,3630517,1841658,1841658,1841658,1841658,3630517,3630517,3630517,3630517,4916641,3296107,3390427,2444289,2186703]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618593,143618593,143618592,138856464,103230260,170456466,192446234,192446234,192446234,103230260,103230260,103230260,103230260,78886505,117193791,113876986,157155867,174072210],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2799545,3824511,2230374,1964778,1964778,1964778,3824511,3824511,3824511,3824511,5071003,3347371,3449017,2451872,2186703]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,154657125,129541505,214344946,214344946,214344946,214344946,129541505,129541505,129541505,129541505,83930453,123564836,122502606,158134185,174072210],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2493485,3004105,1744171,1744171,1744171,1744171,3004105,3004105,3004105,3004105,4756291,3168985,3198727,2435580,2186703]⟩,
⟨45067,115257251594,9803442845,0,0,0,0,[113344761,113344761,113344761,113344761,113344761,113344761,113344761,113344761,113344761,113344761,117012871,98102844,162172403,162172403,162172403,162172403,98102844,98102845,98102845,98102845,71913510,115463910,112196064,155803394,174072210],[3467523,3467523,3467523,3467523,3467523,3467523,3467523,3467523,3467523,3467523,3352436,4041266,2368331,2368331,2368331,2368331,4041266,4041266,4041266,4041266,5583070,3395806,3507463,2474396,2186703]⟩]
private theorem success : checkAll pk2_29_25_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_1_0 lg mn ≤ 114161033320486172 := by decide +kernel
theorem cert : Cert pk2_29_25_1_0 ![5000000000000,1490000000000,0,0] 114161033320486172 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_1_0 114161033320486172 ≤ 116550329140105414 := by decide +kernel
end pk2_29_25_1_0_v

namespace pk2_29_25_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231652,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148180555613,44538507807,5697303577,177252895],
![0,6513657193,0,560995274],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,417963064632,0,1956721048],
![3492077870854,0,59669132986,0],
![0,0,0,189406659],
![41663864952020,720599940443,39981671427,0],
![20482783813185,190318336722,25207806768,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1813259265201,113374324173,19839456642,473240222]
  | some i => match i.val with
    | 1 => ![440666000434,116693484335,19869477084,406635238]
    | 3 => ![440666000434,116693484335,19869477084,406635238]
    | 4 => ![440666000434,116693484335,19869477084,406635238]
    | 5 => ![1874323936159,113890715493,19839456642,465716395]
    | 7 => ![1890443877881,114027033570,19839456642,465716395]
    | 9 => ![1726910839454,113374324173,21749024357,497422904]
    | 10 => ![2051107067747,116232945096,20525335683,431088706]
    | 12 => ![1987386814036,115309453772,23145083071,429103491]
    | 13 => ![2458730281992,113601529297,19839456642,465716395]
    | 15 => ![1968840384269,115040665483,19839456642,465716395]
    | 16 => ![2275906604071,120029937545,22774519309,371122385]
    | 17 => ![2125075309888,117304959858,21265519053,398863241]
    | 18 => ![2449103316256,123458822223,27725225638,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329713,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,103358207,100432974,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772199,80772198,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,65505645,79329712,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,103358206,100432974,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,103358206,100432974,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672093,126672093,126672093,126672093,126672093,98623971,91816082,136686555,136686555,136686555,136686555,91816082,91816082,91816082,91816082,70925659,103358207,100432974,150093361,167105505],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,4019236,4330763,2847197,2847197,2847197,2847197,4330763,4330763,4330763,4330763,5661709,3819102,3942763,2569486,2286179]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,99410035,91816082,137775991,137775991,137775991,137775991,91816082,91816082,91816082,91816082,71176589,103358207,100432974,150142031,167105505],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3986006,4330763,2823272,2823272,2823272,2823272,4330763,4330763,4330763,4330763,5641733,3819102,3942763,2568676,2286179]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,91435625,91816083,126723965,126723965,126723965,126723965,91816083,91816083,91816083,91816083,68630968,103949432,102684221,149648285,167105505],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,4349980,4330763,3080531,3080531,3080531,3080531,4330763,4330763,4330763,4330763,5858091,3794203,3847594,2576898,2286179]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619601,138619601,138619600,138619600,138619600,138619600,107244501,94282164,148634063,148634063,148634063,148634063,94282164,94282164,94282164,94282164,73677538,104190210,101241430,150627112,167105505],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,3679632,4206205,2593788,2593788,2593788,2593788,4206205,4206205,4206205,4206205,5442642,3785831,3908586,2560598,2286179]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,104137287,100254897,144327661,144327661,144327661,144327661,100254897,100254897,100254897,100254897,72685641,107368484,104329753,150434725,167105505],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,3787671,3950291,2679396,2679396,2679396,2679396,3950291,3950291,3950291,3950291,5521603,3675321,3780979,2563801,2286179]⟩,
⟨46746,113549645878,8051272203,0,0,0,0,[124360955,124360955,124360955,124360955,124360955,124360955,124360955,124360955,124360955,124360955,127121557,91816082,170456466,172465344,172465344,172465344,91816082,91816082,91816082,91816082,80022767,103358207,100432974,151857825,167105505],[3146694,3146694,3146694,3146694,3146694,3146694,3146694,3146694,3146694,3146694,3069399,4330763,2230374,2206111,2206111,2206111,4330763,4330763,4330763,4330763,4992402,3819102,3942763,2540102,2286179]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793,133059792,133059792,133059792,133059792,133059792,133059792,133059793,133059793,133059793,103232912,91816082,143074255,143074255,143074255,143074255,91816082,91816082,91816082,91816082,72396943,103358207,100432974,150378729,167105505],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,3824399,4330763,2706921,2706921,2706921,2706921,4330763,4330763,4330763,4330763,5544585,3819102,3942763,2564734,2286179]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,118206457,102370297,163826637,163826637,163826637,163826637,102370297,102370297,102370297,102370297,77176855,106918973,103892964,151305835,167105505],[2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,3319017,3860865,2340782,2340782,2340782,2340782,3860865,3860865,3860865,3860865,5189268,3690951,3796496,2549295,2286179]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618593,143618592,143618593,143618593,143618593,110851443,96943498,153633055,153633055,153633055,153633055,96943498,96943498,96943498,96943498,74828959,105088087,102113896,150850440,167105505],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,3554217,4090275,2510539,2510539,2510539,2510539,4090275,4090275,4090275,4090275,5351684,3754612,3871704,2556878,2286179]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,126652104,120170582,175531767,175531767,175531767,175531767,120170582,120170582,120170582,120170582,79872907,112924409,109728435,151828758,167105505],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,3082543,3264022,2169074,2169074,2169074,2169074,3264022,3264022,3264022,3264022,5002769,3482138,3593264,2540586,2286179]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,95646250,91816082,132559624,132559624,132559624,132559624,91816082,91816083,91816083,91816083,69975100,103358206,100432974,149908992,167105505],[3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,4145115,4330763,2937826,2937826,2937826,2937826,4330763,4330763,4330763,4330763,5737379,3819102,3942763,2572557,2286179]⟩]
private theorem success : checkAll pk2_29_25_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_24_0 lg mn ≤ 109769748481384762 := by decide +kernel
theorem cert : Cert pk2_29_25_24_0 ![5000000000000,1490000000000,0,0] 109769748481384762 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_24_0 109769748481384762 ≤ 112205979531030701 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231652,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148180555613,44538507807,5697303577,738248167],
![0,3994189422,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,324210530800,0,396674607],
![3492077870854,93752533834,59669132986,1749453101],
![0,0,0,0],
![41663864952020,908281801652,61435337955,0],
![20482783813185,2636475512,3754140239,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1677124088572,115893791943,19839456643,513199254]
  | some i => match i.val with
    | 1 => ![440666000434,116693484335,19869477084,406539280]
    | 3 => ![440666000434,116693484335,19869477084,406539280]
    | 4 => ![440666000434,116693484335,19869477084,406539280]
    | 5 => ![1874323936159,115893791943,19839456643,465716395]
    | 7 => ![1890443877881,115893791943,19839456643,465716395]
    | 9 => ![1726910839454,115893791943,21749024357,497422904]
    | 10 => ![2051107067747,116232945096,20525335684,431088706]
    | 12 => ![1910747538015,118510000334,24071938047,445937628]
    | 13 => ![2458730281992,115893791943,19839456643,465716395]
    | 15 => ![1968840384269,115893791943,19839456643,465716395]
    | 16 => ![2275906604071,120029937545,22774519309,371122385]
    | 17 => ![2125075309888,117304959858,21265519054,398863240]
    | 18 => ![2449103316256,123458822223,28583008231,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329713,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,103358206,100432974,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772199,80772198,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,65505645,79329712,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,103358206,100432974,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329713,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,103358206,100432974,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,115840877355,11673012753,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,98623971,91816082,136686555,136686555,136686555,136686555,91816082,91816082,91816082,91816082,70925659,103358207,100432974,150093361,167105505],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,4019236,4330763,2847197,2847197,2847197,2847197,4330763,4330763,4330763,4330763,5661709,3819102,3942763,2569486,2286179]⟩,
⟨49888,115840877355,9600754137,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,99410035,91816082,137775991,137775991,137775991,137775991,91816082,91816082,91816082,91816082,71176589,103358207,100432974,150142031,167105505],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3986006,4330763,2823272,2823272,2823272,2823272,4330763,4330763,4330763,4330763,5641733,3819102,3942763,2568676,2286179]⟩,
⟨53272,115840877355,12751542060,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,91435625,91816082,126723965,126723965,126723965,126723965,91816083,91816083,91816083,91816083,68630968,103949432,102684221,149648285,167105505],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,4349980,4330763,3080531,3080531,3080531,3080531,4330763,4330763,4330763,4330763,5858091,3794203,3847594,2576898,2286179]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619601,138619600,138619601,138619601,138619601,138619601,107244501,94282164,148634063,148634063,148634063,148634063,94282164,94282164,94282164,94282164,73677538,104190210,101241430,150627112,167105505],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,3679632,4206205,2593788,2593788,2593788,2593788,4206205,4206205,4206205,4206205,5442642,3785831,3908586,2560598,2286179]⟩,
⟨51784,118455908850,9455379039,0,0,0,0,[129133696,129133696,129133696,129133696,129133696,129133696,129133696,129133696,129133696,129133696,100400100,102714410,139148158,139148158,139148158,139148158,102714410,102714410,102714410,102714410,71492642,108492802,105422251,150203332,167105505],[3013060,3013060,3013060,3013060,3013060,3013060,3013060,3013060,3013060,3013060,3944152,3846318,2793139,2793139,2793139,2793139,3846318,3846318,3846318,3846318,5616573,3636228,3742993,2567655,2286179]⟩,
⟨46746,115840877355,7557305065,0,0,0,0,[133987366,133987366,133987366,133987366,133987366,133987366,133987366,133987366,133987366,133987366,127121557,91816082,172465344,172465344,172465344,172465344,91816082,91816082,91816083,91816082,80022767,103358207,100432974,151857825,167105505],[2906472,2906472,2906472,2906472,2906472,2906472,2906472,2906472,2906472,2906472,3069399,4330763,2206111,2206111,2206111,2206111,4330763,4330763,4330763,4330763,4992402,3819102,3942763,2540102,2286179]⟩,
⟨49416,115840877355,9441236080,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,103232912,91816082,143074255,143074255,143074255,143074255,91816082,91816082,91816082,91816082,72396943,103358207,100432974,150378729,167105505],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,3824399,4330763,2706921,2706921,2706921,2706921,4330763,4330763,4330763,4330763,5544585,3819102,3942763,2564734,2286179]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,118206457,102370297,163826637,163826637,163826637,163826637,102370297,102370297,102370297,102370297,77176855,106918973,103892964,151305835,167105505],[2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,3319017,3860865,2340782,2340782,2340782,2340782,3860865,3860865,3860865,3860865,5189268,3690951,3796496,2549295,2286179]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618593,143618593,143618593,143618593,143618592,110851443,96943498,153633055,153633055,153633055,153633055,96943498,96943498,96943498,96943498,74828959,105088087,102113896,150850440,167105505],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,3554217,4090275,2510539,2510539,2510539,2510539,4090275,4090275,4090275,4090275,5351684,3754612,3871704,2556878,2286179]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,126652104,115311658,175531767,175531767,175531767,175531767,115311658,115311658,115311658,115311658,79872907,113964939,110739516,151828758,167105505],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,3082543,3400069,2169074,2169074,2169074,2169074,3400069,3400069,3400069,3400069,5002769,3445959,3558108,2540586,2286179]⟩,
⟨45067,115840877355,9692068561,0,0,0,0,[113344761,113344761,113344761,113344761,113344761,113344761,113344761,113344761,113344761,113344761,89007851,91816082,123359224,123359224,123359224,123359224,91816082,91816082,91816082,91816082,67855964,103358207,100432974,149497967,167105505],[3467523,3467523,3467523,3467523,3467523,3467523,3467523,3467523,3467523,3467523,4472604,4330763,3174742,3174742,3174742,3174742,4330763,4330763,4330763,4330763,5928438,3819102,3942763,2579401,2286179]⟩]
private theorem success : checkAll pk2_29_25_25_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_25_0 lg mn ≤ 109722735347428718 := by decide +kernel
theorem cert : Cert pk2_29_25_25_0 ![5000000000000,1490000000000,0,0] 109722735347428718 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_25_0 109722735347428718 ≤ 112130362653822380 := by decide +kernel
end pk2_29_25_25_0_v

namespace pk2_29_25_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231652,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148180555613,51052164998,5697303577,177252895],
![0,0,0,560995274],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,417956495981,61215720645,392893846],
![3492077870854,0,0,1687882772],
![43752279099431,0,0,0],
![0,908288370303,43633093969,0],
![21292518956821,0,26279831092,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1813259249217,113374324173,19839456617,473240222]
  | some i => match i.val with
    | 1 => ![440665989387,116680954273,19869477084,406635238]
    | 3 => ![440665989387,116680954273,19869477084,406635238]
    | 4 => ![440665989387,116680954273,19869477084,406635238]
    | 5 => ![1874323920174,113890715493,19839456617,465716395]
    | 7 => ![1890443861896,114027033570,19839456617,465716395]
    | 9 => ![1726910828407,113374324173,21749040696,497423647]
    | 10 => ![2051107051763,116232945096,20525335658,431088706]
    | 12 => ![1962971819959,116329054650,23423633495,434466316]
    | 13 => ![2458730266008,113601529297,19839456617,465716395]
    | 15 => ![1968840368284,115040665483,19839456617,465716395]
    | 16 => ![2275906593024,120029937545,22774519772,371122385]
    | 17 => ![2125075293904,117304959858,21265519028,398862642]
    | 18 => ![2449103305209,123458822223,28583008693,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329713,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,103358206,102255960,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3865698,2498629,2186703]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772199,80772199,80772198,80772199,80772199,80772199,80772199,80772199,80772199,80772199,65505645,79329712,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,103358206,102255960,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3865698,2498629,2186703]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,103358206,102255960,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3865698,2498629,2186703]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,98623971,91816082,136686555,136686555,136686555,136686555,91816082,91816082,91816082,91816082,70925659,104923546,102255960,156398788,174072210],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,4019236,4330763,2847197,2847197,2847197,2847197,4330763,4330763,4330763,4330763,5661709,3760333,3865698,2464480,2186703]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,99410035,91816082,137775991,137775991,137775991,137775991,91816082,91816082,91816082,91816082,71176589,105184008,102255960,156447458,174072210],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3986006,4330763,2823272,2823272,2823272,2823272,4330763,4330763,4330763,4330763,5641733,3751276,3865698,2463670,2186703]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,91435625,91816083,126723965,126723965,126723965,126723965,91816083,91816083,91816083,91816083,68630968,103936882,104507207,155953712,174072210],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,4349980,4330763,3080531,3080531,3080531,3080531,4330763,4330763,4330763,4330763,5858091,3794640,3774809,2471892,2186703]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,107244501,94282164,148634063,148634063,148634063,148634063,94282164,94282164,94282164,94282164,73677538,106066292,103064416,156932539,174072210],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,3679632,4206205,2593788,2593788,2593788,2593788,4206205,4206205,4206205,4206205,5442642,3720599,3831522,2455592,2186703]⟩,
⟨51784,116275944260,9941775577,0,0,0,0,[132663160,132663160,132663160,132663160,132663160,132663160,132663160,132663160,132663160,132663160,102946729,103936882,142677623,142677623,142677623,142677623,103936882,103936882,103936882,103936882,72305586,109582461,106481071,156666437,174072210],[2935552,2935552,2935552,2935552,2935552,2935552,2935552,2935552,2935552,2935552,3836497,3794640,2715631,2715631,2715631,2715631,3794640,3794640,3794640,3794640,5551858,3598340,3706177,2460023,2186703]⟩,
⟨46746,113549645878,8051272203,0,0,0,0,[124360955,124360955,124360955,124360955,124360955,124360955,124360955,124360955,124360955,124360955,127121557,91816082,172465344,172465344,172465344,172465344,91816082,91816082,91816082,91816082,80022767,104371001,102255960,158163252,174072210],[3146694,3146694,3146694,3146694,3146694,3146694,3146694,3146694,3146694,3146694,3069399,4330763,2206111,2206111,2206111,2206111,4330763,4330763,4330763,4330763,4992402,3779545,3865698,2435096,2186703]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,103232912,91816082,143074255,143074255,143074255,143074255,91816082,91816082,91816082,91816082,72396943,105234289,102255960,156684156,174072210],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,3824399,4330763,2706921,2706921,2706921,2706921,4330763,4330763,4330763,4330763,5544585,3749528,3865698,2459728,2186703]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,118206457,102370297,163826637,163826637,163826637,163826637,102370297,102370297,102370297,102370297,77176855,108795056,105715950,157611262,174072210],[2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,3319017,3860865,2340782,2340782,2340782,2340782,3860865,3860865,3860865,3860865,5189268,3625718,3732780,2444289,2186703]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618593,143618592,143618592,143618593,143618593,143618593,110851443,96943498,153633055,153633055,153633055,153633055,96943498,96943498,96943498,96943498,74828959,106964169,103936882,157155867,174072210],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,3554217,4090275,2510539,2510539,2510539,2510539,4090275,4090275,4090275,4090275,5351684,3689379,3794640,2451872,2186703]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,126652104,120170582,175531767,175531767,175531767,175531767,120170582,120170582,120170582,120170582,79872907,115841022,112562502,158134185,174072210],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,3082543,3264022,2169074,2169074,2169074,2169074,3264022,3264022,3264022,3264022,5002769,3385248,3494722,2435580,2186703]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,95646250,91816082,132559624,132559624,132559624,132559624,91816082,91816082,91816082,91816082,69975100,103936882,102255960,156214419,174072210],[3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,4145115,4330763,2937826,2937826,2937826,2937826,4330763,4330763,4330763,4330763,5737379,3794640,3865698,2467551,2186703]⟩]
private theorem success : checkAll pk2_29_25_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_8_0 lg mn ≤ 111916338367185608 := by decide +kernel
theorem cert : Cert pk2_29_25_8_0 ![5000000000000,1490000000000,0,0] 111916338367185608 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_8_0 111916338367185608 ≤ 114330106458786928 := by decide +kernel
end pk2_29_25_8_0_v

namespace pk2_29_28_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166063514817,0,0,511477456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112552665264,18427429595,0,192358046],
![0,0,0,0],
![0,0,0,0],
![536539252914,38944368961,4297957579,643488637],
![0,13000670332,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2621342426515,418080342092,66516311221,1788875930],
![3492077870855,0,0,0],
![43752279099431,0,0,0],
![0,705712416690,64641237040,0],
![21292518956818,202575953615,3845625032,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1038307648744,114700986029,19337371243,525518257]
  | some i => match i.val with
    | 1 => ![440665989386,127648512975,17394295494,407817864]
    | 3 => ![440665989386,127648512975,17394295494,407818012]
    | 4 => ![440665989386,127648512975,17394295494,407818012]
    | 5 => ![973291537290,93930174174,17364275028,593164816]
    | 7 => ![1059285085401,96261849942,18541004283,552255853]
    | 9 => ![918162131501,93930174174,17388528178,598050304]
    | 10 => ![1065310007171,95546811647,19764515705,510669882]
    | 12 => ![849986933057,94554319253,21206136061,648346902]
    | 13 => ![1234980094410,93930174174,17364275028,593164816]
    | 15 => ![995932984099,93930174174,17364275028,593164816]
    | 16 => ![953507761680,95514567614,17364275028,593164816]
    | 17 => ![1077041098518,93930174174,17364275028,593164816]
    | 18 => ![1021867052976,94074308801,21279499863,534555493]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127590310550,17385394993,135946600,2863447,100334165,3946940,[64833847,64833847,64833847,64833847,64833847,64833847,64833847,53975814,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358207,103936882,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,127590310550,17385394993,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358206,103936882,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,127590310550,17385394993,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358206,103936882,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3794640,2498629,2186703]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,116031130,116031130,79112747,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66059558,103936882,103936882,155454965,174072210],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3379925,3379925,5055353,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6091497,3794640,3794640,2480198,2186703]⟩,
⟨49888,96217766742,13852064510,0,0,0,0,[113193052,113193052,113193052,113193052,113193052,113193052,113193052,87936174,125220209,125220209,83306066,82117321,154247399,154247399,154247399,154247399,82117321,82117321,82117321,82117321,67398165,108391996,105324298,155714599,174072210],[3472798,3472798,3472798,3472798,3472798,3472798,3472798,4526733,3122636,3122636,4793427,4864129,2500308,2500308,2500308,2500308,4864129,4864129,4864129,4864129,5969992,3639733,3746398,2475874,2186703]⟩,
⟨53272,93887139874,17379673281,0,0,0,0,[98112947,98112946,98112947,98112947,98112947,98112947,98112947,77346136,110140104,110140104,76424453,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,65201390,103936882,103936882,155288516,174072210],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,5241316,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6173660,3794640,3794640,2482970,2186703]⟩,
⟨58946,95503050106,19754578322,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,83599867,86419532,162328579,162328579,162328579,162328579,86419532,86419532,86419532,86419532,67491953,107025778,106734692,155732791,174072210],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,4775953,4608251,2365730,2365730,2365730,2365730,4608251,4608251,4608251,4608251,5961479,3687237,3697358,2475571,2186703]⟩,
⟨51784,94511004182,14797997359,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,73099999,88526750,160188558,160188558,160188558,160188558,88526750,88526750,88526750,88526750,64140145,105129431,108465732,155082678,174072210],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,5488618,4496903,2401368,2401368,2401368,2401368,4496903,4496903,4496903,4496903,6282612,3753174,3637169,2486398,2186703]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465,115090465,115090465,115090465,115090465,115090465,115090465,101120587,117270690,117270690,91873554,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,70133112,103936882,103936882,156245066,174072210],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,3913695,3345218,3345218,4327861,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5724800,3794640,3794640,2467040,2186703]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423392,83182166,117270690,117270690,80216818,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66412004,103936882,103936882,155523325,174072210],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3345218,3345218,4978979,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6059505,3794640,3794640,2479060,2186703]⟩,
⟨48940,95470820578,14343994459,0,0,0,0,[101889930,101889930,101889930,101889930,101889930,101889930,101889930,79998532,113917088,113917088,78148031,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,65751598,106964169,103936882,155395233,174072210],[3881172,3881172,3881172,3881172,3881172,3881172,3881172,4994079,3447623,3447623,5122087,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6119450,3689379,3794640,2481193,2186703]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,117270690,117270690,84171926,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,67674568,103936882,103936882,155768210,174072210],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3345218,3345218,4741929,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5944903,3794640,3794640,2474982,2186703]⟩,
⟨50132,94031209662,14329620120,0,0,0,0,[109194658,109194658,109194658,109194658,109194658,109194658,109194658,85128293,121221816,121221816,81481450,91963606,172742449,172742449,172742449,172742449,91963606,91963606,91963606,91963606,66815704,104212278,108552207,155601626,174072210],[3611824,3611824,3611824,3611824,3611824,3611824,3611824,4685049,3234588,3234588,4901948,4323312,2202764,2202764,2202764,2202764,4323312,4323312,4323312,4323312,6022862,3785064,3634162,2477756,2186703]⟩,
⟨57995,114648608022,19327585096,0,0,0,0,[110951457,110951457,110951457,110951457,110951457,110951457,110951457,86362010,122978615,122978615,82283143,84883409,159443160,159443160,159443160,159443160,84883409,84883409,84883409,84883409,67071624,109325215,106231105,155651264,174072210],[3550739,3550739,3550739,3550739,3550739,3550739,3550739,4611672,3185399,3185399,4854267,4699613,2413782,2413782,2413782,2413782,4699613,4699613,4699613,4699613,5999632,3607284,3714868,2476929,2186703]⟩]
private theorem success : checkAll pk2_29_28_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_12_0 lg mn ≤ 103045572623996800 := by decide +kernel
theorem cert : Cert pk2_29_28_12_0 ![5000000000000,1490000000000,0,0] 103045572623996800 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_12_0 103045572623996800 ≤ 105533139850008768 := by decide +kernel
end pk2_29_28_12_0_v

namespace pk2_29_28_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166063514817,0,0,511477456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112552665264,18427429595,0,725106836],
![0,0,0,0],
![0,0,0,0],
![1082602449081,77342571394,182226877,0],
![1453328556,0,5864237101,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335939631647,256047569341,71774743570,1656088144],
![4094530840596,142808384434,0,0],
![42889165728390,0,0,0],
![0,902115226520,33618795818,0],
![21291065628263,0,27861127507,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1038307648744,114700986029,19337371243,525518786]
  | some i => match i.val with
    | 1 => ![440665989386,127648512975,17394295494,407818012]
    | 3 => ![440665989386,127648512975,17394295494,407818012]
    | 4 => ![440665989386,127648512975,17394295494,407818012]
    | 5 => ![973291537290,93930174174,17364275027,593165345]
    | 7 => ![1049148995533,95686001473,18802873818,543154944]
    | 9 => ![918162131501,93930174174,17388528178,598050304]
    | 10 => ![1065310007171,95546811647,19764515705,510669563]
    | 12 => ![849986933057,94554319253,21206135707,648346902]
    | 13 => ![1234980094410,93930174174,17364275027,593165345]
    | 15 => ![995932984099,93930174174,17364275027,593165345]
    | 16 => ![953507761680,93930174174,17364275027,593165345]
    | 17 => ![1077041098518,93930174174,17364275027,593165345]
    | 18 => ![1025553111141,93930174174,21238945170,532528461]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127590310550,17385394993,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,115463911,112196064,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,127590310550,17385394993,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,115463910,112196064,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,127590310550,17385394993,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833847,53975813,76861004,76861004,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,115463910,112196064,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,116031130,116031130,105740591,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,70117104,115463910,112196064,155454965,174072210],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3379925,3379925,3731924,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5726075,3395806,3507463,2480198,2186703]⟩,
⟨49888,95642177318,13976764887,0,0,0,0,[112109950,112109950,112109950,112109950,112109950,112109950,112109950,87175563,124137107,124137107,109439650,89345636,167824911,167824911,167824911,167824911,89345636,89345636,89345636,89345636,71297932,117209397,113892150,155683997,174072210],[3510458,3510458,3510458,3510458,3510458,3510458,3510458,4565150,3152962,3152962,3603305,4455543,2274198,2274198,2274198,2274198,4455543,4455543,4455543,4455543,5632073,3346934,3448490,2476384,2186703]⟩,
⟨53272,93887139874,17379673281,0,0,0,0,[98112947,98112946,98112947,98112947,98112947,98112947,98112947,77346136,110140104,110140104,103052297,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,69258936,115463911,112196064,155288516,174072210],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,3832034,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5801091,3395806,3507463,2482970,2186703]⟩,
⟨58946,95503050106,19754578322,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,110227711,92706294,174137497,174137497,174137497,174137497,92706294,92706294,92706294,92706294,71549499,117071027,114993875,155732791,174072210],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,3575904,4285800,2185914,2185914,2185914,2185914,4285800,4285800,4285800,4285800,5612047,3350808,3410182,2475571,2186703]⟩,
⟨51784,94511004182,14797997359,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,99727843,91308796,184055884,184055884,184055884,184055884,91308796,91308796,91308796,91308796,68197691,116084380,116724914,155082678,174072210],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,3972571,4356386,2066118,2066118,2066118,2066118,4356386,4356386,4356386,4356386,5897420,3378434,3360499,2486398,2186703]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465,115090465,115090465,115090465,115090465,115090465,115090465,101120587,117270690,117270690,118501399,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,74190658,115463911,112196064,156245066,174072210],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,3913695,3345218,3345218,3310758,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5401794,3395806,3507463,2467040,2186703]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423392,83182166,117270690,117270690,106844663,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,70469550,115463910,112196064,155523325,174072210],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3345218,3345218,3693535,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5698018,3395806,3507463,2479060,2186703]⟩,
⟨48940,93887139874,14673417492,0,0,0,0,[101889930,101889930,101889930,101889930,101889930,101889930,101889930,79998532,113917088,113917088,104775875,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,69809144,115463911,112196064,155395233,174072210],[3881172,3881172,3881172,3881172,3881172,3881172,3881172,4994079,3447623,3447623,3765467,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5751149,3395806,3507463,2481193,2186703]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,117270690,117270690,110799770,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,71732114,115463910,112196064,155768210,174072210],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3345218,3345218,3556013,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5597510,3395806,3507463,2474982,2186703]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549,109588549,109588549,109588549,109588549,109588549,109588549,85404904,121615707,121615707,108289041,98104553,184277470,184277470,184277470,170456466,98104553,98104553,98104553,98104553,70930630,115463910,116763587,155612755,174072210],[3598128,3598128,3598128,3598128,3598128,3598128,3598128,4668597,3223560,3223560,3643313,4041193,2063441,2063441,2063441,2230374,4041193,4041193,4041193,4041193,5661313,3395806,3359416,2477570,2186703]⟩,
⟨57995,114648608022,19327585096,0,0,0,0,[110951457,110951457,110951457,110951457,110951457,110951457,110951457,86362010,122978615,122978615,108910987,91170171,171252078,171252078,171252078,171252078,91170171,91170171,91170171,91170171,71129170,117824956,114490287,155651264,174072210],[3550739,3550739,3550739,3550739,3550739,3550739,3550739,4611672,3185399,3185399,3621687,4363388,2220765,2220765,2220765,2220765,4363388,4363388,4363388,4363388,5645508,3329699,3427692,2476929,2186703]⟩]
private theorem success : checkAll pk2_29_28_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_4_0 lg mn ≤ 105186470685767222 := by decide +kernel
theorem cert : Cert pk2_29_28_4_0 ![5000000000000,1490000000000,0,0] 105186470685767222 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_4_0 105186470685767222 ≤ 107676743019603854 := by decide +kernel
end pk2_29_28_4_0_v

namespace pk2_29_28_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487537450308,0,0,378990863],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68152277],
![0,691035378,0,0],
![0,0,0,0],
![0,0,0,0],
![399708851211,56899913190,0,92927720],
![0,0,5631132587,630714234],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2574005243724,310725655237,63221417312,1984656684],
![3492077870855,107757550738,0,0],
![43752279099431,0,0,0],
![0,704835941908,41906780398,0],
![21292518956821,203452428398,27065628801,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1496927043128,117192194180,18867165990,476717862]
  | some i => match i.val with
    | 1 => ![440665661628,121107578497,18870467269,406539159]
    | 3 => ![415912303650,121107578497,18870467269,431080132]
    | 4 => ![415912303650,121107578497,18870467269,431080132]
    | 5 => ![1429990699131,106308830613,18840446802,499270073]
    | 7 => ![1449444259376,106308830613,18840446802,492715719]
    | 9 => ![1330449479379,106308830613,18840446802,539825035]
    | 10 => ![1564997115511,106308830613,18840446802,465947494]
    | 12 => ![1379958930964,107231889256,20706842344,519110369]
    | 13 => ![1851309405266,106308830613,18840446802,465947494]
    | 15 => ![1486145527966,106308830613,18840446802,480350381]
    | 16 => ![1652244519836,108251780641,19890762984,429036269]
    | 17 => ![1605330421926,107051226947,19325993824,441436515]
    | 18 => ![1737176404179,109937575131,23377823480,406593073]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,64753350,78418656,107964386,107964386,107964386,107964386,78418656,78418656,78418656,78418656,60738826,103705392,103364560,154422962,174072210],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,6219658,5103367,3654601,3654601,3654601,3654601,5103367,5103367,5103367,5103367,6644697,3804426,3818834,2497384,2186703]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,63546279,76956849,105951815,105951815,105951815,105951815,76956849,76956849,76956849,76956849,60353500,103358206,103364560,154348225,174072210],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3819102,3818834,2498629,2186703]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,63546279,76956848,105951815,105951815,105951815,105951815,76956849,76956849,76956849,76956849,60353500,103358206,103364560,154348225,174072210],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3819102,3818834,2498629,2186703]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,107308320,116263772,116263772,89222161,87986220,148761661,148761661,148761661,148761661,87986220,87986220,87986220,87986220,68549854,103936882,103364560,155937980,174072210],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3677413,3373411,3373411,4461779,4524205,2591663,2591663,2591663,2591663,4524205,4524205,4524205,4524205,5865454,3794640,3818834,2472154,2186703]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422,117845422,117845422,117845422,117845422,117845422,117845422,108768140,117845422,117845422,90170781,87986220,150343311,150343311,150343311,150343311,87986220,87986220,87986220,87986220,68852676,103936882,103364560,155996715,174072210],[3329125,3329125,3329125,3329125,3329125,3329125,3329125,3626654,3329125,3329125,4413866,4524205,2565324,2565324,2565324,2565324,4524205,4524205,4524205,4524205,5837967,3794640,3818834,2471176,2186703]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,84368205,87986220,140668575,140668575,140668575,140668575,87986220,87986220,87986221,87986221,67000355,103936882,103364560,155637441,174072210],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,4730256,4524205,2759750,2759750,2759750,2759750,4524205,4524205,4524205,4524205,6006101,3794640,3818834,2477159,2186703]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,109283336,127240336,127240336,95805530,87986220,159738225,159738225,159738225,159738225,87986220,87986220,87986220,87986220,70651422,103936882,103364560,156345597,174072210],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3608741,3066073,3066073,4138381,4524205,2408868,2408868,2408868,2408868,4524205,4524205,4524205,4524205,5683540,3794640,3818834,2465366,2186703]⟩,
⟨51784,107182871207,11970633882,0,0,0,0,[112196002,112196002,112196002,112196002,112196002,112196002,112196002,103553878,112196002,112196002,86782452,94698049,144693891,144693891,144693891,144693891,94698049,94698049,94698049,94698049,67771040,105700562,105564900,155786922,174072210],[3507466,3507466,3507466,3507466,3507466,3507466,3507466,3810831,3507466,3507466,4586666,4185199,2671353,2671353,2671353,2671353,4185199,4185199,4185199,4185199,5936147,3733316,3738033,2474670,2186703]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,109283336,127240336,127240336,109767061,87986220,165271414,165271414,165271414,165271414,87986220,87986220,87986220,87986220,75108275,103936882,103364560,157210043,174072210],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3608741,3066073,3066073,3591921,4524205,2316722,2316722,2316722,2316722,4524205,4524205,4524205,4524205,5332362,3794640,3818834,2450970,2186703]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,109283336,120829392,120829392,91960464,87986220,153327281,153327281,153327281,153327281,87986220,87986220,87986220,87986220,69423985,103936882,103364560,156107525,174072210],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3608741,3245576,3245576,4323471,4524205,2515631,2515631,2515631,2515631,4524205,4524205,4524205,4524205,5786110,3794640,3818834,2469331,2186703]⟩,
⟨48940,108202303795,11695705689,0,0,0,0,[134333876,134333876,134333876,134333876,134333876,134333876,134333876,123986537,134333876,134333876,100059992,91762637,166831765,166831765,166831765,166831765,91762637,91762637,91762637,91762637,72009548,107649261,104602583,156609018,174072210],[2898863,2898863,2898863,2898863,2898863,2898863,2898863,3157178,2898863,2898863,3958530,4333463,2290737,2290737,2290737,2290737,4333463,4333463,4333463,4333463,5575424,3665558,3771493,2460979,2186703]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519585,130519585,130519585,130519585,130519585,130519585,116942536,130519585,130519585,97772310,89732007,163017473,163017473,163017473,163017473,89732007,89732007,89732007,89732007,71279265,105355372,103936882,156467373,174072210],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3354406,2982626,2982626,4055239,4436027,2354258,2354258,2354258,2354258,4436027,4436027,4436027,4436027,5633559,3745318,3794640,2463338,2186703]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,104201542,104301572,173737043,173737043,173737043,173737043,104301572,104301572,104301572,104301572,73331629,110870295,108713225,156865447,174072210],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,3785437,3781959,2190751,2190751,2190751,2190751,3781959,3781959,3781959,3781959,5470178,3553561,3628564,2456709,2186703]⟩,
⟨57995,117138695508,18857591365,0,0,0,0,[121705977,121705977,121705977,121705977,121705977,121705977,121705977,112331328,121705977,121705977,92486210,87986220,154203866,154203866,154203866,154203866,87986220,87986220,87986220,87986220,69591816,106375178,103364560,156140077,174072210],[3221032,3221032,3221032,3221032,3221032,3221032,3221032,3502760,3221032,3221032,4296916,4524205,2501033,2501033,2501033,2501033,4524205,4524205,4524205,4524205,5770876,3709859,3818834,2468789,2186703]⟩]
private theorem success : checkAll pk2_29_28_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_8_0 lg mn ≤ 107869616195062767 := by decide +kernel
theorem cert : Cert pk2_29_28_8_0 ![5000000000000,1490000000000,0,0] 107869616195062767 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_8_0 107869616195062767 ≤ 110356398192729024 := by decide +kernel
end pk2_29_28_8_0_v

namespace pk2_29_29_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487537450308,0,0,378990863],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68152277],
![0,2833991865,0,0],
![0,0,0,0],
![0,0,0,0],
![961047699770,81148381623,1465779420,0],
![1342788042,0,5913859566,638389599],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2273326796463,259594494640,68965396787,1809506114],
![4094530840596,141220224188,0,0],
![0,0,0,0],
![42889165728390,698565064579,34414294525,0],
![21291176168781,203550161942,27065628800,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394949450018,103759036623,18840446802,512838415]
  | some i => match i.val with
    | 1 => ![440665661628,121107578497,18870467269,406539159]
    | 3 => ![415912303650,121984571686,18870467269,431080132]
    | 4 => ![415912303650,121984571686,18870467269,431080132]
    | 5 => ![1429990699131,104168242352,18840446802,499270035]
    | 7 => ![1449444259376,104212280509,18840446802,498334255]
    | 9 => ![1330449479379,103856770169,18840446802,539825035]
    | 10 => ![1564997115511,106308830613,18840446802,462924048]
    | 12 => ![1446900224036,104436349511,20945296970,493572877]
    | 13 => ![1851309405266,103955584290,18840446802,503788880]
    | 15 => ![1486145527966,105058604088,18840446802,480350381]
    | 16 => ![1652244519836,108078261900,19890762984,429036269]
    | 17 => ![1605330421926,107051226947,19325993824,441437177]
    | 18 => ![1737176404179,109937575131,25003231929,406593073]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,92126086,84348781,153603424,153603424,153603424,153603424,84348781,84348781,84348781,84348781,64796372,115463910,112196064,154422962,174072210],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,4315105,4731411,2511032,2511032,2511032,2511032,4731411,4731411,4731411,4731411,6215241,3395806,3507463,2497384,2186703]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,115463910,112196064,154348225,174072210],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,115463910,112196064,154348225,174072210],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,107308320,116263772,116263772,116594897,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,72607400,115463910,112196064,155937980,174072210],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3677413,3373411,3373411,3364139,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5527832,3395806,3507463,2472154,2186703]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592,116489592,116489592,116489592,116489592,116489592,116489592,108768140,117845422,117845422,117543516,94272983,177080332,177080332,177080332,177080332,94272983,94272983,94272983,94272983,72910222,115463910,112196064,155996715,174072210],[3367088,3367088,3367088,3367088,3367088,3367088,3367088,3626654,3329125,3329125,3337579,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5503725,3395806,3507463,2471176,2186703]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,111740941,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,71057901,115463910,112196064,155637441,174072210],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,3523288,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5651181,3395806,3507463,2477159,2186703]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,117439392,127240336,127240336,123178265,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,74708968,115463910,112196064,156345597,174072210],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3340494,3066073,3066073,3179809,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5360534,3395806,3507463,2465366,2186703]⟩,
⟨51784,104388589030,12594097761,0,0,0,0,[117638579,117638579,117638579,117638579,117638579,117638579,117638579,108577229,117638579,117638579,117419459,101842175,191298138,191298138,191298138,191298138,101842175,101842175,101842175,101842175,72870620,116137234,114677474,155989033,174072210],[3334917,3334917,3334917,3334917,3334917,3334917,3334917,3633292,3334917,3334917,3341052,3883190,1978645,1978645,1978645,1978645,3883190,3883190,3883190,3883190,5506878,3376954,3421183,2471304,2186703]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299,115173299,115173299,115173299,115173299,115173299,115173299,106519812,127240336,127240336,137139796,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,79165821,115463910,112196064,157210043,174072210],[3403943,3403943,3403943,3403943,3403943,3403943,3403943,3704830,3066073,3066073,2837244,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5051681,3395806,3507463,2450970,2186703]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,111522264,120829392,120829392,119333200,94272983,177080332,177080332,177080332,177080332,94272983,94272983,94272983,94272983,73481531,115463910,112196064,156107525,174072210],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3530892,3245576,3245576,3287469,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5458245,3395806,3507463,2469331,2186703]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876,134333876,134333876,134333876,134333876,134333876,134333876,123986537,134333876,134333876,127432728,98049399,184173871,184173871,184173871,184173871,98049399,98049399,98049399,98049399,76067094,116737993,113434087,156609018,174072210],[2898863,2898863,2898863,2898863,2898863,2898863,2898863,3157178,2898863,2898863,3060686,4043525,2064693,2064693,2064693,2064693,4043525,4043525,4043525,4043525,5266036,3360133,3464417,2460979,2186703]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519585,130519585,130519585,130519585,130519585,130519585,120466049,130519585,130519585,125145046,96018769,180359580,180359580,180359580,180359580,96018769,96018769,96018769,96018769,75336811,116052902,112768386,156467373,174072210],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3255749,2982626,2982626,3124740,4129367,2110763,2110763,2110763,2110763,4129367,4129367,4129367,4129367,5316553,3379315,3487563,2463338,2186703]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,131574278,116432497,218704285,218704285,218704285,202924354,116432497,116432497,116432497,116432497,77389175,121606060,119460622,156865447,174072210],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,2959464,3368687,1708271,1708271,1708271,1838221,3368687,3368687,3368687,3368687,5174581,3223830,3283901,2456709,2186703]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793,113414793,113414793,113414793,113414793,113414793,113414793,103936882,113414793,113414793,114886177,94272983,177080332,177080332,177080332,177080332,94272983,94272983,94272983,94272983,72061936,115463910,112196064,155832182,174072210],[3465088,3465088,3465088,3465088,3465088,3465088,3465088,3794640,3465088,3465088,3413927,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5571254,3395806,3507463,2473916,2186703]⟩]
private theorem success : checkAll pk2_29_29_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_0_0 lg mn ≤ 108476396834784837 := by decide +kernel
theorem cert : Cert pk2_29_29_0_0 ![5000000000000,1490000000000,0,0] 108476396834784837 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_0_0 108476396834784837 ≤ 110894615776956299 := by decide +kernel
end pk2_29_29_0_0_v

namespace pk2_29_29_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166063514817,0,0,511477456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,192358046],
![112552665264,15415056272,0,0],
![0,0,0,0],
![0,0,0,0],
![536539252914,38944368961,4578250366,5239441],
![0,16013043657,0,727195628],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2621342426515,298055387202,66516311221,223690570],
![3492077870855,120024954891,0,1565185361],
![43752279099431,0,0,0],
![0,705294308380,40626568703,0],
![21292518956818,202994061924,27860293370,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960716856637,103010857127,17107905943,569599601]
  | some i => match i.val with
    | 1 => ![440665989386,128890493608,17114002705,407817864]
    | 3 => ![440665989386,128890493608,17114002705,407818012]
    | 4 => ![440665989386,128890493608,17114002705,407818012]
    | 5 => ![973291537290,93930174174,17083982240,561267301]
    | 7 => ![1048389533310,96330356092,18368616692,519970783]
    | 9 => ![918162131501,95259754943,17108235391,598050304]
    | 10 => ![1065310007171,99463637110,18897688372,510666278]
    | 12 => ![849986933057,98650625968,20539471609,648346902]
    | 13 => ![1235315277912,93930174174,17083982240,504218384]
    | 15 => ![995932984099,93930174174,17083982240,548816676]
    | 16 => ![966806796404,95514567614,17083982240,565528213]
    | 17 => ![1077041098518,93930174174,17108765073,504218384]
    | 18 => ![1020487232266,94128262368,21108319136,535314334]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833847,64833847,64833847,64833847,64833847,64833847,64833847,53975814,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358207,103936882,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358206,103936882,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975814,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358207,103936882,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3794640,2498629,2186703]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,115377671,115377671,79112747,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66059558,103936882,103936882,155454965,174072210],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3398221,3398221,5055353,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6091497,3794640,3794640,2480198,2186703]⟩,
⟨49888,96286242075,13837229456,0,0,0,0,[112028795,112028795,112028795,112028795,112028795,112028795,112028795,87118573,124055953,124055953,82774772,82505295,154976162,154976162,154976162,154976162,82505295,82505295,82505295,82505295,67228564,108522890,105451487,155681704,174072210],[3513279,3513279,3513279,3513279,3513279,3513279,3513279,4568029,3155234,3155234,4825026,4841054,2488172,2488172,2488172,2488172,4841054,4841054,4841054,4841054,5985387,3635182,3741976,2476422,2186703]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947,98112946,98112947,98112947,98112947,98112947,98112947,77346136,110140104,110140104,76424453,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,65201390,106477301,103936882,155288516,174072210],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,5241316,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6173660,3706308,3794640,2482970,2186703]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,83599867,84310644,158367291,158367291,158367291,158367291,84310644,84310644,84310644,84310644,67491953,109131976,106043335,155732791,174072210],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,4775953,4733679,2431698,2431698,2431698,2431698,4733679,4733679,4733679,4733679,5961479,3614003,3721397,2475571,2186703]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,73099999,88526750,160188558,160188558,160188558,160188558,88526750,88526750,88526750,88526750,64140145,106770044,108010310,155082678,174072210],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,5488618,4496903,2401368,2401368,2401368,2401368,4496903,4496903,4496903,4496903,6282612,3696129,3653004,2486398,2186703]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465,115090465,115090465,115090465,115090465,115090465,115090465,101145736,115377671,115377671,91889896,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,70138328,103936882,103936882,156246078,174072210],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,3912632,3398221,3398221,4327035,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5724385,3794640,3794640,2467023,2186703]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423392,83182166,115377671,115377671,80216818,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66412004,103936882,103936882,155523325,174072210],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3398221,3398221,4978979,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6059505,3794640,3794640,2479060,2186703]⟩,
⟨48940,95470820578,14343994459,0,0,0,0,[103311016,103311016,103311016,103311016,103311016,103311016,103311016,80996492,115338173,115338173,78796525,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,65958612,106964169,103936882,155435386,174072210],[3821097,3821097,3821097,3821097,3821097,3821097,3821097,4930791,3399327,3399327,5077227,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6100660,3689379,3794640,2480524,2186703]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,115377671,115377671,84171926,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,67674568,103936882,103936882,155768210,174072210],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3398221,3398221,4741929,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5944903,3794640,3794640,2474982,2186703]⟩,
⟨50132,94085138959,14317857687,0,0,0,0,[109047213,109047213,109047213,109047213,109047213,109047213,109047213,85024750,121074371,121074371,81414166,92355918,173479360,173479360,173479360,173479360,92355918,92355918,92355918,92355918,66794225,104315367,108680819,155597460,174072210],[3616951,3616951,3616951,3616951,3616951,3616951,3616951,4691207,3238717,3238717,4905950,4303497,2193863,2193863,2193863,2193863,4303497,4303497,4303497,4303497,6024811,3781479,3629690,2477825,2186703]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274,102660273,102660274,102660274,102660274,102660274,102660274,80539507,114687431,114687431,78499567,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,65863816,106964169,103936882,155416999,174072210],[3848606,3848607,3848606,3848606,3848606,3848606,3848606,4957971,3420837,3420837,5097770,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6109264,3689379,3794640,2480830,2186703]⟩]
private theorem success : checkAll pk2_29_29_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_12_0 lg mn ≤ 100627160866888188 := by decide +kernel
theorem cert : Cert pk2_29_29_12_0 ![5000000000000,1490000000000,0,0] 100627160866888188 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_12_0 100627160866888188 ≤ 103042897103193455 := by decide +kernel
end pk2_29_29_12_0_v

namespace pk2_29_29_13_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166063514816,0,0,511477456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,192358046],
![112552665264,15415056272,0,0],
![0,0,0,0],
![0,0,0,732435067],
![536539252914,54957412616,4578250366,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2621342426515,298055387202,0,223690570],
![3492077870854,120024954891,66516311221,1474113188],
![43752279099431,0,0,91072176],
![0,908288370303,64641237040,0],
![21292518956818,0,3845625032,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036500124064,93930174174,17083982241,526508813]
  | some i => match i.val with
    | 1 => ![440665989388,128890493608,17114002705,407818012]
    | 3 => ![440665989388,128890493608,17114002705,407818012]
    | 4 => ![440665989388,128890493608,17114002705,407818012]
    | 5 => ![973291537291,93930174174,17083982241,561267301]
    | 7 => ![1048389533311,96330356092,18368616692,519970783]
    | 9 => ![918162131502,95259754943,17108235391,598050304]
    | 10 => ![1065310007172,99463637110,18897688372,510666278]
    | 12 => ![849986933058,98650625969,20043331237,648346902]
    | 13 => ![1235315277913,93930174174,17083982241,504218384]
    | 15 => ![995932984100,93930174174,17083982241,548816676]
    | 16 => ![966806796405,95514567614,17083982241,565528213]
    | 17 => ![1077041098519,93930174174,17108765073,504218384]
    | 18 => ![1020487232267,94128262368,21108319136,535314334]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358206,103936882,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,128831732481,17105228294,135946601,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358206,103936882,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,128831732481,17105228294,135946601,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975814,76861004,76861004,61237961,74161393,134194540,134194540,134194540,134194540,74161393,74161393,74161393,74161393,60353500,103358206,103936882,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3794640,2498629,2186703]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,115377671,115377671,79112747,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66059558,103936882,103936882,155454965,174072210],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3398221,3398221,5055353,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6091497,3794640,3794640,2480198,2186703]⟩,
⟨49888,96286242075,13837229456,0,0,0,0,[112028795,112028795,112028795,112028795,112028795,112028795,112028795,87118573,124055953,124055953,82774772,82505295,154976162,154976162,154976162,154976162,82505295,82505295,82505295,82505295,67228564,108522890,105451487,155681704,174072210],[3513279,3513279,3513279,3513279,3513279,3513279,3513279,4568029,3155234,3155234,4825026,4841054,2488172,2488172,2488172,2488172,4841054,4841054,4841054,4841054,5985387,3635182,3741976,2476422,2186703]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947,98112946,98112947,98112947,98112947,98112947,98112947,77346136,110140104,110140104,76424453,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,65201390,106477301,103936882,155288516,174072210],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,5241316,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6173660,3706308,3794640,2482970,2186703]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,83599867,84310644,158367291,158367291,158367291,158367291,84310644,84310644,84310644,84310644,67491953,109131976,106043335,155732791,174072210],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,4775953,4733679,2431698,2431698,2431698,2431698,4733679,4733679,4733679,4733679,5961479,3614003,3721397,2475571,2186703]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,73099999,88526750,160188558,160188558,160188558,160188558,88526750,88526750,88526750,88526750,64140145,106770044,107425502,155082678,174072210],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,5488618,4496903,2401368,2401368,2401368,2401368,4496903,4496903,4496903,4496903,6282612,3696129,3673338,2486398,2186703]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465,115090465,115090465,115090465,115090465,115090465,115090465,101145736,115377671,115377671,91889896,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,70138328,103936882,103936882,156246078,174072210],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,3912632,3398221,3398221,4327035,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5724385,3794640,3794640,2467023,2186703]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423392,83182166,115377671,115377671,80216818,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66412004,103936882,103936882,155523325,174072210],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3398221,3398221,4978979,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6059505,3794640,3794640,2479060,2186703]⟩,
⟨48940,95470820578,14343994459,0,0,0,0,[103311016,103311016,103311016,103311016,103311016,103311016,103311016,80996492,115338173,115338173,78796525,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,65958612,106964169,103936882,155435386,174072210],[3821097,3821097,3821097,3821097,3821097,3821097,3821097,4930791,3399327,3399327,5077227,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6100660,3689379,3794640,2480524,2186703]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,115377671,115377671,84171926,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,67674568,103936882,103936882,155768210,174072210],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3398221,3398221,4741929,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5944903,3794640,3794640,2474982,2186703]⟩,
⟨50132,94085138959,14317857687,0,0,0,0,[109047213,109047213,109047213,109047213,109047213,109047213,109047213,85024750,121074371,121074371,81414166,92355918,173479360,173479360,173479360,173479360,92355918,92355918,92355918,92355918,66794225,104315367,108680819,155597460,174072210],[3616951,3616951,3616951,3616951,3616951,3616951,3616951,4691207,3238717,3238717,4905950,4303497,2193863,2193863,2193863,2193863,4303497,4303497,4303497,4303497,6024811,3781479,3629690,2477825,2186703]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329,110758329,110758329,110758329,110758329,110758329,110758329,86226384,115377671,115377671,82195011,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,67043490,103936882,103936882,155645807,174072210],[3557454,3557454,3557454,3557454,3557454,3557454,3557454,4619739,3398221,3398221,4859508,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6002186,3794640,3794640,2477020,2186703]⟩]
private theorem success : checkAll pk2_29_29_13_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_13_0 lg mn ≤ 99740670077619220 := by decide +kernel
theorem cert : Cert pk2_29_29_13_0 ![5000000000000,1490000000000,0,0] 99740670077619220 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_13_0 99740670077619220 ≤ 102127805090081583 := by decide +kernel
end pk2_29_29_13_0_v

namespace pk2_29_29_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487537450308,0,0,378990863],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,2833991865,0,68152277],
![0,0,0,0],
![0,0,0,0],
![961047699770,81148381623,7379638985,0],
![1342772057,0,0,638389599],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2273326796463,400814718826,68965396787,330939963],
![4094530840596,0,0,1305666293],
![40800751580979,0,0,172899860],
![0,902115226520,29216284322,0],
![20481441041129,2636475513,25993604479,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394949466002,103759036623,18840446827,512838415]
  | some i => match i.val with
    | 1 => ![440665677613,121107578497,18870467269,406539159]
    | 3 => ![415912314698,121107578497,18870467269,431080132]
    | 4 => ![415912314698,121107578497,18870467269,431080132]
    | 5 => ![1429990715115,104168242352,18840446827,499270827]
    | 7 => ![1449444275359,104212280509,18840446827,498334255]
    | 9 => ![1330449495362,103856770169,18840446827,539825035]
    | 10 => ![1564997131494,106308830613,18840446827,462924048]
    | 12 => ![1446900235082,104436349511,20945280830,493572877]
    | 13 => ![1851309421250,103955584290,18840446827,503788880]
    | 15 => ![1486145543950,105058604088,18840446827,480350381]
    | 16 => ![1652244535820,108078261900,19890763009,429036269]
    | 17 => ![1605330437909,107051226947,19325993849,441437176]
    | 18 => ![1737176415225,109937575131,25003215787,406593073]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,92126086,84348781,153603424,153603424,153603424,153603424,84348781,84348781,84348781,84348781,64796372,115463911,112196064,148117535,167105505],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,4315105,4731411,2511032,2511032,2511032,2511032,4731411,4731411,4731411,4731411,6215241,3395806,3507463,2602390,2286179]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,115463910,112196064,148042798,167105505],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3395806,3507463,2603635,2286179]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,115463910,112196064,148042798,167105505],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3395806,3507463,2603635,2286179]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,107308320,116263772,116263772,116594897,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,72607400,115463911,112196064,149632553,167105505],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3677413,3373411,3373411,3364139,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5527832,3395806,3507463,2577160,2286179]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592,116489592,116489592,116489592,116489592,116489592,116489592,108768140,117845422,117845422,117543516,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,72910222,115463911,112196064,149691288,167105505],[3367088,3367088,3367088,3367088,3367088,3367088,3367088,3626654,3329125,3329125,3337579,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5503725,3395806,3507463,2576182,2286179]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,111740941,94272983,177080332,177080332,177080332,177080332,94272983,94272983,94272983,94272983,71057901,115463911,112196064,149332014,167105505],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,3523288,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5651181,3395806,3507463,2582165,2286179]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,117439392,127240336,127240336,123178265,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,74708968,115463911,112196064,150040170,167105505],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3340494,3066073,3066073,3179809,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5360534,3395806,3507463,2570372,2286179]⟩,
⟨51784,104388589030,12594097761,0,0,0,0,[117638579,117638579,117638579,117638579,117638579,117638579,117638579,108577229,117638579,117638579,117419459,101842175,191298138,191298138,191298138,191298138,101842175,101842175,101842175,101842175,72870620,116137234,114677474,149683606,167105505],[3334917,3334917,3334917,3334917,3334917,3334917,3334917,3633292,3334917,3334917,3341052,3883190,1978645,1978645,1978645,1978645,3883190,3883190,3883190,3883190,5506878,3376954,3421183,2576310,2286179]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299,115173299,115173299,115173299,115173299,115173299,115173299,106519812,127240336,127240336,137139796,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,79165821,115463911,112196064,150904616,167105505],[3403943,3403943,3403943,3403943,3403943,3403943,3403943,3704830,3066073,3066073,2837244,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5051681,3395806,3507463,2555976,2286179]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,111522264,120829392,120829392,119333200,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,73481531,115463910,112196064,149802098,167105505],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3530892,3245576,3245576,3287469,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5458245,3395806,3507463,2574337,2286179]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876,134333876,134333876,134333876,134333876,134333876,134333876,123986537,134333876,134333876,127432728,98049399,184173871,184173871,184173871,184173871,98049399,98049399,98049399,98049399,76067094,116737993,113434087,150303591,167105505],[2898863,2898863,2898863,2898863,2898863,2898863,2898863,3157178,2898863,2898863,3060686,4043525,2064693,2064693,2064693,2064693,4043525,4043525,4043525,4043525,5266036,3360133,3464417,2565985,2286179]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519585,130519584,130519584,130519584,130519584,130519585,120466049,130519585,130519585,125145046,96018769,180359580,180359580,180359580,180359580,96018769,96018769,96018769,96018769,75336811,116052902,112768386,150161946,167105505],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3255749,2982626,2982626,3124740,4129367,2110763,2110763,2110763,2110763,4129367,4129367,4129367,4129367,5316553,3379315,3487563,2568344,2286179]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,131574278,116432497,218704285,218704285,202924354,202924354,116432497,116432497,116432497,116432497,77389175,121606060,119460622,150560020,167105505],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,2959464,3368687,1708271,1708271,1838221,1838221,3368687,3368687,3368687,3368687,5174581,3223830,3283901,2561715,2286179]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793,113414793,113414793,113414793,113414793,113414793,113414793,103936882,113414793,113414793,114886177,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,72061936,115463910,112196064,149526755,167105505],[3465088,3465088,3465088,3465088,3465088,3465088,3465088,3794640,3465088,3465088,3413927,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5571254,3395806,3507463,2578922,2286179]⟩]
private theorem success : checkAll pk2_29_29_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_16_0 lg mn ≤ 106322631596407448 := by decide +kernel
theorem cert : Cert pk2_29_29_16_0 ![5000000000000,1490000000000,0,0] 106322631596407448 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_16_0 106322631596407448 ≤ 108763565251509346 := by decide +kernel
end pk2_29_29_16_0_v

namespace pk2_29_29_17_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487537450308,0,0,378990863],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68152277],
![0,735745701,0,0],
![0,0,0,0],
![0,0,0,0],
![961047699770,25844359073,7379638985,0],
![1342772057,54852474725,0,638389599],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2273326796462,400814718826,0,1636606255],
![4094530840597,0,68965396787,0],
![40800751580979,0,0,172899860],
![0,714870624925,51455748561,0],
![20481441041129,189881077107,3754140239,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1281788932428,106308830613,18840446828,560184342]
  | some i => match i.val with
    | 1 => ![440665677613,121107578497,18870467269,406539159]
    | 3 => ![415912314698,121107578497,18870467269,431080132]
    | 4 => ![415912314698,121107578497,18870467269,431080132]
    | 5 => ![1429990715115,106308830613,18840446828,499270035]
    | 7 => ![1449444275359,106308830613,18840446828,492715719]
    | 9 => ![1330449495362,106308830613,18840446828,539825035]
    | 10 => ![1564997131494,106308830613,18840446828,462924048]
    | 12 => ![1393290518861,106675149064,21527871290,513532552]
    | 13 => ![1851309421250,106308830613,18840446828,462924048]
    | 15 => ![1486145543950,106308830613,18840446828,480350381]
    | 16 => ![1652244535820,108177840633,19890763010,429036269]
    | 17 => ![1605330437909,107051226947,19325993850,441437177]
    | 18 => ![1737176415225,109937575131,25003215787,406593073]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,92126086,84348781,153603424,153603424,153603424,153603424,84348781,84348781,84348781,84348781,64796372,115463910,112196064,148117535,167105505],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,4315105,4731411,2511032,2511032,2511032,2511032,4731411,4731411,4731411,4731411,6215241,3395806,3507463,2602390,2286179]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,115463910,112196064,148042798,167105505],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3395806,3507463,2603635,2286179]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,115463910,112196064,148042798,167105505],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3395806,3507463,2603635,2286179]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,107308320,116263772,116263772,116594897,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,72607400,115463910,112196064,149632553,167105505],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3677413,3373411,3373411,3364139,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5527832,3395806,3507463,2577160,2286179]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422,117845422,117845422,117845422,117845422,117845422,117845422,108768140,117845422,117845422,117543516,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,72910222,115463911,112196064,149691288,167105505],[3329125,3329125,3329125,3329125,3329125,3329125,3329125,3626654,3329125,3329125,3337579,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5503725,3395806,3507463,2576182,2286179]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,111740941,94272983,177080332,177080332,177080332,177080332,94272983,94272983,94272983,94272983,71057901,115463911,112196064,149332014,167105505],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,3523288,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5651181,3395806,3507463,2582165,2286179]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,109870896,127240336,127240336,123178265,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,74708968,115463910,112196064,150040170,167105505],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3588311,3066073,3066073,3179809,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5360534,3395806,3507463,2570372,2286179]⟩,
⟨51784,106626381464,12094798598,0,0,0,0,[113279908,113279908,113279908,113279908,113279908,113279908,113279908,104554293,113279908,113279908,114805277,103936882,191416834,191416834,191416834,191416834,103936882,103936882,103936882,103936882,72036111,115828072,115364182,149521746,167105505],[3469778,3469778,3469778,3469778,3469778,3469778,3469778,3773172,3469778,3469778,3416740,3794640,1977211,1977211,1977211,1977211,3794640,3794640,3794640,3794640,5573310,3385610,3398599,2579005,2286179]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,109870896,127240336,127240336,137139796,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,79165821,115463910,112196064,150904616,167105505],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3588311,3066073,3066073,2837244,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5051681,3395806,3507463,2555976,2286179]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,109870896,120829392,120829392,119333200,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,73481531,115463910,112196064,149802098,167105505],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3588311,3245576,3245576,3287469,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5458245,3395806,3507463,2574337,2286179]⟩,
⟨48940,108128397050,11711079106,0,0,0,0,[134333876,134333876,134333876,134333876,134333876,134333876,134333876,123986537,134333876,134333876,127432728,98049399,184173871,184173871,184173871,184173871,98049399,98049399,98049399,98049399,76067094,116737993,113434087,150303591,167105505],[2898863,2898863,2898863,2898863,2898863,2898863,2898863,3157178,2898863,2898863,3060686,4043525,2064693,2064693,2064693,2064693,4043525,4043525,4043525,4043525,5266036,3360133,3464417,2565985,2286179]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519585,130519585,130519585,130519585,130519585,130519585,117211411,130519585,130519585,125145046,96018769,180359580,180359580,180359580,180359580,96018769,96018769,96018769,96018769,75336811,116052902,112768386,150161946,167105505],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3346877,2982626,2982626,3124740,4129367,2110763,2110763,2110763,2110763,4129367,4129367,4129367,4129367,5316553,3379315,3487563,2568344,2286179]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,131574278,116432497,218704285,218704285,218704285,218704285,116432497,116432497,116432497,116432497,77389175,119071283,119460622,150560020,167105505],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,2959464,3368687,1708271,1708271,1708271,1708271,3368687,3368687,3368687,3368687,5174581,3294802,3283901,2561715,2286179]⟩,
⟨45067,106260227800,11520359996,0,0,0,0,[104214393,104214393,104214393,104214393,104214393,104214393,104214393,96187069,104214393,104214393,109368091,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,70300431,115463910,112196064,149185096,167105505],[3784990,3784990,3784990,3784990,3784990,3784990,3784990,4122252,3784990,3784990,3605794,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5711481,3395806,3507463,2584612,2286179]⟩]
private theorem success : checkAll pk2_29_29_17_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_17_0 lg mn ≤ 106036323735459229 := by decide +kernel
theorem cert : Cert pk2_29_29_17_0 ![5000000000000,1490000000000,0,0] 106036323735459229 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_17_0 106036323735459229 ≤ 108448653617031515 := by decide +kernel
end pk2_29_29_17_0_v

namespace pk2_29_29_1_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487537450308,0,0,378990863],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,735745701,0,68152277],
![0,0,0,0],
![0,0,0,0],
![961047699770,80696833797,7379638985,0],
![1342788042,0,0,638389599],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2273326796463,262144288629,0,330939963],
![4094530840596,138670430199,68965396787,1305666293],
![0,0,0,172899860],
![42889165728390,699031845524,57634298294,0],
![21291176168781,203083380997,3845625031,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1281788916444,106308830613,18840446803,560184342]
  | some i => match i.val with
    | 1 => ![440665661628,121107578497,18870467269,406539159]
    | 3 => ![415912303650,121984571687,18870467269,431080132]
    | 4 => ![415912303650,121984571687,18870467269,431080132]
    | 5 => ![1429990699131,106308830613,18840446803,499270827]
    | 7 => ![1449444259376,106308830613,18840446803,492715719]
    | 9 => ![1330449479379,106308830613,18840446803,539825035]
    | 10 => ![1564997115511,106308830613,18840446803,462924048]
    | 12 => ![1391731806636,106740242576,21612487201,514184637]
    | 13 => ![1851309405266,106308830613,18840446803,462924048]
    | 15 => ![1486145527966,106308830613,18840446803,480350381]
    | 16 => ![1652244519836,108177840633,19890762985,429036269]
    | 17 => ![1605330421926,107051226947,19325993825,441437176]
    | 18 => ![1737176404179,109937575131,25003231929,406593073]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,92126086,84348781,153603424,153603424,153603424,153603424,84348781,84348781,84348781,84348781,64796372,115463910,112196064,154422962,174072210],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,4315105,4731411,2511032,2511032,2511032,2511032,4731411,4731411,4731411,4731411,6215241,3395806,3507463,2497384,2186703]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,115463910,112196064,154348225,174072210],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,115463910,112196064,154348225,174072210],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,107308320,116263772,116263772,116594897,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,72607400,115463910,112196064,155937980,174072210],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3677413,3373411,3373411,3364139,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5527832,3395806,3507463,2472154,2186703]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422,117845422,117845422,117845422,117845422,117845422,117845422,108768140,117845422,117845422,117543516,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,72910222,115463911,112196064,155996715,174072210],[3329125,3329125,3329125,3329125,3329125,3329125,3329125,3626654,3329125,3329125,3337579,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5503725,3395806,3507463,2471176,2186703]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,111740941,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,71057901,115463911,112196064,155637441,174072210],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,3523288,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5651181,3395806,3507463,2477159,2186703]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,109870896,127240336,127240336,123178265,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,74708968,115463910,112196064,156345597,174072210],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3588311,3066073,3066073,3179809,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5360534,3395806,3507463,2465366,2186703]⟩,
⟨51784,106691445693,12080281383,0,0,0,0,[113153179,113153179,113153179,113153179,113153179,113153179,113153179,104437326,113153179,113153179,114729269,104241062,191290105,191290105,191290105,191290105,104241062,104241062,104241062,104241062,72011847,115892782,115463901,155822467,174072210],[3474184,3474184,3474184,3474184,3474184,3474184,3474184,3777239,3474184,3474184,3419383,3784063,1978742,1978742,1978742,1978742,3784063,3784063,3784063,3784063,5575241,3383798,3395807,2474078,2186703]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,109870896,127240336,127240336,137139796,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,79165821,115463910,112196064,157210043,174072210],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3588311,3066073,3066073,2837244,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5051681,3395806,3507463,2450970,2186703]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,109870896,120829392,120829392,119333200,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,73481531,115463911,112196064,156107525,174072210],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3588311,3245576,3245576,3287469,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5458245,3395806,3507463,2469331,2186703]⟩,
⟨48940,108128397050,11711079106,0,0,0,0,[134333876,134333876,134333876,134333876,134333876,134333876,134333876,123986537,134333876,134333876,127432728,98049399,184173871,184173871,184173871,184173871,98049399,98049399,98049399,98049399,76067094,116737993,113434087,156609018,174072210],[2898863,2898863,2898863,2898863,2898863,2898863,2898863,3157178,2898863,2898863,3060686,4043525,2064693,2064693,2064693,2064693,4043525,4043525,4043525,4043525,5266036,3360133,3464417,2460979,2186703]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519585,130519585,130519585,130519585,130519585,130519585,117211411,130519585,130519585,125145046,96018769,180359580,180359580,180359580,180359580,96018769,96018769,96018769,96018769,75336811,116052902,112768386,156467373,174072210],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3346877,2982626,2982626,3124740,4129367,2110763,2110763,2110763,2110763,4129367,4129367,4129367,4129367,5316553,3379315,3487563,2463338,2186703]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,131574278,116432497,218704285,218704285,218704285,218704285,116432497,116432497,116432497,116432497,77389175,119071283,119460622,156865447,174072210],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,2959464,3368687,1708271,1708271,1708271,1708271,3368687,3368687,3368687,3368687,5174581,3294802,3283901,2456709,2186703]⟩,
⟨45067,106260227800,11520359996,0,0,0,0,[104214393,104214393,104214393,104214393,104214393,104214393,104214393,96187069,104214393,104214393,109368091,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,70300431,115463910,112196064,155490523,174072210],[3784990,3784990,3784990,3784990,3784990,3784990,3784990,4122252,3784990,3784990,3605794,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5711481,3395806,3507463,2479606,2186703]⟩]
private theorem success : checkAll pk2_29_29_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_1_0 lg mn ≤ 108190088986116476 := by decide +kernel
theorem cert : Cert pk2_29_29_1_0 ![5000000000000,1490000000000,0,0] 108190088986116476 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_1_0 108190088986116476 ≤ 110579704154650535 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166063514817,0,0,511477456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112552665264,15415056272,0,192358046],
![0,0,0,0],
![0,0,0,0],
![1082602449081,24216860435,0,621695221],
![1453317508,56138084286,6326756764,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335939631646,253035196016,0,237854138],
![4094530840596,145820757757,71774743570,1418234007],
![0,0,0,0],
![40800751580979,902115226520,28421619753,0],
![20481330495675,2636475510,26788269047,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960716872622,103010857127,17107905943,569599601]
  | some i => match i.val with
    | 1 => ![440666000434,128890493608,17114002705,407817864]
    | 3 => ![440666000434,128890493608,17114002705,407818012]
    | 4 => ![440666000434,128890493608,17114002705,407818012]
    | 5 => ![973291553276,93930174174,17083982266,561267301]
    | 7 => ![1048389549296,95498129180,18368616586,519970783]
    | 9 => ![918162147486,95259754943,17108235391,598050304]
    | 10 => ![1065310023155,99463637110,18897688372,510666278]
    | 12 => ![849986944105,97566692577,20539455113,648346902]
    | 13 => ![1235315293897,93930174174,17083982266,504218915]
    | 15 => ![995933000084,93930174174,17083982266,548816676]
    | 16 => ![966806812389,93941216364,17083982266,565528213]
    | 17 => ![1077041114503,93930174174,17108765073,504218915]
    | 18 => ![1025553122190,93930174174,21052567360,532528461]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833847,64833847,64833847,64833847,64833847,64833847,64833847,53975814,76861004,76861004,87865806,80448155,158106798,158106798,158106798,158106798,80448155,80448155,80448155,80448155,64411046,115463910,112196064,148042798,167105505],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3395806,3507463,2603635,2286179]⟩,
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,115463910,112196064,148042798,167105505],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3395806,3507463,2603635,2286179]⟩,
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,115463910,112196064,148042798,167105505],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3395806,3507463,2603635,2286179]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,115377671,115377671,105740591,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,70117104,115463910,112196064,149149538,167105505],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3398221,3398221,3731924,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5726075,3395806,3507463,2585204,2286179]⟩,
⟨49888,95454389539,14017448759,0,0,0,0,[112028795,112028795,112028795,112028795,112028795,112028795,112028795,87118573,124055953,124055953,109402617,88792057,166785079,166785079,166785079,166785079,88792057,88792057,88792057,88792057,71286110,117022631,113710670,149376277,167105505],[3513279,3513279,3513279,3513279,3513279,3513279,3513279,4568029,3155234,3155234,3604593,4483503,2291515,2291515,2291515,2291515,4483503,4483503,4483503,4483503,5633014,3352163,3454800,2581428,2286179]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947,98112946,98112947,98112947,98112947,98112947,98112947,77346136,110140104,110140104,103052297,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,69258936,115463911,112196064,148983089,167105505],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,3832034,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5801091,3395806,3507463,2587976,2286179]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,110227711,90597406,170176208,170176208,170176208,170176208,90597406,90597406,90597406,90597406,71549499,117631717,114302518,149427364,167105505],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,3575904,4392317,2235041,2235041,2235041,2235041,4392317,4392317,4392317,4392317,5612047,3335109,3434221,2580577,2286179]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,99727843,91308796,181446440,181446440,181446440,181446440,91308796,91308796,91308796,91308796,68197691,118875748,116269492,148777251,167105505],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,3972571,4356386,2097635,2097635,2097635,2097635,4356386,4356386,4356386,4356386,5897420,3300277,3373251,2591404,2286179]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465,115090465,115090465,115090465,115090465,115090465,115090465,101145736,115377671,115377671,115377671,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,74195874,115463911,112196064,149940651,167105505],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,3912632,3398221,3398221,3398221,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5401379,3395806,3507463,2572029,2286179]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423392,83182166,115377671,115377671,106844663,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,70469550,115463911,112196064,149217898,167105505],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3398221,3398221,3693535,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5698018,3395806,3507463,2584066,2286179]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016,103311016,103311016,103311016,103311016,103311016,103311016,80996492,115338173,115338173,105424369,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,70016158,115463911,112196064,149129959,167105505],[3821097,3821097,3821097,3821097,3821097,3821097,3821097,4930791,3399327,3399327,3742919,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5734111,3395806,3507463,2585530,2286179]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,115377671,115377671,110799770,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,71732114,115463910,112196064,149462783,167105505],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3398221,3398221,3556013,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5597510,3395806,3507463,2579987,2286179]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549,109588549,109588549,109588549,109588549,109588549,109588549,85404904,121615707,121615707,108289041,98442282,184911853,184911853,184911853,184911853,98442282,98442282,98442282,98442282,70930630,115463911,116874305,149307328,167105505],[3598128,3598128,3598128,3598128,3598128,3598128,3598128,4668597,3223560,3223560,3643313,4026916,2055779,2055779,2055779,2055779,4026916,4026916,4026916,4026916,5661313,3395806,3356316,2582576,2286179]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274,102660273,102660274,102660274,102660273,102660274,102660274,80539507,114687431,114687431,105127411,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,69921362,115463910,112196064,149111572,167105505],[3848606,3848607,3848606,3848606,3848607,3848606,3848606,4957971,3420837,3420837,3753244,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5741657,3395806,3507463,2585836,2286179]⟩]
private theorem success : checkAll pk2_29_29_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_20_0 lg mn ≤ 100662269002421671 := by decide +kernel
theorem cert : Cert pk2_29_29_20_0 ![5000000000000,1490000000000,0,0] 100662269002421671 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_20_0 100662269002421671 ≤ 103103425055113911 := by decide +kernel
end pk2_29_29_20_0_v

namespace pk2_29_29_21_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166063514816,0,0,511477456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112552665264,15415056272,0,192358046],
![0,0,0,0],
![0,0,0,621695221],
![1082602449081,24216860435,464939395,0],
![1453317508,56138084286,5861817371,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335939631646,398855953773,71774743570,1479902045],
![4094530840596,0,0,0],
![0,0,0,176186100],
![40800751580979,902115226520,28421619753,0],
![20481330495675,2636475510,26788269045,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036500140049,93930174174,17083982266,526508813]
  | some i => match i.val with
    | 1 => ![440666000435,128890493608,17114002705,407818012]
    | 3 => ![440666000435,128890493608,17114002705,407818012]
    | 4 => ![440666000435,128890493608,17114002705,407817864]
    | 5 => ![973291553276,93930174174,17083982266,561267301]
    | 7 => ![1048389549296,95498129180,18368616586,519970783]
    | 9 => ![918162147486,95259754943,17108235391,598050304]
    | 10 => ![1065310023155,99463637110,18897688372,510666278]
    | 12 => ![849986944105,97566692577,20539455113,648346902]
    | 13 => ![1235315293897,93930174174,17083982266,504218915]
    | 15 => ![995933000084,93930174174,17083982266,548816676]
    | 16 => ![966806812389,93941216364,17083982266,565528213]
    | 17 => ![1077041114503,93930174174,17108765073,504218915]
    | 18 => ![1025553122190,93930174174,21052567360,532528461]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,115463910,112196064,148042798,167105505],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3395806,3507463,2603635,2286179]⟩,
⟨66736,128831732481,17105228294,135946601,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,115463910,112196064,148042798,167105505],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3395806,3507463,2603635,2286179]⟩,
⟨66736,128831732481,17105228294,135946601,2863447,100334165,3946940,[64833847,64833847,64833847,64833847,64833847,64833847,64833847,53975813,76861004,76861004,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,115463911,112196064,148042798,167105505],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3395806,3507463,2603635,2286179]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,115377671,115377671,105740591,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,70117104,115463910,112196064,149149538,167105505],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3398221,3398221,3731924,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5726075,3395806,3507463,2585204,2286179]⟩,
⟨49888,95454389539,14017448759,0,0,0,0,[112028795,112028795,112028795,112028795,112028795,112028795,112028795,87118573,124055953,124055953,109402617,88792057,166785079,166785079,166785079,166785079,88792057,88792057,88792057,88792057,71286110,117022631,113710670,149376277,167105505],[3513279,3513279,3513279,3513279,3513279,3513279,3513279,4568029,3155234,3155234,3604593,4483503,2291515,2291515,2291515,2291515,4483503,4483503,4483503,4483503,5633014,3352163,3454800,2581428,2286179]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947,98112946,98112947,98112947,98112947,98112947,98112947,77346136,110140104,110140104,103052297,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,69258936,115463910,112196064,148983089,167105505],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,3832034,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5801091,3395806,3507463,2587976,2286179]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,110227711,90597406,170176208,170176208,170176208,170176208,90597406,90597406,90597406,90597406,71549499,117631717,114302518,149427364,167105505],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,3575904,4392317,2235041,2235041,2235041,2235041,4392317,4392317,4392317,4392317,5612047,3335109,3434221,2580577,2286179]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,99727843,91308796,181446440,181446440,181446440,181446440,91308796,91308796,91308796,91308796,68197691,118875748,116269492,148777251,167105505],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,3972571,4356386,2097635,2097635,2097635,2097635,4356386,4356386,4356386,4356386,5897420,3300277,3373251,2591404,2286179]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465,115090465,115090465,115090465,115090465,115090465,115090465,101145736,115377671,115377671,118517741,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,74195874,115463910,112196064,149940651,167105505],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,3912632,3398221,3398221,3310301,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5401379,3395806,3507463,2572029,2286179]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423392,83182166,115377671,115377671,106844663,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,70469550,115463910,112196064,149217898,167105505],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3398221,3398221,3693535,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5698018,3395806,3507463,2584066,2286179]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016,103311016,103311016,103311016,103311016,103311016,103311016,80996492,115338173,115338173,105424369,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,70016158,115463910,112196064,149129959,167105505],[3821097,3821097,3821097,3821097,3821097,3821097,3821097,4930791,3399327,3399327,3742919,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5734111,3395806,3507463,2585530,2286179]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,115377671,115377671,110799770,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,71732114,115463910,112196064,149462783,167105505],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3398221,3398221,3556013,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5597510,3395806,3507463,2579987,2286179]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549,109588549,109588549,109588549,109588549,109588549,109588549,85404904,121615707,121615707,108289041,98442282,184911853,184911853,184911853,184911853,98442282,98442282,98442282,98442282,70930630,115463910,116874305,149307328,167105505],[3598128,3598128,3598128,3598128,3598128,3598128,3598128,4668597,3223560,3223560,3643313,4026916,2055779,2055779,2055779,2055779,4026916,4026916,4026916,4026916,5661313,3395806,3356316,2582576,2286179]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329,110758329,110758329,110758329,110758329,110758329,110758329,86226384,115377671,115377671,108822855,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,71101036,115463910,112196064,149340380,167105505],[3557454,3557454,3557454,3557454,3557454,3557454,3557454,4619739,3398221,3398221,3624752,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5647747,3395806,3507463,2582026,2286179]⟩]
private theorem success : checkAll pk2_29_29_21_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_21_0 lg mn ≤ 99775777985395356 := by decide +kernel
theorem cert : Cert pk2_29_29_21_0 ![5000000000000,1490000000000,0,0] 99775777985395356 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_21_0 99775777985395356 ≤ 102188332814450128 := by decide +kernel
end pk2_29_29_21_0_v

namespace pk2_29_29_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487537450308,0,0,378990863],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,2833991865,0,68152277],
![0,0,0,0],
![0,0,0,0],
![399708851211,39895528223,0,723641952],
![0,17411222471,5631132587,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2574005243724,418489774625,0,2089749287],
![3492077870855,0,60734313792,0],
![41663864952020,0,0,0],
![0,908281801652,61435337955,0],
![20482783813184,2636475511,3754140238,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394949466002,103759036623,18840446828,512838415]
  | some i => match i.val with
    | 1 => ![440665677613,121107578497,18870467269,406539159]
    | 3 => ![415912314698,121569265734,18870467269,431080132]
    | 4 => ![415912314698,121569265734,18870467269,431080132]
    | 5 => ![1429990715115,104168242352,18840446828,499270035]
    | 7 => ![1449444275359,104212280509,18840446828,498334255]
    | 9 => ![1330449495362,103856770169,18840446828,539825035]
    | 10 => ![1564997131494,106308830613,18840446828,465947494]
    | 12 => ![1441015668889,104682095268,21016447100,495555488]
    | 13 => ![1851309421250,103955584290,18840446828,503788880]
    | 15 => ![1486145543950,105058604088,18840446828,480350381]
    | 16 => ![1652244535820,108078261900,19890763010,429036269]
    | 17 => ![1605330437909,107051226947,19325993850,441437188]
    | 18 => ![1737176415225,109937575131,25003234599,406593073]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,64753350,78418656,107964386,107964386,107964386,107964386,78418656,78418656,78418656,78418656,60738826,103358207,100432974,148117535,167105505],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,6219658,5103367,3654601,3654601,3654601,3654601,5103367,5103367,5103367,5103367,6644697,3819102,3942763,2602390,2286179]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,103358207,100432974,148042798,167105505],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,63546279,76956849,105951815,105951815,105951815,105951815,76956848,76956849,76956849,76956849,60353500,103358206,100432974,148042798,167105505],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,107308320,116263772,116263772,89222161,87986220,148761661,148761661,148761661,148761661,87986220,87986220,87986220,87986220,68549854,103358207,100432974,149632553,167105505],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3677413,3373411,3373411,4461779,4524205,2591663,2591663,2591663,2591663,4524205,4524205,4524205,4524205,5865454,3819102,3942763,2577160,2286179]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592,116489592,116489592,116489592,116489592,116489592,116489592,108768140,117845422,117845422,90170781,87986220,150343311,150343311,150343311,150343311,87986220,87986220,87986220,87986220,68852676,103358207,100432974,149691288,167105505],[3367088,3367088,3367088,3367088,3367088,3367088,3367088,3626654,3329125,3329125,4413866,4524205,2565324,2565324,2565324,2565324,4524205,4524205,4524205,4524205,5837967,3819102,3942763,2576182,2286179]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,84368205,87986220,140668575,140668575,140668575,140668575,87986220,87986220,87986220,87986220,67000355,103358206,100432974,149332014,167105505],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,4730256,4524205,2759750,2759750,2759750,2759750,4524205,4524205,4524205,4524205,6006101,3819102,3942763,2582165,2286179]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,117439392,127240336,127240336,95805530,87986220,159738225,159738225,159738225,159738225,87986220,87986220,87986220,87986220,70651422,103358207,100432974,150040170,167105505],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3340494,3066073,3066073,4138381,4524205,2408868,2408868,2408868,2408868,4524205,4524205,4524205,4524205,5683540,3819102,3942763,2570372,2286179]⟩,
⟨51784,104634224238,12539291313,0,0,0,0,[117160142,117160142,117160142,117160142,117160142,117160142,117160142,108135645,117160142,117160142,89759773,94698049,149658031,149658031,149658031,149658031,94698049,94698049,94698049,94698049,68721472,105713113,102998269,149665840,167105505],[3348313,3348313,3348313,3348313,3348313,3348313,3348313,3648646,3348313,3348313,4434625,4185199,2576736,2576736,2576736,2576736,4185199,4185199,4185199,4185199,5849876,3732879,3834318,2576606,2286179]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299,115173299,115173299,115173299,115173299,115173299,115173299,106519812,127240336,127240336,109767061,87986220,165271414,165271414,165271414,165271414,87986220,87986220,87986220,87986220,75108275,103358207,100432974,150904616,167105505],[3403943,3403943,3403943,3403943,3403943,3403943,3403943,3704830,3066073,3066073,3591921,4524205,2316722,2316722,2316722,2316722,4524205,4524205,4524205,4524205,5332362,3819102,3942763,2555976,2286179]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,111522264,120829392,120829392,91960464,87986220,153327281,153327281,153327281,153327281,87986220,87986220,87986220,87986220,69423985,103358207,100432974,149802098,167105505],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3530892,3245576,3245576,4323471,4524205,2515631,2515631,2515631,2515631,4524205,4524205,4524205,4524205,5786110,3819102,3942763,2574337,2286179]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876,134333876,134333876,134333876,134333876,134333876,134333876,123986537,134333876,134333876,100059992,91762637,166831765,166831765,166831765,166831765,91762637,91762637,91762637,91762637,72009548,104632289,101670998,150303591,167105505],[2898863,2898863,2898863,2898863,2898863,2898863,2898863,3157178,2898863,2898863,3958530,4333463,2290737,2290737,2290737,2290737,4333463,4333463,4333463,4333463,5575424,3770460,3890427,2565985,2286179]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519585,130519585,130519585,130519584,130519584,130519584,120466049,130519585,130519585,97772310,89732007,163017473,163017473,163017473,163017473,89732007,89732007,89732007,89732007,71279265,103947198,101005296,150161946,167105505],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3255749,2982626,2982626,4055239,4436027,2354258,2354258,2354258,2354258,4436027,4436027,4436027,4436027,5633559,3794281,3918568,2568344,2286179]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,104201542,110145735,173737043,173737043,173737043,173737043,110145735,110145735,110145735,110145735,73331629,110834353,107697532,150560020,167105505],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,3785437,3578754,2190751,2190751,2190751,2190751,3578754,3578754,3578754,3578754,5470178,3554811,3663880,2561715,2286179]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793,113414793,113414793,113414793,113414793,113414793,113414793,103936882,113414793,113414793,87513441,87986220,145912682,145912682,145912682,145912682,87986220,87986220,87986220,87986220,68004390,103358207,100432974,149526755,167105505],[3465088,3465088,3465088,3465088,3465088,3465088,3465088,3794640,3465088,3465088,4548084,4524205,2644588,2644588,2644588,2644588,4524205,4524205,4524205,4524205,5914966,3819102,3942763,2578922,2286179]⟩]
private theorem success : checkAll pk2_29_29_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_24_0 lg mn ≤ 104068311033402084 := by decide +kernel
theorem cert : Cert pk2_29_29_24_0 ![5000000000000,1490000000000,0,0] 104068311033402084 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_24_0 104068311033402084 ≤ 106504852045697724 := by decide +kernel
end pk2_29_29_24_0_v

namespace pk2_29_29_25_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487537450308,0,0,378990863],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,691035378,0,68152277],
![0,0,0,0],
![0,0,0,0],
![399708851211,56899913190,5631132587,723641952],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2574005243725,418489774625,60734313792,1893288942],
![3492077870854,0,0,0],
![0,0,0,196460347],
![41663864952020,721037200055,39195873716,0],
![20482783813184,189881077109,25993604478,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1281788932428,106308830613,18840446827,560184342]
  | some i => match i.val with
    | 1 => ![440665677613,121107578497,18870467269,406539159]
    | 3 => ![415912314698,121107578497,18870467269,431080132]
    | 4 => ![415912314698,121107578497,18870467269,431080132]
    | 5 => ![1429990715115,106308830613,18840446827,499270035]
    | 7 => ![1449444275359,106308830613,18840446827,492715719]
    | 9 => ![1330449495362,106308830613,18840446827,539825035]
    | 10 => ![1564997131494,106308830613,18840446827,465947494]
    | 12 => ![1379958946948,107231889256,21754848788,519110369]
    | 13 => ![1851309421250,106308830613,18840446827,465947494]
    | 15 => ![1486145543950,106308830613,18840446827,480350381]
    | 16 => ![1652244535820,108222550956,19890763009,429036269]
    | 17 => ![1605330437909,107051226947,19325993849,441437187]
    | 18 => ![1737176415225,109937575131,25003234599,406593073]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,64753350,78418656,107964386,107964386,107964386,107964386,78418656,78418656,78418656,78418656,60738826,103358206,100432974,148117535,167105505],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,6219658,5103367,3654601,3654601,3654601,3654601,5103367,5103367,5103367,5103367,6644697,3819102,3942763,2602390,2286179]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,103358206,100432974,148042798,167105505],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,103358206,100432974,148042798,167105505],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,107308320,116263772,116263772,89222161,87986220,148761661,148761661,148761661,148761661,87986220,87986220,87986220,87986220,68549854,103358207,100432974,149632553,167105505],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3677413,3373411,3373411,4461779,4524205,2591663,2591663,2591663,2591663,4524205,4524205,4524205,4524205,5865454,3819102,3942763,2577160,2286179]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422,117845422,117845422,117845422,117845422,117845422,117845422,108768140,117845422,117845422,90170781,87986221,150343311,150343311,150343311,150343311,87986221,87986221,87986221,87986221,68852676,103358207,100432974,149691288,167105505],[3329125,3329125,3329125,3329125,3329125,3329125,3329125,3626654,3329125,3329125,4413866,4524205,2565324,2565324,2565324,2565324,4524205,4524205,4524205,4524205,5837967,3819102,3942763,2576182,2286179]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,84368205,87986220,140668575,140668575,140668575,140668575,87986220,87986220,87986220,87986220,67000355,103358207,100432974,149332014,167105505],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,4730256,4524205,2759750,2759750,2759750,2759750,4524205,4524205,4524205,4524205,6006101,3819102,3942763,2582165,2286179]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,109283336,127240336,127240336,95805530,87986220,159738225,159738225,159738225,159738225,87986220,87986220,87986220,87986220,70651422,103358207,100432974,150040170,167105505],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3608741,3066073,3066073,4138381,4524205,2408868,2408868,2408868,2408868,4524205,4524205,4524205,4524205,5683540,3819102,3942763,2570372,2286179]⟩,
⟨51784,107182871207,11970633882,0,0,0,0,[112196002,112196002,112196002,112196002,112196002,112196002,112196002,103553878,112196002,112196002,86782452,94698049,144693891,144693891,144693891,144693891,94698049,94698049,94698049,94698049,67771040,105713113,103868634,149481495,167105505],[3507466,3507466,3507466,3507466,3507466,3507466,3507466,3810831,3507466,3507466,4586666,4185199,2671353,2671353,2671353,2671353,4185199,4185199,4185199,4185199,5936147,3732879,3797525,2579676,2286179]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240337,127240337,109283336,127240336,127240336,109767061,87986220,165271414,165271414,165271414,165271414,87986220,87986220,87986220,87986220,75108275,103358207,100432974,150904616,167105505],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3608741,3066073,3066073,3591921,4524205,2316722,2316722,2316722,2316722,4524205,4524205,4524205,4524205,5332362,3819102,3942763,2555976,2286179]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,109283336,120829392,120829392,91960464,87986220,153327281,153327281,153327281,153327281,87986220,87986220,87986220,87986220,69423985,103358207,100432974,149802098,167105505],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3608741,3245576,3245576,4323471,4524205,2515631,2515631,2515631,2515631,4524205,4524205,4524205,4524205,5786110,3819102,3942763,2574337,2286179]⟩,
⟨48940,108173087259,11701783050,0,0,0,0,[134333876,134333876,134333876,134333876,134333876,134333876,134333876,123986537,134333876,134333876,100059992,91762637,166831765,166831765,166831765,166831765,91762637,91762637,91762637,91762637,72009548,104632289,101670998,150303591,167105505],[2898863,2898863,2898863,2898863,2898863,2898863,2898863,3157178,2898863,2898863,3958530,4333463,2290737,2290737,2290737,2290737,4333463,4333463,4333463,4333463,5575424,3770460,3890427,2565985,2286179]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519585,130519585,130519585,130519585,130519584,130519585,116942536,130519585,130519585,97772310,89732007,163017473,163017473,163017473,163017473,89732007,89732007,89732007,89732007,71279265,103947198,101005296,150161946,167105505],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3354406,2982626,2982626,4055239,4436027,2354258,2354258,2354258,2354258,4436027,4436027,4436027,4436027,5633559,3794281,3918568,2568344,2286179]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,104201542,104301572,173737043,173737043,173737043,173737043,104301572,104301572,104301572,104301572,73331629,110834353,107697532,150560020,167105505],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,3785437,3781959,2190751,2190751,2190751,2190751,3781959,3781959,3781959,3781959,5470178,3554811,3663880,2561715,2286179]⟩,
⟨45067,106260227800,11520359996,0,0,0,0,[104214393,104214393,104214393,104214393,104214393,104214393,104214393,96187069,104214393,104214393,81995356,87986220,136712282,136712282,136712282,136712282,87986220,87986220,87986220,87986220,66242885,103358207,100432974,149185096,167105505],[3784990,3784990,3784990,3784990,3784990,3784990,3784990,4122252,3784990,3784990,4871383,4524205,2846632,2846632,2846632,2846632,4524205,4524205,4524205,4524205,6074856,3819102,3942763,2584612,2286179]⟩]
private theorem success : checkAll pk2_29_29_25_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_25_0 lg mn ≤ 103753855673940698 := by decide +kernel
theorem cert : Cert pk2_29_29_25_0 ![5000000000000,1490000000000,0,0] 103753855673940698 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_25_0 103753855673940698 ≤ 106161792912704821 := by decide +kernel
end pk2_29_29_25_0_v

namespace pk2_29_29_28_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166063514816,0,0,511477456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112552665264,15415056272,0,192358046],
![0,0,0,0],
![0,0,0,732435067],
![536539252914,38944368961,0,0],
![0,16013043657,4578250366,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2621342426515,298055387202,0,223690570],
![3492077870854,120031523542,63543660575,1494270642],
![41663864952020,0,0,196524127],
![0,721164658700,61435337955,0],
![20482783813182,189753618462,3754140238,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960716872622,103010857127,17107905943,569599601]
  | some i => match i.val with
    | 1 => ![440666000435,128890493608,17114002705,407818012]
    | 3 => ![440666000435,128890493608,17114002705,407818012]
    | 4 => ![440666000435,128890493608,17114002705,407818012]
    | 5 => ![973291553276,93930174174,17083982266,561267301]
    | 7 => ![1048389549296,94436532480,18368616586,519970783]
    | 9 => ![918162147486,95259754943,17108235391,598050304]
    | 10 => ![1065310023155,99463637110,18897688372,510666278]
    | 12 => ![849986944105,98650625968,20056284576,648346902]
    | 13 => ![1235315293897,93930174174,17083982266,504218668]
    | 15 => ![995933000084,93930174174,17083982266,548816676]
    | 16 => ![966806812389,93941216364,17083982266,565528213]
    | 17 => ![1077041114503,93930174174,17108765073,504218668]
    | 18 => ![1020487243315,94128262368,21108303265,535314334]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358207,100432974,148042798,167105505],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,128831732481,17105228294,135946601,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358206,100432974,148042798,167105505],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,128831732481,17105228294,135946601,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358207,100432974,148042798,167105505],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,115377671,115377671,79112747,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66059558,103358207,100432974,149149538,167105505],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3398221,3398221,5055353,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6091497,3819102,3942763,2585204,2286179]⟩,
⟨49888,94393270395,14247338246,0,0,0,0,[112028795,112028795,112028795,112028795,112028795,112028795,112028795,87118573,124055953,124055953,82774772,82505295,154976162,154976162,154976162,154976162,82505295,82505295,82505295,82505295,67228564,104916927,101947580,149376277,167105505],[3513279,3513279,3513279,3513279,3513279,3513279,3513279,4568029,3155234,3155234,4825026,4841054,2488172,2488172,2488172,2488172,4841054,4841054,4841054,4841054,5985387,3760563,3878735,2581428,2286179]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947,98112947,98112946,98112947,98112947,98112947,98112947,77346136,110140104,110140104,76424453,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,65201390,103358207,100432974,148983089,167105505],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,5241316,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6173660,3819102,3942763,2587976,2286179]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,83599867,84310644,158367291,158367291,158367291,158367291,84310644,84310644,84310644,84310644,67491953,105526013,102539428,149427364,167105505],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,4775953,4733679,2431698,2431698,2431698,2431698,4733679,4733679,4733679,4733679,5961479,3739385,3853715,2580577,2286179]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,73099999,88526750,160188558,160188558,160188558,160188558,88526750,88526750,88526750,88526750,64140145,106770044,103936882,148777251,167105505],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,5488618,4496903,2401368,2401368,2401368,2401368,4496903,4496903,4496903,4496903,6282612,3696129,3794640,2591404,2286179]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465,115090465,115090465,115090465,115090465,115090465,115090465,101145736,115377671,115377671,91889896,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,70138328,103358207,100432974,149940651,167105505],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,3912632,3398221,3398221,4327035,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5724385,3819102,3942763,2572029,2286179]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423392,83182166,115377671,115377671,80216818,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,66412004,103358207,100432974,149217898,167105505],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3398221,3398221,4978979,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6059505,3819102,3942763,2584066,2286179]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016,103311016,103311016,103311016,103311016,103311016,103311016,80996492,115338173,115338173,78796525,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,65958612,103358207,100432974,149129959,167105505],[3821097,3821097,3821097,3821097,3821097,3821097,3821097,4930791,3399327,3399327,5077227,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6100660,3819102,3942763,2585530,2286179]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,115377671,115377671,84171926,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,67674568,103358207,100432974,149462783,167105505],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3398221,3398221,4741929,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5944903,3819102,3942763,2579987,2286179]⟩,
⟨50132,94085138959,14317857687,0,0,0,0,[109047213,109047213,109047213,109047213,109047213,109047213,109047213,85024750,121074371,121074371,81414166,92355918,173479360,173479360,173479360,173479360,92355918,92355918,92355918,92355918,66794225,104327918,105176912,149292033,167105505],[3616951,3616951,3616951,3616951,3616951,3616951,3616951,4691207,3238717,3238717,4905950,4303497,2193863,2193863,2193863,2193863,4303497,4303497,4303497,4303497,6024811,3781043,3751523,2582831,2286179]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274,102660274,102660273,102660274,102660274,102660274,102660274,80539507,114687431,114687431,78499567,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,65863816,103358206,100432974,149111572,167105505],[3848606,3848606,3848607,3848606,3848606,3848606,3848606,4957971,3420837,3420837,5097770,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6109264,3819102,3942763,2585836,2286179]⟩]
private theorem success : checkAll pk2_29_29_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_28_0 lg mn ≤ 98483976406218463 := by decide +kernel
theorem cert : Cert pk2_29_29_28_0 ![5000000000000,1490000000000,0,0] 98483976406218463 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_28_0 98483976406218463 ≤ 100920848538154462 := by decide +kernel
end pk2_29_29_28_0_v

namespace pk2_29_29_29_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166063514817,0,0,511477456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112552665264,15415056272,0,192358046],
![0,0,0,0],
![0,0,0,5239441],
![536539252914,38944368961,4578250366,0],
![0,16013043657,0,727195628],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2621342426515,298055387202,0,1717961211],
![3492077870855,120031523542,63543660575,0],
![0,0,0,196524127],
![41663864952020,721164658700,61435337955,0],
![20482783813182,189753618462,3754140238,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036500140048,93930174174,17083982266,526508813]
  | some i => match i.val with
    | 1 => ![440666000433,128890493608,17114002705,407817864]
    | 3 => ![440666000433,128890493608,17114002705,407818012]
    | 4 => ![440666000433,128890493608,17114002705,407818012]
    | 5 => ![973291553275,93930174174,17083982266,561267301]
    | 7 => ![1048389549295,94436532480,18368616586,519970783]
    | 9 => ![918162147485,95259754943,17108235391,598050304]
    | 10 => ![1065310023154,99463637110,18897688372,510666278]
    | 12 => ![849986944104,98650625968,20539454889,648346902]
    | 13 => ![1235315293896,93930174174,17083982266,504218668]
    | 15 => ![995933000083,93930174174,17083982266,548816676]
    | 16 => ![966806812388,93941216364,17083982266,565528213]
    | 17 => ![1077041114502,93930174174,17108765073,504218668]
    | 18 => ![1020487243314,94128262368,21108303265,535314334]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833847,64833847,64833847,64833847,64833847,64833847,64833847,53975814,76861004,76861004,61237961,74161393,134194540,134194540,134194540,134194540,74161393,74161393,74161393,74161393,60353500,103358207,100432974,148042798,167105505],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358207,100432974,148042798,167105505],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358206,100432974,148042798,167105505],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,115377671,115377671,79112747,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66059558,103358207,100432974,149149538,167105505],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3398221,3398221,5055353,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6091497,3819102,3942763,2585204,2286179]⟩,
⟨49888,94393270395,14247338246,0,0,0,0,[112028795,112028795,112028795,112028795,112028795,112028795,112028795,87118573,124055953,124055953,82774772,82505295,154976162,154976162,154976162,154976162,82505295,82505295,82505295,82505295,67228564,104916927,101947580,149376277,167105505],[3513279,3513279,3513279,3513279,3513279,3513279,3513279,4568029,3155234,3155234,4825026,4841054,2488172,2488172,2488172,2488172,4841054,4841054,4841054,4841054,5985387,3760563,3878735,2581428,2286179]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112946,98112947,98112947,98112947,98112947,98112947,98112947,77346136,110140104,110140104,76424453,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,65201390,103358207,100432974,148983089,167105505],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,5241316,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6173660,3819102,3942763,2587976,2286179]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,83599867,84310644,158367291,158367291,158367291,158367291,84310644,84310644,84310644,84310644,67491953,105526013,102539428,149427364,167105505],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,4775953,4733679,2431698,2431698,2431698,2431698,4733679,4733679,4733679,4733679,5961479,3739385,3853715,2580577,2286179]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,73099999,88526750,160188558,160188558,160188558,160188558,88526750,88526750,88526750,88526750,64140145,106770044,104506402,148777251,167105505],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,5488618,4496903,2401368,2401368,2401368,2401368,4496903,4496903,4496903,4496903,6282612,3696129,3774837,2591404,2286179]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,101145736,115377671,115377671,91889896,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,70138328,103358207,100432974,149940651,167105505],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,3912632,3398221,3398221,4327035,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5724385,3819102,3942763,2572029,2286179]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423392,83182166,115377671,115377671,80216818,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66412004,103358207,100432974,149217898,167105505],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3398221,3398221,4978979,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6059505,3819102,3942763,2584066,2286179]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016,103311016,103311016,103311016,103311016,103311016,103311016,80996492,115338173,115338173,78796525,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,65958612,103358207,100432974,149129959,167105505],[3821097,3821097,3821097,3821097,3821097,3821097,3821097,4930791,3399327,3399327,5077227,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6100660,3819102,3942763,2585530,2286179]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,115377671,115377671,84171926,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,67674568,103358207,100432974,149462783,167105505],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3398221,3398221,4741929,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5944903,3819102,3942763,2579987,2286179]⟩,
⟨50132,94085138959,14317857687,0,0,0,0,[109047213,109047213,109047213,109047213,109047213,109047213,109047213,85024750,121074371,121074371,81414166,92355918,173479360,173479360,173479360,173479360,92355918,92355918,92355918,92355918,66794225,104327918,105176912,149292033,167105505],[3616951,3616951,3616951,3616951,3616951,3616951,3616951,4691207,3238717,3238717,4905950,4303497,2193863,2193863,2193863,2193863,4303497,4303497,4303497,4303497,6024811,3781043,3751523,2582831,2286179]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329,110758329,110758329,110758329,110758329,110758329,110758329,86226384,115377671,115377671,82195011,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,67043490,103358207,100432974,149340380,167105505],[3557454,3557454,3557454,3557454,3557454,3557454,3557454,4619739,3398221,3398221,4859508,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6002186,3819102,3942763,2582026,2286179]⟩]
private theorem success : checkAll pk2_29_29_29_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_29_0 lg mn ≤ 97597485052366133 := by decide +kernel
theorem cert : Cert pk2_29_29_29_0 ![5000000000000,1490000000000,0,0] 97597485052366133 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_29_0 97597485052366133 ≤ 100005755960565796 := by decide +kernel
end pk2_29_29_29_0_v

namespace pk2_29_29_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166063514816,0,0,511477456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112552665264,15415056272,0,192358046],
![0,0,0,0],
![0,0,0,621695221],
![1082602449081,24216860435,464939395,0],
![1453328555,56138084286,5861817371,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335939631646,398855953773,71774743570,1656088144],
![4094530840596,0,0,0],
![0,0,0,0],
![42889165728390,902115226520,33619629954,0],
![21291065628264,0,27860293369,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960716856638,103010857127,17107905943,569599601]
  | some i => match i.val with
    | 1 => ![440665989388,128890493608,17114002705,407818012]
    | 3 => ![440665989388,128890493608,17114002705,407818012]
    | 4 => ![440665989388,128890493608,17114002705,407818012]
    | 5 => ![973291537291,93930174174,17083982241,561267301]
    | 7 => ![1048389533311,95498129180,18368616586,519970783]
    | 9 => ![918162131502,95259754943,17108235391,598050304]
    | 10 => ![1065310007172,99463637110,18897688372,510666278]
    | 12 => ![849986933058,97566692577,20539471255,648346902]
    | 13 => ![1235315277913,93930174174,17083982241,504218915]
    | 15 => ![995932984100,93930174174,17083982241,548816676]
    | 16 => ![966806796405,93941216364,17083982241,565528213]
    | 17 => ![1077041098519,93930174174,17108765073,504218915]
    | 18 => ![1025553111142,93930174174,21052583502,532528461]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,115463911,112196064,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,128831732481,17105228294,135946601,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,115463910,112196064,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,128831732481,17105228294,135946601,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,115463910,112196064,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,115377671,115377671,105740591,84171964,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,70117104,115463911,112196064,155454965,174072210],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3398221,3398221,3731924,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5726075,3395806,3507463,2480198,2186703]⟩,
⟨49888,95454389539,14017448759,0,0,0,0,[112028795,112028795,112028795,112028795,112028795,112028795,112028795,87118573,124055953,124055953,109402617,88792057,166785079,166785079,166785079,166785079,88792057,88792057,88792057,88792057,71286110,117022631,113710670,155681704,174072210],[3513279,3513279,3513279,3513279,3513279,3513279,3513279,4568029,3155234,3155234,3604593,4483503,2291515,2291515,2291515,2291515,4483503,4483503,4483503,4483503,5633014,3352163,3454800,2476422,2186703]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947,98112946,98112947,98112947,98112947,98112947,98112947,77346136,110140104,110140104,103052297,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,69258936,115463910,112196064,155288516,174072210],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,3832034,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5801091,3395806,3507463,2482970,2186703]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,110227711,90597406,170176208,170176208,170176208,170176208,90597406,90597406,90597406,90597406,71549499,117631717,114302518,155732791,174072210],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,3575904,4392317,2235041,2235041,2235041,2235041,4392317,4392317,4392317,4392317,5612047,3335109,3434221,2475571,2186703]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,99727843,91308796,181446440,181446440,181446440,181446440,91308796,91308796,91308796,91308796,68197691,118875748,116269492,155082678,174072210],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,3972571,4356386,2097635,2097635,2097635,2097635,4356386,4356386,4356386,4356386,5897420,3300277,3373251,2486398,2186703]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,101145736,115377671,115377671,118517741,84171964,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,74195874,115463911,112196064,156246078,174072210],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,3912632,3398221,3398221,3310301,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5401379,3395806,3507463,2467023,2186703]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423392,83182166,115377671,115377671,106844663,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,70469550,115463911,112196064,155523325,174072210],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3398221,3398221,3693535,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5698018,3395806,3507463,2479060,2186703]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016,103311016,103311016,103311016,103311016,103311016,103311016,80996492,115338173,115338173,105424369,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,70016158,115463911,112196064,155435386,174072210],[3821097,3821097,3821097,3821097,3821097,3821097,3821097,4930791,3399327,3399327,3742919,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5734111,3395806,3507463,2480524,2186703]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,115377671,115377671,110799770,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,71732114,115463910,112196064,155768210,174072210],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3398221,3398221,3556013,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5597510,3395806,3507463,2474982,2186703]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549,109588549,109588549,109588549,109588549,109588549,109588549,85404904,121615707,121615707,108289041,98442282,184911853,184911853,184911853,184911853,98442282,98442282,98442282,98442282,70930630,115463910,116874305,155612755,174072210],[3598128,3598128,3598128,3598128,3598128,3598128,3598128,4668597,3223560,3223560,3643313,4026916,2055779,2055779,2055779,2055779,4026916,4026916,4026916,4026916,5661313,3395806,3356316,2477570,2186703]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274,102660273,102660274,102660274,102660274,102660274,102660274,80539507,114687431,114687431,105127411,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,69921362,115463911,112196064,155416999,174072210],[3848606,3848607,3848606,3848606,3848606,3848606,3848606,4957971,3420837,3420837,3753244,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5741657,3395806,3507463,2480830,2186703]⟩]
private theorem success : checkAll pk2_29_29_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_4_0 lg mn ≤ 102762322241026361 := by decide +kernel
theorem cert : Cert pk2_29_29_4_0 ![5000000000000,1490000000000,0,0] 102762322241026361 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_4_0 102762322241026361 ≤ 105180763585106646 := by decide +kernel
end pk2_29_29_4_0_v

namespace pk2_29_29_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166063514816,0,0,511477456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112552665264,15415056272,0,814053265],
![0,0,0,0],
![0,0,0,0],
![1082602449081,24216860435,464939395,0],
![1453328555,56138084286,5861817371,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335939631646,253035196016,0,237854138],
![4094530840596,145820757757,71774743570,1242047909],
![42889165728390,0,0,176186100],
![0,902115226520,33619629954,0],
![21291065628264,0,27860293369,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036500124064,93930174174,17083982241,526508813]
  | some i => match i.val with
    | 1 => ![440665989388,128890493608,17114002705,407818012]
    | 3 => ![440665989388,128890493608,17114002705,407818012]
    | 4 => ![440665989388,128890493608,17114002705,407818012]
    | 5 => ![973291537291,93930174174,17083982241,561267301]
    | 7 => ![1058758848675,95171231865,18101048266,514268738]
    | 9 => ![918162131502,95259754943,17108235391,598050304]
    | 10 => ![1065310007172,99463637110,18897688372,510666278]
    | 12 => ![849986933058,97566692577,20539471255,648346902]
    | 13 => ![1235315277913,93930174174,17083982241,504218915]
    | 15 => ![995932984100,93930174174,17083982241,548816676]
    | 16 => ![966806796405,93941216364,17083982241,565528213]
    | 17 => ![1077041098519,93930174174,17108765073,504218915]
    | 18 => ![1025553111142,93930174174,21052583502,532528461]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,115463911,112196064,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,128831732481,17105228294,135946601,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,115463910,112196064,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,128831732481,17105228294,135946601,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,115463911,112196064,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,115377671,115377671,105740591,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,70117104,115463910,112196064,155454965,174072210],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3398221,3398221,3731924,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5726075,3395806,3507463,2480198,2186703]⟩,
⟨49888,95127639278,14088238595,0,0,0,0,[113136829,113136829,113136829,113136829,113136829,113136829,113136829,87896692,122246649,122246649,109908253,87828830,164975776,164975776,164975776,164975776,87828830,87828830,87828830,87828830,71447521,116697659,113394895,155713011,174072210],[3474753,3474753,3474753,3474753,3474753,3474753,3474753,4528727,3205894,3205894,3587012,4532155,2321646,2321646,2321646,2321646,4532155,4532155,4532155,4532155,5620165,3361262,3465779,2475901,2186703]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947,98112947,98112947,98112946,98112947,98112947,98112947,77346136,110140104,110140104,103052297,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,69258936,115463911,112196064,155288516,174072210],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,3832034,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5801091,3395806,3507463,2482970,2186703]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,110227711,90597406,170176208,170176208,170176208,170176208,90597406,90597406,90597406,90597406,71549499,117631717,114302518,155732791,174072210],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,3575904,4392317,2235041,2235041,2235041,2235041,4392317,4392317,4392317,4392317,5612047,3335109,3434221,2475571,2186703]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,99727843,91308796,181446440,181446440,181446440,181446440,91308796,91308796,91308796,91308796,68197691,118875748,116269492,155082678,174072210],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,3972571,4356386,2097635,2097635,2097635,2097635,4356386,4356386,4356386,4356386,5897420,3300277,3373251,2486398,2186703]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,101145736,115377671,115377671,118517741,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,74195874,115463910,112196064,156246078,174072210],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,3912632,3398221,3398221,3310301,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5401379,3395806,3507463,2467023,2186703]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423392,83182166,115377671,115377671,106844663,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,70469550,115463911,112196064,155523325,174072210],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3398221,3398221,3693535,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5698018,3395806,3507463,2479060,2186703]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016,103311016,103311016,103311016,103311016,103311016,103311016,80996492,115338173,115338173,105424369,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,70016158,115463911,112196064,155435386,174072210],[3821097,3821097,3821097,3821097,3821097,3821097,3821097,4930791,3399327,3399327,3742919,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5734111,3395806,3507463,2480524,2186703]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,115377671,115377671,110799770,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,71732114,115463911,112196064,155768210,174072210],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3398221,3398221,3556013,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5597510,3395806,3507463,2474982,2186703]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549,109588549,109588549,109588549,109588549,109588549,109588549,85404904,121615707,121615707,108289041,98442282,184911853,184911853,184911853,184911853,98442282,98442282,98442282,98442282,70930630,115463910,116874305,155612755,174072210],[3598128,3598128,3598128,3598128,3598128,3598128,3598128,4668597,3223560,3223560,3643313,4026916,2055779,2055779,2055779,2055779,4026916,4026916,4026916,4026916,5661313,3395806,3356316,2477570,2186703]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329,110758329,110758329,110758329,110758329,110758329,110758329,86226384,115377671,115377671,108822855,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,71101036,115463910,112196064,155645807,174072210],[3557454,3557454,3557454,3557454,3557454,3557454,3557454,4619739,3398221,3398221,3624752,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5647747,3395806,3507463,2477020,2186703]⟩]
private theorem success : checkAll pk2_29_29_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_5_0 lg mn ≤ 101875831108509086 := by decide +kernel
theorem cert : Cert pk2_29_29_5_0 ![5000000000000,1490000000000,0,0] 101875831108509086 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_5_0 101875831108509086 ≤ 104265671228852904 := by decide +kernel
end pk2_29_29_5_0_v

namespace pk2_29_29_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487537450308,0,0,378990863],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,2833991865,0,68152277],
![0,0,0,0],
![0,0,0,0],
![399708851211,39895528223,0,92927720],
![0,17411222471,5631132587,630714234],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2574005243725,418483205973,0,1822179491],
![3492077870854,0,63221417312,0],
![43752279099431,0,0,162477195],
![0,704738208362,41906780398,0],
![21292518956821,203550161942,27065628801,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394949450018,103759036623,18840446802,512841507]
  | some i => match i.val with
    | 1 => ![440665661628,121107578497,18870467269,406539159]
    | 3 => ![415912303650,121569265734,18870467269,431080132]
    | 4 => ![415912303650,121569265734,18870467269,431080132]
    | 5 => ![1429990699131,104168242352,18840446802,499270073]
    | 7 => ![1449444259376,104212280509,18840446802,498334255]
    | 9 => ![1330449479379,103856770169,18840446802,539825035]
    | 10 => ![1564997115511,106308830613,18840446802,465947494]
    | 12 => ![1441015652904,104682095268,20706842344,495555488]
    | 13 => ![1851309405266,103955584290,18840446802,503788880]
    | 15 => ![1486145527966,105058604088,18840446802,480350381]
    | 16 => ![1652244519836,108078261900,19890762984,429036269]
    | 17 => ![1605330421926,107051226947,19325993824,441436514]
    | 18 => ![1737176404179,109937575131,25003234825,406593073]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,64753350,78418656,107964386,107964386,107964386,107964386,78418656,78418656,78418656,78418656,60738826,103705392,103364560,154422962,174072210],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,6219658,5103367,3654601,3654601,3654601,3654601,5103367,5103367,5103367,5103367,6644697,3804426,3818834,2497384,2186703]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,103358206,103364560,154348225,174072210],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3819102,3818834,2498629,2186703]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,103358206,103364560,154348225,174072210],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3819102,3818834,2498629,2186703]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,107308320,116263772,116263772,89222161,87986220,148761661,148761661,148761661,148761661,87986220,87986220,87986220,87986220,68549854,104718748,103364560,155937980,174072210],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3677413,3373411,3373411,4461779,4524205,2591663,2591663,2591663,2591663,4524205,4524205,4524205,4524205,5865454,3767454,3818834,2472154,2186703]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592,116489592,116489592,116489592,116489592,116489592,116489592,108768140,117845422,117845422,90170781,87986220,150343311,150343311,150343311,150343311,87986220,87986220,87986220,87986220,68852676,104802891,103364560,155996715,174072210],[3367088,3367088,3367088,3367088,3367088,3367088,3367088,3626654,3329125,3329125,4413866,4524205,2565324,2565324,2565324,2565324,4524205,4524205,4524205,4524205,5837967,3764528,3818834,2471176,2186703]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,84368205,87986221,140668575,140668575,140668575,140668575,87986221,87986221,87986221,87986221,67000355,104123620,103364560,155637441,174072210],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,4730256,4524205,2759750,2759750,2759750,2759750,4524205,4524205,4524205,4524205,6006101,3788147,3818834,2477159,2186703]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,117439392,127240336,127240336,95805530,87986220,159738225,159738225,159738225,159738225,87986220,87986220,87986220,87986220,70651422,106375178,103364560,156345597,174072210],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3340494,3066073,3066073,4138381,4524205,2408868,2408868,2408868,2408868,4524205,4524205,4524205,4524205,5683540,3709859,3818834,2465366,2186703]⟩,
⟨51784,104634224238,12539291313,0,0,0,0,[117160142,117160142,117160142,117160142,117160142,117160142,117160142,108135645,117160142,117160142,89759773,94698049,149658031,149658031,149658031,149658031,94698049,94698049,94698049,94698049,68721472,105700562,105564900,155971267,174072210],[3348313,3348313,3348313,3348313,3348313,3348313,3348313,3648646,3348313,3348313,4434625,4185199,2576736,2576736,2576736,2576736,4185199,4185199,4185199,4185199,5849876,3733316,3738033,2471600,2186703]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299,115173299,115173299,115173299,115173299,115173299,115173299,106519812,127240336,127240336,109767061,87986220,165271414,165271414,165271414,165271414,87986220,87986220,87986220,87986220,75108275,104312424,103364560,157210043,174072210],[3403943,3403943,3403943,3403943,3403943,3403943,3403943,3704830,3066073,3066073,3591921,4524205,2316722,2316722,2316722,2316722,4524205,4524205,4524205,4524205,5332362,3781582,3818834,2450970,2186703]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,111522264,120829392,120829392,91960464,87986220,153327281,153327281,153327281,153327281,87986220,87986220,87986220,87986220,69423985,106375178,103364560,156107525,174072210],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3530892,3245576,3245576,4323471,4524205,2515631,2515631,2515631,2515631,4524205,4524205,4524205,4524205,5786110,3709859,3818834,2469331,2186703]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876,134333876,134333876,134333876,134333876,134333876,134333876,123986537,134333876,134333876,100059992,91762637,166831765,166831765,166831765,166831765,91762637,91762637,91762637,91762637,72009548,107649261,104602583,156609018,174072210],[2898863,2898863,2898863,2898863,2898863,2898863,2898863,3157178,2898863,2898863,3958530,4333463,2290737,2290737,2290737,2290737,4333463,4333463,4333463,4333463,5575424,3665558,3771493,2460979,2186703]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519585,130519585,130519585,130519585,130519585,130519585,120466049,130519585,130519585,97772310,89732007,163017473,163017473,163017473,163017473,89732007,89732007,89732007,89732007,71279265,106964169,103936882,156467373,174072210],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3255749,2982626,2982626,4055239,4436027,2354258,2354258,2354258,2354258,4436027,4436027,4436027,4436027,5633559,3689379,3794640,2463338,2186703]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,104201542,110145735,173737043,173737043,173737043,173737043,110145735,110145735,110145735,110145735,73331629,113851325,110629118,156865447,174072210],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,3785437,3578754,2190751,2190751,2190751,2190751,3578754,3578754,3578754,3578754,5470178,3449909,3561947,2456709,2186703]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793,113414793,113414793,113414793,113414793,113414793,113414793,103936882,113414793,113414793,87513441,87986220,145912682,145912682,145912682,145912682,87986220,87986220,87986220,87986220,68004390,103936882,103364560,155832182,174072210],[3465088,3465088,3465088,3465088,3465088,3465088,3465088,3794640,3465088,3465088,4548084,4524205,2644588,2644588,2644588,2644588,4524205,4524205,4524205,4524205,5914966,3794640,3818834,2473916,2186703]⟩]
private theorem success : checkAll pk2_29_29_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_8_0 lg mn ≤ 106213224297042708 := by decide +kernel
theorem cert : Cert pk2_29_29_8_0 ![5000000000000,1490000000000,0,0] 106213224297042708 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_8_0 106213224297042708 ≤ 108628177574397299 := by decide +kernel
end pk2_29_29_8_0_v

namespace pk2_29_29_9_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487537450308,0,0,378990863],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68152277],
![0,691035378,0,0],
![0,0,0,0],
![0,0,0,0],
![399708851211,56899913190,5631132587,723641952],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2574005243724,310725655237,0,339547535],
![3492077870854,107757550738,63221417312,1645109151],
![43752279099431,0,0,0],
![0,908288370303,41906780398,0],
![21292518956821,0,27065628801,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1281788916445,106308830613,18840446802,560184342]
  | some i => match i.val with
    | 1 => ![440665661629,121107578497,18870467269,406539159]
    | 3 => ![415912303651,121107578497,18870467269,431080132]
    | 4 => ![415912303651,121107578497,18870467269,431080132]
    | 5 => ![1429990699132,106308830613,18840446802,499270619]
    | 7 => ![1449444259377,106308830613,18840446802,492715719]
    | 9 => ![1330449479380,106308830613,18840446802,539825035]
    | 10 => ![1564997115512,106308830613,18840446802,465947494]
    | 12 => ![1379958930965,107231889256,21754865155,519110369]
    | 13 => ![1851309405267,106308830613,18840446802,465947494]
    | 15 => ![1486145527967,106308830613,18840446802,480350381]
    | 16 => ![1652244519837,108251780641,19890762984,429036269]
    | 17 => ![1605330421927,107051226947,19325993824,441436514]
    | 18 => ![1737176404180,109937575131,23377823480,406593073]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,64753350,78418656,107964386,107964386,107964386,107964386,78418656,78418656,78418656,78418656,60738826,103705392,103364560,154422962,174072210],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,6219658,5103367,3654601,3654601,3654601,3654601,5103367,5103367,5103367,5103367,6644697,3804426,3818834,2497384,2186703]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,103358206,103364560,154348225,174072210],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3819102,3818834,2498629,2186703]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,63546279,76956848,105951815,105951815,105951815,105951815,76956849,76956849,76956849,76956849,60353500,103358206,103364560,154348225,174072210],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3819102,3818834,2498629,2186703]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,107308320,116263772,116263772,89222161,87986220,148761661,148761661,148761661,148761661,87986220,87986220,87986220,87986220,68549854,103936882,103364560,155937980,174072210],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3677413,3373411,3373411,4461779,4524205,2591663,2591663,2591663,2591663,4524205,4524205,4524205,4524205,5865454,3794640,3818834,2472154,2186703]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422,117845422,117845422,117845422,117845422,117845422,117845422,108768140,117845422,117845422,90170781,87986220,150343311,150343311,150343311,150343311,87986220,87986220,87986220,87986220,68852676,103936882,103364560,155996715,174072210],[3329125,3329125,3329125,3329125,3329125,3329125,3329125,3626654,3329125,3329125,4413866,4524205,2565324,2565324,2565324,2565324,4524205,4524205,4524205,4524205,5837967,3794640,3818834,2471176,2186703]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,84368205,87986220,140668575,140668575,140668575,140668575,87986220,87986220,87986220,87986220,67000355,103936882,103364560,155637441,174072210],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,4730256,4524205,2759750,2759750,2759750,2759750,4524205,4524205,4524205,4524205,6006101,3794640,3818834,2477159,2186703]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,109283336,127240336,127240336,95805530,87986220,159738225,159738225,159738225,159738225,87986220,87986220,87986220,87986220,70651422,103936882,103364560,156345597,174072210],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3608741,3066073,3066073,4138381,4524205,2408868,2408868,2408868,2408868,4524205,4524205,4524205,4524205,5683540,3794640,3818834,2465366,2186703]⟩,
⟨51784,107182871207,11970633882,0,0,0,0,[112196002,112196002,112196002,112196002,112196002,112196002,112196002,103553878,112196002,112196002,86782452,94698049,144693891,144693891,144693891,144693891,94698049,94698049,94698049,94698049,67771040,105700562,106800220,155786922,174072210],[3507466,3507466,3507466,3507466,3507466,3507466,3507466,3810831,3507466,3507466,4586666,4185199,2671353,2671353,2671353,2671353,4185199,4185199,4185199,4185199,5936147,3733316,3695080,2474670,2186703]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,109283336,127240336,127240336,109767061,87986220,165271414,165271414,165271414,165271414,87986220,87986220,87986220,87986220,75108275,103936882,103364560,157210043,174072210],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3608741,3066073,3066073,3591921,4524205,2316722,2316722,2316722,2316722,4524205,4524205,4524205,4524205,5332362,3794640,3818834,2450970,2186703]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,109283336,120829392,120829392,91960464,87986220,153327281,153327281,153327281,153327281,87986220,87986220,87986220,87986220,69423985,103936882,103364560,156107525,174072210],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3608741,3245576,3245576,4323471,4524205,2515631,2515631,2515631,2515631,4524205,4524205,4524205,4524205,5786110,3794640,3818834,2469331,2186703]⟩,
⟨48940,108202303795,11695705689,0,0,0,0,[134333876,134333876,134333876,134333876,134333876,134333876,134333876,123986537,134333876,134333876,100059992,91762637,166831765,166831765,166831765,166831765,91762637,91762637,91762637,91762637,72009548,107649261,104602583,156609018,174072210],[2898863,2898863,2898863,2898863,2898863,2898863,2898863,3157178,2898863,2898863,3958530,4333463,2290737,2290737,2290737,2290737,4333463,4333463,4333463,4333463,5575424,3665558,3771493,2460979,2186703]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519585,130519585,130519585,130519585,130519585,130519585,116942536,130519585,130519585,97772310,89732007,163017473,163017473,163017473,163017473,89732007,89732007,89732007,89732007,71279265,105355372,103936882,156467373,174072210],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3354406,2982626,2982626,4055239,4436027,2354258,2354258,2354258,2354258,4436027,4436027,4436027,4436027,5633559,3745318,3794640,2463338,2186703]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,104201542,104301572,173737043,173737043,173737043,173737043,104301572,104301572,104301572,104301572,73331629,110870295,108713225,156865447,174072210],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,3785437,3781959,2190751,2190751,2190751,2190751,3781959,3781959,3781959,3781959,5470178,3553561,3628564,2456709,2186703]⟩,
⟨45067,106260227800,11520359996,0,0,0,0,[104214393,104214393,104214393,104214393,104214393,104214393,104214393,96187069,104214393,104214393,81995356,87986220,136712282,136712282,136712282,136712282,87986220,87986220,87986220,87986220,66242885,103936882,103364560,155490523,174072210],[3784990,3784990,3784990,3784990,3784990,3784990,3784990,4122252,3784990,3784990,4871383,4524205,2846632,2846632,2846632,2846632,4524205,4524205,4524205,4524205,6074856,3794640,3818834,2479606,2186703]⟩]
private theorem success : checkAll pk2_29_29_9_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_9_0 lg mn ≤ 105898768793822314 := by decide +kernel
theorem cert : Cert pk2_29_29_9_0 ![5000000000000,1490000000000,0,0] 105898768793822314 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_9_0 105898768793822314 ≤ 108285118297646427 := by decide +kernel
end pk2_29_29_9_0_v

namespace pk2_29_4_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487537450308,0,0,378990863],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,750135479,0,68152277],
![0,0,0,0],
![0,0,0,0],
![1498113639261,26404687121,8881651439,574922037],
![3559578578,73119018951,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,139570,0,0],
![0,0,0,0],
![0,0,0,0],
![1902756049677,426054485484,0,343667195],
![6102981255730,0,77137748775,1085649299],
![42451190241639,0,0,159090973],
![0,858055067835,53098350585,0],
![21975229010963,0,3949794324,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1496927177523,117192194180,18867165990,476717862]
  | some i => match i.val with
    | 1 => ![440665796023,121107578497,18870467269,406539159]
    | 3 => ![415912069844,121107578497,18870467269,431080132]
    | 4 => ![415912069844,121107578497,18870467269,431080132]
    | 5 => ![1429990502317,106308830613,18840446277,499270035]
    | 7 => ![1449444062561,106308830613,18840446277,492715719]
    | 9 => ![1330449282563,106308830613,18840446277,539825035]
    | 10 => ![1564997249905,106308830613,18840446277,461950857]
    | 12 => ![1402062297551,106308830613,21487567744,509862424]
    | 13 => ![1564997249905,106308830613,18840446277,461950857]
    | 15 => ![1486145662360,106308830613,18840446277,480350381]
    | 16 => ![1652244323022,108163450855,19890762459,429036269]
    | 17 => ![1605330556320,107051226947,19325993298,441437102]
    | 18 => ![1737176245273,109937575131,25003245153,406593073]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,118315194,89557786,187224499,187224499,187224499,187224499,89557786,89557786,89557786,89557786,67388104,127199363,123599381,159667295,179897305],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,3315972,4444827,2027847,2027847,2027847,2027847,4444827,4444827,4444827,4444827,5970905,3067220,3168018,2410049,2116346]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,117108122,88645417,187224499,187224499,187224499,187224499,88645417,88644102,88644102,88644102,67002778,127199362,123599381,159592557,179897305],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,3349769,4490910,2027847,2027847,2027847,2027847,4490910,4490976,4490976,4490976,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,117108122,88645417,187224499,187224499,187224499,187224499,88645417,88644102,88644102,88644102,67002779,127199363,123599381,159592557,179897305],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,3349769,4490910,2027847,2027847,2027847,2027847,4490910,4490976,4490976,4490976,6005881,3067220,3168018,2411294,2116346]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,107308320,116263772,116263772,142784005,99674511,187224499,187224499,187224499,187224499,99674511,99673475,99673475,99673475,75199132,127199363,123599381,161182312,179897305],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3677413,3373411,3373411,2713295,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5326077,3067220,3168018,2384819,2116346]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422,117845422,117845422,117845422,117845422,117845422,117845422,108768140,117845422,117845422,143732625,99674511,187224499,170456466,187224499,187224499,99674511,99673474,99673474,99673474,75501954,127199362,123599381,161241047,179897305],[3329125,3329125,3329125,3329125,3329125,3329125,3329125,3626654,3329125,3329125,2692463,3974826,2027847,2230374,2027847,2027847,3974826,3974869,3974869,3974869,5305130,3067220,3168018,2383841,2116346]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,137930049,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,73649633,127199362,123599381,160881773,179897305],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,2819889,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5444863,3067220,3168018,2389824,2116346]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,110060000,127240336,127240336,149367373,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,77300700,127199363,123599381,161589930,179897305],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3581736,3066073,3066073,2581576,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5180701,3067220,3168018,2378031,2116346]⟩,
⟨51784,106260227800,12176495281,0,0,0,0,[113993085,113993085,113993085,113993085,113993085,113993085,113993085,105212537,113993085,113993085,141422125,107048402,205104556,205104556,205104556,205104556,107048402,107048402,107048402,107048402,74764387,127199362,126719957,161097990,179897305],[3444980,3444980,3444980,3444980,3444980,3444980,3444980,3750284,3444980,3444980,2743202,3686450,1820267,1820267,1820267,1820267,3686450,3686450,3686450,3686450,5356151,3067220,3080644,2386223,2116346]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240337,127240337,127240337,127240337,127240337,127240337,127240337,110060000,127240337,127240337,149367373,99674511,187224499,187224499,187224499,187224499,99674511,99673475,99673475,99673475,77300700,127199363,123599381,161589930,179897305],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3581736,3066073,3066073,2581576,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5180701,3067220,3168018,2378031,2116346]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,110060000,120829392,120829392,145522308,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,76073263,127199363,123599381,161351858,179897305],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3581736,3245576,3245576,2653161,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5265609,3067220,3168018,2381996,2116346]⟩,
⟨48940,108114013745,11714070992,0,0,0,0,[134333876,134333876,134333876,134333876,134333876,134333876,134333876,123986537,134333876,134333876,153621836,103449891,194318038,194318038,194318038,194318038,103449891,103449891,103449891,103449891,78658826,128473445,124837404,161853350,179897305],[2898863,2898863,2898863,2898863,2898863,2898863,2898863,3157178,2898863,2898863,2510726,3815226,1942170,1942170,1942170,1942170,3815226,3815226,3815226,3815226,5086753,3031547,3133354,2373644,2116346]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519585,130519585,130519585,130519585,130519585,130519585,117297946,130519585,130519585,151334154,101419261,190503747,190503747,190503747,190503747,101419261,101419261,101419261,101419261,77928543,127788354,124171702,161711706,179897305],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3344454,2982626,2982626,2548823,3901069,1988239,1988239,1988239,1988239,3901069,3901069,3901069,3901069,5137270,3050729,3151993,2376003,2116346]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,157763386,119417795,228848452,228848452,228848452,228848452,119417795,119417795,119417795,119417795,79980907,131002416,130863938,162109780,179897305],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,2441755,3285100,1624733,1624733,1624733,1624733,3285100,3285100,3285100,3285100,4995298,2972023,2975064,2369374,2116346]⟩,
⟨57995,117138695508,18857591365,0,0,0,0,[121705977,121705977,121705977,121705977,121705977,121705977,121705977,112331328,121705977,121705977,146048054,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,76241094,127199363,123599381,161384410,179897305],[3221032,3221032,3221032,3221032,3221032,3221032,3221032,3502760,3221032,3221032,2641615,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5254000,3067220,3168018,2381453,2116346]⟩]
private theorem success : checkAll pk2_29_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_4_0_0 lg mn ≤ 113968804572134207 := by decide +kernel
theorem cert : Cert pk2_29_4_0_0 ![5000000000000,1490000000000,0,0] 113968804572134207 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_4_0_0 113968804572134207 ≤ 116430684651371602 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166063514817,0,0,511477456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112552665264,17890810611,0,192358046],
![0,0,0,0],
![0,0,0,0],
![1606546206032,22050395435,7306848248,0],
![3040779159,76572130244,0,477097207],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,1468485,0,0],
![0,0,0,0],
![0,0,0,0],
![1978491067401,423372698517,0,322685559],
![6102981255730,0,79947095558,1000115120],
![42451190241639,0,0,128235581],
![0,858055067835,28266987178,0],
![21975747810378,0,28781157733,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1038307665937,116066489684,19079638067,525518818]
  | some i => match i.val with
    | 1 => ![440665755580,126577855661,17635923676,407818012]
    | 3 => ![440665755580,126577855661,17635923676,407818012]
    | 4 => ![440665755580,126577855661,17635923676,407818012]
    | 5 => ![973291340476,92784000604,17605902683,566016316]
    | 7 => ![1068249290175,93729128908,18700677335,535367681]
    | 9 => ![918161934686,92784000604,17630156360,598050304]
    | 10 => ![1065309961978,96244548175,19610100580,510669595]
    | 12 => ![849986699251,95090938237,21087390530,648346902]
    | 13 => ![1234691414562,92784000604,17605902683,566016316]
    | 15 => ![995932787284,92784000604,17605902683,566016316]
    | 16 => ![942043427967,92784000604,17605902683,582083985]
    | 17 => ![1077041232912,93930174174,17605902683,566016316]
    | 18 => ![1044552624333,93187253117,21190504879,522083911]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126520134869,17626914479,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,113415033,85852779,168250965,168250965,168250965,168250965,85852779,85848646,85848646,85848646,67002779,127199362,123599381,159592557,179897305],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,3465079,4641959,2267103,2267103,2267103,2267103,4641959,4642205,4642205,4642205,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,126520134869,17626914479,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,113415033,85852779,168250965,168250965,168250965,168250965,85852779,85848646,85848646,85848646,67002779,127199362,123599381,159592557,179897305],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,3465079,4641959,2267103,2267103,2267103,2267103,4641959,4642205,4642205,4642205,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,126520134869,17626914479,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,113415033,85852779,168250965,168250965,168250965,168250965,85852779,85848646,85848646,85848646,67002779,127199362,123599381,159592557,179897305],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,3465079,4641959,2267103,2267103,2267103,2267103,4641959,4642205,4642205,4642205,6005881,3067220,3168018,2411294,2116346]⟩,
⟨53888,92741481908,16797252098,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,116031130,116031130,131289819,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,72708836,127199362,123599381,160699297,179897305],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3379925,3379925,2965711,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5519757,3067220,3168018,2392863,2116346]⟩,
⟨49888,93686185048,14400526970,0,0,0,0,[114150983,114150983,114150983,114150983,114150983,114150983,114150983,88608884,126178141,126178141,135920277,93509867,175646911,175646911,175646911,175646911,93509867,93509867,93509867,93509867,74186989,128527761,124890182,160985998,179897305],[3439490,3439490,3439490,3439490,3439490,3439490,3439490,4492755,3095814,3095814,2864025,4245212,2167683,2167683,2167683,2167683,4245212,4245212,4245212,4245212,5402086,3030026,3131876,2388088,2116346]⟩,
⟨53272,92741481908,17621192767,0,0,0,0,[98112947,98112947,98112947,98112946,98112947,98112947,98112947,77346136,110140104,110140104,128601524,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,71850668,127199362,123599381,160532848,179897305],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,3027961,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5588072,3067220,3168018,2395635,2116346]⟩,
⟨58946,96200472759,19600232660,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,135776939,96682810,181606900,181606900,181606900,181606900,96682810,96682810,96682810,96682810,74141231,129598244,125930369,160977123,179897305],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,2867172,4101296,2095697,2095697,2095697,2095697,4101296,4101296,4101296,4101296,5405729,3002859,3102752,2388236,2116346]⟩,
⟨51784,95047381770,14678320093,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,125277070,94827526,191766102,191766102,191766102,191766102,94827526,94827526,94827526,94827526,70789423,129905821,127703437,160327010,179897305],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,3121044,4179725,1972992,1972992,1972992,1972992,4179725,4179725,4179725,4179725,5672554,2996104,3053107,2399063,2116346]⟩,
⟨46746,92741481908,12537309214,0,0,0,0,[109734414,109734414,109734414,109734414,109734414,109734414,109734414,101098907,118902578,118902578,144036538,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,76777892,127199362,123599381,161488527,179897305],[3593056,3593056,3593056,3593056,3593056,3593056,3593056,3914611,3299526,3299526,2685789,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5216867,3067220,3168018,2379720,2116346]⟩,
⟨49416,92741481908,14416825078,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423392,83182166,118450550,118450550,132393890,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,73061282,127199362,123599381,160767657,179897305],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3312182,3312182,2941465,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5491700,3067220,3168018,2391724,2116346]⟩,
⟨48940,92741481908,14911726971,0,0,0,0,[100664875,100664875,100664875,100664875,100664875,100664875,100664875,79138234,112692032,112692032,129766064,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,72222417,127199362,123599381,160604952,179897305],[3932959,3932959,3932959,3932959,3932959,3932959,3932959,5053590,3490218,3490218,2999173,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5558479,3067220,3168018,2394434,2116346]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,118902578,118902578,136348997,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,74323846,127199362,123599381,161012543,179897305],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3299526,3299526,2854610,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5391192,3067220,3168018,2387646,2116346]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806,111618806,111618806,111618806,111618806,111618806,111618806,86830657,123645964,123645964,134764751,102009153,192463001,192463001,192463001,192463001,102009153,102009153,102009153,102009153,73818117,127766143,127766143,160914452,179897305],[3527535,3527535,3527535,3527535,3527535,3527535,3527535,4583799,3166714,3166714,2889400,3876132,1964575,1964575,1964575,1964575,3876132,3876132,3876132,3876132,5431451,3051351,3051351,2389280,2116346]⟩,
⟨57995,116013497408,19069967861,0,0,0,0,[110951457,110951457,110951457,110951457,110951457,110951457,110951457,86362010,122978615,122978615,134460215,94775207,178023700,178023700,178023700,178023700,94775207,94775207,94775207,94775207,73720902,128954660,125304999,160895597,179897305],[3550739,3550739,3550739,3550739,3550739,3550739,3550739,4611672,3185399,3185399,2896088,4181937,2138976,2138976,2138976,2138976,4181937,4181937,4181937,4181937,5439190,3018073,3120262,2389594,2116346]⟩]
private theorem success : checkAll pk2_29_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_4_4_0 lg mn ≤ 108956512687593844 := by decide +kernel
theorem cert : Cert pk2_29_4_4_0 ![5000000000000,1490000000000,0,0] 108956512687593844 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_4_4_0 108956512687593844 ≤ 111418633997591826 := by decide +kernel
end pk2_29_4_4_0_v

namespace pk2_29_5_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487537450308,0,0,378990863],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68152277],
![0,2833991865,0,0],
![0,0,0,0],
![0,0,0,0],
![1498113639261,26674077058,3276275267,574922037],
![3559578578,73315566618,5605376173,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,138579,0,0],
![0,0,0,0],
![0,0,0,0],
![1902756049677,228240252479,77137748775,1588407463],
![6102981255730,197814233006,0,0],
![0,0,0,0],
![42451190241639,641331519473,53098350585,0],
![21975229010963,216723548364,3949794323,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394949584412,103759036623,18840446277,512838415]
  | some i => match i.val with
    | 1 => ![440665796023,121107578497,18870467269,406539159]
    | 3 => ![415912069844,121107578497,18870467269,431080132]
    | 4 => ![415912069844,121107578497,18870467269,431080132]
    | 5 => ![1429990502317,104168242352,18840446277,499270035]
    | 7 => ![1449444062561,104212280509,18840446277,498334255]
    | 9 => ![1330449282563,103856770169,18840446277,539825035]
    | 10 => ![1564997249905,106308830613,18840446277,461950857]
    | 12 => ![1446900046280,104436349511,20945310195,493572877]
    | 13 => ![1851309539660,103955584290,18840446277,503788880]
    | 15 => ![1486145662360,105058604088,18840446277,480350381]
    | 16 => ![1652244323022,108078261900,19890762459,429036269]
    | 17 => ![1605330556320,107051226947,19325993298,441436675]
    | 18 => ![1737176245273,109937575131,24331519474,406593073]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,118315194,89557786,187224499,187224499,187224499,187224499,89557786,89557786,89557786,89557786,67388104,127199362,123599381,159667295,179897305],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,3315972,4444827,2027847,2027847,2027847,2027847,4444827,4444827,4444827,4444827,5970905,3067220,3168018,2410049,2116346]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,117108122,88645417,187224499,187224499,187224499,187224499,88645417,88644102,88644102,88644102,67002779,127199362,123599381,159592557,179897305],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,3349769,4490910,2027847,2027847,2027847,2027847,4490910,4490976,4490976,4490976,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,117108122,88645417,187224499,187224499,187224499,187224499,88645417,88644102,88644102,88644102,67002778,127199362,123599381,159592557,179897305],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,3349769,4490910,2027847,2027847,2027847,2027847,4490910,4490976,4490976,4490976,6005881,3067220,3168018,2411294,2116346]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,107308320,116263772,116263772,142784005,99674511,187224499,187224499,187224499,187224499,99674511,99673475,99673475,99673475,75199132,127199362,123599381,161182312,179897305],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3677413,3373411,3373411,2713295,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5326077,3067220,3168018,2384819,2116346]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592,116489592,116489592,116489592,116489592,116489592,116489592,108768140,117845422,117845422,143732625,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,75501954,127199362,123599381,161241047,179897305],[3367088,3367088,3367088,3367088,3367088,3367088,3367088,3626654,3329125,3329125,2692463,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5305130,3067220,3168018,2383841,2116346]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,137930049,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,73649633,127199362,123599381,160881773,179897305],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,2819889,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5444863,3067220,3168018,2389824,2116346]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,117439392,127240336,127240336,149367373,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,77300700,127199362,123599381,161589930,179897305],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3340494,3066073,3066073,2581576,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5180701,3067220,3168018,2378031,2116346]⟩,
⟨51784,104388589030,12594097761,0,0,0,0,[117638579,117638579,117638579,117638579,117638579,117638579,117638579,108577229,117638579,117638579,143608567,107242667,201442306,201442306,201442306,201442306,107242667,107242667,107242667,107242667,75462352,128151340,126080790,161233366,179897305],[3334917,3334917,3334917,3334917,3334917,3334917,3334917,3633292,3334917,3334917,2695187,3679696,1856121,1856121,1856121,1856121,3679696,3679696,3679696,3679696,5307869,3040566,3098540,2383969,2116346]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299,115173299,115173299,115173299,115173299,115173299,115173299,106519812,127240337,127240337,149367373,99674511,187224499,187224499,187224499,187224499,99674511,99673475,99673475,99673475,81757553,127199362,123599381,162454376,179897305],[3403943,3403943,3403943,3403943,3403943,3403943,3403943,3704830,3066073,3066073,2581576,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,4885526,3067220,3168018,2363635,2116346]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,111522264,120829392,120829392,145522308,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,76073263,127199362,123599381,161351858,179897305],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3530892,3245576,3245576,2653161,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5265609,3067220,3168018,2381996,2116346]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876,134333876,134333876,134333876,134333876,134333876,134333876,123986537,134333876,134333876,153621836,103449891,194318038,194318038,194318038,194318038,103449891,103449891,103449891,103449891,78658826,128473445,124837404,161853350,179897305],[2898863,2898863,2898863,2898863,2898863,2898863,2898863,3157178,2898863,2898863,2510726,3815226,1942170,1942170,1942170,1942170,3815226,3815226,3815226,3815226,5086753,3031547,3133354,2373644,2116346]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519585,130519585,130519585,130519585,130519585,130519585,120466049,130519585,130519585,151334154,101419261,190503747,190503747,190503747,190503747,101419261,101419261,101419261,101419261,77928543,127788354,124171702,161711706,179897305],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3255749,2982626,2982626,2548823,3901069,1988239,1988239,1988239,1988239,3901069,3901069,3901069,3901069,5137270,3050729,3151993,2376003,2116346]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,157763386,119417795,224311804,224311804,224311804,224311804,119417795,119417795,119417795,119417795,79980907,133117773,130072165,162109780,179897305],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,2441755,3285100,1662092,1662092,1662092,1662092,3285100,3285100,3285100,3285100,4995298,2925569,2992451,2369374,2116346]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793,113414793,113414793,113414793,113414793,113414793,113414793,103936882,113414793,113414793,141075285,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,74653668,127199362,123599381,161076515,179897305],[3465088,3465088,3465088,3465088,3465088,3465088,3465088,3794640,3465088,3465088,2750819,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5364936,3067220,3168018,2386581,2116346]⟩]
private theorem success : checkAll pk2_29_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_5_0_0 lg mn ≤ 112284306058238445 := by decide +kernel
theorem cert : Cert pk2_29_5_0_0 ![5000000000000,1490000000000,0,0] 112284306058238445 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_5_0_0 112284306058238445 ≤ 114674357429108269 := by decide +kernel
end pk2_29_5_0_0_v

namespace pk2_29_5_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166063514817,0,0,511477456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,192358046],
![112552665264,15415056272,0,0],
![0,0,0,0],
![0,0,0,0],
![1606546206032,23382687383,4247926810,0],
![3019657231,76569419065,3580842409,538894655],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,1468485,0,0],
![0,0,0,0],
![0,0,0,0],
![1978491067401,221624716841,0,1291945286],
![6102981255730,201747981677,79947095558,0],
![0,0,0,159090973],
![42451190241639,858055067835,28268540388,0],
![21975768932306,0,28779604521,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960716991031,103010857127,17107905943,569599601]
  | some i => match i.val with
    | 1 => ![440665755580,128890493608,17114002705,407817864]
    | 3 => ![440665755580,128890493608,17114002705,407818012]
    | 4 => ![440665755580,128890493608,17114002705,407818012]
    | 5 => ![973291340476,93930174174,17083981714,561267301]
    | 7 => ![1042947902452,95160511487,18509219825,522963210]
    | 9 => ![918161934686,95259754943,17108235391,598050304]
    | 10 => ![1065309961978,99463637110,18897688372,510666278]
    | 12 => ![849986699251,97566692577,20539485327,648346902]
    | 13 => ![1235315412306,93930174174,17083981714,504218870]
    | 15 => ![995932787284,93930174174,17083981714,548816676]
    | 16 => ![966806599589,93941216364,17083981714,565528213]
    | 17 => ![1077041232912,93930174174,17108765073,504218870]
    | 18 => ![1025553277515,93930174174,20347518267,532528461]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833847,64833847,64833847,64833847,64833847,64833847,64833847,53975814,76861004,76861004,113415033,85852779,168250965,168250965,168250965,168250965,85852779,85848647,85848647,85848647,67002779,127199362,123599381,159592557,179897305],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,3465079,4641959,2267103,2267103,2267103,2267103,4641959,4642205,4642205,4642205,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,113415033,85852779,168250965,168250965,168250965,168250965,85852779,85848646,85848646,85848646,67002779,127199362,123599381,159592557,179897305],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,3465079,4641959,2267103,2267103,2267103,2267103,4641959,4642205,4642205,4642205,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,113415033,85852779,168250965,168250965,168250965,168250965,85852779,85848646,85848646,85848646,67002779,127199362,123599381,159592557,179897305],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,3465079,4641959,2267103,2267103,2267103,2267103,4641959,4642205,4642205,4642205,6005881,3067220,3168018,2411294,2116346]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,115377671,115377671,131289819,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,72708836,127199362,123599381,160699297,179897305],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3398221,3398221,2965711,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5519757,3067220,3168018,2392863,2116346]⟩,
⟨49888,95116923723,14090560100,0,0,0,0,[111447301,111447301,111447301,111447301,111447301,111447301,111447301,86710217,123474458,123474458,134686486,94698049,177878768,177878768,177878768,177878768,94698049,94698049,94698049,94698049,73793133,128928628,125279705,160909606,179897305],[3533498,3533498,3533498,3533498,3533498,3533498,3533498,4590962,3171516,3171516,2891119,4185199,2140726,2140726,2140726,2140726,4185199,4185199,4185199,4185199,5433440,3018802,3120970,2389361,2116346]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947,98112947,98112946,98112947,98112947,98112947,98112947,77346136,110140104,110140104,128601524,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,71850668,127199362,123599381,160532848,179897305],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,3027961,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5588072,3067220,3168018,2395635,2116346]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,135776939,95997898,180320376,180320376,180320376,180320376,95997898,95997898,95997898,95997898,74141231,129367169,125705834,160977123,179897305],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,2867172,4130249,2111236,2111236,2111236,2111236,4130249,4130249,4130249,4130249,5405729,3007933,3109038,2388236,2116346]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,125277070,94827526,191590608,191590608,191590608,191590608,94827526,94827526,94827526,94827526,70789423,130172487,127672809,160327010,179897305],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,3121044,4179725,1975112,1975112,1975112,1975112,4179725,4179725,4179725,4179725,5672554,2990248,3053964,2399063,2116346]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465,115090465,115090465,115090465,115090465,115090465,115090465,101145736,115377671,115377671,144066968,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,76787606,127199362,123599381,161490411,179897305],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,3912632,3398221,3398221,2685121,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5216195,3067220,3168018,2379688,2116346]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423392,83182166,115377671,115377671,132393890,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,73061282,127199362,123599381,160767657,179897305],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3398221,3398221,2941465,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5491700,3067220,3168018,2391724,2116346]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016,103311016,103311016,103311016,103311016,103311016,103311016,80996492,115338173,115338173,130973597,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,72607890,127199362,123599381,160679718,179897305],[3821097,3821097,3821097,3821097,3821097,3821097,3821097,4930791,3399327,3399327,2972655,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5527793,3067220,3168018,2393189,2116346]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,115377671,115377671,136348997,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,74323846,127199362,123599381,161012543,179897305],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3398221,3398221,2854610,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5391192,3067220,3168018,2387646,2116346]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549,109588549,109588549,109588549,109588549,109588549,109588549,85404904,121615707,121615707,133838269,101307860,190294493,190294493,190294493,190294493,101307860,101307860,101307860,101307860,73522362,127199362,127199363,160857088,179897305],[3598128,3598128,3598128,3598128,3598128,3598128,3598128,4668597,3223560,3223560,2909746,3905778,1990767,1990767,1990767,1990767,3905778,3905778,3905778,3905778,5454995,3067220,3067220,2390235,2116346]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274,102660273,102660274,102660274,102660274,102660274,102660274,80539507,114687431,114687431,130676639,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,72513094,127199362,123599381,160661332,179897305],[3848606,3848607,3848606,3848606,3848606,3848606,3848606,4957971,3420837,3420837,2979177,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5535339,3067220,3168018,2393495,2116346]⟩]
private theorem success : checkAll pk2_29_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_5_4_0 lg mn ≤ 106527470509079255 := by decide +kernel
theorem cert : Cert pk2_29_5_4_0 ![5000000000000,1490000000000,0,0] 106527470509079255 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_5_4_0 106527470509079255 ≤ 108917778807872798 := by decide +kernel
end pk2_29_5_4_0_v

namespace pk2_29_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231651,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722485820256,73275417455,7445809975,664364998],
![1362885576,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2220179208898,439263126314,0,373168817],
![5635389865472,0,71185798731,1389002949],
![43085276824602,0,0,0],
![0,648064460485,36237784359,0],
![21977425703964,215504495447,27199142243,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935940850917,114563855757,19839456092,459118500]
  | some i => match i.val with
    | 1 => ![440665755581,116680954273,19869477084,406539280]
    | 3 => ![440665755581,116680954273,19869477084,406539280]
    | 4 => ![440665755581,116680954273,19869477084,406539280]
    | 5 => ![1874324054568,114563855757,19839456092,459118500]
    | 7 => ![1890443996291,114563855757,19839456092,459118500]
    | 9 => ![1726910994780,114563855757,21749054410,497423553]
    | 10 => ![2051107186156,116232945096,20525335133,430136473]
    | 12 => ![1962180883442,116362080566,23449926408,434640146]
    | 13 => ![2458730400401,114563855757,19839456092,459118500]
    | 15 => ![1968840502677,115040665483,19839456092,459118500]
    | 16 => ![2275906359217,120029937545,22774529831,371122385]
    | 17 => ![2125075428298,117304959858,21265519403,398863016]
    | 18 => ![2449103148582,123458822223,28583018815,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616475,129599840,129599840,129599840,129599840,85616475,85616475,85616475,85616475,64411046,119449474,116068829,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616475,129599840,129599840,129599840,129599840,85616475,85616475,85616475,85616475,64411047,119449475,116068829,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,119449474,116068829,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3284213,3378869,2411294,2116346]⟩,
⟨53888,114511539438,11967905564,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126628991,98102844,175499734,175499734,175499734,175499734,98102844,98102844,98102844,98102844,74983205,119449475,116068829,161643121,179897305],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3083191,4041266,2169461,2169461,2169461,2169461,4041266,4041266,4041266,4041266,5341014,3284213,3378869,2377145,2116346]⟩,
⟨49888,114511539438,9888752721,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127415056,98102844,176589170,176589170,176589170,176589170,98102845,98102844,98102844,98102844,75234135,119449475,116068829,161691791,179897305],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3061181,4041266,2156302,2156302,2156302,2156302,4041266,4041266,4041266,4041266,5323656,3284213,3378869,2376335,2116346]⟩,
⟨53272,114511539438,13031783651,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,119440646,98102845,165537144,165537144,165537144,165537144,98102845,98102845,98102845,98102845,72688514,119449475,118320076,161198045,179897305],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3284460,4041266,2312297,2312297,2312297,2312297,4041266,4041266,4041266,4041266,5521374,3284213,3315835,2384557,2116346]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619601,138619601,138619601,138619601,138619601,138619601,135249522,100568926,187447242,187447242,187447242,187447242,100568926,100568926,100568926,100568926,77735084,120281478,116877285,162176872,179897305],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2878755,3937015,2025156,2025156,2025156,2025156,3937015,3937015,3937015,3937015,5150653,3260917,3356233,2368256,2116346]⟩,
⟨51784,116308955319,9934410107,0,0,0,0,[132609714,132609714,132609714,132609714,132609714,132609714,132609714,132609714,132609714,132609714,130913186,111085450,181437355,181437355,181437355,181437355,111085450,111085450,111085450,111085450,76350822,121976918,120324919,161908382,179897305],[2936726,2936726,2936726,2936726,2936726,2936726,2936726,2936726,2936726,2936726,2973982,3546080,2097745,2097745,2097745,2097745,3546080,3546080,3546080,3546080,5246409,3213446,3259701,2372728,2116346]⟩,
⟨46746,114511539438,7843897342,0,0,0,0,[130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,155126578,98102844,184274262,184274262,184274262,184274262,98102844,98102844,98102844,98102844,84080313,119449475,116068829,163407585,179897305],[2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2485667,4041266,2063480,2063480,2063480,2063480,4041266,4041266,4041266,4041266,4747378,3284213,3378869,2347761,2116346]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793,133059792,133059792,133059792,133059792,133059792,133059793,133059793,133059793,133059793,131237933,98102844,181887434,181887434,181887434,170456466,98102844,98102844,98102844,98102844,76454489,119449475,116068829,161928489,179897305],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2966850,4041266,2092309,2092309,2092309,2230374,4041266,4041266,4041266,4041266,5239238,3284213,3378869,2372393,2116346]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,146211478,108657059,202639816,202639816,202639816,202639816,108657059,108657059,108657059,108657059,81234401,123010241,119528819,162855595,179897305],[2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2638026,3630517,1841658,1841658,1841658,1841658,3630517,3630517,3630517,3630517,4916641,3184513,3281991,2356953,2116346]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618593,143618593,143618593,143618593,143618593,143618593,138856464,103230260,192446234,192446234,192446234,192446234,103230260,103230260,103230260,103230260,78886505,121179355,117749751,162400200,179897305],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2799545,3824511,1964778,1964778,1964778,1964778,3824511,3824511,3824511,3824511,5071003,3235777,3331804,2364537,2116346]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,154657125,129541505,214344946,214344946,214344946,214344946,129541505,129541505,129541505,129541505,83930453,130056207,126375371,163378518,179897305],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2493485,3004105,1744171,1744171,1744171,1744171,3004105,3004105,3004105,3004105,4756291,2992802,3090292,2348245,2116346]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,129633641,98102844,179663987,179663987,179663987,179663987,98102845,98102844,98102844,98102844,75942360,119449474,116068829,161829157,179897305],[2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,3002081,4041266,2119164,2119164,2119164,2119164,4041266,4041266,4041266,4041266,5274665,3284213,3378869,2374047,2116346]⟩]
private theorem success : checkAll pk2_29_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_8_0_0 lg mn ≤ 117178068580603309 := by decide +kernel
theorem cert : Cert pk2_29_8_0_0 ![5000000000000,1490000000000,0,0] 117178068580603309 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_8_0_0 117178068580603309 ≤ 119643078507943413 := by decide +kernel
end pk2_29_8_0_0_v

namespace pk2_29_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231652,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148180555612,49862633414,5697303577,738248167],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,462522763780,0,389606490],
![4905576019436,0,76582529355,1196578921],
![1065712400061,0,0,0],
![43010038671874,863722102505,55838908050,0],
![21978788589541,0,3949794326,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935940850919,114563855757,19839456092,465719338]
  | some i => match i.val with
    | 1 => ![440665755582,116680954273,19869477084,406539899]
    | 3 => ![440665755582,116680954273,19869477084,406539899]
    | 4 => ![440665755582,116680954273,19869477084,406539899]
    | 5 => ![1874324054570,114563855757,19839456092,469571599]
    | 7 => ![1890443996293,114563855757,19839456092,465719338]
    | 9 => ![1726910994782,114563855757,21035898109,518562309]
    | 10 => ![2051107186158,116232945096,20525335133,431088706]
    | 12 => ![1934487572679,117518586235,23210170793,452606047]
    | 13 => ![2458730400403,114563855757,19839456092,465719338]
    | 15 => ![1968840502679,115040665483,19839456092,465716395]
    | 16 => ![2275906359219,120029937545,22774529870,371122385]
    | 17 => ![2125075428300,117304959858,21265519403,398862839]
    | 18 => ![2449103148584,123458822223,27274906882,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,65505645,79329712,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353501,107343770,120369045,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3258465,2411294,2116346]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,107343770,120369045,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3258465,2411294,2116346]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,107343770,120369045,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3258465,2411294,2116346]⟩,
⟨53888,114511539438,11967905564,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,98623971,91816082,136686555,136686555,136686555,136686555,91816082,91816082,91816082,91816082,70925659,115644612,119234224,161643121,179897305],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,4019236,4330763,2847197,2847197,2847197,2847197,4330763,4330763,4330763,4330763,5661709,3390747,3290240,2377145,2116346]⟩,
⟨49888,114511539438,9888752721,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,99410035,91816082,137775991,137775991,137775991,137775991,91816082,91816082,91816082,91816082,71176589,115841633,119234224,161691791,179897305],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3986006,4330763,2823272,2823272,2823272,2823272,4330763,4330763,4330763,4330763,5641733,3385230,3290240,2376335,2116346]⟩,
⟨53272,114511539438,13031783651,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,91435625,91816082,126723965,126723965,126723965,126723965,91816083,91816083,91816083,91816083,68630968,113842911,119234224,161198045,179897305],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,4349980,4330763,3080531,3080531,3080531,3080531,4330763,4330763,4330763,4330763,5858091,3450202,3290240,2384557,2116346]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619601,107244501,94282164,148634063,148634063,148634063,148634063,94282164,94282164,94282164,94282164,73677538,117805279,121177501,162176872,179897305],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,3679632,4206205,2593788,2593788,2593788,2593788,4206205,4206205,4206205,4206205,5442642,3330249,3235829,2368256,2116346]⟩,
⟨51784,117464940737,9676485135,0,0,0,0,[130738119,130738119,130738119,130738119,130738119,130738119,130738119,130738119,130738119,130738119,101557746,103936882,140752582,140752582,140752582,140752582,103936882,103936882,103936882,103936882,71862190,116379939,123387161,161824769,179897305],[2977827,2977827,2977827,2977827,2977827,2977827,2977827,2977827,2977827,2977827,3895214,3794640,2757906,2757906,2757906,2757906,3794640,3794640,3794640,3794640,5587155,3370158,3173960,2374120,2116346]⟩,
⟨46746,114511539438,7843897342,0,0,0,0,[130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,127121557,91816082,172465344,172465344,172465344,172465344,91816083,91816082,91816082,91816082,80022767,119234224,119234224,163407585,179897305],[2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,3069399,4330763,2206111,2206111,2206111,2206111,4330763,4330763,4330763,4330763,4992402,3290240,3290240,2347761,2116346]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059793,133059793,133059793,103232912,91816082,143074255,143074255,143074255,143074255,91816082,91816082,91816082,91816082,72396943,116799806,119904390,161928489,179897305],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,3824399,4330763,2706921,2706921,2706921,2706921,4330763,4330763,4330763,4330763,5544585,3358402,3271476,2372393,2116346]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,118206457,102370297,163826637,163826637,163826637,163826637,102370297,102370297,102370297,102370297,77176855,120552805,123829035,162855595,179897305],[2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,3319017,3860865,2340782,2340782,2340782,2340782,3860865,3860865,3860865,3860865,5189268,3253320,3161588,2356953,2116346]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618593,143618593,143618592,110851443,96943498,153633055,153633055,153633055,153633055,96943498,96943498,96943498,96943498,74828959,118709330,122049966,162400200,179897305],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,3554217,4090275,2510539,2510539,2510539,2510539,4090275,4090275,4090275,4090275,5351684,3304937,3211401,2364537,2116346]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,126652104,117876509,175531767,175531767,175531767,175531767,117876509,117876509,117876509,117876509,79872907,122669638,129133696,163378518,179897305],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,3082543,3328255,2169074,2169074,2169074,2169074,3328255,3328255,3328255,3328255,5002769,3194050,3013060,2348245,2116346]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,101628620,91816082,140850808,140850808,140850808,140850808,91816083,91816082,91816082,91816082,71884814,116397703,119234224,161829157,179897305],[2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,3892218,4330763,2755748,2755748,2755748,2755748,4330763,4330763,4330763,4330763,5585354,3369661,3290240,2374047,2116346]⟩]
private theorem success : checkAll pk2_29_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_8_8_0 lg mn ≤ 114791936383925413 := by decide +kernel
theorem cert : Cert pk2_29_8_8_0 ![5000000000000,1490000000000,0,0] 114791936383925413 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_8_8_0 114791936383925413 ≤ 117264673791028154 := by decide +kernel
end pk2_29_8_8_0_v

namespace pk2_29_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231651,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722485820256,74464949041,3130011362,664364998],
![1362885576,0,4315798615,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2220179208898,439263126314,71185798731,373168817],
![5635389865472,0,0,1389002949],
![0,0,0,0],
![43085276824602,863568955929,36237784359,0],
![21977425703964,0,27199142242,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1813259052402,113374324173,19839456091,473240222]
  | some i => match i.val with
    | 1 => ![440665755581,116680954273,19869477084,406539280]
    | 3 => ![440665755581,116680954273,19869477084,406539280]
    | 4 => ![440665755581,116680954273,19869477084,406539280]
    | 5 => ![1874324054568,113890715493,19839456091,459118500]
    | 7 => ![1890443996291,114027033570,19839456091,459118500]
    | 9 => ![1726910994780,113374324173,21749054409,497423553]
    | 10 => ![2051107186156,116232945096,20525335132,430136473]
    | 12 => ![1987386969362,115309453772,23145093551,429103491]
    | 13 => ![2458730400401,113800754707,19839456091,459118500]
    | 15 => ![1968840502677,115040665483,19839456091,459118500]
    | 16 => ![2275906359217,120029937545,22774529830,371122385]
    | 17 => ![2125075428298,117304959858,21265519402,398863016]
    | 18 => ![2449103148582,123458822223,28583018814,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616475,129599840,129599840,129599840,129599840,85616475,85616475,85616475,85616475,64411047,119449474,116068829,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616475,129599840,129599840,129599840,129599840,85616475,85616475,85616475,85616475,64411047,119449475,116068829,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,119449474,116068829,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3284213,3378869,2411294,2116346]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092,126672092,126672092,126672092,126672093,126672093,126672092,126672092,126672092,126672092,126628991,98102844,175499734,175499734,175499734,175499734,98102844,98102844,98102844,98102844,74983205,119449474,116068829,161643121,179897305],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3083191,4041266,2169461,2169461,2169461,2169461,4041266,4041266,4041266,4041266,5341014,3284213,3378869,2377145,2116346]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761529,127761529,127761529,127761529,127415056,98102844,176589170,176589170,176589170,176589170,98102844,98102844,98102844,98102844,75234135,119449474,116068829,161691791,179897305],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3061181,4041266,2156302,2156302,2156302,2156302,4041266,4041266,4041266,4041266,5323656,3284213,3378869,2376335,2116346]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,119440646,98102845,165537144,165537144,165537144,165537144,98102845,98102845,98102845,98102845,72688514,119449475,118320076,161198045,179897305],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3284460,4041266,2312297,2312297,2312297,2312297,4041266,4041266,4041266,4041266,5521374,3284213,3315835,2384557,2116346]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619601,138619601,138619601,138619600,138619601,138619601,138619600,138619600,138619601,138619601,135249522,100568926,187447242,187447242,187447242,187447242,100568926,100568926,100568926,100568926,77735084,120281478,116877285,162176872,179897305],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2878755,3937015,2025156,2025156,2025156,2025156,3937015,3937015,3937015,3937015,5150653,3260917,3356233,2368256,2116346]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,132142308,109989421,183140840,183140840,183140840,183140840,109989421,109989421,109989421,109989421,76743187,122169341,119965608,161984485,179897305],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2946990,3584190,2077170,2077170,2077170,2077170,3584190,3584190,3584190,3584190,5219267,3208058,3269761,2371460,2116346]⟩,
⟨46746,113748781668,8008340471,0,0,0,0,[125953138,125953138,125953138,125953138,125953138,125953138,125953138,125953138,125953138,125953138,155126578,98102844,184274262,184274262,184274262,184274262,98102844,98102844,98102844,98102844,84080313,119449474,116068829,163407585,179897305],[3102114,3102114,3102114,3102114,3102114,3102114,3102114,3102114,3102114,3102114,2485667,4041266,2063480,2063480,2063480,2063480,4041266,4041266,4041266,4041266,4747378,3284213,3378869,2347761,2116346]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793,133059792,133059792,133059792,133059792,133059793,133059792,133059793,133059793,133059793,131237933,98102844,181887434,181887434,181887434,181887434,98102844,98102844,98102844,98102844,76454489,119449474,116068829,161928489,179897305],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2966850,4041266,2092309,2092309,2092309,2092309,4041266,4041266,4041266,4041266,5239238,3284213,3378869,2372393,2116346]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,146211478,108657059,202639816,202639816,202639816,202639816,108657059,108657059,108657059,108657059,81234401,123010241,119528819,162855595,179897305],[2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2638026,3630517,1841658,1841658,1841658,1841658,3630517,3630517,3630517,3630517,4916641,3184513,3281991,2356953,2116346]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618593,143618592,143618592,143618592,143618592,143618592,138856464,103230260,192446234,192446234,192446234,192446234,103230260,103230260,103230260,103230260,78886505,121179355,117749751,162400200,179897305],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2799545,3824511,1964778,1964778,1964778,1964778,3824511,3824511,3824511,3824511,5071003,3235777,3331804,2364537,2116346]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,154657125,129541505,214344946,214344946,170456466,214344946,129541505,129541505,129541505,129541505,83930453,130056207,126375371,163378518,179897305],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2493485,3004105,1744171,1744171,2230374,1744171,3004105,3004105,3004105,3004105,4756291,2992802,3090292,2348245,2116346]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,123651271,98102844,171372803,171372803,171372803,171372803,98102845,98102845,98102845,98102845,74032646,119449474,116068829,161458751,179897305],[3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3166565,4041266,2219306,2219306,2219306,2219306,4041266,4041266,4041266,4041266,5414373,3284213,3378869,2380215,2116346]⟩]
private theorem success : checkAll pk2_29_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_0_0 lg mn ≤ 116274319478982951 := by decide +kernel
theorem cert : Cert pk2_29_9_0_0 ![5000000000000,1490000000000,0,0] 116274319478982951 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_0_0 116274319478982951 ≤ 118667499325807686 := by decide +kernel
end pk2_29_9_0_0_v

namespace pk2_29_9_1_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231652,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722485820255,20763082131,7445809975,26767138],
![1362863162,51766287562,0,637597861],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2220179208898,439263126314,0,374544441],
![5635389865472,0,71185798731,1228536355],
![0,0,0,159090973],
![43085276824602,863568955929,36237784359,0],
![21977425726378,0,27199142243,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1677123875774,115309903521,19839456092,513199349]
  | some i => match i.val with
    | 1 => ![440665755581,116680954273,19869477084,406539280]
    | 3 => ![440665755581,116680954273,19869477084,406539280]
    | 4 => ![440665755581,116680954273,19869477084,406539280]
    | 5 => ![1874324054569,115309903521,19839456092,459118500]
    | 7 => ![1890443996292,115309903521,19839456092,459118500]
    | 9 => ![1726910994781,115309903521,21749054410,497422904]
    | 10 => ![2051107186157,116232945096,20525335133,430136473]
    | 12 => ![1939194490075,117322022759,23727919014,439689217]
    | 13 => ![2458730400402,115309903521,19839456092,459118500]
    | 15 => ![1968840502678,115309903521,19839456092,459118500]
    | 16 => ![2275906359218,120029937545,22774529831,371122385]
    | 17 => ![2125075428299,117304959858,21265519403,398863015]
    | 18 => ![2449103148583,123458822223,28583018815,342272691]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,119449474,116068829,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,119449474,116068829,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772199,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,119449474,116068829,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3284213,3378869,2411294,2116346]⟩,
⟨53888,115257251594,11802480993,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126628991,98102844,175499734,175499734,175499734,175499734,98102844,98102844,98102844,98102844,74983205,119449474,116068829,161643121,179897305],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3083191,4041266,2169461,2169461,2169461,2169461,4041266,4041266,4041266,4041266,5341014,3284213,3378869,2377145,2116346]⟩,
⟨49888,115257251594,9727195571,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127415056,98102844,176589170,176589170,176589170,176589170,98102844,98102844,98102844,98102844,75234135,119449474,116068829,161691791,179897305],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3061181,4041266,2156302,2156302,2156302,2156302,4041266,4041266,4041266,4041266,5323656,3284213,3378869,2376335,2116346]⟩,
⟨53272,115257251594,12874577904,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,119440646,98102844,165537144,165537144,165537144,165537144,98102845,98102845,98102845,98102845,72688514,119449475,118320076,161198045,179897305],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3284460,4041266,2312297,2312297,2312297,2312297,4041266,4041266,4041266,4041266,5521374,3284213,3315835,2384557,2116346]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,135249522,100568926,187447242,187447242,187447242,187447242,100568926,100568926,100568926,100568926,77735084,120281478,116877285,162176872,179897305],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2878755,3937015,2025156,2025156,2025156,2025156,3937015,3937015,3937015,3937015,5150653,3260917,3356233,2368256,2116346]⟩,
⟨51784,117268465685,9720322904,0,0,0,0,[131056222,131056222,131056222,131056222,131056222,131056222,131056222,131056222,131056222,131056222,129792289,112084973,179883863,179883863,170456466,179883863,112084973,112084973,112084973,112084973,75993005,122277551,120652593,161838980,179897305],[2970841,2970841,2970841,2970841,2970841,2970841,2970841,2970841,2970841,2970841,2998597,3511326,2116508,2116508,2230374,2116508,3511326,3511326,3511326,3511326,5271161,3205028,3250526,2373883,2116346]⟩,
⟨46746,115257251594,7683129082,0,0,0,0,[133987366,133987366,133987366,133987366,133987366,133987366,133987366,133987366,133987366,133987366,155126578,98102844,184274262,184274262,184274262,184274262,98102844,98102844,98102844,98102844,84080313,119449474,116068829,163407585,179897305],[2906472,2906472,2906472,2906472,2906472,2906472,2906472,2906472,2906472,2906472,2485667,4041266,2063480,2063480,2063480,2063480,4041266,4041266,4041266,4041266,4747378,3284213,3378869,2347761,2116346]⟩,
⟨49416,115257251594,9566948544,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,131237933,98102844,181887434,181887434,181887434,181887434,98102844,98102845,98102844,98102844,76454489,119449474,116068829,161928489,179897305],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2966850,4041266,2092309,2092309,2092309,2092309,4041266,4041266,4041266,4041266,5239238,3284213,3378869,2372393,2116346]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,146211478,108657059,202639816,202639816,202639816,202639816,108657059,108657059,108657059,108657059,81234401,123010241,119528819,162855595,179897305],[2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2638026,3630517,1841658,1841658,1841658,1841658,3630517,3630517,3630517,3630517,4916641,3184513,3281991,2356953,2116346]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,138856464,103230260,192446234,192446234,192446234,192446234,103230260,103230260,103230260,103230260,78886505,121179355,117749751,162400200,179897305],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2799545,3824511,1964778,1964778,1964778,1964778,3824511,3824511,3824511,3824511,5071003,3235777,3331804,2364537,2116346]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,154657125,129541505,214344946,214344946,214344946,214344946,129541505,129541505,129541505,129541505,83930453,130056207,126375371,163378518,179897305],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2493485,3004105,1744171,1744171,1744171,1744171,3004105,3004105,3004105,3004105,4756291,2992802,3090292,2348245,2116346]⟩,
⟨45067,115257251594,9803442845,0,0,0,0,[113344761,113344761,113344761,113344761,113344761,113344761,113344761,113344761,113344761,113344761,117012871,98102844,162172403,162172403,162172403,162172403,98102844,98102844,98102844,98102844,71913510,119449474,116068829,161047726,179897305],[3467523,3467523,3467523,3467523,3467523,3467523,3467523,3467523,3467523,3467523,3352436,4041266,2368331,2368331,2368331,2368331,4041266,4041266,4041266,4041266,5583070,3284213,3378869,2387060,2116346]⟩]
private theorem success : checkAll pk2_29_9_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_1_0 lg mn ≤ 116227287948747487 := by decide +kernel
theorem cert : Cert pk2_29_9_1_0 ![5000000000000,1490000000000,0,0] 116227287948747487 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_1_0 116227287948747487 ≤ 118591864656236071 := by decide +kernel
end pk2_29_9_1_0_v

namespace pk2_29_9_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231652,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148180555612,44538507807,5697303577,738248167],
![0,6513657193,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,461845375289,72235244280,389606490],
![4905576019437,0,0,1211660390],
![1013742997259,0,3808412787,0],
![43062008074677,647705463966,33128432423,0],
![21978788589540,216694027031,27199142242,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1813259052403,113374324173,19839456091,473243847]
  | some i => match i.val with
    | 1 => ![440665755581,116693484335,19869477084,406539899]
    | 3 => ![440665755581,116693484335,19869477084,406539899]
    | 4 => ![440665755581,116693484335,19869477084,406539899]
    | 5 => ![1874324054569,113890715493,19839456091,465716395]
    | 7 => ![1890443996292,114027033570,19839456091,465716395]
    | 9 => ![1726910994781,113374324173,21035898108,503480841]
    | 10 => ![2051107186157,116232945096,20525335132,431088706]
    | 12 => ![1962971810520,116329054650,23210170793,434466316]
    | 13 => ![2458730400402,113601529297,19839456091,465716395]
    | 15 => ![1968840502678,115040665483,19839456091,465716395]
    | 16 => ![2275906359218,120029937545,22774529652,371122385]
    | 17 => ![2125075428299,117304959858,21265519402,398862835]
    | 18 => ![2449103148583,123458822223,27725236125,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,65505645,79329713,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353501,107343771,119733868,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3276250,2411294,2116346]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,107343770,119733868,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3276250,2411294,2116346]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,107343770,119733868,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3276250,2411294,2116346]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,98623971,91816082,136686555,136686555,136686555,136686555,91816082,91816082,91816082,91816082,70925659,115644612,119007939,161643121,179897305],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,4019236,4330763,2847197,2847197,2847197,2847197,4330763,4330763,4330763,4330763,5661709,3390747,3296576,2377145,2116346]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761529,127761528,127761528,127761528,99410035,91816082,137775991,137775991,137775991,137775991,91816082,91816082,91816082,91816082,71176589,115841633,119199537,161691791,179897305],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3986006,4330763,2823272,2823272,2823272,2823272,4330763,4330763,4330763,4330763,5641733,3385230,3291211,2376335,2116346]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,91435625,91816082,126723965,126723965,126723965,126723965,91816083,91816083,91816083,91816083,68630968,113842911,118282140,161198045,179897305],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,4349980,4330763,3080531,3080531,3080531,3080531,4330763,4330763,4330763,4330763,5858091,3450202,3316898,2384557,2116346]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,107244501,94282164,148634063,148634063,148634063,148634063,94282164,94282164,94282164,94282164,73677538,117805279,120542324,162176872,179897305],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,3679632,4206205,2593788,2593788,2593788,2593788,4206205,4206205,4206205,4206205,5442642,3330249,3253614,2368256,2116346]⟩,
⟨51784,116275944260,9941775577,0,0,0,0,[132663160,132663160,132663160,132663160,132663160,132663160,132663160,132663160,132663160,132663160,102946729,103936882,142677623,142677623,142677623,142677623,103936882,103936882,103936882,103936882,72305586,116728077,122435077,161910770,179897305],[2935552,2935552,2935552,2935552,2935552,2935552,2935552,2935552,2935552,2935552,3836497,3794640,2715631,2715631,2715631,2715631,3794640,3794640,3794640,3794640,5551858,3360410,3200618,2372688,2116346]⟩,
⟨46746,113549645878,8051272203,0,0,0,0,[124360955,124360955,124360955,124360955,124360955,124360955,124360955,124360955,124360955,124360955,127121557,91816082,172465344,172465344,172465344,172465344,91816082,91816082,91816082,91816082,80022767,118601481,118601481,163407585,179897305],[3146694,3146694,3146694,3146694,3146694,3146694,3146694,3146694,3146694,3146694,3069399,4330763,2206111,2206111,2206111,2206111,4330763,4330763,4330763,4330763,4992402,3307956,3307956,2347761,2116346]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793,133059792,133059792,133059792,133059792,133059792,133059792,133059793,133059793,133059793,103232912,91816082,143074255,143074255,143074255,143074255,91816082,91816082,91816082,91816082,72396943,116799806,119733868,161928489,179897305],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,3824399,4330763,2706921,2706921,2706921,2706921,4330763,4330763,4330763,4330763,5544585,3358402,3276250,2372393,2116346]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,118206457,102370297,163826637,163826637,163826637,163826637,102370297,102370297,102370297,102370297,77176855,120552805,123193858,162855595,179897305],[2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,3319017,3860865,2340782,2340782,2340782,2340782,3860865,3860865,3860865,3860865,5189268,3253320,3179372,2356953,2116346]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618593,143618592,143618592,110851443,96943498,153633055,153633055,153633055,153633055,96943498,96943498,96943498,96943498,74828959,118709330,121414790,162400200,179897305],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,3554217,4090275,2510539,2510539,2510539,2510539,4090275,4090275,4090275,4090275,5351684,3304937,3229185,2364537,2116346]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,126652104,120170582,175531767,175531767,175531767,175531767,120170582,120170582,120170582,120170582,79872907,122669638,129029329,163378518,179897305],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,3082543,3264022,2169074,2169074,2169074,2169074,3264022,3264022,3264022,3264022,5002769,3194050,3015982,2348245,2116346]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,95646250,91816082,132559624,132559624,132559624,132559624,91816082,91816083,91816083,91816083,69975100,114898271,118282140,161458751,179897305],[3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,4145115,4330763,2937826,2937826,2937826,2937826,4330763,4330763,4330763,4330763,5737379,3413506,3316898,2380215,2116346]⟩]
private theorem success : checkAll pk2_29_9_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_8_0 lg mn ≤ 113889580760399183 := by decide +kernel
theorem cert : Cert pk2_29_9_8_0 ![5000000000000,1490000000000,0,0] 113889580760399183 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_8_0 113889580760399183 ≤ 116289927608335573 := by decide +kernel
end pk2_29_9_8_0_v

namespace pk2_4_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231652,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2054576038463,34665035325,10889682519,544025707],
![10468211885,80219706932,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,20827668,0,0],
![0,0,0,0],
![0,0,0,0],
![1268760769812,205011479585,0,373540289],
![9825021502650,265190163512,87828964893,1009747559],
![40839404333521,0,0,0],
![0,558488686318,46123522220,0],
![22630721491215,233276868524,3688261903,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2077681551163,134006776874,20821210076,414515972]
  | some i => match i.val with
    | 1 => ![440665876802,116680954273,19869477084,406539280]
    | 3 => ![440665876802,116680954273,19869477084,406539280]
    | 4 => ![440665876802,116680954273,19869477084,406539280]
    | 5 => ![1874323865966,114027033570,19839456365,456138529]
    | 7 => ![1890443807688,114027033570,19839456365,451623830]
    | 9 => ![1726911116002,114027033570,21749071246,497423495]
    | 10 => ![2051106997554,116232945096,20525335406,423758069]
    | 12 => ![1987386692887,115309453772,23145111235,429103491]
    | 13 => ![2458730211800,114148673572,19839456365,447596172]
    | 15 => ![1968840645284,115040665483,19839456365,447596172]
    | 16 => ![2275906490584,120029937545,22774547466,371122385]
    | 17 => ![2125075570905,117304959858,21265518776,398862835]
    | 18 => ![2449103291190,123458822223,26883382778,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,158467783,98049289,207533203,207533203,207533203,207533203,98049289,97998933,97998933,97998933,70336739,143815982,139745719,166454040,187077190],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1800266,4043530,4045658,4045658,4045658,5708590,2690632,2780017,2297028,2029626]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772199,80772198,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,158467783,98049289,207533203,207533203,207533203,170456466,98049289,97998933,97998933,97998933,70336738,143815982,139745719,166454040,187077190],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,1800266,2230374,4043530,4045658,4045658,4045658,5708590,2690632,2780017,2297028,2029626]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,158467783,98049289,207533203,207533203,170456466,207533203,98049289,97998933,97998933,97998933,70336739,143815982,139745719,166454040,187077190],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,2230374,1800266,4043530,4045658,4045658,4045658,5708590,2690632,2780017,2297028,2029626]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,191586108,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,80908897,143815982,139745719,168504603,187077190],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,1975166,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4936001,2690632,2780017,2262879,2029626]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,192372173,110535381,207533203,207533203,170456466,207533203,110485302,110485302,110485302,110485302,81159827,143815983,139745719,168553273,187077190],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,1965672,3565206,1800266,1800266,2230374,1800266,3566948,3566948,3566948,3566948,4921077,2690632,2780017,2262069,2029626]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,184397763,114034434,202924354,220432238,220432238,202924354,114034434,114034434,114034434,114034434,78614206,143815983,141996965,168059528,187077190],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,2061989,3443542,1838221,1694041,1694041,1838221,3443542,3443542,3443542,3443542,5089839,2690632,2730578,2270291,2029626]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,200206639,112951384,212165437,212165437,212165437,212165437,112951384,112951384,112951384,112951384,83660776,144647986,140554175,169038354,187077190],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,1871046,3481201,1762119,1762119,1762119,1762119,3481201,3481201,3481201,3481201,4772331,2672361,2762263,2253990,2029626]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,170456466,121889339,202924354,229860692,202924354,202924354,121889339,121889339,121889339,121889339,82668879,145379891,143642498,168845967,187077190],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2230374,3215898,1838221,1616397,1838221,1838221,3215898,3215898,3215898,3215898,4831325,2656288,2694442,2257194,2029626]⟩,
⟨46746,114096544022,7933366303,0,0,0,0,[128733659,128733659,128733659,128733659,128733659,128733659,128733659,128733659,128733659,128733659,207533203,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,90006005,143815982,139745719,170269067,187077190],[3024261,3024261,3024261,3024261,3024261,3024261,3024261,3024261,3024261,3024261,1800266,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4422188,2690632,2780017,2233495,2029626]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,196195050,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,82380181,143815982,139745719,168789972,187077190],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,1919499,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4848495,2690632,2780017,2258127,2029626]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,170456466,121039517,227358011,227358011,227358011,202924354,121039517,121039517,121039517,121039517,87160093,147376749,143205709,169717078,187077190],[2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2230374,3239693,1637007,1637007,1637007,1838221,3239693,3239693,3239693,3239693,4565932,2614727,2704034,2242687,2029626]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618593,143618592,143618592,143618592,143618592,143618593,143618592,143618592,143618592,143618592,203813581,115612718,202924354,217164429,202924354,217164429,115612718,115612718,115612718,115612718,84812197,145545863,141426640,169261683,187077190],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,1830898,3391640,1838221,1720952,1838221,1720952,3391640,3391640,3391640,3391640,4703849,2652643,2743103,2250271,2029626]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,170456466,135812850,250671240,202924354,250671240,202924354,135812850,135812850,135812850,135812850,89856145,152041687,148048854,170240001,187077190],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2230374,2866384,1445019,1838221,1445019,1838221,2866384,2866384,2866384,2866384,4429757,2537040,2603534,2233979,2029626]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,201502503,113907520,202924354,213961422,213961422,213961422,113907520,113907520,113907520,113907520,84074446,144970566,140867625,169118589,187077190],[2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,1855394,3447955,1838221,1747329,1747329,1747329,3447955,3447955,3447955,3447955,4747727,2665277,2755379,2252654,2029626]⟩]
private theorem success : checkAll pk2_4_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_4_0_0_0 lg mn ≤ 127305598880286688 := by decide +kernel
theorem cert : Cert pk2_4_0_0_0 ![5000000000000,1490000000000,0,0] 127305598880286688 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_4_0_0_0 127305598880286688 ≤ 129878725799291034 := by decide +kernel
end pk2_4_0_0_0_v

namespace pk2_4_4_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487537450308,0,0,378990863],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,284197876,0,68152277],
![0,0,0,0],
![0,0,0,0],
![2267599158509,121902647155,10337964401,449307216],
![9308508666,175594930,874698,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8660589,0,0],
![0,0,0,0],
![0,0,0,0],
![1347447116846,470410124974,0,1328834325],
![9826181205868,0,88894145698,0],
![40839404333521,0,0,0],
![0,557806455588,20995206026,0],
![22630721491215,233959099253,28815703402,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1614747617308,124294269461,22646837724,438948157]
  | some i => match i.val with
    | 1 => ![440665607421,118956113476,19356014395,406539159]
    | 3 => ![415912191067,118956113476,19356014395,431080132]
    | 4 => ![415912191067,118956113476,19356014395,431080132]
    | 5 => ![1429990644924,106308830613,19325993675,511185309]
    | 7 => ![1461082889206,106308830613,19325993675,511185309]
    | 9 => ![1330449425171,106406564157,19325993675,539825035]
    | 10 => ![1564997061303,106308830613,19325993675,511185309]
    | 12 => ![1402062341273,106308830613,21861011750,509862424]
    | 13 => ![1840804064197,106308830613,19325993675,511185309]
    | 15 => ![1486145473759,106308830613,19325993675,511185309]
    | 16 => ![1663976881812,108775790044,20032002172,495688769]
    | 17 => ![1605330367719,107051226947,19325993675,511185309]
    | 18 => ![1737176291595,109937575131,24090433147,406596820]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118901821309,19346231419,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,155837848,96372540,200339273,200339273,200339273,200339273,96372540,96372540,96372540,96372540,70722064,143815982,139745719,166528777,187077190],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,2473822,4114412,1869444,1869444,1869444,1869444,4114412,4114412,4114412,4114412,5677916,2690632,2780017,2295783,2029626]⟩,
⟨66736,118901821309,19346231419,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,154630777,95678817,200339273,200339273,200339273,200339273,95678817,95626068,95626068,95626068,70336738,143815982,139745719,166454040,187077190],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,2493923,4143738,1869444,1869444,1869444,1869444,4143738,4145968,4145968,4145968,5708590,2690632,2780017,2297028,2029626]⟩,
⟨66736,118901821309,19346231419,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,154630777,95678817,200339273,200339273,200339273,200339273,95678817,95626068,95626068,95626068,70336738,143815982,139745719,166454040,187077190],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,2493923,4143738,1869444,1869444,1869444,1869444,4143738,4145968,4145968,4145968,5708590,2690632,2780017,2297028,2029626]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,103936882,116263772,116263772,180306660,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,78533092,143815982,139745719,168043795,187077190],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3794640,3373411,3373411,2111402,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5095450,2690632,2780017,2270553,2029626]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[118791706,118791706,118791706,118791706,118791706,118791706,118791706,103936882,118791706,118791706,181822828,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,79017089,143815982,139745719,168137670,187077190],[3302630,3302630,3302630,3302630,3302630,3302630,3302630,3794640,3302630,3302630,2093089,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5061970,2690632,2780017,2268990,2029626]⟩,
⟨53272,106357917379,14750672421,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,175452703,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,76983593,143815982,139745719,167743256,187077190],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,2170029,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5202637,2690632,2780017,2275558,2029626]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,103936882,127240336,127240336,186890028,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,80634660,143815982,139745719,168451412,187077190],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3794640,3066073,3066073,2031887,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,4952312,2690632,2780017,2263765,2029626]⟩,
⟨51784,106260227800,12176495281,0,0,0,0,[113993085,113993085,113993085,113993085,113993085,113993085,113993085,103936882,113993085,113993085,178944779,110662224,217462104,217462104,217462104,217462104,110662224,110662224,110662224,110662224,78098347,143815982,142734137,167959472,187077190],[3444980,3444980,3444980,3444980,3444980,3444980,3444980,3794640,3444980,3444980,2127851,3560796,1718501,1718501,1718501,1718501,3560796,3560796,3560796,3560796,5125524,2690632,2714390,2271957,2029626]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,103936882,128697654,128697654,200339273,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,84927979,143815982,139745719,169284140,187077190],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3794640,3025269,3025269,1869444,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,4696963,2690632,2780017,2249897,2029626]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,103936882,120829392,120829392,183044962,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,79407223,143815982,139745719,168213340,187077190],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3794640,3245576,3245576,2078328,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5034982,2690632,2780017,2267730,2029626]⟩,
⟨48940,108726077475,11586754993,0,0,0,0,[135287768,135287768,135287768,135287768,135287768,135287768,135287768,124866953,135287768,135287768,191716602,109193898,205107456,205107456,205107456,205107456,109193898,109193898,109193898,109193898,82175417,144672404,140577902,168750256,187077190],[2877915,2877915,2877915,2877915,2877915,2877915,2877915,3132527,2877915,2877915,1973590,3611850,1820243,1820243,1820243,1820243,3611850,3611850,3611850,3611850,4860674,2671825,2761742,2258788,2029626]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519585,130519585,130519585,130519585,130519585,130519585,113693081,130519585,130519585,188856808,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,81262503,143815982,139745719,168573188,187077190],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3455411,2982626,2982626,2008131,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,4914970,2690632,2780017,2261737,2029626]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,170456466,120767914,232518984,232518984,202924354,232518984,120767914,120767914,120767914,120767914,83314867,147734096,145361989,168971262,187077190],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,2230374,3247297,1594505,1594505,1838221,1594505,3247297,3247297,3247297,3247297,4792904,2608776,2656681,2255108,2029626]⟩,
⟨65075,124237575935,22635523880,0,0,0,0,[131285217,131285217,131285217,131285217,131285217,131285217,131285217,121172708,131285217,131285217,189316009,117075954,202924354,222565047,202924354,222565047,117075954,117075954,117075954,117075954,81409091,147807990,143624745,168601620,187077190],[2965812,2965812,2965812,2965812,2965812,2965812,2965812,3235963,2965812,2965812,2002585,3350670,1838221,1676477,1838221,1676477,3350670,3350670,3350670,3350670,4906252,2607545,2694832,2261263,2029626]⟩]
private theorem success : checkAll pk2_4_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_4_4_0_0 lg mn ≤ 122353086133178931 := by decide +kernel
theorem cert : Cert pk2_4_4_0_0 ![5000000000000,1490000000000,0,0] 122353086133178931 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_4_4_0_0 122353086133178931 ≤ 124928667504462577 := by decide +kernel
end pk2_4_4_0_0_v

namespace pk2_5_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754493231651,0,0,325199624],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2054576038463,114068556801,11027025227,0],
![10468211885,207618305,0,540181884],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,20827668,0,0],
![0,0,0,0],
![0,0,0,0],
![1268760769812,205011479585,87828964893,377384113],
![9825021502650,265798730662,0,1006732796],
![0,0,0,0],
![40839404333521,557880119168,21807560541,0],
![22630721491215,233885435674,28004223583,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935940993524,114563855757,19702113656,451439995]
  | some i => match i.val with
    | 1 => ![440665876803,117289521424,19732134376,406539280]
    | 3 => ![440665876803,117289521424,19732134376,406539280]
    | 4 => ![440665876803,117289521424,19732134376,406539280]
    | 5 => ![1874323865966,114027033570,19702113656,456138529]
    | 7 => ![1890443807688,114027033570,19702113656,451623830]
    | 9 => ![1726911116002,114027033570,21664255239,497423495]
    | 10 => ![2051106997554,116232945096,20525335080,422828709]
    | 12 => ![1987386692887,115309453772,23145111334,429103491]
    | 13 => ![2458894491461,114032608859,19702113656,451439995]
    | 15 => ![1968840645284,115040665483,19702113656,451439995]
    | 16 => ![2174298772420,118924082350,23707904122,388047286]
    | 17 => ![2125075570905,117304959858,21265519350,398863298]
    | 18 => ![2449103291190,123458822223,26746040070,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,117235978969,19722182203,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,158467783,98049289,207533203,207533203,207533203,207533203,98049289,97998932,97998932,97998932,70336738,143815982,139745719,166454040,187077190],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1800266,4043530,4045658,4045658,4045658,5708590,2690632,2780017,2297028,2029626]⟩,
⟨66736,117235978969,19722182203,135946601,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,158467783,98049289,207533203,207533203,207533203,207533203,98049289,97998933,97998933,97998933,70336738,143815982,139745719,166454040,187077190],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1800266,4043530,4045658,4045658,4045658,5708590,2690632,2780017,2297028,2029626]⟩,
⟨66736,117235978969,19722182203,135946601,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,158467783,98049289,207533203,207533203,207533203,207533203,98049289,97998932,97998933,97998933,70336738,143815982,139745719,166454040,187077190],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1800266,4043530,4045658,4045658,4045658,5708590,2690632,2780017,2297028,2029626]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,191586108,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,80908897,143815982,139745719,168504603,187077190],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,1975166,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4936001,2690632,2780017,2262879,2029626]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,192372173,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,81159827,143815982,139745719,168553273,187077190],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,1965672,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4921077,2690632,2780017,2262069,2029626]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,184397763,114034434,220786988,220786988,220786988,220786988,114034434,114034434,114034434,114034434,78614206,143815982,142058879,168059528,187077190],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,2061989,3443542,1691120,1691120,1691120,1691120,3443542,3443542,3443542,3443542,5089839,2690632,2729219,2270291,2029626]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619601,138619600,138619601,138619601,138619601,138619601,200206639,113445200,202924354,213093011,213093011,213093011,113445200,113445200,113445200,113445200,83660776,144814589,140716063,169038354,187077190],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,1871046,3464030,1838221,1754481,1754481,1754481,3464030,3464030,3464030,3464030,4772331,2668702,2758708,2253990,2029626]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,197099425,121889339,230788266,230788266,230788266,230788266,121889339,121889339,121889339,121889339,82668879,145379891,143804386,168845967,187077190],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,1908576,3215898,1608758,1608758,1608758,1608758,3215898,3215898,3215898,3215898,4831325,2656288,2690887,2257194,2029626]⟩,
⟨46746,113980531520,7958377465,0,0,0,0,[127806085,127806085,127806085,127806085,127806085,127806085,127806085,127806085,127806085,127806085,170456466,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,90008562,143815982,139745719,170269563,187077190],[3050233,3050233,3050233,3050233,3050233,3050233,3050233,3050233,3050233,3050233,2230374,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4422059,2690632,2780017,2233487,2029626]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059792,133059793,133059793,133059793,133059793,196195050,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,82380181,143815982,139745719,168789972,187077190],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,1919499,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4848495,2690632,2780017,2258127,2029626]⟩,
⟨48940,118869804592,9476748001,0,0,0,0,[146945236,146945236,146945236,146945236,146945236,146945236,146945236,146945236,146945236,146945236,206213866,124889220,234589210,234589210,234589210,234589210,124889220,124889220,124889220,124889220,85578426,148675557,144467758,169410299,187077190],[2621913,2621913,2621913,2621913,2621913,2621913,2621913,2621913,2621913,2621913,1811131,3131903,1577457,1577457,1577457,1577457,3131903,3131903,3131903,3131903,4658277,2593097,2676319,2247796,2029626]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618593,143618593,143618593,143618593,170456466,116106534,218092003,218092003,218092003,218092003,116106534,116106534,116106534,116106534,84812197,145712466,141588528,169261683,187077190],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2230374,3377813,1713313,1713313,1713313,1713313,3377813,3377813,3377813,3377813,4703849,2648985,2739548,2250271,2029626]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,219614242,135812850,250671240,255107921,250671240,255107921,135812850,135812850,135812850,135812850,89856145,152041687,148048854,170240001,187077190],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,1700778,2866384,1445019,1422285,1445019,1422285,2866384,2866384,2866384,2866384,4429757,2537040,2603534,2233979,2029626]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,194590757,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,81868052,143815982,139745719,168690640,187077190],[2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,1938876,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4878954,2690632,2780017,2259781,2029626]⟩]
private theorem success : checkAll pk2_5_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_5_0_0_0 lg mn ≤ 124220857963554781 := by decide +kernel
theorem cert : Cert pk2_5_0_0_0 ![5000000000000,1490000000000,0,0] 124220857963554781 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_5_0_0_0 124220857963554781 ≤ 126710980424429611 := by decide +kernel
end pk2_5_0_0_0_v
end
end Band78A1.Early80

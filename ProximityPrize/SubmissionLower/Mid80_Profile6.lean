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

section Prof_pk2_21_20_20_0
def pk2_21_20_20_0 : Profile := ⟨HS264, ML530, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_21_20_20_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML528).getD i (fun _ => 0)
private theorem pk2_21_20_20_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_20_0.cutWeight 0) i k = pk2_21_20_20_0_seedTab i k := running_eq_table_fast 25 (pk2_21_20_20_0.cutWeight 0) pk2_21_20_20_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_20_20_0_seedLimit_eq : pk2_21_20_20_0.seedLimit = (48879101041929691302618617 / 39951687670581960 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_20_0.cutWeight 0) pk2_21_20_20_0.history pk2_21_20_20_0_seedTab pk2_21_20_20_0_seedRun]; decide +kernel
private def pk2_21_20_20_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML529).getD i (fun _ => 0)
private theorem pk2_21_20_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_20_0.cutWeight 2) i k = pk2_21_20_20_0_pointTab i k := running_eq_table_fast 25 (pk2_21_20_20_0.cutWeight 2) pk2_21_20_20_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_20_20_0_pointLimit_eq : pk2_21_20_20_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_20_0.cutWeight 2) (fun _ => pk2_21_20_20_0.initialMass) pk2_21_20_20_0_pointTab pk2_21_20_20_0_pointRun]; decide +kernel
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
private def pk2_21_21_17_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML507).getD i (fun _ => 0)
private theorem pk2_21_21_17_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_17_0.cutWeight 0) i k = pk2_21_21_17_0_seedTab i k := running_eq_table_fast 25 (pk2_21_21_17_0.cutWeight 0) pk2_21_21_17_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_21_17_0_seedLimit_eq : pk2_21_21_17_0.seedLimit = (53351098462721826436256299 / 39951687670581960 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_17_0.cutWeight 0) pk2_21_21_17_0.history pk2_21_21_17_0_seedTab pk2_21_21_17_0_seedRun]; decide +kernel
private def pk2_21_21_17_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML508).getD i (fun _ => 0)
private theorem pk2_21_21_17_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_17_0.cutWeight 2) i k = pk2_21_21_17_0_pointTab i k := running_eq_table_fast 25 (pk2_21_21_17_0.cutWeight 2) pk2_21_21_17_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_21_17_0_pointLimit_eq : pk2_21_21_17_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_17_0.cutWeight 2) (fun _ => pk2_21_21_17_0.initialMass) pk2_21_21_17_0_pointTab pk2_21_21_17_0_pointRun]; decide +kernel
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
private def pk2_21_21_21_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML528).getD i (fun _ => 0)
private theorem pk2_21_21_21_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_21_0.cutWeight 0) i k = pk2_21_21_21_0_seedTab i k := running_eq_table_fast 25 (pk2_21_21_21_0.cutWeight 0) pk2_21_21_21_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_21_21_0_seedLimit_eq : pk2_21_21_21_0.seedLimit = (48415960942801719248990777 / 39951687670581960 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_21_0.cutWeight 0) pk2_21_21_21_0.history pk2_21_21_21_0_seedTab pk2_21_21_21_0_seedRun]; decide +kernel
private def pk2_21_21_21_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML529).getD i (fun _ => 0)
private theorem pk2_21_21_21_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_21_0.cutWeight 2) i k = pk2_21_21_21_0_pointTab i k := running_eq_table_fast 25 (pk2_21_21_21_0.cutWeight 2) pk2_21_21_21_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_21_21_0_pointLimit_eq : pk2_21_21_21_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_21_0.cutWeight 2) (fun _ => pk2_21_21_21_0.initialMass) pk2_21_21_21_0_pointTab pk2_21_21_21_0_pointRun]; decide +kernel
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
private def pk2_21_21_4_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML510).getD i (fun _ => 0)
private theorem pk2_21_21_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_4_0.cutWeight 0) i k = pk2_21_21_4_0_seedTab i k := running_eq_table_fast 25 (pk2_21_21_4_0.cutWeight 0) pk2_21_21_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_21_4_0_seedLimit_eq : pk2_21_21_4_0.seedLimit = (48547854248342364885177977 / 39951687670581960 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_4_0.cutWeight 0) pk2_21_21_4_0.history pk2_21_21_4_0_seedTab pk2_21_21_4_0_seedRun]; decide +kernel
private def pk2_21_21_4_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML511).getD i (fun _ => 0)
private theorem pk2_21_21_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_4_0.cutWeight 2) i k = pk2_21_21_4_0_pointTab i k := running_eq_table_fast 25 (pk2_21_21_4_0.cutWeight 2) pk2_21_21_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_21_4_0_pointLimit_eq : pk2_21_21_4_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_4_0.cutWeight 2) (fun _ => pk2_21_21_4_0.initialMass) pk2_21_21_4_0_pointTab pk2_21_21_4_0_pointRun]; decide +kernel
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
private def pk2_21_5_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML513).getD i (fun _ => 0)
private theorem pk2_21_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_0_0.cutWeight 0) i k = pk2_21_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_5_0_0.cutWeight 0) pk2_21_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_5_0_0_seedLimit_eq : pk2_21_5_0_0.seedLimit = (33452550539008554441038917 / 24969804794113725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_0_0.cutWeight 0) pk2_21_5_0_0.history pk2_21_5_0_0_seedTab pk2_21_5_0_0_seedRun]; decide +kernel
private def pk2_21_5_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML514).getD i (fun _ => 0)
private theorem pk2_21_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_0_0.cutWeight 2) i k = pk2_21_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_5_0_0.cutWeight 2) pk2_21_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_5_0_0_pointLimit_eq : pk2_21_5_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_0_0.cutWeight 2) (fun _ => pk2_21_5_0_0.initialMass) pk2_21_5_0_0_pointTab pk2_21_5_0_0_pointRun]; decide +kernel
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
private def pk2_21_5_4_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML516).getD i (fun _ => 0)
private theorem pk2_21_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_4_0.cutWeight 0) i k = pk2_21_5_4_0_seedTab i k := running_eq_table_fast 25 (pk2_21_5_4_0.cutWeight 0) pk2_21_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_5_4_0_seedLimit_eq : pk2_21_5_4_0.seedLimit = (121472358356233949795991863 / 99879219176454900 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_4_0.cutWeight 0) pk2_21_5_4_0.history pk2_21_5_4_0_seedTab pk2_21_5_4_0_seedRun]; decide +kernel
private def pk2_21_5_4_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML517).getD i (fun _ => 0)
private theorem pk2_21_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_4_0.cutWeight 2) i k = pk2_21_5_4_0_pointTab i k := running_eq_table_fast 25 (pk2_21_5_4_0.cutWeight 2) pk2_21_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_5_4_0_pointLimit_eq : pk2_21_5_4_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_4_0.cutWeight 2) (fun _ => pk2_21_5_4_0.initialMass) pk2_21_5_4_0_pointTab pk2_21_5_4_0_pointRun]; decide +kernel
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
def pk2_24_16_0_0 : Profile := ⟨HS270, ML538, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_24_16_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML536).getD i (fun _ => 0)
private theorem pk2_24_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_16_0_0.cutWeight 0) i k = pk2_24_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_24_16_0_0.cutWeight 0) pk2_24_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_16_0_0_seedLimit_eq : pk2_24_16_0_0.seedLimit = (822174499754889085067279 / 528775850400200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_16_0_0.cutWeight 0) pk2_24_16_0_0.history pk2_24_16_0_0_seedTab pk2_24_16_0_0_seedRun]; decide +kernel
private def pk2_24_16_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML537).getD i (fun _ => 0)
private theorem pk2_24_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_16_0_0.cutWeight 2) i k = pk2_24_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_24_16_0_0.cutWeight 2) pk2_24_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_16_0_0_pointLimit_eq : pk2_24_16_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_16_0_0.cutWeight 2) (fun _ => pk2_24_16_0_0.initialMass) pk2_24_16_0_0_pointTab pk2_24_16_0_0_pointRun]; decide +kernel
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
def pk2_24_24_8_0 : Profile := ⟨HS271, ML541, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_24_24_8_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML539).getD i (fun _ => 0)
private theorem pk2_24_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_24_8_0.cutWeight 0) i k = pk2_24_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_24_24_8_0.cutWeight 0) pk2_24_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_24_8_0_seedLimit_eq : pk2_24_24_8_0.seedLimit = (93597187903729449023863 / 62245908667800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_24_8_0.cutWeight 0) pk2_24_24_8_0.history pk2_24_24_8_0_seedTab pk2_24_24_8_0_seedRun]; decide +kernel
private def pk2_24_24_8_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML540).getD i (fun _ => 0)
private theorem pk2_24_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_24_8_0.cutWeight 2) i k = pk2_24_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_24_24_8_0.cutWeight 2) pk2_24_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_24_8_0_pointLimit_eq : pk2_24_24_8_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_24_8_0.cutWeight 2) (fun _ => pk2_24_24_8_0.initialMass) pk2_24_24_8_0_pointTab pk2_24_24_8_0_pointRun]; decide +kernel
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
def pk2_24_8_0_0 : Profile := ⟨HS272, ML544, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_24_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML542).getD i (fun _ => 0)
private theorem pk2_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_0_0.cutWeight 0) i k = pk2_24_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_24_8_0_0.cutWeight 0) pk2_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_8_0_0_seedLimit_eq : pk2_24_8_0_0.seedLimit = (5917532477796302462601 / 3851072632225 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_0_0.cutWeight 0) pk2_24_8_0_0.history pk2_24_8_0_0_seedTab pk2_24_8_0_0_seedRun]; decide +kernel
private def pk2_24_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML543).getD i (fun _ => 0)
private theorem pk2_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_0_0.cutWeight 2) i k = pk2_24_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_24_8_0_0.cutWeight 2) pk2_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_8_0_0_pointLimit_eq : pk2_24_8_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_0_0.cutWeight 2) (fun _ => pk2_24_8_0_0.initialMass) pk2_24_8_0_0_pointTab pk2_24_8_0_0_pointRun]; decide +kernel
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
private def pk2_24_8_8_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML542).getD i (fun _ => 0)
private theorem pk2_24_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_8_0.cutWeight 0) i k = pk2_24_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_24_8_8_0.cutWeight 0) pk2_24_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_8_8_0_seedLimit_eq : pk2_24_8_8_0.seedLimit = (46830602962633779592907 / 31122954333900 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_8_0.cutWeight 0) pk2_24_8_8_0.history pk2_24_8_8_0_seedTab pk2_24_8_8_0_seedRun]; decide +kernel
private def pk2_24_8_8_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML543).getD i (fun _ => 0)
private theorem pk2_24_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_8_0.cutWeight 2) i k = pk2_24_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_24_8_8_0.cutWeight 2) pk2_24_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_8_8_0_pointLimit_eq : pk2_24_8_8_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_8_0.cutWeight 2) (fun _ => pk2_24_8_8_0.initialMass) pk2_24_8_8_0_pointTab pk2_24_8_8_0_pointRun]; decide +kernel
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
def pk2_25_16_16_0 : Profile := ⟨HS274, ML548, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_25_16_16_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML546).getD i (fun _ => 0)
private theorem pk2_25_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_16_16_0.cutWeight 0) i k = pk2_25_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_25_16_16_0.cutWeight 0) pk2_25_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_16_16_0_seedLimit_eq : pk2_25_16_16_0.seedLimit = (812043958200513861371279 / 528775850400200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_16_16_0.cutWeight 0) pk2_25_16_16_0.history pk2_25_16_16_0_seedTab pk2_25_16_16_0_seedRun]; decide +kernel
private def pk2_25_16_16_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML547).getD i (fun _ => 0)
private theorem pk2_25_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_16_16_0.cutWeight 2) i k = pk2_25_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_25_16_16_0.cutWeight 2) pk2_25_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_16_16_0_pointLimit_eq : pk2_25_16_16_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_16_16_0.cutWeight 2) (fun _ => pk2_25_16_16_0.initialMass) pk2_25_16_16_0_pointTab pk2_25_16_16_0_pointRun]; decide +kernel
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
private def pk2_25_24_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML539).getD i (fun _ => 0)
private theorem pk2_25_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_0_0.cutWeight 0) i k = pk2_25_24_0_0_seedTab i k := running_eq_table_fast 25 (pk2_25_24_0_0.cutWeight 0) pk2_25_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_24_0_0_seedLimit_eq : pk2_25_24_0_0.seedLimit = (46718328550918226042307 / 30808581057800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_0_0.cutWeight 0) pk2_25_24_0_0.history pk2_25_24_0_0_seedTab pk2_25_24_0_0_seedRun]; decide +kernel
private def pk2_25_24_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML540).getD i (fun _ => 0)
private theorem pk2_25_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_0_0.cutWeight 2) i k = pk2_25_24_0_0_pointTab i k := running_eq_table_fast 25 (pk2_25_24_0_0.cutWeight 2) pk2_25_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_24_0_0_pointLimit_eq : pk2_25_24_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_0_0.cutWeight 2) (fun _ => pk2_25_24_0_0.initialMass) pk2_25_24_0_0_pointTab pk2_25_24_0_0_pointRun]; decide +kernel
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
def pk2_25_24_24_0 : Profile := ⟨HS276, ML552, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_25_24_24_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML550).getD i (fun _ => 0)
private theorem pk2_25_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_24_0.cutWeight 0) i k = pk2_25_24_24_0_seedTab i k := running_eq_table_fast 25 (pk2_25_24_24_0.cutWeight 0) pk2_25_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_24_24_0_seedLimit_eq : pk2_25_24_24_0.seedLimit = (92404650907435576079863 / 62245908667800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_24_0.cutWeight 0) pk2_25_24_24_0.history pk2_25_24_24_0_seedTab pk2_25_24_24_0_seedRun]; decide +kernel
private def pk2_25_24_24_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML551).getD i (fun _ => 0)
private theorem pk2_25_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_24_0.cutWeight 2) i k = pk2_25_24_24_0_pointTab i k := running_eq_table_fast 25 (pk2_25_24_24_0.cutWeight 2) pk2_25_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_24_24_0_pointLimit_eq : pk2_25_24_24_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_24_0.cutWeight 2) (fun _ => pk2_25_24_24_0.initialMass) pk2_25_24_24_0_pointTab pk2_25_24_24_0_pointRun]; decide +kernel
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
private def pk2_25_24_8_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML539).getD i (fun _ => 0)
private theorem pk2_25_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_8_0.cutWeight 0) i k = pk2_25_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_25_24_8_0.cutWeight 0) pk2_25_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_24_8_0_seedLimit_eq : pk2_25_24_8_0.seedLimit = (92404650907435576079863 / 62245908667800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_8_0.cutWeight 0) pk2_25_24_8_0.history pk2_25_24_8_0_seedTab pk2_25_24_8_0_seedRun]; decide +kernel
private def pk2_25_24_8_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML540).getD i (fun _ => 0)
private theorem pk2_25_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_8_0.cutWeight 2) i k = pk2_25_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_25_24_8_0.cutWeight 2) pk2_25_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_24_8_0_pointLimit_eq : pk2_25_24_8_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_8_0.cutWeight 2) (fun _ => pk2_25_24_8_0.initialMass) pk2_25_24_8_0_pointTab pk2_25_24_8_0_pointRun]; decide +kernel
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
private def pk2_25_25_24_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML550).getD i (fun _ => 0)
private theorem pk2_25_25_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_24_0.cutWeight 0) i k = pk2_25_25_24_0_seedTab i k := running_eq_table_fast 25 (pk2_25_25_24_0.cutWeight 0) pk2_25_25_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_25_24_0_seedLimit_eq : pk2_25_25_24_0.seedLimit = (91372466343411726729463 / 62245908667800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_24_0.cutWeight 0) pk2_25_25_24_0.history pk2_25_25_24_0_seedTab pk2_25_25_24_0_seedRun]; decide +kernel
private def pk2_25_25_24_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML551).getD i (fun _ => 0)
private theorem pk2_25_25_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_24_0.cutWeight 2) i k = pk2_25_25_24_0_pointTab i k := running_eq_table_fast 25 (pk2_25_25_24_0.cutWeight 2) pk2_25_25_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_25_24_0_pointLimit_eq : pk2_25_25_24_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_24_0.cutWeight 2) (fun _ => pk2_25_25_24_0.initialMass) pk2_25_25_24_0_pointTab pk2_25_25_24_0_pointRun]; decide +kernel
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
private def pk2_25_25_8_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML539).getD i (fun _ => 0)
private theorem pk2_25_25_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_8_0.cutWeight 0) i k = pk2_25_25_8_0_seedTab i k := running_eq_table_fast 25 (pk2_25_25_8_0.cutWeight 0) pk2_25_25_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_25_8_0_seedLimit_eq : pk2_25_25_8_0.seedLimit = (91372466343411726729463 / 62245908667800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_8_0.cutWeight 0) pk2_25_25_8_0.history pk2_25_25_8_0_seedTab pk2_25_25_8_0_seedRun]; decide +kernel
private def pk2_25_25_8_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML540).getD i (fun _ => 0)
private theorem pk2_25_25_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_8_0.cutWeight 2) i k = pk2_25_25_8_0_pointTab i k := running_eq_table_fast 25 (pk2_25_25_8_0.cutWeight 2) pk2_25_25_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_25_8_0_pointLimit_eq : pk2_25_25_8_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_8_0.cutWeight 2) (fun _ => pk2_25_25_8_0.initialMass) pk2_25_25_8_0_pointTab pk2_25_25_8_0_pointRun]; decide +kernel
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
def pk2_28_0_0_0 : Profile := ⟨HS280, ML558, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_28_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML556).getD i (fun _ => 0)
private theorem pk2_28_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_0_0_0.cutWeight 0) i k = pk2_28_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_0_0_0.cutWeight 0) pk2_28_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_0_0_0_seedLimit_eq : pk2_28_0_0_0.seedLimit = (30311053193995962800253 / 21151034016008 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_0_0_0.cutWeight 0) pk2_28_0_0_0.history pk2_28_0_0_0_seedTab pk2_28_0_0_0_seedRun]; decide +kernel
private def pk2_28_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML557).getD i (fun _ => 0)
private theorem pk2_28_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_0_0_0.cutWeight 2) i k = pk2_28_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_0_0_0.cutWeight 2) pk2_28_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_0_0_0_pointLimit_eq : pk2_28_0_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_0_0_0.cutWeight 2) (fun _ => pk2_28_0_0_0.initialMass) pk2_28_0_0_0_pointTab pk2_28_0_0_0_pointRun]; decide +kernel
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
def pk2_28_12_0_0 : Profile := ⟨HS281, ML561, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_28_12_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML559).getD i (fun _ => 0)
private theorem pk2_28_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_0_0.cutWeight 0) i k = pk2_28_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_12_0_0.cutWeight 0) pk2_28_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_12_0_0_seedLimit_eq : pk2_28_12_0_0.seedLimit = (217665473185409614440067 / 166366337712120 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_0_0.cutWeight 0) pk2_28_12_0_0.history pk2_28_12_0_0_seedTab pk2_28_12_0_0_seedRun]; decide +kernel
private def pk2_28_12_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML560).getD i (fun _ => 0)
private theorem pk2_28_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_0_0.cutWeight 2) i k = pk2_28_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_12_0_0.cutWeight 2) pk2_28_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_12_0_0_pointLimit_eq : pk2_28_12_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_0_0.cutWeight 2) (fun _ => pk2_28_12_0_0.initialMass) pk2_28_12_0_0_pointTab pk2_28_12_0_0_pointRun]; decide +kernel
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
def pk2_28_12_12_0 : Profile := ⟨HS282, ML564, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_28_12_12_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML562).getD i (fun _ => 0)
private theorem pk2_28_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_12_0.cutWeight 0) i k = pk2_28_12_12_0_seedTab i k := running_eq_table_fast 25 (pk2_28_12_12_0.cutWeight 0) pk2_28_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_12_12_0_seedLimit_eq : pk2_28_12_12_0.seedLimit = (19526860580684956222069 / 16976156909400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_12_0.cutWeight 0) pk2_28_12_12_0.history pk2_28_12_12_0_seedTab pk2_28_12_12_0_seedRun]; decide +kernel
private def pk2_28_12_12_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML563).getD i (fun _ => 0)
private theorem pk2_28_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_12_0.cutWeight 2) i k = pk2_28_12_12_0_pointTab i k := running_eq_table_fast 25 (pk2_28_12_12_0.cutWeight 2) pk2_28_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_12_12_0_pointLimit_eq : pk2_28_12_12_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_12_0.cutWeight 2) (fun _ => pk2_28_12_12_0.initialMass) pk2_28_12_12_0_pointTab pk2_28_12_12_0_pointRun]; decide +kernel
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
def pk2_28_16_0_0 : Profile := ⟨HS283, ML567, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_28_16_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML565).getD i (fun _ => 0)
private theorem pk2_28_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_16_0_0.cutWeight 0) i k = pk2_28_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_16_0_0.cutWeight 0) pk2_28_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_16_0_0_seedLimit_eq : pk2_28_16_0_0.seedLimit = (94654062498770779399527 / 66096981300025 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_16_0_0.cutWeight 0) pk2_28_16_0_0.history pk2_28_16_0_0_seedTab pk2_28_16_0_0_seedRun]; decide +kernel
private def pk2_28_16_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML566).getD i (fun _ => 0)
private theorem pk2_28_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_16_0_0.cutWeight 2) i k = pk2_28_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_16_0_0.cutWeight 2) pk2_28_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_16_0_0_pointLimit_eq : pk2_28_16_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_16_0_0.cutWeight 2) (fun _ => pk2_28_16_0_0.initialMass) pk2_28_16_0_0_pointTab pk2_28_16_0_0_pointRun]; decide +kernel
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
def pk2_28_20_20_0 : Profile := ⟨HS284, ML570, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_28_20_20_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML568).getD i (fun _ => 0)
private theorem pk2_28_20_20_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_20_0.cutWeight 0) i k = pk2_28_20_20_0_seedTab i k := running_eq_table_fast 25 (pk2_28_20_20_0.cutWeight 0) pk2_28_20_20_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_20_20_0_seedLimit_eq : pk2_28_20_20_0.seedLimit = (8583333216590029442238611 / 7138473980402700 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_20_0.cutWeight 0) pk2_28_20_20_0.history pk2_28_20_20_0_seedTab pk2_28_20_20_0_seedRun]; decide +kernel
private def pk2_28_20_20_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML569).getD i (fun _ => 0)
private theorem pk2_28_20_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_20_0.cutWeight 2) i k = pk2_28_20_20_0_pointTab i k := running_eq_table_fast 25 (pk2_28_20_20_0.cutWeight 2) pk2_28_20_20_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_20_20_0_pointLimit_eq : pk2_28_20_20_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_20_0.cutWeight 2) (fun _ => pk2_28_20_20_0.initialMass) pk2_28_20_20_0_pointTab pk2_28_20_20_0_pointRun]; decide +kernel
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
def pk2_28_20_4_0 : Profile := ⟨HS285, ML573, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_28_20_4_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML571).getD i (fun _ => 0)
private theorem pk2_28_20_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_4_0.cutWeight 0) i k = pk2_28_20_4_0_seedTab i k := running_eq_table_fast 25 (pk2_28_20_4_0.cutWeight 0) pk2_28_20_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_20_4_0_seedLimit_eq : pk2_28_20_4_0.seedLimit = (8583333216590029442238611 / 7138473980402700 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_4_0.cutWeight 0) pk2_28_20_4_0.history pk2_28_20_4_0_seedTab pk2_28_20_4_0_seedRun]; decide +kernel
private def pk2_28_20_4_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML572).getD i (fun _ => 0)
private theorem pk2_28_20_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_4_0.cutWeight 2) i k = pk2_28_20_4_0_pointTab i k := running_eq_table_fast 25 (pk2_28_20_4_0.cutWeight 2) pk2_28_20_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_20_4_0_pointLimit_eq : pk2_28_20_4_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_4_0.cutWeight 2) (fun _ => pk2_28_20_4_0.initialMass) pk2_28_20_4_0_pointTab pk2_28_20_4_0_pointRun]; decide +kernel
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
def pk2_28_24_0_0 : Profile := ⟨HS286, ML576, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_28_24_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML574).getD i (fun _ => 0)
private theorem pk2_28_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_0_0.cutWeight 0) i k = pk2_28_24_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_24_0_0.cutWeight 0) pk2_28_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_24_0_0_seedLimit_eq : pk2_28_24_0_0.seedLimit = (5434791978801414171353 / 3851072632225 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_0_0.cutWeight 0) pk2_28_24_0_0.history pk2_28_24_0_0_seedTab pk2_28_24_0_0_seedRun]; decide +kernel
private def pk2_28_24_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML575).getD i (fun _ => 0)
private theorem pk2_28_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_0_0.cutWeight 2) i k = pk2_28_24_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_24_0_0.cutWeight 2) pk2_28_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_24_0_0_pointLimit_eq : pk2_28_24_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_0_0.cutWeight 2) (fun _ => pk2_28_24_0_0.initialMass) pk2_28_24_0_0_pointTab pk2_28_24_0_0_pointRun]; decide +kernel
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
def pk2_28_24_24_0 : Profile := ⟨HS287, ML579, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_28_24_24_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML577).getD i (fun _ => 0)
private theorem pk2_28_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_24_0.cutWeight 0) i k = pk2_28_24_24_0_seedTab i k := running_eq_table_fast 25 (pk2_28_24_24_0.cutWeight 0) pk2_28_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_24_24_0_seedLimit_eq : pk2_28_24_24_0.seedLimit = (85944090619311221165779 / 62245908667800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_24_0.cutWeight 0) pk2_28_24_24_0.history pk2_28_24_24_0_seedTab pk2_28_24_24_0_seedRun]; decide +kernel
private def pk2_28_24_24_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML578).getD i (fun _ => 0)
private theorem pk2_28_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_24_0.cutWeight 2) i k = pk2_28_24_24_0_pointTab i k := running_eq_table_fast 25 (pk2_28_24_24_0.cutWeight 2) pk2_28_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_24_24_0_pointLimit_eq : pk2_28_24_24_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_24_0.cutWeight 2) (fun _ => pk2_28_24_24_0.initialMass) pk2_28_24_24_0_pointTab pk2_28_24_24_0_pointRun]; decide +kernel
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
def pk2_28_24_8_0 : Profile := ⟨HS288, ML582, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_28_24_8_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML580).getD i (fun _ => 0)
private theorem pk2_28_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_8_0.cutWeight 0) i k = pk2_28_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_28_24_8_0.cutWeight 0) pk2_28_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_24_8_0_seedLimit_eq : pk2_28_24_8_0.seedLimit = (85944090619311221165779 / 62245908667800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_8_0.cutWeight 0) pk2_28_24_8_0.history pk2_28_24_8_0_seedTab pk2_28_24_8_0_seedRun]; decide +kernel
private def pk2_28_24_8_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML581).getD i (fun _ => 0)
private theorem pk2_28_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_8_0.cutWeight 2) i k = pk2_28_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_28_24_8_0.cutWeight 2) pk2_28_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_24_8_0_pointLimit_eq : pk2_28_24_8_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_8_0.cutWeight 2) (fun _ => pk2_28_24_8_0.initialMass) pk2_28_24_8_0_pointTab pk2_28_24_8_0_pointRun]; decide +kernel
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
def pk2_28_28_12_0 : Profile := ⟨HS289, ML585, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_28_28_12_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML583).getD i (fun _ => 0)
private theorem pk2_28_28_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_12_0.cutWeight 0) i k = pk2_28_28_12_0_seedTab i k := running_eq_table_fast 25 (pk2_28_28_12_0.cutWeight 0) pk2_28_28_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_28_12_0_seedLimit_eq : pk2_28_28_12_0.seedLimit = (9754700560132735816223 / 8488078454700 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_12_0.cutWeight 0) pk2_28_28_12_0.history pk2_28_28_12_0_seedTab pk2_28_28_12_0_seedRun]; decide +kernel
private def pk2_28_28_12_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML584).getD i (fun _ => 0)
private theorem pk2_28_28_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_12_0.cutWeight 2) i k = pk2_28_28_12_0_pointTab i k := running_eq_table_fast 25 (pk2_28_28_12_0.cutWeight 2) pk2_28_28_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_28_12_0_pointLimit_eq : pk2_28_28_12_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_12_0.cutWeight 2) (fun _ => pk2_28_28_12_0.initialMass) pk2_28_28_12_0_pointTab pk2_28_28_12_0_pointRun]; decide +kernel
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
def pk2_28_28_24_0 : Profile := ⟨HS290, ML588, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_28_28_24_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML586).getD i (fun _ => 0)
private theorem pk2_28_28_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_24_0.cutWeight 0) i k = pk2_28_28_24_0_seedTab i k := running_eq_table_fast 25 (pk2_28_28_24_0.cutWeight 0) pk2_28_28_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_28_24_0_seedLimit_eq : pk2_28_28_24_0.seedLimit = (21653253475738533573179 / 16976156909400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_24_0.cutWeight 0) pk2_28_28_24_0.history pk2_28_28_24_0_seedTab pk2_28_28_24_0_seedRun]; decide +kernel
private def pk2_28_28_24_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML587).getD i (fun _ => 0)
private theorem pk2_28_28_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_24_0.cutWeight 2) i k = pk2_28_28_24_0_pointTab i k := running_eq_table_fast 25 (pk2_28_28_24_0.cutWeight 2) pk2_28_28_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_28_24_0_pointLimit_eq : pk2_28_28_24_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_24_0.cutWeight 2) (fun _ => pk2_28_28_24_0.initialMass) pk2_28_28_24_0_pointTab pk2_28_28_24_0_pointRun]; decide +kernel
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
def pk2_28_28_28_0 : Profile := ⟨HS291, ML591, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_28_28_28_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML589).getD i (fun _ => 0)
private theorem pk2_28_28_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_28_0.cutWeight 0) i k = pk2_28_28_28_0_seedTab i k := running_eq_table_fast 25 (pk2_28_28_28_0.cutWeight 0) pk2_28_28_28_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_28_28_0_seedLimit_eq : pk2_28_28_28_0.seedLimit = (9754700560132735816223 / 8488078454700 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_28_0.cutWeight 0) pk2_28_28_28_0.history pk2_28_28_28_0_seedTab pk2_28_28_28_0_seedRun]; decide +kernel
private def pk2_28_28_28_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML590).getD i (fun _ => 0)
private theorem pk2_28_28_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_28_0.cutWeight 2) i k = pk2_28_28_28_0_pointTab i k := running_eq_table_fast 25 (pk2_28_28_28_0.cutWeight 2) pk2_28_28_28_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_28_28_0_pointLimit_eq : pk2_28_28_28_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_28_0.cutWeight 2) (fun _ => pk2_28_28_28_0.initialMass) pk2_28_28_28_0_pointTab pk2_28_28_28_0_pointRun]; decide +kernel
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
def pk2_28_8_0_0 : Profile := ⟨HS292, ML594, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_28_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML592).getD i (fun _ => 0)
private theorem pk2_28_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_0_0.cutWeight 0) i k = pk2_28_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_8_0_0.cutWeight 0) pk2_28_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_8_0_0_seedLimit_eq : pk2_28_8_0_0.seedLimit = (1740400860713570675413 / 1232343242312 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_0_0.cutWeight 0) pk2_28_8_0_0.history pk2_28_8_0_0_seedTab pk2_28_8_0_0_seedRun]; decide +kernel
private def pk2_28_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML593).getD i (fun _ => 0)
private theorem pk2_28_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_0_0.cutWeight 2) i k = pk2_28_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_8_0_0.cutWeight 2) pk2_28_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_8_0_0_pointLimit_eq : pk2_28_8_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_0_0.cutWeight 2) (fun _ => pk2_28_8_0_0.initialMass) pk2_28_8_0_0_pointTab pk2_28_8_0_0_pointRun]; decide +kernel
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
def pk2_28_8_8_0 : Profile := ⟨HS293, ML597, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_28_8_8_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML595).getD i (fun _ => 0)
private theorem pk2_28_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_8_0.cutWeight 0) i k = pk2_28_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_28_8_8_0.cutWeight 0) pk2_28_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_8_8_0_seedLimit_eq : pk2_28_8_8_0.seedLimit = (8600810864084933132773 / 6224590866780 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_8_0.cutWeight 0) pk2_28_8_8_0.history pk2_28_8_8_0_seedTab pk2_28_8_8_0_seedRun]; decide +kernel
private def pk2_28_8_8_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML596).getD i (fun _ => 0)
private theorem pk2_28_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_8_0.cutWeight 2) i k = pk2_28_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_28_8_8_0.cutWeight 2) pk2_28_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_8_8_0_pointLimit_eq : pk2_28_8_8_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_8_0.cutWeight 2) (fun _ => pk2_28_8_8_0.initialMass) pk2_28_8_8_0_pointTab pk2_28_8_8_0_pointRun]; decide +kernel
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
private def pk2_29_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML556).getD i (fun _ => 0)
private theorem pk2_29_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_0_0_0.cutWeight 0) i k = pk2_29_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_0_0_0.cutWeight 0) pk2_29_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_0_0_0_seedLimit_eq : pk2_29_0_0_0.seedLimit = (30108442362908458326333 / 21151034016008 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_0_0_0.cutWeight 0) pk2_29_0_0_0.history pk2_29_0_0_0_seedTab pk2_29_0_0_0_seedRun]; decide +kernel
private def pk2_29_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML557).getD i (fun _ => 0)
private theorem pk2_29_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_0_0_0.cutWeight 2) i k = pk2_29_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_0_0_0.cutWeight 2) pk2_29_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_0_0_0_pointLimit_eq : pk2_29_0_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_0_0_0.cutWeight 2) (fun _ => pk2_29_0_0_0.initialMass) pk2_29_0_0_0_pointTab pk2_29_0_0_0_pointRun]; decide +kernel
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
private def pk2_29_12_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML559).getD i (fun _ => 0)
private theorem pk2_29_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_0_0.cutWeight 0) i k = pk2_29_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_12_0_0.cutWeight 0) pk2_29_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_12_0_0_seedLimit_eq : pk2_29_12_0_0.seedLimit = (216071810108544166051267 / 166366337712120 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_0_0.cutWeight 0) pk2_29_12_0_0.history pk2_29_12_0_0_seedTab pk2_29_12_0_0_seedRun]; decide +kernel
private def pk2_29_12_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML560).getD i (fun _ => 0)
private theorem pk2_29_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_0_0.cutWeight 2) i k = pk2_29_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_12_0_0.cutWeight 2) pk2_29_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_12_0_0_pointLimit_eq : pk2_29_12_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_0_0.cutWeight 2) (fun _ => pk2_29_12_0_0.initialMass) pk2_29_12_0_0_pointTab pk2_29_12_0_0_pointRun]; decide +kernel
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
def pk2_29_12_4_0 : Profile := ⟨HS296, ML602, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_29_12_4_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML600).getD i (fun _ => 0)
private theorem pk2_29_12_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_4_0.cutWeight 0) i k = pk2_29_12_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_12_4_0.cutWeight 0) pk2_29_12_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_12_4_0_seedLimit_eq : pk2_29_12_4_0.seedLimit = (195155472795764560966697 / 166366337712120 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_4_0.cutWeight 0) pk2_29_12_4_0.history pk2_29_12_4_0_seedTab pk2_29_12_4_0_seedRun]; decide +kernel
private def pk2_29_12_4_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML601).getD i (fun _ => 0)
private theorem pk2_29_12_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_4_0.cutWeight 2) i k = pk2_29_12_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_12_4_0.cutWeight 2) pk2_29_12_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_12_4_0_pointLimit_eq : pk2_29_12_4_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_4_0.cutWeight 2) (fun _ => pk2_29_12_4_0.initialMass) pk2_29_12_4_0_pointTab pk2_29_12_4_0_pointRun]; decide +kernel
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
def pk2_29_12_8_0 : Profile := ⟨HS297, ML605, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_29_12_8_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML603).getD i (fun _ => 0)
private theorem pk2_29_12_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_8_0.cutWeight 0) i k = pk2_29_12_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_12_8_0.cutWeight 0) pk2_29_12_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_12_8_0_seedLimit_eq : pk2_29_12_8_0.seedLimit = (10754047127422608653401 / 8488078454700 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_8_0.cutWeight 0) pk2_29_12_8_0.history pk2_29_12_8_0_seedTab pk2_29_12_8_0_seedRun]; decide +kernel
private def pk2_29_12_8_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML604).getD i (fun _ => 0)
private theorem pk2_29_12_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_8_0.cutWeight 2) i k = pk2_29_12_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_12_8_0.cutWeight 2) pk2_29_12_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_12_8_0_pointLimit_eq : pk2_29_12_8_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_8_0.cutWeight 2) (fun _ => pk2_29_12_8_0.initialMass) pk2_29_12_8_0_pointTab pk2_29_12_8_0_pointRun]; decide +kernel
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
private def pk2_29_13_12_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML562).getD i (fun _ => 0)
private theorem pk2_29_13_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_12_0.cutWeight 0) i k = pk2_29_13_12_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_12_0.cutWeight 0) pk2_29_13_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_12_0_seedLimit_eq : pk2_29_13_12_0.seedLimit = (19223489458823448636469 / 16976156909400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_12_0.cutWeight 0) pk2_29_13_12_0.history pk2_29_13_12_0_seedTab pk2_29_13_12_0_seedRun]; decide +kernel
private def pk2_29_13_12_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML563).getD i (fun _ => 0)
private theorem pk2_29_13_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_12_0.cutWeight 2) i k = pk2_29_13_12_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_12_0.cutWeight 2) pk2_29_13_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_12_0_pointLimit_eq : pk2_29_13_12_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_12_0.cutWeight 2) (fun _ => pk2_29_13_12_0.initialMass) pk2_29_13_12_0_pointTab pk2_29_13_12_0_pointRun]; decide +kernel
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
private def pk2_29_13_13_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML562).getD i (fun _ => 0)
private theorem pk2_29_13_13_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_13_0.cutWeight 0) i k = pk2_29_13_13_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_13_0.cutWeight 0) pk2_29_13_13_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_13_0_seedLimit_eq : pk2_29_13_13_0.seedLimit = (19167445732495308228469 / 16976156909400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_13_0.cutWeight 0) pk2_29_13_13_0.history pk2_29_13_13_0_seedTab pk2_29_13_13_0_seedRun]; decide +kernel
private def pk2_29_13_13_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML563).getD i (fun _ => 0)
private theorem pk2_29_13_13_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_13_0.cutWeight 2) i k = pk2_29_13_13_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_13_0.cutWeight 2) pk2_29_13_13_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_13_0_pointLimit_eq : pk2_29_13_13_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_13_0.cutWeight 2) (fun _ => pk2_29_13_13_0.initialMass) pk2_29_13_13_0_pointTab pk2_29_13_13_0_pointRun]; decide +kernel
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
private def pk2_29_13_5_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML600).getD i (fun _ => 0)
private theorem pk2_29_13_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_5_0.cutWeight 0) i k = pk2_29_13_5_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_5_0.cutWeight 0) pk2_29_13_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_5_0_seedLimit_eq : pk2_29_13_5_0.seedLimit = (193226870360371459018217 / 166366337712120 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_5_0.cutWeight 0) pk2_29_13_5_0.history pk2_29_13_5_0_seedTab pk2_29_13_5_0_seedRun]; decide +kernel
private def pk2_29_13_5_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML601).getD i (fun _ => 0)
private theorem pk2_29_13_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_5_0.cutWeight 2) i k = pk2_29_13_5_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_5_0.cutWeight 2) pk2_29_13_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_5_0_pointLimit_eq : pk2_29_13_5_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_5_0.cutWeight 2) (fun _ => pk2_29_13_5_0.initialMass) pk2_29_13_5_0_pointTab pk2_29_13_5_0_pointRun]; decide +kernel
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
private def pk2_29_13_8_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML603).getD i (fun _ => 0)
private theorem pk2_29_13_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_8_0.cutWeight 0) i k = pk2_29_13_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_8_0.cutWeight 0) pk2_29_13_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_8_0_seedLimit_eq : pk2_29_13_8_0.seedLimit = (10683670907148255288601 / 8488078454700 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_8_0.cutWeight 0) pk2_29_13_8_0.history pk2_29_13_8_0_seedTab pk2_29_13_8_0_seedRun]; decide +kernel
private def pk2_29_13_8_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML604).getD i (fun _ => 0)
private theorem pk2_29_13_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_8_0.cutWeight 2) i k = pk2_29_13_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_8_0.cutWeight 2) pk2_29_13_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_8_0_pointLimit_eq : pk2_29_13_8_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_8_0.cutWeight 2) (fun _ => pk2_29_13_8_0.initialMass) pk2_29_13_8_0_pointTab pk2_29_13_8_0_pointRun]; decide +kernel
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
private def pk2_29_16_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML565).getD i (fun _ => 0)
private theorem pk2_29_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_0_0.cutWeight 0) i k = pk2_29_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_16_0_0.cutWeight 0) pk2_29_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_16_0_0_seedLimit_eq : pk2_29_16_0_0.seedLimit = (94020903651622327918527 / 66096981300025 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_0_0.cutWeight 0) pk2_29_16_0_0.history pk2_29_16_0_0_seedTab pk2_29_16_0_0_seedRun]; decide +kernel
private def pk2_29_16_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML566).getD i (fun _ => 0)
private theorem pk2_29_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_0_0.cutWeight 2) i k = pk2_29_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_16_0_0.cutWeight 2) pk2_29_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_16_0_0_pointLimit_eq : pk2_29_16_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_0_0.cutWeight 2) (fun _ => pk2_29_16_0_0.initialMass) pk2_29_16_0_0_pointTab pk2_29_16_0_0_pointRun]; decide +kernel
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
def pk2_29_16_16_0 : Profile := ⟨HS303, ML613, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_29_16_16_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML611).getD i (fun _ => 0)
private theorem pk2_29_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_16_0.cutWeight 0) i k = pk2_29_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_16_16_0.cutWeight 0) pk2_29_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_16_16_0_seedLimit_eq : pk2_29_16_16_0.seedLimit = (94020903651622327918527 / 66096981300025 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_16_0.cutWeight 0) pk2_29_16_16_0.history pk2_29_16_16_0_seedTab pk2_29_16_16_0_seedRun]; decide +kernel
private def pk2_29_16_16_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML612).getD i (fun _ => 0)
private theorem pk2_29_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_16_0.cutWeight 2) i k = pk2_29_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_16_16_0.cutWeight 2) pk2_29_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_16_16_0_pointLimit_eq : pk2_29_16_16_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_16_0.cutWeight 2) (fun _ => pk2_29_16_16_0.initialMass) pk2_29_16_16_0_pointTab pk2_29_16_16_0_pointRun]; decide +kernel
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
private def pk2_29_17_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML565).getD i (fun _ => 0)
private theorem pk2_29_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_0_0.cutWeight 0) i k = pk2_29_17_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_17_0_0.cutWeight 0) pk2_29_17_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_17_0_0_seedLimit_eq : pk2_29_17_0_0.seedLimit = (93472881417819261438927 / 66096981300025 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_0_0.cutWeight 0) pk2_29_17_0_0.history pk2_29_17_0_0_seedTab pk2_29_17_0_0_seedRun]; decide +kernel
private def pk2_29_17_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML566).getD i (fun _ => 0)
private theorem pk2_29_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_0_0.cutWeight 2) i k = pk2_29_17_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_17_0_0.cutWeight 2) pk2_29_17_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_17_0_0_pointLimit_eq : pk2_29_17_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_0_0.cutWeight 2) (fun _ => pk2_29_17_0_0.initialMass) pk2_29_17_0_0_pointTab pk2_29_17_0_0_pointRun]; decide +kernel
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
private def pk2_29_17_16_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML611).getD i (fun _ => 0)
private theorem pk2_29_17_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_16_0.cutWeight 0) i k = pk2_29_17_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_17_16_0.cutWeight 0) pk2_29_17_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_17_16_0_seedLimit_eq : pk2_29_17_16_0.seedLimit = (93472881417819261438927 / 66096981300025 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_16_0.cutWeight 0) pk2_29_17_16_0.history pk2_29_17_16_0_seedTab pk2_29_17_16_0_seedRun]; decide +kernel
private def pk2_29_17_16_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML612).getD i (fun _ => 0)
private theorem pk2_29_17_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_16_0.cutWeight 2) i k = pk2_29_17_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_17_16_0.cutWeight 2) pk2_29_17_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_17_16_0_pointLimit_eq : pk2_29_17_16_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_16_0.cutWeight 2) (fun _ => pk2_29_17_16_0.initialMass) pk2_29_17_16_0_pointTab pk2_29_17_16_0_pointRun]; decide +kernel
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
private def pk2_29_17_1_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML565).getD i (fun _ => 0)
private theorem pk2_29_17_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_1_0.cutWeight 0) i k = pk2_29_17_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_17_1_0.cutWeight 0) pk2_29_17_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_17_1_0_seedLimit_eq : pk2_29_17_1_0.seedLimit = (93254674131513862905927 / 66096981300025 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_1_0.cutWeight 0) pk2_29_17_1_0.history pk2_29_17_1_0_seedTab pk2_29_17_1_0_seedRun]; decide +kernel
private def pk2_29_17_1_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML566).getD i (fun _ => 0)
private theorem pk2_29_17_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_1_0.cutWeight 2) i k = pk2_29_17_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_17_1_0.cutWeight 2) pk2_29_17_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_17_1_0_pointLimit_eq : pk2_29_17_1_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_1_0.cutWeight 2) (fun _ => pk2_29_17_1_0.initialMass) pk2_29_17_1_0_pointTab pk2_29_17_1_0_pointRun]; decide +kernel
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
private def pk2_29_1_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML556).getD i (fun _ => 0)
private theorem pk2_29_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_0_0.cutWeight 0) i k = pk2_29_1_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_1_0_0.cutWeight 0) pk2_29_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_1_0_0_seedLimit_eq : pk2_29_1_0_0.seedLimit = (29933075248091477052861 / 21151034016008 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_0_0.cutWeight 0) pk2_29_1_0_0.history pk2_29_1_0_0_seedTab pk2_29_1_0_0_seedRun]; decide +kernel
private def pk2_29_1_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML557).getD i (fun _ => 0)
private theorem pk2_29_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_0_0.cutWeight 2) i k = pk2_29_1_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_1_0_0.cutWeight 2) pk2_29_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_1_0_0_pointLimit_eq : pk2_29_1_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_0_0.cutWeight 2) (fun _ => pk2_29_1_0_0.initialMass) pk2_29_1_0_0_pointTab pk2_29_1_0_0_pointRun]; decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166063514816,0,0,511477456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112552665263,18316209015,0,192358046],
![0,0,0,0],
![0,0,0,0],
![2359066857573,121273737481,9064408606,394528395],
![9001812753,213257763,97541859,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,22886798,0,0],
![0,0,0,0],
![0,0,0,0],
![1440147002277,376169706680,82935273171,339340459],
![4976962609066,0,0,1068923684],
![39537648033386,0,0,0],
![0,695815925867,36851346416,0],
![20473782000431,189137505165,3751218639,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1038307659792,116190948319,19056147013,525518147]
  | some i => match i.val with
    | 1 => ![440666000435,126180484857,17725603151,407818012]
    | 3 => ![440666000435,126180484857,17725603151,407818012]
    | 4 => ![440666000435,126180484857,17725603151,407817864]
    | 5 => ![973291553276,92358602201,17695582709,561267301]
    | 7 => ![1040679126592,93098671899,19558169833,524210820]
    | 9 => ![918162147486,92358602201,17719835834,598050304]
    | 10 => ![1065310023155,95691425729,19732511359,510669772]
    | 12 => ![849986944105,94665539834,21181505687,648346902]
    | 13 => ![1234583984440,92358602201,17695582709,554797495]
    | 15 => ![995933000084,92358602201,17695582709,554797495]
    | 16 => ![937788598824,92358602201,17695582709,584928641]
    | 17 => ![1077041114503,93930174174,17695582709,554797495]
    | 18 => ![1044552869187,93187253117,20887344623,522080584]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126122942821,17716553611,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,150110424,92886179,181365739,181365739,181365739,181365739,92886179,92830612,92830612,92830612,70336738,133179727,129410489,148042798,167105505],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,2569202,4276714,2098610,2098610,2098610,2098610,4276714,4279521,4279521,4279521,5708590,2924208,3006982,2603635,2286179]⟩,
⟨66736,126122942821,17716553611,135946601,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,150110424,92886179,181365739,181365739,181365739,181365739,92886179,92830612,92830612,92830612,70336738,133179726,129410489,148042798,167105505],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,2569202,4276714,2098610,2098610,2098610,2098610,4276714,4279521,4279521,4279521,5708590,2924208,3006982,2603635,2286179]⟩,
⟨66736,126122942821,17716553611,135946601,2863447,100334165,3946940,[64833847,64833847,64833847,64833847,64833847,64833847,64833847,53975813,76861004,76861004,150110424,92886179,181365739,181365739,181365739,181365739,92886179,92830612,92830612,92830612,70336739,133179726,129410489,148042798,167105505],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,2569202,4276714,2098610,2098610,2098610,2098610,4276714,4279521,4279521,4279521,5708590,2924208,3006982,2603635,2286179]⟩,
⟨53888,92316274869,16891577625,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,116031130,116031130,167985210,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,76042796,133179726,129410489,149149538,167105505],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3379925,3379925,2271529,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5267717,2924208,3006982,2585204,2286179]⟩,
⟨49888,93056011649,14537052863,0,0,0,0,[111204868,111204868,111204868,111204868,111204868,111204868,111204868,86539968,123232025,123232025,171271246,103252615,193947479,193947479,193947479,193947479,103252615,103252615,103252615,103252615,77091777,133694984,131606359,149352997,167105505],[3541928,3541928,3541928,3541928,3541928,3541928,3541928,4601088,3178304,3178304,2220533,3823566,1946645,1946645,1946645,1946645,3823566,3823566,3823566,3823566,5195154,2912893,2958760,2581816,2286179]⟩,
⟨53272,92316274869,17710831899,0,0,0,0,[98112947,98112946,98112947,98112947,98112947,98112947,98112947,77346136,110140104,110140104,165296916,96609711,181365739,181365739,181365739,181365739,96609711,96554423,96554423,96554423,75184628,133179726,129410489,148983089,167105505],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,2316298,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5327081,2924208,3006982,2587976,2286179]⟩,
⟨58946,95647599134,19722588372,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,172472330,103782462,194942732,194942732,194942732,194942732,103782462,103782462,103782462,103782462,77475191,135500133,131780058,149427364,167105505],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,2206026,3801167,1934624,1934624,1934624,1934624,3801167,3801167,3801167,3801167,5168631,2873251,2954945,2580577,2286179]⟩,
⟨51784,94622174731,14773192841,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,161972462,100166280,202924354,204911031,204911031,202924354,100166280,100166280,100166280,100166280,74123383,134785882,133519809,148777251,167105505],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,2371660,3954037,1838221,1821860,1821860,1838221,3954037,3954037,3954037,3954037,5407150,2888936,2916740,2591404,2286179]⟩,
⟨46746,92316274869,12628979700,0,0,0,0,[107746534,107746534,107746534,107746534,107746534,107746534,107746534,101090861,119508248,119508248,180726701,96609711,181365739,181365739,181365739,181365739,96609711,96554423,96554423,96554423,80110183,133179726,129410489,149938443,167105505],[3662176,3662176,3662176,3662176,3662176,3662176,3662176,3914951,3282567,3282567,2106328,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,4986355,2924208,3006982,2572066,2286179]⟩,
⟨49416,92316274869,14508414291,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423392,83182166,118450550,118450550,169089281,96609711,181365739,181365739,181365739,181365739,96609711,96554423,96554423,96554423,76395242,133179726,129410489,149217898,167105505],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3312182,3312182,2253142,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5243336,2924208,3006982,2584066,2286179]⟩,
⟨48940,92316274869,15000174719,0,0,0,0,[100210199,100210199,100210199,100210199,100210199,100210199,100210199,78818937,112237357,112237357,166253970,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,75490143,133179726,129410489,149042346,167105505],[3952180,3952180,3952180,3952180,3952180,3952180,3952180,5075677,3506028,3506028,2300359,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5305947,2924208,3006982,2586989,2286179]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,119508248,119508248,173044389,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,77657806,133179726,129410489,149462783,167105505],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3282567,3282567,2199117,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5155998,2924208,3006982,2579987,2286179]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806,111618806,111618806,111618806,111618806,111618806,111618806,86830657,123645964,123645964,171460142,106033609,202924354,202924354,202924354,202924354,106033609,106033609,106033609,106033609,77152077,133756657,133173077,149364693,167105505],[3527535,3527535,3527535,3527535,3527535,3527535,3527535,4583799,3166714,3166714,2218252,3721735,1838221,1838221,1838221,1838221,3721735,3721735,3721735,3721735,5190982,2911538,2924354,2581621,2286179]⟩,
⟨57995,116137900055,19046487375,0,0,0,0,[110951457,110951457,110951457,110951457,110951457,110951457,110951457,86362010,122978615,122978615,171155606,101350268,190374152,190374152,190374152,190374152,101350268,101350268,101350268,101350268,77054862,134797742,130982712,149345837,167105505],[3550739,3550739,3550739,3550739,3550739,3550739,3550739,4611672,3185399,3185399,2221930,3903985,1989805,1989805,1989805,1989805,3903985,3903985,3903985,3903985,5197707,2888676,2972455,2581935,2286179]⟩]
private theorem success : checkAll pk2_21_20_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_20_0 lg mn ≤ 107039560707305468 := by decide +kernel
theorem cert : Cert pk2_21_20_20_0 ![5000000000000,1490000000000,0,0] 107039560707305468 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_20_0 107039560707305468 ≤ 109545430231365574 := by decide +kernel
end pk2_21_20_20_0_v

namespace pk2_21_21_17_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487537450308,0,0,378990863],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,803982236,0,68152277],
![0,0,0,0],
![0,0,0,0],
![2267599158509,39239637417,10823511529,502180815],
![9308385036,82318820308,874418,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8661580,0,0],
![0,0,0,0],
![0,0,0,0],
![1347447116847,193075134283,80125926388,1527519751],
![4976962609066,186547445453,0,0],
![0,0,0,0],
![39537648033386,882553100080,14611882179,0],
![20473475428150,2452219000,25992730059,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1281788932428,106308830613,18840446827,560184342]
  | some i => match i.val with
    | 1 => ![440665677613,121107578497,18870467269,406539159]
    | 3 => ![415912314698,121107578497,18870467269,431080132]
    | 4 => ![415912314698,121107578497,18870467269,431080132]
    | 5 => ![1429990715115,106308830613,18840446827,499270035]
    | 7 => ![1449444275359,106308830613,18840446827,492715719]
    | 9 => ![1330449495362,106308830613,18840446827,539825035]
    | 10 => ![1564997131494,106308830613,18840446827,458309187]
    | 12 => ![1402062464903,106308830613,21487537547,509862424]
    | 13 => ![1851309421250,106308830613,18840446827,458309187]
    | 15 => ![1486145543950,106308830613,18840446827,480350381]
    | 16 => ![1652244535820,108138808163,19890763009,429039614]
    | 17 => ![1605330437909,107051226947,19325993849,441437015]
    | 18 => ![1737176415225,109937575131,22765131581,406593073]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,155837848,96372540,200339273,200339273,200339273,200339273,96372540,96372540,96372540,96372540,70722064,133179726,129410489,148117535,167105505],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,2473822,4114412,1869444,1869444,1869444,1869444,4114412,4114412,4114412,4114412,5677916,2924208,3006982,2602390,2286179]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,154630777,95678817,200339273,200339273,200339273,200339273,95678817,95626068,95626068,95626068,70336739,133179726,129410489,148042798,167105505],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,2493923,4143738,1869444,1869444,1869444,1869444,4143738,4145968,4145968,4145968,5708590,2924208,3006982,2603635,2286179]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,154630777,95678817,200339273,200339273,200339273,200339273,95678817,95626068,95626068,95626068,70336738,133179726,129410489,148042798,167105505],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,2493923,4143738,1869444,1869444,1869444,1869444,4143738,4145968,4145968,4145968,5708590,2924208,3006982,2603635,2286179]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,107308320,116263772,116263772,170456466,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,78533092,133179726,129410489,149632553,167105505],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3677413,3373411,3373411,2230374,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5095450,2924208,3006982,2577160,2286179]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422,117845422,117845422,117845422,117845422,117845422,117845422,108768140,117845422,117845422,170456466,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,78835914,133179726,129410489,149691288,167105505],[3329125,3329125,3329125,3329125,3329125,3329125,3329125,3626654,3329125,3329125,2230374,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5074503,2924208,3006982,2576182,2286179]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,175452703,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,76983593,133179726,129410489,149332014,167105505],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,2170029,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5202637,2924208,3006982,2582165,2286179]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,110767627,127240336,127240336,186890028,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,80634660,133179726,129410489,150040170,167105505],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3557131,3066073,3066073,2031887,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,4952312,2924208,3006982,2570372,2286179]⟩,
⟨51784,106260227800,12176495281,0,0,0,0,[113993085,113993085,113993085,113993085,113993085,113993085,113993085,105212537,113993085,113993085,178944779,110662224,218219330,218219330,218219330,218219330,110662224,110662224,110662224,110662224,78098347,133179726,132531065,149548230,167105505],[3444980,3444980,3444980,3444980,3444980,3444980,3444980,3750284,3444980,3444980,2127851,3560796,1712265,1712265,1712265,1712265,3560796,3560796,3560796,3560796,5125524,2924208,2938453,2578564,2286179]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,110767627,127240336,127240336,200339273,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,85091513,133179726,129410489,150904616,167105505],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3557131,3066073,3066073,1869444,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,4687236,2924208,3006982,2555976,2286179]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,110767627,120829392,120829392,183044962,106707911,200339273,200339273,200339273,200339273,106707911,106655441,106655441,106655441,79407223,133179726,129410489,149802098,167105505],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3557131,3245576,3245576,2078328,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5034982,2924208,3006982,2574337,2286179]⟩,
⟨48940,108089382139,11719194637,0,0,0,0,[134333876,134333876,134333876,134333876,134333876,134333876,134333876,123986537,134333876,134333876,191144490,110431857,207432812,207432812,202924354,207432812,110431857,110431857,110431857,110431857,81992786,134453809,130648512,150303591,167105505],[2898863,2898863,2898863,2898863,2898863,2898863,2898863,3157178,2898863,2898863,1980500,3568806,1801093,1801093,1838221,1801093,3568806,3568806,3568806,3568806,4871536,2896229,2979794,2565985,2286179]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519585,130519585,130519585,130519585,130519585,130519585,117621765,130519585,130519585,188856808,108401227,202924354,203618521,203618521,203618521,108401227,108401227,108401227,108401227,81262503,133696604,129982811,150161946,167105505],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3335388,2982626,2982626,2008131,3639412,1838221,1832504,1832504,1832504,3639412,3639412,3639412,3639412,4914970,2912857,2994413,2568344,2286179]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,195286040,120767914,226847837,226847837,226847837,226847837,120767914,120767914,120767914,120767914,83314867,135706161,134036984,150560020,167105505],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,1930478,3247297,1641208,1641208,1641208,1641208,3247297,3247297,3247297,3247297,4792904,2868727,2905382,2561715,2286179]⟩,
⟨45067,106260227800,11520359996,0,0,0,0,[104214393,104214393,104214393,104214393,104214393,104214393,104214393,96187069,104214393,104214393,170456466,106707911,200339273,200339273,200339273,200339273,106707911,106655441,106655441,106655441,76226123,133179726,129410489,149185096,167105505],[3784990,3784990,3784990,3784990,3784990,3784990,3784990,4122252,3784990,3784990,2230374,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5255035,2924208,3006982,2584612,2286179]⟩]
private theorem success : checkAll pk2_21_21_17_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_17_0 lg mn ≤ 110190095767006837 := by decide +kernel
theorem cert : Cert pk2_21_21_17_0 ![5000000000000,1490000000000,0,0] 110190095767006837 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_17_0 110190095767006837 ≤ 112595175048812219 := by decide +kernel
end pk2_21_21_17_0_v

namespace pk2_21_21_21_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166063514816,0,0,511477456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,637464908],
![112552665264,15415056272,0,0],
![0,0,0,0],
![0,0,0,0],
![2359066857573,122603318252,9681288915,0],
![9001812753,213257762,92261993,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,22885807,0,0],
![0,0,0,0],
![0,0,0,0],
![1440147002277,185186261105,0,1267889747],
![4976962609066,190983445575,82935273171,0],
![39537648033386,0,0,140374396],
![0,882553100080,36851346416,0],
![20473782000431,2400331943,3751218639,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036500140048,93930174174,17083982266,526508813]
  | some i => match i.val with
    | 1 => ![440666000434,128890493608,17114002705,407818012]
    | 3 => ![440666000434,128890493608,17114002705,407818012]
    | 4 => ![440666000434,128890493608,17114002705,407818012]
    | 5 => ![973291553275,93930174174,17083982266,561267301]
    | 7 => ![1014803086307,93930174174,19236332442,538440020]
    | 9 => ![918162147485,95259754943,17108235391,598050304]
    | 10 => ![1065310023154,99463637110,18897688372,510666278]
    | 12 => ![849986944104,97566692577,20539455129,648346902]
    | 13 => ![1235315293896,93930174174,17083982266,504219025]
    | 15 => ![995933000083,93930174174,17083982266,548816676]
    | 16 => ![966806812388,93941216364,17083982266,565528213]
    | 17 => ![1077041114502,93930174174,17108765073,504219025]
    | 18 => ![1025553122189,93930174174,20275744180,532528461]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,150110424,92886179,181365739,181365739,181365739,181365739,92886179,92830612,92830612,92830612,70336738,133179726,129410489,148042798,167105505],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,2569202,4276714,2098610,2098610,2098610,2098610,4276714,4279521,4279521,4279521,5708590,2924208,3006982,2603635,2286179]⟩,
⟨66736,128831732481,17105228294,135946601,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,150110424,92886179,181365739,181365739,181365739,181365739,92886179,92830612,92830612,92830612,70336738,133179726,129410489,148042798,167105505],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,2569202,4276714,2098610,2098610,2098610,2098610,4276714,4279521,4279521,4279521,5708590,2924208,3006982,2603635,2286179]⟩,
⟨66736,128831732481,17105228294,135946601,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,150110424,92886179,181365739,181365739,181365739,181365739,92886179,92830612,92830612,92830612,70336738,133179726,129410489,148042798,167105505],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,2569202,4276714,2098610,2098610,2098610,2098610,4276714,4279521,4279521,4279521,5708590,2924208,3006982,2603635,2286179]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,115377671,115377671,167985210,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,76042796,133179726,129410489,149149538,167105505],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3398221,3398221,2271529,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5267717,2924208,3006982,2585204,2286179]⟩,
⟨49888,93887139874,14356990481,0,0,0,0,[108439813,108439813,108439813,108439813,108439813,108439813,108439813,84598202,120466971,120466971,170009449,104294460,195904458,195904458,195904458,195904458,104294460,104294460,104294460,104294460,76688981,133179726,131947907,149274871,167105505],[3638070,3638070,3638070,3638070,3638070,3638070,3638070,4716576,3255724,3255724,2237818,3782206,1923009,1923009,1923009,1923009,3782206,3782206,3782206,3782206,5223017,2924208,2951259,2583117,2286179]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112946,98112947,98112947,98112947,98112947,98112947,98112947,77346136,110140104,110140104,165296916,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,75184628,133179726,129410489,148983089,167105505],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,2316298,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5327081,2924208,3006982,2587976,2286179]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,172472330,102979864,193435150,193435150,193435150,193435150,102979864,102979864,102979864,102979864,77475191,135347533,131516943,149427364,167105505],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,2206026,3835096,1952833,1952833,1952833,1952833,3835096,3835096,3835096,3835096,5168631,2876602,2960723,2580577,2286179]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,161972462,100166280,204705382,204705382,204705382,204705382,100166280,100166280,100166280,100166280,74123383,135711574,133483917,148777251,167105505],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,2371660,3954037,1823554,1823554,1823554,1823554,3954037,3954037,3954037,3954037,5407150,2868608,2917528,2591404,2286179]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,101145736,115377671,115377671,180762359,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,80121566,133179726,129410489,149940651,167105505],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,3912632,3398221,3398221,2105898,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,4985568,2924208,3006982,2572029,2286179]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423392,83182166,115377671,115377671,169089281,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,76395242,133179726,129410489,149217898,167105505],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3398221,3398221,2253142,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5243336,2924208,3006982,2584066,2286179]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016,103311016,103311016,103311016,103311016,103311016,103311016,80996492,115338173,115338173,167668988,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,75941850,133179726,129410489,149129959,167105505],[3821097,3821097,3821097,3821097,3821097,3821097,3821097,4930791,3399327,3399327,2276795,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5274700,2924208,3006982,2585530,2286179]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,115377671,115377671,173044389,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,77657806,133179726,129410489,149462783,167105505],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3398221,3398221,2199117,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5155998,2924208,3006982,2579987,2286179]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549,109588549,109588549,109588549,109588549,109588549,109588549,85404904,121615707,121615707,170533660,105460658,202924354,202924354,202924354,202924354,105460658,105460658,105460658,105460658,76856322,133179726,133173077,149307328,167105505],[3598128,3598128,3598128,3598128,3598128,3598128,3598128,4668597,3223560,3223560,2229442,3741657,1838221,1838221,1838221,1838221,3741657,3741657,3741657,3741657,5211441,2924208,2924354,2582576,2286179]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329,110758329,110758329,110758329,110758329,110758329,110758329,86226384,115377671,115377671,171067474,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,77026728,133179726,129410489,149340380,167105505],[3557454,3557454,3557454,3557454,3557454,3557454,3557454,4619739,3398221,3398221,2222994,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5199653,2924208,3006982,2582026,2286179]⟩]
private theorem success : checkAll pk2_21_21_21_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_21_0 lg mn ≤ 103720097402060511 := by decide +kernel
theorem cert : Cert pk2_21_21_21_0 ![5000000000000,1490000000000,0,0] 103720097402060511 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_21_0 103720097402060511 ≤ 106125533486190371 := by decide +kernel
end pk2_21_21_21_0_v

namespace pk2_21_21_4_0_v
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
![2359066857573,122603318252,8538515186,445106864],
![9001823800,213257762,1235035747,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,22885807,0,0],
![0,0,0,0],
![0,0,0,0],
![1440147002277,376169706680,82935273171,1408264142],
![4976962609066,0,0,0],
![41626062180798,0,0,0],
![0,679597177729,19015227810,0],
![21283517133019,202955922353,27857371745,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960716856637,103010857127,17107905943,569599601]
  | some i => match i.val with
    | 1 => ![440665989386,128890493608,17114002705,407817864]
    | 3 => ![440665989386,128890493608,17114002705,407818012]
    | 4 => ![440665989386,128890493608,17114002705,407818012]
    | 5 => ![973291537290,93930174174,17083982241,561267301]
    | 7 => ![1018652406874,94452324278,19136897046,536323260]
    | 9 => ![918162131501,95259754943,17108235391,598050304]
    | 10 => ![1065310007171,99463637110,18897688372,510666278]
    | 12 => ![849986933057,97566692577,20539471271,648346902]
    | 13 => ![1235315277912,93930174174,17083982241,504219025]
    | 15 => ![995932984099,93930174174,17083982241,548816676]
    | 16 => ![966806796404,93941216364,17083982241,565528213]
    | 17 => ![1077041098518,93930174174,17108765073,504219025]
    | 18 => ![1025553111141,93930174174,21052583518,532528461]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833847,64833847,64833847,64833847,64833847,64833847,64833847,53975814,76861004,76861004,150110424,92886179,181365739,181365739,181365739,181365739,92886179,92830612,92830612,92830612,70336739,133179726,129410489,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,2569202,4276714,2098610,2098610,2098610,2098610,4276714,4279521,4279521,4279521,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,150110424,92886179,181365739,181365739,181365739,181365739,92886179,92830612,92830612,92830612,70336738,133179726,129410489,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,2569202,4276714,2098610,2098610,2098610,2098610,4276714,4279521,4279521,4279521,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,150110424,92886179,181365739,181365739,181365739,181365739,92886179,92830612,92830612,92830612,70336738,133179726,129410489,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,2569202,4276714,2098610,2098610,2098610,2098610,4276714,4279521,4279521,4279521,5708590,2924208,3006982,2498629,2186703]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,115377671,115377671,167985210,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,76042796,133179726,129410489,155454965,174072210],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3398221,3398221,2271529,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5267717,2924208,3006982,2480198,2186703]⟩,
⟨49888,94409055090,14243918521,0,0,0,0,[108851148,108851148,108851148,108851148,108851148,108851148,108851148,84887062,120878305,120878305,170197156,103936882,195232791,195232791,195232791,195232791,103936882,103936882,103936882,103936882,76748902,133543262,131830682,155591920,174072210],[3623768,3623768,3623768,3623768,3623768,3623768,3623768,4699396,3244206,3244206,2234693,3794640,1931121,1931121,1931121,1931121,3794640,3794640,3794640,3794640,5218872,2916225,2953833,2477917,2186703]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947,98112946,98112947,98112947,98112947,98112947,98112947,77346136,110140104,110140104,165296916,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,75184628,133179726,129410489,155288516,174072210],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,2316298,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5327081,2924208,3006982,2482970,2186703]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,172472330,102979864,193435150,193435150,193435150,193435150,102979864,102979864,102979864,102979864,77475191,135347533,131516943,155732791,174072210],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,2206026,3835096,1952833,1952833,1952833,1952833,3835096,3835096,3835096,3835096,5168631,2876602,2960723,2475571,2186703]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,161972462,100166280,204705382,204705382,202924354,204705382,100166280,100166280,100166280,100166280,74123383,135711574,133483917,155082678,174072210],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,2371660,3954037,1823554,1823554,1838221,1823554,3954037,3954037,3954037,3954037,5407150,2868608,2917528,2486398,2186703]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,101145736,115377671,115377671,173044389,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,80121566,133179726,129410489,156246078,174072210],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,3912632,3398221,3398221,2199117,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,4985568,2924208,3006982,2467023,2186703]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423392,83182166,115377671,115377671,169089281,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,76395242,133179726,129410489,155523325,174072210],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3398221,3398221,2253142,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5243336,2924208,3006982,2479060,2186703]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016,103311016,103311016,103311016,103311016,103311016,103311016,80996492,115338173,115338173,167668988,96609711,181365739,181365739,181365739,181365739,96609711,96554423,96554423,96554423,75941850,133179727,129410489,155435386,174072210],[3821097,3821097,3821097,3821097,3821097,3821097,3821097,4930791,3399327,3399327,2276795,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5274700,2924208,3006982,2480524,2186703]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,115377671,115377671,173044389,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,77657806,133179726,129410489,155768210,174072210],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3398221,3398221,2199117,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5155998,2924208,3006982,2474982,2186703]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549,109588549,109588549,109588549,109588549,109588549,109588549,85404904,121615707,121615707,170533660,105460658,170456466,208170795,208170795,208170795,105460658,105460658,105460658,105460658,76856322,133179726,134088730,155612755,174072210],[3598128,3598128,3598128,3598128,3598128,3598128,3598128,4668597,3223560,3223560,2229442,3741657,2230374,1795016,1795016,1795016,3741657,3741657,3741657,3741657,5211441,2924208,2904246,2477570,2186703]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660273,102660274,102660274,102660274,102660274,102660274,102660274,80539507,114687431,114687431,167372030,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,75847054,133179726,129410489,155416999,174072210],[3848607,3848606,3848606,3848606,3848606,3848606,3848606,4957971,3420837,3420837,2281740,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5281257,2924208,3006982,2480830,2186703]⟩]
private theorem success : checkAll pk2_21_21_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_4_0 lg mn ≤ 106620857909965588 := by decide +kernel
theorem cert : Cert pk2_21_21_4_0 ![5000000000000,1490000000000,0,0] 106620857909965588 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_4_0 106620857909965588 ≤ 109033932734663914 := by decide +kernel
end pk2_21_21_4_0_v

namespace pk2_21_5_0_0_v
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
![2267599158510,33740109717,8832127392,502180815],
![9308554988,88338132369,1992259105,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8660589,0,0],
![0,0,0,0],
![0,0,0,0],
![1347447116847,190525340294,83411509137,355514003],
![6704204999172,224652579906,0,959510639],
![41635789911779,0,0,140374396],
![0,846997759616,44882730133,0],
![21969480034553,0,3948919356,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394949584411,103759036623,18840446277,512838415]
  | some i => match i.val with
    | 1 => ![440665796022,121107578497,18870467269,406539159]
    | 3 => ![415912069843,121107578497,18870467269,431080132]
    | 4 => ![415912069843,121107578497,18870467269,431080132]
    | 5 => ![1429990502316,104168242352,18840446277,499270035]
    | 7 => ![1449444062560,104212280509,18840446277,498334255]
    | 9 => ![1330449282562,103856770169,18840446277,539825035]
    | 10 => ![1564997249904,106308830613,18840446277,458309187]
    | 12 => ![1446900046279,104436349511,20945310675,493572877]
    | 13 => ![1589936955920,103955584290,18840446277,503788880]
    | 15 => ![1486145662359,105058604088,18840446277,480350381]
    | 16 => ![1652244323021,108078261900,19890762459,429040029]
    | 17 => ![1605330556319,107051226947,19325993298,441436918]
    | 18 => ![1737176245272,109937575131,25003245633,406593750]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,155837848,96372540,200339273,200339273,200339273,200339273,96372540,96372540,96372540,96372540,70722064,137165291,133283254,159667295,179897305],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,2473822,4114412,1869444,1869444,1869444,1869444,4114412,4114412,4114412,4114412,5677916,2836684,2921935,2410049,2116346]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,154630777,95678817,200339273,200339273,200339273,200339273,95678817,95626069,95626069,95626069,70336739,137165290,133283254,159592557,179897305],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,2493923,4143738,1869444,1869444,1869444,1869444,4143738,4145968,4145968,4145968,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,154630777,95678817,200339273,200339273,200339273,200339273,95678817,95626069,95626069,95626069,70336738,137165291,133283254,159592557,179897305],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,2493923,4143738,1869444,1869444,1869444,1869444,4143738,4145968,4145968,4145968,5708590,2836684,2921935,2411294,2116346]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,107308320,116263772,116263772,170456466,106707911,200339273,200339273,200339273,200339273,106707911,106655441,106655441,106655441,78533092,137165291,133283254,161182312,179897305],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3677413,3373411,3373411,2230374,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5095450,2836684,2921935,2384819,2116346]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592,116489592,116489592,116489592,116489592,116489592,116489592,108768140,117845422,117845422,181255279,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,78835914,137165290,133283254,161241047,179897305],[3367088,3367088,3367088,3367088,3367088,3367088,3367088,3626654,3329125,3329125,2099944,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5074503,2836684,2921935,2383841,2116346]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,175452703,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,76983593,137165291,133283254,160881773,179897305],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,2170029,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5202637,2836684,2921935,2389824,2116346]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,117439392,127240336,127240336,186890028,106707911,200339273,200339273,200339273,170456466,106707911,106655440,106655440,106655440,80634660,137165290,133283254,161589930,179897305],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3340494,3066073,3066073,2031887,3698289,1869444,1869444,1869444,2230374,3698289,3700114,3700114,3700114,4952312,2836684,2921935,2378031,2116346]⟩,
⟨51784,104388589030,12594097761,0,0,0,0,[117638579,117638579,117638579,117638579,117638579,117638579,117638579,108577229,117638579,117638579,181131222,112014354,214557080,214557080,214557080,214557080,112014354,112014354,112014354,112014354,78796312,137727202,135764664,161233366,179897305],[3334917,3334917,3334917,3334917,3334917,3334917,3334917,3633292,3334917,3334917,2101442,3513782,1742424,1742424,1742424,1742424,3513782,3513782,3513782,3513782,5077242,2824344,2867442,2383969,2116346]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299,115173299,115173299,115173299,115173299,115173299,115173299,106519812,127240336,127240336,170456466,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,81022884,137165291,133283254,161665229,179897305],[3403943,3403943,3403943,3403943,3403943,3403943,3403943,3704830,3066073,3066073,2230374,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,4929222,2836684,2921935,2376777,2116346]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,111522264,120829392,120829392,170456466,106707911,200339273,200339273,200339273,200339273,106707911,106655441,106655441,106655441,79407223,137165291,133283254,161351858,179897305],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3530892,3245576,3245576,2230374,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5034982,2836684,2921935,2381996,2116346]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876,134333876,134333876,134333876,134333876,134333876,134333876,123986537,134333876,134333876,191144490,110431857,207432812,207432812,207432812,207432812,110431857,110431857,110431857,110431857,81992786,138439373,134521277,161853350,179897305],[2898863,2898863,2898863,2898863,2898863,2898863,2898863,3157178,2898863,2898863,1980500,3568806,1801093,1801093,1801093,1801093,3568806,3568806,3568806,3568806,4871536,2808704,2894747,2373644,2116346]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519584,130519584,130519584,130519584,130519584,130519585,120466049,130519585,130519585,188856808,108401227,203618521,203618521,203618521,203618521,108401227,108401227,108401227,108401227,81262503,137754282,133855576,161711706,179897305],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3255749,2982626,2982626,2008131,3639412,1832504,1832504,1832504,1832504,3639412,3639412,3639412,3639412,4914970,2823749,2909366,2376003,2116346]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,170456466,120767914,241963226,241963226,241963226,241963226,120767914,120767914,120767914,120767914,83314867,142291121,140547812,162109780,179897305],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,2230374,3247297,1516731,1516731,1516731,1516731,3247297,3247297,3247297,3247297,4792904,2724119,2762402,2369374,2116346]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793,113414793,113414793,113414793,113414793,113414793,113414793,103936882,113414793,113414793,170456466,106707911,200339273,200339273,200339273,200339273,106707911,106655440,106655440,106655440,77987628,137165290,133283254,161076515,179897305],[3465088,3465088,3465088,3465088,3465088,3465088,3465088,3794640,3465088,3465088,2230374,3698289,1869444,1869444,1869444,1869444,3698289,3700114,3700114,3700114,5133183,2836684,2921935,2386581,2116346]⟩]
private theorem success : checkAll pk2_21_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_5_0_0 lg mn ≤ 114628973304148770 := by decide +kernel
theorem cert : Cert pk2_21_5_0_0 ![5000000000000,1490000000000,0,0] 114628973304148770 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_5_0_0 114628973304148770 ≤ 117018534422507991 := by decide +kernel
end pk2_21_5_0_0_v

namespace pk2_21_5_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166063514816,0,0,511477456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112552665264,15415056272,0,192358046],
![0,0,0,0],
![0,0,0,445106864],
![2359066857573,122603318252,8538515186,0],
![9002057606,213257762,1235036274,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,22885807,0,0],
![0,0,0,0],
![0,0,0,0],
![1440147002277,411725047145,86220855920,1336143428],
![6704204999172,0,0,0],
![41635789911779,0,0,0],
![0,630868450844,20052919936,0],
![21969786531932,216129308775,28776682370,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960716991031,103010857127,17107905943,569599601]
  | some i => match i.val with
    | 1 => ![440665755581,128890493608,17114002705,407818012]
    | 3 => ![440665755581,128890493608,17114002705,407818012]
    | 4 => ![440665755581,128890493608,17114002705,407818012]
    | 5 => ![973291340476,93930174174,17083981714,561267301]
    | 7 => ![1018652573248,94452324278,19136910734,536323260]
    | 9 => ![918161934686,95259754943,17108235391,598050304]
    | 10 => ![1065309961978,99463637110,18897688372,510666278]
    | 12 => ![849986699251,97566692577,20539484959,648346902]
    | 13 => ![1235315412306,93930174174,17083981714,504218816]
    | 15 => ![995932787284,93930174174,17083981714,548816676]
    | 16 => ![966806599589,93941216364,17083981714,565528213]
    | 17 => ![1077041232912,93930174174,17108765073,504218816]
    | 18 => ![1025553277515,93930174174,20275774009,532528461]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,150110424,92886179,181365739,181365739,181365739,181365739,92886179,92830612,92830612,92830612,70336738,137165290,133283254,159592557,179897305],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,2569202,4276714,2098610,2098610,2098610,2098610,4276714,4279521,4279521,4279521,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,128831732481,17105228294,135946601,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,150110424,92886179,181365739,181365739,181365739,181365739,92886179,92830612,92830612,92830612,70336738,137165290,133283254,159592557,179897305],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,2569202,4276714,2098610,2098610,2098610,2098610,4276714,4279521,4279521,4279521,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,128831732481,17105228294,135946601,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,150110424,92886179,181365739,181365739,181365739,181365739,92886179,92830612,92830612,92830612,70336738,137165290,133283254,159592557,179897305],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,2569202,4276714,2098610,2098610,2098610,2098610,4276714,4279521,4279521,4279521,5708590,2836684,2921935,2411294,2116346]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,115377671,115377671,167985210,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,76042796,137165290,133283254,160699297,179897305],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3398221,3398221,2271529,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5267717,2836684,2921935,2392863,2116346]⟩,
⟨49888,94409055090,14243918521,0,0,0,0,[108851148,108851148,108851148,108851148,108851148,108851148,108851148,84887062,120878305,120878305,170197156,103936882,195232791,195232791,195232791,195232791,103936882,103936882,103936882,103936882,76748902,137598476,135703447,160836253,179897305],[3623768,3623768,3623768,3623768,3623768,3623768,3623768,4699396,3244206,3244206,2234693,3794640,1931121,1931121,1931121,1931121,3794640,3794640,3794640,3794640,5218872,2827171,2868786,2390582,2116346]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947,98112946,98112947,98112947,98112947,98112947,98112947,77346136,110140104,110140104,165296916,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,75184628,137165291,133283254,160532848,179897305],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,2316298,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5327081,2836684,2921935,2395635,2116346]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,172472330,102979864,193435150,193435150,193435150,193435150,102979864,102979864,102979864,102979864,77475191,139333097,135389708,160977123,179897305],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,2206026,3835096,1952833,1952833,1952833,1952833,3835096,3835096,3835096,3835096,5168631,2789078,2875676,2388236,2116346]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,161972462,100166280,204705382,204705382,202924354,204705382,100166280,100166280,100166280,100166280,74123383,140138415,137356682,160327010,179897305],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,2371660,3954037,1823554,1823554,1838221,1823554,3954037,3954037,3954037,3954037,5407150,2771393,2832481,2399063,2116346]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,101145736,115377671,115377671,173044389,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,80121566,137165290,133283254,161490411,179897305],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,3912632,3398221,3398221,2199117,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,4985568,2836684,2921935,2379688,2116346]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423392,83182166,115377671,115377671,169089281,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,76395242,137165290,133283254,160767657,179897305],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3398221,3398221,2253142,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5243336,2836684,2921935,2391724,2116346]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016,103311016,103311016,103311016,103311016,103311016,103311016,80996492,115338173,115338173,167668988,96609711,170456466,170456466,170456466,181365739,96609711,96554422,96554422,96554422,75941850,137165290,133283254,160679718,179897305],[3821097,3821097,3821097,3821097,3821097,3821097,3821097,4930791,3399327,3399327,2276795,4104386,2230374,2230374,2230374,2098610,4104386,4106723,4106723,4106723,5274700,2836684,2921935,2393189,2116346]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,115377671,115377671,173044389,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,77657806,137165291,133283254,161012543,179897305],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3398221,3398221,2199117,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5155998,2836684,2921935,2387646,2116346]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549,109588549,109588549,109588549,109588549,109588549,109588549,85404904,121615707,121615707,170533660,105460658,202924354,202924354,202924354,202924354,105460658,105460658,105460658,105460658,76856322,137165290,137045842,160857088,179897305],[3598128,3598128,3598128,3598128,3598128,3598128,3598128,4668597,3223560,3223560,2229442,3741657,1838221,1838221,1838221,1838221,3741657,3741657,3741657,3741657,5211441,2836684,2839307,2390235,2116346]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274,102660274,102660274,102660273,102660273,102660274,102660274,80539507,114687431,114687431,167372030,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,75847054,137165290,133283254,160661332,179897305],[3848606,3848606,3848606,3848607,3848607,3848606,3848606,4957971,3420837,3420837,2281740,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5281257,2836684,2921935,2393495,2116346]⟩]
private theorem success : checkAll pk2_21_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_5_4_0 lg mn ≤ 108759197720456599 := by decide +kernel
theorem cert : Cert pk2_21_5_4_0 ![5000000000000,1490000000000,0,0] 108759197720456599 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_5_4_0 108759197720456599 ≤ 111149131344763171 := by decide +kernel
end pk2_21_5_4_0_v

namespace pk2_24_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1185092592694,0,0,246358340],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![923109151853,79441175125,3994779908,0],
![2804064176,39182112,4911870601,573743420],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755451708963,390275264461,75407502851,1667973858],
![4480587730519,0,0,0],
![42336613645762,0,0,0],
![0,692630839951,25666313208,0],
![21289714892646,201688584929,29394807958,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2742690631669,127723989223,22536053393,393066639]
  | some i => match i.val with
    | 1 => ![440665989387,128110065412,17290131374,406539242]
    | 3 => ![440665989387,128110065412,17290131374,406539242]
    | 4 => ![440665989387,128110065412,17290131374,406539242]
    | 5 => ![2524758613849,126635490991,20899637191,449940722]
    | 7 => ![2564479263651,126666957176,21071736497,443959363]
    | 9 => ![2301744272855,126635490991,20899637191,451746429]
    | 10 => ![2762639605674,127988882518,22699968362,387369802]
    | 12 => ![2706757667299,132090696472,27008742624,380006529]
    | 13 => ![2704388817948,126635490991,20899637191,449940722]
    | 15 => ![2682249842504,126921423106,22039427748,410327084]
    | 16 => ![3260931761376,140699763882,26794309999,311321835]
    | 17 => ![2892725844071,129716242531,23768853726,354574493]
    | 18 => ![3533303487238,140333389998,33270454946,284302641]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,123213798,119726616,154348225,174072210],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,128051655358,17281277731,135946601,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,123213798,119726616,154348225,174072210],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,128051655358,17281277731,135946601,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,123213798,119726616,154348225,174072210],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2498629,2186703]⟩,
⟨53888,126577744272,9291206872,0,0,0,0,[140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,168129387,107168382,191334453,191334453,191334453,170456466,107168382,107168382,107168382,107168382,80996982,123213799,124016971,157062524,174072210],[2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2269128,3682279,1978206,1978206,1978206,2230374,3682279,3682279,3682279,3682279,4930762,3178814,3156326,2453427,2186703]⟩,
⟨49888,126609196301,7267817889,0,0,0,0,[142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,169291694,107787165,193538701,170456466,193538701,170456466,107787165,107787165,107787165,107787165,81615292,123245079,124219827,157182450,174072210],[2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2249771,3660763,1951583,2230374,1951583,2230374,3660763,3660763,3660763,3660763,4893988,3177938,3150646,2451430,2186703]⟩,
⟨53272,126577744272,10488071932,0,0,0,0,[127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,157254466,107168383,178958585,170456466,170456466,170456466,107168382,107168383,107168383,107168383,77525448,123213798,124016971,156389189,174072210],[3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,2450231,3682279,2127684,2230374,2230374,2230374,3682279,3682279,3682279,3682279,5165154,3178814,3156326,2464640,2186703]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,179729250,113641480,202924354,204535319,204535319,204535319,113641480,113641480,113641480,113641480,84699935,124559219,126139048,157780744,174072210],[2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2118376,3457206,1838221,1824954,1824954,1824954,3457206,3457206,3457206,3457206,4710526,3141143,3096909,2441466,2186703]⟩,
⟨51784,132030495739,6426599530,0,0,0,0,[150207608,150207608,150207608,150207608,150207608,150207608,150207608,150207608,150207608,150207608,177004260,129133696,201434229,170456466,170456466,201434229,129133696,129133696,129133696,129133696,83830053,128636875,131217864,157612023,174072210],[2567584,2567584,2567584,2567584,2567584,2567584,2567584,2567584,2567584,2567584,2151289,3013060,1856219,2230374,2230374,1856219,3013060,3013060,3013060,3013060,4762263,3026971,2967291,2444276,2186703]⟩,
⟨46746,126577744272,5242541377,0,0,0,0,[141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,168129387,107168382,201302772,201302772,201302772,201302772,107168382,107168382,107168382,107168382,83793178,123213798,124016971,157604871,174072210],[2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2269128,3682279,1857807,1857807,1857807,1857807,3682279,3682279,3682279,3682279,4764456,3178814,3156326,2444395,2186703]⟩,
⟨49416,126863547761,7066962792,0,0,0,0,[148847592,148847592,148847592,148847592,148847592,148847592,148847592,148847592,148847592,148847592,175809188,111266502,200074213,200074213,200074213,200074213,111266502,111266502,111266502,111266502,83448558,123498047,125360459,157538028,174072210],[2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2165723,3539785,1872645,1872645,1872645,1872645,3539785,3539785,3539785,3539785,4784952,3170855,3118709,2445508,2186703]⟩,
⟨48940,140635690379,4949203965,0,0,0,0,[180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,204027618,128362692,232187326,232187326,232187326,170456466,128362692,128362692,128362692,128362692,92456553,134779623,130965106,159285208,174072210],[2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,1829135,3034648,1597237,1597237,1597237,2230374,3034648,3034648,3034648,3034648,4298414,2889074,2972842,2416412,2186703]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648,160527648,160527648,160527648,160527648,160527648,160527648,160527648,160527648,160527648,186072685,117484662,211754269,170456466,211754269,211754269,117484662,117484662,117484662,117484662,86724910,126276406,127398959,158173506,174072210],[2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2041759,3339227,1765505,2230374,1765505,1765505,3339227,3339227,3339227,3339227,4590088,3093063,3061632,2434925,2186703]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,217309356,151647709,247302197,247302197,247302197,247302197,151647709,151647709,151647709,151647709,96696400,134524543,138598637,160107564,174489644],[1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1719759,2543601,1472764,1472764,1472764,1472764,2543601,2543601,2543601,2543601,4100721,2894675,2805207,2402717,2181661]⟩,
⟨65075,127665752845,21991140892,0,0,0,0,[152201661,152201661,152201661,152201661,152201661,152201661,152201662,152201661,152201661,152201661,170456466,113052122,203428282,203428282,203428282,203428282,113052122,113052122,113052122,113052122,84389402,124295886,125945839,157720513,174072210],[2534376,2534376,2534376,2534376,2534376,2534376,2534376,2534376,2534376,2534376,2230374,3477698,1834071,1834071,1834071,1834071,3477698,3477698,3477698,3477698,4728995,3148516,3102318,2442469,2186703]⟩]
private theorem success : checkAll pk2_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_16_0_0 lg mn ≤ 127287102217432729 := by decide +kernel
theorem cert : Cert pk2_24_16_0_0 ![5000000000000,1490000000000,0,0] 127287102217432729 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_16_0_0 127287102217432729 ≤ 129856983301515490 := by decide +kernel
end pk2_24_16_0_0_v

namespace pk2_24_24_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1185092592694,0,0,249672383],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,18032626253,5656131656,691454537],
![0,20693952212,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2251405266811,322587538427,62289650617,511927362],
![3492077870854,94755761596,0,1460591052],
![0,0,0,76431415],
![43752279099431,908288370303,42811098074,0],
![21292518956822,0,28618394179,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2742690631670,127723989223,22536052786,402962662]
  | some i => match i.val with
    | 1 => ![440665989388,128110065412,17290131374,406539899]
    | 3 => ![440665989388,128110065412,17290131374,406539899]
    | 4 => ![440665989388,128110065412,17290131374,406539899]
    | 5 => ![2524758613850,126313106668,20899637432,462842277]
    | 7 => ![2564479263652,126484457508,21071735890,455567803]
    | 9 => ![2301744272856,126313106668,20899637432,462842277]
    | 10 => ![2762639605675,127988882518,22699968603,391723557]
    | 12 => ![2702530965927,132267208023,27059862106,380584730]
    | 13 => ![3400092315557,126313106668,20899969491,462842277]
    | 15 => ![2682249842505,127447942176,22039427140,414680764]
    | 16 => ![3260931761377,135471113581,26794310000,311321835]
    | 17 => ![2892725844072,129716242531,23768853967,354573773]
    | 18 => ![3533303487239,140333389998,30206374318,284302641]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2863447,100334165,3946940,[90219103,90219102,90219103,90219103,90219103,90219103,90219103,90219103,90219103,90219103,79277319,82394001,90219103,90219103,90219103,90219103,82394001,82394001,82394001,82394001,60353501,103358206,100432974,154348225,174072210],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,5043969,4847673,4411425,4411425,4411425,4411425,4847673,4847673,4847673,4847673,6689122,3819102,3942763,2498629,2186703]⟩,
⟨66736,128051655358,17281277731,135946600,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,79277319,82394001,90219102,90219102,90219102,90219102,82394001,82394001,82394001,82394001,60353500,103358206,100432974,154348225,174072210],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,5043969,4847673,4411425,4411425,4411425,4411425,4847673,4847673,4847673,4847673,6689122,3819102,3942763,2498629,2186703]⟩,
⟨66736,128051655358,17281277731,135946600,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,79277319,82394000,90219102,90219102,90219102,90219102,82394000,82394000,82394000,82394000,60353500,103358206,100432974,154348225,174072210],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,5043969,4847673,4411425,4411425,4411425,4411425,4847673,4847673,4847673,4847673,6689122,3819102,3942763,2498629,2186703]⟩,
⟨53888,126255504972,9362690618,0,0,0,0,[140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,123115537,95481128,140107832,140107832,140107832,140107832,95481128,95481128,95481128,95481128,74347704,103936882,104723330,157062524,174072210],[2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,3181565,4152095,2772064,2772064,2772064,2772064,4152095,4152095,4152095,4152095,5389293,3794640,3767294,2453427,2186703]⟩,
⟨49888,126426778730,7307338316,0,0,0,0,[142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,125052454,96099911,142312080,142312080,142312080,142312080,96099911,96099911,96099911,96099911,74966014,104264280,104926185,157182450,174072210],[2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,3127333,4125937,2723658,2723658,2723658,2723658,4125937,4125937,4125937,4125937,5342203,3783256,3760241,2451430,2186703]⟩,
⟨53272,126255504972,10556004136,0,0,0,0,[127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,112240616,95481128,127731964,127731964,127731964,127731964,95481128,95481128,95481128,95481128,70876170,103936882,104723330,156389189,174072210],[3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3505914,4152095,3052308,3052308,3052308,3052308,4152095,4152095,4152095,4152095,5665648,3794640,3767294,2464640,2186703]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,134715400,101532693,153308698,153308698,153308698,153308698,101532693,101532693,101532693,101532693,78050657,107138773,106845407,157780744,174072210],[2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2890484,3896273,2515940,2515940,2515940,2515940,3896273,3896273,3896273,3896273,5128823,3683308,3693509,2441466,2186703]⟩,
⟨51784,132206927888,6387233759,0,0,0,0,[149973054,149973054,149973054,149973054,149973054,149973054,149973054,149973054,149973054,149973054,131784303,112880760,149973054,149973054,149973054,149973054,112880760,112880760,112880760,112880760,77114981,115246158,111984474,157599261,174072210],[2571490,2571490,2571490,2571490,2571490,2571490,2571490,2571490,2571490,2571490,2954852,3483656,2571490,2571490,2571490,2571490,3483656,3483656,3483656,3483656,5193548,3401903,3514821,2444489,2186703]⟩,
⟨46746,126255504972,5312013025,0,0,0,0,[141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,165799705,95481128,179349687,179349687,179349687,179349687,95481128,95481128,95481128,95481128,87973507,103936882,104723330,159705368,174072210],[2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2307924,4152095,2122960,2122960,2122960,2122960,4152095,4152095,4152095,4152095,4524847,3794640,3767294,2409415,2186703]⟩,
⟨49416,127389829977,6953602076,0,0,0,0,[148847592,148847592,148847592,148847592,148847592,148847592,148847592,148847592,148847592,148847592,130795338,99579248,148847592,148847592,148847592,148847592,99579248,99579248,99579248,99579248,76799280,106105203,106066817,157538028,174072210],[2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2976570,3978853,2590232,2590232,2590232,2590232,3978853,3978853,3978853,3978853,5215387,3719246,3720581,2445508,2186703]⟩,
⟨48940,135409392175,6036331569,0,0,0,0,[180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,159013768,116675438,180960705,180960705,180960705,180960705,116675438,116675438,116675438,116675438,85807275,114924031,111671464,159285208,174072210],[2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2420932,3361884,2103502,2103502,2103502,2103502,3361884,3361884,3361884,3361884,4644666,3412611,3525704,2416412,2186703]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648,160527648,160527648,160527648,160527648,160527648,160527648,160527648,160527648,160527648,141058835,105797408,160527648,160527648,160527648,160527648,105797408,105797408,105797408,105797408,80075632,110439226,108105318,158173506,174072210],[2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2751180,3729948,2395721,2395721,2395721,2395721,3729948,3729948,3729948,3729948,4988745,3568550,3649701,2434925,2186703]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,172295506,128943529,170456466,196075576,170456466,196075576,128943529,128943529,128943529,128943529,90047122,119063023,115693315,160107564,174489644],[1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,2208162,3018385,2230374,1920942,2230374,1920942,3018385,3018385,3018385,3018385,4420111,3295033,3389383,2402717,2181661]⟩,
⟨65075,127665752845,21991140892,0,0,0,0,[152201661,152201661,152201661,152201661,152201661,152201661,152201662,152201662,152201662,152201661,133742625,100576110,152201661,152201661,152201661,152201661,100576110,100576110,100576110,100576110,77740124,106632644,106652197,157720513,174072210],[2534376,2534376,2534376,2534376,2534376,2534376,2534376,2534376,2534376,2534376,2911847,3936712,2534376,2534376,2534376,2534376,3936712,3936712,3936712,3936712,5150304,3700907,3700227,2442469,2186703]⟩]
private theorem success : checkAll pk2_24_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_24_8_0 lg mn ≤ 123163199557294365 := by decide +kernel
theorem cert : Cert pk2_24_24_8_0 ![5000000000000,1490000000000,0,0] 123163199557294365 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_24_8_0 123163199557294365 ≤ 125731556301869230 := by decide +kernel
end pk2_24_24_8_0_v

namespace pk2_24_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1185092592694,0,0,246358340],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![360520613891,14507222326,7404638054,621595308],
![1411659716,46601875062,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151545054220,439944697703,73806316362,460558118],
![5635389865473,0,0,1246413367],
![43085276824602,0,0,0],
![0,862718736109,33869200804,0],
![21977376929823,0,29537704806,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2742690798043,127723989223,22536001763,400563728]
  | some i => match i.val with
    | 1 => ![440665755581,128110065412,17290131374,410339959]
    | 3 => ![440665755581,128110065412,17290131374,410339959]
    | 4 => ![440665755581,128110065412,17290131374,410339959]
    | 5 => ![2524758761764,126898824260,20899651343,458815789]
    | 7 => ![2564479430025,126927297758,21071749801,451543651]
    | 9 => ![2301744140480,126898824260,21141687839,458815789]
    | 10 => ![2762639772048,127988882518,22699921752,391723591]
    | 12 => ![2689672147712,132804203218,27215382670,382343465]
    | 13 => ![3400092449951,126898824260,20899969865,458815789]
    | 15 => ![2682250008878,127411458176,22039380725,414677889]
    | 16 => ![3260931927750,135471113581,26794320680,311321835]
    | 17 => ![2892725891021,129716242531,23768867030,354573807]
    | 18 => ![3533303382375,140333389998,31746583933,284302641]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,119449474,116068829,159592557,179897305],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,128051655358,17281277731,135946601,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,119449475,116068829,159592557,179897305],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,128051655358,17281277731,135946601,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,119449474,116068829,159592557,179897305],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3284213,3378869,2411294,2116346]⟩,
⟨53888,126840959080,9232816787,0,0,0,0,[140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140695712,101767890,160114408,160114408,160114408,160114408,101767890,101767890,101767890,101767890,78405250,120644477,120359185,162306856,179897305],[2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2759154,3886331,2402603,2402603,2402603,2402603,3886331,3886331,3886331,3886331,5104294,3250754,3258742,2366092,2116346]⟩,
⟨49888,126869419770,7211440959,0,0,0,0,[142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,142632629,102386673,162318656,162318656,162318656,162318656,102386673,102386673,102386673,102386673,79023560,120684497,120562040,162426783,179897305],[2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2716619,3860173,2365895,2365895,2365895,2365895,3860173,3860173,3860173,3860173,5061522,3249633,3253062,2364095,2116346]⟩,
⟨53272,126840959080,10432582854,0,0,0,0,[127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,129820791,101767890,147738540,147738540,147738540,147738540,101767890,101767890,101767890,101767890,74933716,120644477,120644477,161633522,179897305],[3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,2997971,3886331,2608702,2608702,2608702,2608702,3886331,3886331,3886331,3886331,5344438,3250754,3250754,2377305,2116346]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,152295576,108240988,173315274,173315274,173315274,173315274,108240988,108240988,108240988,108240988,82108203,122176577,122176577,163025077,179897305],[2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2532812,3644984,2195845,2195845,2195845,2195845,3644984,3644984,3644984,3644984,4864671,3207856,3207856,2354131,2116346]⟩,
⟨51784,132743681516,6267472590,0,0,0,0,[149259477,149259477,149259477,149259477,149259477,149259477,149259477,149259477,149259477,149259477,148737444,124476130,169266052,169266052,169266052,169266052,124476130,124476130,124476130,124476130,80972363,128944614,127803631,162804770,179897305],[2583373,2583373,2583373,2583373,2583373,2583373,2583373,2583373,2583373,2583373,2592067,3143469,2250198,2250198,2250198,2250198,3143469,3143469,3143469,3143469,4932226,3018354,3050301,2357800,2116346]⟩,
⟨46746,126840959080,5185794834,0,0,0,0,[141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,183379880,101767890,191158605,170456466,191158605,191158605,101767890,101767890,101767890,101767890,92031053,120644477,120359185,164949701,179897305],[2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2074283,3886331,1980330,2230374,1980330,1980330,3886331,3886331,3886331,3886331,4319905,3250754,3258742,2322080,2116346]⟩,
⟨49416,127353362389,6961457161,0,0,0,0,[148847592,148847592,148847592,148847592,148847592,148847592,148847592,148847592,148847592,148847592,148375513,105866010,168854168,168854168,168854168,168854168,105866010,105866010,105866010,105866010,80856826,121364995,121364995,162782361,179897305],[2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2598094,3727563,2257058,2257058,2257058,2257058,3727563,3727563,3727563,3727563,4939098,3230579,3230579,2358173,2116346]⟩,
⟨48940,135409392175,6036331569,0,0,0,0,[180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,176593944,122962200,200967281,200967281,200967281,200967281,122962200,122962200,122962200,122962200,89864821,131015299,127307319,164529541,179897305],[2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2156245,3185859,1861859,1861859,1861859,1861859,3185859,3185859,3185859,3185859,4429319,2971740,3064198,2329077,2116346]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648,160527649,160527649,160527649,160527648,160527648,160527648,160527648,160527648,160527648,158639011,112084170,180534224,170456466,180534224,180534224,112084170,112084170,112084170,112084170,84133178,124604419,123741172,163417838,179897305],[2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2427173,3511354,2108653,2230374,2108653,2108653,3511354,3511354,3511354,3511354,4744234,3139877,3164048,2347590,2116346]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,189875681,140768083,216082152,216082152,216082152,216082152,140768083,140768083,140768083,140768083,94104668,135268442,133144625,165351897,180196427],[1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1995825,2757565,1729865,1729865,1729865,1729865,2757565,2757565,2757565,2757565,4215170,2878339,2924979,2315382,2112733]⟩,
⟨65075,127665752845,21991140892,0,0,0,0,[152201661,152201661,152201661,152201661,152201661,152201661,152201661,152201661,152201661,152201661,151322800,107326459,170456466,172208237,172208237,172208237,107326459,107326459,107326459,107326459,81797670,121804264,121804264,162964846,179897305],[2534376,2534376,2534376,2534376,2534376,2534376,2534376,2534376,2534376,2534376,2549012,3676782,2230374,2209216,2209216,2209216,3676782,3676782,3676782,3676782,4883140,3218280,3218280,2355134,2116346]⟩]
private theorem success : checkAll pk2_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_8_0_0 lg mn ≤ 127487222609280412 := by decide +kernel
theorem cert : Cert pk2_24_8_0_0 ![5000000000000,1490000000000,0,0] 127487222609280412 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_8_0_0 127487222609280412 ≤ 130036478453199979 := by decide +kernel
end pk2_24_8_0_0_v

namespace pk2_24_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1185092592693,0,0,247391968],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,18032626253,5656131656,693734952],
![0,20810681420,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2251405266811,322470809220,73886099846,511927362],
![4905576019436,138557011023,0,1169607182],
![552940500326,0,0,0],
![43522810571611,864603850085,35537923717,0],
![21978788589541,0,29537704807,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2742690798043,127723989223,22536001911,395728283]
  | some i => match i.val with
    | 1 => ![440665755582,128110065412,17290131374,406542486]
    | 3 => ![440665755582,128110065412,17290131374,406542486]
    | 4 => ![440665755582,128110065412,17290131374,406542486]
    | 5 => ![2524758761764,126196377460,20899585169,460559247]
    | 7 => ![2564479430025,126367728299,21071685055,453287388]
    | 9 => ![2301744140480,126196377460,20899585169,460559247]
    | 10 => ![2762639772048,127988882518,22699982004,384489299]
    | 12 => ![2787464939598,128720271849,23376976133,368967867]
    | 13 => ![3400092449951,126196377460,20899969866,460559247]
    | 15 => ![2682250008878,127331212967,22039376145,412397433]
    | 16 => ![3260931927750,135471113581,26794321019,311321835]
    | 17 => ![2892725891021,129716242531,23768867368,354574515]
    | 18 => ![3533303382375,140333389998,30267395246,284302641]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,79277319,82394000,90219102,90219102,90219102,90219102,82394000,82394000,82394000,82394000,60353500,107343770,114101881,159592557,179897305],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,5043969,4847673,4411425,4411425,4411425,4411425,4847673,4847673,4847673,4847673,6689122,3676180,3441197,2411294,2116346]⟩,
⟨66736,128051655358,17281277731,135946601,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,79277319,82394000,90219102,90219102,90219102,90219102,82394000,82394000,82394000,82394000,60353500,107343770,114101881,159592557,179897305],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,5043969,4847673,4411425,4411425,4411425,4411425,4847673,4847673,4847673,4847673,6689122,3676180,3441197,2411294,2116346]⟩,
⟨66736,128051655358,17281277731,135946601,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219103,90219102,90219102,90219102,79277319,82394001,90219102,90219102,90219102,90219102,82394001,82394001,82394001,82394001,60353500,107343770,114101881,159592557,179897305],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,5043969,4847673,4411425,4411425,4411425,4411425,4847673,4847673,4847673,4847673,6689122,3676180,3441197,2411294,2116346]⟩,
⟨53888,126138828275,9388573517,0,0,0,0,[140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,123115537,95481128,140107832,140107832,140107832,140107832,95481128,95481128,95481128,95481128,74347704,117994909,117994909,162306856,179897305],[2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,3181565,4152095,2772064,2772064,2772064,2772064,4152095,4152095,4152095,4152095,5389293,3324940,3324940,2366092,2116346]⟩,
⟨49888,126310102032,7332616106,0,0,0,0,[142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,125052454,96099911,142312080,142312080,142312080,142312080,96099911,96099911,96099911,96099911,74966014,118235746,118235746,162426783,179897305],[2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,3127333,4125937,2723658,2723658,2723658,2723658,4125937,4125937,4125937,4125937,5342203,3318197,3318197,2364095,2116346]⟩,
⟨53272,126138828275,10580601090,0,0,0,0,[127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,112240616,95481128,127731964,127731964,127731964,127731964,95481128,95481128,95481128,95481128,70876170,115605756,117994909,161633522,179897305],[3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3505914,4152095,3052308,3052308,3052308,3052308,4152095,4152095,4152095,4152095,5665648,3391835,3324940,2377305,2116346]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,134715400,101954226,153308698,153308698,153308698,153308698,101954226,101954226,101954226,101954226,78050657,120514313,120514313,163025077,179897305],[2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2890484,3878454,2515940,2515940,2515940,2515940,3878454,3878454,3878454,3878454,5128823,3254398,3254398,2354131,2116346]⟩,
⟨51784,128661587295,7178274770,0,0,0,0,[154686337,154686337,154686337,154686337,154686337,154686337,154686337,154686337,154686337,154686337,135925959,104388362,154686337,154686337,154686337,154686337,104388362,104388362,104388362,104388362,78437096,121542296,121312296,163100030,179897305],[2492998,2492998,2492998,2492998,2492998,2492998,2492998,2492998,2492998,2492998,2863900,3778941,2492998,2492998,2492998,2492998,3778941,3778941,3778941,3778941,5102091,3225615,3232055,2352883,2116346]⟩,
⟨46746,126138828275,5337167381,0,0,0,0,[141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,165799705,95481128,179349687,179349687,170456466,179349687,95481128,95481128,95481128,95481129,87973507,117994909,117994909,164949701,179897305],[2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2307924,4152095,2122960,2122960,2230374,2122960,4152095,4152095,4152095,4152095,4524847,3324940,3324940,2322080,2116346]⟩,
⟨49416,127273153279,6978734132,0,0,0,0,[148847592,148847592,148847592,148847592,148847592,148847592,148847592,148847592,148847592,148847592,130795338,99579248,148847592,148847592,148847592,148847592,99579248,99579248,99579248,99579248,76799280,119589944,119589944,162782361,179897305],[2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2976570,3978853,2590232,2590232,2590232,2590232,3978853,3978853,3978853,3978853,5215387,3280280,3280280,2358173,2116346]⟩,
⟨48940,135409392175,6036331569,0,0,0,0,[180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,159013768,116675438,180960705,180960705,180960705,180960705,116675438,116675438,116675438,116675438,85807275,127329070,125340371,164529541,179897305],[2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2420932,3361884,2103502,2103502,2103502,2103502,3361884,3361884,3361884,3361884,4644666,3063589,3119271,2329077,2116346]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648,160527648,160527649,160527649,160527648,160527649,160527648,160527648,160527648,160527648,141058835,105797408,160527648,160527648,160527648,160527648,105797408,105797408,105797408,105797408,80075632,122828810,121774224,163417838,179897305],[2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2751180,3729948,2395721,2395721,2395721,2395721,3729948,3729948,3729948,3729948,4988745,3189593,3219121,2347590,2116346]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,172295506,129162892,170456466,170456466,196075576,170456466,129162892,129162892,129133696,129162892,90047122,130658030,129434135,165351897,180196427],[1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,2208162,3012419,2230374,2230374,1920942,2230374,3012419,3012419,3013060,3012419,4420111,2979585,3006462,2315382,2112733]⟩,
⟨65075,127665752845,21991140892,0,0,0,0,[152201661,152201661,152201661,152201661,152201661,152201661,152201661,152201662,152201662,152201661,133742625,100997642,152201661,152201661,152201661,152201661,100997642,100997642,100997642,100997642,77740124,120142000,120142000,162964846,179897305],[2534376,2534376,2534376,2534376,2534376,2534376,2534376,2534376,2534376,2534376,2911847,3918892,2534376,2534376,2534376,2534376,3918892,3918892,3918892,3918892,5150304,3264823,3264823,2355134,2116346]⟩]
private theorem success : checkAll pk2_24_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_8_8_0 lg mn ≤ 125155795733859987 := by decide +kernel
theorem cert : Cert pk2_24_8_8_0 ![5000000000000,1490000000000,0,0] 125155795733859987 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_8_8_0 125155795733859987 ≤ 127707235624558208 := by decide +kernel
end pk2_24_8_8_0_v

namespace pk2_25_16_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1185092592693,0,0,246358340],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![923109151853,80271451540,4103900679,573743420],
![2804053129,0,4802749831,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![27122,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755451708963,390275264461,0,443009933],
![4480587730519,0,75407502851,1224963927],
![40248199498351,0,0,0],
![0,707639342935,45066966869,0],
![20479979732935,189316557458,3724119796,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2570071790479,125845082363,21117671251,442362369]
  | some i => match i.val with
    | 1 => ![440666000435,128110065412,17290131374,406540000]
    | 3 => ![440666000435,128110065412,17290131374,406539722]
    | 4 => ![440666000435,128110065412,17290131374,406540000]
    | 5 => ![2524758629833,125805214576,20899621049,449940722]
    | 7 => ![2564479274697,125836680758,21071720356,443959363]
    | 9 => ![2301744283902,125805214576,20899621049,451746429]
    | 10 => ![2762639616720,127988882518,22699952221,387369802]
    | 12 => ![2789371642067,128640639405,26009614570,368706974]
    | 13 => ![2621010305065,125805214576,20899621049,449940722]
    | 15 => ![2682249853550,126921423106,22039411606,410327084]
    | 16 => ![3260931772423,139869487466,26794309999,311321835]
    | 17 => ![2892725860056,129716242531,23768837584,354574493]
    | 18 => ![3533303498284,140333389998,33270438805,284302641]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,124291168,94081254,141445723,141445723,141445723,141445723,94081255,94081255,94081255,94081255,67002778,123213799,119726616,148042798,167105505],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,128051655358,17281277731,135946601,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,123213798,119726616,148042798,167105505],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,128051655358,17281277731,135946601,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002778,123213798,119726616,148042798,167105505],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2603635,2286179]⟩,
⟨53888,125747841354,9475307846,0,0,0,0,[140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,168129387,107168382,170456466,191334453,191334453,191334453,107168382,107168382,107168382,107168382,80996982,123213798,124016971,150757097,167105505],[2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2269128,3682279,2230374,1978206,1978206,1978206,3682279,3682279,3682279,3682279,4930762,3178814,3156326,2558433,2286179]⟩,
⟨49888,125779293382,7447614811,0,0,0,0,[142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,170028665,107787165,193538701,193538701,193538701,193538701,107787165,107787165,107787165,107787165,81615292,123245079,124219827,150877023,167105505],[2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2237498,3660763,1951583,1951583,1951583,1951583,3660763,3660763,3660763,3660763,4893988,3177938,3150646,2556436,2286179]⟩,
⟨53272,125747841354,10663026179,0,0,0,0,[127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,157254466,107168382,170456466,178958585,178958585,178958585,107168383,107168383,107168383,107168383,77525448,123213798,124016971,150083762,167105505],[3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,2450231,3682279,2230374,2127684,2127684,2127684,3682279,3682279,3682279,3682279,5165154,3178814,3156326,2569646,2286179]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,179729250,113641480,170456466,204535319,204535319,204535319,113641480,113641480,113641480,113641480,84699935,125384606,126139048,151475317,167105505],[2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2118376,3457206,2230374,1824954,1824954,1824954,3457206,3457206,3457206,3457206,4710526,3118033,3096909,2546472,2286179]⟩,
⟨51784,128581990674,7196034472,0,0,0,0,[154792156,154792156,154792156,154792156,154792156,154792156,154792156,154792156,154792156,154792156,181032793,125541386,206018776,170456466,170456466,170456466,125541386,125541386,125541386,125541386,85116057,126032524,130040196,151556027,167105505],[2491236,2491236,2491236,2491236,2491236,2491236,2491236,2491236,2491236,2491236,2102631,3113643,1812738,2230374,2230374,2230374,3113643,3113643,3113643,3113643,4685776,3099891,2993153,2545128,2286179]⟩,
⟨46746,125747841354,5421460344,0,0,0,0,[141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,168866358,107168382,196675807,196675807,196675807,196675807,107168382,107168382,107168382,107168382,82495276,123213798,124016971,151047704,167105505],[2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2256855,3682279,1913692,1913692,1913692,1913692,3682279,3682279,3682279,3682279,4841650,3178814,3156326,2553593,2286179]⟩,
⟨49416,126863547761,7066962792,0,0,0,0,[148847592,148847592,148847592,148847592,148847592,148847592,148847593,148847592,148847592,148847592,175809188,111266502,200074213,200074213,170456466,170456466,111266502,111266502,111266502,111266502,83448558,124323433,125360459,151232601,167105505],[2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2165723,3539785,1872645,1872645,2230374,2230374,3539785,3539785,3539785,3539785,4784952,3147745,3118709,2550514,2286179]⟩,
⟨48940,139805787460,5121832915,0,0,0,0,[180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,170456466,128362692,170456466,170456466,170456466,170456466,128362692,128362692,128362692,128362692,92456553,134779623,130965106,152979781,167105505],[2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2230374,3034648,2230374,2230374,2230374,2230374,3034648,3034648,3034648,3034648,4298414,2889074,2972842,2521418,2286179]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648,160527648,160527648,160527648,160527648,160527649,160527648,160527648,160527648,160527648,186072685,117484662,211754269,211754269,211754269,170456466,117484662,117484662,117484662,117484662,86724910,127101792,127398959,151868079,167105505],[2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2041759,3339227,1765505,1765505,1765505,2230374,3339227,3339227,3339227,3339227,4590088,3069952,3061632,2539931,2286179]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,217309356,151647709,247302197,247302197,170456466,170456466,151647709,151647709,151647709,151647709,96696400,135102605,138598637,153802137,167627677],[1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1719759,2543601,1472764,1472764,2230374,2230374,2543601,2543601,2543601,2543601,4100721,2881981,2805207,2507723,2277483]⟩,
⟨57995,125787691207,17225129140,0,0,0,0,[142622421,142622421,142622421,142622421,142622421,142622421,142622421,142622421,142622421,142622421,170339006,107952382,193849042,170456466,193849042,193849042,107952382,107952382,107952382,107952382,81702345,123253431,124273990,150893908,167105505],[2716843,2716843,2716843,2716843,2716843,2716843,2716843,2716843,2716843,2716843,2232330,3655019,1947834,2230374,1947834,1947834,3655019,3655019,3655019,3655019,4888810,3177704,3149129,2556155,2286179]⟩]
private theorem success : checkAll pk2_25_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_16_16_0 lg mn ≤ 123362207163318194 := by decide +kernel
theorem cert : Cert pk2_25_16_16_0 ![5000000000000,1490000000000,0,0] 123362207163318194 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_16_16_0 123362207163318194 ≤ 125871861887935139 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1185092592694,0,0,246358340],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![360520613891,11827776849,7404638054,11082861],
![1411448325,50371138477,0,610512449],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151545054221,400548207292,70520733612,1736383696],
![4094530840597,0,0,0],
![42889165728390,0,0,62541696],
![0,902115226520,32831508680,0],
![21291107508496,0,28618394180,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2570071779432,125845082363,21117687009,449602058]
  | some i => match i.val with
    | 1 => ![440665989386,128110065412,17290131374,406539242]
    | 3 => ![440665989386,128110065412,17290131374,406539242]
    | 4 => ![440665989386,128110065412,17290131374,406539242]
    | 5 => ![2524758613848,125809006319,20899637656,458815788]
    | 7 => ![2564479263650,125837479818,21071736114,451543650]
    | 9 => ![2301744272854,125809006319,26385865529,458815788]
    | 10 => ![2762639605673,127988882518,22699967979,391720607]
    | 12 => ![2731808536380,131044549459,26705786004,376580268]
    | 13 => ![3400092315555,125809006319,20899969491,458815788]
    | 15 => ![2682249842503,126921423106,22039427365,414680737]
    | 16 => ![3260931761375,137443351909,26794310000,311321835]
    | 17 => ![2892725844070,129716242531,23768853343,354574289]
    | 18 => ![3533303487237,140333389998,32351820981,284302714]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,96857494,88680763,110225678,110225678,110225678,110225678,88680763,88680763,88680763,88680763,64411046,115463911,112196064,154348225,174072210],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4093911,4489124,3575975,3575975,3575975,3575975,4489124,4489124,4489124,4489124,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,128051655358,17281277731,135946601,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,115463910,112196064,154348225,174072210],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,128051655358,17281277731,135946601,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,115463910,112196064,154348225,174072210],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,125751631392,9474467085,0,0,0,0,[140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140695712,101767890,160114408,160114408,160114408,160114408,101767891,101767891,101767891,101767891,78405250,115463910,116486420,157062524,174072210],[2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2759154,3886331,2402603,2402603,2402603,2402603,3886331,3886331,3886331,3886331,5104294,3395806,3367177,2453427,2186703]⟩,
⟨49888,125780092082,7447441774,0,0,0,0,[142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,142632629,102386673,162318656,162318656,162318656,162318656,102386673,102386673,102386673,102386673,79023560,115492216,116689275,157182450,174072210],[2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2716619,3860173,2365895,2365895,2365895,2365895,3860173,3860173,3860173,3860173,5061522,3395014,3361497,2451430,2186703]⟩,
⟨53272,125751631392,10662227190,0,0,0,0,[127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,129820791,101767890,147738540,147738540,147738540,147738540,101767891,101767891,101767891,101767891,74933716,115463911,122953118,156389189,174072210],[3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,2997971,3886331,2608702,2608702,2608702,2608702,3886331,3886331,3886331,3886331,5344438,3395806,3186113,2464640,2186703]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,152295576,108240988,173315274,173315274,173315274,170456466,108240988,108240988,108240988,108240988,82108203,117630948,118608496,157780744,174072210],[2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2532812,3644984,2195845,2195845,2195845,2230374,3644984,3644984,3644984,3644984,4864671,3335131,3307760,2441466,2186703]⟩,
⟨51784,130984819334,6659912211,0,0,0,0,[151597762,151597762,151597762,151597762,151597762,151597762,151597762,151597762,151597762,151597762,150792142,122643922,171604337,171604337,171604337,171604337,122643922,122643922,122643922,122643922,81628271,120668619,123330213,157687657,174072210],[2544433,2544433,2544433,2544433,2544433,2544433,2544433,2544433,2544433,2544433,2557849,3194770,2216510,2216510,2216510,2216510,3194770,3194770,3194770,3194770,4893216,3250078,3175554,2443016,2186703]⟩,
⟨46746,125751631392,5420643249,0,0,0,0,[141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,170456466,101767890,191158605,170456466,191158605,191158605,101767890,101767890,101767890,101767890,92031053,115463910,116486420,159705368,174072210],[2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2230374,3886331,1980330,2230374,1980330,1980330,3886331,3886331,3886331,3886331,4319905,3395806,3367177,2409415,2186703]⟩,
⟨49416,126863547761,7066962792,0,0,0,0,[148847592,148847592,148847592,148847592,148847593,148847593,148847593,148847592,148847592,148847592,148375513,105866010,168854168,168854168,168854168,168854168,105866010,105866010,105866010,105866010,80856826,116569776,117829907,157538028,174072210],[2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2598094,3727563,2257058,2257058,2257058,2257058,3727563,3727563,3727563,3727563,4939098,3364843,3329560,2445508,2186703]⟩,
⟨48940,137380743296,5626268818,0,0,0,0,[180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,176593944,122962200,170456466,200967281,200967281,200967281,122962200,122962200,122962200,122962200,89864821,127029735,123434554,159285208,174072210],[2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2156245,3185859,2230374,1861859,1861859,1861859,3185859,3185859,3185859,3185859,4429319,3071970,3172633,2416412,2186703]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648,160527648,160527648,160527648,160527648,160527648,160527648,160527648,160527648,160527648,158639011,112084170,180534224,170456466,180534224,180534224,112084170,112084170,112084170,112084170,84133178,119348135,119868407,158173506,174072210],[2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2427173,3511354,2108653,2230374,2108653,2108653,3511354,3511354,3511354,3511354,4744234,3287050,3272483,2434925,2186703]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,189875681,142944264,170456466,216082152,170456466,216082152,142944264,142944264,142944264,142944264,94104668,129672307,129985278,160107564,174489644],[1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1995825,2709775,2230374,1729865,2230374,1729865,2709775,2709775,2709775,2709775,4215170,3001232,2994359,2402717,2181661]⟩,
⟨57995,125787691207,17225129140,0,0,0,0,[142622421,142622421,142622421,142622421,142622421,142622421,142622421,142622421,142622421,142622421,142905332,102551890,162628997,162628997,162628997,162628997,102551890,102551890,102551890,102551890,79110613,115499774,116743438,157199335,174072210],[2716843,2716843,2716843,2716843,2716843,2716843,2716843,2716843,2716843,2716843,2710630,3853188,2360727,2360727,2360727,2360727,3853188,3853188,3853188,3853188,5055500,3394802,3359980,2451149,2186703]⟩]
private theorem success : checkAll pk2_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_0_0 lg mn ≤ 123541073008655607 := by decide +kernel
theorem cert : Cert pk2_25_24_0_0 ![5000000000000,1490000000000,0,0] 123541073008655607 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_0_0 123541073008655607 ≤ 126031953891597886 := by decide +kernel
end pk2_25_24_0_0_v

namespace pk2_25_24_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1185092592694,0,0,254626311],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,18032626253,858114480,85349363],
![0,21161976518,4798017179,601151247],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2251405266811,322119514122,0,2053903755],
![3492077870854,95223785901,62289650617,0],
![41663864952020,0,0,0],
![0,908288370303,61435337955,0],
![20482783813186,2636475510,3724119795,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2570071790480,125845082363,21117671491,467793590]
  | some i => match i.val with
    | 1 => ![440666000435,128110065412,17290131374,406539884]
    | 3 => ![440666000435,128110065412,17290131374,406539884]
    | 4 => ![440666000435,128110065412,17290131374,406539884]
    | 5 => ![2524758629834,125845082363,20899621289,467793590]
    | 7 => ![2564479274698,126016433201,21071719748,460521731]
    | 9 => ![2301744283903,125845082363,20899621289,467793590]
    | 10 => ![2762639616721,127988882518,22699952461,391723557]
    | 12 => ![2707497611203,132059803102,26999799270,379905400]
    | 13 => ![3071644296028,125845082363,20899621289,467793590]
    | 15 => ![2682249853551,126979917871,22039410998,419631777]
    | 16 => ![3260931772424,135471113581,26794309999,311321835]
    | 17 => ![2892725860057,129716242531,23768856645,354573773]
    | 18 => ![3533303498285,140333389998,33270458514,284302641]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,79277319,82394001,90219102,90219102,90219102,90219102,82394001,82394001,82394001,82394001,60353500,103358207,100432974,148042798,167105505],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,5043969,4847673,4411425,4411425,4411425,4411425,4847673,4847673,4847673,4847673,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,128051655358,17281277731,135946601,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,79277319,82394000,90219102,90219102,90219102,90219102,82394000,82394000,82394000,82394000,60353500,103358207,100432974,148042798,167105505],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,5043969,4847673,4411425,4411425,4411425,4411425,4847673,4847673,4847673,4847673,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,128051655358,17281277731,135946601,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,79277319,82394000,90219102,90219102,90219102,90219102,82394000,82394000,82394000,82394000,60353500,103358206,100432974,148042798,167105505],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,5043969,4847673,4411425,4411425,4411425,4411425,4847673,4847673,4847673,4847673,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,125787691207,9466467780,0,0,0,0,[140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,123115537,95481128,140107832,140107832,140107832,140107832,95481128,95481128,95481128,95481128,74347704,103936882,104723330,150757097,167105505],[2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,3181565,4152095,2772064,2772064,2772064,2772064,4152095,4152095,4152095,4152095,5389293,3794640,3767294,2558433,2286179]⟩,
⟨49888,125958964964,7408689297,0,0,0,0,[142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,125052454,96099911,142312080,142312080,142312080,142312080,96099911,96099911,96099911,96099911,74966014,104264280,104926185,150877023,167105505],[2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,3127333,4125937,2723658,2723658,2723658,2723658,4125937,4125937,4125937,4125937,5342203,3783256,3760241,2556436,2286179]⟩,
⟨53272,125787691207,10654625316,0,0,0,0,[127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,112240616,95481128,127731964,127731964,127731964,127731964,95481128,95481128,95481128,95481128,70876170,103936882,104723330,150083762,167105505],[3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3505914,4152095,3052308,3052308,3052308,3052308,4152095,4152095,4152095,4152095,5665648,3794640,3767294,2569646,2286179]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,134715400,101954226,153308698,153308698,153308698,153308698,101954226,101954226,101954226,101954226,78050657,108033023,106845407,151475317,167105505],[2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2890484,3878454,2515940,2515940,2515940,2515940,3878454,3878454,3878454,3878454,5128823,3652215,3693509,2546472,2286179]⟩,
⟨51784,131999616266,6433489398,0,0,0,0,[150248660,150248660,150248660,150248660,150248660,150248660,150248660,150248660,150248660,150248660,132026484,113525994,150248660,150248660,150248660,150248660,113525994,113525994,113525994,113525994,77192291,115173299,111913677,151308829,167105505],[2566900,2566900,2566900,2566900,2566900,2566900,2566900,2566900,2566900,2566900,2949534,3461221,2566900,2566900,2566900,2566900,3461221,3461221,3461221,3461221,5188200,3403943,3517282,2549245,2286179]⟩,
⟨46746,125787691207,5412869105,0,0,0,0,[141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,146945236,95481128,170456466,170456466,170456466,170456466,95481128,95481128,95481128,95481128,82860748,103936882,104723330,152408277,167105505],[2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2621913,4152095,2230374,2230374,2230374,2230374,4152095,4152095,4152095,4152095,4819913,3794640,3767294,2530935,2286179]⟩,
⟨49416,126922016211,7054368740,0,0,0,0,[148847592,148847592,148847592,148847592,148847592,148847592,148847592,148847592,148847592,148847592,130795338,99579248,148847592,148847592,148847592,148847592,99579248,99579248,99579248,99579248,76799280,106105203,106066817,151232601,167105505],[2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2976570,3978853,2590232,2590232,2590232,2590232,3978853,3978853,3978853,3978853,5215387,3719246,3720581,2550514,2286179]⟩,
⟨48940,135409392175,6036331569,0,0,0,0,[180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,159013768,116675438,180960705,180960705,180960705,180960705,116675438,116675438,116675438,116675438,85807275,114924031,111671464,152979781,167105505],[2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2420932,3361884,2103502,2103502,2103502,2103502,3361884,3361884,3361884,3361884,4644666,3412611,3525704,2521418,2286179]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648,160527648,160527648,160527648,160527648,160527648,160527648,160527648,160527648,160527648,141058835,105797408,160527648,160527648,160527648,160527648,105797408,105797408,105797408,105797408,80075632,111254016,108105318,151868079,167105505],[2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2751180,3729948,2395721,2395721,2395721,2395721,3729948,3729948,3729948,3729948,4988745,3540219,3649701,2539931,2286179]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,170456466,129728819,196075576,170456466,196075576,196075576,129728819,129728819,129133696,129728819,90047122,122779899,119304996,153802137,167627677],[1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,2230374,2999991,1920942,2230374,1920942,1920942,2999991,2999991,3013060,2999991,4420111,3190963,3288258,2507723,2277483]⟩,
⟨57995,125787691207,17225129140,0,0,0,0,[142622421,142622421,142622421,142622421,142622421,142622421,142622421,142622421,142622421,142622421,125325156,95481128,142622421,142622421,142622421,142622421,95481128,95481128,95481128,95481128,75053067,103936882,104980349,150893908,167105505],[2716843,2716843,2716843,2716843,2716843,2716843,2716843,2716843,2716843,2716843,3119697,4152095,2716843,2716843,2716843,2716843,4152095,4152095,4152095,4152095,5336181,3794640,3758358,2556155,2286179]⟩]
private theorem success : checkAll pk2_25_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_24_0 lg mn ≤ 119144395772329442 := by decide +kernel
theorem cert : Cert pk2_25_24_24_0 ![5000000000000,1490000000000,0,0] 119144395772329442 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_24_0 119144395772329442 ≤ 121653517178456413 := by decide +kernel
end pk2_25_24_24_0_v

namespace pk2_25_24_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1185092592694,0,0,254626311],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,18032626253,3649831735,85349363],
![0,21161976518,2006299923,601151247],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2251405266811,417343300022,62289650617,2053903755],
![3492077870854,0,0,0],
![43752279099431,0,0,0],
![0,908288370303,42811098074,0],
![21292518956822,0,28618394177,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2570071779434,125845082363,21117687633,467793590]
  | some i => match i.val with
    | 1 => ![440665989388,128110065412,17290131374,406539884]
    | 3 => ![440665989388,128110065412,17290131374,406539884]
    | 4 => ![440665989388,128110065412,17290131374,406539884]
    | 5 => ![2524758613850,125845082363,20899637431,467793590]
    | 7 => ![2564479263652,126016433201,21071735889,460521731]
    | 9 => ![2301744272856,125845082363,20899637431,467793590]
    | 10 => ![2762639605675,127988882518,22699968602,391723557]
    | 12 => ![2717294407230,131650672360,26881318220,378565397]
    | 13 => ![3400092315557,125845082363,20899969490,467793590]
    | 15 => ![2682249842505,126979917871,22039427139,419631777]
    | 16 => ![3260931761377,135471113581,26794309999,311321835]
    | 17 => ![2892725844072,129716242531,23768856645,354573773]
    | 18 => ![3533303487239,140333389998,30424783129,284302641]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2863447,100334165,3946940,[90219103,90219103,90219103,90219103,90219103,90219103,90219103,90219103,90219103,90219103,79277319,82394001,90219103,90219103,90219103,90219103,82394001,82394001,82394001,82394001,60353501,103358206,100432974,154348225,174072210],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,5043969,4847673,4411425,4411425,4411425,4411425,4847673,4847673,4847673,4847673,6689122,3819102,3942763,2498629,2186703]⟩,
⟨66736,128051655358,17281277731,135946600,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,79277319,82394000,90219102,90219102,90219102,90219102,82394001,82394001,82394001,82394001,60353501,103358206,100432974,154348225,174072210],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,5043969,4847673,4411425,4411425,4411425,4411425,4847673,4847673,4847673,4847673,6689122,3819102,3942763,2498629,2186703]⟩,
⟨66736,128051655358,17281277731,135946600,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,79277319,82394001,90219102,90219102,90219102,90219102,82394001,82394001,82394001,82394001,60353500,103358206,100432974,154348225,174072210],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,5043969,4847673,4411425,4411425,4411425,4411425,4847673,4847673,4847673,4847673,6689122,3819102,3942763,2498629,2186703]⟩,
⟨53888,125787691207,9466467780,0,0,0,0,[140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,123115537,95481128,140107832,140107832,140107832,140107832,95481128,95481128,95481128,95481128,74347704,103936882,104723330,157062524,174072210],[2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,3181565,4152095,2772064,2772064,2772064,2772064,4152095,4152095,4152095,4152095,5389293,3794640,3767294,2453427,2186703]⟩,
⟨49888,125958964964,7408689297,0,0,0,0,[142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,125052454,96099911,142312080,142312080,142312080,142312080,96099911,96099911,96099911,96099911,74966014,104264280,104926185,157182450,174072210],[2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,3127333,4125937,2723658,2723658,2723658,2723658,4125937,4125937,4125937,4125937,5342203,3783256,3760241,2451430,2186703]⟩,
⟨53272,125787691207,10654625316,0,0,0,0,[127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,112240616,95481128,127731964,127731964,127731964,127731964,95481128,95481128,95481128,95481128,70876170,103936882,104723330,156389189,174072210],[3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3505914,4152095,3052308,3052308,3052308,3052308,4152095,4152095,4152095,4152095,5665648,3794640,3767294,2464640,2186703]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,134715400,101954226,153308698,153308698,153308698,153308698,101954226,101954226,101954226,101954226,78050657,108033023,106845407,157780744,174072210],[2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2890484,3878454,2515940,2515940,2515940,2515940,3878454,3878454,3878454,3878454,5128823,3652215,3693509,2441466,2186703]⟩,
⟨51784,131590669572,6524734117,0,0,0,0,[150792326,150792326,150792326,150792326,150792326,150792326,150792326,150792326,150792326,150792326,132504214,112513081,150792326,150792326,150792326,150792326,112513081,112513081,112513081,112513081,77344793,115029576,111774022,157643836,174072210],[2557846,2557846,2557846,2557846,2557846,2557846,2557846,2557846,2557846,2557846,2939043,3496441,2557846,2557846,2557846,2557846,3496441,3496441,3496441,3496441,5177651,3408941,3522138,2443746,2186703]⟩,
⟨46746,125787691207,5412869105,0,0,0,0,[141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,165799705,95481128,179349687,179349687,179349687,179349687,95481128,95481128,95481128,95481128,87973507,103936882,104723330,159705368,174072210],[2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2307924,4152095,2122960,2122960,2122960,2122960,4152095,4152095,4152095,4152095,4524847,3794640,3767294,2409415,2186703]⟩,
⟨49416,126922016211,7054368740,0,0,0,0,[148847592,148847592,148847592,148847592,148847592,148847592,148847592,148847592,148847592,148847592,130795338,99579248,148847592,148847592,148847592,148847592,99579248,99579248,99579248,99579248,76799280,106105203,106066817,157538028,174072210],[2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2976570,3978853,2590232,2590232,2590232,2590232,3978853,3978853,3978853,3978853,5215387,3719246,3720581,2445508,2186703]⟩,
⟨48940,135409392175,6036331569,0,0,0,0,[180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,159013768,116675438,170456466,170456466,180960705,180960705,116675438,116675438,116675438,116675438,85807275,114924031,111671464,159285208,174072210],[2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2420932,3361884,2230374,2230374,2103502,2103502,3361884,3361884,3361884,3361884,4644666,3412611,3525704,2416412,2186703]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648,160527648,160527648,160527648,160527648,160527648,160527648,160527648,160527648,160527648,141058835,105797408,160527648,160527648,160527648,160527648,105797408,105797408,105797408,105797408,80075632,111254016,108105318,158173506,174072210],[2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2751180,3729948,2395721,2395721,2395721,2395721,3729948,3729948,3729948,3729948,4988745,3540219,3649701,2434925,2186703]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,172295506,129728819,196075576,170456466,196075576,196075576,129728819,129728819,129728819,129133696,90047122,119327963,115950757,160107564,174489644],[1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,2208162,2999991,1920942,2230374,1920942,1920942,2999991,2999991,2999991,3013060,4420111,3287615,3382175,2402717,2181661]⟩,
⟨57995,125787691207,17225129140,0,0,0,0,[142622421,142622421,142622421,142622421,142622421,142622421,142622421,142622421,142622421,142622421,125325156,95481128,142622421,142622421,142622421,142622421,95481128,95481128,95481128,95481128,75053067,103936882,104980349,157199335,174072210],[2716843,2716843,2716843,2716843,2716843,2716843,2716843,2716843,2716843,2716843,3119697,4152095,2716843,2716843,2716843,2716843,4152095,4152095,4152095,4152095,5336181,3794640,3758358,2451149,2186703]⟩]
private theorem success : checkAll pk2_25_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_8_0 lg mn ≤ 121298038067595051 := by decide +kernel
theorem cert : Cert pk2_25_24_8_0 ![5000000000000,1490000000000,0,0] 121298038067595051 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_8_0 121298038067595051 ≤ 123783404185343067 := by decide +kernel
end pk2_25_24_8_0_v

namespace pk2_25_25_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1185092592693,0,0,246358340],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,38648489835,0,93617334],
![0,0,5656131656,601151247],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2251405266811,322665627055,0,2045635784],
![3492077870854,94677672968,62289650617,0],
![0,0,0,0],
![41663864952020,908288370303,37613087872,0],
![20482783813186,2636475514,27546369881,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2420663779593,126391195295,20899621290,459525620]
  | some i => match i.val with
    | 1 => ![440666000436,128110065412,17290131374,406539885]
    | 3 => ![440666000436,128110065412,17290131374,406539885]
    | 4 => ![440666000436,128110065412,17290131374,406539885]
    | 5 => ![2524758629834,126391195295,20899621290,459525620]
    | 7 => ![2564479274698,126562546134,21071719749,452253761]
    | 9 => ![2301744283903,126391195295,20899621290,459525620]
    | 10 => ![2762639616721,127988882518,22699952462,391723557]
    | 12 => ![2699639276147,132387970593,27094834391,380980216]
    | 13 => ![3400092331542,126391195295,20899969516,459525620]
    | 15 => ![2682249853551,127447942176,22039410999,414680764]
    | 16 => ![3260931772424,135471113581,26794310000,311321835]
    | 17 => ![2892725860057,129716242531,23768837825,354573773]
    | 18 => ![3533303498285,140333389998,30164489684,284302641]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,79277319,82394001,90219102,90219102,90219102,90219102,82394001,82394001,82394001,82394001,60353500,103358206,100432974,148042798,167105505],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,5043969,4847673,4411425,4411425,4411425,4411425,4847673,4847673,4847673,4847673,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,128051655358,17281277731,135946601,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,79277319,82394000,90219102,90219102,90219102,90219102,82394000,82394000,82394000,82394000,60353500,103358206,100432974,148042798,167105505],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,5043969,4847673,4411425,4411425,4411425,4411425,4847673,4847673,4847673,4847673,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,128051655358,17281277731,135946601,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219103,90219102,90219102,90219102,79277319,82394001,90219102,90219102,90219102,90219102,82394001,82394001,82394001,82394001,60353500,103358206,100432974,148042798,167105505],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,5043969,4847673,4411425,4411425,4411425,4411425,4847673,4847673,4847673,4847673,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,126333558471,9345375670,0,0,0,0,[140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,123115537,95481128,140107832,140107832,140107832,140107832,95481128,95481128,95481128,95481128,74347704,103936882,104723330,150757097,167105505],[2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,3181565,4152095,2772064,2772064,2772064,2772064,4152095,4152095,4152095,4152095,5389293,3794640,3767294,2558433,2286179]⟩,
⟨49888,126504832229,7290428171,0,0,0,0,[142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,125052454,96099911,142312080,142312080,142312080,142312080,96099911,96099911,96099911,96099911,74966014,104264280,104926185,150877023,167105505],[2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,3127333,4125937,2723658,2723658,2723658,2723658,4125937,4125937,4125937,4125937,5342203,3783256,3760241,2556436,2286179]⟩,
⟨53272,126333558471,10539549451,0,0,0,0,[127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,112240616,95481128,127731964,127731964,127731964,127731964,95481128,95481128,95481128,95481128,70876170,103936882,104723330,150083762,167105505],[3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3505914,4152095,3052308,3052308,3052308,3052308,4152095,4152095,4152095,4152095,5665648,3794640,3767294,2569646,2286179]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,134715400,101250699,153308698,153308698,153308698,153308698,101250699,101250699,101250699,101250699,78050657,106989570,106845407,151475317,167105505],[2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2890484,3908194,2515940,2515940,2515940,2515940,3908194,3908194,3908194,3908194,5128823,3688496,3693509,2546472,2286179]⟩,
⟨51784,132327636133,6360301178,0,0,0,0,[149812580,149812580,149812580,149812580,149812580,149812580,149812580,149812580,149812580,149812580,131643292,112986411,149812580,149812580,149812580,149812580,112986411,112986411,112986411,112986411,77069967,115288581,112025696,151285103,167105505],[2574162,2574162,2574162,2574162,2574162,2574162,2574162,2574162,2574162,2574162,2957949,3479983,2574162,2574162,2574162,2574162,3479983,3479983,3479983,3479983,5196662,3400716,3513387,2549640,2286179]⟩,
⟨46746,126333558471,5295185452,0,0,0,0,[141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,95481128,170456466,179349687,179349687,179349687,95481128,95481128,95481128,95481128,87973507,103936882,104723330,153399941,167105505],[2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,4152095,2230374,2122960,2122960,2122960,4152095,4152095,4152095,4152095,4524847,3794640,3767294,2514421,2286179]⟩,
⟨49416,127389829977,6953602076,0,0,0,0,[148847592,148847592,148847592,148847592,148847592,148847592,148847592,148847592,148847592,148847592,130795338,99297254,148847592,148847592,148847592,148847592,99297254,99297254,99297254,99297254,76799280,105955999,106066817,151232601,167105505],[2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2976570,3990774,2590232,2590232,2590232,2590232,3990774,3990774,3990774,3990774,5215387,3724434,3720581,2550514,2286179]⟩,
⟨48940,135409392175,6036331569,0,0,0,0,[180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,159013768,116675438,170456466,180960705,180960705,180960705,116675438,116675438,116675438,116675438,85807275,114924031,111671464,152979781,167105505],[2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2420932,3361884,2230374,2103502,2103502,2103502,3361884,3361884,3361884,3361884,4644666,3412611,3525704,2521418,2286179]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648,160527648,160527648,160527648,160527648,160527648,160527648,160527648,160527648,160527648,141058835,105797408,160527648,160527648,160527648,160527648,105797408,105797408,105797408,105797408,80075632,110290023,108105318,151868079,167105505],[2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2751180,3729948,2395721,2395721,2395721,2395721,3729948,3729948,3729948,3729948,4988745,3573737,3649701,2539931,2286179]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,172295506,128792931,170456466,196075576,170456466,196075576,128792931,128792931,128792931,128792931,90047122,119012215,115643944,153802137,167627677],[1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,2208162,3022601,2230374,1920942,2230374,1920942,3022601,3022601,3022601,3022601,4420111,3296456,3390766,2507723,2277483]⟩,
⟨51867,126333558471,12668252587,0,0,0,0,[134331237,134331237,134331237,134331237,134331237,134331237,134331237,134331237,134331237,134331237,118039528,95481128,134331237,134331237,134331237,134331237,95481128,95481128,95481128,95481128,72727321,103936882,104723330,150442809,167105505],[2898920,2898920,2898920,2898920,2898920,2898920,2898920,2898920,2898920,2898920,3323691,4152095,2898920,2898920,2898920,2898920,4152095,4152095,4152095,4152095,5518285,3794640,3767294,2563667,2286179]⟩]
private theorem success : checkAll pk2_25_25_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_25_24_0 lg mn ≤ 118475248770852054 := by decide +kernel
theorem cert : Cert pk2_25_25_24_0 ![5000000000000,1490000000000,0,0] 118475248770852054 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_25_24_0 118475248770852054 ≤ 120912539460398450 := by decide +kernel
end pk2_25_25_24_0_v

namespace pk2_25_25_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1185092592694,0,0,246358340],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,18032626253,3649831735,694768579],
![0,20615863585,2006299923,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2251405266811,322665627055,0,2045635784],
![3492077870854,94677672968,62289650618,0],
![43752279099431,0,0,0],
![0,706355489680,42811098074,0],
![21292518956822,201932880625,28618394176,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2420663768547,126391195295,20899637430,459525620]
  | some i => match i.val with
    | 1 => ![440665989388,128110065412,17290131374,406539885]
    | 3 => ![440665989388,128110065412,17290131374,406539885]
    | 4 => ![440665989388,128110065412,17290131374,406539885]
    | 5 => ![2524758613850,126391195295,20899637430,459525620]
    | 7 => ![2564479263652,126562546134,21071735888,452253761]
    | 9 => ![2301744272856,126391195295,20899637430,459525620]
    | 10 => ![2762639605675,127988882518,22699968601,391723557]
    | 12 => ![2678487750136,133271287425,27350636660,383873141]
    | 13 => ![3400092315557,126391195295,20899969489,459525620]
    | 15 => ![2682249842505,127447942176,22039427138,414680764]
    | 16 => ![3260931761377,135471113581,26794309998,311321835]
    | 17 => ![2892725844072,129716242531,23768853965,354573773]
    | 18 => ![3533303487239,140333389998,30164489682,284302641]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,79277319,82394000,90219102,90219102,90219102,90219102,82394000,82394000,82394000,82394000,60353500,103358206,100432974,154348225,174072210],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,5043969,4847673,4411425,4411425,4411425,4411425,4847673,4847673,4847673,4847673,6689122,3819102,3942763,2498629,2186703]⟩,
⟨66736,128051655358,17281277731,135946601,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,79277319,82394000,90219102,90219102,90219102,90219102,82394000,82394000,82394000,82394000,60353500,103358206,100432974,154348225,174072210],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,5043969,4847673,4411425,4411425,4411425,4411425,4847673,4847673,4847673,4847673,6689122,3819102,3942763,2498629,2186703]⟩,
⟨66736,128051655358,17281277731,135946601,2863447,100334165,3946940,[90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,90219102,79277319,82394000,90219102,90219102,90219102,90219102,82394000,82394000,82394000,82394000,60353500,103358206,100432974,154348225,174072210],[4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,4411425,5043969,4847673,4411425,4411425,4411425,4411425,4847673,4847673,4847673,4847673,6689122,3819102,3942763,2498629,2186703]⟩,
⟨53888,126333558471,9345375670,0,0,0,0,[140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,140107832,123115537,95481128,140107832,140107832,140107832,140107832,95481128,95481129,95481129,95481129,74347704,103936882,104723330,157062524,174072210],[2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,2772064,3181565,4152095,2772064,2772064,2772064,2772064,4152095,4152095,4152095,4152095,5389293,3794640,3767294,2453427,2186703]⟩,
⟨49888,126504832229,7290428171,0,0,0,0,[142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,142312080,125052454,96099911,142312080,142312080,142312080,142312080,96099911,96099911,96099911,96099911,74966014,104264280,104926185,157182450,174072210],[2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,2723658,3127333,4125937,2723658,2723658,2723658,2723658,4125937,4125937,4125937,4125937,5342203,3783256,3760241,2451430,2186703]⟩,
⟨53272,126333558471,10539549451,0,0,0,0,[127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,127731964,112240616,95481128,127731964,127731964,127731964,127731964,95481128,95481128,95481128,95481128,70876170,103936882,104723330,156389189,174072210],[3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3052308,3505914,4152095,3052308,3052308,3052308,3052308,4152095,4152095,4152095,4152095,5665648,3794640,3767294,2464640,2186703]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,153308698,134715400,101250699,153308698,153308698,153308698,153308698,101250699,101250699,101250699,101250699,78050657,106989570,106845407,157780744,174072210],[2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2515940,2890484,3908194,2515940,2515940,2515940,2515940,3908194,3908194,3908194,3908194,5128823,3688496,3693509,2441466,2186703]⟩,
⟨51784,133210555606,6163303035,0,0,0,0,[148638800,148638800,148638800,148638800,148638800,148638800,148638800,148638800,148638800,148638800,130611868,115173299,148638800,148638800,148638800,148638800,115173299,115173299,115173299,115173299,76740712,115598881,112327214,157526669,174072210],[2593709,2593709,2593709,2593709,2593709,2593709,2593709,2593709,2593709,2593709,2980599,3403943,2593709,2593709,2593709,2593709,3403943,3403943,3403943,3403943,5219438,3392027,3502903,2445697,2186703]⟩,
⟨46746,126333558471,5295185452,0,0,0,0,[141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,141149773,165799705,95481128,179349687,179349687,179349687,179349687,95481128,95481128,95481128,95481128,87973507,103936882,104723330,159705368,174072210],[2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2749183,2307924,4152095,2122960,2122960,2122960,2122960,4152095,4152095,4152095,4152095,4524847,3794640,3767294,2409415,2186703]⟩,
⟨49416,127389829977,6953602076,0,0,0,0,[148847592,148847592,148847592,148847592,148847592,148847592,148847592,148847592,148847592,148847592,130795338,99297254,148847592,148847592,148847592,148847592,99297254,99297254,99297254,99297254,76799280,105955999,106066817,157538028,174072210],[2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2590232,2976570,3990774,2590232,2590232,2590232,2590232,3990774,3990774,3990774,3990774,5215387,3724434,3720581,2445508,2186703]⟩,
⟨48940,135409392175,6036331569,0,0,0,0,[180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,180960705,159013768,116675438,170456466,170456466,180960705,180960705,116675438,116675438,116675438,116675438,85807275,114924031,111671464,159285208,174072210],[2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2103502,2420932,3361884,2230374,2230374,2103502,2103502,3361884,3361884,3361884,3361884,4644666,3412611,3525704,2416412,2186703]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648,160527648,160527648,160527648,160527648,160527648,160527648,160527648,160527648,160527648,141058835,105797408,160527648,160527648,160527648,160527648,105797408,105797408,105797408,105797408,80075632,110290023,108105318,158173506,174072210],[2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2395721,2751180,3729948,2395721,2395721,2395721,2395721,3729948,3729948,3729948,3729948,4988745,3573737,3649701,2434925,2186703]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,196075576,172295506,128792931,196075576,196075576,196075576,196075576,128792931,128792931,128792931,128792931,90047122,119012215,115643944,160107564,174489644],[1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,1920942,2208162,3022601,1920942,1920942,1920942,1920942,3022601,3022601,3022601,3022601,4420111,3296456,3390766,2402717,2181661]⟩,
⟨51867,126333558471,12668252587,0,0,0,0,[134331237,134331237,134331237,134331237,134331237,134331237,134331237,134331237,134331237,134331237,118039528,95481128,134331237,134331237,134331237,134331237,95481128,95481128,95481128,95481128,72727321,103936882,104723330,156748236,174072210],[2898920,2898920,2898920,2898920,2898920,2898920,2898920,2898920,2898920,2898920,3323691,4152095,2898920,2898920,2898920,2898920,4152095,4152095,4152095,4152095,5518285,3794640,3767294,2458661,2186703]⟩]
private theorem success : checkAll pk2_25_25_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_25_8_0 lg mn ≤ 120628891364878148 := by decide +kernel
theorem cert : Cert pk2_25_25_8_0 ![5000000000000,1490000000000,0,0] 120628891364878148 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_25_8_0 120628891364878148 ≤ 123042426766102433 := by decide +kernel
end pk2_25_25_8_0_v

namespace pk2_28_0_0_0_v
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
![1838469973597,243449195002,76072567970,1637150579],
![6102981255730,183188710230,0,0],
![0,0,0,0],
![42451190241639,858055067835,28801415352,0],
![21976075618938,0,28246729558,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2077681739766,134006776874,20821210076,415343126]
  | some i => match i.val with
    | 1 => ![440665755582,116750052667,19853882814,406539132]
    | 3 => ![440665755582,116750052667,19853882814,406539280]
    | 4 => ![440665755582,116750052667,19853882814,406539280]
    | 5 => ![1874324054570,114027033570,19823861820,456138529]
    | 7 => ![1890443996293,114027033570,19823861820,451623830]
    | 9 => ![1726910994782,114027033570,21739423798,497422904]
    | 10 => ![2051107186158,116232945096,20525335877,424585224]
    | 12 => ![1987386969364,115309453772,23145093768,429103491]
    | 13 => ![2037839285081,114080026097,19823861820,449869578]
    | 15 => ![1968840502679,115040665483,19823861820,449869578]
    | 16 => ![2275491372538,120021716373,22770374625,371191531]
    | 17 => ![2125075428300,117304959858,21265519247,398862739]
    | 18 => ![2449103148584,123458822223,28583019031,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2863447,100334165,3946940,[80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,120242924,91016967,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002779,127199362,123599381,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,116696752892,19843875872,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,127199362,123599381,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,116696752892,19843875872,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016967,91016966,91016966,91016966,67002778,127199362,123599381,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,153361249,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77574937,127199362,123599381,161643121,179897305],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,2515065,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5161731,3067220,3168018,2377145,2116346]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,154147314,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77825867,127199362,123599381,161691791,179897305],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,2501975,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5144373,3067220,3168018,2376335,2116346]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,146172903,105235633,202586354,202586354,202586354,202586354,105235633,105235633,105235633,105235633,75280246,127199362,125857657,161198045,179897305],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,2638873,3749481,1842303,1842303,1842303,1842303,3749481,3749481,3749481,3749481,5320466,3067220,3104787,2384557,2116346]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619601,138619601,138619601,138619600,138619601,138619601,138619601,138619601,138619601,138619601,161981780,106025487,199155982,199155982,199155982,199155982,106025487,106025487,106025487,106025487,80326816,128050282,124426218,162176872,179897305],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2371505,3722018,1883736,1883736,1883736,1883736,3722018,3722018,3722018,3722018,4971370,3043395,3144867,2368256,2116346]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,158874566,115445983,216851237,216851237,216851237,216851237,115445983,115445983,115445983,115445983,79334919,129001832,127514541,161984485,179897305],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2423251,3396308,1723531,1723531,1723531,1723531,3396308,3396308,3396308,3396308,5039984,3016752,3058396,2371460,2116346]⟩,
⟨46746,114027927428,7948159370,0,0,0,0,[128185038,128185038,128185038,128185038,128185038,128185038,128185038,128185038,128185038,128185038,161334797,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,80120283,127199362,123599381,162136813,179897305],[3039622,3039622,3039622,3039622,3039622,3039622,3039622,3039622,3039622,3039622,2382280,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,4985656,3067220,3168018,2368924,2116346]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793,133059792,133059793,133059792,133059792,133059792,133059793,133059793,133059793,133059793,157970190,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,79046221,127199362,123599381,161928489,179897305],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2438311,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5059955,3067220,3168018,2372393,2116346]⟩,
⟨48940,119966944847,9248530741,0,0,0,0,[153784110,153784110,153784110,153784110,153784110,153784110,153784110,153784110,153784110,153784110,170456466,114098680,214320492,214320492,202924354,214320492,114098680,114098680,114098680,114098680,83819669,130774005,127072854,162854341,179897305],[2508023,2508023,2508023,2508023,2508023,2508023,2508023,2508023,2508023,2508023,2230374,3441308,1744372,1744372,1838221,1744372,3441308,3441308,3441308,3441308,4762880,2977038,3070763,2356974,2116346]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618593,143618593,165588722,108686821,204154974,202924354,204154974,202924354,108686821,108686821,108686821,108686821,81478237,128948160,125298683,162400200,179897305],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2311438,3629482,1828087,1838221,1828087,1838221,3629482,3629482,3629482,3629482,4902139,3018255,3120438,2364537,2116346]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,181389383,134998067,202924354,251394156,202924354,250671240,134998067,134998067,134998067,134998067,86522185,135816729,133924304,163378518,179897305],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2098324,2884277,1838221,1441315,1838221,1445019,2884277,2884277,2884277,2884277,4602146,2866299,2907857,2348245,2116346]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,163277644,106981623,200951967,200951967,200951967,200951967,106981623,106981623,106981623,106981623,80740486,128372862,124739668,162257107,179897305],[2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2349925,3688772,1862044,1862044,1862044,1862044,3688772,3688772,3688772,3688772,4946017,3034363,3136091,2366920,2116346]⟩]
private theorem success : checkAll pk2_28_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_0_0_0 lg mn ≤ 122105338870805166 := by decide +kernel
theorem cert : Cert pk2_28_0_0_0 ![5000000000000,1490000000000,0,0] 122105338870805166 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_0_0_0 122105338870805166 ≤ 124650019357982991 := by decide +kernel
end pk2_28_0_0_0_v

namespace pk2_28_12_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487537450308,0,0,378990863],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68152277],
![0,284197876,0,0],
![0,0,0,0],
![0,0,0,0],
![961047699770,81148381623,976040629,582811858],
![1342653647,0,5918051231,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2273326796462,439360989419,0,385287984],
![5635389865473,0,72250979536,1151463475],
![43085276824602,0,0,159090973],
![0,863568955929,35450541686,0],
![21977445935894,0,27986384916,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1614747496085,126679238504,22198543041,438948340]
  | some i => match i.val with
    | 1 => ![440665796023,118956113476,19356014395,406539159]
    | 3 => ![415912069844,118956113476,19356014395,431080132]
    | 4 => ![415912069844,118956113476,19356014395,431080132]
    | 5 => ![1429990502317,106308830613,19325993402,518504806]
    | 7 => ![1461083077809,106308830613,19325993402,518504806]
    | 9 => ![1330449282563,106406564157,19325993402,539825035]
    | 10 => ![1564997249905,106308830613,19325993402,518504806]
    | 12 => ![1393483560959,106667091075,21964744353,513451707]
    | 13 => ![1850728930295,106308830613,19325993402,518504806]
    | 15 => ![1486145662360,106308830613,19325993402,518504806]
    | 16 => ![1663976739205,108775790044,20032001899,498745672]
    | 17 => ![1605330556320,107051226947,19325993402,518504806]
    | 18 => ![1737176245273,109937575131,25003245265,406593073]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118901821309,19346231419,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,92126086,84348781,153603424,153603424,153603424,153603424,84348781,84348781,84348781,84348781,64796372,119449475,116068829,159667295,179897305],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,4315105,4731411,2511032,2511032,2511032,2511032,4731411,4731411,4731411,4731411,6215241,3284213,3378869,2410049,2116346]⟩,
⟨66736,118901821309,19346231419,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,119449474,116068829,159592557,179897305],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,118901821309,19346231419,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,119449474,116068829,159592557,179897305],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3284213,3378869,2411294,2116346]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,103936882,116263772,116263772,116594897,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,72607400,119449474,116068829,161182312,179897305],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3794640,3373411,3373411,3364139,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5527832,3284213,3378869,2384819,2116346]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[118791706,118791706,118791706,118791706,118791706,118791706,118791706,103936882,118791706,118791706,118111065,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,73091397,119449474,116068829,161276188,179897305],[3302630,3302630,3302630,3302630,3302630,3302630,3302630,3794640,3302630,3302630,3321688,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5489302,3284213,3378869,2383256,2116346]⟩,
⟨53272,106357917379,14750672421,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,111740941,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,71057901,119449474,116068829,160881773,179897305],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,3523288,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5651181,3284213,3378869,2389824,2116346]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,103936882,127240336,127240336,123178265,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,74708968,119449474,116068829,161589930,179897305],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3794640,3066073,3066073,3179809,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5360534,3284213,3378869,2378031,2116346]⟩,
⟨51784,106618327099,12096595698,0,0,0,0,[113295596,113295596,113295596,113295596,113295596,113295596,113295596,104568773,113295596,113295596,114814686,103761766,191432522,191432522,191432522,191432522,103761766,103761766,103761766,103761766,72039114,119953017,119179539,161072088,179897305],[3469232,3469232,3469232,3469232,3469232,3469232,3469232,3772668,3469232,3469232,3416413,3802042,1977021,1977021,1977021,1977021,3802042,3802042,3802042,3802042,5573071,3270114,3291771,2386655,2116346]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,103936882,128697654,128697654,137111487,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,79156784,119449474,116068829,162452623,179897305],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3794640,3025269,3025269,2837865,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5052307,3284213,3378869,2363664,2116346]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,103936882,120829392,120829392,119333200,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,73481531,119449474,116068829,161351858,179897305],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3794640,3245576,3245576,3287469,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5458245,3284213,3378869,2381996,2116346]⟩,
⟨48940,108726077475,11586754993,0,0,0,0,[135287768,135287768,135287768,135287768,135287768,135287768,135287768,124866953,135287768,135287768,128004839,96811440,181848515,181848515,181848515,181848515,96811440,96811440,96811440,96811440,76249725,120305896,116901012,161888773,179897305],[2877915,2877915,2877915,2877915,2877915,2877915,2877915,3132527,2877915,2877915,3044668,4095858,2092779,2092779,2092779,2092779,4095858,4095858,4095858,4095858,5253403,3260234,3355568,2373054,2116346]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519585,130519585,130519585,130519585,130519584,130519584,113693081,130519585,130519585,125145046,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,75336811,119449474,116068829,161711706,179897305],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3455411,2982626,2982626,3124740,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5316553,3284213,3378869,2376003,2116346]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,131574278,114686711,215425037,215425037,215425037,215425037,114686711,114686711,114686711,114686711,77389175,124549753,122761065,162109780,179897305],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,2959464,3420862,1735276,1735276,1735276,1735276,3420862,3420862,3420862,3420862,5174581,3141408,3191490,2369374,2116346]⟩,
⟨65075,126621472105,22187430862,0,0,0,0,[131285217,131285217,131285217,131285217,131285217,131285217,131285217,121172708,131285217,131285217,125604246,104493564,196278450,196278450,196278450,196278450,104493564,104493564,104493564,104493564,75483399,122897680,119419444,161740138,179897305],[2965812,2965812,2965812,2965812,2965812,2965812,2965812,3235963,2965812,2965812,3111883,3775283,1918491,1918491,1918491,1918491,3775283,3775283,3775283,3775283,5306413,3187665,3285054,2375529,2116346]⟩]
private theorem success : checkAll pk2_28_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_12_0_0 lg mn ≤ 115429640792184009 := by decide +kernel
theorem cert : Cert pk2_28_12_0_0 ![5000000000000,1490000000000,0,0] 115429640792184009 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_12_0_0 115429640792184009 ≤ 117977959552409235 := by decide +kernel
end pk2_28_12_0_0_v

namespace pk2_28_12_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190817200553,0,0,486936535],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112552665264,19877078938,0,198371616],
![0,0,0,0],
![0,0,0,0],
![536539252914,38944368961,0,0],
![0,13923486224,1507201614,484592038],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2621342426515,301396607671,0,1682127909],
![4905576019437,157159525543,69587736176,0],
![256841141432,0,0,0],
![43818909930506,652063239149,41869279339,0],
![21978788589537,215749340036,28788743806,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127952141433,95433686511,28071665313,481591736]
  | some i => match i.val with
    | 1 => ![440665796021,115282640511,20185051458,406538938]
    | 3 => ![415912069842,115282640511,20185051458,432358934]
    | 4 => ![415912069842,115282640511,20185051458,432358934]
    | 5 => ![973291340475,91557708941,20155030465,746048245]
    | 7 => ![1171739845967,91557708941,20155030465,746048245]
    | 9 => ![918161934685,91557708941,20155030465,746048245]
    | 10 => ![1065309810354,93661911323,20181660440,746048245]
    | 12 => ![849986699250,93104669910,21526968937,698354773]
    | 13 => ![1231643298193,91557708941,20155030465,746048245]
    | 15 => ![995932787283,92075455206,20155030465,746048245]
    | 16 => ![821097164577,95455221126,20155030465,746048245]
    | 17 => ![1077041232911,93930174174,20155030465,746048245]
    | 18 => ![1044552624332,93187253117,22885449375,651140638]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2863447,100334165,3946940,[67478977,67478977,67478977,67478977,67478977,67478977,67478977,55833362,79506135,79506135,62445033,75623200,136839670,136839670,136839670,136839670,75623200,75623200,75623200,75623200,60738826,107646313,107557216,159667295,179897305],[5962657,5962657,5962657,5962657,5962657,5962657,5962657,7244217,5028140,5028140,6456640,5296742,2843834,2843834,2843834,2843834,5296742,5296742,5296742,5296742,6644697,3665661,3668759,2410049,2116346]⟩,
⟨66736,115230000848,20174895541,128310011,3036123,94698049,4185199,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,107343770,107557216,159592557,179897305],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3676180,3668759,2411294,2116346]⟩,
⟨66736,115230000848,20174895541,128310011,3036123,94698049,4185199,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,107343770,107557216,159592557,179897305],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3676180,3668759,2411294,2116346]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,116031130,116031130,79112747,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,66059558,107557216,107557216,160699297,179897305],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3379925,3379925,5055353,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6091497,3668759,3668759,2392863,2116346]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,96374955,136118666,136118666,88789750,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,69148688,107557216,107557216,161298461,179897305],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4114310,2859668,2859668,4483620,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5811098,3668759,3668759,2382885,2116346]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112947,98112946,98112947,98112947,98112947,98112947,98112947,77346136,110140104,110140104,76424453,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,65201390,107557216,107557216,160532848,179897305],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,5241316,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6173660,3668759,3668759,2395635,2116346]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,83599867,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,67491953,110689950,107557216,160977123,179897305],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,4775953,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5961479,3559832,3668759,2388236,2116346]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,73099999,82819159,155565717,155565717,155565717,155565717,82819159,82819159,82819159,82819159,64140145,110316895,109174715,160327010,179897305],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,5488618,4822387,2478354,2478354,2478354,2478354,4822387,4822387,4822387,4822387,6282612,3572803,3612517,2399063,2116346]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,100870191,136118666,136118666,91710842,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,70081170,107557216,107557216,161479324,179897305],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,3924280,2859668,2859668,4336079,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5728935,3668759,3668759,2379873,2116346]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423393,83182166,118450550,118450550,80216818,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,66412004,110689950,107557216,160767657,179897305],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3312182,3312182,4978979,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6059505,3559832,3668759,2391724,2116346]⟩,
⟨48940,94600428432,14525045614,0,0,0,0,[87740788,87740788,87740788,87740788,87740788,87740788,87740788,70062265,99767946,99767946,71691251,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,63690440,109963803,107557216,160239786,179897305],[4536601,4536601,4536601,4536601,4536601,4536601,4536601,5730440,3970876,3970876,5600763,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6328781,3585080,3668759,2400515,2116346]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,127117622,127117622,84171926,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,67674568,110689950,107557216,161012543,179897305],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3069509,3069509,4741929,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5944903,3559832,3668759,2387646,2116346]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806,111618806,111618806,111618806,111618806,111618806,111618806,86830657,123645964,123645964,82587679,87703578,164740504,164740504,164740504,164740504,87703578,87703578,87703578,87703578,67168839,112694905,110775976,160914452,179897305],[3527535,3527535,3527535,3527535,3527535,3527535,3527535,4583799,3166714,3166714,4836154,4538481,2325564,2325564,2325564,2325564,4538481,4538481,4538481,4538481,5990808,3490118,3556841,2389280,2116346]⟩,
⟨65075,95389975859,28057911122,0,0,0,0,[120530697,120530697,120530697,120530697,120530697,120530697,120530697,93089053,132557855,132557855,86654507,104941751,189891391,189891391,189891391,189891391,104941751,104941751,104941751,104941751,68467067,113714223,116853369,161166255,179897305],[3253939,3253939,3253939,3253939,3253939,3253939,3253939,4266467,2937865,2937865,4594276,3759700,1995635,1995635,1995635,1995635,3759700,3759700,3759700,3759700,5872969,3454676,3356902,2385086,2116346]⟩]
private theorem success : checkAll pk2_28_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_12_12_0 lg mn ≤ 108722235267488885 := by decide +kernel
theorem cert : Cert pk2_28_12_12_0 ![5000000000000,1490000000000,0,0] 108722235267488885 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_12_12_0 108722235267488885 ≤ 111267162445354277 := by decide +kernel
end pk2_28_12_12_0_v

namespace pk2_28_16_0_0_v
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
![1270690248259,91951348822,8963416700,610146326],
![2712709676,50092180,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973598,390373548187,0,1729104485],
![4480587730519,0,72786985221,0],
![42336613645762,0,0,0],
![0,691382395273,51245516602,0],
![21289806247147,202937029607,3845625030,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2077681605371,134006776874,20821210076,415343126]
  | some i => match i.val with
    | 1 => ![440665989388,116750052667,19853882814,406539280]
    | 3 => ![440665989388,116750052667,19853882814,406539280]
    | 4 => ![440665989388,116750052667,19853882814,406539280]
    | 5 => ![1874323920174,114027033570,19823862347,456138529]
    | 7 => ![1890443861896,114027033570,19823862347,451623830]
    | 9 => ![1726910828407,114027033570,21032927084,497422904]
    | 10 => ![2051107051763,116232945096,20525335503,424585224]
    | 12 => ![1987386802989,115309453772,23145080080,429103491]
    | 13 => ![2458748813712,114080026097,19823862347,449869578]
    | 15 => ![1968840368284,115040665483,19823862347,449869578]
    | 16 => ![2275491208715,120021716373,22770364008,371191531]
    | 17 => ![2125075293904,117304959858,21265518873,398863223]
    | 18 => ![2449103305209,123458822223,28583005343,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,123213798,119726616,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,116696752892,19843875872,135946601,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,123213798,119726616,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,116696752892,19843875872,135946601,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,123213798,119726616,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2498629,2186703]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,153361249,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77574937,123213798,119726616,156398788,174072210],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,2515065,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5161731,3178814,3276453,2464480,2186703]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,154147314,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77825867,123213798,119726616,156447458,174072210],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,2501975,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5144373,3178814,3276453,2463670,2186703]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,146172903,105235633,202586354,202586354,202586354,202586354,105235633,105235633,105235633,105235633,75280246,123213799,121152150,155953712,174072210],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,2638873,3749481,1842303,1842303,1842303,1842303,3749481,3749481,3749481,3749481,5320466,3178814,3236539,2471892,2186703]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619601,138619601,138619600,138619601,138619600,138619600,161981780,106025487,199155982,199155982,199155982,199155982,106025487,106025487,106025487,106025487,80326816,124064718,120553453,156932539,174072210],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2371505,3722018,1883736,1883736,1883736,1883736,3722018,3722018,3722018,3722018,4971370,3154989,3253302,2455592,2186703]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,158874566,115445983,216851237,216851237,216851237,216851237,115445983,115445983,115445983,115445983,79334919,124488666,123641776,156740152,174072210],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2423251,3396308,1723531,1723531,1723531,1723531,3396308,3396308,3396308,3396308,5039984,3143118,3166831,2458796,2186703]⟩,
⟨46746,114027927428,7948159370,0,0,0,0,[128185038,128185038,128185038,128185038,128185038,128185038,128185038,128185038,128185038,128185038,181859745,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,86672336,123213798,119726616,158163308,174072210],[3039622,3039622,3039622,3039622,3039622,3039622,3039622,3039622,3039622,3039622,2092643,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,4593215,3178814,3276453,2435095,2186703]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059793,133059792,133059792,133059792,133059793,157970190,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,79046221,123213798,119726616,156684156,174072210],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2438311,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5059955,3178814,3276453,2459728,2186703]⟩,
⟨48940,119966944847,9248530741,0,0,0,0,[153784110,153784110,153784110,153784110,153784110,153784110,153784110,153784110,153784110,153784110,172923486,114098680,214320492,214320492,214320492,214320492,114098680,114098680,114098680,114098680,83819669,126788441,123200089,157610009,174072210],[2508023,2508023,2508023,2508023,2508023,2508023,2508023,2508023,2508023,2508023,2200577,3441308,1744372,1744372,1744372,1744372,3441308,3441308,3441308,3441308,4762880,3078726,3179198,2444310,2186703]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618593,143618593,143618593,143618592,143618592,165588722,108686821,204154974,204154974,204154974,204154974,108686821,108686821,108686821,108686821,81478237,124962596,121425918,157155867,174072210],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2311438,3629482,1828087,1828087,1828087,1828087,3629482,3629482,3629482,3629482,4902139,3129849,3228874,2451872,2186703]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,181389383,134998067,251394156,251394156,250671240,251394156,134998067,134998067,134998067,134998067,86522185,131554356,130051539,158134185,174072210],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2098324,2884277,1441315,1441315,1445019,1441315,2884277,2884277,2884277,2884277,4602146,2959902,2992904,2435580,2186703]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,163277644,106981623,200951967,200951967,200951967,200951967,106981623,106981623,106981623,106981623,80740486,124387298,120866903,157012774,174072210],[2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2349925,3688772,1862044,1862044,1862044,1862044,3688772,3688772,3688772,3688772,4946017,3145957,3244526,2454255,2186703]⟩]
private theorem success : checkAll pk2_28_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_16_0_0 lg mn ≤ 120011727636438435 := by decide +kernel
theorem cert : Cert pk2_28_16_0_0 ![5000000000000,1490000000000,0,0] 120011727636438435 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_16_0_0 120011727636438435 ≤ 122580508457378588 := by decide +kernel
end pk2_28_16_0_0_v

namespace pk2_28_20_20_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190817200553,0,0,486936535],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112552665264,19877078938,0,192358046],
![0,0,0,369851662],
![0,0,0,0],
![1606546206032,21277177035,4757720466,0],
![3132534572,76585371980,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,1468485,0,0],
![0,0,0,0],
![0,0,0,0],
![1978491067400,224436992612,76661512809,438457946],
![4480587730519,162671348863,0,1104532218],
![0,0,0,0],
![40248199498351,707582250665,45066966869,0],
![20479651278611,189318433451,3754140239,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127951986108,99509979961,27305458018,481588722]
  | some i => match i.val with
    | 1 => ![440665677613,115282640511,20185051458,406538938]
    | 3 => ![415912314698,115282640511,20185051458,432358934]
    | 4 => ![415912314698,115282640511,20185051458,432358934]
    | 5 => ![973291553276,91557708941,20155031017,673261499]
    | 7 => ![1171740058768,91557708941,20155031017,673261499]
    | 9 => ![918162147486,91557708941,20155031017,673261499]
    | 10 => ![1065310023155,93661911323,20181660440,673261499]
    | 12 => ![849986944105,93104669910,21526939171,648346902]
    | 13 => ![1231643510994,91557708941,20155031017,673261499]
    | 15 => ![995933000084,92075455206,20155031017,673261499]
    | 16 => ![821097046169,94234413188,20155031017,673261499]
    | 17 => ![1077041114503,93930174174,20155031017,673261499]
    | 18 => ![1044552869187,93187253117,22885418759,596836735]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2863447,100334165,3946940,[67478977,67478977,67478977,67478977,67478977,67478977,67478977,55833362,79506135,79506135,114622104,86762330,168250965,168250965,168250965,168250965,86762330,86762330,86762330,86762330,67388104,123213799,119726616,148117535,167105505],[5962657,5962657,5962657,5962657,5962657,5962657,5962657,7244217,5028140,5028140,3423109,4587863,2267103,2267103,2267103,2267103,4587863,4587863,4587863,4587863,5970905,3178814,3276453,2602390,2286179]⟩,
⟨66736,115230000848,20174895541,128310011,3036123,94698049,4185199,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,113415033,85852779,168250965,168250965,168250965,168250965,85852779,85848646,85848646,85848646,67002779,123213799,119726616,148042798,167105505],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,3465079,4641959,2267103,2267103,2267103,2267103,4641959,4642205,4642205,4642205,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,115230000848,20174895541,128310011,3036123,94698049,4185199,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,113415033,85852779,168250965,168250965,168250965,168250965,85852779,85848646,85848646,85848646,67002778,123213798,119726616,148042798,167105505],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,3465079,4641959,2267103,2267103,2267103,2267103,4641959,4642205,4642205,4642205,6005881,3178814,3276453,2603635,2286179]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,116031130,116031130,131289819,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,72708836,123213798,119726616,149149538,167105505],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3379925,3379925,2965711,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5519757,3178814,3276453,2585204,2286179]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003973,104003973,104003973,104003973,104003973,104003973,104003973,96374955,136118666,136118666,140966821,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,75797966,123213798,119726616,149748702,167105505],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4114310,2859668,2859668,2753201,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5284653,3178814,3276453,2575226,2286179]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112947,98112947,98112946,98112947,98112947,98112947,98112947,77346136,110140104,110140104,128601524,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,71850668,123213798,119726616,148983089,167105505],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,3027961,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5588072,3178814,3276453,2587976,2286179]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,135776939,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,74141231,123213798,119726616,149427364,167105505],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,2867172,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5405729,3178814,3276453,2580577,2286179]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,125277070,94506413,177518802,177518802,177518802,177518802,94506413,94506413,94506413,94506413,70789423,124751649,121344115,148777251,167105505],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,3121044,4194878,2145074,2145074,2145074,2145074,4194878,4194878,4194878,4194878,5672554,3135755,3231164,2591404,2286179]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003973,104003973,104003973,104003973,104003973,104003973,104003973,100870191,136118666,136118666,143887914,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,76730448,123213798,119726616,149929565,167105505],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,3924280,2859668,2859668,2689053,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5220148,3178814,3276453,2572214,2286179]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423393,83182166,118450550,118450550,132393890,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,73061282,123213798,119726616,149217898,167105505],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3312182,3312182,2941465,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5491700,3178814,3276453,2584066,2286179]⟩,
⟨48940,94191242027,14610160894,0,0,0,0,[87740788,87740788,87740788,87740788,87740788,87740788,87740788,70062265,99767946,99767946,123868323,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,70339718,123213798,119726616,148690026,167105505],[4536601,4536601,4536601,4536601,4536601,4536601,4536601,5730440,3970876,3970876,3160488,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5708353,3178814,3276453,2592856,2286179]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,127117622,127117622,136348997,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,74323846,123213798,119726616,149462783,167105505],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3069509,3069509,2854610,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5391192,3178814,3276453,2579987,2286179]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806,111618806,111618806,111618806,111618806,111618806,111618806,86830657,123645964,123645964,134764751,99390832,186693589,186693589,186693589,186693589,99390832,99390832,99390832,99390832,73818117,124833745,122945375,149364693,167105505],[3527535,3527535,3527535,3527535,3527535,3527535,3527535,4583799,3166714,3166714,2889400,3986818,2034259,2034259,2034259,2034259,3986818,3986818,3986818,3986818,5431451,3133456,3186330,2581621,2286179]⟩,
⟨65075,99464435597,27292048504,0,0,0,0,[120530697,120530697,120530697,120530697,120530697,120530697,120530697,93089053,132557855,132557855,138831578,105087507,216340661,216340661,202924354,216340661,105087507,105087507,105087507,105087507,75116345,130524274,128119629,149616495,167105505],[3253939,3253939,3253939,3253939,3253939,3253939,3253939,4266467,2937865,2937865,2800091,3754632,1727736,1727736,1838221,1727736,3754632,3754632,3754632,3754632,5331804,2982523,3041454,2577428,2286179]⟩]
private theorem success : checkAll pk2_28_20_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_20_20_0 lg mn ≤ 108479218363822918 := by decide +kernel
theorem cert : Cert pk2_28_20_20_0 ![5000000000000,1490000000000,0,0] 108479218363822918 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_20_20_0 108479218363822918 ≤ 111070301270940134 := by decide +kernel
end pk2_28_20_20_0_v

namespace pk2_28_20_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190817200553,0,0,486936535],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112552665264,19877078938,0,192358046],
![0,0,0,0],
![0,0,0,0],
![1606546206032,21277177035,1150366101,369851662],
![3132545620,76585371980,3607354367,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,1468485,0,0],
![0,0,0,0],
![0,0,0,0],
![1978491067401,387108341474,0,438457946],
![4480587730519,0,76661512810,1104532218],
![42336613645762,0,0,0],
![0,894319424880,27221708981,0],
![21289386411200,0,27869432652,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127951975060,99509979961,27305458018,481588722]
  | some i => match i.val with
    | 1 => ![440665661627,115282640511,20185051458,406538938]
    | 3 => ![415912303649,115282640511,20185051458,432358934]
    | 4 => ![415912303649,115282640511,20185051458,432358786]
    | 5 => ![973291537290,91557708941,20155030989,673261499]
    | 7 => ![1171740042784,91557708941,20155030989,673261499]
    | 9 => ![918162131501,91557708941,20155030989,673261499]
    | 10 => ![1065310007171,93661911323,20181660440,673261499]
    | 12 => ![849986933057,93104669910,21526955310,648346902]
    | 13 => ![1231643495008,91557708941,20155030989,673261499]
    | 15 => ![995932984099,92075455206,20155030989,673261499]
    | 16 => ![821097361394,94234413188,20155030989,673261499]
    | 17 => ![1077041098518,93930174174,20155030989,673261499]
    | 18 => ![1044552858139,93187253117,22885434899,596836735]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2863447,100334165,3946940,[67478977,67478977,67478977,67478977,67478977,67478977,67478977,55833362,79506135,79506135,114622104,86762330,168250965,168250965,168250965,168250965,86762330,86762330,86762330,86762330,67388104,123213798,119726616,154422962,174072210],[5962657,5962657,5962657,5962657,5962657,5962657,5962657,7244217,5028140,5028140,3423109,4587863,2267103,2267103,2267103,2267103,4587863,4587863,4587863,4587863,5970905,3178814,3276453,2497384,2186703]⟩,
⟨66736,115230000848,20174895541,128310011,3036123,94698049,4185199,[64833846,64833846,64833846,64833846,64833846,64833846,64833847,53975813,76861004,76861004,113415033,85852779,168250965,168250965,168250965,168250965,85852779,85848646,85848646,85848646,67002779,123213798,119726616,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,3465079,4641959,2267103,2267103,2267103,2267103,4641959,4642205,4642205,4642205,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,115230000848,20174895541,128310011,3036123,94698049,4185199,[64833847,64833847,64833847,64833847,64833847,64833847,64833847,53975813,76861004,76861004,113415033,85852779,168250965,168250965,168250965,168250965,85852779,85848646,85848646,85848646,67002779,123213798,119726616,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,3465079,4641959,2267103,2267103,2267103,2267103,4641959,4642205,4642205,4642205,6005881,3178814,3276453,2498629,2186703]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,116031130,116031130,131289819,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,72708836,123213798,119726616,155454965,174072210],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3379925,3379925,2965711,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5519757,3178814,3276453,2480198,2186703]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003973,104003973,104003973,104003973,104003973,104003973,104003973,96374955,136118666,136118666,140966821,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,75797966,123213798,119726616,156054129,174072210],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4114310,2859668,2859668,2753201,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5284653,3178814,3276453,2470220,2186703]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112947,98112947,98112946,98112947,98112947,98112947,98112947,77346136,110140104,110140104,128601524,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,71850668,123213799,119726616,155288516,174072210],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,3027961,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5588072,3178814,3276453,2482970,2186703]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,135776939,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,74141231,123213798,119726616,155732791,174072210],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,2867172,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5405729,3178814,3276453,2475571,2186703]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,125277070,94506413,177518802,177518802,177518802,177518802,94506413,94506413,94506413,94506413,70789423,124751649,121344115,155082678,174072210],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,3121044,4194878,2145074,2145074,2145074,2145074,4194878,4194878,4194878,4194878,5672554,3135755,3231164,2486398,2186703]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,100870191,136118666,136118666,143887914,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,76730448,123213799,119726616,156234992,174072210],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,3924280,2859668,2859668,2689053,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5220148,3178814,3276453,2467208,2186703]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423393,83182166,118450550,118450550,132393890,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,73061282,123213798,119726616,155523325,174072210],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3312182,3312182,2941465,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5491700,3178814,3276453,2479060,2186703]⟩,
⟨48940,94191242027,14610160894,0,0,0,0,[87740788,87740788,87740788,87740788,87740788,87740788,87740788,70062265,99767946,99767946,123868323,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,70339718,123213798,119726616,154995454,174072210],[4536601,4536601,4536601,4536601,4536601,4536601,4536601,5730440,3970876,3970876,3160488,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5708353,3178814,3276453,2487850,2186703]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,127117622,127117622,136348997,89576311,168250965,168250965,168250965,168250965,89576311,89572456,89572456,89572456,74323846,123213799,119726616,155768210,174072210],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3069509,3069509,2854610,4443891,2267103,2267103,2267103,2267103,4443891,4444086,4444086,4444086,5391192,3178814,3276453,2474982,2186703]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806,111618806,111618806,111618806,111618806,111618806,111618806,86830657,123645964,123645964,134764751,99390832,186693589,186693589,186693589,186693589,99390832,99390832,99390832,99390832,73818117,124833745,122945375,155670120,174072210],[3527535,3527535,3527535,3527535,3527535,3527535,3527535,4583799,3166714,3166714,2889400,3986818,2034259,2034259,2034259,2034259,3986818,3986818,3986818,3986818,5431451,3133456,3186330,2476615,2186703]⟩,
⟨65075,99464435597,27292048504,0,0,0,0,[120530697,120530697,120530697,120530697,120530697,120530697,120530697,93089053,132557855,132557855,138831578,105087507,216340661,216340661,216340661,216340661,105087507,105087507,105087507,105087507,75116345,130524274,128119629,155921922,174072210],[3253939,3253939,3253939,3253939,3253939,3253939,3253939,4266467,2937865,2937865,2800091,3754632,1727736,1727736,1727736,1727736,3754632,3754632,3754632,3754632,5331804,2982523,3041454,2472422,2186703]⟩]
private theorem success : checkAll pk2_28_20_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_20_4_0 lg mn ≤ 110542114104245772 := by decide +kernel
theorem cert : Cert pk2_28_20_4_0 ![5000000000000,1490000000000,0,0] 110542114104245772 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_20_4_0 110542114104245772 ≤ 113111242567866705 := by decide +kernel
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
![722485820255,20763082131,2951131278,671858885],
![1362629356,51766287562,4317329647,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2220179208898,275474122659,0,1687540813],
![4094530840596,125242733065,68077565035,0],
![0,0,0,166534336],
![42889165728390,700530165261,35022215402,0],
![21291156327466,201585061260,26427687454,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2077681605371,134006776874,20821210076,418899856]
  | some i => match i.val with
    | 1 => ![440665989387,117557947461,19869477084,406539280]
    | 3 => ![440665989387,117557947461,19869477084,406539280]
    | 4 => ![440665989387,117557947461,19869477084,406539280]
    | 5 => ![1874323920174,115309903521,20016804895,456138529]
    | 7 => ![1890443861896,115309903521,20016804895,451624614]
    | 9 => ![1726910828407,115309903521,21035897732,497422904]
    | 10 => ![2051107051763,116232945096,20525335656,430136667]
    | 12 => ![1943399015173,117146443177,23677058419,438765726]
    | 13 => ![2458518292252,115309903521,20016804895,451624614]
    | 15 => ![1968840368284,115309903521,20016804895,451624614]
    | 16 => ![2280629117442,120123434504,22821778015,370335707]
    | 17 => ![2125075293904,117304959858,21265519026,398863232]
    | 18 => ![2449103305209,123458822223,28583005125,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463910,112196064,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463910,112196064,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463910,112196064,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,115257251594,11802480993,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126628991,98102844,175499734,175499734,175499734,175499734,98102844,98102844,98102844,98102844,74983205,115463910,112405108,156398788,174072210],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3083191,4041266,2169461,2169461,2169461,2169461,4041266,4041266,4041266,4041266,5341014,3395806,3500195,2464480,2186703]⟩,
⟨49888,115257251594,9727195571,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127415056,98102844,176589170,176589170,176589170,176589170,98102844,98102844,98102844,98102844,75234135,115463910,112405108,156447458,174072210],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3061181,4041266,2156302,2156302,2156302,2156302,4041266,4041266,4041266,4041266,5323656,3395806,3500195,2463670,2186703]⟩,
⟨53272,115257251594,12874577904,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,119440646,98102844,165537144,165537144,165537144,165537144,98102845,98102845,98102845,98102845,72688514,115463910,113606328,155953712,174072210],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3284460,4041266,2312297,2312297,2312297,2312297,4041266,4041266,4041266,4041266,5521374,3395806,3458428,2471892,2186703]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,135249522,99931267,187447242,187447242,187447242,187447242,99931267,99931267,99931267,99931267,77735084,116295914,113004520,156932539,174072210],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2878755,3963972,2025156,2025156,2025156,2025156,3963972,3963972,3963972,3963972,5150653,3372511,3479353,2455592,2186703]⟩,
⟨51784,117092965087,9759480826,0,0,0,0,[131340365,131340365,131340365,131340365,131340365,131340365,131340365,131340365,131340365,131340365,129997308,111264494,180168006,180168006,180168006,180168006,111264494,111264494,111264494,111264494,76058452,117289634,116719894,156607342,174072210],[2964601,2964601,2964601,2964601,2964601,2964601,2964601,2964601,2964601,2964601,2994095,3539855,2113076,2113076,2113076,2113076,3539855,3539855,3539855,3539855,5266634,3344687,3360640,2461007,2186703]⟩,
⟨46746,115257251594,7683129082,0,0,0,0,[134315296,134315296,134315296,134315296,134315296,134315296,134315296,134315296,134315296,134315296,155116238,98102844,184274262,184274262,184274262,184274262,98102844,98102844,98102844,98102844,84077013,115463910,112405108,158162612,174072210],[2899271,2899271,2899271,2899271,2899271,2899271,2899271,2899271,2899271,2899271,2485839,4041266,2063480,2063480,2063480,2063480,4041266,4041266,4041266,4041266,4747574,3395806,3500195,2435107,2186703]⟩,
⟨49416,115257251594,9566948544,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,131237933,98102844,181887434,181887434,181887434,181887434,98102844,98102844,98102844,98102844,76454489,115463910,112405108,156684156,174072210],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2966850,4041266,2092309,2092309,2092309,2092309,4041266,4041266,4041266,4041266,5239238,3395806,3500195,2459728,2186703]⟩,
⟨48940,120068617220,9227381767,0,0,0,0,[154131344,154131344,154131344,154131344,154131344,154131344,154131344,154131344,154131344,154131344,146441770,108189317,202958985,202924354,202958985,202958985,108189317,108189317,108189317,108189317,81307916,119082004,115711758,157625521,174072210],[2502241,2502241,2502241,2502241,2502241,2502241,2502241,2502241,2502241,2502241,2632969,3646780,1837936,1838221,1837936,1837936,3646780,3646780,3646780,3646780,4912269,3294502,3388867,2444051,2186703]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618593,143618592,138856464,102592601,192446234,192446234,192446234,192446234,102592601,102592601,102592601,102592601,78886505,117193791,113876986,157155867,174072210],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2799545,3851467,1964778,1964778,1964778,1964778,3851467,3851467,3851467,3851467,5071003,3347371,3449017,2451872,2186703]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,154657125,128903846,202924354,214344946,214344946,214344946,128903846,128903846,128903846,128903846,83930453,123564836,122502606,158134185,174072210],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2493485,3019496,1838221,1744171,1744171,1744171,3019496,3019496,3019496,3019496,4756291,3168985,3198727,2435580,2186703]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,136545386,100887403,189243227,189243227,189243227,189243227,100887403,100887403,100887403,100887403,78148754,116618494,113317970,157012774,174072210],[2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2850297,3923552,2003464,2003464,2003464,2003464,3923552,3923552,3923552,3923552,5122037,3363479,3468454,2454255,2186703]⟩]
private theorem success : checkAll pk2_28_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_0_0 lg mn ≤ 118308923986415185 := by decide +kernel
theorem cert : Cert pk2_28_24_0_0 ![5000000000000,1490000000000,0,0] 118308923986415185 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_0_0 118308923986415185 ≤ 120883275721954437 := by decide +kernel
end pk2_28_24_0_0_v

namespace pk2_28_24_24_0_v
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
![148180555612,48223887075,0,764637089],
![0,0,5072787899,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,417956495981,0,366504924],
![3492077870855,0,60293648665,1753233861],
![0,0,0,0],
![41663864952020,723434787020,39355297222,0],
![20482783813185,187490058797,25804160530,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2077681621355,134006776874,20821210076,422803784]
  | some i => match i.val with
    | 1 => ![440666000435,116680954273,19869477084,406539280]
    | 3 => ![440666000435,116680954273,19869477084,406539280]
    | 4 => ![440666000435,116680954273,19869477084,406539280]
    | 5 => ![1874323936159,116202602097,20463972177,456138529]
    | 7 => ![1890443877881,116202602097,20463972177,451623830]
    | 9 => ![1726910839454,116202602097,21035897758,497423647]
    | 10 => ![2051107067747,116232945096,20525335682,436229438]
    | 12 => ![1908487321261,118604390994,24099272534,446570761]
    | 13 => ![2457983736921,116202602097,20463972177,439327475]
    | 15 => ![1968840384269,116202602097,20463972177,439327475]
    | 16 => ![2292536885169,120359177067,22940934226,368352206]
    | 17 => ![2125075309888,117304959858,21265519052,398863240]
    | 18 => ![2449103316256,123458822223,26796632888,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,103358206,100432974,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,103358207,100432974,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,103358207,100432974,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,116149548592,11604538870,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,98623971,91816082,136686555,136686555,136686555,136686555,91816082,91816083,91816083,91816083,70925659,103936882,101169100,150093361,167105505],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,4019236,4330763,2847197,2847197,2847197,2847197,4330763,4330763,4330763,4330763,5661709,3794640,3911644,2569486,2286179]⟩,
⟨49888,116149548592,9533881088,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,99410035,91816082,137775991,137775991,137775991,137775991,91816082,91816083,91816083,91816083,71176589,103936882,101169100,150142031,167105505],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3986006,4330763,2823272,2823272,2823272,2823272,4330763,4330763,4330763,4330763,5641733,3794640,3911644,2568676,2286179]⟩,
⟨53272,116149548592,12686470180,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,91435625,91816082,126723965,126723965,126723965,126723965,91816083,91816083,91816083,91816083,68630968,103936882,101843238,149648285,167105505],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,4349980,4330763,3080531,3080531,3080531,3080531,4330763,4330763,4330763,4330763,5858091,3794640,3883146,2576898,2286179]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619601,138619601,138619601,138619601,138619601,138619600,107244501,92036715,148634063,148634063,148634063,148634063,92036715,92036715,92036715,92036715,73677538,103994858,101241430,150627112,167105505],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,3679632,4319619,2593788,2593788,2593788,2593788,4319619,4319619,4319619,4319619,5442642,3792624,3908586,2560598,2286179]⟩,
⟨51784,118550257049,9434327945,0,0,0,0,[128980942,128980942,128980942,128980942,128980942,128980942,128980942,128980942,128980942,128980942,100289883,101940098,138995404,138995404,138995404,138995404,101940098,101940098,101940098,101940098,71457458,108525960,105454471,150196508,167105505],[3017337,3017337,3017337,3017337,3017337,3017337,3017337,3017337,3017337,3017337,3948812,3879051,2796494,2796494,2796494,2796494,3879051,3879051,3879051,3879051,5619374,3635075,3741872,2567768,2286179]⟩,
⟨46746,116149548592,7490758560,0,0,0,0,[138205169,138205169,138205169,138205169,138205169,138205169,138205169,138205169,138205169,138205169,127085146,91816082,172465344,172465344,172465344,172465344,91816082,91816083,91816082,91816083,80011144,103936882,101169100,151855571,167105505],[2813848,2813848,2813848,2813848,2813848,2813848,2813848,2813848,2813848,2813848,3070418,4330763,2206111,2206111,2206111,2206111,4330763,4330763,4330763,4330763,4993206,3794640,3911644,2540140,2286179]⟩,
⟨49416,116149548592,9374748573,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,103232912,91816082,143074255,143074255,143074255,143074255,91816082,91816082,91816082,91816082,72396943,103936882,101169100,150378729,167105505],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,3824399,4330763,2706921,2706921,2706921,2706921,4330763,4330763,4330763,4330763,5544585,3794640,3911644,2564734,2286179]⟩,
⟨48940,120304253734,9178366776,0,0,0,0,[154936095,154936095,154936095,154936095,154936095,154936095,154936095,154936095,154936095,154936095,119017404,100723194,164950557,164950557,164950557,164950557,100723194,100723194,100723194,100723194,77435728,107120842,104089120,151356046,167105505],[2488839,2488839,2488839,2488839,2488839,2488839,2488839,2488839,2488839,2488839,3296311,3930494,2322066,2322066,2322066,2322066,3930494,3930494,3930494,3930494,5171361,3683932,3789346,2548458,2286179]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,110851443,94698049,153633055,153633055,153633055,153633055,94698049,94698049,94698049,94698049,74828959,105088087,102113896,150850440,167105505],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,3554217,4185199,2510539,2510539,2510539,2510539,4185199,4185199,4185199,4185199,5351684,3754612,3871704,2556878,2286179]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,126652104,114586374,175531767,175531767,175531767,175531767,114586374,114586374,114586374,114586374,79872907,111797983,108633889,151828758,167105505],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,3082543,3424351,2169074,2169074,2169074,2169074,3424351,3424351,3424351,3424351,5002769,3521305,3631322,2540586,2286179]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,108540365,92992851,150430048,150430048,150430048,150430048,92992851,92992851,92992851,92992851,74091208,104512790,101554880,150707347,167105505],[2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,3634574,4271326,2563879,2563879,2563879,2563879,4271326,4271326,4271326,4271326,5409711,3774615,3895336,2559261,2286179]⟩]
private theorem success : checkAll pk2_28_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_24_0 lg mn ≤ 113749464724038046 := by decide +kernel
theorem cert : Cert pk2_28_24_24_0 ![5000000000000,1490000000000,0,0] 113749464724038046 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_24_0 113749464724038046 ≤ 116342004238826562 := by decide +kernel
end pk2_28_24_24_0_v

namespace pk2_28_24_8_0_v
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
![148180555612,44538507807,0,177252895],
![0,3685379269,5072787899,587384194],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,417956495981,61840236325,2054387696],
![3492077870855,0,0,0],
![43752279099431,0,0,0],
![0,707596007621,43006719764,0],
![21292518956821,200692362685,26876184828,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2077681605371,134006776874,20821210076,422803784]
  | some i => match i.val with
    | 1 => ![440665989387,116693484335,19869477084,406635238]
    | 3 => ![440665989387,116693484335,19869477084,406635238]
    | 4 => ![440665989387,116693484335,19869477084,406635238]
    | 5 => ![1874323920174,116202602097,20463972152,456138529]
    | 7 => ![1890443861896,116202602097,20463972152,451623830]
    | 9 => ![1726910828407,116202602097,21265187435,497422904]
    | 10 => ![2051107051763,116232945096,20525335657,436229438]
    | 12 => ![1895246723515,119157332576,23834738606,450278793]
    | 13 => ![2457983720937,116202602097,20463972152,439327475]
    | 15 => ![1968840368284,116202602097,20463972152,439327475]
    | 16 => ![2292536874121,120359177067,22940934688,368352206]
    | 17 => ![2125075293904,117304959858,21265519027,398862642]
    | 18 => ![2449103305209,123458822223,28032557321,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,103358206,102255960,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3865698,2498629,2186703]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772199,80772199,80772198,80772199,80772198,80772199,80772199,80772199,80772199,80772199,65505645,79329713,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,103358206,102255960,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3865698,2498629,2186703]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,103358207,102255960,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3865698,2498629,2186703]⟩,
⟨53888,116149548592,11604538870,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,98623971,91816082,136686555,136686555,136686555,136686555,91816082,91816082,91816083,91816082,70925659,103936882,102992086,156398788,174072210],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,4019236,4330763,2847197,2847197,2847197,2847197,4330763,4330763,4330763,4330763,5661709,3794640,3834580,2464480,2186703]⟩,
⟨49888,116149548592,9533881088,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,99410035,91816082,137775991,137775991,137775991,137775991,91816082,91816082,91816082,91816082,71176589,103936882,102992086,156447458,174072210],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3986006,4330763,2823272,2823272,2823272,2823272,4330763,4330763,4330763,4330763,5641733,3794640,3834580,2463670,2186703]⟩,
⟨53272,116149548592,12686470180,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,91435625,91816082,126723965,126723965,126723965,126723965,91816083,91816083,91816083,91816083,68630968,103936882,103936882,155953712,174072210],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,4349980,4330763,3080531,3080531,3080531,3080531,4330763,4330763,4330763,4330763,5858091,3794640,3794640,2471892,2186703]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619601,138619601,138619600,138619600,138619600,138619600,138619601,138619601,138619601,138619601,107244501,92036715,148634063,148634063,148634063,148634063,92036715,92036715,92036715,92036715,73677538,103994858,103064416,156932539,174072210],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,3679632,4319619,2593788,2593788,2593788,2593788,4319619,4319619,4319619,4319619,5442642,3792624,3831522,2455592,2186703]⟩,
⟨51784,119102949890,9311010399,0,0,0,0,[128086106,128086106,128086106,128086106,128086106,128086106,128086106,128086106,128086106,128086106,99644229,103936882,138100568,138100568,138100568,138100568,103936882,103936882,103936882,103936882,71251350,109582461,106965650,156461959,174072210],[3042392,3042392,3042392,3042392,3042392,3042392,3042392,3042392,3042392,3042392,3976106,3794640,2816145,2816145,2816145,2816145,3794640,3794640,3794640,3794640,5635782,3598340,3689328,2463428,2186703]⟩,
⟨46746,116149548592,7490758560,0,0,0,0,[138205169,138205169,138205169,138205169,138205169,138205169,138205169,138205169,138205169,138205169,127085146,91816082,172465344,172465344,172465344,172465344,91816082,91816082,91816082,91816082,80011144,103936882,102992086,158160998,174072210],[2813848,2813848,2813848,2813848,2813848,2813848,2813848,2813848,2813848,2813848,3070418,4330763,2206111,2206111,2206111,2206111,4330763,4330763,4330763,4330763,4993206,3794640,3834580,2435134,2186703]⟩,
⟨49416,116149548592,9374748573,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,103232912,91816082,143074255,143074255,143074255,143074255,91816082,91816082,91816083,91816083,72396943,103936882,102992086,156684156,174072210],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,3824399,4330763,2706921,2706921,2706921,2706921,4330763,4330763,4330763,4330763,5544585,3794640,3834580,2459728,2186703]⟩,
⟨48940,120304253734,9178366776,0,0,0,0,[154936095,154936095,154936095,154936095,154936095,154936095,154936095,154936095,154936095,154936095,119017404,100723194,164950557,164950557,164950557,164950557,100723194,100723194,100723194,100723194,77435728,108996925,105912106,157661473,174072210],[2488839,2488839,2488839,2488839,2488839,2488839,2488839,2488839,2488839,2488839,3296311,3930494,2322066,2322066,2322066,2322066,3930494,3930494,3930494,3930494,5171361,3618699,3725960,2443453,2186703]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618593,143618592,110851443,94698049,153633055,153633055,153633055,153633055,94698049,94698049,94698049,94698049,74828959,106043148,103936882,157155867,174072210],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,3554217,4185199,2510539,2510539,2510539,2510539,4185199,4185199,4185199,4185199,5351684,3721404,3794640,2451872,2186703]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,126652104,114586374,175531767,175531767,175531767,175531767,114586374,114586374,114586374,114586374,79872907,115173299,111913677,158134185,174072210],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,3082543,3424351,2169074,2169074,2169074,2169074,3424351,3424351,3424351,3424351,5002769,3403943,3517282,2435580,2186703]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,108540365,92992851,150430048,150430048,150430048,150430048,92992851,92992851,92992851,92992851,74091208,106388872,103377866,157012774,174072210],[2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,3634574,4271326,2563879,2563879,2563879,2563879,4271326,4271326,4271326,4271326,5409711,3709383,3818271,2454255,2186703]⟩]
private theorem success : checkAll pk2_28_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_8_0 lg mn ≤ 115899612823470530 := by decide +kernel
theorem cert : Cert pk2_28_24_8_0 ![5000000000000,1490000000000,0,0] 115899612823470530 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_8_0 115899612823470530 ≤ 118469836269756555 := by decide +kernel
end pk2_28_24_8_0_v

namespace pk2_28_28_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190817200553,0,0,486936535],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,192358046],
![112552665264,19877078938,0,0],
![0,0,0,480958738],
![0,0,0,0],
![536539252914,52867855183,1507201614,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2621342426515,301396607671,0,1779033130],
![3492077870854,116683734423,66516311221,0],
![43752279099431,0,0,9842801],
![0,908288370303,40617429420,0],
![21292518956819,0,27869432654,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127951975061,95433686511,28071665313,481591939]
  | some i => match i.val with
    | 1 => ![440665661628,115282640511,20185051458,406538938]
    | 3 => ![415912303650,115282640511,20185051458,432358934]
    | 4 => ![415912303650,115282640511,20185051458,432358934]
    | 5 => ![973291537291,91557708941,20155030991,755694715]
    | 7 => ![1171740042785,91557708941,20155030991,755694715]
    | 9 => ![918162131502,91557708941,20155030991,755694715]
    | 10 => ![1065310007172,93661911323,20181660440,755694715]
    | 12 => ![849986933058,93104669910,21526955282,708002093]
    | 13 => ![1231643495009,91557708941,20155030991,755694715]
    | 15 => ![995932984100,92075455206,20155030991,755694715]
    | 16 => ![821097361395,95455221127,20155030991,755694715]
    | 17 => ![1077041098519,93930174174,20155030991,755694715]
    | 18 => ![1044552858140,93187253117,22885434871,660787957]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2863447,100334165,3946940,[67478977,67478977,67478977,67478977,67478977,67478977,67478977,55833362,79506135,79506135,62445033,75623200,136839670,136839670,136839670,136839670,75623200,75623200,75623200,75623200,60738826,103705392,103936882,154422962,174072210],[5962657,5962657,5962657,5962657,5962657,5962657,5962657,7244217,5028140,5028140,6456640,5296742,2843834,2843834,2843834,2843834,5296742,5296742,5296742,5296742,6644697,3804426,3794640,2497384,2186703]⟩,
⟨66736,115230000848,20174895541,128310011,3036123,94698049,4185199,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358206,103936882,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,115230000848,20174895541,128310011,3036123,94698049,4185199,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353501,103358206,103936882,154348225,174072210],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3794640,2498629,2186703]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,116031130,116031130,79112747,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66059558,103936882,103936882,155454965,174072210],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3379925,3379925,5055353,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6091497,3794640,3794640,2480198,2186703]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003973,104003972,104003972,104003972,104003972,104003972,104003972,96374955,136118666,136118666,88789750,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,69148688,103936882,103936882,156054129,174072210],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4114310,2859668,2859668,4483620,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5811098,3794640,3794640,2470220,2186703]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112947,98112946,98112947,98112947,98112947,98112947,98112947,77346136,110140104,110140104,76424453,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,65201390,103936882,103936882,155288516,174072210],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,5241316,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6173660,3794640,3794640,2482970,2186703]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,83599867,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,67491953,106964169,103936882,155732791,174072210],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,4775953,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5961479,3689379,3794640,2475571,2186703]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,73099999,82819159,155565717,155565717,155565717,155565717,82819159,82819159,82819159,82819159,64140145,106770044,105554381,155082678,174072210],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,5488618,4822387,2478354,2478354,2478354,2478354,4822387,4822387,4822387,4822387,6282612,3696129,3738398,2486398,2186703]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,100870191,136118666,136118666,91710842,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,70081170,103936882,103936882,156234992,174072210],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,3924280,2859668,2859668,4336079,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5728935,3794640,3794640,2467208,2186703]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423393,83182166,118450550,118450550,80216818,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66412004,104926135,103936882,155523325,174072210],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3312182,3312182,4978979,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6059505,3760243,3794640,2479060,2186703]⟩,
⟨48940,94191242027,14610160894,0,0,0,0,[87740788,87740788,87740788,87740788,87740788,87740788,87740788,70062265,99767946,99767946,71691251,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,63690440,106364851,103936882,154995454,174072210],[4536601,4536601,4536601,4536601,4536601,4536601,4536601,5730440,3970876,3970876,5600763,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6328781,3710218,3794640,2487850,2186703]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,127117622,127117622,84171926,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,67674568,106964169,103936882,155768210,174072210],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3069509,3069509,4741929,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5944903,3689379,3794640,2474982,2186703]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806,111618806,111618806,111618806,111618806,111618806,111618806,86830657,123645964,123645964,82587679,87703578,164740504,164740504,164740504,164740504,87703578,87703578,87703578,87703578,67168839,107050439,107155641,155670120,174072210],[3527535,3527535,3527535,3527535,3527535,3527535,3527535,4583799,3166714,3166714,4836154,4538481,2325564,2325564,2325564,2325564,4538481,4538481,4538481,4538481,5990808,3686380,3682722,2476615,2186703]⟩,
⟨65075,95389975859,28057911122,0,0,0,0,[120530697,120530697,120530697,120530697,120530697,120530697,120530697,93089053,132557855,132557855,86654507,104941751,189891391,189891391,189891391,189891391,104941751,104941751,104941751,104941751,68467067,110668682,113233034,155921922,174072210],[3253939,3253939,3253939,3253939,3253939,3253939,3253939,4266467,2937865,2937865,4594276,3759700,1995635,1995635,1995635,1995635,3759700,3759700,3759700,3759700,5872969,3560571,3471407,2472422,2186703]⟩]
private theorem success : checkAll pk2_28_28_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_12_0 lg mn ≤ 106713769997165871 := by decide +kernel
theorem cert : Cert pk2_28_28_12_0 ![5000000000000,1490000000000,0,0] 106713769997165871 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_12_0 106713769997165871 ≤ 109284327241026103 := by decide +kernel
end pk2_28_28_12_0_v

namespace pk2_28_28_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487537450308,0,0,378990863],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68152277],
![0,284197876,0,0],
![0,0,0,0],
![0,0,0,0],
![399708851211,57306750693,5631132587,91570863],
![0,0,0,543700330],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2574005243724,418489774625,60734313792,427730671],
![3492077870855,0,0,1662018618],
![0,0,0,0],
![41663864952020,908281801652,61435337955,0],
![20482783813184,2636475511,3754140238,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1614747372018,130362562830,21506200843,438947971]
  | some i => match i.val with
    | 1 => ![440665677613,121107578497,18870467269,406539159]
    | 3 => ![415912314698,121107578497,18870467269,431080132]
    | 4 => ![415912314698,121107578497,18870467269,431080132]
    | 5 => ![1429990715115,106308830613,18840446828,554318255]
    | 7 => ![1449444275359,106308830613,18840446828,554318255]
    | 9 => ![1330449495362,106406564157,18840446828,554318255]
    | 10 => ![1564997131494,106308830613,18840446828,554318255]
    | 12 => ![1379958946948,107231889256,21754848788,519111121]
    | 13 => ![1851309421250,106308830613,18840446828,554318255]
    | 15 => ![1486145543950,106308830613,18840446828,554318255]
    | 16 => ![1652244535820,108629388460,19890763010,505942972]
    | 17 => ![1605330437909,107051226947,19325993850,529807948]
    | 18 => ![1737176415225,109937575131,25003234599,406593073]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,64753350,78418656,107964386,107964386,107964386,107964386,78418656,78418656,78418656,78418656,60738826,103358207,100432974,148117535,167105505],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,6219658,5103367,3654601,3654601,3654601,3654601,5103367,5103367,5103367,5103367,6644697,3819102,3942763,2602390,2286179]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,103358206,100432974,148042798,167105505],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,103358206,100432974,148042798,167105505],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,103936882,116263772,116263772,89222161,87986220,148761661,148761661,148761661,148761661,87986220,87986220,87986220,87986220,68549854,103358207,100432974,149632553,167105505],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3794640,3373411,3373411,4461779,4524205,2591663,2591663,2591663,2591663,4524205,4524205,4524205,4524205,5865454,3819102,3942763,2577160,2286179]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422,117845422,117845422,117845422,117845422,117845422,117845422,103936882,117845422,117845422,90170781,87986220,150343311,150343311,150343311,150343311,87986220,87986220,87986220,87986220,68852676,103358206,100432974,149691288,167105505],[3329125,3329125,3329125,3329125,3329125,3329125,3329125,3794640,3329125,3329125,4413866,4524205,2565324,2565324,2565324,2565324,4524205,4524205,4524205,4524205,5837967,3819102,3942763,2576182,2286179]⟩,
⟨53272,106357917379,14750672421,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,84368205,87986220,140668575,140668575,140668575,140668575,87986220,87986220,87986220,87986220,67000355,103358207,100432974,149332014,167105505],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,4730256,4524205,2759750,2759750,2759750,2759750,4524205,4524205,4524205,4524205,6006101,3819102,3942763,2582165,2286179]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,103936882,127240336,127240336,95805530,87986220,159738225,159738225,159738225,159738225,87986220,87986220,87986220,87986220,70651422,103358207,100432974,150040170,167105505],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3794640,3066073,3066073,4138381,4524205,2408868,2408868,2408868,2408868,4524205,4524205,4524205,4524205,5683540,3819102,3942763,2570372,2286179]⟩,
⟨51784,107182871207,11970633882,0,0,0,0,[112196002,112196002,112196002,112196002,112196002,112196002,112196002,103553878,112196002,112196002,86782452,94698049,144693891,144693891,144693891,144693891,94698049,94698049,94698049,94698049,67771040,105713113,103868634,149481495,167105505],[3507466,3507466,3507466,3507466,3507466,3507466,3507466,3810831,3507466,3507466,4586666,4185199,2671353,2671353,2671353,2671353,4185199,4185199,4185199,4185199,5936147,3732879,3797525,2579676,2286179]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240337,127240337,127240337,127240337,127240337,127240337,127240337,103936882,127240336,127240336,109767061,87986220,165271414,165271414,165271414,165271414,87986220,87986220,87986220,87986221,75108275,103358207,100432974,150904616,167105505],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3794640,3066073,3066073,3591921,4524205,2316722,2316722,2316722,2316722,4524205,4524205,4524205,4524205,5332362,3819102,3942763,2555976,2286179]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,103936882,120829392,120829392,91960464,87986220,153327281,153327281,153327281,153327281,87986220,87986220,87986220,87986220,69423985,103358206,100432974,149802098,167105505],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3794640,3245576,3245576,4323471,4524205,2515631,2515631,2515631,2515631,4524205,4524205,4524205,4524205,5786110,3819102,3942763,2574337,2286179]⟩,
⟨48940,108579741748,11617194436,0,0,0,0,[134333876,134333876,134333876,134333876,134333876,134333876,134333876,123986537,134333876,134333876,100059992,91762637,166831765,166831765,166831765,166831765,91762637,91762637,91762637,91762637,72009548,104632289,101670998,150303591,167105505],[2898863,2898863,2898863,2898863,2898863,2898863,2898863,3157178,2898863,2898863,3958530,4333463,2290737,2290737,2290737,2290737,4333463,4333463,4333463,4333463,5575424,3770460,3890427,2565985,2286179]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519585,130519585,130519585,130519585,130519585,130519585,113693081,130519585,130519585,97772310,89732007,163017473,163017473,163017473,163017473,89732007,89732007,89732007,89732007,71279265,103947198,101005296,150161946,167105505],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3455411,2982626,2982626,4055239,4436027,2354258,2354258,2354258,2354258,4436027,4436027,4436027,4436027,5633559,3794281,3918568,2568344,2286179]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,104201542,104301572,173737043,173737043,173737043,173737043,104301572,104301572,104301572,104301572,73331629,110834353,107697532,150560020,167105505],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,3785437,3781959,2190751,2190751,2190751,2190751,3781959,3781959,3781959,3781959,5470178,3554811,3663880,2561715,2286179]⟩,
⟨65075,130303139495,21495400113,0,0,0,0,[131285217,131285217,131285217,131285217,131285217,131285217,131285217,121172708,131285217,131285217,98231511,97463269,163783106,163783106,163783106,163783106,97463269,97463269,97463269,97463269,71425853,106555560,103539837,150190378,167105505],[2965812,2965812,2965812,2965812,2965812,2965812,2965812,3235963,2965812,2965812,4035826,4068303,2341507,2341507,2341507,2341507,4068303,4068303,4068303,4068303,5621890,3703587,3811424,2567871,2286179]⟩]
private theorem success : checkAll pk2_28_28_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_24_0 lg mn ≤ 108982000375842275 := by decide +kernel
theorem cert : Cert pk2_28_28_24_0 ![5000000000000,1490000000000,0,0] 108982000375842275 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_24_0 108982000375842275 ≤ 111573360456166056 := by decide +kernel
end pk2_28_28_24_0_v

namespace pk2_28_28_28_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190817200553,0,0,486936535],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112552665264,19877078938,0,192358046],
![0,0,0,0],
![0,0,0,415479655],
![536539252914,52867855183,2207744130,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2621342426515,418086910744,0,543275055],
![3492077870854,0,63543660576,1390047556],
![41663864952020,0,0,0],
![0,908281801652,38394154642,0],
![20482783813182,2636475512,26795323552,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127951986108,95433686511,28071665313,481591705]
  | some i => match i.val with
    | 1 => ![440665677613,118386752627,19484508943,406538938]
    | 3 => ![415912314698,118386752627,19484508943,432358934]
    | 4 => ![415912314698,118386752627,19484508943,432358934]
    | 5 => ![973291553276,91557708941,19454488500,821171243]
    | 7 => ![1154947431580,91557708941,19454488500,821171243]
    | 9 => ![918162147486,91557708941,19454488500,821171243]
    | 10 => ![1065310023155,93661911323,20181660440,772735074]
    | 12 => ![849986944105,93104669910,21526958372,714750735]
    | 13 => ![1232481138539,91557708941,19454488500,821171243]
    | 15 => ![995933000084,92075455206,19454488500,821171243]
    | 16 => ![854335193522,92934617249,19454488500,821171243]
    | 17 => ![1077041114503,93930174174,19454488500,821171243]
    | 18 => ![1044552869187,93187253117,22419659664,677029141]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118332716585,19474668164,135946600,2863447,100334165,3946940,[67478977,67478977,67478977,67478977,67478977,67478977,67478977,55833362,79506135,79506135,62445033,75623200,136839670,136839670,136839670,136839670,75623200,75623200,75623200,75623200,60738826,103358206,100432974,148117535,167105505],[5962657,5962657,5962657,5962657,5962657,5962657,5962657,7244217,5028140,5028140,6456640,5296742,2843834,2843834,2843834,2843834,5296742,5296742,5296742,5296742,6644697,3819102,3942763,2602390,2286179]⟩,
⟨66736,118332716585,19474668164,128310011,3036123,94698049,4185199,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358206,100432974,148042798,167105505],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,118332716585,19474668164,128310011,3036123,94698049,4185199,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358206,100432974,148042798,167105505],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,116031130,116031130,79112747,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66059558,103358206,100432974,149149538,167105505],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3379925,3379925,5055353,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6091497,3819102,3942763,2585204,2286179]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,95114830,131387400,131387400,87970896,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,68887290,103358207,100432974,149698001,167105505],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4167580,2963568,2963568,4524979,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5834825,3819102,3942763,2576070,2286179]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112947,98112946,98112947,98112947,98112947,98112947,98112947,77346136,110140104,110140104,76424453,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,65201390,103358207,100432974,148983089,167105505],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,5241316,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6173660,3819102,3942763,2587976,2286179]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,83599867,80404006,151029146,151029146,151029146,151029146,80404006,80404006,80404006,80404006,67491953,104207997,101258714,149427364,167105505],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,4775953,4966030,2553902,2553902,2553902,2553902,4966030,4966030,4966030,4966030,5961479,3785213,3907856,2580577,2286179]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,73099999,85337962,160188558,160188558,160188558,160188558,85337962,85337962,85337962,85337962,64140145,105872608,102876214,148777251,167105505],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,5488618,4672578,2401368,2401368,2401368,2401368,4672578,4672578,4672578,4672578,6282612,3727333,3839478,2591404,2286179]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003973,104003973,104003973,104003973,104003973,104003973,104003973,100933046,131387400,131387400,91751687,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,70094208,103358207,100432974,149932094,167105505],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,3921623,2963568,2963568,4334016,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5727897,3819102,3942763,2572172,2286179]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392,106423392,106423392,106423392,106423393,106423393,106423393,83182166,118450550,118450550,80216818,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66412004,103358207,100432974,149217898,167105505],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3312182,3312182,4978979,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6059505,3819102,3942763,2584066,2286179]⟩,
⟨48940,92892030798,14880411143,0,0,0,0,[91292541,91292541,91292541,91292541,91292541,91292541,91292541,72556492,103319699,103319699,73312048,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,64207837,103358207,100432974,148790380,167105505],[4357207,4357207,4357207,4357207,4357207,4357207,4357207,5531884,3820730,3820730,5471737,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6275663,3819102,3942763,2591185,2286179]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,127117622,127117622,84171926,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,67674568,103358207,100432974,149462783,167105505],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3069509,3069509,4741929,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5944903,3819102,3942763,2579987,2286179]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806,111618806,111618806,111618806,111618806,111618806,111618806,86830657,123645964,123645964,82587679,88547673,166326034,166326034,166326034,166326034,88547673,88547673,88547673,88547673,67168839,106955496,103928454,149364693,167105505],[3527535,3527535,3527535,3527535,3527535,3527535,3527535,4583799,3166714,3166714,4836154,4495847,2299159,2299159,2299159,2299159,4495847,4495847,4495847,4495847,5990808,3689681,3794996,2581621,2286179]⟩,
⟨65075,95389975859,28057911122,0,0,0,0,[120530697,120530697,120530697,120530697,120530697,120530697,120530697,93089053,132557855,132557855,86654507,104941751,189891391,189891391,189891391,189891391,104941751,104941751,104941751,104941751,68467067,110668682,110554867,149616495,167105505],[3253939,3253939,3253939,3253939,3253939,3253939,3253939,4266467,2937865,2937865,4594276,3759700,1995635,1995635,1995635,1995635,3759700,3759700,3759700,3759700,5872969,3560571,3564529,2577428,2286179]⟩]
private theorem success : checkAll pk2_28_28_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_28_0 lg mn ≤ 104566165509390269 := by decide +kernel
theorem cert : Cert pk2_28_28_28_0 ![5000000000000,1490000000000,0,0] 104566165509390269 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_28_0 104566165509390269 ≤ 107157856862909000 := by decide +kernel
end pk2_28_28_28_0_v

namespace pk2_28_8_0_0_v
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
![722485820255,72529369691,2951131278,26767138],
![1362885576,0,4317329647,645091748],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2220179208898,439263126314,71363147783,365674930],
![5635389865472,0,0,1389002949],
![43085276824602,0,0,0],
![0,863568955929,36059907526,0],
![21977425703964,0,27346998082,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2077681739765,134006776874,20821210076,418899856]
  | some i => match i.val with
    | 1 => ![440665755581,116680954273,19869477084,406539132]
    | 3 => ![440665755581,116680954273,19869477084,406539280]
    | 4 => ![440665755581,116680954273,19869477084,406539280]
    | 5 => ![1874324054569,115309903521,20016805270,456138529]
    | 7 => ![1890443996292,115309903521,20016805270,451624614]
    | 9 => ![1726910994781,115309903521,21858576237,497423553]
    | 10 => ![2051107186157,116232945096,20525335131,430136667]
    | 12 => ![1943398781367,117146443177,23677072108,438765726]
    | 13 => ![2458518426647,115309903521,20016805270,451624614]
    | 15 => ![1968840502678,115309903521,20016805270,451624614]
    | 16 => ![2280629283815,120123434504,22821788536,370335707]
    | 17 => ![2125075428299,117304959858,21265519401,398863016]
    | 18 => ![2449103148583,123458822223,28583018813,342272691]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,93510666,85616475,129599840,129599840,129599840,129599840,85616475,85616475,85616475,85616475,64411047,119449474,116068829,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,119449474,116068829,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,119449474,116068829,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3284213,3378869,2411294,2116346]⟩,
⟨53888,115257251594,11802480993,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126628991,98102844,175499734,175499734,175499734,175499734,98102844,98102844,98102844,98102844,74983205,119449474,116277873,161643121,179897305],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3083191,4041266,2169461,2169461,2169461,2169461,4041266,4041266,4041266,4041266,5341014,3284213,3373016,2377145,2116346]⟩,
⟨49888,115257251594,9727195571,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127415056,98102844,176589170,176589170,176589170,176589170,98102844,98102844,98102844,98102844,75234135,119449474,116277873,161691791,179897305],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3061181,4041266,2156302,2156302,2156302,2156302,4041266,4041266,4041266,4041266,5323656,3284213,3373016,2376335,2116346]⟩,
⟨53272,115257251594,12874577904,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,119440646,98102844,165537144,165537144,165537144,165537144,98102845,98102845,98102845,98102845,72688514,119449474,118449171,161198045,179897305],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3284460,4041266,2312297,2312297,2312297,2312297,4041266,4041266,4041266,4041266,5521374,3284213,3312221,2384557,2116346]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619601,138619601,138619601,138619601,138619601,138619601,135249522,99931267,187447242,187447242,187447242,187447242,99931267,99931267,99931267,99931267,77735084,120281478,116877285,162176872,179897305],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2878755,3963972,2025156,2025156,2025156,2025156,3963972,3963972,3963972,3963972,5150653,3260917,3356233,2368256,2116346]⟩,
⟨51784,117092965087,9759480826,0,0,0,0,[131340365,131340365,131340365,131340365,131340365,131340365,131340365,131340365,131340365,131340365,129997308,111264494,180168006,180168006,180168006,180168006,111264494,111264494,111264494,111264494,76058452,122030770,120592659,161851674,179897305],[2964601,2964601,2964601,2964601,2964601,2964601,2964601,2964601,2964601,2964601,2994095,3539855,2113076,2113076,2113076,2113076,3539855,3539855,3539855,3539855,5266634,3211938,3252204,2373672,2116346]⟩,
⟨46746,115257251594,7683129082,0,0,0,0,[134315296,134315296,134315296,134315296,134315296,134315296,134315296,134315296,134315296,134315296,155116238,98102844,184274262,184274262,184274262,184274262,98102844,98102844,98102844,98102844,84077013,119449474,116277873,163406945,179897305],[2899271,2899271,2899271,2899271,2899271,2899271,2899271,2899271,2899271,2899271,2485839,4041266,2063480,2063480,2063480,2063480,4041266,4041266,4041266,4041266,4747574,3284213,3373016,2347772,2116346]⟩,
⟨49416,115257251594,9566948544,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,131237933,98102844,181887434,181887434,181887434,181887434,98102844,98102844,98102844,98102844,76454489,119449474,116277873,161928489,179897305],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2966850,4041266,2092309,2092309,2092309,2092309,4041266,4041266,4041266,4041266,5239238,3284213,3373016,2372393,2116346]⟩,
⟨48940,120068617220,9227381767,0,0,0,0,[154131344,154131344,154131344,154131344,154131344,154131344,154131344,154131344,154131344,154131344,146441770,108189317,202958985,202958985,202958985,202958985,108189317,108189317,108189317,108189317,81307916,123067568,119584523,162869854,179897305],[2502241,2502241,2502241,2502241,2502241,2502241,2502241,2502241,2502241,2502241,2632969,3646780,1837936,1837936,1837936,1837936,3646780,3646780,3646780,3646780,4912269,3182908,3280432,2356716,2116346]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,138856464,102592601,192446234,192446234,192446234,192446234,102592601,102592601,102592601,102592601,78886505,121179355,117749751,162400200,179897305],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2799545,3851467,1964778,1964778,1964778,1964778,3851467,3851467,3851467,3851467,5071003,3235777,3331804,2364537,2116346]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,154657125,128903846,214344946,214344946,214344946,214344946,128903846,128903846,128903846,128903846,83930453,130056207,126375371,163378518,179897305],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2493485,3019496,1744171,1744171,1744171,1744171,3019496,3019496,3019496,3019496,4756291,2992802,3090292,2348245,2116346]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,136545386,100887403,189243227,189243227,189243227,189243227,100887403,100887403,100887403,100887403,78148754,120604058,117190735,162257107,179897305],[2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2850297,3923552,2003464,2003464,2003464,2003464,3923552,3923552,3923552,3923552,5122037,3251885,3347456,2366920,2116346]⟩]
private theorem success : checkAll pk2_28_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_8_0_0 lg mn ≤ 120258025540490425 := by decide +kernel
theorem cert : Cert pk2_28_8_0_0 ![5000000000000,1490000000000,0,0] 120258025540490425 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_8_0_0 120258025540490425 ≤ 122807779847512329 := by decide +kernel
end pk2_28_8_0_0_v

namespace pk2_28_8_8_0_v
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
![148180555612,44538507807,0,177252895],
![0,3685379269,5072787899,587384194],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,324519340954,0,363217569],
![4905576019436,138502928640,76728312488,1209977252],
![44075751071935,0,0,0],
![0,863222596692,32441918475,0],
![21978788589541,0,27795495454,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2077681739766,134006776874,20821210076,422803784]
  | some i => match i.val with
    | 1 => ![440665755582,116693484335,19869477084,406635238]
    | 3 => ![440665755582,116693484335,19869477084,406635238]
    | 4 => ![440665755582,116693484335,19869477084,406635238]
    | 5 => ![1874324054570,116202602097,20463971626,456173268]
    | 7 => ![1890443996293,116202602097,20463971626,451627686]
    | 9 => ![1726910994782,116202602097,21035898107,505163978]
    | 10 => ![2051107186158,116232945096,20525335131,436229438]
    | 12 => ![1895246720262,119157332576,23834686471,450278793]
    | 13 => ![2457983524123,116202602097,20463971626,439327475]
    | 15 => ![1968840502679,116202602097,20463971626,439327475]
    | 16 => ![2292536682761,120359177067,22940945136,368352206]
    | 17 => ![2125075428300,117304959858,21265519401,398862783]
    | 18 => ![2449103148584,123458822223,28255086428,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,107343770,119804756,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3274265,2411294,2116346]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772199,80772199,80772199,80772198,80772198,80772199,80772199,80772199,80772199,80772199,65505645,79329713,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,107343770,119804756,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3274265,2411294,2116346]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,65505645,79329712,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,107343770,119804756,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3274265,2411294,2116346]⟩,
⟨53888,116149548592,11604538870,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,98623971,91816082,136686555,136686555,136686555,136686555,91816082,91816083,91816083,91816083,70925659,115644612,119936290,161643121,179897305],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,4019236,4330763,2847197,2847197,2847197,2847197,4330763,4330763,4330763,4330763,5661709,3390747,3270582,2377145,2116346]⟩,
⟨49888,116149548592,9533881088,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,99410035,91816082,137775991,137775991,137775991,137775991,91816082,91816082,91816082,91816082,71176589,115841633,119936290,161691791,179897305],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3986006,4330763,2823272,2823272,2823272,2823272,4330763,4330763,4330763,4330763,5641733,3385230,3270582,2376335,2116346]⟩,
⟨53272,116149548592,12686470180,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,91435625,91816082,126723965,126723965,126723965,126723965,91816083,91816083,91816083,91816083,68630968,113842911,119936290,161198045,179897305],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,4349980,4330763,3080531,3080531,3080531,3080531,4330763,4330763,4330763,4330763,5858091,3450202,3270582,2384557,2116346]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619601,138619601,138619600,138619600,138619601,138619600,138619601,138619601,107244501,92036715,148634063,148634063,148634063,148634063,92036715,92036715,92036715,92036715,73677538,117805279,119978938,162176872,179897305],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,3679632,4319619,2593788,2593788,2593788,2593788,4319619,4319619,4319619,4319619,5442642,3330249,3269388,2368256,2116346]⟩,
⟨51784,119102949890,9311010399,0,0,0,0,[128086106,128086106,128086106,128086106,128086106,128086106,128086106,128086106,128086106,128086106,99644229,103936882,138100568,138100568,138100568,138100568,103936882,103936882,103936882,103936882,71251350,115900332,124089227,161706291,179897305],[3042392,3042392,3042392,3042392,3042392,3042392,3042392,3042392,3042392,3042392,3976106,3794640,2816145,2816145,2816145,2816145,3794640,3794640,3794640,3794640,5635782,3383587,3154302,2376093,2116346]⟩,
⟨46746,116149548592,7490758560,0,0,0,0,[138205169,138205169,138205169,138205169,138205169,138205169,138205169,138205169,138205169,138205169,127085146,91816082,172465344,172465344,172465344,172465344,91816082,91816082,91816082,91816082,80011144,119936290,119936290,163405330,179897305],[2813848,2813848,2813848,2813848,2813848,2813848,2813848,2813848,2813848,2813848,3070418,4330763,2206111,2206111,2206111,2206111,4330763,4330763,4330763,4330763,4993206,3270582,3270582,2347799,2116346]⟩,
⟨49416,116149548592,9374748573,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,103232912,91816082,143074255,143074255,143074255,143074255,91816082,91816082,91816082,91816082,72396943,116799806,119936290,161928489,179897305],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,3824399,4330763,2706921,2706921,2706921,2706921,4330763,4330763,4330763,4330763,5544585,3358402,3270582,2372393,2116346]⟩,
⟨48940,120304253734,9178366776,0,0,0,0,[154936095,154936095,154936095,154936095,154936095,154936095,154936095,154936095,154936095,154936095,119017404,100723194,164950557,164950557,164950557,164950557,100723194,100723194,100723194,100723194,77435728,120756062,123460902,162905806,179897305],[2488839,2488839,2488839,2488839,2488839,2488839,2488839,2488839,2488839,2488839,3296311,3930494,2322066,2322066,2322066,2322066,3930494,3930494,3930494,3930494,5171361,3247629,3171895,2356117,2116346]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618593,143618593,143618592,143618592,143618593,143618592,143618592,143618592,143618592,143618592,110851443,94698049,153633055,153633055,153633055,153633055,94698049,94698049,94698049,94698049,74828959,118709330,121485677,162400200,179897305],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,3554217,4185199,2510539,2510539,2510539,2510539,4185199,4185199,4185199,4185199,5351684,3304937,3227200,2364537,2116346]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,126652104,114586374,175531767,175531767,175531767,175531767,114586374,114586374,114586374,114586374,79872907,122669638,129724759,163378518,179897305],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,3082543,3424351,2169074,2169074,2169074,2169074,3424351,3424351,3424351,3424351,5002769,3194050,3000080,2348245,2116346]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,140415585,108540365,92992851,150430048,150430048,150430048,150430048,92992851,92992851,92992851,92992851,74091208,118130077,120926662,162257107,179897305],[2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,2765306,3634574,4271326,2563879,2563879,2563879,2563879,4271326,4271326,4271326,4271326,5409711,3321155,3242853,2366920,2116346]⟩]
private theorem success : checkAll pk2_28_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_8_8_0 lg mn ≤ 117872115897149250 := by decide +kernel
theorem cert : Cert pk2_28_8_8_0 ![5000000000000,1490000000000,0,0] 117872115897149250 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_8_8_0 117872115897149250 ≤ 120429086936301107 := by decide +kernel
end pk2_28_8_8_0_v

namespace pk2_29_0_0_0_v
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
![1270690248259,23556757071,5415450201,610146326],
![2712943482,68444683931,3547966500,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973598,243449195002,0,371534526],
![6102981255730,183188710230,76072567970,1106525084],
![42451190241639,0,0,159090973],
![0,641944651808,29849049076,0],
![21976075646059,216110416028,27199095834,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935940850918,114563855757,19823861819,449869578]
  | some i => match i.val with
    | 1 => ![440665755581,116750052667,19853882814,406539280]
    | 3 => ![440665755581,116750052667,19853882814,406539280]
    | 4 => ![440665755581,116750052667,19853882814,406539280]
    | 5 => ![1874324054569,114027033570,19823861819,456138529]
    | 7 => ![1890443996292,114027033570,19823861819,451623830]
    | 9 => ![1726910994781,114027033570,21739423797,497423709]
    | 10 => ![2051107186157,116232945096,20525335876,424585224]
    | 12 => ![1987386969363,115309453772,23145093767,429103491]
    | 13 => ![2458748948107,114080026097,19823861819,449869578]
    | 15 => ![1968840502678,115040665483,19823861819,449869578]
    | 16 => ![2245308995056,119424181636,23069253539,376218985]
    | 17 => ![2125075428299,117304959858,21265519246,398862895]
    | 18 => ![2449103148583,123458822223,28583019030,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,127199362,123599381,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,116696752892,19843875872,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,127199363,123599381,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,116696752892,19843875872,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,127199362,123599381,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,153361249,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77574937,127199362,123599381,161643121,179897305],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,2515065,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5161731,3067220,3168018,2377145,2116346]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,154147314,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77825867,127199362,123599381,161691791,179897305],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,2501975,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5144373,3067220,3168018,2376335,2116346]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,146172903,105235633,202586354,202586354,202586354,202586354,105235633,105235633,105235633,105235633,75280246,127199363,125857657,161198045,179897305],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,2638873,3749481,1842303,1842303,1842303,1842303,3749481,3749481,3749481,3749481,5320466,3067220,3104787,2384557,2116346]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619600,138619600,138619601,138619600,138619600,138619601,161981780,106025487,199155982,199155982,199155982,199155982,106025487,106025487,106025487,106025487,80326816,128050282,124426218,162176872,179897305],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2371505,3722018,1883736,1883736,1883736,1883736,3722018,3722018,3722018,3722018,4971370,3043395,3144867,2368256,2116346]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,158874566,115445983,216851237,216851237,216851237,202924354,115445983,115445983,115445983,115445983,79334919,129001832,127514541,161984485,179897305],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2423251,3396308,1723531,1723531,1723531,1838221,3396308,3396308,3396308,3396308,5039984,3016752,3058396,2371460,2116346]⟩,
⟨46746,114027927428,7948159370,0,0,0,0,[128185038,128185038,128185038,128185038,128185038,128185038,128185038,128185038,128185038,128185038,170456466,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,86672336,127199362,123599381,163407641,179897305],[3039622,3039622,3039622,3039622,3039622,3039622,3039622,3039622,3039622,3039622,2230374,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,4593215,3067220,3168018,2347760,2116346]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793,133059792,133059792,133059793,133059793,133059793,133059792,133059792,133059792,133059792,157970190,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,79046221,127199362,123599381,161928489,179897305],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2438311,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5059955,3067220,3168018,2372393,2116346]⟩,
⟨48940,119369678909,9372768636,0,0,0,0,[151744315,151744315,151744315,151744315,151744315,151744315,151744315,151744315,151744315,151744315,171451705,115173299,216339034,216339034,216339034,216339034,115173299,115173299,115173299,115173299,83349841,131136559,127425147,162763214,179897305],[2541992,2541992,2541992,2541992,2541992,2541992,2541992,2541992,2541992,2541992,2218353,3403943,1727749,1727749,1727749,1727749,3403943,3403943,3403943,3403943,4790824,2969077,3060899,2358492,2116346]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618593,143618592,165588722,108686821,204154974,204154974,204154974,204154974,108686821,108686821,108686821,108686821,81478237,128948160,125298683,162400200,179897305],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2311438,3629482,1828087,1828087,1828087,1828087,3629482,3629482,3629482,3629482,4902139,3018255,3120438,2364537,2116346]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,181389383,134998067,251394156,251394156,250671240,250671240,134998067,134998067,134998067,134998067,86522185,135816729,133924304,163378518,179897305],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2098324,2884277,1441315,1441315,1445019,1445019,2884277,2884277,2884277,2884277,4602146,2866299,2907857,2348245,2116346]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,156365898,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,78534092,127199362,123599381,161829157,179897305],[2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2465028,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5095381,3067220,3168018,2374047,2116346]⟩]
private theorem success : checkAll pk2_29_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_0_0_0 lg mn ≤ 119020670743526964 := by decide +kernel
theorem cert : Cert pk2_29_0_0_0 ![5000000000000,1490000000000,0,0] 119020670743526964 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_0_0_0 119020670743526964 ≤ 121482360839973200 := by decide +kernel
end pk2_29_0_0_0_v

namespace pk2_29_12_0_0_v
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
![961047699770,25432692609,7379638985,0],
![1342653647,55264141191,0,638389599],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2273326796463,439360989419,72250979536,330939963],
![5635389865472,0,0,1213712387],
![0,0,0,159090973],
![43085276824602,646943141111,35451986650,0],
![21977445935894,216625814818,27984939952,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1496927177523,117192194180,18867165990,476717862]
  | some i => match i.val with
    | 1 => ![440665796023,121107578497,18870467269,406539159]
    | 3 => ![415912069844,121107578497,18870467269,431080132]
    | 4 => ![415912069844,121107578497,18870467269,431080132]
    | 5 => ![1429990502317,106308830613,18840446277,499270827]
    | 7 => ![1449444062561,106308830613,18840446277,492715719]
    | 9 => ![1330449282563,106308830613,18840446277,539825035]
    | 10 => ![1564997249905,106308830613,18840446277,462924048]
    | 12 => ![1393290674189,106675149064,21593650697,513532552]
    | 13 => ![1851309539660,106308830613,18840446277,462923770]
    | 15 => ![1486145662360,106308830613,18840446277,480350381]
    | 16 => ![1652244323022,108177840633,19890762459,429036269]
    | 17 => ![1605330556320,107051226947,19325993298,441436472]
    | 18 => ![1737176245273,109937575131,25003245617,406593073]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,92126086,84348781,153603424,153603424,153603424,153603424,84348781,84348781,84348781,84348781,64796372,119449474,116068829,159667295,179897305],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,4315105,4731411,2511032,2511032,2511032,2511032,4731411,4731411,4731411,4731411,6215241,3284213,3378869,2410049,2116346]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,119449474,116068829,159592557,179897305],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,119449474,116068829,159592557,179897305],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3284213,3378869,2411294,2116346]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,107308320,116263772,116263772,116594897,94272983,177080332,177080332,177080332,177080332,94272983,94272983,94272983,94272983,72607400,119449474,116068829,161182312,179897305],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3677413,3373411,3373411,3364139,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5527832,3284213,3378869,2384819,2116346]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422,117845422,117845422,117845422,117845422,117845422,117845422,108768140,117845422,117845422,117543516,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,72910222,119449474,116068829,161241047,179897305],[3329125,3329125,3329125,3329125,3329125,3329125,3329125,3626654,3329125,3329125,3337579,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5503725,3284213,3378869,2383841,2116346]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,111740941,94272982,177080332,177080332,170456466,177080332,94272982,94272982,94272982,94272982,71057901,119449474,116068829,160881773,179897305],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,3523288,4206668,2150370,2150370,2230374,2150370,4206668,4206668,4206668,4206668,5651181,3284213,3378869,2389824,2116346]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,109870896,127240336,127240336,123178265,94272982,177080332,177080332,170456466,177080332,94272982,94272982,94272982,94272982,74708968,119449474,116068829,161589930,179897305],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3588311,3066073,3066073,3179809,4206668,2150370,2150370,2230374,2150370,4206668,4206668,4206668,4206668,5360534,3284213,3378869,2378031,2116346]⟩,
⟨51784,106626381464,12094798598,0,0,0,0,[113279908,113279908,113279908,113279908,113279908,113279908,113279908,104554293,113279908,113279908,114805277,103936882,191416834,191416834,191416834,191416834,103936882,103936882,103936882,103936882,72036111,119964343,119314447,161071506,179897305],[3469778,3469778,3469778,3469778,3469778,3469778,3469778,3773172,3469778,3469778,3416740,3794640,1977211,1977211,1977211,1977211,3794640,3794640,3794640,3794640,5573310,3269797,3287994,2386664,2116346]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240337,127240337,127240337,127240337,127240337,127240337,127240337,109870896,127240337,127240337,137139796,94272983,177080332,177080332,177080332,177080332,94272983,94272983,94272983,94272983,79165821,119449474,116068829,162454376,179897305],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3588311,3066073,3066073,2837244,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5051681,3284213,3378869,2363635,2116346]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,109870896,120829392,120829392,119333200,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,73481531,119449474,116068829,161351858,179897305],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3588311,3245576,3245576,3287469,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5458245,3284213,3378869,2381996,2116346]⟩,
⟨48940,108128397050,11711079106,0,0,0,0,[134333876,134333876,134333876,134333876,134333876,134333876,134333876,123986537,134333876,134333876,127432728,98049399,184173871,184173871,184173871,184173871,98049399,98049399,98049399,98049399,76067094,120723557,117306852,161853350,179897305],[2898863,2898863,2898863,2898863,2898863,2898863,2898863,3157178,2898863,2898863,3060686,4043525,2064693,2064693,2064693,2064693,4043525,4043525,4043525,4043525,5266036,3248539,3344205,2373644,2116346]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519585,130519585,130519585,130519585,130519584,130519585,117211411,130519585,130519585,125145046,96018769,180359580,180359580,180359580,180359580,96018769,96018769,96018769,96018769,75336811,120038466,116641151,161711706,179897305],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3346877,2982626,2982626,3124740,4129367,2110763,2110763,2110763,2110763,4129367,4129367,4129367,4129367,5316553,3267721,3362844,2376003,2116346]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,131574278,116432497,218704285,218704285,218704285,218704285,116432497,116432497,116432497,116432497,77389175,124549753,123333387,162109780,179897305],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,2959464,3368687,1708271,1708271,1708271,1708271,3368687,3368687,3368687,3368687,5174581,3141408,3175466,2369374,2116346]⟩,
⟨57995,117138695508,18857591365,0,0,0,0,[121705977,121705977,121705977,121705977,121705977,121705977,121705977,112331328,121705977,121705977,119858946,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,73649362,119449474,116068829,161384410,179897305],[3221032,3221032,3221032,3221032,3221032,3221032,3221032,3502760,3221032,3221032,3272748,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5444885,3284213,3378869,2381453,2116346]⟩]
private theorem success : checkAll pk2_29_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_0_0 lg mn ≤ 112170631013648363 := by decide +kernel
theorem cert : Cert pk2_29_12_0_0 ![5000000000000,1490000000000,0,0] 112170631013648363 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_0_0 112170631013648363 ≤ 114635959886868953 := by decide +kernel
end pk2_29_12_0_0_v

namespace pk2_29_12_4_0_v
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
![1082602449081,79025363950,5804835795,0],
![1453562361,0,0,559897775],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335939631646,437402224364,75060326319,1418803530],
![5635389865472,0,0,0],
![43085276824602,0,0,128235581],
![0,647819615894,34655768870,0],
![21977335027176,215749340036,28781157733,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1038307665938,116066489684,19079638067,525518617]
  | some i => match i.val with
    | 1 => ![440665755581,126577855661,17635923676,407817864]
    | 3 => ![440665755581,126577855661,17635923676,407818012]
    | 4 => ![440665755581,126577855661,17635923676,407818012]
    | 5 => ![973291340477,92784000604,17605902683,566016115]
    | 7 => ![1068249290176,93729128908,18700677335,535367480]
    | 9 => ![918161934687,92784000604,17630156360,598050304]
    | 10 => ![1065309961979,96244548175,19610100580,510669394]
    | 12 => ![849986699252,95090938237,21087390994,648346902]
    | 13 => ![1234691414563,92784000604,17605902683,566016115]
    | 15 => ![995932787285,92784000604,17605902683,566016115]
    | 16 => ![942043427968,92784000604,17605902683,582083985]
    | 17 => ![1077041232913,93930174174,17605902683,566016115]
    | 18 => ![1044552624334,93187253117,21190518027,522084054]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126520134869,17626914479,135946600,2863447,100334165,3946940,[64833847,64833847,64833847,64833847,64833847,64833847,64833847,53975814,76861004,76861004,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,119449475,116068829,159592557,179897305],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,126520134869,17626914479,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,119449474,116068829,159592557,179897305],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,126520134869,17626914479,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,119449474,116068829,159592557,179897305],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3284213,3378869,2411294,2116346]⟩,
⟨53888,92741481908,16797252098,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,116031130,116031130,105740591,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,70117104,119449474,116068829,160699297,179897305],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3379925,3379925,3731924,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5726075,3284213,3378869,2392863,2116346]⟩,
⟨49888,93686185048,14400526970,0,0,0,0,[114150983,114150983,114150983,114150983,114150983,114150983,114150983,88608884,126178141,126178141,110371050,88109375,165502744,165502744,165502744,165502744,88109375,88109375,88109375,88109375,71595257,120777873,117359631,160985998,179897305],[3439490,3439490,3439490,3439490,3439490,3439490,3439490,4492755,3095814,3095814,3570920,4517985,2312870,2312870,2312870,2312870,4517985,4517985,4517985,4517985,5608404,3247019,3342727,2388088,2116346]⟩,
⟨53272,92741481908,17621192767,0,0,0,0,[98112946,98112947,98112947,98112947,98112947,98112947,98112947,77346136,110140104,110140104,103052297,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,69258936,119449474,116068829,160532848,179897305],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,3832034,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5801091,3284213,3378869,2395635,2116346]⟩,
⟨58946,96200472759,19600232660,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,110227711,91282318,171462732,171462732,171462732,171462732,91282318,91282318,91282318,91282318,71549499,121848356,118399818,160977123,179897305],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,3575904,4357723,2218220,2218220,2218220,2218220,4357723,4357723,4357723,4357723,5612047,3217046,3313603,2388236,2116346]⟩,
⟨51784,95047381770,14678320093,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,99727843,91308796,181621935,181621935,181621935,181621935,91308796,91308796,91308796,91308796,68197691,122422599,120172886,160327010,179897305],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,3972571,4356386,2095516,2095516,2095516,2095516,4356386,4356386,4356386,4356386,5897420,3200967,3263958,2399063,2116346]⟩,
⟨46746,92741481908,12537309214,0,0,0,0,[109734414,109734414,109734414,109734414,109734414,109734414,109734414,101098907,118902578,118902578,118487311,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,74186160,119449475,116068829,161488527,179897305],[3593056,3593056,3593056,3593056,3593056,3593056,3593056,3914611,3299526,3299526,3311153,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5402152,3284213,3378869,2379720,2116346]⟩,
⟨49416,92741481908,14416825078,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423392,83182166,118450550,118450550,106844663,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,70469550,119449475,116068829,160767657,179897305],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3312182,3312182,3693535,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5698018,3284213,3378869,2391724,2116346]⟩,
⟨48940,92741481908,14911726971,0,0,0,0,[100664875,100664875,100664875,100664875,100664875,100664875,100664875,79138234,112692032,112692032,104216837,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,69630685,119449474,116068829,160604952,179897305],[3932959,3932959,3932959,3932959,3932959,3932959,3932959,5053590,3490218,3490218,3784905,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5767348,3284213,3378869,2394434,2116346]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,118902578,118902578,110799770,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,71732114,119449474,116068829,161012543,179897305],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3299526,3299526,3556013,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5597510,3284213,3378869,2387646,2116346]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806,111618806,111618806,111618806,111618806,111618806,111618806,86830657,123645964,123645964,109215523,97061825,182318834,182318834,182318834,182318834,97061825,97061825,97061825,97061825,71226385,120016255,120016255,160914452,179897305],[3527535,3527535,3527535,3527535,3527535,3527535,3527535,4583799,3166714,3166714,3611098,4085273,2087098,2087098,2087098,2087098,4085273,4085273,4085273,4085273,5637769,3268343,3268343,2389280,2116346]⟩,
⟨57995,116013497408,19069967861,0,0,0,0,[110951457,110951457,110951457,110951457,110951457,110951457,110951457,86362010,122978615,122978615,108910987,89374715,167879532,167879532,167879532,167879532,89374715,89374715,89374715,89374715,71129170,121204772,117774448,160895597,179897305],[3550739,3550739,3550739,3550739,3550739,3550739,3550739,4611672,3185399,3185399,3621687,4454074,2273289,2273289,2273289,2273289,4454074,4454074,4454074,4454074,5645508,3235066,3331113,2389594,2116346]⟩]
private theorem success : checkAll pk2_29_12_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_4_0 lg mn ≤ 107253279985789712 := by decide +kernel
theorem cert : Cert pk2_29_12_4_0 ![5000000000000,1490000000000,0,0] 107253279985789712 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_4_0 107253279985789712 ≤ 109718834102390109 := by decide +kernel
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
![399708851211,56899913190,0,723641952],
![0,0,5631132587,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2574005243724,462391439949,76290638625,1554368266],
![4905576019437,0,0,0],
![44075751071935,0,0,0],
![0,647754321511,57195979586,0],
![21978788589541,216625814818,3949794325,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1496927177523,117192194180,18867165990,476717862]
  | some i => match i.val with
    | 1 => ![440665796023,121107578497,18870467269,406539159]
    | 3 => ![415912069844,121107578497,18870467269,431080132]
    | 4 => ![415912069844,121107578497,18870467269,431080132]
    | 5 => ![1429990502317,106308830613,18840446277,499270035]
    | 7 => ![1449444062561,106308830613,18840446277,492715719]
    | 9 => ![1330449282563,106308830613,18840446277,539825035]
    | 10 => ![1564997249905,106308830613,18840446277,465950779]
    | 12 => ![1379959076997,107231889256,20706790301,519110369]
    | 13 => ![1851309539660,106308830613,18840446277,465950779]
    | 15 => ![1486145662360,106308830613,18840446277,480350381]
    | 16 => ![1652244323022,108222550956,19890762459,429036269]
    | 17 => ![1605330556320,107051226947,19325993298,441436792]
    | 18 => ![1737176245273,109937575131,23377771231,406593073]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,64753350,78418656,107964386,107964386,107964386,107964386,78418656,78418656,78418656,78418656,60738826,107646313,118769445,159667295,179897305],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,6219658,5103367,3654601,3654601,3654601,3654601,5103367,5103367,5103367,5103367,6644697,3665661,3303253,2410049,2116346]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,107343770,118769445,159592557,179897305],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3676180,3303253,2411294,2116346]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,107343770,118769445,159592557,179897305],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3676180,3303253,2411294,2116346]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,107308320,116263772,116263772,89222161,87986220,148761661,148761661,148761661,148761661,87986221,87986220,87986220,87986220,68549854,113779224,118309343,161182312,179897305],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3677413,3373411,3373411,4461779,4524205,2591663,2591663,2591663,2591663,4524205,4524205,4524205,4524205,5865454,3452416,3316136,2384819,2116346]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422,117845422,117845422,117845422,117845422,117845422,117845422,108768140,117845422,117845422,90170781,87986220,150343311,150343311,150343311,150343311,87986220,87986221,87986221,87986221,68852676,114016988,118309343,161241047,179897305],[3329125,3329125,3329125,3329125,3329125,3329125,3329125,3626654,3329125,3329125,4413866,4524205,2565324,2565324,2565324,2565324,4524205,4524205,4524205,4524205,5837967,3444149,3316136,2383841,2116346]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,84368205,87986220,140668575,140668575,140668575,140668575,87986220,87986220,87986220,87986220,67000355,112562619,118309343,160881773,179897305],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,4730256,4524205,2759750,2759750,2759750,2759750,4524205,4524205,4524205,4524205,6006101,3494718,3316136,2389824,2116346]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,109283336,127240336,127240336,95805530,87986220,159738225,159738225,159738225,159738225,87986220,87986220,87986220,87986220,70651422,115429292,118309343,161589930,179897305],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3608741,3066073,3066073,4138381,4524205,2408868,2408868,2408868,2408868,4524205,4524205,4524205,4524205,5683540,3396776,3316136,2378031,2116346]⟩,
⟨51784,107182871207,11970633882,0,0,0,0,[112196002,112196002,112196002,112196002,112196002,112196002,112196002,103553878,112196002,112196002,86782452,94698049,144693891,144693891,144693891,144693891,94698049,94698049,94698049,94698049,67771040,113167730,119606722,161031255,179897305],[3507466,3507466,3507466,3507466,3507466,3507466,3507466,3810831,3507466,3507466,4586666,4185199,2671353,2671353,2671353,2671353,4185199,4185199,4185199,4185199,5936147,3473678,3279810,2387335,2116346]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,109283336,127240336,127240336,109767061,87986220,165271414,165271414,165271414,165271414,87986220,87986221,87986220,87986221,75108275,118309343,118309343,162454376,179897305],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3608741,3066073,3066073,3591921,4524205,2316722,2316722,2316722,2316722,4524205,4524205,4524205,4524205,5332362,3316136,3316136,2363635,2116346]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,109283336,120829392,120829392,91960464,87986220,153327281,153327281,153327281,153327281,87986220,87986221,87986221,87986221,69423985,114465557,118309343,161351858,179897305],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3608741,3245576,3245576,4323471,4524205,2515631,2515631,2515631,2515631,4524205,4524205,4524205,4524205,5786110,3428552,3316136,2381996,2116346]⟩,
⟨48940,108173087259,11701783050,0,0,0,0,[134333876,134333876,134333876,134333876,134333876,134333876,134333876,123986537,134333876,134333876,100059992,91762637,166831765,166831765,166831765,166831765,91762637,91762637,91762637,91762637,72009548,116495639,120007468,161853350,179897305],[2898863,2898863,2898863,2898863,2898863,2898863,2898863,3157178,2898863,2898863,3958530,4333463,2290737,2290737,2290737,2290737,4333463,4333463,4333463,4333463,5575424,3366919,3268589,2373644,2116346]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519585,130519585,130519585,130519585,130519585,130519585,116942536,130519585,130519585,97772310,89732007,163017473,163017473,163017473,163017473,89732007,89732007,89732007,89732007,71279265,115922250,119341766,161711706,179897305],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3354406,2982626,2982626,4055239,4436027,2354258,2354258,2354258,2354258,4436027,4436027,4436027,4436027,5633559,3382973,3287229,2376003,2116346]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,104201542,104301572,173737043,173737043,173737043,173737043,104301572,104301572,104301572,104301572,73331629,117533685,123409621,162109780,179897305],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,3785437,3781959,2190751,2190751,2190751,2190751,3781959,3781959,3781959,3781959,5470178,3337854,3173331,2369374,2116346]⟩,
⟨57995,117138695508,18857591365,0,0,0,0,[121705977,121705977,121705977,121705977,121705977,121705977,121705977,112331328,121705977,121705977,92486210,87986220,154203866,154203866,154203866,154203866,87986220,87986220,87986220,87986220,69591816,114597331,118769445,161384410,179897305],[3221032,3221032,3221032,3221032,3221032,3221032,3221032,3502760,3221032,3221032,4296916,4524205,2501033,2501033,2501033,2501033,4524205,4524205,4524205,4524205,5770876,3423970,3303253,2381453,2116346]⟩]
private theorem success : checkAll pk2_29_12_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_8_0 lg mn ≤ 109841700660935361 := by decide +kernel
theorem cert : Cert pk2_29_12_8_0 ![5000000000000,1490000000000,0,0] 109841700660935361 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_8_0 109841700660935361 ≤ 112313322287468288 := by decide +kernel
end pk2_29_12_8_0_v

namespace pk2_29_13_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166063514817,0,0,511477456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,192358046],
![112552665264,15415056272,0,0],
![0,0,0,5239441],
![0,0,0,0],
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
![2621342426515,298055387202,76837418008,223690570],
![4905576019437,161678793114,0,1211808678],
![806656223104,684288000,0,0],
![43269094848832,649820935311,34628736788,0],
![21978788589537,216129308775,28779604524,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960716991031,103010857127,17107905943,569599601]
  | some i => match i.val with
    | 1 => ![440665755580,128890493608,17114002705,407818012]
    | 3 => ![440665755580,128890493608,17114002705,407818012]
    | 4 => ![440665755580,128890493608,17114002705,407818012]
    | 5 => ![973291340476,93930174174,17083981714,561267301]
    | 7 => ![1058758827670,94783118132,18101047739,514268738]
    | 9 => ![918161934686,95259754943,17108235391,598050304]
    | 10 => ![1065309961978,99463637110,18897688372,510666278]
    | 12 => ![849986699251,98650625968,20539485022,648346902]
    | 13 => ![1235315412306,93930174174,17083981714,504218663]
    | 15 => ![995932787284,93930174174,17083981714,548816676]
    | 16 => ![966806599589,93941216364,17083981714,565528213]
    | 17 => ![1077041232912,93930174174,17108765073,504218783]
    | 18 => ![1020487398640,94128262368,21108267071,535314334]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,107343770,116102523,159592557,179897305],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3676180,3377926,2411294,2116346]⟩,
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,107343770,116102523,159592557,179897305],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3676180,3377926,2411294,2116346]⟩,
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,107343770,116102523,159592557,179897305],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3676180,3377926,2411294,2116346]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,115377671,115377671,79112747,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66059558,111823942,116102523,160699297,179897305],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3398221,3398221,5055353,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6091497,3520402,3377926,2392863,2116346]⟩,
⟨49888,94739700137,14172284887,0,0,0,0,[113136829,113136829,113136829,113136829,113136829,113136829,113136829,87896692,122246649,122246649,83280409,81542068,153166858,153166858,153166858,153166858,81542068,81542068,81542068,81542068,67389975,112868533,117301354,160957344,179897305],[3474753,3474753,3474753,3474753,3474753,3474753,3474753,4528727,3205894,3205894,4794953,4898343,2518302,2518302,2518302,2518302,4898343,4898343,4898343,4898343,5970736,3484081,3344359,2388566,2116346]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947,98112947,98112947,98112946,98112947,98112947,98112947,77346136,110140104,110140104,76424453,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,65201390,111150142,116102523,160532848,179897305],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,5241316,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6173660,3543831,3377926,2395635,2116346]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,83599867,84310644,158367291,158367291,158367291,158367291,84310644,84310644,84310644,84310644,67491953,112948602,118208977,160977123,179897305],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,4775953,4733679,2431698,2431698,2431698,2431698,4733679,4733679,4733679,4733679,5961479,3481297,3318946,2388236,2116346]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,73099999,88526750,160188558,160188558,160188558,160188558,88526750,88526750,88526750,88526750,64140145,110316895,120175951,160327010,179897305],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,5488618,4496903,2401368,2401368,2401368,2401368,4496903,4496903,4496903,4496903,6282612,3572803,3263872,2399063,2116346]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465,115090465,115090465,115090465,115090465,115090465,115090465,101145736,115377671,115377671,91889896,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,70138328,115026431,116102523,161490411,179897305],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,3912632,3398221,3398221,4327035,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5724385,3409050,3377926,2379688,2116346]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423392,83182166,115377671,115377671,80216818,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66412004,112100668,116102523,160767657,179897305],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3398221,3398221,4978979,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6059505,3510780,3377926,2391724,2116346]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016,103311016,103311016,103311016,103311016,103311016,103311016,80996492,115338173,115338173,78796525,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,65958612,111744683,116102523,160679718,179897305],[3821097,3821097,3821097,3821097,3821097,3821097,3821097,4930791,3399327,3399327,5077227,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6100660,3523158,3377926,2393189,2116346]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,115377671,115377671,84171926,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,67674568,113091984,116102523,161012543,179897305],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3398221,3398221,4741929,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5944903,3476312,3377926,2387646,2116346]⟩,
⟨50132,94085138959,14317857687,0,0,0,0,[109047213,109047213,109047213,109047213,109047213,109047213,109047213,85024750,121074371,121074371,81414166,92355918,170456466,173479360,173479360,173479360,92355918,92355918,92355918,92355918,66794225,112400774,116380940,160841793,179897305],[3616951,3616951,3616951,3616951,3616951,3616951,3616951,4691207,3238717,3238717,4905950,4303497,2230374,2193863,2193863,2193863,4303497,4303497,4303497,4303497,6024811,3500346,3370130,2390490,2116346]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274,102660273,102660274,102660274,102660274,102660274,102660274,80539507,114687431,114687431,78499567,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,65863816,111670253,116102523,160661332,179897305],[3848606,3848607,3848606,3848606,3848606,3848606,3848606,4957971,3420837,3420837,5097770,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6109264,3525746,3377926,2393495,2116346]⟩]
private theorem success : checkAll pk2_29_13_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_12_0 lg mn ≤ 102602342324101612 := by decide +kernel
theorem cert : Cert pk2_29_13_12_0 ![5000000000000,1490000000000,0,0] 102602342324101612 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_12_0 102602342324101612 ≤ 105000096141243816 := by decide +kernel
end pk2_29_13_12_0_v

namespace pk2_29_13_13_0_v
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
![2621342426515,460418468314,76837418008,1435499245],
![4905576019437,0,0,0],
![44075751071935,0,0,0],
![0,865950244083,34628736788,0],
![21978788589538,0,28779604524,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036500258458,93930174174,17083981714,526508813]
  | some i => match i.val with
    | 1 => ![440665755581,128890493608,17114002705,407818012]
    | 3 => ![440665755581,128890493608,17114002705,407818012]
    | 4 => ![440665755581,128890493608,17114002705,407817864]
    | 5 => ![973291340476,93930174174,17083981714,561267301]
    | 7 => ![1048389550366,95007785439,18368627410,519970783]
    | 9 => ![918161934686,95259754943,17108235391,598050304]
    | 10 => ![1065309961978,99463637110,18897688372,510666278]
    | 12 => ![849986699251,97566692577,20539485022,648346902]
    | 13 => ![1235315412306,93930174174,17083981714,504218665]
    | 15 => ![995932787284,93930174174,17083981714,548816676]
    | 16 => ![966806599589,93941216364,17083981714,565528213]
    | 17 => ![1077041232912,93930174174,17108765073,504218785]
    | 18 => ![1020487398640,94128262368,21108267071,535314334]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,107343770,116102523,159592557,179897305],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3676180,3377926,2411294,2116346]⟩,
⟨66736,128831732481,17105228294,135946601,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,107343770,116102523,159592557,179897305],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3676180,3377926,2411294,2116346]⟩,
⟨66736,128831732481,17105228294,135946601,2863447,100334165,3946940,[64833847,64833847,64833847,64833847,64833847,64833847,64833847,53975814,76861004,76861004,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,107343770,116102523,159592557,179897305],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3676180,3377926,2411294,2116346]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,115377671,115377671,79112747,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,66059558,111823942,116102523,160699297,179897305],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3398221,3398221,5055353,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6091497,3520402,3377926,2392863,2116346]⟩,
⟨49888,94964266378,14123633030,0,0,0,0,[112028795,112028795,112028795,112028795,112028795,112028795,112028795,87118573,124055953,124055953,82774772,82505295,154976162,154976162,154976162,154976162,82505295,82505295,82505295,82505295,67228564,112741799,117617129,160926036,179897305],[3513279,3513279,3513279,3513279,3513279,3513279,3513279,4568029,3155234,3155234,4825026,4841054,2488172,2488172,2488172,2488172,4841054,4841054,4841054,4841054,5985387,3488488,3335518,2389087,2116346]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947,98112946,98112947,98112947,98112947,98112947,98112947,77346136,110140104,110140104,76424453,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,65201390,111150142,116102523,160532848,179897305],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,5241316,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6173660,3543831,3377926,2395635,2116346]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,83599867,84310644,158367291,158367291,158367291,158367291,84310644,84310644,84310644,84310644,67491953,112948602,118208977,160977123,179897305],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,4775953,4733679,2431698,2431698,2431698,2431698,4733679,4733679,4733679,4733679,5961479,3481297,3318946,2388236,2116346]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,73099999,88526750,160188558,160188558,160188558,160188558,88526750,88526750,88526750,88526750,64140145,110316895,120175951,160327010,179897305],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,5488618,4496903,2401368,2401368,2401368,2401368,4496903,4496903,4496903,4496903,6282612,3572803,3263872,2399063,2116346]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,101145736,115377671,115377671,91889896,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,70138328,115026431,116102523,161490411,179897305],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,3912632,3398221,3398221,4327035,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5724385,3409050,3377926,2379688,2116346]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423392,83182166,115377671,115377671,80216818,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,66412004,112100668,116102523,160767657,179897305],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3398221,3398221,4978979,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6059505,3510780,3377926,2391724,2116346]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016,103311016,103311016,103311016,103311016,103311016,103311016,80996492,115338173,115338173,78796525,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,65958612,111744683,116102523,160679718,179897305],[3821097,3821097,3821097,3821097,3821097,3821097,3821097,4930791,3399327,3399327,5077227,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6100660,3523158,3377926,2393189,2116346]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,115377671,115377671,84171926,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,67674568,113091984,116102523,161012543,179897305],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3398221,3398221,4741929,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5944903,3476312,3377926,2387646,2116346]⟩,
⟨50132,94085138959,14317857687,0,0,0,0,[109047213,109047213,109047213,109047213,109047213,109047213,109047213,85024750,121074371,121074371,81414166,92355918,173479360,173479360,173479360,173479360,92355918,92355918,92355918,92355918,66794225,112400774,116380940,160841793,179897305],[3616951,3616951,3616951,3616951,3616951,3616951,3616951,4691207,3238717,3238717,4905950,4303497,2193863,2193863,2193863,2193863,4303497,4303497,4303497,4303497,6024811,3500346,3370130,2390490,2116346]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329,110758329,110758329,110758329,110758329,110758329,110758329,86226384,115377671,115377671,82195011,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,67043490,112596486,116102523,160890140,179897305],[3557454,3557454,3557454,3557454,3557454,3557454,3557454,4619739,3398221,3398221,4859508,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6002186,3493541,3377926,2389685,2116346]⟩]
private theorem success : checkAll pk2_29_13_13_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_13_0 lg mn ≤ 101710114976449852 := by decide +kernel
theorem cert : Cert pk2_29_13_13_0 ![5000000000000,1490000000000,0,0] 101710114976449852 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_13_0 101710114976449852 ≤ 104079267569855680 := by decide +kernel
end pk2_29_13_13_0_v

namespace pk2_29_13_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166063514817,0,0,511477456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112552665264,15415056272,0,814053265],
![0,0,0,0],
![0,0,0,0],
![1082602449081,80354944720,6326756764,0],
![1453562361,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335939631646,253035196016,75060326319,237854138],
![5635389865472,184367028349,0,1150094003],
![43085276824602,0,0,159090973],
![0,863568955929,34657322080,0],
![21977335027176,0,28779604523,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036500258459,93930174174,17083981714,526508813]
  | some i => match i.val with
    | 1 => ![440665755581,128890493608,17114002705,407817864]
    | 3 => ![440665755581,128890493608,17114002705,407818012]
    | 4 => ![440665755581,128890493608,17114002705,407818012]
    | 5 => ![973291340477,93930174174,17083981714,561267301]
    | 7 => ![1048389550367,95039172175,18368627331,519970783]
    | 9 => ![918161934687,95259754943,17108235391,598050304]
    | 10 => ![1065309961979,99463637110,18897688372,510666278]
    | 12 => ![849986699252,97566692577,20539484943,648346902]
    | 13 => ![1235315412307,93930174174,17083981714,504218994]
    | 15 => ![995932787285,93930174174,17083981714,548816676]
    | 16 => ![966806599590,93941216364,17083981714,565528213]
    | 17 => ![1077041232913,93930174174,17108765073,504218994]
    | 18 => ![1025553277516,93930174174,21052536818,532528461]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833847,64833847,64833847,64833847,64833847,64833847,64833847,53975814,76861004,76861004,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,119449474,116068829,159592557,179897305],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,119449474,116068829,159592557,179897305],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,128831732481,17105228294,135946600,2863447,100334165,3946940,[64833846,64833846,64833846,64833846,64833846,64833846,64833846,53975813,76861004,76861004,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,119449474,116068829,159592557,179897305],[6211394,6211394,6211394,6211394,6211394,6211394,6211394,7502458,5211117,5211117,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3284213,3378869,2411294,2116346]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972,104003972,104003972,104003972,104003972,104003972,104003972,81483123,115377671,115377671,105740591,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,70117104,119449474,116068829,160699297,179897305],[3792307,3792307,3792307,3792307,3792307,3792307,3792307,4901848,3398221,3398221,3731924,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5726075,3284213,3378869,2392863,2116346]⟩,
⟨49888,94995638995,14116836210,0,0,0,0,[112028795,112028795,112028795,112028795,112028795,112028795,112028795,87118573,124055953,124055953,109402617,88792057,166785079,166785079,166785079,166785079,88792057,88792057,88792057,88792057,71286110,121008195,117583435,160926036,179897305],[3513279,3513279,3513279,3513279,3513279,3513279,3513279,4568029,3155234,3155234,3604593,4483503,2291515,2291515,2291515,2291515,4483503,4483503,4483503,4483503,5633014,3240570,3336461,2389087,2116346]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947,98112946,98112947,98112947,98112947,98112947,98112947,77346136,110140104,110140104,103052297,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,69258936,119449474,116068829,160532848,179897305],[4040839,4040839,4040839,4040839,4040839,4040839,4040839,5177558,3578950,3578950,3832034,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5801091,3284213,3378869,2395635,2116346]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876,113836876,113836876,113836876,113836876,113836876,113836876,88388302,125864034,125864034,110227711,90597406,170176208,170176208,170176208,170176208,90597406,90597406,90597406,90597406,71549499,121617281,118175283,160977123,179897305],[3450412,3450412,3450412,3450412,3450412,3450412,3450412,4503896,3104609,3104609,3575904,4392317,2235041,2235041,2235041,2235041,4392317,4392317,4392317,4392317,5612047,3223516,3319890,2388236,2116346]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864,90827864,90827864,90827864,90827864,90827864,90827864,72230171,102855022,102855022,99727843,91308796,181446440,181446440,181446440,181446440,91308796,91308796,91308796,91308796,68197691,122422599,120142257,160327010,179897305],[4380677,4380677,4380677,4380677,4380677,4380677,4380677,5557861,3840374,3840374,3972571,4356386,2097635,2097635,2097635,2097635,4356386,4356386,4356386,4356386,5897420,3200967,3264815,2399063,2116346]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465,115090465,115090465,115090465,115090465,115090465,115090465,101145736,115377671,115377671,118517741,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,74195874,119449474,116068829,161490411,179897305],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,3912632,3398221,3398221,3310301,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5401379,3284213,3378869,2379688,2116346]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392,106423392,106423392,106423392,106423392,106423392,106423392,83182166,115377671,115377671,106844663,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,70469550,119449474,116068829,160767657,179897305],[3708182,3708182,3708182,3708182,3708182,3708182,3708182,4800796,3398221,3398221,3693535,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5698018,3284213,3378869,2391724,2116346]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016,103311016,103311016,103311016,103311016,103311016,103311016,80996492,115338173,115338173,105424369,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,70016158,119449474,116068829,160679718,179897305],[3821097,3821097,3821097,3821097,3821097,3821097,3821097,4930791,3399327,3399327,3742919,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5734111,3284213,3378869,2393189,2116346]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464,115090464,115090464,115090464,115090464,115090464,115090464,89268637,115377671,115377671,110799770,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,71732114,119449474,116068829,161012543,179897305],[3406824,3406824,3406824,3406824,3406824,3406824,3406824,4459432,3398221,3398221,3556013,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5597510,3284213,3378869,2387646,2116346]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549,109588549,109588549,109588549,109588549,109588549,109588549,85404904,121615707,121615707,108289041,98442282,184911853,184911853,184911853,184911853,98442282,98442282,98442282,98442282,70930630,119449474,119449475,160857088,179897305],[3598128,3598128,3598128,3598128,3598128,3598128,3598128,4668597,3223560,3223560,3643313,4026916,2055779,2055779,2055779,2055779,4026916,4026916,4026916,4026916,5661313,3284213,3284213,2390235,2116346]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329,110758329,110758329,110758329,110758329,110758329,110758329,86226384,115377671,115377671,108822855,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,71101036,119449474,116068829,160890140,179897305],[3557454,3557454,3557454,3557454,3557454,3557454,3557454,4619739,3398221,3398221,3624752,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5647747,3284213,3378869,2389685,2116346]⟩]
private theorem success : checkAll pk2_29_13_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_5_0 lg mn ≤ 103937766589840069 := by decide +kernel
theorem cert : Cert pk2_29_13_5_0 ![5000000000000,1490000000000,0,0] 103937766589840069 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_5_0 103937766589840069 ≤ 106302887588346015 := by decide +kernel
end pk2_29_13_5_0_v

namespace pk2_29_13_8_0_v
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
![399708851211,39895528223,5631132587,723641952],
![0,17411222471,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2574005243724,461060958313,76290638625,1554368266],
![4905576019437,0,0,0],
![44075751071935,0,0,0],
![0,865710617963,33160833958,0],
![21978788589541,0,27984939953,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394949584412,103759036623,18840446277,512838415]
  | some i => match i.val with
    | 1 => ![440665796023,121107578497,18870467269,406539159]
    | 3 => ![415912069844,121569265734,18870467269,431080132]
    | 4 => ![415912069844,121569265734,18870467269,431080132]
    | 5 => ![1429990502317,104168242352,18840446277,499270035]
    | 7 => ![1449444062561,104212280509,18840446277,498334255]
    | 9 => ![1330449282563,103856770169,18840446277,539825035]
    | 10 => ![1564997249905,106308830613,18840446277,465947494]
    | 12 => ![1441015743213,104682095268,20706790301,495555488]
    | 13 => ![1851309539660,103955584290,18840446277,503791994]
    | 15 => ![1486145662360,105058604088,18840446277,480350381]
    | 16 => ![1652244323022,108078261900,19890762459,429036269]
    | 17 => ![1605330556320,107051226947,19325993298,441436792]
    | 18 => ![1737176245273,109937575131,25003179731,406593073]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863447,100334165,3946940,[75466498,75466498,75466498,75466498,75466498,75466498,75466498,69653538,75466498,75466498,64753350,78418656,107964386,107964386,107964386,107964386,78418656,78418656,78418656,78418656,60738826,107646313,118769445,159667295,179897305],[5307582,5307582,5307582,5307582,5307582,5307582,5307582,5765273,5307582,5307582,6219658,5103367,3654601,3654601,3654601,3654601,5103367,5103367,5103367,5103367,6644697,3665661,3303253,2410049,2116346]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453926,73453926,73453926,73453926,73453926,73453926,73453926,67795989,73453926,73453926,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,107343770,118769445,159592557,179897305],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3676180,3303253,2411294,2116346]⟩,
⟨66736,121052318498,18860902715,128310011,3036123,94698049,4185199,[73453927,73453927,73453927,73453927,73453927,73453927,73453927,67795989,73453927,73453927,63546279,76956848,105951815,105951815,105951815,105951815,76956849,76956849,76956849,76956849,60353500,107343771,118769445,159592557,179897305],[5460443,5460443,5460443,5460443,5460443,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3676180,3303253,2411294,2116346]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772,116263772,116263772,116263772,116263772,116263772,116263772,107308320,116263772,116263772,89222161,87986220,148761661,148761661,148761661,148761661,87986220,87986220,87986220,87986220,68549854,113779224,117014470,161182312,179897305],[3373411,3373411,3373411,3373411,3373411,3373411,3373411,3677413,3373411,3373411,4461779,4524205,2591663,2591663,2591663,2591663,4524205,4524205,4524205,4524205,5865454,3452416,3352392,2384819,2116346]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592,116489592,116489592,116489592,116489592,116489592,116489592,108768140,117845422,117845422,90170781,87986220,150343311,150343311,150343311,150343311,87986220,87986220,87986220,87986220,68852676,114016988,117076367,161241047,179897305],[3367088,3367088,3367088,3367088,3367088,3367088,3367088,3626654,3329125,3329125,4413866,4524205,2565324,2565324,2565324,2565324,4524205,4524205,4524205,4524205,5837967,3444149,3350659,2383841,2116346]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686,108170686,108170686,108170686,108170686,108170686,108170686,99838620,108170686,108170686,84368205,87986220,140668575,140668575,140668575,140668575,87986220,87986220,87986220,87986220,67000355,112562619,116576689,160881773,179897305],[3647428,3647428,3647428,3647428,3647428,3647428,3647428,3967888,3647428,3647428,4730256,4524205,2759750,2759750,2759750,2759750,4524205,4524205,4524205,4524205,6006101,3494718,3364649,2389824,2116346]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336,127240336,127240336,127240336,127240336,127240336,127240336,117439392,127240336,127240336,95805530,87986220,159738225,159738225,159738225,159738225,87986220,87986220,87986220,87986220,70651422,115429292,118769445,161589930,179897305],[3066073,3066073,3066073,3066073,3066073,3066073,3066073,3340494,3066073,3066073,4138381,4524205,2408868,2408868,2408868,2408868,4524205,4524205,4524205,4524205,5683540,3396776,3303253,2378031,2116346]⟩,
⟨51784,104634224238,12539291313,0,0,0,0,[117160142,117160142,117160142,117160142,117160142,117160142,117160142,108135645,117160142,117160142,89759773,94698049,149658031,149658031,149658031,149658031,94698049,94698049,94698049,94698049,68721472,113913972,117736701,161215599,179897305],[3348313,3348313,3348313,3348313,3348313,3348313,3348313,3648646,3348313,3348313,4434625,4185199,2576736,2576736,2576736,2576736,4185199,4185199,4185199,4185199,5849876,3447731,3332170,2384265,2116346]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299,115173299,115173299,115173299,115173299,115173299,115173299,106519812,127240336,127240336,109767061,87986220,165271414,165271414,165271414,165271414,87986220,87986220,87986220,87986220,75108275,116715575,116715575,162454376,179897305],[3403943,3403943,3403943,3403943,3403943,3403943,3403943,3704830,3066073,3066073,3591921,4524205,2316722,2316722,2316722,2316722,4524205,4524205,4524205,4524205,5332362,3360761,3360761,2363635,2116346]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392,120829392,120829392,120829392,120829392,120829392,120829392,111522264,120829392,120829392,91960464,87986221,153327281,153327281,153327281,153327281,87986221,87986221,87986221,87986221,69423985,114465557,118265893,161351858,179897305],[3245576,3245576,3245576,3245576,3245576,3245576,3245576,3530892,3245576,3245576,4323471,4524205,2515631,2515631,2515631,2515631,4524205,4524205,4524205,4524205,5786110,3428552,3317353,2381996,2116346]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876,134333876,134333876,134333876,134333876,134333876,134333876,123986537,134333876,134333876,100059992,91762637,166831765,166831765,166831765,166831765,91762637,91762637,91762637,91762637,72009548,116495639,120007468,161853350,179897305],[2898863,2898863,2898863,2898863,2898863,2898863,2898863,3157178,2898863,2898863,3958530,4333463,2290737,2290737,2290737,2290737,4333463,4333463,4333463,4333463,5575424,3366919,3268589,2373644,2116346]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585,130519585,130519585,130519585,130519585,130519585,130519585,120466049,130519585,130519585,97772310,89732007,163017473,163017473,163017473,163017473,89732007,89732007,89732007,89732007,71279265,115922250,119341766,161711706,179897305],[2982626,2982626,2982626,2982626,2982626,2982626,2982626,3255749,2982626,2982626,4055239,4436027,2354258,2354258,2354258,2354258,4436027,4436027,4436027,4436027,5633559,3382973,3287229,2376003,2116346]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155,141239155,141239155,141239155,141239155,141239155,141239155,130359923,141239155,141239155,104201542,110145735,173737043,173737043,173737043,173737043,110145735,110145735,110145735,110145735,73331629,117533685,125123391,162109780,179897305],[2747220,2747220,2747220,2747220,2747220,2747220,2747220,2986132,2747220,2747220,3785437,3578754,2190751,2190751,2190751,2190751,3578754,3578754,3578754,3578754,5470178,3337854,3125346,2369374,2116346]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793,113414793,113414793,113414793,113414793,113414793,113414793,103936882,113414793,113414793,87513441,87986221,145912682,145912682,145912682,145912682,87986220,87986221,87986221,87986221,68004390,113350947,116439323,161076515,179897305],[3465088,3465088,3465088,3465088,3465088,3465088,3465088,3794640,3465088,3465088,4548084,4524205,2644588,2644588,2644588,2644588,4524205,4524205,4524205,4524205,5914966,3467308,3368495,2386581,2116346]⟩]
private theorem success : checkAll pk2_29_13_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_8_0 lg mn ≤ 108184352481125147 := by decide +kernel
theorem cert : Cert pk2_29_13_8_0 ![5000000000000,1490000000000,0,0] 108184352481125147 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_8_0 108184352481125147 ≤ 110584164014146973 := by decide +kernel
end pk2_29_13_8_0_v

namespace pk2_29_16_0_0_v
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
![1270690248259,26882655514,7103894969,0],
![2712709676,65118785488,1859521731,610146326],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973598,243449195002,72786985221,371534526],
![4480587730519,146924353187,0,1198478989],
![42336613645762,0,0,159090973],
![0,894319424880,28811356951,0],
![21289806247147,0,26279784682,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935941047732,114563855757,19823862346,449869578]
  | some i => match i.val with
    | 1 => ![440665989387,116750052667,19853882814,406539280]
    | 3 => ![440665989387,116750052667,19853882814,406539280]
    | 4 => ![440665989387,116750052667,19853882814,406539280]
    | 5 => ![1874323920174,114027033570,19823862346,456138529]
    | 7 => ![1890443861896,114027033570,19823862346,451623830]
    | 9 => ![1726910828407,114027033570,21020303462,497423709]
    | 10 => ![2051107051763,116232945096,20525335502,424585224]
    | 12 => ![1987386802989,115309453772,23145080080,429103491]
    | 13 => ![2458748813712,114080026097,19823862346,449869578]
    | 15 => ![1968840368284,115040665483,19823862346,449869578]
    | 16 => ![2275491208715,120021716373,22770364008,371191531]
    | 17 => ![2125075293904,117304959858,21265518872,398863222]
    | 18 => ![2449103305209,123458822223,28583005343,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,123213798,119726616,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,116696752892,19843875872,135946601,2863447,100334165,3946940,[80772199,80772199,80772199,80772199,80772199,80772198,80772199,80772199,80772199,80772199,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,123213798,119726616,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,116696752892,19843875872,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,123213798,119726616,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2498629,2186703]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,153361249,103503336,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,77574937,123213798,119726616,156398788,174072210],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,2515065,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5161731,3178814,3276453,2464480,2186703]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,154147314,103503336,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,77825867,123213798,119726616,156447458,174072210],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,2501975,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5144373,3178814,3276453,2463670,2186703]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,146172903,105235633,202498859,202498859,202498859,202498859,105235633,105235633,105235633,105235633,75280246,123213799,121136879,155953712,174072210],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,2638873,3749481,1843360,1843360,1843360,1843360,3749481,3749481,3749481,3749481,5320466,3178814,3236967,2471892,2186703]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619601,161981780,106025487,199155982,199155982,199155982,199155982,106025487,106025487,106025487,106025487,80326816,124064718,120553453,156932539,174072210],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2371505,3722018,1883736,1883736,1883736,1883736,3722018,3722018,3722018,3722018,4971370,3154989,3253302,2455592,2186703]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,158874566,115445983,216851237,216851237,216851237,216851237,115445983,115445983,115445983,115445983,79334919,124488666,123641776,156740152,174072210],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2423251,3396308,1723531,1723531,1723531,1723531,3396308,3396308,3396308,3396308,5039984,3143118,3166831,2458796,2186703]⟩,
⟨46746,114027927428,7948159370,0,0,0,0,[128185038,128185038,128185038,128185038,128185038,128185038,128185038,128185038,128185038,128185038,181859745,103503336,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,86672336,123213798,119726616,158163308,174072210],[3039622,3039622,3039622,3039622,3039622,3039622,3039622,3039622,3039622,3039622,2092643,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,4593215,3178814,3276453,2435095,2186703]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,157970190,103503336,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,79046221,123213798,119726616,156684156,174072210],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2438311,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5059955,3178814,3276453,2459728,2186703]⟩,
⟨48940,119966944847,9248530741,0,0,0,0,[153784110,153784110,153784110,153784110,153784110,153784110,153784110,153784110,153784110,153784110,172923486,114098680,214320492,202924354,214320492,214320492,114098680,114098680,114098680,114098680,83819669,126788441,123200089,157610009,174072210],[2508023,2508023,2508023,2508023,2508023,2508023,2508023,2508023,2508023,2508023,2200577,3441308,1744372,1838221,1744372,1744372,3441308,3441308,3441308,3441308,4762880,3078726,3179198,2444310,2186703]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,165588722,108686821,202924354,204154974,204154974,204154974,108686821,108686821,108686821,108686821,81478237,124962596,121425918,157155867,174072210],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2311438,3629482,1838221,1828087,1828087,1828087,3629482,3629482,3629482,3629482,4902139,3129849,3228874,2451872,2186703]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,181389383,134998067,251394156,251394156,251394156,251394156,134998067,134998067,134998067,134998067,86522185,131554356,130051539,158134185,174072210],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2098324,2884277,1441315,1441315,1441315,1441315,2884277,2884277,2884277,2884277,4602146,2959902,2992904,2435580,2186703]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,156365898,103503336,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,78534092,123213798,119726616,156584825,174072210],[2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2465028,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5095381,3178814,3276453,2461382,2186703]⟩]
private theorem success : checkAll pk2_29_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_16_0_0 lg mn ≤ 116927059396680037 := by decide +kernel
theorem cert : Cert pk2_29_16_0_0 ![5000000000000,1490000000000,0,0] 116927059396680037 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_16_0_0 116927059396680037 ≤ 119412849781603803 := by decide +kernel
end pk2_29_16_0_0_v

namespace pk2_29_16_16_0_v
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
![1270690248259,91951348822,7103894969,0],
![2712698628,50092180,1859521731,610146326],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![27122,991,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973597,243449195002,0,371534526],
![4480587730519,146924353187,72786985221,1198478989],
![40248199498351,0,0,159090973],
![0,707221174672,23613346748,0],
![20480071087437,189684632546,25207760360,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935941063718,114563855757,19823862371,449869578]
  | some i => match i.val with
    | 1 => ![440666000436,116750052667,19853882814,406539280]
    | 3 => ![440666000436,116750052667,19853882814,406539280]
    | 4 => ![440666000436,116750052667,19853882814,406539132]
    | 5 => ![1874323936160,114027033570,19823862371,456138529]
    | 7 => ![1890443877882,114027033570,19823862371,451623830]
    | 9 => ![1726910839455,114027033570,21032910942,497423709]
    | 10 => ![2051107067748,116232945096,20525335527,424585224]
    | 12 => ![1987386814037,115309453772,23145063938,429103491]
    | 13 => ![2458748829697,114080026097,19823862371,449869578]
    | 15 => ![1968840384270,115040665483,19823862371,449869578]
    | 16 => ![2275491224700,120021716373,22770364008,371191531]
    | 17 => ![2125075309889,117304959858,21265518897,398863222]
    | 18 => ![2449103316257,123458822223,28582989202,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002778,123213798,119726616,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,116696752892,19843875872,135946601,2863447,100334165,3946940,[80772199,80772199,80772199,80772198,80772199,80772199,80772199,80772199,80772199,80772199,120242924,91016966,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002779,123213799,119726616,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,116696752892,19843875872,135946601,2863447,100334165,3946940,[80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,120242924,91016966,166649050,166649050,166649050,166649050,91016967,91016967,91016966,91016966,67002779,123213798,119726616,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2603635,2286179]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,153361249,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77574937,123213798,119726616,150093361,167105505],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,2515065,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5161731,3178814,3276453,2569486,2286179]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,154147314,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77825867,123213798,119726616,150142031,167105505],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,2501975,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5144373,3178814,3276453,2568676,2286179]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,146172903,105235633,202586354,202586354,202586354,202586354,105235633,105235633,105235633,105235633,75280246,123213798,121152150,149648285,167105505],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,2638873,3749481,1842303,1842303,1842303,1842303,3749481,3749481,3749481,3749481,5320466,3178814,3236539,2576898,2286179]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619601,138619601,138619600,138619600,138619601,138619601,138619601,138619601,161981780,106025487,199155982,199155982,199155982,199155982,106025487,106025487,106025487,106025487,80326816,124064718,120553453,150627112,167105505],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2371505,3722018,1883736,1883736,1883736,1883736,3722018,3722018,3722018,3722018,4971370,3154989,3253302,2560598,2286179]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,158874566,115445983,216851237,216851237,216851237,216851237,115445983,115445983,115445983,115445983,79334919,124488666,123641776,150434725,167105505],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2423251,3396308,1723531,1723531,1723531,1723531,3396308,3396308,3396308,3396308,5039984,3143118,3166831,2563801,2286179]⟩,
⟨46746,114027927428,7948159370,0,0,0,0,[128185038,128185038,128185038,128185038,128185038,128185038,128185038,128185038,128185038,128185038,181859745,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,86672336,123213798,119726616,151857881,167105505],[3039622,3039622,3039622,3039622,3039622,3039622,3039622,3039622,3039622,3039622,2092643,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,4593215,3178814,3276453,2540101,2286179]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793,133059792,133059792,133059793,133059793,133059793,133059793,133059793,133059793,133059793,157970190,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,79046221,123213798,119726616,150378729,167105505],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2438311,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5059955,3178814,3276453,2564734,2286179]⟩,
⟨48940,119966944847,9248530741,0,0,0,0,[153784110,153784110,153784110,153784110,153784110,153784110,153784110,153784110,153784110,153784110,172923486,114098680,202924354,214320492,214320492,214320492,114098680,114098680,114098680,114098680,83819669,126788441,123200089,151304582,167105505],[2508023,2508023,2508023,2508023,2508023,2508023,2508023,2508023,2508023,2508023,2200577,3441308,1838221,1744372,1744372,1744372,3441308,3441308,3441308,3441308,4762880,3078726,3179198,2549315,2286179]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618593,143618593,143618593,143618593,143618593,165588722,108686821,204154974,204154974,204154974,204154974,108686821,108686821,108686821,108686821,81478237,124962596,121425918,150850440,167105505],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2311438,3629482,1828087,1828087,1828087,1828087,3629482,3629482,3629482,3629482,4902139,3129849,3228874,2556878,2286179]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,181389383,134998067,250671240,251394156,250671240,202924354,134998067,134998067,134998067,134998067,86522185,131554356,130051539,151828758,167105505],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2098324,2884277,1445019,1441315,1445019,1838221,2884277,2884277,2884277,2884277,4602146,2959902,2992904,2540586,2286179]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,130836345,156365898,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,78534092,123213798,119726616,150279398,167105505],[2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2975669,2465028,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5095381,3178814,3276453,2566388,2286179]⟩]
private theorem success : checkAll pk2_29_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_16_16_0 lg mn ≤ 114864188808947838 := by decide +kernel
theorem cert : Cert pk2_29_16_16_0 ![5000000000000,1490000000000,0,0] 114864188808947838 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_16_16_0 114864188808947838 ≤ 117371933592034629 := by decide +kernel
end pk2_29_16_16_0_v

namespace pk2_29_17_0_0_v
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
![1270690248259,21733581679,8947822429,0],
![2712736797,70879193080,0,610688308],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973597,390373548187,0,1569907970],
![4480587730519,0,72786985221,0],
![42336613645762,0,0,159090973],
![0,690798784270,51245516602,0],
![21289806220026,203520640610,3845625030,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1813259249218,113374324173,19839456618,473240222]
  | some i => match i.val with
    | 1 => ![440665989389,116680954273,19869477084,406539280]
    | 3 => ![440665989389,116680954273,19869477084,406539280]
    | 4 => ![440665989389,116680954273,19869477084,406539280]
    | 5 => ![1874323920175,113890715493,19839456618,456138529]
    | 7 => ![1890443861897,114027033570,19839456618,451623830]
    | 9 => ![1726910828408,113374324173,21749040258,497422904]
    | 10 => ![2051107051764,116232945096,20525335659,424585308]
    | 12 => ![1987386802990,115309453772,23145079400,429103491]
    | 13 => ![2037652017605,114096391316,19839456618,449327596]
    | 15 => ![1968840368285,115040665483,19839456618,449327596]
    | 16 => ![2275906593025,120029937545,22774519309,371122385]
    | 17 => ![2125075293905,117304959858,21265519029,398863090]
    | 18 => ![2449103305210,123458822223,28583005511,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002778,123213798,119726616,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002779,123213798,119726616,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016967,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002779,123213798,119726616,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2498629,2186703]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,153361249,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77574937,123213798,119726616,156398788,174072210],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,2515065,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5161731,3178814,3276453,2464480,2186703]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,154147314,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77825867,123213798,119726616,156447458,174072210],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,2501975,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5144373,3178814,3276453,2463670,2186703]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,146172903,105235633,202586354,202586354,202586354,202586354,105235633,105235633,105235633,105235633,75280246,123213799,121977862,155953712,174072210],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,2638873,3749481,1842303,1842303,1842303,1842303,3749481,3749481,3749481,3749481,5320466,3178814,3213419,2471892,2186703]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619601,161981780,105969418,199050663,199050663,199050663,199050663,105969418,105969418,105969418,105969418,80326816,124045802,120535072,156932539,174072210],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2371505,3723967,1885008,1885008,1885008,1885008,3723967,3723967,3723967,3723967,4971370,3155518,3253817,2455592,2186703]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,158874566,115389913,216745918,216745918,216745918,216745918,115389913,115389913,115389913,115389913,79334919,125137531,123623394,156740152,174072210],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2423251,3397878,1724399,1724399,1724399,1724399,3397878,3397878,3397878,3397878,5039984,3124951,3167346,2458796,2186703]⟩,
⟨46746,114044285285,7944632776,0,0,0,0,[128315826,128315826,128315826,128315826,128315826,128315826,128315826,128315826,128315826,128315826,161325673,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,80117371,123213798,119726616,156891915,174072210],[3035960,3035960,3035960,3035960,3035960,3035960,3035960,3035960,3035960,3035960,2382432,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,4985858,3178814,3276453,2456268,2186703]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792,133059792,133059793,133059793,133059793,133059793,133059793,133059793,133059793,133059793,157970190,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,79046221,123213798,119726616,156684156,174072210],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2438311,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5059955,3178814,3276453,2459728,2186703]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,170456466,114057551,214243237,214243237,214243237,214243237,114057551,114057551,114057551,114057551,83826133,126774565,123186606,157611262,174072210],[2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2230374,3442739,1745008,1745008,1745008,1745008,3442739,3442739,3442739,3442739,4762496,3079115,3179575,2444289,2186703]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618593,143618593,143618593,143618593,143618593,165588722,108630752,204049655,204049655,204049655,204049655,108630752,108630752,108630752,108630752,81478237,124943679,121407537,157155867,174072210],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2311438,3631431,1828954,1828954,1828954,1828954,3631431,3631431,3631431,3631431,4902139,3130378,3229388,2451872,2186703]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,181389383,134941997,251394156,250671240,250671240,251394156,134941997,134941997,134941997,134941997,86522185,132008791,130033158,158134185,174072210],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2098324,2885508,1441315,1445019,1445019,1441315,2885508,2885508,2885508,2885508,4602146,2949922,2993308,2435580,2186703]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,150383529,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,76624378,123213798,119726616,156214419,174072210],[3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,2564654,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5227486,3178814,3276453,2467551,2186703]⟩]
private theorem success : checkAll pk2_29_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_0_0 lg mn ≤ 116020924014927070 := by decide +kernel
theorem cert : Cert pk2_29_17_0_0 ![5000000000000,1490000000000,0,0] 116020924014927070 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_0_0 116020924014927070 ≤ 118435765336147782 := by decide +kernel
end pk2_29_17_0_0_v

namespace pk2_29_17_16_0_v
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
![1270690248259,26866025114,7088166077,0],
![2712698629,65746749645,1859656353,610688308],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973598,242865583999,72786985221,1569907970],
![4480587730519,147507964189,0,0],
![0,0,0,159090973],
![40248199498351,894319424880,45066966869,0],
![20480071114558,2627758970,3754140238,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1813259265201,113374324173,19839456642,473240222]
  | some i => match i.val with
    | 1 => ![440666000434,116680954273,19869477084,406539280]
    | 3 => ![440666000434,116680954273,19869477084,406539280]
    | 4 => ![440666000434,116680954273,19869477084,406539280]
    | 5 => ![1874323936159,113890715493,19839456642,456138529]
    | 7 => ![1890443877881,114027033570,19839456642,451623830]
    | 9 => ![1726910839454,113374324173,21048505213,497422904]
    | 10 => ![2051107067747,116232945096,20525335683,424585308]
    | 12 => ![1987386814036,115309453772,23145063257,429103491]
    | 13 => ![2458730281992,114096391316,19839456642,449327596]
    | 15 => ![1968840384269,115040665483,19839456642,449327596]
    | 16 => ![2275906604071,120029937545,22774519308,371122385]
    | 17 => ![2125075309888,117304959858,21265519053,398863090]
    | 18 => ![2449103316256,123458822223,28582989369,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,123213798,119726616,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,116627685582,19859463127,135946601,2863447,100334165,3946940,[80772199,80772199,80772199,80772198,80772199,80772199,80772199,80772199,80772199,80772199,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,123213798,119726616,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,123213798,119726616,148042798,167105505],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2603635,2286179]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672093,126672093,126672093,126672093,126672093,153361249,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77574937,123213798,119726616,150093361,167105505],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,2515065,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5161731,3178814,3276453,2569486,2286179]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,154147314,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77825867,123213798,119726616,150142031,167105505],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,2501975,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5144373,3178814,3276453,2568676,2286179]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,146172903,105235633,202586354,202586354,202586354,202586354,105235633,105235633,105235633,105235633,75280246,123213799,121152150,149648285,167105505],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,2638873,3749481,1842303,1842303,1842303,1842303,3749481,3749481,3749481,3749481,5320466,3178814,3236539,2576898,2286179]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619601,138619600,138619600,138619600,138619600,138619600,161981780,105969418,170456466,199050663,199050663,199050663,105969418,105969418,105969418,105969418,80326816,124045802,120535072,150627112,167105505],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2371505,3723967,2230374,1885008,1885008,1885008,3723967,3723967,3723967,3723967,4971370,3155518,3253817,2560598,2286179]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,158874566,115389913,216745918,216745918,216745918,216745918,115389913,115389913,115389913,115389913,79334919,125137531,123623394,150434725,167105505],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2423251,3397878,1724399,1724399,1724399,1724399,3397878,3397878,3397878,3397878,5039984,3124951,3167346,2563801,2286179]⟩,
⟨46746,114044285285,7944632776,0,0,0,0,[128315826,128315826,128315826,128315826,128315826,128315826,128315826,128315826,128315826,128315826,181858836,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,86672045,123213798,119726616,151857825,167105505],[3035960,3035960,3035960,3035960,3035960,3035960,3035960,3035960,3035960,3035960,2092654,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,4593233,3178814,3276453,2540102,2286179]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,133059792,157970190,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,79046221,123213798,119726616,150378729,167105505],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2438311,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5059955,3178814,3276453,2564734,2286179]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,172943736,114057551,214243237,214243237,214243237,214243237,114057551,114057551,114057551,114057551,83826133,126774565,123186606,151305835,167105505],[2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2200332,3442739,1745008,1745008,1745008,1745008,3442739,3442739,3442739,3442739,4762496,3079115,3179575,2549295,2286179]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618593,165588722,108630752,204049655,204049655,204049655,204049655,108630752,108630752,108630752,108630752,81478237,124943679,121407537,150850440,167105505],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2311438,3631431,1828954,1828954,1828954,1828954,3631431,3631431,3631431,3631431,4902139,3130378,3229388,2556878,2286179]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,181389383,134941997,251394156,251394156,202924354,251394156,134941997,134941997,134941997,134941997,86522185,132008791,130033158,151828758,167105505],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2098324,2885508,1441315,1441315,1838221,1441315,2885508,2885508,2885508,2885508,4602146,2949922,2993308,2540586,2286179]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,150383529,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,76624378,123213798,119726616,149908992,167105505],[3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,2564654,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5227486,3178814,3276453,2572557,2286179]⟩]
private theorem success : checkAll pk2_29_17_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_16_0 lg mn ≤ 113958258364484113 := by decide +kernel
theorem cert : Cert pk2_29_17_16_0 ![5000000000000,1490000000000,0,0] 113958258364484113 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_16_0 113958258364484113 ≤ 116395054153548106 := by decide +kernel
end pk2_29_17_16_0_v

namespace pk2_29_17_1_0_v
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
![1270690248259,26882655514,7103894969,0],
![2712709676,65118785488,1859521731,610146326],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973598,243449195002,72786985221,1570013514],
![4480587730519,146924353187,0,0],
![42336613645762,0,0,159090973],
![0,894319424880,28811356951,0],
![21289806247147,0,26279784682,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1677124072588,114027033570,19823862346,513198810]
  | some i => match i.val with
    | 1 => ![440665989387,116750052667,19853882814,406539280]
    | 3 => ![440665989387,116750052667,19853882814,406539280]
    | 4 => ![440665989387,116750052667,19853882814,406539280]
    | 5 => ![1874323920174,114027033570,19823862346,456138529]
    | 7 => ![1890443861896,114027033570,19823862346,451623830]
    | 9 => ![1726910828407,114027033570,21739410110,497422904]
    | 10 => ![2051107051763,116232945096,20525335502,424585224]
    | 12 => ![1987386802989,115309453772,23145080080,429103491]
    | 13 => ![2458748813712,114080026097,19823862346,449869578]
    | 15 => ![1968840368284,115040665483,19823862346,449869578]
    | 16 => ![2275491208715,120021716373,22770364008,371191531]
    | 17 => ![2125075293904,117304959858,21265518872,398863222]
    | 18 => ![2449103305209,123458822223,28583005343,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,123213798,119726616,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,116696752892,19843875872,135946601,2863447,100334165,3946940,[80772199,80772199,80772199,80772199,80772199,80772198,80772199,80772199,80772199,80772199,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,123213798,119726616,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,116696752892,19843875872,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,123213798,119726616,154348225,174072210],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2498629,2186703]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672092,153361249,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77574937,123213798,119726616,156398788,174072210],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,2515065,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5161731,3178814,3276453,2464480,2186703]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,127761528,154147314,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77825867,123213798,119726616,156447458,174072210],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,2501975,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5144373,3178814,3276453,2463670,2186703]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,146172903,105235633,202586354,202586354,202586354,202586354,105235633,105235633,105235633,105235633,75280246,123213798,121984892,155953712,174072210],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,2638873,3749481,1842303,1842303,1842303,1842303,3749481,3749481,3749481,3749481,5320466,3178814,3213223,2471892,2186703]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,138619600,161981780,106025487,199155982,199155982,199155982,199155982,106025487,106025487,106025487,106025487,80326816,124064718,120553453,156932539,174072210],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2371505,3722018,1883736,1883736,1883736,1883736,3722018,3722018,3722018,3722018,4971370,3154989,3253302,2455592,2186703]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,158874566,115445983,216851237,216851237,216851237,216851237,115445983,115445983,115445983,115445983,79334919,124488666,123641776,156740152,174072210],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2423251,3396308,1723531,1723531,1723531,1723531,3396308,3396308,3396308,3396308,5039984,3143118,3166831,2458796,2186703]⟩,
⟨46746,114027927428,7948159370,0,0,0,0,[128185038,128185038,128185038,128185038,128185038,128185038,128185038,128185038,128185038,128185038,181859745,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,86672336,123213798,119726616,158163308,174072210],[3039622,3039622,3039622,3039622,3039622,3039622,3039622,3039622,3039622,3039622,2092643,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,4593215,3178814,3276453,2435095,2186703]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792,133059792,133059792,133059792,133059792,133059793,133059792,133059792,133059792,133059793,157970190,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,79046221,123213798,119726616,156684156,174072210],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2438311,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5059955,3178814,3276453,2459728,2186703]⟩,
⟨48940,119966944847,9248530741,0,0,0,0,[153784110,153784110,153784110,153784110,153784110,153784110,153784110,153784110,153784110,153784110,172923486,114098680,214320492,202924354,202924354,214320492,114098680,114098680,114098680,114098680,83819669,126788441,123200089,157610009,174072210],[2508023,2508023,2508023,2508023,2508023,2508023,2508023,2508023,2508023,2508023,2200577,3441308,1744372,1838221,1838221,1744372,3441308,3441308,3441308,3441308,4762880,3078726,3179198,2444310,2186703]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618593,143618593,143618593,143618592,143618592,143618592,143618592,143618592,143618592,165588722,108686821,204154974,204154974,204154974,204154974,108686821,108686821,108686821,108686821,81478237,124962596,121425918,157155867,174072210],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2311438,3629482,1828087,1828087,1828087,1828087,3629482,3629482,3629482,3629482,4902139,3129849,3228874,2451872,2186703]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,181389383,134998067,251394156,250671240,251394156,251394156,134998067,134998067,134998067,134998067,86522185,131554356,130051539,158134185,174072210],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2098324,2884277,1441315,1445019,1441315,1441315,2884277,2884277,2884277,2884277,4602146,2959902,2992904,2435580,2186703]⟩,
⟨45067,113974958739,10048144943,0,0,0,0,[113344761,113344761,113344761,113344761,113344761,113344761,113344761,113344761,113344761,113344761,143745129,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,74505242,123213798,119726616,155803394,174072210],[3467523,3467523,3467523,3467523,3467523,3467523,3467523,3467523,3467523,3467523,2692188,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5376752,3178814,3276453,2474396,2186703]⟩]
private theorem success : checkAll pk2_29_17_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_1_0 lg mn ≤ 115978567404945183 := by decide +kernel
theorem cert : Cert pk2_29_17_1_0 ![5000000000000,1490000000000,0,0] 115978567404945183 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_1_0 115978567404945183 ≤ 118363925296027926 := by decide +kernel
end pk2_29_17_1_0_v

namespace pk2_29_1_0_0_v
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
![1270690248259,21733581679,4047890308,0],
![2712970603,70879192089,4899932122,610688308],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973597,426637905230,0,370992544],
![6102981255730,0,76072567970,1106961523],
![42451190241639,0,0,159090973],
![0,858055067835,28800949651,0],
![21976075618938,0,28247195258,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1813259052404,113374324173,19839456091,473240222]
  | some i => match i.val with
    | 1 => ![440665755582,116680954273,19869477084,406539132]
    | 3 => ![440665755582,116680954273,19869477084,406539280]
    | 4 => ![440665755582,116680954273,19869477084,406539280]
    | 5 => ![1874324054570,113890715493,19839456091,456138529]
    | 7 => ![1890443996293,114027033570,19839456091,451623830]
    | 9 => ![1726910994782,113374324173,21749053945,497423710]
    | 10 => ![2051107186158,116232945096,20525335132,424585308]
    | 12 => ![1987386969364,115309453772,23145093087,429103491]
    | 13 => ![2037652151999,114096391316,19839456091,449327596]
    | 15 => ![1968840502679,115040665483,19839456091,449327596]
    | 16 => ![2275906359219,120029937545,22774530166,371122385]
    | 17 => ![2125075428300,117304959858,21265519402,398863217]
    | 18 => ![2449103148584,123458822223,28583019198,342272643]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,80772199,120242924,91016967,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002779,127199362,123599381,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,127199362,123599381,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,116627685582,19859463127,135946600,2863447,100334165,3946940,[80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002778,127199362,123599381,159592557,179897305],[4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092,126672092,126672092,126672092,126672092,126672092,126672092,126672093,126672093,126672092,153361249,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77574937,127199362,123599381,161643121,179897305],[3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,3081984,2515065,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5161731,3067220,3168018,2377145,2116346]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761529,127761529,127761528,127761529,127761529,127761528,127761529,127761528,127761528,127761528,154147314,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77825867,127199362,123599381,161691791,179897305],[3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,3051480,2501975,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5144373,3067220,3168018,2376335,2116346]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,116709502,146172903,105235633,202586354,202586354,202586354,202586354,105235633,105235633,105235633,105235633,75280246,127199362,125850627,161198045,179897305],[3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,3360931,2638873,3749481,1842303,1842303,1842303,1842303,3749481,3749481,3749481,3749481,5320466,3067220,3104984,2384557,2116346]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619601,138619600,138619600,138619600,138619601,138619601,138619600,138619600,138619600,138619600,161981780,105969418,199050663,199050663,199050663,199050663,105969418,105969418,105969418,105969418,80326816,128031366,124407837,162176872,179897305],[2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2804747,2371505,3723967,1885008,1885008,1885008,1885008,3723967,3723967,3723967,3723967,4971370,3043925,3145382,2368256,2116346]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,134313199,158874566,115389913,216745918,216745918,216745918,216745918,115389913,115389913,115389913,115389913,79334919,129597362,127496159,161984485,179897305],[2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2899317,2423251,3397878,1724399,1724399,1724399,1724399,3397878,3397878,3397878,3397878,5039984,3002878,3058910,2371460,2116346]⟩,
⟨46746,114044285285,7944632776,0,0,0,0,[128315826,128315826,128315826,128315826,128315826,128315826,128315826,128315826,128315826,128315826,161325673,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,80117371,127199362,123599381,162136248,179897305],[3035960,3035960,3035960,3035960,3035960,3035960,3035960,3035960,3035960,3035960,2382432,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,4985858,3067220,3168018,2368933,2116346]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793,133059792,133059793,133059793,133059793,133059793,133059792,133059792,133059792,133059792,157970190,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,79046221,127199362,123599381,161928489,179897305],[2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2926842,2438311,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5059955,3067220,3168018,2372393,2116346]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,153812175,172943736,114057551,214243237,214243237,214243237,214243237,114057551,114057551,114057551,114057551,83826133,130760129,127059371,162855595,179897305],[2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2507556,2200332,3442739,1745008,1745008,1745008,1745008,3442739,3442739,3442739,3442739,4762496,2977343,3071140,2356953,2116346]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,143618592,165588722,108630752,204049655,204049655,204049655,202924354,108630752,108630752,108630752,108630752,81478237,128929243,125280302,162400200,179897305],[2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2694967,2311438,3631431,1828954,1828954,1828954,1838221,3631431,3631431,3631431,3631431,4902139,3018785,3120953,2364537,2116346]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,165517305,181389383,134941997,202924354,250671240,202924354,250671240,134941997,134941997,134941997,134941997,86522185,136358229,133905923,163378518,179897305],[2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2312627,2098324,2885508,1838221,1445019,1838221,1445019,2885508,2885508,2885508,2885508,4602146,2854407,2908261,2348245,2116346]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,122545161,150383529,103503336,194418429,170456466,194418429,194418429,103503336,103503336,103503336,103503336,76624378,127199362,123599381,161458751,179897305],[3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,3197535,2564654,3812967,1940957,2230374,1940957,1940957,3812967,3812967,3812967,3812967,5227486,3067220,3168018,2380215,2116346]⟩]
private theorem success : checkAll pk2_29_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_1_0_0 lg mn ≤ 118114535522034072 := by decide +kernel
theorem cert : Cert pk2_29_1_0_0 ![5000000000000,1490000000000,0,0] 118114535522034072 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_1_0_0 118114535522034072 ≤ 120505276575885078 := by decide +kernel
end pk2_29_1_0_0_v
end
end Band78A1.Early80

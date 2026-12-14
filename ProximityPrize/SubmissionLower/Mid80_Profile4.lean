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

section Prof_pk1_18_2_0_0
def pk1_18_2_0_0 : Profile := ⟨HS176, ML350, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_18_2_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML348).getD i (fun _ => 0)
private theorem pk1_18_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_0_0.cutWeight 0) i k = pk1_18_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_18_2_0_0.cutWeight 0) pk1_18_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_2_0_0_seedLimit_eq : pk1_18_2_0_0.seedLimit = (64611861172199225193866799 / 51789224758161800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_0_0.cutWeight 0) pk1_18_2_0_0.history pk1_18_2_0_0_seedTab pk1_18_2_0_0_seedRun]; decide +kernel
private def pk1_18_2_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML349).getD i (fun _ => 0)
private theorem pk1_18_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_0_0.cutWeight 2) i k = pk1_18_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_18_2_0_0.cutWeight 2) pk1_18_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_2_0_0_pointLimit_eq : pk1_18_2_0_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_0_0.cutWeight 2) (fun _ => pk1_18_2_0_0.initialMass) pk1_18_2_0_0_pointTab pk1_18_2_0_0_pointRun]; decide +kernel
theorem pk1_18_2_0_0_valid : pk1_18_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_18_2_0_0 W121 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_2_0_0

section Prof_pk1_18_2_2_0
def pk1_18_2_2_0 : Profile := ⟨HS177, ML353, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_18_2_2_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML351).getD i (fun _ => 0)
private theorem pk1_18_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_2_0.cutWeight 0) i k = pk1_18_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_18_2_2_0.cutWeight 0) pk1_18_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_2_2_0_seedLimit_eq : pk1_18_2_2_0.seedLimit = (60324123767520408638423199 / 51789224758161800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_2_0.cutWeight 0) pk1_18_2_2_0.history pk1_18_2_2_0_seedTab pk1_18_2_2_0_seedRun]; decide +kernel
private def pk1_18_2_2_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML352).getD i (fun _ => 0)
private theorem pk1_18_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_2_0.cutWeight 2) i k = pk1_18_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_18_2_2_0.cutWeight 2) pk1_18_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_2_2_0_pointLimit_eq : pk1_18_2_2_0.pointLimit = 536880655489 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_2_0.cutWeight 2) (fun _ => pk1_18_2_2_0.initialMass) pk1_18_2_2_0_pointTab pk1_18_2_2_0_pointRun]; decide +kernel
theorem pk1_18_2_2_0_valid : pk1_18_2_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_18_2_2_0 W122 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_2_2_0

section Prof_pk1_22_18_0_0
def pk1_22_18_0_0 : Profile := ⟨HS178, ML356, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_22_18_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML354).getD i (fun _ => 0)
private theorem pk1_22_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_18_0_0.cutWeight 0) i k = pk1_22_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_22_18_0_0.cutWeight 0) pk1_22_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_22_18_0_0_seedLimit_eq : pk1_22_18_0_0.seedLimit = (64139196152125077427686731 / 51789224758161800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_22_18_0_0.cutWeight 0) pk1_22_18_0_0.history pk1_22_18_0_0_seedTab pk1_22_18_0_0_seedRun]; decide +kernel
private def pk1_22_18_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML355).getD i (fun _ => 0)
private theorem pk1_22_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_18_0_0.cutWeight 2) i k = pk1_22_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_22_18_0_0.cutWeight 2) pk1_22_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_22_18_0_0_pointLimit_eq : pk1_22_18_0_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_22_18_0_0.cutWeight 2) (fun _ => pk1_22_18_0_0.initialMass) pk1_22_18_0_0_pointTab pk1_22_18_0_0_pointRun]; decide +kernel
theorem pk1_22_18_0_0_valid : pk1_22_18_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_22_18_0_0 W123 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_22_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_22_18_0_0

section Prof_pk1_22_22_4_0
def pk1_22_22_4_0 : Profile := ⟨HS179, ML359, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_22_22_4_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML357).getD i (fun _ => 0)
private theorem pk1_22_22_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_22_4_0.cutWeight 0) i k = pk1_22_22_4_0_seedTab i k := running_eq_table_fast 25 (pk1_22_22_4_0.cutWeight 0) pk1_22_22_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_22_22_4_0_seedLimit_eq : pk1_22_22_4_0.seedLimit = (244400309998609677392477797 / 199758438352909800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_22_22_4_0.cutWeight 0) pk1_22_22_4_0.history pk1_22_22_4_0_seedTab pk1_22_22_4_0_seedRun]; decide +kernel
private def pk1_22_22_4_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML358).getD i (fun _ => 0)
private theorem pk1_22_22_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_22_4_0.cutWeight 2) i k = pk1_22_22_4_0_pointTab i k := running_eq_table_fast 25 (pk1_22_22_4_0.cutWeight 2) pk1_22_22_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_22_22_4_0_pointLimit_eq : pk1_22_22_4_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_22_22_4_0.cutWeight 2) (fun _ => pk1_22_22_4_0.initialMass) pk1_22_22_4_0_pointTab pk1_22_22_4_0_pointRun]; decide +kernel
theorem pk1_22_22_4_0_valid : pk1_22_22_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_22_22_4_0 W124 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_22_22_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_22_22_4_0

section Prof_pk1_26_10_0_0
def pk1_26_10_0_0 : Profile := ⟨HS180, ML360, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_26_10_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML143).getD i (fun _ => 0)
private theorem pk1_26_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_0_0.cutWeight 0) i k = pk1_26_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_0_0.cutWeight 0) pk1_26_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_0_0_seedLimit_eq : pk1_26_10_0_0.seedLimit = (4620750446796779444508 / 3851072632225 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_0_0.cutWeight 0) pk1_26_10_0_0.history pk1_26_10_0_0_seedTab pk1_26_10_0_0_seedRun]; decide +kernel
private def pk1_26_10_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML144).getD i (fun _ => 0)
private theorem pk1_26_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_0_0.cutWeight 2) i k = pk1_26_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_0_0.cutWeight 2) pk1_26_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_0_0_pointLimit_eq : pk1_26_10_0_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_0_0.cutWeight 2) (fun _ => pk1_26_10_0_0.initialMass) pk1_26_10_0_0_pointTab pk1_26_10_0_0_pointRun]; decide +kernel
theorem pk1_26_10_0_0_valid : pk1_26_10_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_10_0_0 W125 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_10_0_0

section Prof_pk1_26_10_2_0
def pk1_26_10_2_0 : Profile := ⟨HS181, ML361, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_26_10_2_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML140).getD i (fun _ => 0)
private theorem pk1_26_10_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_2_0.cutWeight 0) i k = pk1_26_10_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_2_0.cutWeight 0) pk1_26_10_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_2_0_seedLimit_eq : pk1_26_10_2_0.seedLimit = (4301912150791513490058 / 3851072632225 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_2_0.cutWeight 0) pk1_26_10_2_0.history pk1_26_10_2_0_seedTab pk1_26_10_2_0_seedRun]; decide +kernel
private def pk1_26_10_2_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML141).getD i (fun _ => 0)
private theorem pk1_26_10_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_2_0.cutWeight 2) i k = pk1_26_10_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_2_0.cutWeight 2) pk1_26_10_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_2_0_pointLimit_eq : pk1_26_10_2_0.pointLimit = 536880655489 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_2_0.cutWeight 2) (fun _ => pk1_26_10_2_0.initialMass) pk1_26_10_2_0_pointTab pk1_26_10_2_0_pointRun]; decide +kernel
theorem pk1_26_10_2_0_valid : pk1_26_10_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_10_2_0 W126 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_10_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_10_2_0

section Prof_pk1_26_10_8_0
def pk1_26_10_8_0 : Profile := ⟨HS182, ML362, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_26_10_8_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML143).getD i (fun _ => 0)
private theorem pk1_26_10_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_8_0.cutWeight 0) i k = pk1_26_10_8_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_8_0.cutWeight 0) pk1_26_10_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_8_0_seedLimit_eq : pk1_26_10_8_0.seedLimit = (356234772178648816977523 / 305004952472220 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_8_0.cutWeight 0) pk1_26_10_8_0.history pk1_26_10_8_0_seedTab pk1_26_10_8_0_seedRun]; decide +kernel
private def pk1_26_10_8_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML144).getD i (fun _ => 0)
private theorem pk1_26_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_8_0.cutWeight 2) i k = pk1_26_10_8_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_8_0.cutWeight 2) pk1_26_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_8_0_pointLimit_eq : pk1_26_10_8_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_8_0.cutWeight 2) (fun _ => pk1_26_10_8_0.initialMass) pk1_26_10_8_0_pointTab pk1_26_10_8_0_pointRun]; decide +kernel
theorem pk1_26_10_8_0_valid : pk1_26_10_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_10_8_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_10_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_10_8_0

section Prof_pk1_26_18_0_0
def pk1_26_18_0_0 : Profile := ⟨HS183, ML365, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_26_18_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML363).getD i (fun _ => 0)
private theorem pk1_26_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_0_0.cutWeight 0) i k = pk1_26_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_0_0.cutWeight 0) pk1_26_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_0_0_seedLimit_eq : pk1_26_18_0_0.seedLimit = (31561800983424774302566967 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_0_0.cutWeight 0) pk1_26_18_0_0.history pk1_26_18_0_0_seedTab pk1_26_18_0_0_seedRun]; decide +kernel
private def pk1_26_18_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML364).getD i (fun _ => 0)
private theorem pk1_26_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_0_0.cutWeight 2) i k = pk1_26_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_0_0.cutWeight 2) pk1_26_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_0_0_pointLimit_eq : pk1_26_18_0_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_0_0.cutWeight 2) (fun _ => pk1_26_18_0_0.initialMass) pk1_26_18_0_0_pointTab pk1_26_18_0_0_pointRun]; decide +kernel
theorem pk1_26_18_0_0_valid : pk1_26_18_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_0_0 W127 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_0_0

section Prof_pk1_26_18_16_0
def pk1_26_18_16_0 : Profile := ⟨HS184, ML368, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_26_18_16_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML366).getD i (fun _ => 0)
private theorem pk1_26_18_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_16_0.cutWeight 0) i k = pk1_26_18_16_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_16_0.cutWeight 0) pk1_26_18_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_16_0_seedLimit_eq : pk1_26_18_16_0.seedLimit = (31561800983424774302566967 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_16_0.cutWeight 0) pk1_26_18_16_0.history pk1_26_18_16_0_seedTab pk1_26_18_16_0_seedRun]; decide +kernel
private def pk1_26_18_16_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML367).getD i (fun _ => 0)
private theorem pk1_26_18_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_16_0.cutWeight 2) i k = pk1_26_18_16_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_16_0.cutWeight 2) pk1_26_18_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_16_0_pointLimit_eq : pk1_26_18_16_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_16_0.cutWeight 2) (fun _ => pk1_26_18_16_0.initialMass) pk1_26_18_16_0_pointTab pk1_26_18_16_0_pointRun]; decide +kernel
theorem pk1_26_18_16_0_valid : pk1_26_18_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_16_0 W128 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_16_0

section Prof_pk1_26_18_18_0
def pk1_26_18_18_0 : Profile := ⟨HS185, ML371, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_26_18_18_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML369).getD i (fun _ => 0)
private theorem pk1_26_18_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_18_0.cutWeight 0) i k = pk1_26_18_18_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_18_0.cutWeight 0) pk1_26_18_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_18_0_seedLimit_eq : pk1_26_18_18_0.seedLimit = (29416656927901344961027367 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_18_0.cutWeight 0) pk1_26_18_18_0.history pk1_26_18_18_0_seedTab pk1_26_18_18_0_seedRun]; decide +kernel
private def pk1_26_18_18_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML370).getD i (fun _ => 0)
private theorem pk1_26_18_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_18_0.cutWeight 2) i k = pk1_26_18_18_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_18_0.cutWeight 2) pk1_26_18_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_18_0_pointLimit_eq : pk1_26_18_18_0.pointLimit = 536880655489 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_18_0.cutWeight 2) (fun _ => pk1_26_18_18_0.initialMass) pk1_26_18_18_0_pointTab pk1_26_18_18_0_pointRun]; decide +kernel
theorem pk1_26_18_18_0_valid : pk1_26_18_18_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_18_0 W129 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_18_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_18_0

section Prof_pk1_26_18_2_0
def pk1_26_18_2_0 : Profile := ⟨HS186, ML374, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_26_18_2_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML372).getD i (fun _ => 0)
private theorem pk1_26_18_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_2_0.cutWeight 0) i k = pk1_26_18_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_2_0.cutWeight 0) pk1_26_18_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_2_0_seedLimit_eq : pk1_26_18_2_0.seedLimit = (29416656927901344961027367 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_2_0.cutWeight 0) pk1_26_18_2_0.history pk1_26_18_2_0_seedTab pk1_26_18_2_0_seedRun]; decide +kernel
private def pk1_26_18_2_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML373).getD i (fun _ => 0)
private theorem pk1_26_18_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_2_0.cutWeight 2) i k = pk1_26_18_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_2_0.cutWeight 2) pk1_26_18_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_2_0_pointLimit_eq : pk1_26_18_2_0.pointLimit = 536880655489 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_2_0.cutWeight 2) (fun _ => pk1_26_18_2_0.initialMass) pk1_26_18_2_0_pointTab pk1_26_18_2_0_pointRun]; decide +kernel
theorem pk1_26_18_2_0_valid : pk1_26_18_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_2_0 W130 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_2_0

section Prof_pk1_26_26_10_0
def pk1_26_26_10_0 : Profile := ⟨HS187, ML375, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_26_26_10_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML179).getD i (fun _ => 0)
private theorem pk1_26_26_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_10_0.cutWeight 0) i k = pk1_26_26_10_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_10_0.cutWeight 0) pk1_26_26_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_10_0_seedLimit_eq : pk1_26_26_10_0.seedLimit = (3306690908294950135915231 / 3050049524722200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_10_0.cutWeight 0) pk1_26_26_10_0.history pk1_26_26_10_0_seedTab pk1_26_26_10_0_seedRun]; decide +kernel
private def pk1_26_26_10_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML180).getD i (fun _ => 0)
private theorem pk1_26_26_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_10_0.cutWeight 2) i k = pk1_26_26_10_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_10_0.cutWeight 2) pk1_26_26_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_10_0_pointLimit_eq : pk1_26_26_10_0.pointLimit = 536880655489 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_10_0.cutWeight 2) (fun _ => pk1_26_26_10_0.initialMass) pk1_26_26_10_0_pointTab pk1_26_26_10_0_pointRun]; decide +kernel
theorem pk1_26_26_10_0_valid : pk1_26_26_10_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_10_0 W64 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_10_0

section Prof_pk1_26_26_18_0
def pk1_26_26_18_0 : Profile := ⟨HS188, ML376, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_26_26_18_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML182).getD i (fun _ => 0)
private theorem pk1_26_26_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_18_0.cutWeight 0) i k = pk1_26_26_18_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_18_0.cutWeight 0) pk1_26_26_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_18_0_seedLimit_eq : pk1_26_26_18_0.seedLimit = (34383611518904154405963 / 30808581057800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_18_0.cutWeight 0) pk1_26_26_18_0.history pk1_26_26_18_0_seedTab pk1_26_26_18_0_seedRun]; decide +kernel
private def pk1_26_26_18_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML183).getD i (fun _ => 0)
private theorem pk1_26_26_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_18_0.cutWeight 2) i k = pk1_26_26_18_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_18_0.cutWeight 2) pk1_26_26_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_18_0_pointLimit_eq : pk1_26_26_18_0.pointLimit = 536880655489 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_18_0.cutWeight 2) (fun _ => pk1_26_26_18_0.initialMass) pk1_26_26_18_0_pointTab pk1_26_26_18_0_pointRun]; decide +kernel
theorem pk1_26_26_18_0_valid : pk1_26_26_18_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_18_0 W65 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_18_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_18_0

section Prof_pk1_26_26_24_0
def pk1_26_26_24_0 : Profile := ⟨HS189, ML377, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_26_26_24_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML173).getD i (fun _ => 0)
private theorem pk1_26_26_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_24_0.cutWeight 0) i k = pk1_26_26_24_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_24_0.cutWeight 0) pk1_26_26_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_24_0_seedLimit_eq : pk1_26_26_24_0.seedLimit = (3559210838731120771839631 / 3050049524722200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_24_0.cutWeight 0) pk1_26_26_24_0.history pk1_26_26_24_0_seedTab pk1_26_26_24_0_seedRun]; decide +kernel
private def pk1_26_26_24_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML174).getD i (fun _ => 0)
private theorem pk1_26_26_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_24_0.cutWeight 2) i k = pk1_26_26_24_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_24_0.cutWeight 2) pk1_26_26_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_24_0_pointLimit_eq : pk1_26_26_24_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_24_0.cutWeight 2) (fun _ => pk1_26_26_24_0.initialMass) pk1_26_26_24_0_pointTab pk1_26_26_24_0_pointRun]; decide +kernel
theorem pk1_26_26_24_0_valid : pk1_26_26_24_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_24_0 W62 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_24_0

section Prof_pk1_26_26_2_0
def pk1_26_26_2_0 : Profile := ⟨HS190, ML378, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_26_26_2_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML179).getD i (fun _ => 0)
private theorem pk1_26_26_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_2_0.cutWeight 0) i k = pk1_26_26_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_2_0.cutWeight 0) pk1_26_26_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_2_0_seedLimit_eq : pk1_26_26_2_0.seedLimit = (34383611518904154405963 / 30808581057800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_2_0.cutWeight 0) pk1_26_26_2_0.history pk1_26_26_2_0_seedTab pk1_26_26_2_0_seedRun]; decide +kernel
private def pk1_26_26_2_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML180).getD i (fun _ => 0)
private theorem pk1_26_26_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_2_0.cutWeight 2) i k = pk1_26_26_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_2_0.cutWeight 2) pk1_26_26_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_2_0_pointLimit_eq : pk1_26_26_2_0.pointLimit = 536880655489 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_2_0.cutWeight 2) (fun _ => pk1_26_26_2_0.initialMass) pk1_26_26_2_0_pointTab pk1_26_26_2_0_pointRun]; decide +kernel
theorem pk1_26_26_2_0_valid : pk1_26_26_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_2_0 W66 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_2_0

section Prof_pk1_26_26_8_0
def pk1_26_26_8_0 : Profile := ⟨HS191, ML379, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_26_26_8_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML176).getD i (fun _ => 0)
private theorem pk1_26_26_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_8_0.cutWeight 0) i k = pk1_26_26_8_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_8_0.cutWeight 0) pk1_26_26_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_8_0_seedLimit_eq : pk1_26_26_8_0.seedLimit = (3559210838731120771839631 / 3050049524722200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_8_0.cutWeight 0) pk1_26_26_8_0.history pk1_26_26_8_0_seedTab pk1_26_26_8_0_seedRun]; decide +kernel
private def pk1_26_26_8_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML177).getD i (fun _ => 0)
private theorem pk1_26_26_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_8_0.cutWeight 2) i k = pk1_26_26_8_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_8_0.cutWeight 2) pk1_26_26_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_8_0_pointLimit_eq : pk1_26_26_8_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_8_0.cutWeight 2) (fun _ => pk1_26_26_8_0.initialMass) pk1_26_26_8_0_pointTab pk1_26_26_8_0_pointRun]; decide +kernel
theorem pk1_26_26_8_0_valid : pk1_26_26_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_8_0 W131 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_8_0

section Prof_pk1_26_2_0_0
def pk1_26_2_0_0 : Profile := ⟨HS192, ML380, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_26_2_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML136).getD i (fun _ => 0)
private theorem pk1_26_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_2_0_0.cutWeight 0) i k = pk1_26_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_2_0_0.cutWeight 0) pk1_26_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_2_0_0_seedLimit_eq : pk1_26_2_0_0.seedLimit = (7897112161637920802065577 / 6477504167402450 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_2_0_0.cutWeight 0) pk1_26_2_0_0.history pk1_26_2_0_0_seedTab pk1_26_2_0_0_seedRun]; decide +kernel
private def pk1_26_2_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML137).getD i (fun _ => 0)
private theorem pk1_26_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_2_0_0.cutWeight 2) i k = pk1_26_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_2_0_0.cutWeight 2) pk1_26_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_2_0_0_pointLimit_eq : pk1_26_2_0_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_2_0_0.cutWeight 2) (fun _ => pk1_26_2_0_0.initialMass) pk1_26_2_0_0_pointTab pk1_26_2_0_0_pointRun]; decide +kernel
theorem pk1_26_2_0_0_valid : pk1_26_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_2_0_0 W45 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_2_0_0

section Prof_pk1_2_2_0_0
def pk1_2_2_0_0 : Profile := ⟨HS193, ML383, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk1_2_2_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML381).getD i (fun _ => 0)
private theorem pk1_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 0) i k = pk1_2_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_2_0_0_seedLimit_eq : pk1_2_2_0_0.seedLimit = (64704578982472656665307111 / 51789224758161800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0.history pk1_2_2_0_0_seedTab pk1_2_2_0_0_seedRun]; decide +kernel
private def pk1_2_2_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML382).getD i (fun _ => 0)
private theorem pk1_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 2) i k = pk1_2_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_2_2_0_0.cutWeight 2) pk1_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_2_0_0_pointLimit_eq : pk1_2_2_0_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_0_0.cutWeight 2) (fun _ => pk1_2_2_0_0.initialMass) pk1_2_2_0_0_pointTab pk1_2_2_0_0_pointRun]; decide +kernel
theorem pk1_2_2_0_0_valid : pk1_2_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_2_2_0_0 W132 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_2_0_0

section Prof_pk1_2_2_2_0
def pk1_2_2_2_0 : Profile := ⟨HS194, ML386, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk1_2_2_2_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML384).getD i (fun _ => 0)
private theorem pk1_2_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 0) i k = pk1_2_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_2_2_0_seedLimit_eq : pk1_2_2_2_0.seedLimit = (60416841577793840109863511 / 51789224758161800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0.history pk1_2_2_2_0_seedTab pk1_2_2_2_0_seedRun]; decide +kernel
private def pk1_2_2_2_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML385).getD i (fun _ => 0)
private theorem pk1_2_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 2) i k = pk1_2_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_2_2_2_0.cutWeight 2) pk1_2_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_2_2_0_pointLimit_eq : pk1_2_2_2_0.pointLimit = 536880655489 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_2_0.cutWeight 2) (fun _ => pk1_2_2_2_0.initialMass) pk1_2_2_2_0_pointTab pk1_2_2_2_0_pointRun]; decide +kernel
theorem pk1_2_2_2_0_valid : pk1_2_2_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_2_2_2_0 W133 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_2_2_0

section Prof_pk1_30_10_0_0
def pk1_30_10_0_0 : Profile := ⟨HS195, ML387, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_30_10_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML212).getD i (fun _ => 0)
private theorem pk1_30_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_0_0.cutWeight 0) i k = pk1_30_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_0_0.cutWeight 0) pk1_30_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_0_0_seedLimit_eq : pk1_30_10_0_0.seedLimit = (36670048921606359950261 / 30808581057800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_0_0.cutWeight 0) pk1_30_10_0_0.history pk1_30_10_0_0_seedTab pk1_30_10_0_0_seedRun]; decide +kernel
private def pk1_30_10_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML213).getD i (fun _ => 0)
private theorem pk1_30_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_0_0.cutWeight 2) i k = pk1_30_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_0_0.cutWeight 2) pk1_30_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_0_0_pointLimit_eq : pk1_30_10_0_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_0_0.cutWeight 2) (fun _ => pk1_30_10_0_0.initialMass) pk1_30_10_0_0_pointTab pk1_30_10_0_0_pointRun]; decide +kernel
theorem pk1_30_10_0_0_valid : pk1_30_10_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_0_0 W76 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_0_0

section Prof_pk1_30_10_10_0
def pk1_30_10_10_0 : Profile := ⟨HS196, ML390, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_30_10_10_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML388).getD i (fun _ => 0)
private theorem pk1_30_10_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_10_0.cutWeight 0) i k = pk1_30_10_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_10_0.cutWeight 0) pk1_30_10_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_10_0_seedLimit_eq : pk1_30_10_10_0.seedLimit = (1636975750684229463713717 / 1525024762361100 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_10_0.cutWeight 0) pk1_30_10_10_0.history pk1_30_10_10_0_seedTab pk1_30_10_10_0_seedRun]; decide +kernel
private def pk1_30_10_10_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML389).getD i (fun _ => 0)
private theorem pk1_30_10_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_10_0.cutWeight 2) i k = pk1_30_10_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_10_0.cutWeight 2) pk1_30_10_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_10_0_pointLimit_eq : pk1_30_10_10_0.pointLimit = 536880655489 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_10_0.cutWeight 2) (fun _ => pk1_30_10_10_0.initialMass) pk1_30_10_10_0_pointTab pk1_30_10_10_0_pointRun]; decide +kernel
theorem pk1_30_10_10_0_valid : pk1_30_10_10_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_10_0 W134 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_10_0

section Prof_pk1_30_10_2_0
def pk1_30_10_2_0 : Profile := ⟨HS197, ML393, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_30_10_2_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML391).getD i (fun _ => 0)
private theorem pk1_30_10_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_2_0.cutWeight 0) i k = pk1_30_10_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_2_0.cutWeight 0) pk1_30_10_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_2_0_seedLimit_eq : pk1_30_10_2_0.seedLimit = (694093240204685449189 / 628746552200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_2_0.cutWeight 0) pk1_30_10_2_0.history pk1_30_10_2_0_seedTab pk1_30_10_2_0_seedRun]; decide +kernel
private def pk1_30_10_2_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML392).getD i (fun _ => 0)
private theorem pk1_30_10_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_2_0.cutWeight 2) i k = pk1_30_10_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_2_0.cutWeight 2) pk1_30_10_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_2_0_pointLimit_eq : pk1_30_10_2_0.pointLimit = 536880655489 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_2_0.cutWeight 2) (fun _ => pk1_30_10_2_0.initialMass) pk1_30_10_2_0_pointTab pk1_30_10_2_0_pointRun]; decide +kernel
theorem pk1_30_10_2_0_valid : pk1_30_10_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_2_0 W135 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_2_0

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

section Prof_pk1_30_10_8_0
def pk1_30_10_8_0 : Profile := ⟨HS198, ML394, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_30_10_8_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML216).getD i (fun _ => 0)
private theorem pk1_30_10_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_8_0.cutWeight 0) i k = pk1_30_10_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_8_0.cutWeight 0) pk1_30_10_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_8_0_seedLimit_eq : pk1_30_10_8_0.seedLimit = (1768620018187279724243717 / 1525024762361100 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_8_0.cutWeight 0) pk1_30_10_8_0.history pk1_30_10_8_0_seedTab pk1_30_10_8_0_seedRun]; decide +kernel
private def pk1_30_10_8_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML217).getD i (fun _ => 0)
private theorem pk1_30_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_8_0.cutWeight 2) i k = pk1_30_10_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_8_0.cutWeight 2) pk1_30_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_8_0_pointLimit_eq : pk1_30_10_8_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_8_0.cutWeight 2) (fun _ => pk1_30_10_8_0.initialMass) pk1_30_10_8_0_pointTab pk1_30_10_8_0_pointRun]; decide +kernel
theorem pk1_30_10_8_0_valid : pk1_30_10_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_8_0 W77 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_8_0

section Prof_pk1_30_12_12_0
def pk1_30_12_12_0 : Profile := ⟨HS199, ML397, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_30_12_12_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML395).getD i (fun _ => 0)
private theorem pk1_30_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_12_12_0.cutWeight 0) i k = pk1_30_12_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_12_12_0.cutWeight 0) pk1_30_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_12_12_0_seedLimit_eq : pk1_30_12_12_0.seedLimit = (4179145684441000323881 / 3395231381880 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_12_12_0.cutWeight 0) pk1_30_12_12_0.history pk1_30_12_12_0_seedTab pk1_30_12_12_0_seedRun]; decide +kernel
private def pk1_30_12_12_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML396).getD i (fun _ => 0)
private theorem pk1_30_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_12_12_0.cutWeight 2) i k = pk1_30_12_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_12_12_0.cutWeight 2) pk1_30_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_12_12_0_pointLimit_eq : pk1_30_12_12_0.pointLimit = 588308643089 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_12_12_0.cutWeight 2) (fun _ => pk1_30_12_12_0.initialMass) pk1_30_12_12_0_pointTab pk1_30_12_12_0_pointRun]; decide +kernel
theorem pk1_30_12_12_0_valid : pk1_30_12_12_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_12_12_0 W136 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_12_12_0

section Prof_pk1_30_14_12_0
def pk1_30_14_12_0 : Profile := ⟨HS200, ML400, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_30_14_12_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML398).getD i (fun _ => 0)
private theorem pk1_30_14_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_12_0.cutWeight 0) i k = pk1_30_14_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_12_0.cutWeight 0) pk1_30_14_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_12_0_seedLimit_eq : pk1_30_14_12_0.seedLimit = (297917695797077057837 / 261171644760 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_12_0.cutWeight 0) pk1_30_14_12_0.history pk1_30_14_12_0_seedTab pk1_30_14_12_0_seedRun]; decide +kernel
private def pk1_30_14_12_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML399).getD i (fun _ => 0)
private theorem pk1_30_14_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_12_0.cutWeight 2) i k = pk1_30_14_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_12_0.cutWeight 2) pk1_30_14_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_12_0_pointLimit_eq : pk1_30_14_12_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_12_0.cutWeight 2) (fun _ => pk1_30_14_12_0.initialMass) pk1_30_14_12_0_pointTab pk1_30_14_12_0_pointRun]; decide +kernel
theorem pk1_30_14_12_0_valid : pk1_30_14_12_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_14_12_0 W137 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_14_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_14_12_0

section Prof_pk1_30_14_4_0
def pk1_30_14_4_0 : Profile := ⟨HS201, ML403, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_30_14_4_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML401).getD i (fun _ => 0)
private theorem pk1_30_14_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_4_0.cutWeight 0) i k = pk1_30_14_4_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_4_0.cutWeight 0) pk1_30_14_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_4_0_seedLimit_eq : pk1_30_14_4_0.seedLimit = (975797372023277621106949 / 831831688560600 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_4_0.cutWeight 0) pk1_30_14_4_0.history pk1_30_14_4_0_seedTab pk1_30_14_4_0_seedRun]; decide +kernel
private def pk1_30_14_4_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML402).getD i (fun _ => 0)
private theorem pk1_30_14_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_4_0.cutWeight 2) i k = pk1_30_14_4_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_4_0.cutWeight 2) pk1_30_14_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_4_0_pointLimit_eq : pk1_30_14_4_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_4_0.cutWeight 2) (fun _ => pk1_30_14_4_0.initialMass) pk1_30_14_4_0_pointTab pk1_30_14_4_0_pointRun]; decide +kernel
theorem pk1_30_14_4_0_valid : pk1_30_14_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_14_4_0 W138 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_14_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_14_4_0

section Prof_pk1_30_14_8_0
def pk1_30_14_8_0 : Profile := ⟨HS202, ML406, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_30_14_8_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML404).getD i (fun _ => 0)
private theorem pk1_30_14_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_8_0.cutWeight 0) i k = pk1_30_14_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_8_0.cutWeight 0) pk1_30_14_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_8_0_seedLimit_eq : pk1_30_14_8_0.seedLimit = (479129472271629145373941 / 415915844280300 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_8_0.cutWeight 0) pk1_30_14_8_0.history pk1_30_14_8_0_seedTab pk1_30_14_8_0_seedRun]; decide +kernel
private def pk1_30_14_8_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML405).getD i (fun _ => 0)
private theorem pk1_30_14_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_8_0.cutWeight 2) i k = pk1_30_14_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_8_0.cutWeight 2) pk1_30_14_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_8_0_pointLimit_eq : pk1_30_14_8_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_8_0.cutWeight 2) (fun _ => pk1_30_14_8_0.initialMass) pk1_30_14_8_0_pointTab pk1_30_14_8_0_pointRun]; decide +kernel
theorem pk1_30_14_8_0_valid : pk1_30_14_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_14_8_0 W139 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_14_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_14_8_0

section Prof_pk1_30_18_0_0
def pk1_30_18_0_0 : Profile := ⟨HS203, ML407, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_18_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML237).getD i (fun _ => 0)
private theorem pk1_30_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_0_0.cutWeight 0) i k = pk1_30_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_0_0.cutWeight 0) pk1_30_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_0_0_seedLimit_eq : pk1_30_18_0_0.seedLimit = (783799388652156769805644 / 647750416740245 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_0_0.cutWeight 0) pk1_30_18_0_0.history pk1_30_18_0_0_seedTab pk1_30_18_0_0_seedRun]; decide +kernel
private def pk1_30_18_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML238).getD i (fun _ => 0)
private theorem pk1_30_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_0_0.cutWeight 2) i k = pk1_30_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_0_0.cutWeight 2) pk1_30_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_0_0_pointLimit_eq : pk1_30_18_0_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_0_0.cutWeight 2) (fun _ => pk1_30_18_0_0.initialMass) pk1_30_18_0_0_pointTab pk1_30_18_0_0_pointRun]; decide +kernel
theorem pk1_30_18_0_0_valid : pk1_30_18_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_18_0_0 W84 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_18_0_0

section Prof_pk1_30_18_16_0
def pk1_30_18_16_0 : Profile := ⟨HS204, ML408, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_30_18_16_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML240).getD i (fun _ => 0)
private theorem pk1_30_18_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_16_0.cutWeight 0) i k = pk1_30_18_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_16_0.cutWeight 0) pk1_30_18_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_16_0_seedLimit_eq : pk1_30_18_16_0.seedLimit = (783799388652156769805644 / 647750416740245 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_16_0.cutWeight 0) pk1_30_18_16_0.history pk1_30_18_16_0_seedTab pk1_30_18_16_0_seedRun]; decide +kernel
private def pk1_30_18_16_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML241).getD i (fun _ => 0)
private theorem pk1_30_18_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_16_0.cutWeight 2) i k = pk1_30_18_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_16_0.cutWeight 2) pk1_30_18_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_16_0_pointLimit_eq : pk1_30_18_16_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_16_0.cutWeight 2) (fun _ => pk1_30_18_16_0.initialMass) pk1_30_18_16_0_pointTab pk1_30_18_16_0_pointRun]; decide +kernel
theorem pk1_30_18_16_0_valid : pk1_30_18_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_18_16_0 W85 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_18_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_18_16_0

section Prof_pk1_30_18_2_0
def pk1_30_18_2_0 : Profile := ⟨HS205, ML409, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_18_2_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML245).getD i (fun _ => 0)
private theorem pk1_30_18_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_2_0.cutWeight 0) i k = pk1_30_18_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_2_0.cutWeight 0) pk1_30_18_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_2_0_seedLimit_eq : pk1_30_18_2_0.seedLimit = (727883818465255118742144 / 647750416740245 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_2_0.cutWeight 0) pk1_30_18_2_0.history pk1_30_18_2_0_seedTab pk1_30_18_2_0_seedRun]; decide +kernel
private def pk1_30_18_2_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML246).getD i (fun _ => 0)
private theorem pk1_30_18_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_2_0.cutWeight 2) i k = pk1_30_18_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_2_0.cutWeight 2) pk1_30_18_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_2_0_pointLimit_eq : pk1_30_18_2_0.pointLimit = 536880655489 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_2_0.cutWeight 2) (fun _ => pk1_30_18_2_0.initialMass) pk1_30_18_2_0_pointTab pk1_30_18_2_0_pointRun]; decide +kernel
theorem pk1_30_18_2_0_valid : pk1_30_18_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_18_2_0 W86 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_18_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_18_2_0

section Prof_pk1_30_22_16_0
def pk1_30_22_16_0 : Profile := ⟨HS206, ML412, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_30_22_16_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML410).getD i (fun _ => 0)
private theorem pk1_30_22_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_22_16_0.cutWeight 0) i k = pk1_30_22_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_22_16_0.cutWeight 0) pk1_30_22_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_22_16_0_seedLimit_eq : pk1_30_22_16_0.seedLimit = (105248402075100697096007734 / 87446306259933075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_22_16_0.cutWeight 0) pk1_30_22_16_0.history pk1_30_22_16_0_seedTab pk1_30_22_16_0_seedRun]; decide +kernel
private def pk1_30_22_16_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML411).getD i (fun _ => 0)
private theorem pk1_30_22_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_22_16_0.cutWeight 2) i k = pk1_30_22_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_22_16_0.cutWeight 2) pk1_30_22_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_22_16_0_pointLimit_eq : pk1_30_22_16_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_22_16_0.cutWeight 2) (fun _ => pk1_30_22_16_0.initialMass) pk1_30_22_16_0_pointTab pk1_30_22_16_0_pointRun]; decide +kernel
theorem pk1_30_22_16_0_valid : pk1_30_22_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_22_16_0 W140 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_22_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_22_16_0

section Prof_pk1_30_24_0_0
def pk1_30_24_0_0 : Profile := ⟨HS207, ML413, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_24_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML254).getD i (fun _ => 0)
private theorem pk1_30_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_24_0_0.cutWeight 0) i k = pk1_30_24_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_24_0_0.cutWeight 0) pk1_30_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_24_0_0_seedLimit_eq : pk1_30_24_0_0.seedLimit = (985085053385307802394 / 770214526445 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_24_0_0.cutWeight 0) pk1_30_24_0_0.history pk1_30_24_0_0_seedTab pk1_30_24_0_0_seedRun]; decide +kernel
private def pk1_30_24_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML255).getD i (fun _ => 0)
private theorem pk1_30_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_24_0_0.cutWeight 2) i k = pk1_30_24_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_24_0_0.cutWeight 2) pk1_30_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_24_0_0_pointLimit_eq : pk1_30_24_0_0.pointLimit = 588308643089 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_24_0_0.cutWeight 2) (fun _ => pk1_30_24_0_0.initialMass) pk1_30_24_0_0_pointTab pk1_30_24_0_0_pointRun]; decide +kernel
theorem pk1_30_24_0_0_valid : pk1_30_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_24_0_0 W141 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_24_0_0

section Prof_pk1_30_26_0_0
def pk1_30_26_0_0 : Profile := ⟨HS208, ML416, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_26_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML414).getD i (fun _ => 0)
private theorem pk1_30_26_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_0_0.cutWeight 0) i k = pk1_30_26_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_0_0.cutWeight 0) pk1_30_26_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_0_0_seedLimit_eq : pk1_30_26_0_0.seedLimit = (915959080854460160894 / 770214526445 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_0_0.cutWeight 0) pk1_30_26_0_0.history pk1_30_26_0_0_seedTab pk1_30_26_0_0_seedRun]; decide +kernel
private def pk1_30_26_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML415).getD i (fun _ => 0)
private theorem pk1_30_26_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_0_0.cutWeight 2) i k = pk1_30_26_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_0_0.cutWeight 2) pk1_30_26_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_0_0_pointLimit_eq : pk1_30_26_0_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_0_0.cutWeight 2) (fun _ => pk1_30_26_0_0.initialMass) pk1_30_26_0_0_pointTab pk1_30_26_0_0_pointRun]; decide +kernel
theorem pk1_30_26_0_0_valid : pk1_30_26_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_0_0 W142 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_0_0

section Prof_pk1_30_26_10_0
def pk1_30_26_10_0 : Profile := ⟨HS209, ML419, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_26_10_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML417).getD i (fun _ => 0)
private theorem pk1_30_26_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_10_0.cutWeight 0) i k = pk1_30_26_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_10_0.cutWeight 0) pk1_30_26_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_10_0_seedLimit_eq : pk1_30_26_10_0.seedLimit = (654162923662618305898367 / 610009904944440 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_10_0.cutWeight 0) pk1_30_26_10_0.history pk1_30_26_10_0_seedTab pk1_30_26_10_0_seedRun]; decide +kernel
private def pk1_30_26_10_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML418).getD i (fun _ => 0)
private theorem pk1_30_26_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_10_0.cutWeight 2) i k = pk1_30_26_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_10_0.cutWeight 2) pk1_30_26_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_10_0_pointLimit_eq : pk1_30_26_10_0.pointLimit = 536880655489 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_10_0.cutWeight 2) (fun _ => pk1_30_26_10_0.initialMass) pk1_30_26_10_0_pointTab pk1_30_26_10_0_pointRun]; decide +kernel
theorem pk1_30_26_10_0_valid : pk1_30_26_10_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_10_0 W143 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_10_0

section Prof_pk1_30_26_16_0
def pk1_30_26_16_0 : Profile := ⟨HS210, ML422, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_30_26_16_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML420).getD i (fun _ => 0)
private theorem pk1_30_26_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_16_0.cutWeight 0) i k = pk1_30_26_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_16_0.cutWeight 0) pk1_30_26_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_16_0_seedLimit_eq : pk1_30_26_16_0.seedLimit = (915959080854460160894 / 770214526445 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_16_0.cutWeight 0) pk1_30_26_16_0.history pk1_30_26_16_0_seedTab pk1_30_26_16_0_seedRun]; decide +kernel
private def pk1_30_26_16_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML421).getD i (fun _ => 0)
private theorem pk1_30_26_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_16_0.cutWeight 2) i k = pk1_30_26_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_16_0.cutWeight 2) pk1_30_26_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_16_0_pointLimit_eq : pk1_30_26_16_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_16_0.cutWeight 2) (fun _ => pk1_30_26_16_0.initialMass) pk1_30_26_16_0_pointTab pk1_30_26_16_0_pointRun]; decide +kernel
theorem pk1_30_26_16_0_valid : pk1_30_26_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_16_0 W144 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_16_0

section Prof_pk1_30_26_24_0
def pk1_30_26_24_0 : Profile := ⟨HS211, ML423, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_30_26_24_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML261).getD i (fun _ => 0)
private theorem pk1_30_26_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_24_0.cutWeight 0) i k = pk1_30_26_24_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_24_0.cutWeight 0) pk1_30_26_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_24_0_seedLimit_eq : pk1_30_26_24_0.seedLimit = (706820630663838410110367 / 610009904944440 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_24_0.cutWeight 0) pk1_30_26_24_0.history pk1_30_26_24_0_seedTab pk1_30_26_24_0_seedRun]; decide +kernel
private def pk1_30_26_24_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML262).getD i (fun _ => 0)
private theorem pk1_30_26_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_24_0.cutWeight 2) i k = pk1_30_26_24_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_24_0.cutWeight 2) pk1_30_26_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_24_0_pointLimit_eq : pk1_30_26_24_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_24_0.cutWeight 2) (fun _ => pk1_30_26_24_0.initialMass) pk1_30_26_24_0_pointTab pk1_30_26_24_0_pointRun]; decide +kernel
theorem pk1_30_26_24_0_valid : pk1_30_26_24_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_24_0 W92 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_24_0

section Prof_pk1_30_26_26_0
def pk1_30_26_26_0 : Profile := ⟨HS212, ML426, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_30_26_26_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML424).getD i (fun _ => 0)
private theorem pk1_30_26_26_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_26_0.cutWeight 0) i k = pk1_30_26_26_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_26_0.cutWeight 0) pk1_30_26_26_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_26_0_seedLimit_eq : pk1_30_26_26_0.seedLimit = (654162923662618305898367 / 610009904944440 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_26_0.cutWeight 0) pk1_30_26_26_0.history pk1_30_26_26_0_seedTab pk1_30_26_26_0_seedRun]; decide +kernel
private def pk1_30_26_26_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML425).getD i (fun _ => 0)
private theorem pk1_30_26_26_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_26_0.cutWeight 2) i k = pk1_30_26_26_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_26_0.cutWeight 2) pk1_30_26_26_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_26_0_pointLimit_eq : pk1_30_26_26_0.pointLimit = 536880655489 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_26_0.cutWeight 2) (fun _ => pk1_30_26_26_0.initialMass) pk1_30_26_26_0_pointTab pk1_30_26_26_0_pointRun]; decide +kernel
theorem pk1_30_26_26_0_valid : pk1_30_26_26_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_26_0 W145 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_26_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_26_0

section Prof_pk1_30_26_2_0
def pk1_30_26_2_0 : Profile := ⟨HS213, ML427, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_26_2_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML264).getD i (fun _ => 0)
private theorem pk1_30_26_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_2_0.cutWeight 0) i k = pk1_30_26_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_2_0.cutWeight 0) pk1_30_26_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_2_0_seedLimit_eq : pk1_30_26_2_0.seedLimit = (17336164838062057906 / 15718663805 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_2_0.cutWeight 0) pk1_30_26_2_0.history pk1_30_26_2_0_seedTab pk1_30_26_2_0_seedRun]; decide +kernel
private def pk1_30_26_2_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML265).getD i (fun _ => 0)
private theorem pk1_30_26_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_2_0.cutWeight 2) i k = pk1_30_26_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_2_0.cutWeight 2) pk1_30_26_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_2_0_pointLimit_eq : pk1_30_26_2_0.pointLimit = 536880655489 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_2_0.cutWeight 2) (fun _ => pk1_30_26_2_0.initialMass) pk1_30_26_2_0_pointTab pk1_30_26_2_0_pointRun]; decide +kernel
theorem pk1_30_26_2_0_valid : pk1_30_26_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_2_0 W93 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_2_0

section Prof_pk1_30_26_8_0
def pk1_30_26_8_0 : Profile := ⟨HS214, ML428, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_26_8_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML267).getD i (fun _ => 0)
private theorem pk1_30_26_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_8_0.cutWeight 0) i k = pk1_30_26_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_8_0.cutWeight 0) pk1_30_26_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_8_0_seedLimit_eq : pk1_30_26_8_0.seedLimit = (706820630663838410110367 / 610009904944440 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_8_0.cutWeight 0) pk1_30_26_8_0.history pk1_30_26_8_0_seedTab pk1_30_26_8_0_seedRun]; decide +kernel
private def pk1_30_26_8_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML268).getD i (fun _ => 0)
private theorem pk1_30_26_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_8_0.cutWeight 2) i k = pk1_30_26_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_8_0.cutWeight 2) pk1_30_26_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_8_0_pointLimit_eq : pk1_30_26_8_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_8_0.cutWeight 2) (fun _ => pk1_30_26_8_0.initialMass) pk1_30_26_8_0_pointTab pk1_30_26_8_0_pointRun]; decide +kernel
theorem pk1_30_26_8_0_valid : pk1_30_26_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_8_0 W94 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_8_0

section Prof_pk1_30_2_0_0
def pk1_30_2_0_0 : Profile := ⟨HS215, ML429, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_30_2_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML296).getD i (fun _ => 0)
private theorem pk1_30_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_0_0.cutWeight 0) i k = pk1_30_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_2_0_0.cutWeight 0) pk1_30_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_2_0_0_seedLimit_eq : pk1_30_2_0_0.seedLimit = (31378623209213179697921101 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_0_0.cutWeight 0) pk1_30_2_0_0.history pk1_30_2_0_0_seedTab pk1_30_2_0_0_seedRun]; decide +kernel
private def pk1_30_2_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML297).getD i (fun _ => 0)
private theorem pk1_30_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_0_0.cutWeight 2) i k = pk1_30_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_2_0_0.cutWeight 2) pk1_30_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_2_0_0_pointLimit_eq : pk1_30_2_0_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_0_0.cutWeight 2) (fun _ => pk1_30_2_0_0.initialMass) pk1_30_2_0_0_pointTab pk1_30_2_0_0_pointRun]; decide +kernel
theorem pk1_30_2_0_0_valid : pk1_30_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_2_0_0 W103 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_2_0_0

section Prof_pk1_30_2_2_0
def pk1_30_2_2_0 : Profile := ⟨HS216, ML430, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_30_2_2_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML300).getD i (fun _ => 0)
private theorem pk1_30_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_2_0.cutWeight 0) i k = pk1_30_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_2_2_0.cutWeight 0) pk1_30_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_2_2_0_seedLimit_eq : pk1_30_2_2_0.seedLimit = (29142000401737113655381101 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_2_0.cutWeight 0) pk1_30_2_2_0.history pk1_30_2_2_0_seedTab pk1_30_2_2_0_seedRun]; decide +kernel
private def pk1_30_2_2_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML301).getD i (fun _ => 0)
private theorem pk1_30_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_2_0.cutWeight 2) i k = pk1_30_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_2_2_0.cutWeight 2) pk1_30_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_2_2_0_pointLimit_eq : pk1_30_2_2_0.pointLimit = 536880655489 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_2_0.cutWeight 2) (fun _ => pk1_30_2_2_0.initialMass) pk1_30_2_2_0_pointTab pk1_30_2_2_0_pointRun]; decide +kernel
theorem pk1_30_2_2_0_valid : pk1_30_2_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_2_2_0 W104 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_2_2_0

section Prof_pk1_30_30_0_0
def pk1_30_30_0_0 : Profile := ⟨HS217, ML431, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_30_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML270).getD i (fun _ => 0)
private theorem pk1_30_30_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_0_0.cutWeight 0) i k = pk1_30_30_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_0_0.cutWeight 0) pk1_30_30_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_0_0_seedLimit_eq : pk1_30_30_0_0.seedLimit = (122983232879751091009924 / 103978961070075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_0_0.cutWeight 0) pk1_30_30_0_0.history pk1_30_30_0_0_seedTab pk1_30_30_0_0_seedRun]; decide +kernel
private def pk1_30_30_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML271).getD i (fun _ => 0)
private theorem pk1_30_30_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_0_0.cutWeight 2) i k = pk1_30_30_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_0_0.cutWeight 2) pk1_30_30_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_0_0_pointLimit_eq : pk1_30_30_0_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_0_0.cutWeight 2) (fun _ => pk1_30_30_0_0.initialMass) pk1_30_30_0_0_pointTab pk1_30_30_0_0_pointRun]; decide +kernel
theorem pk1_30_30_0_0_valid : pk1_30_30_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_0_0 W95 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_0_0

section Prof_pk1_30_30_10_0
def pk1_30_30_10_0 : Profile := ⟨HS218, ML432, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_30_10_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML273).getD i (fun _ => 0)
private theorem pk1_30_30_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_10_0.cutWeight 0) i k = pk1_30_30_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_10_0.cutWeight 0) pk1_30_30_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_10_0_seedLimit_eq : pk1_30_30_10_0.seedLimit = (177119493378026135295271 / 166366337712120 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_10_0.cutWeight 0) pk1_30_30_10_0.history pk1_30_30_10_0_seedTab pk1_30_30_10_0_seedRun]; decide +kernel
private def pk1_30_30_10_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML274).getD i (fun _ => 0)
private theorem pk1_30_30_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_10_0.cutWeight 2) i k = pk1_30_30_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_10_0.cutWeight 2) pk1_30_30_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_10_0_pointLimit_eq : pk1_30_30_10_0.pointLimit = 536880655489 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_10_0.cutWeight 2) (fun _ => pk1_30_30_10_0.initialMass) pk1_30_30_10_0_pointTab pk1_30_30_10_0_pointRun]; decide +kernel
theorem pk1_30_30_10_0_valid : pk1_30_30_10_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_10_0 W96 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_10_0

section Prof_pk1_30_30_12_0
def pk1_30_30_12_0 : Profile := ⟨HS219, ML435, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_30_12_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML433).getD i (fun _ => 0)
private theorem pk1_30_30_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_12_0.cutWeight 0) i k = pk1_30_30_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_12_0.cutWeight 0) pk1_30_30_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_12_0_seedLimit_eq : pk1_30_30_12_0.seedLimit = (744122721784250929607 / 652929111900 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_12_0.cutWeight 0) pk1_30_30_12_0.history pk1_30_30_12_0_seedTab pk1_30_30_12_0_seedRun]; decide +kernel
private def pk1_30_30_12_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML434).getD i (fun _ => 0)
private theorem pk1_30_30_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_12_0.cutWeight 2) i k = pk1_30_30_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_12_0.cutWeight 2) pk1_30_30_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_12_0_pointLimit_eq : pk1_30_30_12_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_12_0.cutWeight 2) (fun _ => pk1_30_30_12_0.initialMass) pk1_30_30_12_0_pointTab pk1_30_30_12_0_pointRun]; decide +kernel
theorem pk1_30_30_12_0_valid : pk1_30_30_12_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_12_0 W146 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_12_0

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

namespace pk1_18_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1104313912991,3900808483,0,22807651],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1670256380563,12378485597,13031728366,0],
![10360102082,91376067816,0,446278252],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7743802,0,0],
![0,0,0,0],
![0,0,0,0],
![1069266738700,207200297580,0,1521629830],
![6704204999172,209177319164,81326986995,0],
![0,0,0,0],
![41635789911779,631737081557,20234384134,0],
![21968428487457,215260678062,28598140325,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029112165,130546123506,26111413194,382307519]
  | some i => match i.val with
    | 1 => ![440665796022,121655671148,18746772573,406538938]
    | 3 => ![415912069843,121655671148,18746772573,432250768]
    | 4 => ![415912069843,121655671148,18746772573,432250768]
    | 5 => ![1107226811268,119782390017,18716751580,508060641]
    | 7 => ![1294133014540,119782390017,18716751580,487111420]
    | 9 => ![1127321260916,119821321317,18716751580,498860788]
    | 10 => ![1173516966518,119910821030,18716751580,487111420]
    | 12 => ![1010760758046,119782390017,20132687666,559207940]
    | 13 => ![1376151953691,119782390017,18716751580,487111420]
    | 15 => ![1109179288287,119782390017,18716751580,507166725]
    | 16 => ![1091439403376,119782390017,18716751580,515288724]
    | 17 => ![1198454354071,119806695511,18716751580,487111420]
    | 18 => ![1010760758046,119782390017,21754221558,559207940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,100095183,100095183,135353936,100095183,100095183,169402842,104761342,192783669,192783669,192783669,192783669,104761342,104761342,104761342,104761342,70722064,137165290,133283254,159667295,179897305],[5986083,5986083,5986083,5986083,5986083,3957042,3957042,2876462,3957042,3957042,2247920,3765973,1960702,1960702,1960702,1960702,3765973,3765973,3765973,3765973,5677916,2836684,2921935,2410049,2116346]⟩,
⟨66736,121600164590,18737263663,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,98721512,98721512,133496387,98721512,98721512,168195770,104014871,191409999,191409999,191409999,191409999,104014871,104014871,104014871,104014871,70336738,137165290,133283254,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4015112,4015112,2917254,4015112,4015112,2268022,3791928,1977293,1977293,1977293,1977293,3791928,3791928,3791928,3791928,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,121600164590,18737263663,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,98721512,98721512,133496387,98721512,98721512,168195770,104014871,191409999,191409999,191409999,191409999,104014871,104014871,104014871,104014871,70336739,137165291,133283254,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4015112,4015112,2917254,4015112,4015112,2268022,3791928,1977293,1977293,1977293,1977293,3791928,3791928,3791928,3791928,5708590,2836684,2921935,2411294,2116346]⟩,
⟨53888,119727726151,10810776181,0,0,0,0,[106416165,106416165,106416165,106416165,106416165,122726252,122726253,136554239,122726253,122726252,170456466,114197338,214417546,170456466,170456466,214417546,114197338,114150348,114150348,114150348,77070268,137165290,133283254,160898585,179897305],[3708434,3708434,3708434,3708434,3708434,3192465,3192465,2850103,3192465,3192465,2230374,3437878,1743573,2230374,2230374,1743573,3437878,3439512,3439512,3439512,5196641,2836684,2921935,2389544,2116346]⟩,
⟨49888,119727726151,8758675583,0,0,0,0,[124379841,124379841,124379841,124379841,124379841,122726253,122726253,136554239,122726253,122726253,198403381,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,79979728,137165290,133283254,161462900,179897305],[3146165,3146165,3146165,3146165,3146165,3192465,3192465,2850103,3192465,3192465,1892826,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4995379,2836684,2921935,2380146,2116346]⟩,
⟨53272,119766639938,11923940638,0,0,0,0,[108347467,108347467,108347467,108347467,108347467,123841372,123841372,136554239,123841372,123841372,170456466,114197338,170456466,214417546,214417546,170456466,114197338,114150348,114150348,114150348,77383068,137165290,133283254,160959255,179897305],[3641281,3641281,3641281,3641281,3641281,3161242,3161242,2850103,3161242,3161242,2230374,3437878,2230374,1743573,1743573,2230374,3437878,3439512,3439512,3439512,5175003,2836684,2921935,2388534,2116346]⟩,
⟨58946,119856099389,14365038003,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,126404937,126404937,136554239,126404937,126404937,192521746,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,78102169,137165290,133283254,161098731,179897305],[3486904,3486904,3486904,3486904,3486904,3089464,3089464,2850103,3089464,3089464,1963866,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,5125260,2836684,2921935,2386211,2116346]⟩,
⟨51784,119727726151,9171609506,0,0,0,0,[97144739,97144739,97144739,97144739,97144739,117372997,117372997,146887212,117372997,117372997,170456466,114197338,210061484,210061484,210061484,210061484,114197338,114150348,114150348,114150348,75568635,137165290,134952614,160607330,179897305],[4081768,4081768,4081768,4081768,4081768,3342353,3342353,2623187,3342353,3342353,2230374,3437878,1779446,1779446,1779446,1779446,3437878,3439512,3439512,3439512,5300517,2836684,2885275,2394394,2116346]⟩,
⟨46746,119727726151,6719338410,0,0,0,0,[132262741,132262741,132262741,132262741,132262741,122726253,122726253,136554239,122726253,122726253,170456466,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,81256470,137165290,133283254,161710535,179897305],[2944345,2944345,2944345,2944345,2944345,3192465,3192465,2850103,3192465,3192465,2230374,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4915329,2836684,2921935,2376022,2116346]⟩,
⟨49416,119727726151,8604012346,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,122726253,122726253,136554239,122726253,122726253,189384429,114197338,214417546,214417546,170456466,214417546,114197338,114150348,114150348,114150348,77100663,137165290,133283254,160904480,179897305],[3701908,3701908,3701908,3701908,3701908,3192465,3192465,2850103,3192465,3192465,2001759,3437878,1743573,1743573,2230374,1743573,3437878,3439512,3439512,3439512,5194539,2836684,2921935,2389446,2116346]⟩,
⟨48940,119727726151,9298290865,0,0,0,0,[104898824,104898824,104898824,104898824,104898824,121850151,121850151,136554239,121850151,121850151,188519365,114197338,214417546,214417546,170456466,170456466,114197338,114150348,114150348,114150348,76824514,137165290,133283254,160850919,179897305],[3761192,3761192,3761192,3761192,3761192,3216995,3216995,2850103,3216995,3216995,2012207,3437878,1743573,1743573,2230374,2230374,3437878,3439512,3439512,3439512,5213641,2836684,2921935,2390338,2116346]⟩,
⟨54848,119752020711,11337910177,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422442,136554239,123422442,123422442,170456466,114197338,214417546,170456466,170456466,170456466,114197338,114150349,114150349,114150349,78490356,137165290,133283254,161174023,179897305],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2850103,3172972,3172972,2230374,3437878,1743573,2230374,2230374,2230374,3437878,3439512,3439512,3439512,5098407,2836684,2921935,2384957,2116346]⟩,
⟨50132,119727726151,8724993758,0,0,0,0,[97144739,97144739,97144739,97144739,97144739,117372997,117372997,158717900,117372997,117372997,184585201,114197338,210061484,210061484,170456466,210061484,114197338,114150348,114150348,114150348,75568635,137165290,136863940,160607330,179897305],[4081768,4081768,4081768,4081768,4081768,3342353,3342353,2425860,3342353,3342353,2059725,3437878,1779446,1779446,2230374,1779446,3437878,3439512,3439512,3439512,5300517,2836684,2843301,2394394,2116346]⟩,
⟨72374,130486617596,26098508590,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,141694079,141694079,190263359,141694079,141694079,205956619,127366765,234382566,234382566,170456466,234382566,127366765,127366765,127366765,127366765,82390901,146095083,141960317,161930568,179897305],[2790530,2790530,2790530,2790530,2790530,2737230,2737230,1991143,2737230,2737230,1813250,3062533,1579158,1579158,2230374,1579158,3062533,3062533,3062533,3062533,4847858,2640582,2731383,2372358,2116346]⟩]
private theorem success : checkAll pk1_18_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_2_0_0 lg mn ≤ 126612702969643380 := by decide +kernel
theorem cert : Cert pk1_18_2_0_0 ![5000000000000,1490000000000,0,0] 126612702969643380 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_2_0_0 126612702969643380 ≤ 129168182187441569 := by decide +kernel
end pk1_18_2_0_0_v

namespace pk1_18_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54895689157,0,0,520961333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1426537156122,3185588712,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1695041715231,103745915681,13627574158,0],
![10360551693,141772815,0,426894182],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7743802,0,0],
![0,0,0,0],
![0,0,0,0],
![926109165155,416377616743,0,1438251703],
![6704204999172,0,81326986995,0],
![41635789911779,0,0,83378129],
![0,846997759616,19941728545,0],
![21968428037847,0,28890795915,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942746059476,121058439675,21221083426,461889037]
  | some i => match i.val with
    | 1 => ![440665796023,124295870852,18150926781,406538938]
    | 3 => ![415912069844,124295870852,18150926781,431587658]
    | 4 => ![415912069844,124295870852,18150926781,431587658]
    | 5 => ![757384844359,120364474705,18120905787,581930158]
    | 7 => ![991131285936,120364474705,18120905787,529303139]
    | 9 => ![742362860451,120414997697,18120905787,594757484]
    | 10 => ![829017069469,120485548005,18120905787,529341519]
    | 12 => ![663752154641,120364474705,18598097406,668099999]
    | 13 => ![1054720431843,120364474705,18120905787,529303139]
    | 15 => ![853685515318,120364474705,18120905787,529303139]
    | 16 => ![663751730636,120364474705,18120905787,668099999]
    | 17 => ![835597529756,120381422488,18120905787,529303139]
    | 18 => ![663752154641,120364474705,18555030678,668099999]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2863447,100334165,3946940,[61152837,61152837,61152837,61152837,61152837,106664081,106664081,132206956,106664081,106664081,176383678,109078400,200727994,200727994,200727994,200727994,109078400,109078400,109078400,109078400,70722064,137165290,133283254,159667295,179897305],[6596965,6596965,6596965,6596965,6596965,3699813,3699813,2945570,3699813,3699813,2158784,3615866,1864749,1864749,1864749,1864749,3615866,3615866,3615866,3615866,5677916,2836684,2921935,2410049,2116346]⟩,
⟨66736,124239176606,18141685911,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,105290410,105290410,132206956,105290410,105290410,175176606,108331928,199354323,170456466,199354323,199354323,108331928,108331928,108331928,108331928,70336738,137165290,133283254,159592557,179897305],[6952844,6952844,6952844,6952844,6952844,3747577,3747577,2945570,3747577,3747577,2173363,3641822,1881340,2230374,1881340,1881340,3641822,3641822,3641822,3641822,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,124239176606,18141685911,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,105290410,105290410,132206956,105290410,105290410,175176606,108331928,199354323,199354323,199354323,199354323,108331928,108331928,108331928,108331928,70336738,137165291,133283254,159592557,179897305],[6952844,6952844,6952844,6952844,6952844,3747577,3747577,2945570,3747577,3747577,2173363,3641822,1881340,1881340,1881340,1881340,3641822,3641822,3641822,3641822,5708590,2836684,2921935,2411294,2116346]⟩,
⟨53888,120309548990,10681707891,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,118912827,118912828,132206956,118912828,118912828,170456466,114197338,214417546,170456466,170456466,214417546,114197338,114150348,114150348,114150348,74797713,137165290,133283254,160457803,179897305],[4247622,4247622,4247622,4247622,4247622,3299239,3299239,2945570,3299239,3299239,2230374,3437878,1743573,2230374,2230374,1743573,3437878,3439512,3439512,3439512,5353846,2836684,2921935,2396885,2116346]⟩,
⟨49888,120309548990,8632624748,0,0,0,0,[122306794,122306794,122306794,122306794,122306794,118912827,118912827,132206956,118912827,118912827,200549306,114197338,214417546,214417546,214417546,170456466,114197338,114150348,114150348,114150348,78436309,137165290,133283254,161163540,179897305],[3204210,3204210,3204210,3204210,3204210,3299239,3299239,2945570,3299239,3299239,1866907,3437878,1743573,1743573,1743573,2230374,3437878,3439512,3439512,3439512,5102145,2836684,2921935,2385132,2116346]⟩,
⟨53272,120360049253,11798842295,0,0,0,0,[91608441,91608441,91608441,91608441,91608441,120359971,120359971,132206956,120359971,120359971,188418529,114197338,214417546,214417546,170456466,170456466,114197338,114150348,114150348,114150348,74563876,137165290,133283254,160412448,179897305],[4341251,4341251,4341251,4341251,4341251,3258720,3258720,2945570,3258720,3258720,2013425,3437878,1743573,1743573,2230374,2230374,3437878,3439512,3439512,3439512,5372084,2836684,2921935,2397640,2116346]⟩,
⟨58946,120430567825,14237903172,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,122380763,122380763,132206956,122380763,122380763,192644069,114197338,214417546,170456466,214417546,214417546,114197338,114150348,114150348,114150348,75912769,137165290,133283254,160674078,179897305],[3863766,3863766,3863766,3863766,3863766,3202139,3202139,2945570,3202139,3202139,1962388,3437878,1743573,2230374,1743573,1743573,3437878,3439512,3439512,3439512,5276711,2836684,2921935,2393283,2116346]⟩,
⟨51784,120309548990,9041792436,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,135690864,115997570,115997570,184585201,114197338,210061484,170456466,210061484,210061484,114197338,114150348,114150348,114150348,73340186,137165290,133846102,160175102,179897305],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2869063,3380864,3380864,2059725,3437878,1779446,2230374,1779446,1779446,3437878,3439512,3439512,3439512,5469497,2836684,2909574,2401592,2116346]⟩,
⟨46746,120309548990,6593903086,0,0,0,0,[130153744,130153744,130153744,130153744,130153744,118912827,118912827,132206956,118912827,118912827,203650111,114197338,214417546,170456466,214417546,214417546,114197338,114150348,114150348,114150348,79426159,137165290,133283254,161355531,179897305],[2990660,2990660,2990660,2990660,2990660,3299239,3299239,2945570,3299239,3299239,1832244,3437878,1743573,2230374,1743573,1743573,3437878,3439512,3439512,3439512,5033673,2836684,2921935,2381934,2116346]⟩,
⟨49416,120309548990,8478688230,0,0,0,0,[105345816,105345816,105345816,105345816,105345816,118912827,118912827,132206956,118912827,118912827,193846997,114197338,214417546,214417546,214417546,170456466,114197338,114150348,114150348,114150348,76296772,137165290,133283254,160748558,179897305],[3745650,3745650,3745650,3745650,3745650,3299239,3299239,2945570,3299239,3299239,1947859,3437878,1743573,1743573,1743573,2230374,3437878,3439512,3439512,3439512,5250148,2836684,2921935,2392042,2116346]⟩,
⟨48940,120309548990,9177265304,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,132206956,115997570,115997570,184585201,114197338,210061484,210061484,170456466,210061484,114197338,114150348,114150348,114150348,73340186,137165290,133283254,160175102,179897305],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2945570,3380864,3380864,2059725,3437878,1779446,1779446,2230374,1779446,3437878,3439512,3439512,3439512,5469497,2836684,2921935,2401592,2116346]⟩,
⟨54848,120326489148,11209931116,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,119398267,119398268,132206956,119398268,119398268,192964961,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,76015205,137165290,133283254,160693946,179897305],[3829438,3829438,3829438,3829438,3829438,3285647,3285647,2945570,3285647,3285647,1958512,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,5269625,2836684,2921935,2392952,2116346]⟩,
⟨50132,120309548990,8598093304,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,135374322,115997570,115997570,184585201,114197338,170456466,170456466,210061484,210061484,114197338,114150348,114150348,114150348,73340186,137165290,133794963,160175102,179897305],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2876014,3380864,3380864,2059725,3437878,2230374,2230374,1779446,1779446,3437878,3439512,3439512,3439512,5469497,2836684,2910697,2401592,2116346]⟩,
⟨63174,121003201781,21210429328,0,0,0,0,[116335981,116335981,116335981,116335981,116335981,131479951,131479951,154614204,131479951,131479951,170456466,122563691,225543865,225543865,225543865,225543865,122563691,122563691,122563691,122563691,77683123,137741017,136903293,161017453,179897305],[3371389,3371389,3371389,3371389,3371389,2961536,2961536,2494199,2961536,2961536,2230374,3197017,1651946,1651946,1651946,1651946,3197017,3197017,3197017,3197017,5154247,2824041,2842437,2387565,2116346]⟩]
private theorem success : checkAll pk1_18_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_2_2_0 lg mn ≤ 118671405296801073 := by decide +kernel
theorem cert : Cert pk1_18_2_2_0 ![5000000000000,1490000000000,0,0] 118671405296801073 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_2_2_0 118671405296801073 ≤ 121119247278312767 := by decide +kernel
end pk1_18_2_2_0_v

namespace pk1_22_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,45545029],
![544056092247,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2044876919471,115531300585,13541398332,467115798],
![10180418769,158244123,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8272307,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1254904020535,192407519031,79060745583,452749772],
![4976962609066,187828099878,0,965198958],
![41626062180798,0,0,140374396],
![0,679303904796,19201242268,0],
![21282338538052,203249195286,27674278913,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029059013,127951139030,26607694984,382307569]
  | some i => match i.val with
    | 1 => ![440665661627,128430738193,17217761270,406538938]
    | 3 => ![415912303649,128430738193,17217761270,432250768]
    | 4 => ![415912303649,128430738193,17217761270,432250768]
    | 5 => ![1119084621266,112382615572,17187740804,502631629]
    | 7 => ![1263679206803,112351335882,17187740804,478964126]
    | 9 => ![1135584790914,112410473137,17187740804,495077476]
    | 10 => ![1173516832124,112565159854,17187740804,478964126]
    | 12 => ![1074861596429,112351335882,18181513909,523527501]
    | 13 => ![1377980092942,112351335882,17187740804,478964126]
    | 15 => ![1109179153892,112351335882,17187740804,507166725]
    | 16 => ![1163984968495,112484552643,17187740804,482074847]
    | 17 => ![1198454550885,112400007538,17187740804,478964126]
    | 18 => ![1074861596429,112351335882,18088196272,523527501]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,84037095,84037095,93311459,84037095,84037095,160350555,99163268,207533203,207533203,207533203,207533203,99163268,99163268,99163268,99163268,70722064,133179727,129410489,154422962,174072210],[5986083,5986083,5986083,5986083,5986083,4749949,4749949,4255234,4749949,4749949,2398671,3996438,1800266,1800266,1800266,1800266,3996438,3996438,3996438,3996438,5677916,2924208,3006982,2497384,2186703]⟩,
⟨66736,128372183885,17208940183,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,159143484,98416796,207533203,207533203,207533203,207533203,98416796,98416796,98416796,98416796,70336738,133179726,129410489,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,2418772,4027994,1800266,1800266,1800266,1800266,4027994,4027994,4027994,4027994,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,128372183885,17208940183,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,159143484,98416796,207533203,207533203,207533203,207533203,98416796,98416796,98416796,98416796,70336738,133179726,129410489,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,2418772,4027994,1800266,1800266,1800266,1800266,4027994,4027994,4027994,4027994,5708590,2924208,3006982,2498629,2186703]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850,107555850,107555850,107555850,107555850,112399742,112399742,124804219,112399742,112399742,180815164,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,77254855,133179726,129410489,155690054,174072210],[3668806,3668806,3668806,3668806,3668806,3500381,3500381,3134283,3500381,3500381,2105260,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,5183873,2924208,3006982,2476283,2186703]⟩,
⟨49888,112300014861,10367875402,0,0,0,0,[121452922,121452922,121452922,121452922,121452922,111147637,111147637,125398593,111147637,111147637,170456466,110535381,207533203,207533203,202924354,207533203,110485302,110485302,110485302,110485302,79505673,133179726,129410489,156126620,174072210],[3228118,3228118,3228118,3228118,3228118,3543918,3543918,3117641,3543918,3543918,2230374,3565206,1800266,1800266,1838221,1800266,3566948,3566948,3566948,3566948,5028172,2924208,3006982,2469013,2186703]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679,109141679,109141679,109141679,109141679,113514862,113514862,125398593,113514862,113514862,181619761,110535381,202924354,202924354,202924354,207533203,110485302,110485302,110485302,110485302,77511702,133179726,129410489,155739872,174072210],[3613666,3613666,3613666,3613666,3613666,3461608,3461608,3117641,3461608,3461608,2095542,3565206,1838221,1838221,1838221,1800266,3566948,3566948,3566948,3566948,5166105,2924208,3006982,2475453,2186703]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,116078427,116078427,125398593,116078427,116078427,183469460,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,78102169,133179726,129410489,155854398,174072210],[3486904,3486904,3486904,3486904,3486904,3378600,3378600,3117641,3378600,3378600,2073201,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,5125260,2924208,3006982,2473546,2186703]⟩,
⟨51784,112300014861,10828890124,0,0,0,0,[103305523,103305523,103305523,103305523,103305523,109411007,109411007,121485645,109411007,109411007,178658690,110535381,214247110,214247110,214247110,214247110,110485302,110485302,110485302,110485302,76566457,133179726,130582256,155556534,174072210],[3821329,3821329,3821329,3821329,3821329,3604301,3604301,3227201,3604301,3604301,2131306,3565206,1744977,1744977,1744977,1744977,3566948,3566948,3566948,3566948,5231493,2924208,2981249,2478507,2186703]⟩,
⟨46746,112300014861,8320680451,0,0,0,0,[125398593,125398593,125398593,125398593,125398593,111147637,111147637,125398593,111147637,111147637,170456466,110535381,207533203,207533203,202924354,207533203,110485302,110485302,110485302,110485302,81284928,133179726,129410489,156471722,174072210],[3117641,3117641,3117641,3117641,3117641,3543918,3543918,3117641,3543918,3543918,2230374,3565206,1800266,1800266,1838221,1800266,3566948,3566948,3566948,3566948,4913636,2924208,3006982,2463266,2186703]⟩,
⟨49416,112300014861,10203934676,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,111147637,111147637,124060902,111147637,111147637,180332142,110535381,202924354,202924354,207533203,207533203,110485302,110485302,110485302,110485302,77100663,133179726,129410489,155660147,174072210],[3701908,3701908,3701908,3701908,3701908,3543918,3543918,3155096,3543918,3543918,2111094,3565206,1838221,1838221,1800266,1800266,3566948,3566948,3566948,3566948,5194539,2924208,3006982,2476781,2186703]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235,111871235,111871235,111871235,111871235,115434225,115434225,125398593,115434225,115434225,183004646,110535381,207533203,202924354,207533203,207533203,110485302,110485302,110485302,110485302,77953790,133179726,129410489,155825619,174072210],[3518758,3518758,3518758,3518758,3518758,3396638,3396638,3117641,3396638,3396638,2078815,3565206,1800266,1838221,1800266,1800266,3566948,3566948,3566948,3566948,5135524,2924208,3006982,2474025,2186703]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095932,125398593,113095932,113095932,184685493,110535381,207533203,207533203,207533203,202924354,110485303,110485303,110485303,110485303,78490356,133179726,129410489,155929691,174072210],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3117641,3476175,3476175,2058513,3565206,1800266,1800266,1800266,1838221,3566948,3566948,3566948,3566948,5098407,2924208,3006982,2472292,2186703]⟩,
⟨50132,112300014861,10345040060,0,0,0,0,[103305523,103305523,103305523,103305523,103305523,109411007,109411007,121485645,109411007,109411007,178658690,110535381,202924354,213614629,213614629,213614629,110485302,110485302,110485302,110485302,76566457,133179726,130471870,155556534,174072210],[3821329,3821329,3821329,3821329,3821329,3604301,3604301,3227201,3604301,3604301,2131306,3565206,1838221,1750185,1750185,1750185,3566948,3566948,3566948,3566948,5231493,2924208,2983673,2478507,2186703]⟩,
⟨72374,127892800469,26594567129,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,134698307,134698307,149563661,134698307,134698307,196904332,121768690,250671240,250671240,202924354,250671240,121768690,121768690,121768690,121768690,82390901,144040752,140474795,156686236,174072210],[2790530,2790530,2790530,2790530,2790530,2890859,2890859,2578307,2890859,2890859,1910932,3219276,1445019,1445019,1838221,1445019,3219276,3219276,3219276,3219276,4847858,2685696,2764006,2459693,2186703]⟩]
private theorem success : checkAll pk1_22_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_22_18_0_0 lg mn ≤ 122439582171607299 := by decide +kernel
theorem cert : Cert pk1_22_18_0_0 ![5000000000000,1490000000000,0,0] 122439582171607299 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_22_18_0_0 122439582171607299 ≤ 125018473726771006 := by decide +kernel
end pk1_22_18_0_0_v

namespace pk1_22_22_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![10543246980,16478191074,0,556143196],
![0,0,0,0],
![0,0,0,0],
![2393146782997,25146323575,4696932503,0],
![9001823801,99543859145,1608925085,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,22886798,0,0],
![0,0,0,0],
![0,0,0,0],
![1440147002277,184180558085,82935273171,1303447611],
![4976962609066,191989148597,0,0],
![41626062180798,0,0,104816532],
![0,679856609802,19191231372,0],
![21283517133019,202696490279,27681368183,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029059013,106793011298,30654113600,382307558]
  | some i => match i.val with
    | 1 => ![440665661627,113525103652,20581696052,406538938]
    | 3 => ![415912303649,113759608735,20581696052,432250768]
    | 4 => ![415912303649,113759609225,20581696052,432250768]
    | 5 => ![1072235771527,90993432666,20551675586,585540737]
    | 7 => ![1244115022755,90993432666,20551675586,585540737]
    | 9 => ![1001984687922,90993432666,20551675586,585540737]
    | 10 => ![1173516832124,91555585943,20647808454,584014499]
    | 12 => ![986167528534,91543351749,21894761348,572897110]
    | 13 => ![1373958222131,90993432666,20551675586,585540737]
    | 15 => ![1109179153892,90993432666,20551675586,585540737]
    | 16 => ![1004379328946,92268597446,20551675586,585540737]
    | 17 => ![1198454550885,91864579596,20551675586,585540737]
    | 18 => ![1198342174862,93869357973,23821880611,513750294]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113473254613,20571361706,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,74737790,74737790,53275960,75864421,75864421,151317496,93577084,181365739,181365739,181365739,181365739,93577084,93577084,93577084,93577084,70722064,133179726,129410489,154422962,174072210],[5986083,5986083,5986083,5986083,5986083,5358239,5358239,7602357,5280056,5280056,2549100,4241817,2098610,2098610,2098610,2098610,4241817,4241817,4241817,4241817,5677916,2924208,3006982,2497384,2186703]⟩,
⟨66736,113473254613,20571361706,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,72092659,72092659,51418411,73219290,73219290,150110424,92886179,181365739,181365739,181365739,181365739,92886179,92830612,92830612,92830612,70336738,133179726,129410489,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,5568808,5568808,7885171,5479121,5479121,2569202,4276714,2098610,2098610,2098610,2098610,4276714,4279521,4279521,4279521,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,113473254613,20571361706,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,72092659,72092659,51418412,73219290,73219290,150110424,92886179,181365739,181365739,181365739,181365739,92886179,92830612,92830612,92830612,70336738,133179726,129410489,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,5568808,5568808,7885171,5479121,5479121,2569202,4276714,2098610,2098610,2098610,2098610,4276714,4279521,4279521,4279521,5708590,2924208,3006982,2498629,2186703]⟩,
⟨53888,90951719454,17194282887,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,100112987,100112987,81253106,115703589,115703589,169497590,96609711,181365739,181365739,181365739,181365739,96609711,96554423,96554423,96554423,76525584,133179726,129410489,155548606,174072210],[3831998,3831998,3831998,3831998,3831998,3956290,3956290,4915529,3389096,3389096,2246343,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5234320,2924208,3006982,2478639,2186703]⟩,
⟨49888,90951719454,14992943849,0,0,0,0,[108416157,108416157,108416157,108416157,108416157,100112987,100112987,94151142,134070260,134070260,177878985,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,79201125,133179726,129410489,156067551,174072210],[3638893,3638893,3638893,3638893,3638893,3956290,3956290,4212822,2904652,2904652,2140724,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5049239,2924208,3006982,2469997,2186703]⟩,
⟨53272,90951719454,17998497793,0,0,0,0,[96301306,96301306,96301306,96301306,96301306,100112987,100112987,75981388,108196717,108196717,166071925,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,75432030,133179726,129410489,155336501,174072210],[4117423,4117423,4117423,4117423,4117423,3956290,3956290,5271965,3646523,3646523,2303391,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5309967,2924208,3006982,2482171,2186703]⟩,
⟨58946,91513619847,20637473723,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,103994052,103994052,88853386,126526309,126526309,174436400,96804322,181835146,181835146,181835146,181835146,96804322,96804322,96804322,96804322,78102169,133264037,129492414,155854398,174072210],[3486904,3486904,3486904,3486904,3486904,3792652,3792652,4480406,3086066,3086066,2182304,4096159,2092940,2092940,2092940,2092940,4096159,4096159,4096159,4096159,5125260,2922357,3005183,2473546,2186703]⟩,
⟨51784,91501391156,15469506137,0,0,0,0,[94781093,94781093,94781093,94781093,94781093,103936882,103936882,74794435,106506508,106506508,165300620,101384689,190438808,190438808,190438808,190438808,101384689,101384689,101384689,101384689,75185811,133562596,130993996,155288745,174072210],[4181688,4181688,4181688,4181688,4181688,3794640,3794640,5354072,3705292,3705292,2316236,3902530,1989024,1989024,1989024,1989024,3902530,3902530,3902530,3902530,5326999,2915800,2972207,2482966,2186703]⟩,
⟨46746,90951719454,12923164526,0,0,0,0,[108416157,108416157,108416157,108416157,108416157,100112987,100112987,103894750,138797492,138797492,184210572,96609711,181365739,181365739,181365739,181365739,96609711,96554423,96554423,96554423,81222318,133179726,129410489,156459579,174072210],[3638893,3638893,3638893,3638893,3638893,3956290,3956290,3796421,2800840,2800840,2064249,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,4917360,2924208,3006982,2463468,2186703]⟩,
⟨49416,90951719454,14802338300,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,100112987,100112987,84025403,119651311,119651311,171299083,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,77100663,133179726,129410489,155660147,174072210],[3701908,3701908,3701908,3701908,3701908,3956290,3956290,4750644,3278562,3278562,2220197,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5194539,2924208,3006982,2476781,2186703]⟩,
⟨48940,92226310603,15018888278,0,0,0,0,[96531430,96531430,96531430,96531430,96531430,107325943,107325943,76161064,108452574,108452574,166188682,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,75469302,133179726,129410489,155343731,174072210],[4107695,4107695,4107695,4107695,4107695,3676800,3676800,5259536,3637627,3637627,2301447,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5307388,2924208,3006982,2482050,2186703]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,105437974,105437974,90724727,129191079,129191079,175652434,96609711,181365739,181365739,181365739,181365739,96609711,96554423,96554423,96554423,78490356,133179726,129410489,155929691,174072210],[3403640,3403640,3403640,3403640,3403640,3742446,3742446,4385886,3011800,3011800,2167616,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5098407,2924208,3006982,2472292,2186703]⟩,
⟨50132,93826351031,14374301511,0,0,0,0,[115173299,115173299,115173299,115173299,115173299,114806271,114806271,90716277,129179048,129179048,175646944,108313655,203454027,203454027,203454027,203454027,108313655,108313655,108313655,108313655,78488604,135182027,133265520,155929351,174072210],[3403943,3403943,3403943,3403943,3403943,3416705,3416705,4386313,3012064,3012064,2167683,3642457,1833859,1833859,1833859,1833859,3642457,3642457,3642457,3642457,5098528,2880237,2922324,2472298,2186703]⟩,
⟨72374,106744190678,30639165472,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,154840347,154840347,109528162,155966978,155966978,187871273,116182506,202924354,249370525,249370525,249370525,116182506,116182506,116182506,116182506,82390901,144040752,141279249,156686236,174072210],[2790530,2790530,2790530,2790530,2790530,2490433,2490433,3600228,2471671,2471671,2020035,3375686,1838221,1455731,1455731,1455731,3375686,3375686,3375686,3375686,4847858,2685696,2746340,2459693,2186703]⟩]
private theorem success : checkAll pk1_22_22_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_22_22_4_0 lg mn ≤ 119319670553204937 := by decide +kernel
theorem cert : Cert pk1_22_22_4_0 ![5000000000000,1490000000000,0,0] 119319670553204937 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_22_22_4_0 119319670553204937 ≤ 121899476789694848 := by decide +kernel
end pk1_22_22_4_0_v

namespace pk1_26_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,22807651],
![1104313912991,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![207306285920,5843581992,9967434196,478292964],
![1962101786,58456835660,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151545054220,439094477883,70667221639,1770882155],
![5635389865473,0,0,0],
![43085276824602,0,0,0],
![0,863568955929,34339151639,0],
![21976826487752,0,29067753971,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029112165,130441270100,26131466044,382307511]
  | some i => match i.val with
    | 1 => ![440665796022,125556479630,17866429955,406538938]
    | 3 => ![415912069843,125556479630,17866429955,432250768]
    | 4 => ![415912069843,125556479630,17866429955,432250768]
    | 5 => ![1107226811268,123707503994,18337173729,579313012]
    | 7 => ![1285034372275,123707503994,18337173729,579313012]
    | 9 => ![1127321260916,123722129800,18337173729,579313012]
    | 10 => ![1173516966518,123811629512,18716752082,568690425]
    | 12 => ![1008893518072,123707503994,20155265737,579310482]
    | 13 => ![1376606041222,123707503994,18337173729,579313012]
    | 15 => ![1109179288287,123707503994,18337173729,579313012]
    | 16 => ![1109448892407,124139692500,18337173729,579313012]
    | 17 => ![1198454354071,123707503994,18337173729,579313012]
    | 18 => ![976262439049,123724919459,20140640486,579391091]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125499218302,17857317065,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,100095183,100095183,130131271,100095183,100095183,98064565,89785933,111599348,111599348,111599348,111599348,89785933,89785933,89785933,89785933,64796372,119449474,116068829,159667295,179897305],[5986083,5986083,5986083,5986083,5986083,3957042,3957042,2991153,3957042,3957042,4042884,4433304,3528212,3528212,3528212,3528212,4433304,4433304,4433304,4433304,6215241,3284213,3378869,2410049,2116346]⟩,
⟨66736,125499218302,17857317065,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,98721512,98721512,130131271,98721512,98721512,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,119449474,116068829,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4015112,4015112,2991153,4015112,4015112,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,125499218302,17857317065,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,98721512,98721512,130131271,98721512,98721512,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,119449475,116068829,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4015112,4015112,2991153,4015112,4015112,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3284213,3378869,2411294,2116346]⟩,
⟨53888,123651074423,9940442772,0,0,0,0,[106416165,106416165,106416165,106416165,106416165,122726252,122726252,133784840,122726252,122726252,117950936,101767890,134230418,134230418,134230418,134230418,101767891,101767890,101767890,101767890,71144576,119449474,116659087,160898585,179897305],[3708434,3708434,3708434,3708434,3708434,3192465,3192465,2910920,3192465,3192465,3326171,3886331,2901134,2901134,2901134,2901134,3886331,3886331,3886331,3886331,5644281,3284213,3362342,2389544,2116346]⟩,
⟨49888,123651074423,7908689486,0,0,0,0,[123505358,123505358,123505358,123505358,123505358,123422441,123422441,133784840,123422441,123422441,126621422,101767890,144097596,144097596,144097596,144097596,101767890,101767890,101767890,101767890,73912401,119449474,116659087,161435429,179897305],[3170650,3170650,3170650,3170650,3170650,3172972,3172972,2910920,3172972,3172972,3083402,3886331,2684448,2684448,2684448,2684448,3886331,3886331,3886331,3886331,5423945,3284213,3362342,2380604,2116346]⟩,
⟨53272,123665693650,11101969790,0,0,0,0,[108347467,108347467,108347467,108347467,108347467,123841372,123841373,133784840,123841373,123841373,118930814,101767890,135345538,135345538,135345538,135345538,101767890,101767890,101767890,101767890,71457376,119470031,116659087,160959255,179897305],[3641281,3641281,3641281,3641281,3641281,3161242,3161242,2910920,3161242,3161242,3298735,3886331,2876646,2876646,2876646,2876646,3886331,3886331,3886331,3886331,5619381,3283637,3362342,2388534,2116346]⟩,
⟨58946,123755153101,13502143712,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,126404937,126404937,136554239,126404937,126404937,121183470,103132666,137909103,137909103,137909103,137909103,103132666,103132666,103132666,103132666,72176477,119595825,117106502,161098731,179897305],[3486904,3486904,3486904,3486904,3486904,3089464,3089464,2850103,3089464,3089464,3235662,3828637,2820349,2820349,2820349,2820349,3828637,3828637,3828637,3828637,5562136,3280115,3349815,2386211,2116346]⟩,
⟨51784,123651074423,8296226929,0,0,0,0,[96965310,96965310,96965310,96965310,96965310,117269396,117269396,147051938,117269396,117269396,113155888,101767890,128773562,128773562,128773562,128773562,101767891,101767891,101767891,101767891,69613882,119449474,118802475,160601693,179897305],[4089353,4089353,4089353,4089353,4089353,3345254,3345254,2620136,3345254,3345254,3474090,3886331,3023144,3023144,3023144,3023144,3886331,3886331,3886331,3886331,5768873,3284213,3302329,2394488,2116346]⟩,
⟨46746,123651074423,5873502825,0,0,0,0,[132306361,132306361,132306361,132306361,132306361,123422441,123422441,133784840,123422441,123422441,131086756,101767890,149179232,149179232,149179232,149179232,101767890,101767890,101767890,101767890,75337842,119449474,116659087,161711906,179897305],[2943387,2943387,2943387,2943387,2943387,3172972,3172972,2910920,3172972,3172972,2970170,3886331,2584709,2584709,2584709,2584709,3886331,3886331,3886331,3886331,5316482,3284213,3362342,2376000,2116346]⟩,
⟨49416,123651074423,7758926658,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,122834610,122834610,133784840,122834610,122834610,118046152,101767890,134338776,134338776,134338776,134338776,101767891,101767890,101767890,101767890,71174971,119449474,116659087,160904480,179897305],[3701908,3701908,3701908,3701908,3701908,3189431,3189431,2910920,3189431,3189431,3323505,3886331,2898755,2898755,2898755,2898755,3886331,3886331,3886331,3886331,5641862,3284213,3362342,2389446,2116346]⟩,
⟨48940,124083068510,8392331672,0,0,0,0,[106629731,106629731,106629731,106629731,106629731,122849564,122849564,133784840,122849564,122849564,118059292,101767890,134353729,134353729,134353729,134353729,101767890,101767890,101767890,101767890,71179166,120056925,116659087,160905294,179897305],[3701008,3701008,3701008,3701008,3701008,3189012,3189012,2910920,3189012,3189012,3323137,3886331,2898427,2898427,2898427,2898427,3886331,3886331,3886331,3886331,5641528,3267205,3362342,2389432,2116346]⟩,
⟨54848,123651074423,10469285896,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422442,133784840,123422442,123422442,122399504,101767890,139292973,139292973,139292973,139292973,101767890,101767890,101767890,101767890,72564664,119449474,116659087,161174023,179897305],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2910920,3172972,3172972,3201614,3886331,2789959,2789959,2789959,2789959,3886331,3886331,3886331,3886331,5531234,3284213,3362342,2384957,2116346]⟩,
⟨50132,123668482055,7865481753,0,0,0,0,[93829092,93829092,93829092,93829092,93829092,115458567,115458567,146945236,115458567,115458567,111564676,102146361,126962732,126962732,126962732,126962732,102146361,102146361,102146361,102146361,69105929,119473952,118785236,160503171,179897305],[4229089,4229089,4229089,4229089,4229089,3395956,3395956,2621913,3395956,3395956,3529417,3870331,3073846,3073846,3073846,3073846,3870331,3870331,3870331,3870331,5814979,3283528,3302811,2396129,2116346]⟩,
⟨72374,130381811359,26118552420,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,141694079,141694079,190409664,141694079,141694079,134618342,123253832,153198245,153198245,153198245,153198245,123253832,123253832,123253832,123253832,76465209,128913927,125807201,161930568,179897305],[2790530,2790530,2790530,2790530,2790530,2737230,2737230,1989376,2737230,2737230,2892616,3177693,2517780,2517780,2517780,2517780,3177693,3177693,3177693,3177693,5238496,3019214,3106200,2372358,2116346]⟩]
private theorem success : checkAll pk1_26_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_0_0 lg mn ≤ 122131969416877724 := by decide +kernel
theorem cert : Cert pk1_26_10_0_0 ![5000000000000,1490000000000,0,0] 122131969416877724 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_0_0 122131969416877724 ≤ 124693681985337595 := by decide +kernel
end pk1_26_10_0_0_v

namespace pk1_26_10_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54895689157,0,0,520961333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1426537156122,12019784442,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189116364317,3580635605,10183701614,493596009],
![1818456096,60877222624,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2051362736946,439094477883,70166457394,600081114],
![5635389865472,0,0,1076030459],
![0,0,0,108785520],
![43085276824602,863568955929,34546130690,0],
![21976970133443,0,28890795914,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942746059477,113831506500,22613726255,461888658]
  | some i => match i.val with
    | 1 => ![440665796024,124295870852,18150926781,406538938]
    | 3 => ![415912069845,124295870852,18150926781,431587658]
    | 4 => ![415912069845,124295870852,18150926781,431587658]
    | 5 => ![757384844360,111530278975,18120905788,586817944]
    | 7 => ![991131285937,111530278975,18120905788,586817944]
    | 9 => ![742362860452,111580801965,18120905788,594757484]
    | 10 => ![829017069470,111651352275,18120905788,586817944]
    | 12 => ![663752154642,111530278975,18598097391,668099999]
    | 13 => ![1054720431844,111530278975,18120905788,586817944]
    | 15 => ![853685515319,111530278975,18120905788,586817944]
    | 16 => ![663751730637,111530278975,18120905788,668099999]
    | 17 => ![835597529757,111547226757,18120905788,586817944]
    | 18 => ![663752154642,111530278975,21020011070,668099999]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2863447,100334165,3946940,[61152837,61152837,61152837,61152837,61152837,106664081,106664081,132206956,106664081,106664081,102949786,94258742,117158822,117158822,117158822,117158822,94258742,94258742,94258742,94258742,64796372,119449474,116068829,159667295,179897305],[6596965,6596965,6596965,6596965,6596965,3699813,3699813,2945570,3699813,3699813,3836368,4207388,3348350,3348350,3348350,3348350,4207388,4207388,4207388,4207388,6215241,3284213,3378869,2410049,2116346]⟩,
⟨66736,124239176606,18141685911,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,105290410,105290410,132206956,105290410,105290410,101742714,93153572,115785152,115785152,115785152,115785152,93153572,93153572,93153572,93153572,64411046,119449474,116068829,159592557,179897305],[6952844,6952844,6952844,6952844,6952844,3747577,3747577,2945570,3747577,3747577,3887395,4263208,3386812,3386812,3386812,3386812,4263208,4263208,4263208,4263208,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,124239176606,18141685911,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,105290410,105290410,132206956,105290410,105290410,101742714,93153572,115785152,115785152,115785152,115785152,93153572,93153572,93153572,93153572,64411046,119449474,116068829,159592557,179897305],[6952844,6952844,6952844,6952844,6952844,3747577,3747577,2945570,3747577,3747577,3887395,4263208,3386812,3386812,3386812,3386812,4263208,4263208,4263208,4263208,6254800,3284213,3378869,2411294,2116346]⟩,
⟨53888,111479327304,12640554368,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,118912827,118912828,132206956,118912828,118912828,115717154,101767890,131688332,131688332,131688332,131688332,101767890,101767890,101767890,101767890,68872021,119449475,116068829,160457803,179897305],[4247622,4247622,4247622,4247622,4247622,3299239,3299239,2945570,3299239,3299239,3388716,3886331,2956960,2956960,2956960,2956960,3886331,3886331,3886331,3886331,5836211,3284213,3378869,2396885,2116346]⟩,
⟨49888,111479327304,10545675833,0,0,0,0,[122306794,122306794,122306794,122306794,122306794,118912827,118912827,132206956,118912827,118912827,127115414,101767890,144659769,144659769,144659769,144659769,101767890,101767890,101767890,101767890,72510617,119449474,116068829,161163540,179897305],[3204210,3204210,3204210,3204210,3204210,3299239,3299239,2945570,3299239,3299239,3069571,3886331,2672102,2672102,2672102,2672102,3886331,3886331,3886331,3886331,5535536,3284213,3378869,2385132,2116346]⟩,
⟨53272,111529827567,13660366999,0,0,0,0,[91608441,91608441,91608441,91608441,91608441,120359971,120359971,132206956,120359971,120359971,114984637,101767890,130854713,130854713,130854713,130854713,101767890,101767890,101767890,101767890,68638184,119449475,116068829,160412448,179897305],[4341251,4341251,4341251,4341251,4341251,3258720,3258720,2945570,3258720,3258720,3410503,3886331,2975266,2975266,2975266,2975266,3886331,3886331,3886331,3886331,5857436,3284213,3378869,2397640,2116346]⟩,
⟨58946,111600346139,16192107561,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,122380763,122380764,132206956,122380764,122380764,119210177,101767890,135663458,135663458,135663458,135663458,101767890,101767890,101767890,101767890,69987077,119449474,116068829,160674078,179897305],[3863766,3863766,3863766,3863766,3863766,3202139,3202138,2945570,3202138,3202138,3290913,3886331,2869664,2869664,2869664,2869664,3886331,3886331,3886331,3886331,5736426,3284213,3378869,2393283,2116346]⟩,
⟨51784,111479327304,11012003001,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,135690864,115997570,115997570,111151309,101767890,126492312,126492312,126492312,126492312,101767890,101767890,101767890,101767890,67414494,119449474,116631677,160175102,179897305],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2869063,3380864,3380864,3543790,3886331,3087017,3087017,3087017,3087017,3886331,3886331,3886331,3886331,5968510,3284213,3363110,2401592,2116346]⟩,
⟨46746,111479327304,8497612676,0,0,0,0,[130153744,130153744,130153744,130153744,130153744,118912828,118912828,132206956,118912828,118912828,130216219,101767891,148188544,148188544,148188544,148188544,101767891,101767890,101767890,101767890,73500467,119449474,116068829,161355531,179897305],[2990660,2990660,2990660,2990660,2990660,3299239,3299239,2945570,3299239,3299239,2989288,3886331,2601208,2601208,2601208,2601208,3886331,3886331,3886331,3886331,5456738,3284213,3378869,2381934,2116346]⟩,
⟨49416,111479327304,10380710037,0,0,0,0,[105345816,105345816,105345816,105345816,105345816,118912828,118912828,132206956,118912828,118912828,120413106,101767890,137032414,137032414,137032414,137032414,101767890,101767890,101767891,101767891,70371080,119449474,116068829,160748558,179897305],[3745650,3745650,3745650,3745650,3745650,3299239,3299239,2945570,3299239,3299239,3257232,3886331,2839602,2839602,2839602,2839602,3886331,3886331,3886331,3886331,5705857,3284213,3378869,2392042,2116346]⟩,
⟨48940,111479327304,11014048696,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,132206956,115997570,115997570,111151309,101767890,126492312,126492312,126492312,126492312,101767890,101767890,101767890,101767890,67414494,119449475,116068829,160175102,179897305],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2945570,3380864,3380864,3543790,3886331,3087017,3087017,3087017,3087017,3886331,3886331,3886331,3886331,5968510,3284213,3378869,2401592,2116346]⟩,
⟨54848,111496267462,13177112266,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,119398267,119398268,132206956,119398268,119398268,119531070,101767890,136028640,136028640,136028640,136028640,101767890,101767890,101767890,101767890,70089513,119449475,116068829,160693946,179897305],[3829438,3829438,3829438,3829438,3829438,3285647,3285647,2945570,3285647,3285647,3281928,3886331,2861645,2861645,2861645,2861645,3886331,3886331,3886331,3886331,5728271,3284213,3378869,2392952,2116346]⟩,
⟨50132,111479327304,10524038919,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,153361619,115997570,115997570,111151309,101767890,126492312,126492312,126492312,126492312,101767890,101767890,101767890,101767890,67414494,119449475,119449475,160175102,179897305],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2515059,3380864,3380864,3543790,3886331,3087017,3087017,3087017,3087017,3886331,3886331,3886331,3886331,5968510,3284213,3284213,2401592,2116346]⟩,
⟨63174,113779519627,22602445679,0,0,0,0,[116335981,116335981,116335981,116335981,116335981,131479951,131479951,164774907,131479951,131479951,124755985,114224057,141974693,141974693,141974693,141974693,114224057,114224057,114224057,114224057,71757431,122683899,121330397,161017453,179897305],[3371389,3371389,3371389,3371389,3371389,2961536,2961536,2324991,2961536,2961536,3135634,3436949,2731068,2731068,2731068,2731068,3436949,3436949,3436949,3436949,5595494,3193651,3231548,2387565,2116346]⟩]
private theorem success : checkAll pk1_26_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_2_0 lg mn ≤ 114212951896169946 := by decide +kernel
theorem cert : Cert pk1_26_10_2_0 ![5000000000000,1490000000000,0,0] 114212951896169946 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_2_0 114212951896169946 ≤ 116665413280186442 := by decide +kernel
end pk1_26_10_2_0_v

namespace pk1_26_10_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1071629732269,3106435072,0,28702667],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41497109651,0,478096334],
![0,0,8109578103,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2130875119562,321967579985,0,652066439],
![4905576019436,136272981208,66263856352,1225982654],
![326797329444,0,1637499238,0],
![43748953742492,867391109134,63500740480,0],
![21978788589540,0,3949794325,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029112166,131126583851,26000402165,382310625]
  | some i => match i.val with
    | 1 => ![440665796023,122853057597,18476543894,406538938]
    | 3 => ![415912069844,122853057597,18476543894,432250768]
    | 4 => ![415912069844,122853057597,18476543894,432250768]
    | 5 => ![1139910845976,120576763430,18446522902,647495199]
    | 7 => ![1312168669084,120436140410,18446522902,647498271]
    | 9 => ![1160005295622,120615694729,18446522902,647495199]
    | 10 => ![1206201332435,120705194441,18716751564,636076773]
    | 12 => ![1041577876631,120436140410,19272090783,647498271]
    | 13 => ![1376475213671,120436140410,18446522902,647498271]
    | 15 => ![1109179288288,120436140410,18446522902,647498271]
    | 16 => ![1104260503523,120809139779,18446522902,647495199]
    | 17 => ![1198454354072,120601068924,18446522902,647495199]
    | 18 => ![1007548913206,120436140410,19195525740,647498271]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,122797012397,18467156546,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,98281421,98281421,132901272,98281421,98281421,86361838,95481128,98281421,98281421,98281421,98281421,95481128,95481128,95481128,95481128,60738826,107646313,111337930,159667295,179897305],[5986083,5986083,5986083,5986083,5986083,4033717,4033717,2930323,4033717,4033717,4611682,4152095,4033717,4033717,4033717,4033717,4152095,4152095,4152095,4152095,6644697,3665661,3537301,2410049,2116346]⟩,
⟨66736,122797012397,18467156546,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,96907750,96907750,131043724,96907750,96907750,85154766,95481128,96907750,96907750,96907750,96907750,95481128,95481128,95481128,95481128,60353500,107343770,111337930,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4091787,4091787,2971115,4091787,4091787,4683474,4152095,4091787,4091787,4091787,4091787,4152095,4152095,4152095,4152095,6689122,3676180,3537301,2411294,2116346]⟩,
⟨66736,122797012397,18467156546,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,96907750,96907750,131043724,96907750,96907750,85154766,95481128,96907750,96907750,96907750,96907750,95481128,95481128,95481128,95481128,60353500,107343770,111337930,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4091787,4091787,2971115,4091787,4091787,4683474,4152095,4091787,4091787,4091787,4091787,4152095,4152095,4152095,4152095,6689122,3676180,3537301,2411294,2116346]⟩,
⟨53888,120521742216,10634636145,0,0,0,0,[109557461,109557461,109557461,109557461,109557461,122726252,122726253,134582654,122726253,122726253,107841997,95481128,122726252,122726252,122726252,122726252,95481128,95481128,95481128,95481128,67595805,111121075,111121075,160997266,179897305],[3599209,3599209,3599209,3599209,3599209,3192465,3192465,2893399,3192465,3192465,3658857,4152095,3192465,3192465,3192465,3192465,4152095,4152095,4152095,4152095,5952053,3544841,3544841,2387901,2116346]⟩,
⟨49888,120381182456,8617105491,0,0,0,0,[126113253,126113253,126113253,126113253,126113253,118698348,118698349,134582654,118698349,118698349,116241853,95481128,132285448,132285448,132285448,132285448,95481128,95481128,95481128,95481128,70277239,110229478,110229478,161517354,179897305],[3097631,3097631,3097631,3097631,3097631,3305244,3305244,2893399,3305244,3305244,3374024,4152095,2943847,2943847,2943847,2943847,4152095,4152095,4152095,4152095,5713327,3575843,3575843,2379240,2116346]⟩,
⟨53272,120560656003,11756551803,0,0,0,0,[111488763,111488763,111488763,111488763,111488763,123841372,123841372,134582654,123841373,123841373,108821875,95481128,123841372,123841372,123841372,123841372,95481128,95481128,95481128,95481128,67908605,111367913,111337930,161057936,179897305],[3532057,3532057,3532057,3532057,3532057,3161242,3161242,2893399,3161242,3161242,3624786,4152095,3161242,3161242,3161242,3161242,4152095,4152095,4152095,4152095,5923660,3536259,3537301,2386890,2116346]⟩,
⟨58946,120650115454,14189315384,0,0,0,0,[115928660,115928660,115928660,115928660,115928660,126404937,126404937,136554239,126404937,126404937,111074531,96452737,126404937,126404937,126404937,126404937,96452737,96452737,96452737,96452737,68627707,111935371,111656452,161197413,179897305],[3382794,3382794,3382794,3382794,3382794,3089464,3089464,2850103,3089464,3089464,3546460,4111022,3089464,3089464,3089464,3089464,4111022,4111022,4111022,4111022,5858387,3516528,3526226,2384568,2116346]⟩,
⟨51784,120381182456,9025809484,0,0,0,0,[100106606,100106606,100106606,100106606,100106606,117269396,117269396,140605986,117269396,117269396,103046950,95481128,117269396,117269396,117269396,117269396,95481128,95481128,95481128,95481128,66065112,110229478,110229478,160700375,179897305],[3956559,3956559,3956559,3956559,3956559,3345254,3345254,2761125,3345254,3345254,3832260,4152095,3345254,3345254,3345254,3345254,4152095,4152095,4152095,4152095,6090993,3575843,3575843,2392845,2116346]⟩,
⟨46746,120381182456,6578459610,0,0,0,0,[132293795,132293795,132293795,132293795,132293795,118698348,118698348,134582654,118698348,118698348,119377653,95481128,135854049,135854049,135854049,135854049,95481128,95481128,95481128,95481128,71278261,110229478,110229478,161711511,179897305],[2943663,2943663,2943663,2943663,2943663,3305244,3305244,2893399,3305244,3305244,3286224,4152095,2865479,2865479,2865479,2865479,4152095,4152095,4152095,4152095,5633639,3575843,3575843,2376006,2116346]⟩,
⟨49416,120381182456,8463258446,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,118698348,118698348,134582654,118698348,118698348,106343425,95481128,121020849,121020849,121020849,121020849,95481128,95481128,95481128,95481128,67117425,110229478,110229478,160904480,179897305],[3701908,3701908,3701908,3701908,3701908,3305244,3305244,2893399,3305244,3305244,3710963,4152095,3240215,3240215,3240215,3240215,4152095,4152095,4152095,4152095,5995475,3575843,3575843,2389446,2116346]⟩,
⟨48940,120754014032,9084811679,0,0,0,0,[106131088,106131088,106131088,106131088,106131088,120747889,120747889,134582654,120747889,120747889,106103570,95481128,120747889,120747889,120747889,120747889,95481128,95481128,95481128,95481128,67040858,112594420,111337930,160889629,179897305],[3718346,3718346,3718346,3718346,3718346,3247858,3247858,2893399,3247858,3247858,3719303,4152095,3247858,3247858,3247858,3247858,4152095,4152095,4152095,4152095,6002425,3493612,3537301,2389693,2116346]⟩,
⟨54848,120546036776,11161020684,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422442,134582654,123422442,123422442,110696776,95481128,125975045,125975045,125975045,125975045,95481128,95481128,95481128,95481128,68507118,111275180,111275180,161174023,179897305],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2893399,3172972,3172972,3559594,4152095,3101501,3101501,3101501,3101501,4152095,4152095,4152095,4152095,5869333,3539483,3539483,2384957,2116346]⟩,
⟨50132,120381182456,8582469443,0,0,0,0,[96836056,96836056,96836056,96836056,96836056,115381004,115381004,140047366,115381004,115381004,101387582,95481128,115381004,115381004,115381004,115381004,95481128,95481128,95481128,95481128,65535402,110229478,110229478,160597633,179897305],[4094817,4094817,4094817,4094817,4094817,3398128,3398128,2773392,3398128,3398128,3902408,4152095,3398128,3398128,3398128,3398128,4152095,4152095,4152095,4152095,6139369,3575843,3575843,2394556,2116346]⟩,
⟨72374,131066816822,25987547499,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,139880317,139880317,189153474,139880317,139880317,122915615,122521760,139880317,139880317,139880317,139880317,122521760,122521760,122521760,122521760,72407663,116808223,120202665,161930568,179897305],[2790530,2790530,2790530,2790530,2790530,2777061,2777061,2004548,2777061,2777061,3187163,3198191,2777061,2777061,2777061,2777061,3198191,3198191,3198191,3198191,5543732,3358166,3263124,2372358,2116346]⟩]
private theorem success : checkAll pk1_26_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_8_0 lg mn ≤ 119910042386392291 := by decide +kernel
theorem cert : Cert pk1_26_10_8_0 ![5000000000000,1490000000000,0,0] 119910042386392291 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_8_0 119910042386392291 ≤ 122470202790593705 := by decide +kernel
end pk1_26_10_8_0_v

namespace pk1_26_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1104313912991,3900808483,0,22807651],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![788352007444,82393467617,2582868486,477580867],
![3676681104,0,8506999791,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1736994525401,244200649244,0,1754774601],
![4480587730519,146074615219,71767643884,0],
![0,0,0,0],
![42336613645762,894319424880,27412312461,0],
![21288842275717,0,27678829173,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029059013,130181875031,26181074453,382307329]
  | some i => match i.val with
    | 1 => ![440665661627,121655671148,18746772573,406538938]
    | 3 => ![415912303649,121655671148,18746772573,432250768]
    | 4 => ![415912303649,121655671148,18746772573,432250768]
    | 5 => ![1107226676874,119782390017,18716752105,523298250]
    | 7 => ![1294132880146,119782390017,18716752105,523298250]
    | 9 => ![1127321126521,119821321317,18716752105,523298250]
    | 10 => ![1173516832124,119910821030,18716752105,523298250]
    | 12 => ![1010760591673,119782390017,20132674346,559207940]
    | 13 => ![1376152150506,119782390017,18716752105,523298250]
    | 15 => ![1109179153892,119782390017,18716752105,523298250]
    | 16 => ![1091439268981,119782390017,18716752105,523298250]
    | 17 => ![1198454550885,119806695511,18716752105,523298250]
    | 18 => ![1010760591673,119782390017,24665658059,559207940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,100095183,100095183,135353936,100095183,100095183,126398273,95676211,143843649,143843649,143843649,143843649,95676211,95676211,95676211,95676211,67388104,123213798,119726616,154422962,174072210],[5986083,5986083,5986083,5986083,5986083,3957042,3957042,2876462,3957042,3957042,3089651,4143848,2690025,2690025,2690025,2690025,4143848,4143848,4143848,4143848,5970905,3178814,3276453,2497384,2186703]⟩,
⟨66736,121600164590,18737263663,128310011,3036123,94698049,4185199,[64841801,64841802,64841801,64841801,64841801,98721512,98721512,133496387,98721512,98721512,125191202,94762528,142469978,142469978,142469978,142469978,94762528,94762528,94762528,94762528,67002779,123213798,119726616,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,4015112,4015112,2917254,4015112,4015112,3123448,4182473,2720191,2720191,2720191,2720191,4182473,4182473,4182473,4182473,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,121600164590,18737263663,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,98721512,98721512,133496387,98721512,98721512,125191202,94762528,142469978,142469978,142469978,142469978,94762528,94762528,94762528,94762528,67002779,123213798,119726616,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,4015112,4015112,2917254,4015112,4015112,3123448,4182473,2720191,2720191,2720191,2720191,4182473,4182473,4182473,4182473,6005881,3178814,3276453,2498629,2186703]⟩,
⟨53888,119727726151,10810776181,0,0,0,0,[106416165,106416165,106416165,106416165,106416165,122726252,122726253,136554239,122726253,122726253,146284644,107168382,166474718,166474718,166474718,166474718,107168383,107168383,107168383,107168383,73736308,123213798,119726616,155654252,174072210],[3708434,3708434,3708434,3708434,3708434,3192465,3192465,2850103,3192465,3192465,2636420,3682279,2296683,2296683,2296683,2296683,3682279,3682279,3682279,3682279,5437963,3178814,3276453,2476879,2186703]⟩,
⟨49888,119727726151,8758675583,0,0,0,0,[124379841,124379841,124379841,124379841,124379841,122726253,122726253,136554239,122726253,122726253,155398813,107168383,176846817,176846817,176846817,176846817,107168382,107168383,107168383,107168383,76645768,123213798,119726616,156218567,174072210],[3146165,3146165,3146165,3146165,3146165,3192465,3192465,2850103,3192465,3192465,2481133,3682279,2153190,2153190,2153190,2153190,3682279,3682279,3682279,3682279,5226006,3178814,3276453,2467482,2186703]⟩,
⟨53272,119766639938,11923940638,0,0,0,0,[108347467,108347467,108347467,108347467,108347467,123841372,123841373,136554239,123841373,123841373,147264522,107168382,167589838,167589838,167589838,167589838,107168383,107168383,107168383,107168383,74049108,123213798,119726616,155714922,174072210],[3641281,3641281,3641281,3641281,3641281,3161242,3161242,2850103,3161242,3161242,2616596,3682279,2278113,2278113,2278113,2278113,3682279,3682279,3682279,3682279,5413063,3178814,3276453,2475869,2186703]⟩,
⟨58946,119856099389,14365038003,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,126404937,126404937,136554239,126404937,126404937,149517178,107168382,170153403,170153403,170153403,170153403,107168382,107168382,107168382,107168382,74768209,123213798,119726616,155854398,174072210],[3486904,3486904,3486904,3486904,3486904,3089464,3089464,2850103,3089464,3089464,2579082,3682279,2235421,2235421,2235421,2235421,3682279,3682279,3682279,3682279,5355886,3178814,3276453,2473546,2186703]⟩,
⟨51784,119727726151,9171609506,0,0,0,0,[97144739,97144739,97144739,97144739,97144739,117372997,117372997,146887212,117372997,117372997,141580632,107168382,161121463,161121463,161121463,161121463,107168382,107168382,107168382,107168382,72234675,123213799,121395976,155362997,174072210],[4081768,4081768,4081768,4081768,4081768,3342353,3342353,2623187,3342353,3342353,2739721,3682279,2385832,2385832,2385832,2385832,3682279,3682279,3682279,3682279,5557503,3178814,3229712,2481730,2186703]⟩,
⟨46746,119727726151,6719338410,0,0,0,0,[132262741,132262741,132262741,132262741,132262741,122726253,122726253,136554239,122726253,122726253,155398813,107168383,181398347,181398347,181398347,181398347,107168382,107168383,107168383,107168383,77922510,123213798,119726616,156466203,174072210],[2944345,2944345,2944345,2944345,2944345,3192465,3192465,2850103,3192465,3192465,2481133,3682279,2098216,2098216,2098216,2098216,3682279,3682279,3682279,3682279,5137688,3178814,3276453,2463358,2186703]⟩,
⟨49416,119727726151,8604012346,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,122726253,122726253,136554239,122726253,122726253,146379860,107168383,166583076,166583076,166583076,166583076,107168382,107168383,107168383,107168383,73766703,123213798,119726616,155660147,174072210],[3701908,3701908,3701908,3701908,3701908,3192465,3192465,2850103,3192465,3192465,2634329,3682279,2294879,2294879,2294879,2294879,3682279,3682279,3682279,3682279,5435544,3178814,3276453,2476781,2186703]⟩,
⟨48940,119727726151,9298290865,0,0,0,0,[104898824,104898824,104898824,104898824,104898824,121850151,121850151,136554239,121850151,121850151,145514796,107168382,165598617,165598617,165598617,165598617,107168383,107168383,107168383,107168383,73490554,123213798,119726616,155606586,174072210],[3761192,3761192,3761192,3761192,3761192,3216995,3216995,2850103,3216995,3216995,2653326,3682279,2311273,2311273,2311273,2311273,3682279,3682279,3682279,3682279,5457527,3178814,3276453,2477673,2186703]⟩,
⟨54848,119752020711,11337910177,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422442,136554239,123422442,123422442,150733211,107168382,171537273,171537273,171537273,170456466,107168383,107168383,107168383,107168383,75156396,123213798,119726616,155929691,174072210],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2850103,3172972,3172972,2558831,3682279,2217320,2217320,2217320,2230374,3682279,3682279,3682279,3682279,5329034,3178814,3276453,2472292,2186703]⟩,
⟨50132,119727726151,8724993758,0,0,0,0,[97144739,97144739,97144739,97144739,97144739,117372997,117372997,158717900,117372997,117372997,141580632,107168382,161121463,161121463,161121463,161121463,107168382,107168383,107168383,107168383,72234675,123213798,126739071,155362997,174072210],[4081768,4081768,4081768,4081768,4081768,3342353,3342353,2425860,3342353,3342353,2739721,3682279,2385832,2385832,2385832,2385832,3682279,3682279,3682279,3682279,5557503,3178814,3080108,2481730,2186703]⟩,
⟨72374,130122532978,26168138512,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,141694079,141694079,190771607,141694079,141694079,162952050,123345315,170456466,185442545,185442545,185442545,123345315,123345315,123345315,123345315,79056941,132228094,128485789,156686236,174072210],[2790530,2790530,2790530,2790530,2790530,2737230,2737230,1985004,2737230,2737230,2355347,3175132,2230374,2049369,2049369,2049369,3175132,3175132,3175132,3175132,5059213,2945106,3031201,2459693,2186703]⟩]
private theorem success : checkAll pk1_26_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_0_0 lg mn ≤ 121986357219281126 := by decide +kernel
theorem cert : Cert pk1_26_18_0_0 ![5000000000000,1490000000000,0,0] 121986357219281126 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_0_0 121986357219281126 ≤ 124567885414146588 := by decide +kernel
end pk1_26_18_0_0_v

namespace pk1_26_18_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1104313912991,3900808483,0,22807651],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![788352007444,3951357180,11089868277,477580867],
![3676665120,78442110438,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1736994525401,390275264461,71767643884,1754774601],
![4480587730519,0,0,0],
![40248199498351,0,0,0],
![0,894319424880,22214302260,0],
![20479107148064,2636475511,26606804849,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029074997,130181875031,26181074453,382307329]
  | some i => match i.val with
    | 1 => ![440665677612,121655671148,18746772573,406538938]
    | 3 => ![415912314697,121655671148,18746772573,432250768]
    | 4 => ![415912314697,121655671148,18746772573,432250768]
    | 5 => ![1107226692859,119782390017,18716752130,523298250]
    | 7 => ![1294132896129,119782390017,18716752130,523298250]
    | 9 => ![1127321142505,119821321317,18716752130,523298250]
    | 10 => ![1173516848108,119910821030,18716752130,523298250]
    | 12 => ![1010760602720,119782390017,20132658205,559207940]
    | 13 => ![1376152166490,119782390017,18716752130,523298250]
    | 15 => ![1109179169876,119782390017,18716752130,523298250]
    | 16 => ![1091439284965,119782390017,18716752130,523298250]
    | 17 => ![1198454566870,119806695511,18716752130,523298250]
    | 18 => ![1010760602720,119782390017,21754191249,559207940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,100095183,100095183,135353936,100095183,100095183,126398273,95676211,143843649,143843649,143843649,143843649,95676211,95676211,95676211,95676211,67388104,123213798,119726616,148117535,167105505],[5986083,5986083,5986083,5986083,5986083,3957042,3957042,2876462,3957042,3957042,3089651,4143848,2690025,2690025,2690025,2690025,4143848,4143848,4143848,4143848,5970905,3178814,3276453,2602390,2286179]⟩,
⟨66736,121600164590,18737263663,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,98721512,98721512,133496387,98721512,98721512,125191202,94762528,142469978,142469978,142469978,142469978,94762528,94762528,94762528,94762528,67002779,123213798,119726616,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,4015112,4015112,2917254,4015112,4015112,3123448,4182473,2720191,2720191,2720191,2720191,4182473,4182473,4182473,4182473,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,121600164590,18737263663,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,98721512,98721512,133496387,98721512,98721512,125191202,94762528,142469978,142469978,142469978,142469978,94762528,94762528,94762528,94762528,67002779,123213798,119726616,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,4015112,4015112,2917254,4015112,4015112,3123448,4182473,2720191,2720191,2720191,2720191,4182473,4182473,4182473,4182473,6005881,3178814,3276453,2603635,2286179]⟩,
⟨53888,119727726151,10810776181,0,0,0,0,[106416165,106416165,106416165,106416165,106416165,122726252,122726253,136554239,122726253,122726253,146284644,107168382,166474718,166474718,166474718,166474718,107168382,107168383,107168383,107168383,73736308,123213798,119726616,149348825,167105505],[3708434,3708434,3708434,3708434,3708434,3192465,3192465,2850103,3192465,3192465,2636420,3682279,2296683,2296683,2296683,2296683,3682279,3682279,3682279,3682279,5437963,3178814,3276453,2581885,2286179]⟩,
⟨49888,119727726151,8758675583,0,0,0,0,[124379841,124379841,124379841,124379841,124379841,122726253,122726253,136554239,122726253,122726253,155398813,107168382,176846817,176846817,176846817,176846817,107168382,107168383,107168383,107168383,76645768,123213799,119726616,149913140,167105505],[3146165,3146165,3146165,3146165,3146165,3192465,3192465,2850103,3192465,3192465,2481133,3682279,2153190,2153190,2153190,2153190,3682279,3682279,3682279,3682279,5226006,3178814,3276453,2572487,2286179]⟩,
⟨53272,119766639938,11923940638,0,0,0,0,[108347467,108347467,108347467,108347467,108347467,123841372,123841373,136554239,123841373,123841373,147264522,107168382,167589838,167589838,167589838,167589838,107168382,107168382,107168382,107168382,74049108,123213798,119726616,149409495,167105505],[3641281,3641281,3641281,3641281,3641281,3161242,3161242,2850103,3161242,3161242,2616596,3682279,2278113,2278113,2278113,2278113,3682279,3682279,3682279,3682279,5413063,3178814,3276453,2580875,2286179]⟩,
⟨58946,119856099389,14365038003,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,126404937,126404937,136554239,126404937,126404937,149517178,107168382,170153403,170153403,170153403,170153403,107168382,107168382,107168382,107168382,74768209,123213798,119726616,149548971,167105505],[3486904,3486904,3486904,3486904,3486904,3089464,3089464,2850103,3089464,3089464,2579082,3682279,2235421,2235421,2235421,2235421,3682279,3682279,3682279,3682279,5355886,3178814,3276453,2578552,2286179]⟩,
⟨51784,119727726151,9171609506,0,0,0,0,[97144739,97144739,97144739,97144739,97144739,117372997,117372997,146887212,117372997,117372997,141580632,107168382,161121463,161121463,161121463,161121463,107168382,107168383,107168383,107168383,72234675,123213799,121395976,149057570,167105505],[4081768,4081768,4081768,4081768,4081768,3342353,3342353,2623187,3342353,3342353,2739721,3682279,2385832,2385832,2385832,2385832,3682279,3682279,3682279,3682279,5557503,3178814,3229712,2586736,2286179]⟩,
⟨46746,119727726151,6719338410,0,0,0,0,[132262741,132262741,132262741,132262741,132262741,122726252,122726252,136554239,122726252,122726252,159398333,107168382,181398347,181398347,170456466,170456466,107168382,107168383,107168382,107168382,77922510,123213798,119726616,150160776,167105505],[2944345,2944345,2944345,2944345,2944345,3192465,3192465,2850103,3192465,3192465,2414528,3682279,2098216,2098216,2230374,2230374,3682279,3682279,3682279,3682279,5137688,3178814,3276453,2568364,2286179]⟩,
⟨49416,119727726151,8604012346,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,122726253,122726253,136554239,122726253,122726253,146379860,107168382,166583076,166583076,166583076,166583076,107168382,107168383,107168383,107168383,73766703,123213798,119726616,149354720,167105505],[3701908,3701908,3701908,3701908,3701908,3192465,3192465,2850103,3192465,3192465,2634329,3682279,2294879,2294879,2294879,2294879,3682279,3682279,3682279,3682279,5435544,3178814,3276453,2581787,2286179]⟩,
⟨48940,119727726151,9298290865,0,0,0,0,[104898824,104898824,104898824,104898824,104898824,121850151,121850151,136554239,121850151,121850151,145514796,107168382,165598617,165598617,165598617,165598617,107168382,107168382,107168382,107168382,73490554,123213798,119726616,149301159,167105505],[3761192,3761192,3761192,3761192,3761192,3216995,3216995,2850103,3216995,3216995,2653326,3682279,2311273,2311273,2311273,2311273,3682279,3682279,3682279,3682279,5457527,3178814,3276453,2582679,2286179]⟩,
⟨54848,119752020711,11337910177,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422442,136554239,123422442,123422442,150733211,107168382,171537273,171537273,171537273,171537273,107168382,107168382,107168382,107168382,75156396,123213798,119726616,149624264,167105505],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2850103,3172972,3172972,2558831,3682279,2217320,2217320,2217320,2217320,3682279,3682279,3682279,3682279,5329034,3178814,3276453,2577298,2286179]⟩,
⟨50132,119727726151,8724993758,0,0,0,0,[97144739,97144739,97144739,97144739,97144739,117372997,117372997,158717900,117372997,117372997,141580632,107168382,161121463,161121463,161121463,161121463,107168382,107168382,107168382,107168382,72234675,123213798,123307301,149057570,167105505],[4081768,4081768,4081768,4081768,4081768,3342353,3342353,2425860,3342353,3342353,2739721,3682279,2385832,2385832,2385832,2385832,3682279,3682279,3682279,3682279,5557503,3178814,3176196,2586736,2286179]⟩,
⟨72374,130122532978,26168138512,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,141694079,141694079,190771607,141694079,141694079,162952050,123345315,185442545,170456466,185442545,185442545,123345315,123345315,123345315,123345315,79056941,132228094,128485789,150380809,167105505],[2790530,2790530,2790530,2790530,2790530,2737230,2737230,1985004,2737230,2737230,2355347,3175132,2049369,2230374,2049369,2049369,3175132,3175132,3175132,3175132,5059213,2945106,3031201,2564699,2286179]⟩]
private theorem success : checkAll pk1_26_18_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_16_0 lg mn ≤ 119923734673336683 := by decide +kernel
theorem cert : Cert pk1_26_18_16_0 ![5000000000000,1490000000000,0,0] 119923734673336683 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_16_0 119923734673336683 ≤ 122527217316266922 := by decide +kernel
end pk1_26_18_16_0_v

namespace pk1_26_18_18_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54895689157,0,0,520961333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1426537156122,5155239844,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813137342112,4270150444,11685714068,466571530],
![3501243796,78256452258,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1593836951857,390275264461,71767643884,569748673],
![4480587730519,0,0,1099507284],
![0,0,0,85518648],
![40248199498351,894319424880,21921646670,0],
![20479282569388,2636475509,26899460438,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942746304328,119338951821,21552431783,461888640]
  | some i => match i.val with
    | 1 => ![440665677613,124295870852,18150926781,406538938]
    | 3 => ![415912314698,124295870852,18150926781,431587658]
    | 4 => ![415912314698,124295870852,18150926781,431587658]
    | 5 => ![757384725949,118394823574,18120906340,581930158]
    | 7 => ![991131498735,118394823574,18120906340,557115237]
    | 9 => ![742362742041,118445346565,18120906340,594757484]
    | 10 => ![829016951058,118515896873,18120906340,557115237]
    | 12 => ![663751999313,118394823574,18598067945,668099999]
    | 13 => ![1054720313432,118394823574,18120906340,557115237]
    | 15 => ![853685728117,118394823574,18120906340,557115237]
    | 16 => ![663751943434,118394823574,18120906340,668099999]
    | 17 => ![835597411345,118411771356,18120906340,557115237]
    | 18 => ![663751999313,118394823574,21020050764,668099999]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2863447,100334165,3946940,[61152837,61152837,61152837,61152837,61152837,106664081,106664081,132206956,106664081,106664081,133379109,100960302,151787973,151787973,151787973,151787973,100960302,100960302,100960302,100960302,67388104,123213798,119726616,148117535,167105505],[6596965,6596965,6596965,6596965,6596965,3699813,3699813,2945570,3699813,3699813,2919830,3920470,2541265,2541265,2541265,2541265,3920470,3920470,3920470,3920470,5970905,3178814,3276453,2602390,2286179]⟩,
⟨66736,124239176606,18141685911,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,105290410,105290410,132206956,105290410,105290410,132172037,100046618,150414303,150414303,150414303,150414303,100046618,100046618,100046618,100046618,67002779,123213798,119726616,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,3747577,3747577,2945570,3747577,3747577,2946337,3959095,2564142,2564142,2564142,2564142,3959095,3959095,3959095,3959095,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,124239176606,18141685911,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,105290410,105290410,132206956,105290410,105290410,132172037,100046618,150414303,150414303,150414303,150414303,100046618,100046618,100046618,100046618,67002779,123213798,119726616,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,3747577,3747577,2945570,3747577,3747577,2946337,3959095,2564142,2564142,2564142,2564142,3959095,3959095,3959095,3959095,6005881,3178814,3276453,2603635,2286179]⟩,
⟨53888,118340783902,11118447612,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,118912827,118912828,132206956,118912828,118912828,146146477,107168382,166317482,166317482,166317482,166317482,107168382,107168382,107168382,107168382,71463753,123213799,119726616,148908043,167105505],[4247622,4247622,4247622,4247622,4247622,3299239,3299239,2945570,3299239,3299239,2639454,3682279,2299302,2299302,2299302,2299302,3682279,3682279,3682279,3682279,5618873,3178814,3276453,2589226,2286179]⟩,
⟨49888,118340783902,9059154038,0,0,0,0,[122306794,122306794,122306794,122306794,122306794,118912828,118912828,132206956,118912828,118912828,157544737,107168382,170456466,179288920,179288920,179288920,107168382,107168382,107168382,107168382,75102349,123213798,119726616,149613781,167105505],[3204210,3204210,3204210,3204210,3204210,3299239,3299239,2945570,3299239,3299239,2445397,3682279,2230374,2123694,2123694,2123694,3682279,3682279,3682279,3682279,5332772,3178814,3276453,2577473,2286179]⟩,
⟨53272,118391284165,12213883387,0,0,0,0,[91608441,91608441,91608441,91608441,91608441,120359971,120359971,132206956,120359971,120359971,145413960,107168382,165483864,165483864,165483864,165483864,107168382,107168382,107168382,107168382,71229916,123213799,119726616,148862688,167105505],[4341251,4341251,4341251,4341251,4341251,3258720,3258720,2945570,3258720,3258720,2655540,3682279,2313184,2313184,2313184,2313184,3682279,3682279,3682279,3682279,5637488,3178814,3276453,2589981,2286179]⟩,
⟨58946,118461802737,14673607904,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,122380763,122380764,132206956,122380764,122380764,149639500,107168382,170292609,170292609,170292609,170292609,107168382,107168382,107168382,107168382,72578809,123213799,119726616,149124318,167105505],[3863766,3863766,3863766,3863766,3863766,3202139,3202138,2945570,3202138,3202138,2577044,3682279,2233103,2233103,2233103,2233103,3682279,3682279,3682279,3682279,5530108,3178814,3276453,2585624,2286179]⟩,
⟨51784,118340783902,9481065867,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,135690864,115997570,115997570,141580632,107168382,161121463,161121463,161121463,161121463,107168382,107168383,107168383,107168383,70006226,123213798,120289464,148625343,167105505],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2869063,3380864,3380864,2739721,3682279,2385832,2385832,2385832,2385832,3682279,3682279,3682279,3682279,5734901,3178814,3260694,2593934,2286179]⟩,
⟨46746,118340783902,7018349619,0,0,0,0,[130153744,130153744,130153744,130153744,130153744,118912828,118912828,132206956,118912828,118912828,160645542,107168382,182817695,170456466,182817695,170456466,107168382,107168382,107168382,107168382,76092199,123213798,119726616,149805771,167105505],[2990660,2990660,2990660,2990660,2990660,3299239,3299239,2945570,3299239,3299239,2393758,3682279,2081073,2230374,2081073,2230374,3682279,3682279,3682279,3682279,5264299,3178814,3276453,2574276,2286179]⟩,
⟨49416,118340783902,8902758459,0,0,0,0,[105345816,105345816,105345816,105345816,105345816,118912828,118912828,132206956,118912828,118912828,150842429,107168382,171661565,171661565,171661565,170456466,107168382,107168382,107168382,107168382,72962812,123213798,119726616,149198799,167105505],[3745650,3745650,3745650,3745650,3745650,3299239,3299239,2945570,3299239,3299239,2557012,3682279,2215819,2215819,2215819,2230374,3682279,3682279,3682279,3682279,5499539,3178814,3276453,2584384,2286179]⟩,
⟨48940,118340783902,9586790132,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,132206956,115997570,115997570,141580632,107168382,161121463,161121463,161121463,161121463,107168382,107168382,107168382,107168382,70006226,123213798,119726616,148625343,167105505],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2945570,3380864,3380864,2739721,3682279,2385832,2385832,2385832,2385832,3682279,3682279,3682279,3682279,5734901,3178814,3276453,2593934,2286179]⟩,
⟨54848,118357724060,11648529116,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,119398267,119398268,132206956,119398268,119398268,149960393,107168382,170657791,170657791,170657791,170657791,107168382,107168382,107168382,107168382,72681245,123213798,119726616,149144186,167105505],[3829438,3829438,3829438,3829438,3829438,3285647,3285647,2945570,3285647,3285647,2571701,3682279,2227943,2227943,2227943,2227943,3682279,3682279,3682279,3682279,5521953,3178814,3276453,2585293,2286179]⟩,
⟨50132,118340783902,9027497528,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,153361619,115997570,115997570,141580632,107168382,161121463,161121463,161121463,161121463,107168382,107168383,107168383,107168383,70006226,123213798,123144291,148625343,167105505],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2515059,3380864,3380864,2739721,3682279,2385832,2385832,2385832,2385832,3682279,3682279,3682279,3682279,5734901,3178814,3180760,2593934,2286179]⟩,
⟨63174,119284487434,21541628628,0,0,0,0,[116335981,116335981,116335981,116335981,116335981,131479951,131479951,157031717,131479951,131479951,155185308,117466338,176603844,176603844,170456466,176603844,117466338,117466338,117466338,117466338,74349163,124152366,123737220,149467694,167105505],[3371389,3371389,3371389,3371389,3371389,2961536,2961536,2453940,2961536,2961536,2484689,3339740,2156125,2156125,2230374,2156125,3339740,3339740,3339740,3339740,5389176,3152535,3164158,2579906,2286179]⟩]
private theorem success : checkAll pk1_26_18_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_18_0 lg mn ≤ 111993979307828141 := by decide +kernel
theorem cert : Cert pk1_26_18_18_0 ![5000000000000,1490000000000,0,0] 111993979307828141 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_18_0 111993979307828141 ≤ 114489983921115956 := by decide +kernel
end pk1_26_18_18_0_v

namespace pk1_26_18_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54895689157,0,0,520961333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5155239844,0,0],
![1426537156122,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813137342112,4270150444,3897839677,466571530],
![3501254841,78256452258,7787874393,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1593836951856,240172883097,71767643884,1669255955],
![4480587730519,150102381366,0,0],
![0,0,0,85518648],
![42336613645762,894319424880,51245516602,0],
![21289017701980,0,3845625029,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942746293283,119338951821,21552431783,461888640]
  | some i => match i.val with
    | 1 => ![440665661629,124295870852,18150926781,406538938]
    | 3 => ![415912303651,124295870852,18150926781,431587658]
    | 4 => ![415912303651,124295870852,18150926781,431587658]
    | 5 => ![757384709966,118394823574,18120906315,581930158]
    | 7 => ![991131482751,118394823574,18120906315,557115237]
    | 9 => ![742362726058,118445346565,18120906315,594757484]
    | 10 => ![829016935075,118515896873,18120906315,557115237]
    | 12 => ![663751988268,118394823574,18598084086,668099999]
    | 13 => ![1054720297450,118394823574,18120906315,557115237]
    | 15 => ![853685712134,118394823574,18120906315,557115237]
    | 16 => ![663751927451,118394823574,18120906315,668099999]
    | 17 => ![835597395361,118411771356,18120906315,557115237]
    | 18 => ![663751988268,118394823574,21020066906,668099999]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2863447,100334165,3946940,[61152837,61152837,61152837,61152837,61152837,106664081,106664081,132206956,106664081,106664081,133379109,100960302,151787973,151787973,151787973,151787973,100960302,100960302,100960302,100960302,67388104,123213798,119726616,154422962,174072210],[6596965,6596965,6596965,6596965,6596965,3699813,3699813,2945570,3699813,3699813,2919830,3920470,2541265,2541265,2541265,2541265,3920470,3920470,3920470,3920470,5970905,3178814,3276453,2497384,2186703]⟩,
⟨66736,124239176606,18141685911,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,105290410,105290410,132206956,105290410,105290410,132172037,100046618,150414303,150414303,150414303,150414303,100046618,100046618,100046618,100046618,67002779,123213798,119726616,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,3747577,3747577,2945570,3747577,3747577,2946337,3959095,2564142,2564142,2564142,2564142,3959095,3959095,3959095,3959095,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,124239176606,18141685911,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,105290410,105290410,132206956,105290410,105290410,132172037,100046618,150414303,150414303,150414303,150414303,100046618,100046618,100046618,100046618,67002778,123213798,119726616,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,3747577,3747577,2945570,3747577,3747577,2946337,3959095,2564142,2564142,2564142,2564142,3959095,3959095,3959095,3959095,6005881,3178814,3276453,2498629,2186703]⟩,
⟨53888,118340783902,11118447612,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,118912827,118912828,132206956,118912828,118912828,146146477,107168382,166317482,166317482,166317482,166317482,107168382,107168382,107168382,107168382,71463753,123213798,119726616,155213470,174072210],[4247622,4247622,4247622,4247622,4247622,3299239,3299239,2945570,3299239,3299239,2639454,3682279,2299302,2299302,2299302,2299302,3682279,3682279,3682279,3682279,5618873,3178814,3276453,2484220,2186703]⟩,
⟨49888,118340783902,9059154038,0,0,0,0,[122306794,122306794,122306794,122306794,122306794,118912828,118912828,132206956,118912828,118912828,157544737,107168382,179288920,179288920,179288920,179288920,107168382,107168382,107168382,107168382,75102349,123213798,119726616,155919208,174072210],[3204210,3204210,3204210,3204210,3204210,3299239,3299239,2945570,3299239,3299239,2445397,3682279,2123694,2123694,2123694,2123694,3682279,3682279,3682279,3682279,5332772,3178814,3276453,2472467,2186703]⟩,
⟨53272,118391284165,12213883387,0,0,0,0,[91608441,91608441,91608441,91608441,91608441,120359971,120359971,132206956,120359971,120359971,145413960,107168382,165483864,165483864,165483864,165483864,107168382,107168382,107168382,107168382,71229916,123213798,119726616,155168115,174072210],[4341251,4341251,4341251,4341251,4341251,3258720,3258720,2945570,3258720,3258720,2655540,3682279,2313184,2313184,2313184,2313184,3682279,3682279,3682279,3682279,5637488,3178814,3276453,2484975,2186703]⟩,
⟨58946,118461802737,14673607904,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,122380763,122380764,132206956,122380763,122380763,149639500,107168382,170292609,170292609,170292609,170292609,107168382,107168382,107168382,107168382,72578809,123213798,119726616,155429745,174072210],[3863766,3863766,3863766,3863766,3863766,3202139,3202138,2945570,3202139,3202139,2577044,3682279,2233103,2233103,2233103,2233103,3682279,3682279,3682279,3682279,5530108,3178814,3276453,2480618,2186703]⟩,
⟨51784,118340783902,9481065867,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,135690864,115997570,115997570,141580632,107168383,161121463,161121463,161121463,161121463,107168382,107168382,107168382,107168382,70006226,123213799,120289464,154930770,174072210],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2869063,3380864,3380864,2739721,3682279,2385832,2385832,2385832,2385832,3682279,3682279,3682279,3682279,5734901,3178814,3260694,2488928,2186703]⟩,
⟨46746,118340783902,7018349619,0,0,0,0,[130153744,130153744,130153744,130153744,130153744,118912828,118912828,132206956,118912828,118912828,160645542,107168382,170456466,170456466,182817695,182817695,107168382,107168382,107168382,107168382,76092199,123213798,119726616,156111198,174072210],[2990660,2990660,2990660,2990660,2990660,3299239,3299239,2945570,3299239,3299239,2393758,3682279,2230374,2230374,2081073,2081073,3682279,3682279,3682279,3682279,5264299,3178814,3276453,2469270,2186703]⟩,
⟨49416,118340783902,8902758459,0,0,0,0,[105345816,105345816,105345816,105345816,105345816,118912828,118912828,132206956,118912828,118912828,150842429,107168382,171661565,171661565,171661565,171661565,107168382,107168382,107168382,107168382,72962812,123213798,119726616,155504226,174072210],[3745650,3745650,3745650,3745650,3745650,3299239,3299239,2945570,3299239,3299239,2557012,3682279,2215819,2215819,2215819,2215819,3682279,3682279,3682279,3682279,5499539,3178814,3276453,2479378,2186703]⟩,
⟨48940,118340783902,9586790132,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,132206956,115997570,115997570,141580632,107168382,161121463,161121463,161121463,161121463,107168382,107168382,107168382,107168382,70006226,123213798,119726616,154930770,174072210],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2945570,3380864,3380864,2739721,3682279,2385832,2385832,2385832,2385832,3682279,3682279,3682279,3682279,5734901,3178814,3276453,2488928,2186703]⟩,
⟨54848,118357724060,11648529116,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,119398267,119398268,132206956,119398268,119398268,149960393,107168382,170657791,170657791,170657791,170657791,107168382,107168382,107168382,107168382,72681245,123213798,119726616,155449613,174072210],[3829438,3829438,3829438,3829438,3829438,3285647,3285647,2945570,3285647,3285647,2571701,3682279,2227943,2227943,2227943,2227943,3682279,3682279,3682279,3682279,5521953,3178814,3276453,2480287,2186703]⟩,
⟨50132,118340783902,9027497528,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,153361619,115997570,115997570,141580632,107168382,161121463,161121463,161121463,161121463,107168382,107168383,107168382,107168382,70006226,123213799,123144291,154930770,174072210],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2515059,3380864,3380864,2739721,3682279,2385832,2385832,2385832,2385832,3682279,3682279,3682279,3682279,5734901,3178814,3180760,2488928,2186703]⟩,
⟨63174,119284487434,21541628628,0,0,0,0,[116335981,116335981,116335981,116335981,116335981,131479951,131479951,157031717,131479951,131479951,155185308,117466338,176603844,176603844,176603844,176603844,117466338,117466338,117466338,117466338,74349163,124152366,123737220,155773121,174072210],[3371389,3371389,3371389,3371389,3371389,2961536,2961536,2453940,2961536,2961536,2484689,3339740,2156125,2156125,2156125,2156125,3339740,3339740,3339740,3339740,5389176,3152535,3164158,2474900,2186703]⟩]
private theorem success : checkAll pk1_26_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_2_0 lg mn ≤ 114056601873290387 := by decide +kernel
theorem cert : Cert pk1_26_18_2_0 ![5000000000000,1490000000000,0,0] 114056601873290387 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_2_0 114056601873290387 ≤ 116530652043088121 := by decide +kernel
end pk1_26_18_2_0_v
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

namespace pk1_26_26_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54895689157,0,0,520961333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1426537156122,20817877788,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6217312812,8435195218,489509939],
![0,35337661204,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1979818699964,307677634386,59270685009,2002347888],
![3492077870854,109665665637,0,0],
![43752279099431,0,0,160616246],
![0,706698078098,66992994329,0],
![21292518956821,201590292208,3845625030,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942746293283,109334252390,23480355092,461888985]
  | some i => match i.val with
    | 1 => ![440665661629,124295870852,18150926781,406538938]
    | 3 => ![415912303651,124295870852,18150926781,431587658]
    | 4 => ![415912303651,124295870852,18150926781,431587658]
    | 5 => ![757384709966,102732185631,18120906314,664786842]
    | 7 => ![991131482751,102666833330,18120906314,664786842]
    | 9 => ![742362726058,102782708622,18120906314,664786842]
    | 10 => ![829016935075,102853258930,18147535763,664786842]
    | 12 => ![663751988268,102666833330,18598084162,668099999]
    | 13 => ![1034447657364,102666833330,18120906314,664786842]
    | 15 => ![837607171536,102666833330,18120906314,664786842]
    | 16 => ![635058298701,103915081736,18120906314,699658583]
    | 17 => ![835597395361,102749133412,18120906314,664786842]
    | 18 => ![652276826190,102666833330,21146318896,679638398]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2863447,100334165,3946940,[61152837,61152837,61152837,61152837,61152837,106664081,106664081,132206956,106664081,106664081,93727848,95481128,106664081,106664081,106664081,106664081,95481128,95481128,95481128,95481128,60738826,103705392,101164830,154422962,174072210],[6596965,6596965,6596965,6596965,6596965,3699813,3699813,2945570,3699813,3699813,4234202,4152095,3699813,3699813,3699813,3699813,4152095,4152095,4152095,4152095,6644697,3804426,3911824,2497384,2186703]⟩,
⟨66736,124239176606,18141685911,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,105290410,105290410,132206956,105290410,105290410,92520776,95481128,105290410,105290410,105290410,105290410,95481128,95481128,95481128,95481128,60353500,103358206,101164830,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,3747577,3747577,2945570,3747577,3747577,4295170,4152095,3747577,3747577,3747577,3747577,4152095,4152095,4152095,4152095,6689122,3819102,3911824,2498629,2186703]⟩,
⟨66736,124239176606,18141685911,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,105290410,105290410,132206956,105290410,105290410,92520776,95481128,105290410,105290410,105290410,105290410,95481128,95481128,95481128,95481128,60353500,103358206,101164830,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,3747577,3747577,2945570,3747577,3747577,4295170,4152095,3747577,3747577,3747577,3747577,4152095,4152095,4152095,4152095,6689122,3819102,3911824,2498629,2186703]⟩,
⟨53888,102685191764,14591395698,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,118912827,118912828,132206956,118912828,118912828,106495216,95481128,121193590,121193590,121193590,121193590,95481128,95481128,95481128,95481128,64814475,104061750,101164830,155213470,174072210],[4247622,4247622,4247622,4247622,4247622,3299239,3299239,2945570,3299239,3299239,3705685,4152095,3235379,3235379,3235379,3235379,4152095,4152095,4152095,4152095,6213383,3790298,3911824,2484220,2186703]⟩,
⟨49888,102619868862,12465061007,0,0,0,0,[122306794,122306794,122306794,122306794,122306794,117040923,117040924,132206956,117040924,117040924,117893476,95481128,134165027,134165027,134165027,134165027,95481128,95481128,95481128,95481128,68453071,103936882,101164830,155919208,174072210],[3204210,3204210,3204210,3204210,3204210,3351651,3351651,2945570,3351651,3351651,3327780,4152095,2902570,2902570,2902570,2902570,4152095,4152095,4152095,4152095,5874239,3794640,3911824,2472467,2186703]⟩,
⟨53272,102735692027,15514284278,0,0,0,0,[91608441,91608441,91608441,91608441,91608441,120359971,120359971,132206956,120359971,120359971,105762699,95481128,120359971,120359971,120359971,120359971,95481128,95481128,95481128,95481128,64580638,104111379,101164830,155168115,174072210],[4341251,4341251,4341251,4341251,4341251,3258720,3258720,2945570,3258720,3258720,3731155,4152095,3258720,3258720,3258720,3258720,4152095,4152095,4152095,4152095,6237389,3788572,3911824,2484975,2186703]⟩,
⟨58946,102806210599,18138325774,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,122380763,122380763,132206956,122380763,122380763,109988239,95481128,125168716,125168716,125168716,125168716,95481128,95481128,95481128,95481128,65929531,104111379,101164830,155429745,174072210],[3863766,3863766,3863766,3863766,3863766,3202139,3202139,2945570,3202139,3202139,3584231,4152095,3124077,3124077,3124077,3124077,4152095,4152095,4152095,4152095,6103299,3788572,3911824,2480618,2186703]⟩,
⟨51784,102619868862,12988736909,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,135690864,115997570,115997570,101929371,95481128,115997570,115997570,115997570,115997570,95481128,95481128,95481128,95481128,63356948,103936882,101727679,154930770,174072210],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2869063,3380864,3380864,3879504,4152095,3380864,3380864,3380864,3380864,4152095,4152095,4152095,4152095,6363019,3794640,3888031,2488928,2186703]⟩,
⟨46746,102619868862,10407625425,0,0,0,0,[127652063,127652063,127652063,127652063,127652063,117040923,117040923,132206956,117040923,117040923,120005715,95481128,136568795,136568795,136568795,136568795,95481128,95481128,95481128,95481128,69127348,103936882,101164830,156049990,174072210],[3054545,3054545,3054545,3054545,3054545,3351651,3351651,2945570,3351651,3351651,3268638,4152095,2849783,2849783,2849783,2849783,4152095,4152095,4152095,4152095,5813035,3794640,3911824,2470289,2186703]⟩,
⟨49416,102619868862,12289029415,0,0,0,0,[103361724,103361724,103361724,103361724,103361724,117040923,117040923,132206956,117040923,117040923,110407133,95481128,125645425,125645425,125645425,125645425,95481128,95481128,95481128,95481128,66063252,103936882,101164830,155455681,174072210],[3818954,3818954,3818954,3818954,3818954,3351651,3351651,2945570,3351651,3351651,3569666,4152095,3110730,3110730,3110730,3110730,4152095,4152095,4152095,4152095,6091161,3794640,3911824,2480186,2186703]⟩,
⟨48940,102935689927,12791219395,0,0,0,0,[78366912,78366912,78366912,78366912,78366912,114405254,114405254,132206956,114405254,114405254,100530170,95481128,114405254,114405254,114405254,114405254,95481128,95481128,95481128,95481128,62910290,104111379,101164830,154844137,174072210],[5106946,5106946,5106946,5106946,5106946,3430649,3430649,2945570,3430649,3430649,3938654,4152095,3430649,3430649,3430649,3430649,4152095,4152095,4152095,4152095,6408875,3788572,3911824,2490370,2186703]⟩,
⟨54848,102702131922,15136254208,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,119398267,119398268,132206956,119398268,119398268,110309131,95481128,125533898,125533898,125533898,125533898,95481128,95481128,95481128,95481128,66031967,104094132,101164830,155449613,174072210],[3829438,3829438,3829438,3829438,3829438,3285647,3285647,2945570,3285647,3285647,3573073,4152095,3113853,3113853,3113853,3113853,4152095,4152095,4152095,4152095,6094001,3789172,3911824,2480287,2186703]⟩,
⟨50132,102619868862,12456361315,0,0,0,0,[80491693,80491693,80491693,80491693,80491693,115360768,115360768,154282749,115360768,115360768,101369800,95481128,115360768,115360768,115360768,115360768,95481128,95481128,95481128,95481128,63178320,103936882,104731321,154896123,174072210],[4960815,4960815,4960815,4960815,4960815,3398694,3398694,2499719,3398694,3398694,3903160,4152095,3398694,3398694,3398694,3398694,4152095,4152095,4152095,4152095,6381358,3794640,3767017,2489505,2186703]⟩,
⟨63174,109284288597,23468684664,0,0,0,0,[116335981,116335981,116335981,116335981,116335981,131479951,131479951,171097819,131479951,131479951,115534047,114646770,131479951,131479951,131479951,131479951,114646770,114646770,114646770,114646770,67699885,109977436,107447906,155773121,174072210],[3371389,3371389,3371389,3371389,3371389,2961536,2961536,2222628,2961536,2961536,3393843,3422251,2961536,2961536,2961536,2961536,3422251,3422251,3422251,3422251,5942605,3584606,3672559,2474900,2186703]⟩]
private theorem success : checkAll pk1_26_26_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_10_0 lg mn ≤ 110010619962646595 := by decide +kernel
theorem cert : Cert pk1_26_26_10_0 ![5000000000000,1490000000000,0,0] 110010619962646595 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_10_0 110010619962646595 ≤ 112483218024911803 := by decide +kernel
end pk1_26_26_10_0_v

namespace pk1_26_26_18_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54895689157,0,0,520961333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8850006330,0,0],
![1426537156122,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189116364317,3580635605,0,0],
![1818211244,60877222624,10183701615,493596009],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2051362736946,400548207292,66880874645,1789908655],
![4094530840596,0,0,0],
![0,0,0,104037469],
![40800751580979,716276684078,28310428362,0],
![20480965601940,188475017952,26899460438,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942746304329,117001284615,22002904396,461889012]
  | some i => match i.val with
    | 1 => ![440665677614,124295870852,18150926781,406538938]
    | 3 => ![415912314699,124295870852,18150926781,431587658]
    | 4 => ![415912314699,124295870852,18150926781,431587658]
    | 5 => ![757384725950,114700057089,18120906340,586818192]
    | 7 => ![991131498736,114700057089,18120906340,586818192]
    | 9 => ![742362742042,114750580080,18120906340,594757484]
    | 10 => ![829016951059,114821130388,18120906340,586818192]
    | 12 => ![663751999314,114700057089,18598067561,668099999]
    | 13 => ![1054720313433,114700057089,18120906340,586818192]
    | 15 => ![853685728118,114700057089,18120906340,586818192]
    | 16 => ![663751943435,114700057089,18120906340,668099999]
    | 17 => ![835597411346,114717004870,18120906340,586818192]
    | 18 => ![663751999314,114700057089,20646389170,668099999]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2863447,100334165,3946940,[61152837,61152837,61152837,61152837,61152837,106664081,106664081,132206956,106664081,106664081,102949786,94258742,117158822,117158822,117158822,117158822,94258742,94258742,94258742,94258742,64796372,115463910,112196064,148117535,167105505],[6596965,6596965,6596965,6596965,6596965,3699813,3699813,2945570,3699813,3699813,3836368,4207388,3348350,3348350,3348350,3348350,4207388,4207388,4207388,4207388,6215241,3395806,3507463,2602390,2286179]⟩,
⟨66736,124239176606,18141685911,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,105290410,105290410,132206956,105290410,105290410,101742714,93153572,115785152,115785152,115785152,115785152,93153572,93153572,93153572,93153572,64411046,115463910,112196064,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,3747577,3747577,2945570,3747577,3747577,3887395,4263208,3386812,3386812,3386812,3386812,4263208,4263208,4263208,4263208,6254800,3395806,3507463,2603635,2286179]⟩,
⟨66736,124239176606,18141685911,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,105290410,105290410,132206956,105290410,105290410,101742714,93153572,115785152,115785152,115785152,115785152,93153572,93153572,93153572,93153572,64411046,115463910,112196064,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,3747577,3747577,2945570,3747577,3747577,3887395,4263208,3386812,3386812,3386812,3386812,4263208,4263208,4263208,4263208,6254800,3395806,3507463,2603635,2286179]⟩,
⟨53888,114647679500,11937705022,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,118912827,118912828,132206956,118912828,118912828,115717154,101767890,131688332,131688332,131688332,131688332,101767891,101767890,101767890,101767890,68872021,115463910,112196064,148908043,167105505],[4247622,4247622,4247622,4247622,4247622,3299239,3299239,2945570,3299239,3299239,3388716,3886331,2956960,2956960,2956960,2956960,3886331,3886331,3886331,3886331,5836211,3395806,3507463,2589226,2286179]⟩,
⟨49888,114647679500,9859258230,0,0,0,0,[122306794,122306794,122306794,122306794,122306794,118912828,118912828,132206956,118912828,118912828,127115414,101767890,144659769,144659769,144659769,144659769,101767890,101767890,101767890,101767890,72510617,115463910,112196064,149613781,167105505],[3204210,3204210,3204210,3204210,3204210,3299239,3299239,2945570,3299239,3299239,3069571,3886331,2672102,2672102,2672102,2672102,3886331,3886331,3886331,3886331,5535536,3395806,3507463,2577473,2286179]⟩,
⟨53272,114698179763,12992437462,0,0,0,0,[91608441,91608441,91608441,91608441,91608441,120359971,120359971,132206956,120359971,120359971,114984637,101767890,130854713,130854713,130854713,130854713,101767890,101767890,101767890,101767890,68638184,115463910,112196064,148862688,167105505],[4341251,4341251,4341251,4341251,4341251,3258720,3258720,2945570,3258720,3258720,3410503,3886331,2975266,2975266,2975266,2975266,3886331,3886331,3886331,3886331,5857436,3395806,3507463,2589981,2286179]⟩,
⟨58946,114768698335,15490923832,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,122380763,122380763,132206956,122380763,122380763,119210177,101767890,135663458,135663458,135663458,135663458,101767890,101767890,101767890,101767890,69987077,115463910,112196064,149124318,167105505],[3863766,3863766,3863766,3863766,3863766,3202139,3202139,2945570,3202139,3202139,3290913,3886331,2869664,2869664,2869664,2869664,3886331,3886331,3886331,3886331,5736426,3395806,3507463,2585624,2286179]⟩,
⟨51784,114647679500,10305076132,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,135690864,115997570,115997570,111151309,101767890,126492312,126492312,126492312,126492312,101767891,101767891,101767891,101767891,67414494,115463910,112758912,148625343,167105505],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2869063,3380864,3380864,3543790,3886331,3087017,3087017,3087017,3087017,3886331,3886331,3886331,3886331,5968510,3395806,3487893,2593934,2286179]⟩,
⟨46746,114647679500,7814546874,0,0,0,0,[130153744,130153744,130153744,130153744,130153744,118912828,118912828,132206956,118912828,118912828,130216219,101767890,148188544,148188544,148188544,148188544,101767890,101767890,101767890,101767890,73500467,115463910,112196064,149805771,167105505],[2990660,2990660,2990660,2990660,2990660,3299239,3299239,2945570,3299239,3299239,2989288,3886331,2601208,2601208,2601208,2601208,3886331,3886331,3886331,3886331,5456738,3395806,3507463,2574276,2286179]⟩,
⟨49416,114647679500,9698249825,0,0,0,0,[105345816,105345816,105345816,105345816,105345816,118912827,118912827,132206956,118912827,118912827,120413106,101767890,137032414,137032414,137032414,137032414,101767890,101767890,101767890,101767890,70371080,115463910,112196064,149198799,167105505],[3745650,3745650,3745650,3745650,3745650,3299239,3299239,2945570,3299239,3299239,3257232,3886331,2839602,2839602,2839602,2839602,3886331,3886331,3886331,3886331,5705857,3395806,3507463,2584384,2286179]⟩,
⟨48940,114647679500,10354996534,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,132206956,115997570,115997570,111151309,101767890,126492312,126492312,126492312,126492312,101767890,101767890,101767890,101767890,67414494,115463910,112196064,148625343,167105505],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2945570,3380864,3380864,3543790,3886331,3087017,3087017,3087017,3087017,3886331,3886331,3886331,3886331,5968510,3395806,3507463,2593934,2286179]⟩,
⟨54848,114664619657,12471272375,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,119398267,119398268,132206956,119398268,119398268,119531070,101767890,136028640,136028640,136028640,136028640,101767890,101767890,101767890,101767890,70089513,115463910,112196064,149144186,167105505],[3829438,3829438,3829438,3829438,3829438,3285647,3285647,2945570,3285647,3285647,3281928,3886331,2861645,2861645,2861645,2861645,3886331,3886331,3886331,3886331,5728271,3395806,3507463,2585293,2286179]⟩,
⟨50132,114647679500,9832994658,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,150635389,115997570,115997570,111151309,101767890,126492312,126492312,126492312,126492312,101767891,101767891,101767891,101767891,67414494,115463910,115173299,148625343,167105505],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2560460,3380864,3380864,3543790,3886331,3087017,3087017,3087017,3087017,3886331,3886331,3886331,3886331,5968510,3395806,3403943,2593934,2286179]⟩,
⟨63174,116947871823,21991898597,0,0,0,0,[116335981,116335981,116335981,116335981,116335981,131479951,131479951,160318359,131479951,131479951,124755985,114224057,141974693,141974693,141974693,141974693,114224057,114224057,114224057,114224057,71757431,117751585,116737647,149467694,167105505],[3371389,3371389,3371389,3371389,3371389,2961536,2961536,2399207,2961536,2961536,3135634,3436949,2731068,2731068,2731068,2731068,3436949,3436949,3436949,3436949,5595494,3331753,3360143,2579906,2286179]⟩]
private theorem success : checkAll pk1_26_26_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_18_0 lg mn ≤ 110045257659094813 := by decide +kernel
theorem cert : Cert pk1_26_26_18_0 ![5000000000000,1490000000000,0,0] 110045257659094813 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_18_0 110045257659094813 ≤ 112545149703686082 := by decide +kernel
end pk1_26_26_18_0_v

namespace pk1_26_26_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1071629732269,3106435072,0,28702667],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41497109651,8109578103,478096334],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2130875119562,417349868673,0,2189199992],
![3492077870854,0,58649791649,0],
![0,0,0,0],
![41663864952020,721489653358,61435337955,0],
![20482783813184,189428623806,3754140239,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029074998,131126583851,26000402165,382307353]
  | some i => match i.val with
    | 1 => ![440665677613,122853057597,18476543894,406538938]
    | 3 => ![415912314698,122853057597,18476543894,432250768]
    | 4 => ![415912314698,122853057597,18476543894,432250768]
    | 5 => ![1139910727565,120576763430,18446523454,647498125]
    | 7 => ![1312168550673,120436140410,18446523454,647498125]
    | 9 => ![1160005508421,120615694729,18446523454,647498125]
    | 10 => ![1206201214024,120705194441,18716752115,636079756]
    | 12 => ![1041577758221,120436140410,20260229981,647495199]
    | 13 => ![1376475095260,120436140410,18446523454,647498125]
    | 15 => ![1109179169877,120436140410,18446523454,647498125]
    | 16 => ![1104260716321,120507694399,18446523454,647498125]
    | 17 => ![1198454566871,120601068924,18446523454,647498125]
    | 18 => ![1007548757879,120436140410,24521307378,647495199]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,122797012397,18467156546,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,98281421,98281421,132901272,98281421,98281421,86361838,95481128,98281421,98281421,98281421,98281421,95481128,95481128,95481128,95481128,60738826,103358207,100432974,148117535,167105505],[5986083,5986083,5986083,5986083,5986083,4033717,4033717,2930323,4033717,4033717,4611682,4152095,4033717,4033717,4033717,4033717,4152095,4152095,4152095,4152095,6644697,3819102,3942763,2602390,2286179]⟩,
⟨66736,122797012397,18467156546,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,96907750,96907750,131043724,96907750,96907750,85154766,95481128,96907750,96907750,96907750,96907750,95481128,95481128,95481128,95481128,60353500,103358207,100432974,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,4091787,4091787,2971115,4091787,4091787,4683474,4152095,4091787,4091787,4091787,4091787,4152095,4152095,4152095,4152095,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,122797012397,18467156546,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,96907750,96907750,131043724,96907750,96907750,85154766,95481128,96907750,96907750,96907750,96907750,95481128,95481128,95481128,95481128,60353501,103358206,100432974,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,4091787,4091787,2971115,4091787,4091787,4683474,4152095,4091787,4091787,4091787,4091787,4152095,4152095,4152095,4152095,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,120521742216,10634636145,0,0,0,0,[109557461,109557461,109557461,109557461,109557461,122726252,122726253,134582654,122726253,122726253,107841997,95481128,122726252,122726252,122726252,122726252,95481128,95481128,95481128,95481128,67595805,103358207,100432974,149447506,167105505],[3599209,3599209,3599209,3599209,3599209,3192465,3192465,2893399,3192465,3192465,3658857,4152095,3192465,3192465,3192465,3192465,4152095,4152095,4152095,4152095,5952053,3819102,3942763,2580242,2286179]⟩,
⟨49888,120381182456,8617105491,0,0,0,0,[126113253,126113253,126113253,126113253,126113253,118698348,118698349,134582654,118698349,118698349,116241853,95481128,132285448,132285448,132285448,132285448,95481128,95481128,95481128,95481128,70277239,103358207,100432974,149967594,167105505],[3097631,3097631,3097631,3097631,3097631,3305244,3305244,2893399,3305244,3305244,3374024,4152095,2943847,2943847,2943847,2943847,4152095,4152095,4152095,4152095,5713327,3819102,3942763,2571581,2286179]⟩,
⟨53272,120560656003,11756551803,0,0,0,0,[111488763,111488763,111488763,111488763,111488763,123841372,123841373,134582654,123841373,123841373,108821875,95481128,123841372,123841372,123841372,123841372,95481128,95481128,95481128,95481128,67908605,103358207,100432974,149508177,167105505],[3532057,3532057,3532057,3532057,3532057,3161242,3161242,2893399,3161242,3161242,3624786,4152095,3161242,3161242,3161242,3161242,4152095,4152095,4152095,4152095,5923660,3819102,3942763,2579231,2286179]⟩,
⟨58946,120650115454,14189315384,0,0,0,0,[115928660,115928660,115928660,115928660,115928660,126404937,126404937,136554239,126404937,126404937,111074531,96452737,126404937,126404937,126404937,126404937,96452737,96452737,96452737,96452737,68627707,103686006,100751497,149647653,167105505],[3382794,3382794,3382794,3382794,3382794,3089464,3089464,2850103,3089464,3089464,3546460,4111022,3089464,3089464,3089464,3089464,4111022,4111022,4111022,4111022,5858387,3805245,3929297,2576909,2286179]⟩,
⟨51784,120381182456,9025809484,0,0,0,0,[100106606,100106606,100106606,100106606,100106606,117269396,117269396,147817977,117269396,117269396,103046950,95481128,117269396,117269396,117269396,117269396,95481128,95481128,95481128,95481128,66065112,103949432,102571228,149150615,167105505],[3956559,3956559,3956559,3956559,3956559,3345254,3345254,2607379,3345254,3345254,3832260,4152095,3345254,3345254,3345254,3345254,4152095,4152095,4152095,4152095,6090993,3794203,3852371,2585186,2286179]⟩,
⟨46746,120381182456,6578459610,0,0,0,0,[132293795,132293795,132293795,132293795,132293795,118698349,118698349,134582654,118698349,118698349,119377653,95481128,135854049,135854049,135854049,135854049,95481128,95481129,95481129,95481129,71278261,103358207,100432974,150161751,167105505],[2943663,2943663,2943663,2943663,2943663,3305244,3305244,2893399,3305244,3305244,3286224,4152095,2865479,2865479,2865479,2865479,4152095,4152095,4152095,4152095,5633639,3819102,3942763,2568347,2286179]⟩,
⟨49416,120381182456,8463258446,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,118698349,118698349,134582654,118698349,118698349,106343425,95481128,121020849,121020849,121020849,121020849,95481128,95481129,95481129,95481129,67117425,103358207,100432974,149354720,167105505],[3701908,3701908,3701908,3701908,3701908,3305244,3305244,2893399,3305244,3305244,3710963,4152095,3240215,3240215,3240215,3240215,4152095,4152095,4152095,4152095,5995475,3819102,3942763,2581787,2286179]⟩,
⟨48940,120452704256,9147487432,0,0,0,0,[106131088,106131088,106131088,106131088,106131088,120747889,120747889,134582654,120747889,120747889,106103570,95481129,120747889,120747889,120747889,120747889,95481129,95481129,95481129,95481129,67040858,103358207,100432974,149339870,167105505],[3718346,3718346,3718346,3718346,3718346,3247858,3247858,2893399,3247858,3247858,3719303,4152095,3247858,3247858,3247858,3247858,4152095,4152095,4152095,4152095,6002425,3819102,3942763,2582034,2286179]⟩,
⟨54848,120546036776,11161020684,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422442,134582654,123422442,123422442,110696776,95481128,125975045,125975045,125975045,125975045,95481128,95481128,95481128,95481128,68507118,103358207,100432974,149624264,167105505],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2893399,3172972,3172972,3559594,4152095,3101501,3101501,3101501,3101501,4152095,4152095,4152095,4152095,5869333,3819102,3942763,2577298,2286179]⟩,
⟨50132,120381182456,8582469443,0,0,0,0,[96836056,96836056,96836056,96836056,96836056,115381004,115381004,156024223,115381004,115381004,101387582,95481128,115381004,115381004,115381004,115381004,95481128,95481128,95481128,95481128,65535402,103949432,107593823,149047873,167105505],[4094817,4094817,4094817,4094817,4094817,3398128,3398128,2470718,3398128,3398128,3902408,4152095,3398128,3398128,3398128,3398128,4152095,4152095,4152095,4152095,6139369,3794203,3667486,2586897,2286179]⟩,
⟨72374,131066816822,25987547499,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,139880317,139880317,189153474,139880317,139880317,122915615,122521760,139880317,139880317,139880317,139880317,122521760,122521760,122521760,122521760,72407663,112481138,109297709,150380809,167105505],[2790530,2790530,2790530,2790530,2790530,2777061,2777061,2004548,2777061,2777061,3187163,3198191,2777061,2777061,2777061,2777061,3198191,3198191,3198191,3198191,5543732,3497551,3608241,2564699,2286179]⟩]
private theorem success : checkAll pk1_26_26_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_24_0 lg mn ≤ 115763041682112108 := by decide +kernel
theorem cert : Cert pk1_26_26_24_0 ![5000000000000,1490000000000,0,0] 115763041682112108 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_24_0 115763041682112108 ≤ 118366582855076986 := by decide +kernel
end pk1_26_26_24_0_v

namespace pk1_26_26_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54895689157,0,0,520961333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8850006330,0,0],
![1426537156122,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189116364317,64457858228,10183701615,493596009],
![1818222290,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2051362736946,267080711215,0,1789908655],
![4094530840596,133467496077,66880874645,0],
![0,0,0,104037469],
![42889165728390,700437904679,33508438564,0],
![21290700734531,201677321844,27971484761,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942746293283,117001284615,22002904396,461889012]
  | some i => match i.val with
    | 1 => ![440665661629,124295870852,18150926781,406538938]
    | 3 => ![415912303651,125172864041,18150926781,431587658]
    | 4 => ![415912303651,125172864041,18150926781,431587658]
    | 5 => ![757384709966,114700057089,18120906315,586818192]
    | 7 => ![991131482751,114700057089,18120906315,586818192]
    | 9 => ![742362726058,114750580080,18120906315,594757484]
    | 10 => ![829016935075,114821130388,18120906315,586818192]
    | 12 => ![663751988268,114700057089,18598083702,668099999]
    | 13 => ![1054720297450,114700057089,18120906315,586818192]
    | 15 => ![853685712134,114700057089,18120906315,586818192]
    | 16 => ![663751927451,114700057089,18120906315,668099999]
    | 17 => ![835597395361,114717004870,18120906315,586818192]
    | 18 => ![663751988268,114700057089,21020066522,668099999]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2863447,100334165,3946940,[61152837,61152837,61152837,61152837,61152837,106664081,106664081,132206956,106664081,106664081,102949786,94258742,117158822,117158822,117158822,117158822,94258742,94258742,94258742,94258742,64796372,115463911,112196064,154422962,174072210],[6596965,6596965,6596965,6596965,6596965,3699813,3699813,2945570,3699813,3699813,3836368,4207388,3348350,3348350,3348350,3348350,4207388,4207388,4207388,4207388,6215241,3395806,3507463,2497384,2186703]⟩,
⟨66736,124239176606,18141685911,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,105290410,105290410,132206956,105290410,105290410,101742714,93153572,115785152,115785152,115785152,115785152,93153572,93153572,93153572,93153572,64411046,115463911,112196064,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,3747577,3747577,2945570,3747577,3747577,3887395,4263208,3386812,3386812,3386812,3386812,4263208,4263208,4263208,4263208,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,124239176606,18141685911,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,105290410,105290410,132206956,105290410,105290410,101742714,93153572,115785152,115785152,115785152,115785152,93153572,93153572,93153572,93153572,64411046,115463910,112196064,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,3747577,3747577,2945570,3747577,3747577,3887395,4263208,3386812,3386812,3386812,3386812,4263208,4263208,4263208,4263208,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,114647679500,11937705022,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,118912827,118912828,132206956,118912828,118912828,115717154,101767891,131688332,131688332,131688332,131688332,101767891,101767891,101767891,101767891,68872021,115463911,112196064,155213470,174072210],[4247622,4247622,4247622,4247622,4247622,3299239,3299239,2945570,3299239,3299239,3388716,3886331,2956960,2956960,2956960,2956960,3886331,3886331,3886331,3886331,5836211,3395806,3507463,2484220,2186703]⟩,
⟨49888,114647679500,9859258230,0,0,0,0,[122306794,122306794,122306794,122306794,122306794,118912827,118912827,132206956,118912827,118912827,127115414,101767891,144659769,144659769,144659769,144659769,101767891,101767891,101767891,101767891,72510617,115463911,112196064,155919208,174072210],[3204210,3204210,3204210,3204210,3204210,3299239,3299239,2945570,3299239,3299239,3069571,3886331,2672102,2672102,2672102,2672102,3886331,3886331,3886331,3886331,5535536,3395806,3507463,2472467,2186703]⟩,
⟨53272,114698179763,12992437462,0,0,0,0,[91608441,91608441,91608441,91608441,91608441,120359971,120359971,132206956,120359971,120359971,114984637,101767890,130854713,130854713,130854713,130854713,101767890,101767890,101767890,101767890,68638184,115463910,112196064,155168115,174072210],[4341251,4341251,4341251,4341251,4341251,3258720,3258720,2945570,3258720,3258720,3410503,3886331,2975266,2975266,2975266,2975266,3886331,3886331,3886331,3886331,5857436,3395806,3507463,2484975,2186703]⟩,
⟨58946,114768698335,15490923832,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,122380763,122380763,132206956,122380763,122380763,119210177,101767890,135663458,135663458,135663458,135663458,101767890,101767890,101767890,101767890,69987077,115463910,112196064,155429745,174072210],[3863766,3863766,3863766,3863766,3863766,3202139,3202139,2945570,3202139,3202139,3290913,3886331,2869664,2869664,2869664,2869664,3886331,3886331,3886331,3886331,5736426,3395806,3507463,2480618,2186703]⟩,
⟨51784,114647679500,10305076132,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,135690864,115997570,115997570,111151309,101767890,126492312,126492312,126492312,126492312,101767890,101767890,101767890,101767890,67414494,115463910,112758912,154930770,174072210],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2869063,3380864,3380864,3543790,3886331,3087017,3087017,3087017,3087017,3886331,3886331,3886331,3886331,5968510,3395806,3487893,2488928,2186703]⟩,
⟨46746,114647679500,7814546874,0,0,0,0,[130153744,130153744,130153744,130153744,130153744,118912827,118912827,132206956,118912827,118912827,130216219,101767891,148188544,148188544,148188544,148188544,101767891,101767891,101767891,101767891,73500467,115463911,112196064,156111198,174072210],[2990660,2990660,2990660,2990660,2990660,3299239,3299239,2945570,3299239,3299239,2989288,3886331,2601208,2601208,2601208,2601208,3886331,3886331,3886331,3886331,5456738,3395806,3507463,2469270,2186703]⟩,
⟨49416,114647679500,9698249825,0,0,0,0,[105345816,105345816,105345816,105345816,105345816,118912827,118912827,132206956,118912827,118912827,120413106,101767890,137032414,137032414,137032414,137032414,101767890,101767890,101767890,101767890,70371080,115463910,112196064,155504226,174072210],[3745650,3745650,3745650,3745650,3745650,3299239,3299239,2945570,3299239,3299239,3257232,3886331,2839602,2839602,2839602,2839602,3886331,3886331,3886331,3886331,5705857,3395806,3507463,2479378,2186703]⟩,
⟨48940,114647679500,10354996534,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,132206956,115997570,115997570,111151309,101767890,126492312,126492312,126492312,126492312,101767890,101767890,101767890,101767890,67414494,115463910,112196064,154930770,174072210],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2945570,3380864,3380864,3543790,3886331,3087017,3087017,3087017,3087017,3886331,3886331,3886331,3886331,5968510,3395806,3507463,2488928,2186703]⟩,
⟨54848,114664619657,12471272375,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,119398267,119398268,132206956,119398268,119398268,119531070,101767890,136028640,136028640,136028640,136028640,101767890,101767890,101767890,101767890,70089513,115463910,112196064,155449613,174072210],[3829438,3829438,3829438,3829438,3829438,3285647,3285647,2945570,3285647,3285647,3281928,3886331,2861645,2861645,2861645,2861645,3886331,3886331,3886331,3886331,5728271,3395806,3507463,2480287,2186703]⟩,
⟨50132,114647679500,9832994658,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,153361619,115997570,115997570,111151309,101767890,126492312,126492312,126492312,126492312,101767890,101767890,101767891,101767890,67414494,115463910,115613739,154930770,174072210],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2515059,3380864,3380864,3543790,3886331,3087017,3087017,3087017,3087017,3886331,3886331,3886331,3886331,5968510,3395806,3391611,2488928,2186703]⟩,
⟨63174,116947871823,21991898597,0,0,0,0,[116335981,116335981,116335981,116335981,116335981,131479951,131479951,160318359,131479951,131479951,124755985,114224057,141974693,141974693,141974693,141974693,114224057,114224057,114224057,114224057,71757431,117751585,116737647,155773121,174072210],[3371389,3371389,3371389,3371389,3371389,2961536,2961536,2399207,2961536,2961536,3135634,3436949,2731068,2731068,2731068,2731068,3436949,3436949,3436949,3436949,5595494,3331753,3360143,2474900,2186703]⟩]
private theorem success : checkAll pk1_26_26_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_2_0 lg mn ≤ 112199022912805651 := by decide +kernel
theorem cert : Cert pk1_26_26_2_0 ![5000000000000,1490000000000,0,0] 112199022912805651 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_2_0 112199022912805651 ≤ 114676200248774199 := by decide +kernel
end pk1_26_26_2_0_v

namespace pk1_26_26_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,28668946],
![1071816691374,3044918204,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41510414552,0,25635320],
![0,0,8122941092,452409268],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2130688160457,321956580385,61117838071,2084912646],
![3492077870854,95386719638,0,0],
![43752279099431,0,0,0],
![0,705646443011,41313481080,0],
![21292518956821,202641927295,27677985218,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029059014,131180489155,25990092962,382309956]
  | some i => match i.val with
    | 1 => ![440665661628,122912269161,18463180905,406538938]
    | 3 => ![415912303650,122912269161,18463180905,432250768]
    | 4 => ![415912303650,122912269161,18463180905,432250768]
    | 5 => ![1139723909708,120638280296,18433160439,647583625]
    | 7 => ![1311708154188,120497657278,18433160439,647583625]
    | 9 => ![1159818359356,120677211597,18433160439,647583625]
    | 10 => ![1206014064959,120766711309,18716752012,635600234]
    | 12 => ![1041390940364,120484352375,20259645466,647580667]
    | 13 => ![1376490977307,120484352375,18433160439,647583625]
    | 15 => ![1109179153893,120484352375,18433160439,647583625]
    | 16 => ![1104894634350,121748386332,18433160439,647583625]
    | 17 => ![1198454550886,120662585791,18433160439,647583625]
    | 18 => ![1007361865935,120484352375,21385007596,647580667]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,122856197325,18453799568,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,98291796,98291796,132915302,98291796,98291796,86370955,95481129,98291796,98291796,98291796,98291796,95481129,95481129,95481129,95481129,60738826,103705392,103342097,154422962,174072210],[5986083,5986083,5986083,5986083,5986083,4033278,4033278,2930015,4033278,4033278,4611140,4152095,4033278,4033278,4033278,4033278,4152095,4152095,4152095,4152095,6644697,3804426,3819783,2497384,2186703]⟩,
⟨66736,122856197325,18453799568,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,96918125,96918125,131057753,96918125,96918125,85163883,95481129,96918125,96918125,96918125,96918125,95481129,95481129,95481129,95481129,60353501,103358206,103342097,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,4091348,4091348,2970807,4091348,4091348,4682932,4152095,4091348,4091348,4091348,4091348,4152095,4152095,4152095,4152095,6689122,3819102,3819783,2498629,2186703]⟩,
⟨66736,122856197325,18453799568,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,96918125,96918125,131057753,96918125,96918125,85163883,95481128,96918125,96918125,96918125,96918125,95481128,95481128,95481128,95481128,60353500,103358206,103342097,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,4091348,4091348,2970807,4091348,4091348,4682932,4152095,4091348,4091348,4091348,4091348,4152095,4152095,4152095,4152095,6689122,3819102,3819783,2498629,2186703]⟩,
⟨53888,120583231410,10620995729,0,0,0,0,[109539492,109539492,109539492,109539492,109539492,122726252,122726252,134485158,122726252,122726252,107841997,95481128,122726252,122726252,122726252,122726252,95481128,95481128,95481128,95481128,67592895,104230990,103342097,155752369,174072210],[3599834,3599834,3599834,3599834,3599834,3192465,3192465,2895540,3192465,3192465,3658857,4152095,3192465,3192465,3192465,3192465,4152095,4152095,4152095,4152095,5952317,3784413,3819783,2475245,2186703]⟩,
⟨49888,120442671650,8603783972,0,0,0,0,[126068990,126068990,126068990,126068990,126068990,118698348,118698349,134485158,118698349,118698349,116228512,95481128,132270266,132270266,132270266,132270266,95481128,95481128,95481128,95481128,70270070,103962303,103342097,156271631,174072210],[3098870,3098870,3098870,3098870,3098870,3305244,3305244,2895540,3305244,3305244,3374398,4152095,2944180,2944180,2944180,2944180,4152095,4152095,4152095,4152095,5713898,3793756,3819783,2466598,2186703]⟩,
⟨53272,120622145197,11743589087,0,0,0,0,[111470794,111470794,111470794,111470794,111470794,123841372,123841372,134485158,123841372,123841372,108821875,95481128,123841372,123841372,123841372,123841372,95481128,95481128,95481128,95481128,67905695,104305376,103342097,155813039,174072210],[3532681,3532681,3532681,3532681,3532681,3161242,3161242,2895540,3161242,3161242,3624786,4152095,3161242,3161242,3161242,3161242,4152095,4152095,4152095,4152095,5923924,3781827,3819783,2474235,2186703]⟩,
⟨58946,120711604648,14175707294,0,0,0,0,[115910692,115910692,115910692,115910692,115910692,126404937,126404937,136554239,126404937,126404937,111074531,96500784,126404937,126404937,126404937,126404937,96500784,96500784,96500784,96500784,68624796,104476383,103676371,155952515,174072210],[3383297,3383297,3383297,3383297,3383297,3089464,3089464,2850103,3089464,3089464,3546460,4108991,3089464,3089464,3089464,3089464,4108991,4108991,4108991,4108991,5858652,3775881,3805652,2471912,2186703]⟩,
⟨51784,120429372733,9015057206,0,0,0,0,[100088637,100088637,100088637,100088637,100088637,117269396,117269396,147813595,117269396,117269396,103046950,95481128,117269396,117269396,117269396,117269396,95481129,95481129,95481129,95481129,66062201,103936882,105495394,155455478,174072210],[3957319,3957319,3957319,3957319,3957319,3345254,3345254,2607452,3345254,3345254,3832260,4152095,3345254,3345254,3345254,3345254,4152095,4152095,4152095,4152095,6091257,3794640,3740449,2480190,2186703]⟩,
⟨46746,120429372733,6568070257,0,0,0,0,[132295330,132295330,132295330,132295330,132295330,118317253,118317253,134485158,118317253,118317253,119387549,95481128,135865311,135865311,135865311,135865311,95481128,95481128,95481128,95481128,71278510,103936882,103342097,156467226,174072210],[2943630,2943630,2943630,2943630,2943630,3315914,3315914,2895540,3315914,3315914,3285947,4152095,2865232,2865232,2865232,2865232,4152095,4152095,4152095,4152095,5633619,3794640,3819783,2463341,2186703]⟩,
⟨49416,120429372733,8452878304,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,118317252,118317253,134485158,118317253,118317253,106352542,95481128,121031224,121031224,121031224,121031224,95481128,95481128,95481128,95481128,67117425,103936882,103342097,155660147,174072210],[3701908,3701908,3701908,3701908,3701908,3315914,3315914,2895540,3315914,3315914,3710646,4152095,3239925,3239925,3239925,3239925,4152095,4152095,4152095,4152095,5995475,3794640,3819783,2476781,2186703]⟩,
⟨48940,121692838066,8889525937,0,0,0,0,[106192024,106192024,106192024,106192024,106192024,120793448,120793448,134485158,120793448,120793448,106143604,95481128,120793448,120793448,120793448,120793448,95481128,95481128,95481128,95481128,67050727,106352061,103342097,155647211,174072210],[3716227,3716227,3716227,3716227,3716227,3246582,3246582,2895540,3246582,3246582,3717911,4152095,3246582,3246582,3246582,3246582,4152095,4152095,4152095,4152095,6001529,3710663,3819783,2476997,2186703]⟩,
⟨54848,120607525971,11147322230,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422442,134485158,123422442,123422442,110705893,95481128,125985420,125985420,125985420,125985420,95481128,95481128,95481128,95481128,68507118,104277431,103342097,155929691,174072210],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2895540,3172972,3172972,3559277,4152095,3101210,3101210,3101210,3101210,4152095,4152095,4152095,4152095,5869333,3782799,3819783,2472292,2186703]⟩,
⟨50132,120429372733,8571958738,0,0,0,0,[96818088,96818088,96818088,96818088,96818088,115381004,115381004,156024223,115381004,115381004,101387582,95481128,115381004,115381004,115381004,115381004,95481128,95481128,95481128,95481128,65532492,103936882,106821875,155352736,174072210],[4095577,4095577,4095577,4095577,4095577,3398128,3398128,2470718,3398128,3398128,3902408,4152095,3398128,3398128,3398128,3398128,4152095,4152095,4152095,4152095,6139668,3794640,3694327,2481901,2186703]⟩,
⟨72374,131120697878,25977242934,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,139890692,139890692,189167503,139890692,139890692,122924732,122532740,139890692,139890692,139890692,139890692,122532740,122532740,122532740,122532740,72407663,114219232,112210432,156686236,174072210],[2790530,2790530,2790530,2790530,2790530,2776833,2776833,2004379,2776833,2776833,3186908,3197883,2776833,2776833,2776833,2776833,3197883,3197883,3197883,3197883,5543732,3437117,3506964,2459693,2186703]⟩]
private theorem success : checkAll pk1_26_26_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_8_0 lg mn ≤ 117908034932860948 := by decide +kernel
theorem cert : Cert pk1_26_26_8_0 ![5000000000000,1490000000000,0,0] 117908034932860948 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_8_0 117908034932860948 ≤ 120489970601869846 := by decide +kernel
end pk1_26_26_8_0_v

namespace pk1_26_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1104313912991,3900808483,0,22807651],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![788352007444,3951357180,11089868277,0],
![3676627952,78442110438,0,477580867],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1736994525401,244200649244,75053226633,1503729722],
![6102981255730,182338972263,0,0],
![0,0,0,159090973],
![42451190241639,858055067835,53098350585,0],
![21975111961587,0,3949794325,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029112165,129799540142,26254194676,382307329]
  | some i => match i.val with
    | 1 => ![440665796022,121655671148,18746772573,406538938]
    | 3 => ![415912069843,121655671148,18746772573,432250768]
    | 4 => ![415912069843,121655671148,18746772573,432250768]
    | 5 => ![1107226811268,119782390017,18716751580,523298615]
    | 7 => ![1294133014540,119782390017,18716751580,523298615]
    | 9 => ![1127321260916,119821321317,18716751580,523298615]
    | 10 => ![1173516966518,119910821030,18716751580,523298615]
    | 12 => ![1010760758046,119782390017,20132688034,559207940]
    | 13 => ![1376151953691,119782390017,18716751580,523298615]
    | 15 => ![1109179288287,119782390017,18716751580,523298615]
    | 16 => ![1091439403376,119782390017,18716751580,523298615]
    | 17 => ![1198454354071,119806695511,18716751580,523298615]
    | 18 => ![1010760758046,119782390017,21754221078,559207940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,100095183,100095183,135353936,100095183,100095183,126398273,95676211,143843649,143843649,143843649,143843649,95676211,95676211,95676211,95676211,67388104,127199362,123599381,159667295,179897305],[5986083,5986083,5986083,5986083,5986083,3957042,3957042,2876462,3957042,3957042,3089651,4143848,2690025,2690025,2690025,2690025,4143848,4143848,4143848,4143848,5970905,3067220,3168018,2410049,2116346]⟩,
⟨66736,121600164590,18737263663,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,98721512,98721512,133496387,98721512,98721512,125191202,94762528,142469978,142469978,142469978,142469978,94762528,94762528,94762528,94762528,67002779,127199362,123599381,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4015112,4015112,2917254,4015112,4015112,3123448,4182473,2720191,2720191,2720191,2720191,4182473,4182473,4182473,4182473,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,121600164590,18737263663,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,98721512,98721512,133496387,98721512,98721512,125191202,94762528,142469978,142469978,142469978,142469978,94762528,94762528,94762528,94762528,67002779,127199362,123599381,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4015112,4015112,2917254,4015112,4015112,3123448,4182473,2720191,2720191,2720191,2720191,4182473,4182473,4182473,4182473,6005881,3067220,3168018,2411294,2116346]⟩,
⟨53888,119727726151,10810776181,0,0,0,0,[106416165,106416165,106416165,106416165,106416165,122726252,122726252,136554239,122726252,122726252,146284644,107168382,166474718,166474718,166474718,166474718,107168382,107168382,107168382,107168382,73736308,127199362,123599381,160898585,179897305],[3708434,3708434,3708434,3708434,3708434,3192465,3192465,2850103,3192465,3192465,2636420,3682279,2296683,2296683,2296683,2296683,3682279,3682279,3682279,3682279,5437963,3067220,3168018,2389544,2116346]⟩,
⟨49888,119727726151,8758675583,0,0,0,0,[124379841,124379841,124379841,124379841,124379841,122726253,122726253,136554239,122726253,122726253,155398813,107168382,176846817,170456466,170456466,176846817,107168382,107168382,107168382,107168382,76645768,127199362,123599381,161462900,179897305],[3146165,3146165,3146165,3146165,3146165,3192465,3192465,2850103,3192465,3192465,2481133,3682279,2153190,2230374,2230374,2153190,3682279,3682279,3682279,3682279,5226006,3067220,3168018,2380146,2116346]⟩,
⟨53272,119766639938,11923940638,0,0,0,0,[108347467,108347467,108347467,108347467,108347467,123841372,123841372,136554239,123841373,123841373,147264522,107168382,167589838,167589838,167589838,167589838,107168382,107168382,107168382,107168382,74049108,127199362,123599381,160959255,179897305],[3641281,3641281,3641281,3641281,3641281,3161242,3161242,2850103,3161242,3161242,2616596,3682279,2278113,2278113,2278113,2278113,3682279,3682279,3682279,3682279,5413063,3067220,3168018,2388534,2116346]⟩,
⟨58946,119856099389,14365038003,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,126404937,126404937,136554239,126404937,126404937,149517178,107168382,170153403,170153403,170153403,170153403,107168382,107168382,107168382,107168382,74768209,127199362,123599381,161098731,179897305],[3486904,3486904,3486904,3486904,3486904,3089464,3089464,2850103,3089464,3089464,2579082,3682279,2235421,2235421,2235421,2235421,3682279,3682279,3682279,3682279,5355886,3067220,3168018,2386211,2116346]⟩,
⟨51784,119727726151,9171609506,0,0,0,0,[97144739,97144739,97144739,97144739,97144739,117372997,117372997,146887212,117372997,117372997,141580632,107168382,161121463,161121463,161121463,161121463,107168382,107168382,107168382,107168382,72234675,127199363,125268741,160607330,179897305],[4081768,4081768,4081768,4081768,4081768,3342353,3342353,2623187,3342353,3342353,2739721,3682279,2385832,2385832,2385832,2385832,3682279,3682279,3682279,3682279,5557503,3067220,3121277,2394394,2116346]⟩,
⟨46746,119727726151,6719338410,0,0,0,0,[132262741,132262741,132262741,132262741,132262741,122726252,122726252,136554239,122726252,122726252,159398333,107168382,170456466,170456466,181398347,181398347,107168382,107168382,107168382,107168382,77922510,127199362,123599381,161710535,179897305],[2944345,2944345,2944345,2944345,2944345,3192465,3192465,2850103,3192465,3192465,2414528,3682279,2230374,2230374,2098216,2098216,3682279,3682279,3682279,3682279,5137688,3067220,3168018,2376022,2116346]⟩,
⟨49416,119727726151,8604012346,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,122726252,122726252,136554239,122726252,122726252,146379860,107168382,166583076,166583076,166583076,166583076,107168382,107168382,107168382,107168382,73766703,127199362,123599381,160904480,179897305],[3701908,3701908,3701908,3701908,3701908,3192465,3192465,2850103,3192465,3192465,2634329,3682279,2294879,2294879,2294879,2294879,3682279,3682279,3682279,3682279,5435544,3067220,3168018,2389446,2116346]⟩,
⟨48940,119727726151,9298290865,0,0,0,0,[104898824,104898824,104898824,104898824,104898824,121850151,121850151,136554239,121850151,121850151,145514796,107168382,165598617,165598617,165598617,165598617,107168382,107168382,107168382,107168382,73490554,127199362,123599381,160850919,179897305],[3761192,3761192,3761192,3761192,3761192,3216995,3216995,2850103,3216995,3216995,2653326,3682279,2311273,2311273,2311273,2311273,3682279,3682279,3682279,3682279,5457527,3067220,3168018,2390338,2116346]⟩,
⟨54848,119752020711,11337910177,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422442,136554239,123422442,123422442,150733211,107168382,170456466,171537273,171537273,171537273,107168382,107168382,107168382,107168382,75156396,127199362,123599381,161174023,179897305],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2850103,3172972,3172972,2558831,3682279,2230374,2217320,2217320,2217320,3682279,3682279,3682279,3682279,5329034,3067220,3168018,2384957,2116346]⟩,
⟨50132,119727726151,8724993758,0,0,0,0,[97144739,97144739,97144739,97144739,97144739,117372997,117372997,158717900,117372997,117372997,141580632,107168382,161121463,161121463,161121463,161121463,107168382,107168382,107168382,107168382,72234675,127199362,127180066,160607330,179897305],[4081768,4081768,4081768,4081768,4081768,3342353,3342353,2425860,3342353,3342353,2739721,3682279,2385832,2385832,2385832,2385832,3682279,3682279,3682279,3682279,5557503,3067220,3067761,2394394,2116346]⟩,
⟨72374,129740370081,26241225842,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,141694079,141694079,191305091,141694079,141694079,162952050,123345315,185442545,185442545,185442545,185442545,123345315,123345315,123345315,123345315,79056941,136302356,132444742,161930568,179897305],[2790530,2790530,2790530,2790530,2790530,2737230,2737230,1978561,2737230,2737230,2355347,3175132,2049369,2049369,2049369,2049369,3175132,3175132,3175132,3175132,5059213,2855634,2940349,2372358,2116346]⟩]
private theorem success : checkAll pk1_26_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_2_0_0 lg mn ≤ 124079970984929516 := by decide +kernel
theorem cert : Cert pk1_26_2_0_0 ![5000000000000,1490000000000,0,0] 124079970984929516 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_2_0_0 124079970984929516 ≤ 126637399147851764 := by decide +kernel
end pk1_26_2_0_0_v

namespace pk1_2_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1104313912991,3900808483,0,22807651],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1670256380563,103612780597,13031728366,446278252],
![10360381040,141772816,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7743802,0,0],
![0,0,0,0],
![0,0,0,0],
![1069266738700,471609821518,86809623556,496324696],
![9828505638407,0,0,764583242],
![0,0,0,140374396],
![40839404333521,559269325890,20408153734,0],
![22627345186300,232496228951,29403630392,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029233387,128630482413,26477772915,382307519]
  | some i => match i.val with
    | 1 => ![440665607419,121655671148,18746772573,406538938]
    | 3 => ![415912191065,121655671148,18746772573,432250768]
    | 4 => ![415912191065,121655671148,18746772573,432250768]
    | 5 => ![1107226622666,119782390017,18716751852,508060641]
    | 7 => ![1294133157146,119782390017,18716751852,487111676]
    | 9 => ![1127321403522,119821321317,18716751852,498860788]
    | 10 => ![1173517109125,119910821030,18716751852,487111676]
    | 12 => ![1010760479088,119782390017,20132705334,559207940]
    | 13 => ![1376152096297,119782390017,18716751852,487111676]
    | 15 => ![1109179430892,119782390017,18716751852,507166725]
    | 16 => ![1091439214772,119782390017,18716751852,515288724]
    | 17 => ![1198454496677,119806695511,18716751852,487111676]
    | 18 => ![1010760479088,119782390017,20140658064,559207940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,100095183,100095183,135353936,100095183,100095183,169402842,104761342,192783669,192783669,192783669,192783669,104761342,104761342,104761342,104761342,70722064,143815982,139745719,166528777,187077190],[5986083,5986083,5986083,5986083,5986083,3957042,3957042,2876462,3957042,3957042,2247920,3765973,1960702,1960702,1960702,1960702,3765973,3765973,3765973,3765973,5677916,2690632,2780017,2295783,2029626]⟩,
⟨66736,121600164590,18737263663,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,98721512,98721512,133496387,98721512,98721512,168195770,104014871,191409999,191409999,191409999,191409999,104014871,104014871,104014871,104014871,70336738,143815982,139745719,166454040,187077190],[6210577,6210577,6210577,6210577,6210577,4015112,4015112,2917254,4015112,4015112,2268022,3791928,1977293,1977293,1977293,1977293,3791928,3791928,3791928,3791928,5708590,2690632,2780017,2297028,2029626]⟩,
⟨66736,121600164590,18737263663,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,98721512,98721512,133496387,98721512,98721512,168195770,104014871,191409999,191409999,191409999,191409999,104014871,104014871,104014871,104014871,70336738,143815982,139745719,166454040,187077190],[6210577,6210577,6210577,6210577,6210577,4015112,4015112,2917254,4015112,4015112,2268022,3791928,1977293,1977293,1977293,1977293,3791928,3791928,3791928,3791928,5708590,2690632,2780017,2297028,2029626]⟩,
⟨53888,119727726151,10810776181,0,0,0,0,[106416165,106416165,106416165,106416165,106416165,122726252,122726252,136554239,122726253,122726252,189289213,114197338,170456466,214417546,214417546,170456466,114197338,114150348,114150348,114150348,77070268,143815982,139745719,167760067,187077190],[3708434,3708434,3708434,3708434,3708434,3192465,3192465,2850103,3192465,3192465,2002909,3437878,2230374,1743573,1743573,2230374,3437878,3439512,3439512,3439512,5196641,2690632,2780017,2275278,2029626]⟩,
⟨49888,119727726151,8758675583,0,0,0,0,[124379841,124379841,124379841,124379841,124379841,122726253,122726253,136554239,122726253,122726253,198403381,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,79979728,143815982,139745719,168324383,187077190],[3146165,3146165,3146165,3146165,3146165,3192465,3192465,2850103,3192465,3192465,1892826,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4995379,2690632,2780017,2265880,2029626]⟩,
⟨53272,119766639938,11923940638,0,0,0,0,[108347467,108347467,108347467,108347467,108347467,123841372,123841372,136554239,123841373,123841372,190269091,114197338,170456466,214417546,214417546,214417546,114197338,114150348,114150348,114150348,77383068,143815982,139745719,167820738,187077190],[3641281,3641281,3641281,3641281,3641281,3161242,3161242,2850103,3161242,3161242,1991074,3437878,2230374,1743573,1743573,1743573,3437878,3439512,3439512,3439512,5175003,2690632,2780017,2274268,2029626]⟩,
⟨58946,119856099389,14365038003,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,126404937,126404937,136554239,126404937,126404937,170456466,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,78102169,143815982,139745719,167960214,187077190],[3486904,3486904,3486904,3486904,3486904,3089464,3089464,2850103,3089464,3089464,2230374,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,5125260,2690632,2780017,2271945,2029626]⟩,
⟨51784,119727726151,9171609506,0,0,0,0,[97144739,97144739,97144739,97144739,97144739,117372997,117372997,146887212,117372997,117372997,184585201,114197338,210061484,210061484,170456466,210061484,114197338,114150348,114150348,114150348,75568635,143815983,141415079,167468812,187077190],[4081768,4081768,4081768,4081768,4081768,3342353,3342353,2623187,3342353,3342353,2059725,3437878,1779446,1779446,2230374,1779446,3437878,3439512,3439512,3439512,5300517,2690632,2743357,2280128,2029626]⟩,
⟨46746,119727726151,6719338410,0,0,0,0,[132262741,132262741,132262741,132262741,132262741,122726253,122726253,136554239,122726253,122726253,202402902,114197338,214417546,170456466,214417546,170456466,114197338,114150348,114150348,114150348,81256470,143815982,139745719,168572018,187077190],[2944345,2944345,2944345,2944345,2944345,3192465,3192465,2850103,3192465,3192465,1844519,3437878,1743573,2230374,1743573,2230374,3437878,3439512,3439512,3439512,4915329,2690632,2780017,2261756,2029626]⟩,
⟨49416,119727726151,8604012346,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,122726253,122726253,136554239,122726253,122726253,189384429,114197338,170456466,214417546,214417546,214417546,114197338,114150348,114150348,114150348,77100663,143815982,139745719,167765963,187077190],[3701908,3701908,3701908,3701908,3701908,3192465,3192465,2850103,3192465,3192465,2001759,3437878,2230374,1743573,1743573,1743573,3437878,3439512,3439512,3439512,5194539,2690632,2780017,2275180,2029626]⟩,
⟨48940,119727726151,9298290865,0,0,0,0,[104898824,104898824,104898824,104898824,104898824,121850151,121850151,136554239,121850151,121850151,188519365,114197338,170456466,214417546,214417546,170456466,114197338,114150348,114150348,114150348,76824514,143815982,139745719,167712401,187077190],[3761192,3761192,3761192,3761192,3761192,3216995,3216995,2850103,3216995,3216995,2012207,3437878,2230374,1743573,1743573,2230374,3437878,3439512,3439512,3439512,5213641,2690632,2780017,2276072,2029626]⟩,
⟨54848,119752020711,11337910177,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422442,136554239,123422442,123422442,170456466,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,78490356,143815982,139745719,168035506,187077190],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2850103,3172972,3172972,2230374,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,5098407,2690632,2780017,2270691,2029626]⟩,
⟨50132,119727726151,8724993758,0,0,0,0,[97144739,97144739,97144739,97144739,97144739,117372997,117372997,146945236,117372997,117372997,170456466,114197338,210061484,210061484,210061484,210061484,114197338,114150348,114150348,114150348,75568635,143815983,141424453,167468812,187077190],[4081768,4081768,4081768,4081768,4081768,3342353,3342353,2621913,3342353,3342353,2230374,3437878,1779446,1779446,1779446,1779446,3437878,3439512,3439512,3439512,5300517,2690632,2743151,2280128,2029626]⟩,
⟨72374,128571838251,26464703506,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,141694079,141694079,191606137,141694079,141694079,170456466,127366765,234382566,234382566,234382566,170456466,127366765,127366765,127366765,127366765,82390901,151608410,148854615,168792051,187077190],[2790530,2790530,2790530,2790530,2790530,2737230,2737230,1974924,2737230,2737230,2230374,3062533,1579158,1579158,1579158,2230374,3062533,3062533,3062533,3062533,4847858,2544256,2590115,2258092,2029626]⟩]
private theorem success : checkAll pk1_2_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_2_2_0_0 lg mn ≤ 129395080380156414 := by decide +kernel
theorem cert : Cert pk1_2_2_0_0 ![5000000000000,1490000000000,0,0] 129395080380156414 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_2_2_0_0 129395080380156414 ≤ 131980600749220791 := by decide +kernel
end pk1_2_2_0_0_v

namespace pk1_2_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54895689157,0,0,520961333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1426537156122,3185588712,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1695041715231,103745915681,8327592865,0],
![10360409087,141772815,5299981295,426894182],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7743802,0,0],
![0,0,0,0],
![0,0,0,0],
![926109165155,205142182565,86809623556,1401282331],
![9825129305446,266467638955,0,0],
![0,0,0,0],
![40839404333521,791765554840,20115498144,0],
![22630721491215,0,29696285979,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942746180697,121058439675,21221083426,461888511]
  | some i => match i.val with
    | 1 => ![440665607420,124295870852,18150926781,406538938]
    | 3 => ![415912191066,124295870852,18150926781,431587658]
    | 4 => ![415912191066,124295870852,18150926781,431587658]
    | 5 => ![757384655757,120364474705,18120906061,581930158]
    | 7 => ![991131428542,120364474705,18120906061,529302613]
    | 9 => ![742362671848,120414997697,18120906061,594757484]
    | 10 => ![829016880866,120485548005,18120906061,529341519]
    | 12 => ![663751875682,120364474705,18598115074,668099999]
    | 13 => ![1054720243240,120364474705,18120906061,529302613]
    | 15 => ![853685657925,120364474705,18120906061,529302613]
    | 16 => ![663751873242,120364474705,18120906061,668099999]
    | 17 => ![835597672362,120381422488,18120906061,529302613]
    | 18 => ![663751875682,120364474705,20140657848,668099999]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2863447,100334165,3946940,[61152837,61152837,61152837,61152837,61152837,106664081,106664081,132206956,106664081,106664081,176383678,109078400,200727994,200727994,200727994,200727994,109078400,109078400,109078400,109078400,70722064,143815982,139745719,166528777,187077190],[6596965,6596965,6596965,6596965,6596965,3699813,3699813,2945570,3699813,3699813,2158784,3615866,1864749,1864749,1864749,1864749,3615866,3615866,3615866,3615866,5677916,2690632,2780017,2295783,2029626]⟩,
⟨66736,124239176606,18141685911,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,105290410,105290410,132206956,105290410,105290410,175176606,108331928,199354323,199354323,199354323,199354323,108331928,108331928,108331928,108331928,70336738,143815982,139745719,166454040,187077190],[6952844,6952844,6952844,6952844,6952844,3747577,3747577,2945570,3747577,3747577,2173363,3641822,1881340,1881340,1881340,1881340,3641822,3641822,3641822,3641822,5708590,2690632,2780017,2297028,2029626]⟩,
⟨66736,124239176606,18141685911,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,105290410,105290410,132206956,105290410,105290410,175176606,108331928,199354323,199354323,199354323,199354323,108331928,108331928,108331928,108331928,70336738,143815982,139745719,166454040,187077190],[6952844,6952844,6952844,6952844,6952844,3747577,3747577,2945570,3747577,3747577,2173363,3641822,1881340,1881340,1881340,1881340,3641822,3641822,3641822,3641822,5708590,2690632,2780017,2297028,2029626]⟩,
⟨53888,120309548990,10681707891,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,118912827,118912828,132206956,118912828,118912828,189151046,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,74797713,143815982,139745719,167319285,187077190],[4247622,4247622,4247622,4247622,4247622,3299239,3299239,2945570,3299239,3299239,2004578,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,5353846,2690632,2780017,2282618,2029626]⟩,
⟨49888,120309548990,8632624748,0,0,0,0,[122306794,122306794,122306794,122306794,122306794,118912828,118912828,132206956,118912828,118912828,170456466,114197338,214417546,170456466,214417546,170456466,114197338,114150348,114150348,114150348,78436309,143815982,139745719,168025023,187077190],[3204210,3204210,3204210,3204210,3204210,3299239,3299239,2945570,3299239,3299239,2230374,3437878,1743573,2230374,1743573,2230374,3437878,3439512,3439512,3439512,5102145,2690632,2780017,2270866,2029626]⟩,
⟨53272,120360049253,11798842295,0,0,0,0,[91608441,91608441,91608441,91608441,91608441,120359971,120359971,132206956,120359971,120359971,188418529,114197338,214417546,170456466,214417546,214417546,114197338,114150348,114150348,114150348,74563876,143815982,139745719,167273930,187077190],[4341251,4341251,4341251,4341251,4341251,3258720,3258720,2945570,3258720,3258720,2013425,3437878,1743573,2230374,1743573,1743573,3437878,3439512,3439512,3439512,5372084,2690632,2780017,2283374,2029626]⟩,
⟨58946,120430567825,14237903172,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,122380763,122380764,132206956,122380764,122380764,192644069,114197338,214417546,214417546,170456466,214417546,114197338,114150348,114150348,114150348,75912769,143815982,139745719,167535560,187077190],[3863766,3863766,3863766,3863766,3863766,3202139,3202138,2945570,3202138,3202138,1962388,3437878,1743573,1743573,2230374,1743573,3437878,3439512,3439512,3439512,5276711,2690632,2780017,2279017,2029626]⟩,
⟨51784,120309548990,9041792436,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,135690864,115997570,115997570,170456466,114197338,210061484,170456466,170456466,210061484,114197338,114150348,114150348,114150348,73340186,143815982,140308567,167036585,187077190],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2869063,3380864,3380864,2230374,3437878,1779446,2230374,2230374,1779446,3437878,3439512,3439512,3439512,5469497,2690632,2767656,2287326,2029626]⟩,
⟨46746,120309548990,6593903086,0,0,0,0,[130153744,130153744,130153744,130153744,130153744,118912828,118912828,132206956,118912828,118912828,192964961,114197338,214417546,214417546,214417546,170456466,114197338,114150348,114150348,114150348,79426159,143815982,139745719,168217013,187077190],[2990660,2990660,2990660,2990660,2990660,3299239,3299239,2945570,3299239,3299239,1958512,3437878,1743573,1743573,1743573,2230374,3437878,3439512,3439512,3439512,5033673,2690632,2780017,2267668,2029626]⟩,
⟨49416,120309548990,8478688230,0,0,0,0,[105345816,105345816,105345816,105345816,105345816,118912828,118912828,132206956,118912828,118912828,170456466,114197338,214417546,214417546,170456466,214417546,114197338,114150348,114150348,114150348,76296772,143815982,139745719,167610041,187077190],[3745650,3745650,3745650,3745650,3745650,3299239,3299239,2945570,3299239,3299239,2230374,3437878,1743573,1743573,2230374,1743573,3437878,3439512,3439512,3439512,5250148,2690632,2780017,2277776,2029626]⟩,
⟨48940,120309548990,9177265304,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,132206956,115997570,115997570,184585201,114197338,210061484,210061484,210061484,210061484,114197338,114150348,114150348,114150348,73340186,143815982,139745719,167036585,187077190],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2945570,3380864,3380864,2059725,3437878,1779446,1779446,1779446,1779446,3437878,3439512,3439512,3439512,5469497,2690632,2780017,2287326,2029626]⟩,
⟨54848,120326489148,11209931116,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,119398267,119398268,132206956,119398268,119398268,192964961,114197338,170456466,170456466,214417546,214417546,114197338,114150348,114150348,114150348,76015205,143815982,139745719,167555429,187077190],[3829438,3829438,3829438,3829438,3829438,3285647,3285647,2945570,3285647,3285647,1958512,3437878,2230374,2230374,1743573,1743573,3437878,3439512,3439512,3439512,5269625,2690632,2780017,2278686,2029626]⟩,
⟨50132,120309548990,8598093304,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,146945236,115997570,115997570,184585201,114197338,210061484,210061484,210061484,170456466,114197338,114150348,114150348,114150348,73340186,143815982,142126785,167036585,187077190],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2621913,3380864,3380864,2059725,3437878,1779446,1779446,1779446,2230374,3437878,3439512,3439512,3439512,5469497,2690632,2727728,2287326,2029626]⟩,
⟨63174,121003201781,21210429328,0,0,0,0,[116335981,116335981,116335981,116335981,116335981,131479951,131479951,154614204,131479951,131479951,170456466,122563691,225543865,225543865,170456466,225543865,122563691,122563691,122563691,122563691,77683123,144662271,143365758,167878936,187077190],[3371389,3371389,3371389,3371389,3371389,2961536,2961536,2494199,2961536,2961536,2230374,3197017,1651946,1651946,2230374,1651946,3197017,3197017,3197017,3197017,5154247,2672047,2700519,2273298,2029626]⟩]
private theorem success : checkAll pk1_2_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_2_2_2_0 lg mn ≤ 121453371993225941 := by decide +kernel
theorem cert : Cert pk1_2_2_2_0 ![5000000000000,1490000000000,0,0] 121453371993225941 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_2_2_2_0 121453371993225941 ≤ 123932528373438342 := by decide +kernel
end pk1_2_2_2_0_v

namespace pk1_30_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,45545029],
![544056092247,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![698929951986,14649115878,330092629,479407738],
![1913305231,60807541765,9767433161,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2220179208897,439263126314,0,1634842347],
![5635389865472,0,71185798731,0],
![14862385510,0,0,106982458],
![43070414439092,863568955929,59487132277,0],
![21976875284308,0,3949794324,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029112166,119245621963,28272594959,382307369]
  | some i => match i.val with
    | 1 => ![440665796023,128430738193,17217761270,406538938]
    | 3 => ![415912069844,128430738193,17217761270,432250768]
    | 4 => ![415912069844,128430738193,17217761270,432250768]
    | 5 => ![1119084755662,112382615572,17187740278,598533475]
    | 7 => ![1263679341199,112382615572,17187740278,598533475]
    | 9 => ![1135584925309,112410473137,17187740278,598533475]
    | 10 => ![1173516966519,112565159854,17187740278,598533475]
    | 12 => ![1045540461032,112382615572,18536128201,598530733]
    | 13 => ![1377980227337,112382615572,17187740278,598533475]
    | 15 => ![1109179288288,112382615572,17187740278,598533475]
    | 16 => ![1163985102890,112484552643,17187740278,598533475]
    | 17 => ![1198454354072,112400007538,17187740278,598533475]
    | 18 => ![1068084945215,112616318460,20334171287,538846845]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,84037095,84037095,93311459,84037095,84037095,94717737,86721645,131272764,131272764,131272764,131272764,86721645,86721645,86721645,86721645,64796372,119449475,116068829,159667295,179897305],[5986083,5986083,5986083,5986083,5986083,4749949,4749949,4255234,4749949,4749949,4184366,4590283,2966086,2966086,2966086,2966086,4590283,4590283,4590283,4590283,6215241,3284213,3378869,2410049,2116346]⟩,
⟨66736,128372183885,17208940183,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,119449474,116068829,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,128372183885,17208940183,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,119449474,116068829,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3284213,3378869,2411294,2116346]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850,107555850,107555850,107555850,107555850,112399742,112399742,124804219,112399742,112399742,115182346,98102844,159635411,159635411,159635411,159635411,98102844,98102844,98102844,98102844,71329163,119449475,116068829,160934387,179897305],[3668806,3668806,3668806,3668806,3668806,3500381,3500381,3134283,3500381,3500381,3403690,4041266,2410580,2410580,2410580,2410580,4041266,4041266,4041266,4041266,5629587,3284213,3378869,2388948,2116346]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922,121452922,121452922,121452922,121452922,112399742,112399742,125398593,112399742,112399742,122233256,98102844,169407524,169407524,169407524,169407524,98102844,98102844,98102844,98102844,73579981,119449475,116068829,161370953,179897305],[3228118,3228118,3228118,3228118,3228118,3500381,3500381,3117641,3500381,3500381,3206269,4041266,2247842,2247842,2247842,2247842,4041266,4041266,4041266,4041266,5450408,3284213,3378869,2381678,2116346]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679,109141679,109141679,109141679,109141679,113514862,113514862,125398593,113514862,113514862,115986943,98102844,160750531,160750531,160750531,160750531,98102844,98102844,98102844,98102844,71586010,119449475,116068829,160984205,179897305],[3613666,3613666,3613666,3613666,3613666,3461608,3461608,3117641,3461608,3461608,3381162,4041266,2392010,2392010,2392010,2392010,4041266,4041266,4041266,4041266,5609141,3284213,3378869,2388118,2116346]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,116078427,116078427,125398593,116078427,116078427,117836642,98102844,163314096,163314096,163314096,163314096,98102844,98102844,98102844,98102844,72176477,119449475,116068829,161098731,179897305],[3486904,3486904,3486904,3486904,3486904,3378600,3378600,3117641,3378600,3378600,3329371,4041266,2349318,2349318,2349318,2349318,4041266,4041266,4041266,4041266,5562136,3284213,3378869,2386211,2116346]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462,100487462,100487462,100487462,100487462,107429408,107429408,119285357,107429408,107429408,111596082,98102844,154665077,154665077,154665077,154665077,98102844,98102844,98102844,98102844,70184342,119449474,117658569,160712339,179897305],[3940459,3940459,3940459,3940459,3940459,3673203,3673203,3288808,3673203,3673203,3528325,4041266,2493352,2493352,2493352,2493352,4041266,4041266,4041266,4041266,5720722,3284213,3334357,2392646,2116346]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593,125398593,125398593,125398593,125398593,112399742,112399742,125398593,112399742,112399742,127806945,98102844,177132302,177132302,177132302,177132302,98102844,98102844,98102844,98102844,75359236,119449474,116068829,161716055,179897305],[3117641,3117641,3117641,3117641,3117641,3500381,3500381,3117641,3500381,3500381,3050208,4041266,2149742,2149742,2149742,2149742,4041266,4041266,4041266,4041266,5315002,3284213,3378869,2375931,2116346]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,111730305,111730305,124060902,111730305,111730305,114699324,98102844,158965974,158965974,158965974,158965974,98102844,98102844,98102844,98102844,71174971,119449475,116068829,160904480,179897305],[3701908,3701908,3701908,3701908,3701908,3523658,3523658,3155096,3523658,3523658,3420424,4041266,2421728,2421728,2421728,2421728,4041266,4041266,4041266,4041266,5641862,3284213,3378869,2389446,2116346]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235,111871235,111871235,111871235,111871235,115434225,115434225,125398593,115434225,115434225,117371828,98102844,162669894,162669894,162669894,162669894,98102844,98102844,98102844,98102844,72028098,119449475,116068829,161069952,179897305],[3518758,3518758,3518758,3518758,3518758,3396638,3396638,3117641,3396638,3396638,3342386,4041266,2360046,2360046,2360046,2360046,4041266,4041266,4041266,4041266,5573948,3284213,3378869,2386690,2116346]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095932,125398593,113095932,113095932,119052676,98102844,164999442,164999442,164999442,164999442,98102844,98102844,98102844,98102844,72564664,119449474,116068829,161174023,179897305],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3117641,3476175,3476175,3295323,4041266,2321251,2321251,2321251,2321251,4041266,4041266,4041266,4041266,5531234,3284213,3378869,2384957,2116346]⟩,
⟨50132,112564878237,10287271130,0,0,0,0,[102654210,102654210,102654210,102654210,102654210,108953018,108953018,120977112,108953018,108953018,112695418,103181646,156188687,156188687,156188687,156188687,103181646,103181646,103181646,103181646,70535276,119777949,119777949,160780406,179897305],[3848863,3848863,3848863,3848863,3848863,3620226,3620226,3241440,3620226,3620226,3490101,3826566,2467979,2467979,2467979,2467979,3826566,3826566,3826566,3826566,5692785,3275016,3275016,2391512,2116346]⟩,
⟨72374,119191199561,28258718152,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,134698307,134698307,149563661,134698307,134698307,131271514,120189544,181933976,181933976,181933976,181933976,120189544,120189544,120189544,120189544,76465209,128913927,129095577,161930568,179897305],[2790530,2790530,2790530,2790530,2790530,2890859,2890859,2578307,2890859,2890859,2966113,3263491,2091747,2091747,2091747,2091747,3263491,3263491,3263491,3263491,5238496,3019214,3014128,2372358,2116346]⟩]
private theorem success : checkAll pk1_30_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_0_0 lg mn ≤ 120264171132268148 := by decide +kernel
theorem cert : Cert pk1_30_10_0_0 ![5000000000000,1490000000000,0,0] 120264171132268148 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_0_0 120264171132268148 ≤ 122824182913497956 := by decide +kernel
end pk1_30_10_0_0_v

namespace pk1_30_10_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54895689157,0,0,520961333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,17122283],
![849920281185,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![22611502661,33209270356,0,544374038],
![0,18976632282,8944865183,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,458788618360,0,628678513],
![4905576019436,0,65690385924,1211878002],
![44075751071935,0,1939537620,0],
![0,867456247923,39760014003,0],
![21978788589540,0,28981294186,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942746059476,116513185161,22096962026,461888665]
  | some i => match i.val with
    | 1 => ![440665796023,131070937896,16621915479,406538938]
    | 3 => ![415912069844,131070937896,16621915479,431587658]
    | 4 => ![415912069844,131070937896,16621915479,431587658]
    | 5 => ![757384844359,112287349832,16591894484,642471195]
    | 7 => ![981363601503,112240586535,16591894484,642471195]
    | 9 => ![778207622583,112323501911,16591894484,642471195]
    | 10 => ![829017069469,112373984679,16591894484,642471195]
    | 12 => ![700030376550,112240586535,16591894484,642471195]
    | 13 => ![1018360639725,112240586535,16591894484,642471195]
    | 15 => ![823398771309,112240586535,16591894484,642471195]
    | 16 => ![682247103260,112258177772,16591894484,649502925]
    | 17 => ![835597529756,112299476935,16591894484,642471195]
    | 18 => ![687028225333,112240586535,17078390533,644695762]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2863447,100334165,3946940,[61152837,61152837,61152837,61152837,61152837,90931436,90931436,100966662,90931436,90931436,66712717,80791520,92459585,92459585,92459585,92459585,80791520,80791520,80791520,80791520,60738826,107646313,109816476,159667295,179897305],[6596965,6596965,6596965,6596965,6596965,4375446,4375446,3920202,4375446,4375446,6032210,4942982,4298261,4298261,4298261,4298261,4942982,4942982,4942982,4942982,6644697,3665661,3590203,2410049,2116346]⟩,
⟨66736,131011195900,16613362431,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,89258511,89258511,99109113,89258511,89258511,65505645,79329713,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353501,107343770,109816476,159592557,179897305],[6952844,6952844,6952844,6952844,6952844,4459943,4459943,3998727,4459943,4459943,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3590203,2411294,2116346]⟩,
⟨66736,131011195900,16613362431,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,89258511,89258511,99109113,89258511,89258511,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,107343770,109816476,159592557,179897305],[6952844,6952844,6952844,6952844,6952844,4459943,4459943,3998727,4459943,4459943,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3590203,2411294,2116346]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,108586317,108586318,120614223,108586318,108586318,79480085,91816082,110154346,110154346,110154346,110154346,91816082,91816082,91816082,91816082,64814475,110112971,109816476,160457803,179897305],[4247622,4247622,4247622,4247622,4247622,3632976,3632976,3251601,3632976,3632976,5029942,4330763,3578455,3578455,3578455,3578455,4330763,4330763,4330763,4330763,6213383,3579894,3590203,2396885,2116346]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310,121051310,121051310,121051310,121051310,106714413,106714413,121051310,106714413,106714413,90402036,91816082,125291476,125291476,125291476,125291476,91816082,91816082,91816082,91816082,68301022,109816476,109816476,161134049,179897305],[3239362,3239362,3239362,3239362,3239362,3698063,3698063,3239362,3698063,3698063,4402185,4330763,3120640,3120640,3120640,3120640,4330763,4330763,4330763,4330763,5888040,3590203,3590203,2385623,2116346]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722,96031722,96031722,96031722,96031722,110033461,110033461,121051310,110033461,110033461,80495474,91816083,111561611,111561611,111561611,111561611,91816083,91816083,91816083,91816083,65138611,110342187,109816476,160520672,179897305],[4128820,4128820,4128820,4128820,4128820,3582658,3582658,3239362,3582658,3582658,4960590,4330763,3529524,3529524,3529524,3529524,4330763,4330763,4330763,4330763,6180105,3571924,3590203,2395838,2116346]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,112054253,112054253,121051310,112054253,112054253,82973108,91816082,114995454,114995454,114995454,114995454,91816082,91816082,91816082,91816082,65929531,110662265,109816476,160674078,179897305],[3863766,3863766,3863766,3863766,3863766,3512394,3512394,3239362,3512394,3512394,4813230,4330763,3410127,3410127,3410127,3410127,4330763,4330763,4330763,4330763,6103299,3560794,3590203,2393283,2116346]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585,86384585,86384585,86384585,86384585,104750039,104750039,116310292,104750039,104750039,76683307,91816082,106278189,106278189,106278189,106278189,91816083,91816082,91816083,91816083,63921676,109816476,109816476,160284636,179897305],[4610330,4610330,4610330,4610330,4610330,3766366,3766366,3372108,3766366,3766366,5223409,4330763,3713231,3713231,3713231,3713231,4330763,4330763,4330763,4330763,6305041,3590203,3590203,2399768,2116346]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310,121051310,121051310,121051310,121051310,106714414,106714413,121051310,106714413,106714413,92206133,91816083,127791839,127791839,127791839,127791839,91816083,91816083,91816083,91816083,68876932,109816476,109816476,161245752,179897305],[3239362,3239362,3239362,3239362,3239362,3698063,3698063,3239362,3698063,3698063,4311062,4330763,3050631,3050631,3050631,3050631,4330763,4330763,4330763,4330763,5835765,3590203,3590203,2383763,2116346]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[101608375,101608375,101608375,101608375,101608375,106714413,106714413,121051310,106714413,106714413,82699147,91816082,114615762,114615762,114615762,114615762,91816082,91816083,91816083,91816083,65842076,109816476,109816476,160657115,179897305],[3893074,3893074,3893074,3893074,3893074,3698063,3698063,3239362,3698063,3698063,4829524,4330763,3423329,3423329,3423329,3423329,4330763,4330763,4330763,4330763,6111237,3590203,3590203,2393565,2116346]⟩,
⟨48940,112206898658,10862705839,0,0,0,0,[84190090,84190090,84190090,84190090,84190090,103548187,103548187,114975802,103548187,103548187,75816129,91816082,105076336,105076336,105076336,105076336,91816082,91816082,91816082,91816082,63644853,109928010,109816476,160230944,179897305],[4740849,4740849,4740849,4740849,4740849,3811071,3811071,3410810,3811071,3811071,5283397,4330763,3755020,3755020,3755020,3755020,4330763,4330763,4330763,4330763,6333461,3586325,3590203,2400662,2116346]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,109071757,109071757,121051310,109071757,109071757,83294000,91816082,115440190,115440190,115440190,115440190,91816082,91816082,91816082,91816082,66031967,110189861,109816476,160693946,179897305],[3829438,3829438,3829438,3829438,3829438,3616097,3616097,3239362,3616097,3616097,4794145,4330763,3396471,3396471,3396471,3396471,4330763,4330763,4330763,4330763,6094001,3577220,3590203,2392952,2116346]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[84780052,84780052,84780052,84780052,84780052,103871289,103871289,115334562,103871289,103871289,76049259,91816082,105399439,105399439,105399439,105399439,91816083,91816083,91816083,91816083,63719273,109816476,109816476,160245379,179897305],[4705761,4705761,4705761,4705761,4705761,3797412,3797412,3399428,3797412,3797412,5267270,4330763,3743786,3743786,3743786,3743786,4330763,4330763,4330763,4330763,6325821,3590203,3590203,2400422,2116346]⟩,
⟨63174,116459991940,22085913915,0,0,0,0,[116335981,116335981,116335981,116335981,116335981,121153441,121153441,134523979,121153441,121153441,88518916,107199618,122681591,122681591,122681591,122681591,107199618,107199618,107199618,107199618,67699885,113111861,116271194,161017453,179897305],[3371389,3371389,3371389,3371389,3371389,3236503,3236503,2894688,3236503,3236503,4497299,3681193,3193715,3193715,3193715,3193715,3681193,3681193,3681193,3681193,5942605,3475621,3373203,2387565,2116346]⟩]
private theorem success : checkAll pk1_30_10_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_10_0 lg mn ≤ 109859708661872233 := by decide +kernel
theorem cert : Cert pk1_30_10_10_0 ![5000000000000,1490000000000,0,0] 109859708661872233 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_10_0 109859708661872233 ≤ 112310886582179803 := by decide +kernel
end pk1_30_10_10_0_v

namespace pk1_30_10_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54895689157,0,0,520961333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,17122283],
![849920281185,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![647364610304,15780824812,305993737,0],
![1734295096,59817861867,10387377846,527557861],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2169731365899,439263126314,71185798731,548996980],
![5635389865472,0,0,1033736855],
![0,0,0,159090973],
![43085276824602,648443106093,34486904795,0],
![21977054294442,215125849837,28950021805,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942746059475,116344466266,22129474455,461885978]
  | some i => match i.val with
    | 1 => ![440665796022,131070937896,16621915479,406538938]
    | 3 => ![415912069843,131070937896,16621915479,431587658]
    | 4 => ![415912069843,131070937896,16621915479,431587658]
    | 5 => ![757384844358,112287349832,16591894486,581930158]
    | 7 => ![981363601502,112240586535,16591894486,578806422]
    | 9 => ![778207622582,112323501911,16591894486,578806422]
    | 10 => ![829017069468,112373984679,16591894486,578806422]
    | 12 => ![700030376549,112240586535,16983731853,631621587]
    | 13 => ![1030925052899,112240586535,16591894486,578806422]
    | 15 => ![833363525092,112240586535,16591894486,578806422]
    | 16 => ![700030376549,112240586535,16591894486,631621587]
    | 17 => ![835597529755,112299476935,16591894486,578806422]
    | 18 => ![700030474367,112240586535,19459654184,631621587]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2863447,100334165,3946940,[61152837,61152837,61152837,61152837,61152837,90931436,90931436,100966662,90931436,90931436,97177741,88973974,134682172,134682172,134682172,134682172,88973974,88973974,88973974,88973974,64796372,119449475,116068829,159667295,179897305],[6596965,6596965,6596965,6596965,6596965,4375446,4375446,3920202,4375446,4375446,4080373,4474315,2891214,2891214,2891214,2891214,4474315,4474315,4474315,4474315,6215241,3284213,3378869,2410049,2116346]⟩,
⟨66736,131011195900,16613362431,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,89258511,89258511,99109113,89258511,89258511,95970669,87868804,133009248,133009248,133009248,133009248,87868804,87868804,87868804,87868804,64411046,119449475,116068829,159592557,179897305],[6952844,6952844,6952844,6952844,6952844,4459943,4459943,3998727,4459943,4459943,4131400,4530136,2927952,2927952,2927952,2927952,4530136,4530136,4530136,4530136,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,131011195900,16613362431,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,89258511,89258511,99109113,89258511,89258511,95970669,87868804,133009248,133009248,133009248,133009248,87868804,87868804,87868804,87868804,64411046,119449474,116068829,159592557,179897305],[6952844,6952844,6952844,6952844,6952844,4459943,4459943,3998727,4459943,4459943,4131400,4530136,2927952,2927952,2927952,2927952,4530136,4530136,4530136,4530136,6254800,3284213,3378869,2411294,2116346]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,108586317,108586318,120614223,108586318,108586318,109945109,98102844,152376933,152376933,152376933,152376933,98102845,98102845,98102845,98102845,68872021,119449474,116068829,160457803,179897305],[4247622,4247622,4247622,4247622,4247622,3632976,3632976,3251601,3632976,3632976,3585730,4041266,2531457,2531457,2531457,2531457,4041266,4041266,4041266,4041266,5836211,3284213,3378869,2396885,2116346]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310,121051310,121051310,121051310,121051310,106714413,106714413,121051310,106714413,106714413,120867060,98102844,167514063,167514063,167514063,167514063,98102845,98102844,98102845,98102845,72358568,119449474,116068829,161134049,179897305],[3239362,3239362,3239362,3239362,3239362,3698063,3698063,3239362,3698063,3698063,3244521,4041266,2279375,2279375,2279375,2279375,4041266,4041266,4041266,4041266,5547640,3284213,3378869,2385623,2116346]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722,96031722,96031722,96031722,96031722,110033461,110033461,121051310,110033461,110033461,110960498,98102844,153784198,153784198,153784198,153784198,98102845,98102845,98102845,98102845,69196157,119449474,116068829,160520672,179897305],[4128820,4128820,4128820,4128820,4128820,3582658,3582658,3239362,3582658,3582658,3550425,4041266,2508022,2508022,2508022,2508022,4041266,4041266,4041266,4041266,5806790,3284213,3378869,2395838,2116346]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,112054253,112054253,121051310,112054253,112054253,113438132,98102844,157218041,157218041,157218041,157218041,98102844,98102844,98102844,98102844,69987077,119449474,116068829,160674078,179897305],[3863766,3863766,3863766,3863766,3863766,3512394,3512394,3239362,3512394,3512394,3464276,4041266,2450837,2450837,2450837,2450837,4041266,4041266,4041266,4041266,5736426,3284213,3378869,2393283,2116346]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585,86384585,86384585,86384585,86384585,104750039,104750039,116310292,104750039,104750039,107148331,98102844,148500776,148500776,148500776,148500776,98102844,98102845,98102845,98102845,67979222,119449475,116530693,160284636,179897305],[4610330,4610330,4610330,4610330,4610330,3766366,3766366,3372108,3766366,3766366,3682976,4041266,2596008,2596008,2596008,2596008,4041266,4041266,4041266,4041266,5917250,3284213,3365937,2399768,2116346]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310,121051310,121051310,121051310,121051310,106714413,106714413,121051310,106714413,106714413,123283836,98102845,170863562,170863562,170863562,170863562,98102844,98102844,98102845,98102845,73130060,119449474,116068829,161283687,179897305],[3239362,3239362,3239362,3239362,3239362,3698063,3698063,3239362,3698063,3698063,3176853,4041266,2225457,2225457,2225457,2225457,4041266,4041266,4041266,4041266,5486225,3284213,3378869,2383131,2116346]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[102838049,102838049,102838049,102838049,102838049,106714413,106714413,121051310,106714413,106714413,113650090,98102845,157511801,157511801,157511801,157511801,98102845,98102845,98102845,98102845,70054739,119449475,116068829,160687201,179897305],[3841091,3841091,3841091,3841091,3841091,3698063,3698063,3239362,3698063,3698063,3456906,4041266,2445945,2445945,2445945,2445945,4041266,4041266,4041266,4041266,5731039,3284213,3378869,2393064,2116346]⟩,
⟨48940,112189315334,10866363364,0,0,0,0,[86384585,86384585,86384585,86384585,86384585,104750039,104750039,116310292,104750039,104750039,107148331,98102844,148500776,148500776,148500776,148500776,98102844,98102844,98102844,98102844,67979222,119449474,116068829,160284636,179897305],[4610330,4610330,4610330,4610330,4610330,3766366,3766366,3372108,3766366,3766366,3682976,4041266,2596008,2596008,2596008,2596008,4041266,4041266,4041266,4041266,5917250,3284213,3378869,2399768,2116346]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,109071757,109071757,121051310,109071757,109071757,113759024,98102845,157662778,157662778,157662778,157662778,98102844,98102845,98102845,98102845,70089513,119449474,116068829,160693946,179897305],[3829438,3829438,3829438,3829438,3829438,3616097,3616097,3239362,3616097,3616097,3453118,4041266,2443431,2443431,2443431,2443431,4041266,4041266,4041266,4041266,5728271,3284213,3378869,2392952,2116346]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[86384585,86384585,86384585,86384585,86384585,104750039,104750039,116310292,104750039,104750039,107148331,98102844,148500776,148500776,148500776,148500776,98102844,98102844,98102844,98102844,67979222,119449475,119449475,160284636,179897305],[4610330,4610330,4610330,4610330,4610330,3766366,3766366,3372108,3766366,3766366,3682976,4041266,2596008,2596008,2596008,2596008,4041266,4041266,4041266,4041266,5917250,3284213,3284213,2399768,2116346]⟩,
⟨63174,116291348943,22118411719,0,0,0,0,[116335981,116335981,116335981,116335981,116335981,121153441,121153441,134523979,121153441,121153441,118983940,108939289,164904178,164904178,164904178,164904178,108939289,108939289,108939289,108939289,71757431,125217565,122561870,161017453,179897305],[3371389,3371389,3371389,3371389,3371389,3236503,3236503,2894688,3236503,3236503,3297248,3620703,2322838,2322838,2322838,2322838,3620703,3620703,3620703,3620703,5595494,3122710,3197068,2387565,2116346]⟩]
private theorem success : checkAll pk1_30_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_2_0 lg mn ≤ 112280121786652282 := by decide +kernel
theorem cert : Cert pk1_30_10_2_0 ![5000000000000,1490000000000,0,0] 112280121786652282 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_2_0 112280121786652282 ≤ 114732657512275885 := by decide +kernel
end pk1_30_10_2_0_v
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

namespace pk1_30_10_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,45545029],
![544056092247,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![124624687343,52043873599,0,95901856],
![0,0,8349019391,410095458],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,308949570509,67838547361,607323097],
![4905576019436,149877832539,0,1225982654],
![407723571594,0,0,0],
![43668027500343,867417463237,64582890046,0],
![21978788589539,0,3949794325,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029112165,125002117935,27171685049,382310625]
  | some i => match i.val with
    | 1 => ![440665796022,128430738193,17217761270,406538938]
    | 3 => ![415912069843,128430738193,17217761270,432250768]
    | 4 => ![415912069843,128430738193,17217761270,432250768]
    | 5 => ![1119084755661,112382615572,17187740277,652424823]
    | 7 => ![1263679341198,112382615572,17187740277,652424823]
    | 9 => ![1135584925308,112410473137,17187740277,652424823]
    | 10 => ![1173516966518,112565159854,17187740277,652424823]
    | 12 => ![1045540461031,112382615572,18022223968,652424823]
    | 13 => ![1377980227336,112382615572,17187740277,652424823]
    | 15 => ![1109179288287,112382615572,17187740277,652424823]
    | 16 => ![1163985102889,112888219684,17187740277,652424823]
    | 17 => ![1198454354071,112400007538,17187740277,652424823]
    | 18 => ![1063925474085,112778964223,19319391554,611954740]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,84037095,84037095,93311459,84037095,84037095,66712717,80791520,92459585,92459585,92459585,92459585,80791520,80791520,80791520,80791520,60738826,107646313,110062384,159667295,179897305],[5986083,5986083,5986083,5986083,5986083,4749949,4749949,4255234,4749949,4749949,6032210,4942982,4298261,4298261,4298261,4298261,4942982,4942982,4942982,4942982,6644697,3665661,3581653,2410049,2116346]⟩,
⟨66736,128372183885,17208940183,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,65505645,79329712,90786661,90786661,90786661,90786661,79329713,79329712,79329713,79329713,60353500,107343770,110062384,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3581653,2411294,2116346]⟩,
⟨66736,128372183885,17208940183,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,65505645,79329712,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,107343770,110062384,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3581653,2411294,2116346]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850,107555850,107555850,107555850,107555850,112399742,112399742,124804219,112399742,112399742,87177326,91816082,120822232,120822232,120822232,120822232,91816082,91816082,91816082,91816082,67271617,110062384,110062384,160934387,179897305],[3668806,3668806,3668806,3668806,3668806,3500381,3500381,3134283,3500381,3500381,4565061,4330763,3245776,3245776,3245776,3245776,4330763,4330763,4330763,4330763,5981479,3581653,3581653,2388948,2116346]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922,121452922,121452922,121452922,121452922,112399743,112399743,125398593,112399743,112399743,94228235,91816082,130594345,130594345,130594345,130594345,91816082,91816082,91816082,91816082,69522435,110062384,110062384,161370953,179897305],[3228118,3228118,3228118,3228118,3228118,3500381,3500381,3117641,3500381,3500381,4208928,4330763,2980984,2980984,2980984,2980984,4330763,4330763,4330763,4330763,5777174,3581653,3581653,2381678,2116346]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679,109141679,109141679,109141679,109141679,113514862,113514862,125398593,113514862,113514862,87981922,91816082,121937352,121937352,121937352,121937352,91816082,91816082,91816082,91816082,67528464,110239010,110062384,160984205,179897305],[3613666,3613666,3613666,3613666,3613666,3461608,3461608,3117641,3461608,3461608,4524422,4330763,3214554,3214554,3214554,3214554,4330763,4330763,4330763,4330763,5958165,3575511,3581653,2388118,2116346]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,116078427,116078427,125398593,116078427,116078427,89831621,91816082,124500917,124500917,124500917,124500917,91816082,91816082,91816082,91816082,68118931,111219776,110062384,161098731,179897305],[3486904,3486904,3486904,3486904,3486904,3378600,3378600,3117641,3378600,3378600,4430996,4330763,3142775,3142775,3142775,3142775,4330763,4330763,4330763,4330763,5904569,3541409,3581653,2386211,2116346]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462,100487462,100487462,100487462,100487462,107429408,107429408,119285357,107429408,107429408,83591062,91816082,115851898,115851898,115851898,115851898,91816083,91816083,91816083,91816083,66126796,110062384,110062384,160712339,179897305],[3940459,3940459,3940459,3940459,3940459,3673203,3673203,3288808,3673203,3673203,4776477,4330763,3384943,3384943,3384943,3384943,4330763,4330763,4330763,4330763,6085394,3581653,3581653,2392646,2116346]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593,125398593,125398593,125398593,125398593,112399743,112399743,125398593,112399743,112399743,99801924,91816083,138319123,138319123,138319123,138319123,91816083,91816083,91816083,91816083,71301690,110062384,110062384,161716055,179897305],[3117641,3117641,3117641,3117641,3117641,3500381,3500381,3117641,3500381,3500381,3969439,4330763,2811345,2811345,2811345,2811345,4330763,4330763,4330763,4330763,5631774,3581653,3581653,2375931,2116346]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,111730305,111730305,124060902,111730305,111730305,86694304,91816083,120152795,120152795,120152795,120152795,91816083,91816083,91816083,91816083,67117425,110062384,110062384,160904480,179897305],[3701908,3701908,3701908,3701908,3701908,3523658,3523658,3155096,3523658,3523658,4591909,4330763,3264520,3264520,3264520,3264520,4330763,4330763,4330763,4330763,5995475,3581653,3581653,2389446,2116346]⟩,
⟨48940,112836657147,10731709135,0,0,0,0,[111871235,111871235,111871235,111871235,111871235,115434225,115434225,125398593,115434225,115434225,89366808,91816082,123856715,123856715,123856715,123856715,91816082,91816082,91816082,91816082,67970552,113268084,110062384,161069952,179897305],[3518758,3518758,3518758,3518758,3518758,3396638,3396638,3117641,3396638,3396638,4454473,4330763,3160813,3160813,3160813,3160813,4330763,4330763,4330763,4330763,5918037,3470189,3581653,2386690,2116346]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095932,125398593,113095932,113095932,91047655,91816083,126186263,126186263,126186263,126186263,91816083,91816083,91816083,91816083,68507118,110172655,110062384,161174023,179897305],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3117641,3476175,3476175,4369576,4330763,3095587,3095587,3095587,3095587,4330763,4330763,4330763,4330763,5869333,3577818,3581653,2384957,2116346]⟩,
⟨50132,112727450834,10251812680,0,0,0,0,[102254436,102254436,102254436,102254436,102254436,108671906,108671906,120664976,108671906,108671906,84487565,94698049,117094395,117094395,117094395,117094395,94698049,94698049,94698049,94698049,66412982,112101436,112575368,160767847,179897305],[3865763,3865763,3865763,3865763,3865763,3630000,3630000,3250180,3630000,3630000,4723157,4185199,3350154,3350154,3350154,3350154,4185199,4185199,4185199,4185199,6059417,3510754,3494275,2391721,2116346]⟩,
⟨72374,124945105985,27158303485,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,134698307,134698307,149563661,134698307,134698307,103266494,125059470,143120797,143120797,143120797,143120797,125059470,125059470,125059470,125059470,72407663,116808223,121791473,161930568,179897305],[2790530,2790530,2790530,2790530,2790530,2890859,2890859,2578307,2890859,2890859,3822979,3127136,2705899,2705899,2705899,2705899,3127136,3127136,3127136,3127136,5543732,3358166,3218638,2372358,2116346]⟩]
private theorem success : checkAll pk1_30_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_8_0 lg mn ≤ 117883815735247588 := by decide +kernel
theorem cert : Cert pk1_30_10_8_0 ![5000000000000,1490000000000,0,0] 117883815735247588 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_8_0 117883815735247588 ≤ 120442850049900450 := by decide +kernel
end pk1_30_10_8_0_v

namespace pk1_30_12_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471975396006,0,0,346735109],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,1479129394,0,51098234],
![0,0,0,0],
![0,0,0,0],
![367933722723,62804813811,2914013866,84513998],
![0,0,0,588933436],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2621342426515,303623996972,0,378706241],
![4905576019437,155278147432,71448939213,1238735165],
![44075751071935,0,0,0],
![0,867466567993,64847025781,0],
![21978788589540,0,3949794325,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2003451700129,118240187501,34546689775,328959324]
  | some i => match i.val with
    | 1 => ![440665796023,121516242125,18778239207,406539117]
    | 3 => ![415912069844,121516242125,18778239207,431080887]
    | 4 => ![415912069844,121516242125,18778239207,431080887]
    | 5 => ![1398256506480,100018699857,18748218215,704466181]
    | 7 => ![1420008988350,100018699857,18748218215,704466181]
    | 9 => ![1294150233166,100515830816,18748218215,704466181]
    | 10 => ![1530204539012,100018699857,18774848189,704466181]
    | 12 => ![1355275719495,101577597913,21449922314,610557121]
    | 13 => ![1820762265648,100018699857,18748218215,704466181]
    | 15 => ![1461831079191,100018699857,18748218215,704466181]
    | 16 => ![1531228071299,101178308304,20610223858,639740601]
    | 17 => ![1578271906638,100557674335,18748218215,704466181]
    | 18 => ![1750384258260,103305403314,23946769724,527830579]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121460798289,18768716141,135946600,2863447,100334165,3946940,[72978406,72978406,72978406,72978406,72978406,97522992,97522992,68485741,97522992,97522992,62445033,75623200,136839670,136839670,136839670,136839670,75623200,75623200,75623200,75623200,60738826,107646313,109751043,159667295,179897305],[5498297,5498297,5498297,5498297,5498297,4065778,4065778,5871274,4065778,4065778,6456640,5296742,2843834,2843834,2843834,2843834,5296742,5296742,5296742,5296742,6644697,3665661,3592478,2410049,2116346]⟩,
⟨66736,121460798289,18768716141,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,94877862,94877862,66628192,94877862,94877862,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,107343770,109751043,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4177597,4177597,6039882,4177597,4177597,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3676180,3592478,2411294,2116346]⟩,
⟨66736,121460798289,18768716141,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,94877862,94877862,66628192,94877862,94877862,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,107343770,109751043,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4177597,4177597,6039882,4177597,4177597,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3676180,3592478,2411294,2116346]⟩,
⟨53888,99972926646,15193069264,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,126617454,126617454,103936882,126617454,126617454,86125242,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,68298113,109751043,109751043,161133485,179897305],[3520882,3520882,3520882,3520882,3520882,3083514,3083514,3794640,3083514,3083514,4625754,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5888304,3592478,3592478,2385632,2116346]⟩,
⟨49888,99972926646,13038516109,0,0,0,0,[113549578,113549578,113549578,113549578,113549578,126617454,126617454,103936882,126617454,126617454,87185966,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,68636722,109751043,109751043,161199161,179897305],[3460401,3460401,3460401,3460401,3460401,3083514,3083514,3794640,3083514,3083514,4564625,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5857569,3592478,3592478,2384538,2116346]⟩,
⟨53272,100469833972,15991956401,0,0,0,0,[103485406,103485406,103485406,103485406,103485406,126617454,126617454,97114683,126617454,126617454,81048678,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66677553,112309167,109751043,160819163,179897305],[3813725,3813725,3813725,3813725,3813725,3083514,3083514,4083039,3083514,3083514,4927687,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6035402,3503531,3592478,2390867,2116346]⟩,
⟨58946,99972926646,18765356005,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,126617454,126617454,103936882,126617454,126617454,92559470,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,70352072,109751043,109751043,161531868,179897305],[3202684,3202684,3202684,3202684,3202684,3083514,3083514,3794640,3083514,3083514,4293216,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5707370,3592478,3592478,2378998,2116346]⟩,
⟨51784,101531123436,13231659206,0,0,0,0,[108373230,108373230,108373230,108373230,108373230,140391171,140391171,101701605,144822041,144822041,84029348,87600335,164546575,164546575,164546575,164546575,87600335,87600335,87600335,87600335,67629054,113056248,112935957,161003715,179897305],[3640385,3640385,3640385,3640385,3640385,2765842,2765842,3889133,2668539,2668539,4750409,4543696,2328793,2328793,2328793,2328793,4543696,4543696,4543696,4543696,5949035,3477554,3481737,2387793,2116346]⟩,
⟨46746,99972926646,10978280326,0,0,0,0,[122361265,122361265,122361265,122361265,122361265,126617454,126617454,103936882,126617454,126617454,106728016,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,74875010,109751043,109751043,162409132,179897305],[3202684,3202684,3202684,3202684,3202684,3083514,3083514,3794640,3083514,3083514,3697590,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5348499,3592478,3592478,2364389,2116346]⟩,
⟨49416,99972926646,12859178387,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,126617454,126617454,103936882,126617454,126617454,89225345,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,69287740,109751043,109751043,161325432,179897305],[3355769,3355769,3355769,3355769,3355769,3083514,3083514,3794640,3083514,3083514,4461618,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5798477,3592478,3592478,2382436,2116346]⟩,
⟨48940,101132013446,13166403974,0,0,0,0,[122443084,122443084,122443084,122443084,122443084,139195062,139195062,114905297,139195062,139195062,92609365,84581195,158875487,158875487,158875487,158875487,84581195,84581195,84581195,84581195,70368000,115206760,111946192,161534958,179897305],[3200394,3200394,3200394,3200394,3200394,2792109,2792109,3413262,2792109,2792109,4290696,4717588,2423235,2423235,2423235,2423235,4717588,4717588,4717588,4717588,5706102,3403007,3516152,2378946,2116346]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,126617454,126617454,117175381,126617454,126617454,94903391,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,71100308,112947676,109751043,161676995,179897305],[3095064,3095064,3095064,3095064,3095064,3083514,3083514,3347886,3083514,3083514,4176518,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5647805,3481329,3592478,2376581,2116346]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696,139967696,139967696,139967696,139967696,145566973,145566973,131351067,149602658,149602658,103296147,96577760,181409576,181409576,181409576,181409576,96577760,96577760,96577760,96577760,73779475,117885316,115879028,162196643,179897305],[2775142,2775142,2775142,2775142,2775142,2652180,2652180,2964366,2577658,2577658,3821726,4105737,2098080,2098080,2098080,2098080,4105737,4105737,4105737,4105737,5434527,3328008,3384183,2367927,2116346]⟩,
⟨80774,118186217391,34529944380,0,0,0,0,[160203981,160203981,160203981,160203981,160203981,183262943,183262943,150341574,186732942,186732942,115636549,134555521,250671240,252746180,250671240,250671240,134555521,134555521,134555521,134555521,77718826,120978339,128329284,162960715,179897305],[2401111,2401111,2401111,2401111,2401111,2075695,2075695,2565353,2033784,2033784,3390973,2893995,1445019,1434387,1445019,1445019,2893995,2893995,2893995,2893995,5151777,3241406,3035583,2355203,2116346]⟩]
private theorem success : checkAll pk1_30_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_12_12_0 lg mn ≤ 124464746564738541 := by decide +kernel
theorem cert : Cert pk1_30_12_12_0 ![5000000000000,1490000000000,0,0] 124464746564738541 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_12_12_0 124464746564738541 ≤ 127121792342032353 := by decide +kernel
end pk1_30_12_12_0_v

namespace pk1_30_14_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,228172272],
![10543246980,16711262660,0,0],
![0,0,0,0],
![0,0,0,0],
![570619178338,36712446853,1057956937,484509144],
![0,20118572470,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2621342426516,458609416332,0,1672166674],
![4905576019437,0,69891072842,0],
![277729159020,0,0,0],
![43798021912917,867759296064,41750928981,0],
![21978788589537,0,28603757496,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029112164,104658632886,31062306076,382310627]
  | some i => match i.val with
    | 1 => ![440665796021,113292032065,20634296137,406538938]
    | 3 => ![415912069842,113526537639,20634296137,433499974]
    | 4 => ![415912069842,113526537149,20634296137,433499974]
    | 5 => ![1072235574712,90760361081,20604275144,716330020]
    | 7 => ![1245375738579,90760361081,20604275144,716330020]
    | 9 => ![1001984822315,90760361081,20604275144,716330020]
    | 10 => ![1173516966517,91555585943,20647808454,715161799]
    | 12 => ![992335048284,91285790864,21820187392,673479112]
    | 13 => ![1373895095608,90760361081,20604275144,716330020]
    | 15 => ![1109179288286,90760361081,20604275144,716330020]
    | 16 => ![1001883472363,92211528431,20604275144,716327528]
    | 17 => ![1198454354070,91864579596,20604275144,716327528]
    | 18 => ![1232807445292,92521690790,23477675697,615872302]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113240287873,20623938128,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,74737790,74737790,53275960,75864421,75864421,62445033,75623200,136839670,136839670,136839670,136839670,75623200,75623200,75623200,75623200,60738826,107646313,107914763,159667295,179897305],[5986083,5986083,5986083,5986083,5986083,5358239,5358239,7602357,5280056,5280056,6456640,5296742,2843834,2843834,2843834,2843834,5296742,5296742,5296742,5296742,6644697,3665661,3656327,2410049,2116346]⟩,
⟨66736,113240287873,20623938128,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,72092659,72092659,51418412,73219290,73219290,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353501,107343771,107914763,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,5568808,5568808,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3676180,3656327,2411294,2116346]⟩,
⟨66736,113240287873,20623938128,128310011,3036123,94698049,4185199,[64841801,64841801,64841801,64841801,64841801,72092659,72092659,51418411,73219290,73219290,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,107343770,107914763,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,5568808,5568808,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3676180,3656327,2411294,2116346]⟩,
⟨53888,90718752715,17245962911,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,98492310,98492310,81253106,115703589,115703589,80625128,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66542346,107895049,107895049,160792938,179897305],[3831998,3831998,3831998,3831998,3831998,4024802,4024802,4915529,3389096,3389096,4952878,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6047674,3657012,3657012,2391303,2116346]⟩,
⟨49888,90718752715,15043415659,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,98492310,98492310,94245758,134204992,134204992,89068006,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,69237514,107895049,107895049,161315690,179897305],[3701908,3701908,3701908,3701908,3701908,4024802,4024802,4208043,2901693,2901693,4469565,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5803036,3657012,3657012,2382598,2116346]⟩,
⟨53272,90718752715,18047610188,0,0,0,0,[96301306,96301306,96301306,96301306,96301306,98492310,98492310,75981388,108196717,108196717,77199463,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,65448792,107895049,107895049,160580834,179897305],[4117423,4117423,4117423,4117423,4117423,4024802,4024802,5271965,3646523,3646523,5187704,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6148261,3657012,3657012,2394836,2116346]⟩,
⟨58946,91513619847,20637473723,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,103994052,103994052,88853386,126526309,126526309,85563937,77945979,146412040,146412040,146412040,146412040,77945979,77945979,77945979,77945979,68118931,111078416,107934687,161098731,179897305],[3486904,3486904,3486904,3486904,3486904,3792652,3792652,4480406,3086066,3086066,4659138,5136064,2633622,2633622,2633622,2633622,5136064,5136064,5136064,5136064,5904569,3546325,3655634,2386211,2116346]⟩,
⟨51784,91243946134,15526947606,0,0,0,0,[95373853,95373853,95373853,95373853,95373853,102145917,102145917,75257250,107165552,107165552,76728904,82258165,154511958,154511958,154511958,154511958,82258165,82258165,82258165,82258165,65298578,111226450,109348352,160551699,179897305],[4156630,4156630,4156630,4156630,4156630,3870350,3870350,5322057,3682377,3682377,5220255,4855752,2495902,2495902,2495902,2495902,4855752,4855752,4855752,4855752,6163682,3541177,3606480,2395321,2116346]⟩,
⟨46746,90718752715,12973389881,0,0,0,0,[106603833,106603833,106603833,106603833,106603833,98492310,98492310,103890031,139152738,139152738,95335042,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,71238101,107895049,107895049,161703721,179897305],[3701908,3701908,3701908,3701908,3701908,4024802,4024802,3796620,2793039,2793039,4158271,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5636836,3657012,3657012,2376136,2116346]⟩,
⟨49416,90718752715,14852519126,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,98492310,98492310,84025403,119651311,119651311,82426620,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,67117425,107895049,107895049,160904480,179897305],[3701908,3701908,3701908,3701908,3701908,4024802,4024802,4750644,3278562,3278562,4845733,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5995475,3657012,3657012,2389446,2116346]⟩,
⟨48940,92169267260,15030753921,0,0,0,0,[96291570,96291570,96291570,96291570,96291570,107059260,107059260,75973786,108185891,108185891,77194522,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,65447215,111057911,107914763,160580528,179897305],[4117835,4117835,4117835,4117835,4117835,3686073,3686073,5272491,3646899,3646899,5188046,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6148423,3547038,3656327,2394841,2116346]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,105437974,105437974,90724727,129191079,129191079,86779971,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,68507118,111057911,107914763,161174023,179897305],[3403640,3403640,3403640,3403640,3403640,3742446,3742446,4385886,3011800,3011800,4586814,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5869333,3547038,3656327,2384957,2116346]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792,118485792,118485792,118485792,118485792,108508644,108508644,93302609,132861957,132861957,88455129,88217671,165706166,165706166,165706166,165706166,88217671,88217671,88217671,88217671,69041869,114165535,111302058,161277743,179897305],[3311195,3311195,3311195,3311195,3311195,3635677,3635677,4255681,2931186,2931186,4500521,4512515,2309482,2309482,2309482,2309482,4512515,4512515,4512515,4512515,5820794,3438984,3538549,2383230,2116346]⟩,
⟨72374,104610772411,31047174324,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,149274338,149274338,109528162,155966978,155966978,98998810,115367723,216704236,216704236,216704236,216704236,115367723,115367723,115367723,115367723,72407663,116808223,120202665,161930568,179897305],[2790530,2790530,2790530,2790530,2790530,2583126,2583126,3600228,2471671,2471671,4003390,3398500,1724742,1724742,1724742,1724742,3398500,3398500,3398500,3398500,5543732,3358166,3263124,2372358,2116346]⟩]
private theorem success : checkAll pk1_30_14_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_12_0 lg mn ≤ 115301856431791775 := by decide +kernel
theorem cert : Cert pk1_30_14_12_0 ![5000000000000,1490000000000,0,0] 115301856431791775 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_12_0 115301856431791775 ≤ 117859014494174084 := by decide +kernel
end pk1_30_14_12_0_v

namespace pk1_30_14_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![10543246980,16711262660,0,228172272],
![0,0,0,0],
![0,0,0,0],
![1116682374505,21305609242,2806463335,415496905],
![1831003500,60922942182,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335939631646,437402224364,0,1461879230],
![5635389865473,0,75060326319,0],
![43085276824602,0,0,85691705],
![0,647699079231,34833169106,0],
![21976957586038,215869876701,28603757496,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029112165,104658632886,31062306076,382310173]
  | some i => match i.val with
    | 1 => ![440665796022,113292032065,20634296137,406538938]
    | 3 => ![415912069843,113526537149,20634296137,433499974]
    | 4 => ![415912069843,113526537149,20634296137,433499974]
    | 5 => ![1072235574713,90760361081,20604275144,674599804]
    | 7 => ![1245375738580,90760361081,20604275144,674599804]
    | 9 => ![1001984822316,90760361081,20604275144,674599804]
    | 10 => ![1173516966518,91555585943,20647808454,673597539]
    | 12 => ![986167694908,91543351749,21894775443,637944301]
    | 13 => ![1373895095609,90760361081,20604275144,674599804]
    | 15 => ![1109179288287,90760361081,20604275144,674599804]
    | 16 => ![1001883472364,92211528431,20604275144,674599804]
    | 17 => ![1198454354071,91864579596,20604275144,674599804]
    | 18 => ![1198341941056,93869357973,23856867678,583031102]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113240287873,20623938128,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,74737790,74737790,53275960,75864421,75864421,89072877,81553325,158106798,158106798,158106798,158106798,81553325,81553325,81553325,81553325,64796372,119449474,116068829,159667295,179897305],[5986083,5986083,5986083,5986083,5986083,5358239,5358239,7602357,5280056,5280056,4469319,4897673,2436036,2436036,2436036,2436036,4897673,4897673,4897673,4897673,6215241,3284213,3378869,2410049,2116346]⟩,
⟨66736,113240287873,20623938128,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,72092659,72092659,51418411,73219290,73219290,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,119449474,116068829,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,5568808,5568808,7885171,5479121,5479121,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,113240287873,20623938128,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,72092659,72092659,51418411,73219290,73219290,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,119449474,116068829,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,5568808,5568808,7885171,5479121,5479121,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3284213,3378869,2411294,2116346]⟩,
⟨53888,90718752715,17245962911,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,98492310,98492310,81253106,115703589,115703589,107252972,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,70599892,119449474,116068829,160792938,179897305],[3831998,3831998,3831998,3831998,3831998,4024802,4024802,4915529,3389096,3389096,3679337,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5687642,3284213,3378869,2391303,2116346]⟩,
⟨49888,90718752715,15043415659,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,98492310,98492310,94245758,134204992,134204992,115695850,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,73295060,119449474,116068829,161315690,179897305],[3701908,3701908,3701908,3701908,3701908,4024802,4024802,4208043,2901693,2901693,3389312,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5473090,3284213,3378869,2382598,2116346]⟩,
⟨53272,90718752715,18047610188,0,0,0,0,[96301306,96301306,96301306,96301306,96301306,98492310,98492310,75981388,108196717,108196717,103827307,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,69506338,119449474,116068829,160580834,179897305],[4117423,4117423,4117423,4117423,4117423,4024802,4024802,5271965,3646523,3646523,3799272,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5778635,3284213,3378869,2394836,2116346]⟩,
⟨58946,91513619847,20637473723,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,103994052,103994052,88853386,126526309,126526309,112191782,84232741,158220958,158220958,158220958,158220958,84232741,84232741,84232741,84232741,72176477,119469979,116088753,161098731,179897305],[3486904,3486904,3486904,3486904,3486904,3792652,3792652,4480406,3086066,3086066,3507612,4738312,2434135,2434135,2434135,2434135,4738312,4738312,4738312,4738312,5562136,3283639,3378311,2386211,2116346]⟩,
⟨51784,91501391156,15469506137,0,0,0,0,[94781093,94781093,94781093,94781093,94781093,103936882,103936882,74794435,106506508,106506508,103056001,88813108,166824621,166824621,166824621,166824621,88813108,88813108,88813108,88813108,69260119,120549985,117590336,160533078,179897305],[4181688,4181688,4181688,4181688,4181688,3794640,3794640,5354072,3705292,3705292,3831878,4482440,2290856,2290856,2290856,2290856,4482440,4482440,4482440,4482440,5800984,3253399,3336268,2395631,2116346]⟩,
⟨46746,90718752715,12973389881,0,0,0,0,[106603833,106603833,106603833,106603833,106603833,98492310,98492310,103890031,139152738,139152738,121962887,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,75295647,119449474,116068829,161703721,179897305],[3701908,3701908,3701908,3701908,3701908,4024802,4024802,3796620,2793039,2793039,3213839,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5319401,3284213,3378869,2376136,2116346]⟩,
⟨49416,90718752715,14852519126,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,98492310,98492310,84025403,119651311,119651311,109054464,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,71174971,119449474,116068829,160904480,179897305],[3701908,3701908,3701908,3701908,3701908,4024802,4024802,4750644,3278562,3278562,3616699,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5641862,3284213,3378869,2389446,2116346]⟩,
⟨48940,92169267260,15030753921,0,0,0,0,[96291570,96291570,96291570,96291570,96291570,107059260,107059260,75973786,108185891,108185891,103822367,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,69504761,119449474,116068829,160580528,179897305],[4117835,4117835,4117835,4117835,4117835,3686073,3686073,5272491,3646899,3646899,3799481,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5778778,3284213,3378869,2394841,2116346]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,105437974,105437974,90724727,129191079,129191079,113407815,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,72564664,119449474,116068829,161174023,179897305],[3403640,3403640,3403640,3403640,3403640,3742446,3742446,4385886,3011800,3011800,3465330,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5531234,3284213,3378869,2384957,2116346]⟩,
⟨50132,93826351031,14374301511,0,0,0,0,[115173299,115173299,115173299,115173299,115173299,114806271,114806271,90716277,129179048,129179048,113402325,95867818,180076036,180076036,180076036,180076036,95867818,95867818,95867818,95867818,72562912,123395406,119903083,161173683,179897305],[3403943,3403943,3403943,3403943,3403943,3416705,3416705,4386313,3012064,3012064,3465521,4135748,2114187,2114187,2114187,2114187,4135748,4135748,4135748,4135748,5531373,3173729,3271512,2384963,2116346]⟩,
⟨72374,104610772411,31047174324,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,149274338,149274338,109528162,155966978,155966978,125626654,115021224,228513154,228513154,228513154,228513154,115021224,115021224,115021224,115021224,76465209,128913927,128356731,161930568,179897305],[2790530,2790530,2790530,2790530,2790530,2583126,2583126,3600228,2471671,2471671,3111255,3409231,1627494,1627494,1627494,1627494,3409231,3409231,3409231,3409231,5238496,3019214,3034815,2372358,2116346]⟩]
private theorem success : checkAll pk1_30_14_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_4_0 lg mn ≤ 117507896203379929 := by decide +kernel
theorem cert : Cert pk1_30_14_4_0 ![5000000000000,1490000000000,0,0] 117507896203379929 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_4_0 117507896203379929 ≤ 120068012600135903 := by decide +kernel
end pk1_30_14_4_0_v

namespace pk1_30_14_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![228790756897,0,0,39971203],
![0,0,0,0],
![0,0,0,2898047],
![0,0,0,0],
![0,0,0,0],
![399708851211,61148316525,0,109925392],
![0,0,6419139180,444379875],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2574005243724,303676620810,0,561690927],
![4905576019437,155633923734,68669372112,1225982654],
![44075751071935,0,0,0],
![0,867461031733,40170877059,0],
![21978788589539,0,28596163365,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029112166,122047795681,27736688944,382310624]
  | some i => match i.val with
    | 1 => ![440665796023,124599244967,18082460676,406538938]
    | 3 => ![415912069844,124599244967,18082460676,432250768]
    | 4 => ![415912069844,124599244967,18082460676,432250768]
    | 5 => ![1072235574714,102751462655,18052439684,660570134]
    | 7 => ![1234466045538,102751462655,18052439684,660570134]
    | 9 => ![1068997344382,102876099305,18052439684,660570134]
    | 10 => ![1173516966519,103162628251,18079069658,660570134]
    | 12 => ![998784681020,102751462655,18052439684,660570134]
    | 13 => ![1376946192859,102751462655,18052439684,660570134]
    | 15 => ![1109179288288,102751462655,18052439684,660570134]
    | 16 => ![1122958244843,103366460719,18052439684,660570134]
    | 17 => ![1198454354072,102829275506,18052439684,660570134]
    | 18 => ![1134025008217,103674521299,20763789246,566325114]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,75466498,75466498,69653538,75466498,75466498,64753350,78418656,107964386,107964386,107964386,107964386,78418656,78418656,78418656,78418656,60738826,107646313,109786145,159667295,179897305],[5986083,5986083,5986083,5986083,5986083,5307582,5307582,5765273,5307582,5307582,6219658,5103367,3654601,3654601,3654601,3654601,5103367,5103367,5103367,5103367,6644697,3665661,3591258,2410049,2116346]⟩,
⟨66736,124542414249,18073250605,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,73453926,73453926,67795989,73453926,73453926,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,107343770,109786145,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3676180,3591258,2411294,2116346]⟩,
⟨66736,124542414249,18073250605,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,73453926,73453926,67795989,73453926,73453926,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,107343770,109786145,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3676180,3591258,2411294,2116346]⟩,
⟨53888,102704460117,14587121316,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,104400062,104400062,97630684,104400062,104400062,82933445,87986220,138276375,138276375,138276375,138276375,87986220,87986220,87986220,87986220,66542346,109786145,109786145,160792938,179897305],[3831998,3831998,3831998,3831998,3831998,3778535,3778535,4061226,3778535,3778535,4815589,4524205,2812284,2812284,2812284,2812284,4524205,4524205,4524205,4524205,6047674,3591258,3591258,2391303,2116346]⟩,
⟨49888,102704460117,12446734469,0,0,0,0,[118645210,118645210,118645210,118645210,118645210,104400063,104400063,109804656,104400063,104400063,90844330,87986221,151466330,151466330,151466330,151466330,87986221,87986221,87986221,87986221,69067689,109786145,109786145,161282751,179897305],[3306732,3306732,3306732,3306732,3306732,3778535,3778535,3590614,3778535,3778535,4379845,4524205,2546622,2546622,2546622,2546622,4524205,4524205,4524205,4524205,5818451,3591258,3591258,2383146,2116346]⟩,
⟨53272,102829040700,15494605172,0,0,0,0,[102741905,102741905,102741905,102741905,102741905,105515182,105515183,97387662,105515183,105515183,82775524,87986220,138013071,138013071,138013071,138013071,87986220,87986220,87986220,87986220,66491934,110576383,109786145,160783161,179897305],[3845156,3845156,3845156,3845156,3845156,3739761,3739761,4071499,3739761,3739761,4824982,4524205,2818066,2818066,2818066,2818066,4524205,4524205,4524205,4524205,6052250,3563781,3591258,2391466,2116346]⟩,
⟨58946,103115440751,18069890469,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,108078747,108078748,105230963,108078748,108078748,87872255,87986220,146510938,146510938,146510938,146510938,87986220,87986220,87986220,87986220,68118931,112393073,109786145,161098731,179897305],[3486904,3486904,3486904,3486904,3486904,3650625,3650625,3749644,3650625,3650625,4529961,4524205,2631450,2631450,2631450,2631450,4524205,4524205,4524205,4524205,5904569,3500613,3591258,2386211,2116346]⟩,
⟨51784,102704460117,12969862798,0,0,0,0,[95993731,95993731,95993731,95993731,95993731,99806624,99806624,92118817,99806624,99806624,79351726,87986220,132304513,132304513,132304513,132304513,87986220,87986220,87986220,87986220,65398976,109786145,109786145,160571172,179897305],[4130426,4130426,4130426,4130426,4130426,3969241,3969241,4315473,3969241,3969241,5038821,4524205,2943428,2943428,2943428,2943428,4524205,4524205,4524205,4524205,6153375,3591258,3591258,2394997,2116346]⟩,
⟨46746,102704460117,10389388376,0,0,0,0,[131707428,131707428,131707428,131707428,131707428,104400062,104400062,120496567,104400062,104400062,97792142,87986220,163050538,163050538,163050538,163050538,87986220,87986220,87986220,87986220,71285596,109786145,109786145,161712933,179897305],[2956540,2956540,2956540,2956540,2956540,3778535,3778535,3254895,3778535,3778535,4054400,4524205,2353707,2353707,2353707,2353707,4524205,4524205,4524205,4524205,5633055,3591258,3591258,2375982,2116346]⟩,
⟨49416,102704460117,12270808535,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,104400063,104400063,100402980,104400063,104400063,84734937,87986220,141280034,141280034,141280034,141280034,87986220,87986220,87986220,87986220,67117425,109786145,109786145,160904480,179897305],[3701908,3701908,3701908,3701908,3701908,3778535,3778535,3944031,3778535,3778535,4708444,4524205,2746323,2746323,2746323,2746323,4524205,4524205,4524205,4524205,5995475,3591258,3591258,2389446,2116346]⟩,
⟨48940,103319181525,12711448917,0,0,0,0,[107928138,107928138,107928138,107928138,107928138,109902430,109902430,101436972,109902430,109902430,85406846,87986220,142400318,142400318,142400318,142400318,87986220,87986220,87986220,87986220,67331914,112822946,109786145,160946082,179897305],[3655861,3655861,3655861,3655861,3655861,3587214,3587214,3900320,3587214,3587214,4668481,4524205,2721721,2721721,2721721,2721721,4524205,4524205,4524205,4524205,5976006,3485666,3591258,2388753,2116346]⟩,
⟨54848,102782237963,15118408326,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,105096251,105096252,107102304,105096252,105096252,89088288,87986221,148538452,148538452,148538452,148538452,87986221,87986221,87986221,87986221,68507118,110279505,109786145,161174023,179897305],[3403640,3403640,3403640,3403640,3403640,3754328,3754328,3684576,3754328,3754328,4468541,4524205,2595381,2595381,2595381,2595381,4524205,4524205,4524205,4524205,5869333,3574103,3591258,2384957,2116346]⟩,
⟨50132,103627103524,12236674965,0,0,0,0,[108991740,108991740,108991740,108991740,108991740,110802175,110802175,102267413,110802175,110802175,85946482,94698049,143300063,143300063,143300063,143300063,94698049,94698049,94698049,94698049,67504179,112958201,112982428,160979494,179897305],[3618879,3618879,3618879,3618879,3618879,3555930,3555930,3865214,3555930,3555930,4636386,4185199,2701962,2701962,2701962,2701962,4185199,4185199,4185199,4185199,5960369,3480964,3480121,2388197,2116346]⟩,
⟨72374,121992112727,27723053214,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,136413246,136413246,125905739,136413246,136413246,101307127,122686606,168911134,168911134,168911134,168911134,122686606,122686606,122686606,122686606,72407663,116808223,121161979,161930568,179897305],[2790530,2790530,2790530,2790530,2790530,2853199,2853199,3103441,2853199,2853199,3905809,3193575,2256109,2256109,2256109,2256109,3193575,3193575,3193575,3193575,5543732,3358166,3236264,2372358,2116346]⟩]
private theorem success : checkAll pk1_30_14_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_8_0 lg mn ≤ 116562837434832023 := by decide +kernel
theorem cert : Cert pk1_30_14_8_0 ![5000000000000,1490000000000,0,0] 116562837434832023 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_8_0 116562837434832023 ≤ 119121640165716587 := by decide +kernel
end pk1_30_14_8_0_v

namespace pk1_30_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![544056092247,0,0,45545029],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1247134379990,14528615264,3994060170,0],
![3565023860,79075868096,7605478074,483998613],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973598,390373548187,0,494624374],
![4480587730519,0,72786985221,1070281623],
![0,0,0,153536859],
![42336613645762,691292603747,51245516602,0],
![21288953932962,203026821133,3845625029,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029059013,125434578689,27088978430,382307510]
  | some i => match i.val with
    | 1 => ![440665661627,128430738193,17217761270,406538938]
    | 3 => ![415912303649,128430738193,17217761270,432250768]
    | 4 => ![415912303649,128430738193,17217761270,432250768]
    | 5 => ![1119084621266,112382615572,17187740804,530474873]
    | 7 => ![1263679206803,112382615572,17187740804,530474873]
    | 9 => ![1135584790914,112410473137,17187740804,530474873]
    | 10 => ![1173516832124,112565159854,17187740804,530474873]
    | 12 => ![1045540637405,112382615572,18536114049,539848529]
    | 13 => ![1377980092942,112382615572,17187740804,530474873]
    | 15 => ![1109179153892,112382615572,17187740804,530474873]
    | 16 => ![1163984968495,112484552643,17187740804,530474873]
    | 17 => ![1198454550885,112400007538,17187740804,530474873]
    | 18 => ![1073411575089,112408026520,22959751549,524337990]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,84037095,84037095,93311459,84037095,84037095,121449995,91930650,168321974,168321974,168321974,168321974,91930650,91930650,91930650,91930650,67388104,123213799,119726616,154422962,174072210],[5986083,5986083,5986083,5986083,5986083,4749949,4749949,4255234,4749949,4749949,3228199,4324977,2265920,2265920,2265920,2265920,4324977,4324977,4324977,4324977,5970905,3178814,3276453,2497384,2186703]⟩,
⟨66736,128372183885,17208940183,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,123213798,119726616,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,128372183885,17208940183,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,123213798,119726616,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2498629,2186703]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850,107555850,107555850,107555850,107555850,112399742,112399742,124804219,112399742,112399742,141914604,103503336,194418429,194418429,170456466,194418429,103503336,103503336,103503336,103503336,73920895,123213798,119726616,155690054,174072210],[3668806,3668806,3668806,3668806,3668806,3500381,3500381,3134283,3500381,3500381,2732387,3812967,1940957,1940957,2230374,1940957,3812967,3812967,3812967,3812967,5423269,3178814,3276453,2476283,2186703]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922,121452922,121452922,121452922,121452922,112399743,112399743,125398593,112399743,112399743,148965514,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,76171713,123213798,119726616,156126620,174072210],[3228118,3228118,3228118,3228118,3228118,3500381,3500381,3117641,3500381,3500381,2588269,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5258799,3178814,3276453,2469013,2186703]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679,109141679,109141679,109141679,109141679,113514862,113514862,125398593,113514862,113514862,142719201,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,74177742,123213798,119726616,155739872,174072210],[3613666,3613666,3613666,3613666,3613666,3461608,3461608,3117641,3461608,3461608,2714718,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5402823,3178814,3276453,2475453,2186703]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,116078427,116078427,125398593,116078427,116078427,144568900,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,74768209,123213798,119726616,155854398,174072210],[3486904,3486904,3486904,3486904,3486904,3378600,3378600,3117641,3378600,3378600,2674098,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5355886,3178814,3276453,2473546,2186703]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462,100487462,100487462,100487462,100487462,107429408,107429408,119285357,107429408,107429408,138328340,104706585,191714287,191714287,191714287,191714287,104706585,104706585,104706585,104706585,72776074,123213798,121316355,155468006,174072210],[3940459,3940459,3940459,3940459,3940459,3673203,3673203,3288808,3673203,3673203,2811143,3767877,1973618,1973618,1973618,1973618,3767877,3767877,3767877,3767877,5514404,3178814,3231941,2479981,2186703]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593,125398593,125398593,125398593,125398593,112399743,112399743,125398593,112399743,112399743,154539202,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,77950968,123213798,119726616,156471722,174072210],[3117641,3117641,3117641,3117641,3117641,3500381,3500381,3117641,3500381,3500381,2495448,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5135719,3178814,3276453,2463266,2186703]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,111730305,111730305,124060902,111730305,111730305,141431582,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,73766703,123213798,119726616,155660147,174072210],[3701908,3701908,3701908,3701908,3701908,3523658,3523658,3155096,3523658,3523658,2742994,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5435544,3178814,3276453,2476781,2186703]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235,111871235,111871235,111871235,111871235,115434225,115434225,125398593,115434225,115434225,144104086,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,74619830,123213798,119726616,155825619,174072210],[3518758,3518758,3518758,3518758,3518758,3396638,3396638,3117641,3396638,3396638,2684305,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5367630,3178814,3276453,2474025,2186703]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095932,125398593,113095932,113095932,145784934,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,75156396,123213798,119726616,155929691,174072210],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3117641,3476175,3476175,2647393,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5329034,3178814,3276453,2472292,2186703]⟩,
⟨50132,112356679996,10332680918,0,0,0,0,[103166181,103166181,103166181,103166181,103166181,109313024,109313024,121376849,109313024,109313024,139687432,105735340,193597903,193597903,193597903,193597903,105735340,105735340,105735340,105735340,73209929,123239060,126530562,155552156,174072210],[3827220,3827220,3827220,3827220,3827220,3607708,3607708,3230248,3607708,3607708,2781297,3732106,1950868,1950868,1950868,1950868,3732106,3732106,3732106,3732106,5479867,3178107,3085946,2478580,2186703]⟩,
⟨72374,125377372197,27075634070,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,134698307,134698307,149563661,134698307,134698307,158003772,119599754,218983186,218983186,202924354,202924354,119599754,119599754,119599754,119599754,79056941,134074824,131358217,156686236,174072210],[2790530,2790530,2790530,2790530,2790530,2890859,2890859,2578307,2890859,2890859,2437752,3280005,1705974,1705974,1838221,1838221,3280005,3280005,3280005,3280005,5059213,2904551,2964209,2459693,2186703]⟩]
private theorem success : checkAll pk1_30_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_0_0 lg mn ≤ 120039052749076162 := by decide +kernel
theorem cert : Cert pk1_30_18_0_0 ![5000000000000,1490000000000,0,0] 120039052749076162 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_0_0 120039052749076162 ≤ 122620464716648419 := by decide +kernel
end pk1_30_18_0_0_v

namespace pk1_30_18_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![544056092247,0,0,45545029],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1247134379990,13996922992,11599538242,0],
![3565007876,79607560368,0,483998613],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973598,230124091478,0,1564905995],
![4480587730519,160249456709,72786985221,0],
![0,0,0,153536859],
![40248199498351,707131383146,22036541495,0],
![20479218805309,189815800705,26784565613,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029074997,149351338681,22514980951,382310111]
  | some i => match i.val with
    | 1 => ![440665677612,128430738193,17217761270,406538938]
    | 3 => ![415912314697,128430738193,17217761270,432250768]
    | 4 => ![415912314697,128430738193,17217761270,432250768]
    | 5 => ![1119084637250,112382615572,17187740829,530474874]
    | 7 => ![1263679222788,112382615572,17187740829,530474874]
    | 9 => ![1135584806897,112410473137,17187740829,530474874]
    | 10 => ![1173516848108,112565159854,17187740829,530474874]
    | 12 => ![1045540648452,112382615572,18536097908,539848529]
    | 13 => ![1304732908764,112382615572,17187740829,530474874]
    | 15 => ![1109179169876,112382615572,17187740829,530474874]
    | 16 => ![1163984984479,112484552643,17187740829,530474874]
    | 17 => ![1198454566870,112400007538,17187740829,530474874]
    | 18 => ![1073411586136,112408026520,18084934129,524337991]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,84037095,84037095,93311459,84037095,84037095,121449995,91930650,168321974,168321974,168321974,168321974,91930650,91930650,91930650,91930650,67388104,123213799,119726616,148117535,167105505],[5986083,5986083,5986083,5986083,5986083,4749949,4749949,4255234,4749949,4749949,3228199,4324977,2265920,2265920,2265920,2265920,4324977,4324977,4324977,4324977,5970905,3178814,3276453,2602390,2286179]⟩,
⟨66736,128372183885,17208940183,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,123213798,119726616,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,128372183885,17208940183,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,123213799,119726616,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2603635,2286179]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850,107555850,107555850,107555850,107555850,112399742,112399742,124804219,112399742,112399742,141914604,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,73920895,123213799,119726616,149384627,167105505],[3668806,3668806,3668806,3668806,3668806,3500381,3500381,3134283,3500381,3500381,2732387,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5423269,3178814,3276453,2581289,2286179]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922,121452922,121452922,121452922,121452922,112399742,112399742,125398593,112399742,112399742,148965514,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,76171713,123213799,119726616,149821193,167105505],[3228118,3228118,3228118,3228118,3228118,3500381,3500381,3117641,3500381,3500381,2588269,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5258799,3178814,3276453,2574019,2286179]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679,109141679,109141679,109141679,109141679,113514862,113514862,125398593,113514862,113514862,142719201,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,74177742,123213799,119726616,149434445,167105505],[3613666,3613666,3613666,3613666,3613666,3461608,3461608,3117641,3461608,3461608,2714718,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5402823,3178814,3276453,2580459,2286179]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,116078427,116078427,125398593,116078427,116078427,144568900,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,74768209,123213798,119726616,149548971,167105505],[3486904,3486904,3486904,3486904,3486904,3378600,3378600,3117641,3378600,3378600,2674098,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5355886,3178814,3276453,2578552,2286179]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462,100487462,100487462,100487462,100487462,107429408,107429408,119285357,107429408,107429408,138328340,104706585,191714287,191714287,191714287,191714287,104706585,104706585,104706585,104706585,72776074,123213798,121316355,149162579,167105505],[3940459,3940459,3940459,3940459,3940459,3673203,3673203,3288808,3673203,3673203,2811143,3767877,1973618,1973618,1973618,1973618,3767877,3767877,3767877,3767877,5514404,3178814,3231941,2584987,2286179]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593,125398593,125398593,125398593,125398593,112399743,112399743,125398593,112399743,112399743,150967415,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,76810768,123213798,119726616,149945144,167105505],[3117641,3117641,3117641,3117641,3117641,3500381,3500381,3117641,3500381,3500381,2554930,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5214592,3178814,3276453,2571955,2286179]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,111730305,111730305,124060902,111730305,111730305,141431582,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,73766703,123213798,119726616,149354720,167105505],[3701908,3701908,3701908,3701908,3701908,3523658,3523658,3155096,3523658,3523658,2742994,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5435544,3178814,3276453,2581787,2286179]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235,111871235,111871235,111871235,111871235,115434225,115434225,125398593,115434225,115434225,144104086,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,74619830,123213799,119726616,149520192,167105505],[3518758,3518758,3518758,3518758,3518758,3396638,3396638,3117641,3396638,3396638,2684305,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5367630,3178814,3276453,2579031,2286179]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095932,125398593,113095932,113095932,145784934,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,75156396,123213799,119726616,149624264,167105505],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3117641,3476175,3476175,2647393,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5329034,3178814,3276453,2577298,2286179]⟩,
⟨50132,112356679996,10332680918,0,0,0,0,[103166181,103166181,103166181,103166181,103166181,109313024,109313024,121376849,109313024,109313024,139687432,105735340,193597903,193597903,193597903,193597903,105735340,105735340,105735340,105735340,73209929,123239060,120784151,149246729,167105505],[3827220,3827220,3827220,3827220,3827220,3607708,3607708,3230248,3607708,3607708,2781297,3732106,1950868,1950868,1950868,1950868,3732106,3732106,3732106,3732106,5479867,3178107,3246843,2583585,2286179]⟩,
⟨72374,149283373284,22503694195,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,134698307,134698307,149563661,134698307,134698307,158003772,119599754,218983186,218983186,218983186,202924354,119599754,119599754,119599754,119599754,79056941,129635714,125966779,150380809,167105505],[2790530,2790530,2790530,2790530,2790530,2890859,2890859,2578307,2890859,2890859,2437752,3280005,1705974,1705974,1705974,1838221,3280005,3280005,3280005,3280005,5059213,3002036,3101732,2564699,2286179]⟩]
private theorem success : checkAll pk1_30_18_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_16_0 lg mn ≤ 117976393225665713 := by decide +kernel
theorem cert : Cert pk1_30_18_16_0 ![5000000000000,1490000000000,0,0] 117976393225665713 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_16_0 117976393225665713 ≤ 120579759641125436 := by decide +kernel
end pk1_30_18_16_0_v

namespace pk1_30_18_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54895689157,0,0,520961333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,17122283],
![849920281185,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1254181453021,13396118165,3056215456,0],
![3352086377,80350393241,9139168579,493504253],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,991,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1729409715886,390373548187,0,1559351882],
![4480587730519,0,72786985221,0],
![42336613645762,0,0,159090973],
![0,692366961464,27060430978,0],
![21289166870444,201952463416,28030710655,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942746293281,128705596746,19747462710,461889049]
  | some i => match i.val with
    | 1 => ![440665661627,131070937896,16621915479,406538938]
    | 3 => ![415912303649,131070937896,16621915479,431587658]
    | 4 => ![415912303649,131070937896,16621915479,431587658]
    | 5 => ![757384709964,112287349832,16591895011,581930158]
    | 7 => ![981363467108,112240586535,16591895011,549392041]
    | 9 => ![778207488188,112323501911,16591895011,565654086]
    | 10 => ![829016935073,112373984679,16591895011,549392041]
    | 12 => ![700030573363,112240586535,16983731477,631621587]
    | 13 => ![1030924918505,112240586535,16591895011,549392041]
    | 15 => ![833363721906,112240586535,16591895011,549392041]
    | 16 => ![700030573363,112240586535,16591895011,631621587]
    | 17 => ![835597395359,112299476935,16591895011,549392041]
    | 18 => ![700030708173,112240586535,17107646121,631621587]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2863447,100334165,3946940,[61152837,61152837,61152837,61152837,61152837,90931436,90931436,100966662,90931436,90931436,126768133,95956174,175692576,175692576,175692576,175692576,95956174,95956174,95956174,95956174,67388104,123213798,119726616,154422962,174072210],[6596965,6596965,6596965,6596965,6596965,4375446,4375446,3920202,4375446,4375446,3079295,4132013,2167131,2167131,2167131,2167131,4132013,4132013,4132013,4132013,5970905,3178814,3276453,2497384,2186703]⟩,
⟨66736,131011195900,16613362431,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,89258511,89258511,99109113,89258511,89258511,125561062,95042491,174019651,174019651,174019651,174019651,95042491,95042491,95042491,95042491,67002779,123213798,119726616,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,4459943,4459943,3998727,4459943,4459943,3113092,4170638,2187337,2187337,2187337,2187337,4170638,4170638,4170638,4170638,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,131011195900,16613362431,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,89258511,89258511,99109113,89258511,89258511,125561062,95042491,174019651,174019651,174019651,174019651,95042491,95042491,95042491,95042491,67002779,123213799,119726616,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,4459943,4459943,3998727,4459943,4459943,3113092,4170638,2187337,2187337,2187337,2187337,4170638,4170638,4170638,4170638,6005881,3178814,3276453,2498629,2186703]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,108586317,108586318,120614223,108586318,108586318,139535502,103503336,193387337,193387337,193387337,193387337,103503336,103503336,103503336,103503336,71463753,123213798,119726616,155213470,174072210],[4247622,4247622,4247622,4247622,4247622,3632976,3632976,3251601,3632976,3632976,2784633,3812967,1953411,1953411,1953411,1953411,3812967,3812967,3812967,3812967,5618873,3178814,3276453,2484220,2186703]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310,121051310,121051310,121051310,121051310,106714413,106714413,121051310,106714413,106714413,143349417,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,74950300,123213798,119726616,155889716,174072210],[3239362,3239362,3239362,3239362,3239362,3698063,3698063,3239362,3698063,3698063,2700878,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5343290,3178814,3276453,2472958,2186703]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722,96031722,96031722,96031722,96031722,110033461,110033461,121051310,110033461,110033461,140550891,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,71787889,123213798,119726616,155276339,174072210],[4128820,4128820,4128820,4128820,4128820,3582658,3582658,3239362,3582658,3582658,2762335,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5593070,3178814,3276453,2483173,2186703]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,112054253,112054253,121051310,112054253,112054253,143028525,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,72578809,123213798,119726616,155429745,174072210],[3863766,3863766,3863766,3863766,3863766,3512394,3512394,3239362,3512394,3512394,2707925,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5530108,3178814,3276453,2480618,2186703]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585,86384585,86384585,86384585,86384585,104750039,104750039,116310292,104750039,104750039,136738723,103503336,189511180,189511180,189511180,189511180,103503336,103503336,103503336,103503336,70570954,123213798,120188480,155040304,174072210],[4610330,4610330,4610330,4610330,4610330,3766366,3766366,3372108,3766366,3766366,2846051,3812967,2000228,2000228,2000228,2000228,3812967,3812967,3812967,3812967,5689945,3178814,3263521,2487104,2186703]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310,121051310,121051310,121051310,121051310,106714414,106714414,121051310,106714414,106714414,143349417,103503336,194418429,194418429,194418429,194418429,103503337,103503336,103503336,103503336,75721792,123213798,119726616,156039354,174072210],[3239362,3239362,3239362,3239362,3239362,3698063,3698063,3239362,3698063,3698063,2700878,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5289922,3178814,3276453,2470466,2186703]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[102838049,102838049,102838049,102838049,102838049,106714413,106714413,121051310,106714413,106714413,143240483,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,72646471,123213798,119726616,155442869,174072210],[3841091,3841091,3841091,3841091,3841091,3698063,3698063,3239362,3698063,3698063,2703270,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5524721,3178814,3276453,2480399,2186703]⟩,
⟨48940,112189315334,10866363364,0,0,0,0,[86384585,86384585,86384585,86384585,86384585,104750039,104750039,116310292,104750039,104750039,136738723,103503336,189511180,189511180,189511180,189511180,103503336,103503336,103503336,103503336,70570954,123213798,119726616,155040304,174072210],[4610330,4610330,4610330,4610330,4610330,3766366,3766366,3372108,3766366,3766366,2846051,3812967,2000228,2000228,2000228,2000228,3812967,3812967,3812967,3812967,5689945,3178814,3276453,2487104,2186703]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,109071757,109071757,121051310,109071757,109071757,143349417,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,72681245,123213798,119726616,155449613,174072210],[3829438,3829438,3829438,3829438,3829438,3616097,3616097,3239362,3616097,3616097,2700878,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5521953,3178814,3276453,2480287,2186703]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[86384585,86384585,86384585,86384585,86384585,104750039,104750039,116310292,104750039,104750039,136738723,103503336,189511180,189511180,189511180,189511180,103503336,103503336,103503336,103503336,70570954,123213798,120334539,155040304,174072210],[4610330,4610330,4610330,4610330,4610330,3766366,3766366,3372108,3766366,3766366,2846051,3812967,2000228,2000228,2000228,2000228,3812967,3812967,3812967,3812967,5689945,3178814,3259432,2487104,2186703]⟩,
⟨63174,128646918794,19737471516,0,0,0,0,[116335981,116335981,116335981,116335981,116335981,121153441,121153441,134523979,121153441,121153441,148574332,112462211,205914582,205914582,205914582,205914582,112462211,112462211,112462211,112462211,74349163,127006467,123411944,155773121,174072210],[3371389,3371389,3371389,3371389,3371389,3236503,3236503,2894688,3236503,3236503,2594783,3498209,1813596,1813596,1813596,1813596,3498209,3498209,3498209,3498209,5389176,3072621,3173266,2474900,2186703]⟩]
private theorem success : checkAll pk1_30_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_2_0 lg mn ≤ 112072219240095492 := by decide +kernel
theorem cert : Cert pk1_30_18_2_0 ![5000000000000,1490000000000,0,0] 112072219240095492 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_2_0 112072219240095492 ≤ 114546185482897671 := by decide +kernel
end pk1_30_18_2_0_v

namespace pk1_30_22_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![228790756897,0,0,39971203],
![0,0,0,0],
![0,0,0,2898047],
![0,0,0,0],
![0,0,0,0],
![1498113639261,23685620309,9669658030,505144562],
![3494266546,80145589200,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,138579,0,0],
![0,0,0,0],
![0,0,0,0],
![1902756049677,389790128440,0,1673433619],
![4480587730519,0,73852166026,0],
![0,0,0,0],
![40248199498351,707485984865,22216279217,0],
![20479289546638,189448906922,26604827892,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029074998,115803425772,28930903054,382307348]
  | some i => match i.val with
    | 1 => ![440665677613,124599244967,18082460676,406538938]
    | 3 => ![415912314698,124599244967,18082460676,432250768]
    | 4 => ![415912314698,124599244967,18082460676,432250768]
    | 5 => ![1072235787512,102751462655,18052440235,557013941]
    | 7 => ![1234465927128,102751462655,18052440235,557013941]
    | 9 => ![1068997225972,102876099305,18052440235,557013941]
    | 10 => ![1173516848109,103162628251,18079069658,557013941]
    | 12 => ![998784815438,102751462655,19766577907,565874070]
    | 13 => ![1376946405658,102751462655,18052440235,557013941]
    | 15 => ![1109179169877,102751462655,18052440235,557013941]
    | 16 => ![1122958126432,103366460719,18052440235,557013941]
    | 17 => ![1198454566871,102829275506,18052440235,557013941]
    | 18 => ![1138330789908,103506153648,22820415863,493820346]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,75466498,75466498,69653538,75466498,75466498,118315194,89557786,187224499,187224499,187224499,187224499,89557786,89557786,89557786,89557786,67388104,123213798,119726616,148117535,167105505],[5986083,5986083,5986083,5986083,5986083,5307582,5307582,5765273,5307582,5307582,3315972,4444827,2027847,2027847,2027847,2027847,4444827,4444827,4444827,4444827,5970905,3178814,3276453,2602390,2286179]⟩,
⟨66736,124542414249,18073250605,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,73453926,73453926,67795989,73453926,73453926,117108122,88645417,187224499,187224499,187224499,187224499,88645417,88644102,88644102,88644102,67002779,123213798,119726616,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,5460443,5460443,5933882,5460443,5460443,3349769,4490910,2027847,2027847,2027847,2027847,4490910,4490976,4490976,4490976,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,124542414249,18073250605,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,73453926,73453926,67795989,73453926,73453926,117108122,88645417,187224499,187224499,187224499,187224499,88645417,88644102,88644102,88644102,67002779,123213798,119726616,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,5460443,5460443,5933882,5460443,5460443,3349769,4490910,2027847,2027847,2027847,2027847,4490910,4490976,4490976,4490976,6005881,3178814,3276453,2603635,2286179]⟩,
⟨53888,102704460117,14587121316,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,104400062,104400062,97630684,104400062,104400062,136495289,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,73191624,123213799,119726616,149243179,167105505],[3831998,3831998,3831998,3831998,3831998,3778535,3778535,4061226,3778535,3778535,2851397,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5481324,3178814,3276453,2583645,2286179]⟩,
⟨49888,102704460117,12446734469,0,0,0,0,[118645210,118645210,118645210,118645210,118645210,104400062,104400062,109804656,104400062,104400062,144406173,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,75716967,123213798,119726616,149732991,167105505],[3306732,3306732,3306732,3306732,3306732,3778535,3778535,3590614,3778535,3778535,2677671,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5290256,3178814,3276453,2575488,2286179]⟩,
⟨53272,102829040700,15494605172,0,0,0,0,[102741905,102741905,102741905,102741905,102741905,105515182,105515182,97387662,105515182,105515182,136337368,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,73141212,123213798,119726616,149233401,167105505],[3845156,3845156,3845156,3845156,3845156,3739761,3739761,4071499,3739761,3739761,2854865,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5485337,3178814,3276453,2583807,2286179]⟩,
⟨58946,103115440751,18069890469,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,108078747,108078748,105230963,108078748,108078748,141434098,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,74768209,123213799,119726616,149548971,167105505],[3486904,3486904,3486904,3486904,3486904,3650625,3650625,3749644,3650625,3650625,2742939,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5355886,3178814,3276453,2578552,2286179]⟩,
⟨51784,102704460117,12969862798,0,0,0,0,[95993731,95993731,95993731,95993731,95993731,99806624,99806624,92118817,99806624,99806624,132913570,100607916,198803656,198803656,198803656,198803656,100607916,100607916,100607916,100607916,72048254,123213798,121747506,149021412,167105505],[4130426,4130426,4130426,4130426,4130426,3969241,3969241,4315473,3969241,3969241,2930053,3935367,1887991,1887991,1887991,1887991,3935367,3935367,3935367,3935367,5572343,3178814,3219869,2587338,2286179]⟩,
⟨46746,102704460117,10389388376,0,0,0,0,[131707428,131707428,131707428,131707428,131707428,104400062,104400062,120496567,104400062,104400062,151353986,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,77934874,123213798,119726616,150163174,167105505],[2956540,2956540,2956540,2956540,2956540,3778535,3778535,3254895,3778535,3778535,2548493,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5136832,3178814,3276453,2568324,2286179]⟩,
⟨49416,102704460117,12270808535,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,104400063,104400063,100402980,104400063,104400063,138296781,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,73766703,123213799,119726616,149354720,167105505],[3701908,3701908,3701908,3701908,3701908,3778535,3778535,3944031,3778535,3778535,2811836,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5435544,3178814,3276453,2581787,2286179]⟩,
⟨48940,103319181525,12711448917,0,0,0,0,[107928138,107928138,107928138,107928138,107928138,109902430,109902430,101436972,109902430,109902430,138968689,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,73981192,123213799,119726616,149396322,167105505],[3655861,3655861,3655861,3655861,3655861,3587214,3587214,3900320,3587214,3587214,2797080,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5418469,3178814,3276453,2581094,2286179]⟩,
⟨54848,102782237963,15118408326,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,105096251,105096252,107102304,105096252,105096252,142650132,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,75156396,123213799,119726616,149624264,167105505],[3403640,3403640,3403640,3403640,3403640,3754328,3754328,3684576,3754328,3754328,2716235,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5329034,3178814,3276453,2577298,2286179]⟩,
⟨50132,103458811614,12273380846,0,0,0,0,[109405579,109405579,109405579,109405579,109405579,111152258,111152258,102590530,111152258,111152258,139718293,105758699,219428413,219428413,219428413,219428413,105758699,105758699,105758699,105758699,74220484,123964045,125347110,149442735,167105505],[3604490,3604490,3604490,3604490,3604490,3543757,3543757,3851555,3543757,3543757,2780619,3731294,1702308,1702308,1702308,1702308,3731294,3731294,3731294,3731294,5399420,3157808,3119082,2580321,2286179]⟩,
⟨72374,115750551835,28916730108,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,136413246,136413246,125905739,136413246,136413246,154868971,117226890,250671240,250671240,202924354,258215728,117226890,117226890,117226890,117226890,79056941,134074824,132510087,150380809,167105505],[2790530,2790530,2790530,2790530,2790530,2853199,2853199,3103441,2853199,2853199,2489957,3346444,1445019,1445019,1838221,1406361,3346444,3346444,3346444,3346444,5059213,2904551,2938914,2564699,2286179]⟩]
private theorem success : checkAll pk1_30_22_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_22_16_0 lg mn ≤ 116536631782024543 := by decide +kernel
theorem cert : Cert pk1_30_22_16_0 ![5000000000000,1490000000000,0,0] 116536631782024543 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_22_16_0 116536631782024543 ≤ 119139832076075704 := by decide +kernel
end pk1_30_22_16_0_v

namespace pk1_30_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710268,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,36366909],
![307271521384,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722485820255,75431604020,9725062314,483155377],
![2156015514,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2220179208898,262472494449,0,1789202260],
![4094530840596,138244361275,67900215982,0],
![0,0,0,61671579],
![42889165728390,698224043822,34380532230,0],
![21290362941307,203891182700,27099391094,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2003451533755,139536230504,30495740892,328956004]
  | some i => match i.val with
    | 1 => ![440665989388,127657341345,17590224746,406539913]
    | 3 => ![440665989388,127657341345,17590224746,406539913]
    | 4 => ![440665989388,127657341345,17590224746,406539913]
    | 5 => ![1398256372085,112407669193,17560204280,603964203]
    | 7 => ![1450195904057,112407669193,17560204280,603964203]
    | 9 => ![1372369408348,112410473137,17560204280,603964203]
    | 10 => ![1530204735826,112879918953,17560204280,603964203]
    | 12 => ![1321130192901,112894924772,20949169144,525515192]
    | 13 => ![1822182686627,112407669193,17560204280,603964203]
    | 15 => ![1461830944797,112407669193,17560204280,603964203]
    | 16 => ![1614898187601,114350219094,19152153715,548635298]
    | 17 => ![1578272103453,112407669193,17560204280,603964203]
    | 18 => ![1629665787005,115904593642,23906524897,409244788]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126722536272,17581236107,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,80772198,80772198,89686247,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463910,112196064,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4944131,4944131,4438339,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,126722536272,17581236107,135946601,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,80772198,80772198,89686247,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463910,112196064,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4944131,4944131,4438339,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,126722536272,17581236107,135946601,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,80772198,80772198,89686247,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463910,112196064,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4944131,4944131,4438339,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,112356322830,12446006636,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,113402623,113402623,127985008,113402623,113402623,118397947,98102844,164092029,164092029,164092029,164092029,98102844,98102845,98102845,98102845,72355659,115463910,112196064,155889152,174072210],[3520882,3520882,3520882,3520882,3520882,3465511,3465511,3045223,3465511,3465511,3313655,4041266,2336363,2336363,2336363,2336363,4041266,4041266,4041266,4041266,5547872,3395806,3507463,2472967,2186703]⟩,
⟨49888,112356322830,10355676386,0,0,0,0,[115963447,115963447,115963447,115963447,115963447,113402623,113402623,128116082,113402623,113402623,120930686,98102844,167602244,167602244,167602244,167602244,98102844,98102844,98102844,98102844,73164170,115463911,112196064,156045970,174072210],[3381820,3381820,3381820,3381820,3381820,3465511,3465511,3041553,3465511,3465511,3242740,4041266,2277906,2277906,2277906,2277906,4041266,4041266,4041266,4041266,5483509,3395806,3507463,2470356,2186703]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109740122,109740122,109740122,109740122,109740122,113514862,113514862,126042404,113514862,113514862,117135605,98102844,162342504,162342504,162342504,162342504,98102844,98102844,98102844,98102844,71952690,115463910,112196064,155810993,174072210],[3592858,3592858,3592858,3592858,3592858,3461608,3461608,3099615,3461608,3461608,3349000,4041266,2365498,2365498,2365498,2365498,4041266,4041266,4041266,4041266,5579951,3395806,3507463,2474269,2186703]⟩,
⟨58946,112828360149,15920337446,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,118593940,118593940,128116082,118593941,118593941,124832175,98102844,173009460,173009460,173009460,173009460,98102844,98102844,98102844,98102844,74409618,115463910,112196064,156287536,174072210],[3202684,3202684,3202684,3202684,3202684,3308167,3308167,3041553,3308167,3308167,3133500,4041266,2199539,2199539,2199539,2199539,4041266,4041266,4041266,4041266,5384364,3395806,3507463,2466333,2186703]⟩,
⟨51784,112843359218,10707658423,0,0,0,0,[105642827,105642827,105642827,105642827,105642827,110051970,110051970,122197345,110051970,110051970,114637011,104959329,158879611,158879611,158879611,158879611,104959329,104959329,104959329,104959329,71155079,115948296,116191079,155656289,174072210],[3735323,3735323,3735323,3735323,3735323,3582015,3582015,3207274,3582015,3582015,3422590,3759089,2423167,2423167,2423167,2423167,3759089,3759089,3759089,3759089,5643445,3382244,3375446,2476845,2186703]⟩,
⟨46746,112356322830,8308541003,0,0,0,0,[128116082,128116082,128116082,128116082,128116082,113402623,113402623,128116082,113402623,113402623,139069987,98102844,184274262,184274262,184274262,184274262,98102844,98102844,98102844,98102844,78954667,115463910,112196064,157169088,174072210],[3041553,3041553,3041553,3041553,3041553,3465511,3465511,3041553,3465511,3465511,2794856,4041266,2063480,2063480,2063480,2063480,4041266,4041266,4041266,4041266,5066288,3395806,3507463,2451652,2186703]⟩,
⟨49416,112356322830,10191805990,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,113402623,113402623,128116082,113402623,113402623,121498049,98102845,168388574,168388574,168388574,168388574,98102845,98102845,98102845,98102845,73345286,115463910,112196064,156081099,174072210],[3355769,3355769,3355769,3355769,3355769,3465511,3465511,3041553,3465511,3465511,3226854,4041266,2264811,2264811,2264811,2264811,4041266,4041266,4041266,4041266,5469091,3395806,3507463,2469771,2186703]⟩,
⟨48940,114297998879,10427733956,0,0,0,0,[129133696,129133696,129133696,129133696,129133696,129345521,129345521,139730928,129345521,129345521,128962109,103826708,178733286,178733286,178733286,178733286,103826708,103826708,103826708,103826708,75727992,117395020,114072519,156543246,174072210],[3013060,3013060,3013060,3013060,3013060,3008408,3008408,2780341,3008408,3008408,3017865,3799297,2130405,2130405,2130405,2130405,3799297,3799297,3799297,3799297,5289493,3341736,3442218,2462075,2186703]⟩,
⟨54848,112356322830,12985510654,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,113402622,113402622,128116082,113402622,113402622,127176096,98102844,176257986,176257986,176257986,176257986,98102844,98102844,98102844,98102844,75157854,115463910,112196064,156432663,174072210],[3095064,3095064,3095064,3095064,3095064,3465511,3465511,3041553,3465511,3465511,3067872,4041266,2160302,2160302,2160302,2160302,4041266,4041266,4041266,4041266,5328933,3395806,3507463,2463916,2186703]⟩,
⟨50132,115851674194,9570393289,0,0,0,0,[130314557,130314557,130314557,130314557,130314557,130903669,130903669,145350245,130903669,130903669,129682217,117426958,179731310,179731310,179731310,179731310,117426958,117426958,117426958,117426958,75957867,118940240,119676958,156587832,174072210],[2987128,2987128,2987128,2987128,2987128,2974191,2974191,2656939,2974191,2974191,3001015,3340842,2118351,2118351,2118351,2118351,3340842,3340842,3340842,3340842,5273592,3298471,3277844,2461332,2186703]⟩,
⟨80774,139472680413,30480817807,0,0,0,0,[160203981,160203981,160203981,160203981,160203981,156165184,156165184,170456466,156165184,156165184,147909254,135422721,204992825,204992825,202924354,204992825,135422721,135422721,135422721,135422721,81776372,131110393,127399722,157716382,174072210],[2401111,2401111,2401111,2401111,2401111,2468371,2468371,2230374,2468371,2468371,2605859,2874951,1821187,1821187,1838221,1821187,2874951,2874951,2874951,2874951,4884407,2969651,3061611,2442538,2186703]⟩]
private theorem success : checkAll pk1_30_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_24_0_0 lg mn ≤ 126844300463649459 := by decide +kernel
theorem cert : Cert pk1_30_24_0_0 ![5000000000000,1490000000000,0,0] 126844300463649459 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_24_0_0 126844300463649459 ≤ 129527063777624697 := by decide +kernel
end pk1_30_24_0_0_v

namespace pk1_30_26_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![544056092247,0,0,45545029],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![698929951986,75456657641,330092629,0],
![1913358383,0,9767433161,479407738],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2220179208897,260797050790,67900215982,549056436],
![4094530840596,139919804933,0,1179958121],
![42889165728390,0,0,121859285],
![0,699088405389,33805644411,0],
![21290605598438,203026821133,27674278913,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029059014,130216492481,26174453986,382307456]
  | some i => match i.val with
    | 1 => ![440665661628,128430738193,17217761270,406538938]
    | 3 => ![415912303650,129307731382,17217761270,432250768]
    | 4 => ![415912303650,129307731382,17217761270,432250768]
    | 5 => ![1119084621267,112382615572,17187740804,598533720]
    | 7 => ![1263679206804,112382615572,17187740804,598533720]
    | 9 => ![1135584790915,112410473137,17187740804,598533720]
    | 10 => ![1173516832125,112565159854,17187740804,598533720]
    | 12 => ![1045540637406,112382615572,18536114513,598530733]
    | 13 => ![1377980092943,112382615572,17187740804,598533720]
    | 15 => ![1109179153893,112382615572,17187740804,598533720]
    | 16 => ![1163984968496,112484552643,17187740804,598533720]
    | 17 => ![1198454550886,112400007538,17187740804,598533720]
    | 18 => ![1068084778841,112616318460,18904761788,538846679]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,84037095,84037095,93311459,84037095,84037095,94717737,86721645,131272764,131272764,131272764,131272764,86721645,86721645,86721645,86721645,64796372,115463910,112196064,154422962,174072210],[5986083,5986083,5986083,5986083,5986083,4749949,4749949,4255234,4749949,4749949,4184366,4590283,2966086,2966086,2966086,2966086,4590283,4590283,4590283,4590283,6215241,3395806,3507463,2497384,2186703]⟩,
⟨66736,128372183885,17208940183,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463910,112196064,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,128372183885,17208940183,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463910,112196064,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850,107555850,107555850,107555850,107555850,112399742,112399742,124804219,112399742,112399742,115182346,98102844,159635411,159635411,159635411,159635411,98102845,98102845,98102845,98102845,71329163,115463910,112196064,155690054,174072210],[3668806,3668806,3668806,3668806,3668806,3500381,3500381,3134283,3500381,3500381,3403690,4041266,2410580,2410580,2410580,2410580,4041266,4041266,4041266,4041266,5629587,3395806,3507463,2476283,2186703]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922,121452922,121452922,121452922,121452922,112399742,112399742,125398593,112399742,112399742,122233256,98102844,169407524,169407524,169407524,169407524,98102845,98102845,98102845,98102845,73579981,115463911,112196064,156126620,174072210],[3228118,3228118,3228118,3228118,3228118,3500381,3500381,3117641,3500381,3500381,3206269,4041266,2247842,2247842,2247842,2247842,4041266,4041266,4041266,4041266,5450408,3395806,3507463,2469013,2186703]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679,109141679,109141679,109141679,109141679,113514862,113514862,125398593,113514862,113514862,115986943,98102844,160750531,160750531,160750531,160750531,98102844,98102844,98102844,98102844,71586010,115463910,112196064,155739872,174072210],[3613666,3613666,3613666,3613666,3613666,3461608,3461608,3117641,3461608,3461608,3381162,4041266,2392010,2392010,2392010,2392010,4041266,4041266,4041266,4041266,5609141,3395806,3507463,2475453,2186703]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,116078427,116078427,125398593,116078427,116078427,117836642,98102844,163314096,163314096,163314096,163314096,98102844,98102844,98102844,98102844,72176477,115463910,112196064,155854398,174072210],[3486904,3486904,3486904,3486904,3486904,3378600,3378600,3117641,3378600,3378600,3329371,4041266,2349318,2349318,2349318,2349318,4041266,4041266,4041266,4041266,5562136,3395806,3507463,2473546,2186703]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462,100487462,100487462,100487462,100487462,107429408,107429408,119285357,107429408,107429408,111596082,98102844,154665077,154665077,154665077,154665077,98102845,98102845,98102845,98102845,70184342,115463910,113785804,155468006,174072210],[3940459,3940459,3940459,3940459,3940459,3673203,3673203,3288808,3673203,3673203,3528325,4041266,2493352,2493352,2493352,2493352,4041266,4041266,4041266,4041266,5720722,3395806,3452187,2479981,2186703]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593,125398593,125398593,125398593,125398593,112399742,112399742,125398593,112399742,112399742,127806945,98102844,177132302,177132302,177132302,177132302,98102844,98102844,98102844,98102844,75359236,115463910,112196064,156471722,174072210],[3117641,3117641,3117641,3117641,3117641,3500381,3500381,3117641,3500381,3500381,3050208,4041266,2149742,2149742,2149742,2149742,4041266,4041266,4041266,4041266,5315002,3395806,3507463,2463266,2186703]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,111730305,111730305,124060902,111730305,111730305,114699324,98102844,158965974,158965974,158965974,158965974,98102845,98102845,98102845,98102845,71174971,115463910,112196064,155660147,174072210],[3701908,3701908,3701908,3701908,3701908,3523658,3523658,3155096,3523658,3523658,3420424,4041266,2421728,2421728,2421728,2421728,4041266,4041266,4041266,4041266,5641862,3395806,3507463,2476781,2186703]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235,111871235,111871235,111871235,111871235,115434225,115434225,125398593,115434225,115434225,117371828,98102845,162669894,162669894,162669894,162669894,98102845,98102845,98102845,98102845,72028098,115463911,112196064,155825619,174072210],[3518758,3518758,3518758,3518758,3518758,3396638,3396638,3117641,3396638,3396638,3342386,4041266,2360046,2360046,2360046,2360046,4041266,4041266,4041266,4041266,5573948,3395806,3507463,2474025,2186703]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095932,125398593,113095932,113095932,119052676,98102845,164999442,164999442,164999442,164999442,98102845,98102845,98102845,98102845,72564664,115463911,112196064,155929691,174072210],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3117641,3476175,3476175,3295323,4041266,2321251,2321251,2321251,2321251,4041266,4041266,4041266,4041266,5531234,3395806,3507463,2472292,2186703]⟩,
⟨50132,112564878237,10287271130,0,0,0,0,[102654210,102654210,102654210,102654210,102654210,108953018,108953018,120977112,108953018,108953018,112695418,103181646,156188687,156188687,156188687,156188687,103181646,103181646,103181646,103181646,70535276,115696237,114220334,155536073,174072210],[3848863,3848863,3848863,3848863,3848863,3620226,3620226,3241440,3620226,3620226,3490101,3826566,2467979,2467979,2467979,2467979,3826566,3826566,3826566,3826566,5692785,3389301,3437078,2478847,2186703]⟩,
⟨72374,130157134855,26161521023,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,134698307,134698307,149563661,134698307,134698307,131271514,120189544,181933976,181933976,181933976,181933976,120189544,120189544,120189544,120189544,76465209,126324936,122749702,156686236,174072210],[2790530,2790530,2790530,2790530,2790530,2890859,2890859,2578307,2890859,2890859,2966113,3263491,2091747,2091747,2091747,2091747,3263491,3263491,3263491,3263491,5238496,3091704,3191808,2459693,2186703]⟩]
private theorem success : checkAll pk1_30_26_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_0_0 lg mn ≤ 118255946197607131 := by decide +kernel
theorem cert : Cert pk1_30_26_0_0 ![5000000000000,1490000000000,0,0] 118255946197607131 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_0_0 118255946197607131 ≤ 120840676844020482 := by decide +kernel
end pk1_30_26_0_0_v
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

namespace pk1_30_26_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54895689157,0,0,520961333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![849920281185,0,0,17122283],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![22611502661,33010577269,0,544374038],
![0,19175325367,8944865183,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,306167341770,62641783633,2013920367],
![3492077870854,111789154213,0,0],
![43752279099431,0,0,0],
![0,706434519851,40424879039,0],
![21292518956820,201853850453,28061983034,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942746293282,116513185161,22096962026,461885777]
  | some i => match i.val with
    | 1 => ![440665661628,131070937896,16621915479,406538938]
    | 3 => ![415912303650,131070937896,16621915479,431587658]
    | 4 => ![415912303650,131070937896,16621915479,431587658]
    | 5 => ![757384709965,112287349832,16591895011,642470739]
    | 7 => ![981363467109,112240586535,16591895011,642470739]
    | 9 => ![778207488189,112323501911,16591895011,642470739]
    | 10 => ![829016935074,112373984679,16591895011,642470739]
    | 12 => ![700030573364,112240586535,16983731477,642468243]
    | 13 => ![1018360505330,112240586535,16591895011,642470739]
    | 15 => ![823398636914,112240586535,16591895011,642470739]
    | 16 => ![682246968866,113489817078,16591895011,649502925]
    | 17 => ![835597395360,112299476935,16591895011,642470739]
    | 18 => ![687028058959,112240586535,17078390159,644695762]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2863447,100334165,3946940,[61152837,61152837,61152837,61152837,61152837,90931436,90931436,100966662,90931436,90931436,66712717,80791520,92459585,92459585,92459585,92459585,80791520,80791520,80791520,80791520,60738826,103705392,103936882,154422962,174072210],[6596965,6596965,6596965,6596965,6596965,4375446,4375446,3920202,4375446,4375446,6032210,4942982,4298261,4298261,4298261,4298261,4942982,4942982,4942982,4942982,6644697,3804426,3794640,2497384,2186703]⟩,
⟨66736,131011195900,16613362431,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,89258511,89258511,99109113,89258511,89258511,65505645,79329712,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,103358206,103936882,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,4459943,4459943,3998727,4459943,4459943,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,131011195900,16613362431,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,89258511,89258511,99109113,89258511,89258511,65505645,79329713,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,103358206,103936882,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,4459943,4459943,3998727,4459943,4459943,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3794640,2498629,2186703]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,108586317,108586318,120614223,108586318,108586318,79480085,91816082,110154346,110154346,110154346,110154346,91816082,91816082,91816082,91816082,64814475,104026232,103936882,155213470,174072210],[4247622,4247622,4247622,4247622,4247622,3632976,3632976,3251601,3632976,3632976,5029942,4330763,3578455,3578455,3578455,3578455,4330763,4330763,4330763,4330763,6213383,3791533,3794640,2484220,2186703]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310,121051310,121051310,121051310,121051310,106714413,106714413,121051310,106714413,106714413,90402036,91816082,125291476,125291476,125291476,125291476,91816082,91816082,91816082,91816082,68301022,103936882,103936882,155889716,174072210],[3239362,3239362,3239362,3239362,3239362,3698063,3698063,3239362,3698063,3698063,4402185,4330763,3120640,3120640,3120640,3120640,4330763,4330763,4330763,4330763,5888040,3794640,3794640,2472958,2186703]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722,96031722,96031722,96031722,96031722,110033461,110033461,121051310,110033461,110033461,80495474,91816082,111561611,111561611,111561611,111561611,91816082,91816082,91816082,91816082,65138611,104095307,103936882,155276339,174072210],[4128820,4128820,4128820,4128820,4128820,3582658,3582658,3239362,3582658,3582658,4960590,4330763,3529524,3529524,3529524,3529524,4330763,4330763,4330763,4330763,6180105,3789131,3794640,2483173,2186703]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,112054253,112054253,121051310,112054253,112054253,82973108,91816082,114995454,114995454,114995454,114995454,91816082,91816082,91816082,91816082,65929531,104191764,103936882,155429745,174072210],[3863766,3863766,3863766,3863766,3863766,3512394,3512394,3239362,3512394,3512394,4813230,4330763,3410127,3410127,3410127,3410127,4330763,4330763,4330763,4330763,6103299,3785777,3794640,2480618,2186703]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585,86384585,86384585,86384585,86384585,104750039,104750039,116310292,104750039,104750039,76683307,91816082,106278189,106278189,106278189,106278189,91816082,91816082,91816082,91816082,63921676,103936882,104398746,155040304,174072210],[4610330,4610330,4610330,4610330,4610330,3766366,3766366,3372108,3766366,3766366,5223409,4330763,3713231,3713231,3713231,3713231,4330763,4330763,4330763,4330763,6305041,3794640,3778580,2487104,2186703]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310,121051310,121051310,121051310,121051310,106714413,106714413,121051310,106714413,106714413,92206133,91816082,127791839,127791839,127791839,127791839,91816083,91816082,91816082,91816082,68876932,103936882,103936882,156001419,174072210],[3239362,3239362,3239362,3239362,3239362,3698063,3698063,3239362,3698063,3698063,4311062,4330763,3050631,3050631,3050631,3050631,4330763,4330763,4330763,4330763,5835765,3794640,3794640,2471098,2186703]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[101608375,101608375,101608375,101608375,101608375,106714413,106714413,121051310,106714413,106714413,82699147,91816082,114615762,114615762,114615762,114615762,91816082,91816082,91816083,91816083,65842076,103936882,103936882,155412782,174072210],[3893074,3893074,3893074,3893074,3893074,3698063,3698063,3239362,3698063,3698063,4829524,4330763,3423329,3423329,3423329,3423329,4330763,4330763,4330763,4330763,6111237,3794640,3794640,2480901,2186703]⟩,
⟨48940,113437983913,10606626543,0,0,0,0,[84190090,84190090,84190090,84190090,84190090,103548187,103548187,114975802,103548187,103548187,75816129,91816082,105076336,105076336,105076336,105076336,91816083,91816083,91816083,91816083,63644853,106323776,103936882,154986611,174072210],[4740849,4740849,4740849,4740849,4740849,3811071,3811071,3410810,3811071,3811071,5283397,4330763,3755020,3755020,3755020,3755020,4330763,4330763,4330763,4330763,6333461,3711646,3794640,2487998,2186703]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,109071757,109071757,121051310,109071757,109071757,83294000,91816082,115440190,115440190,115440190,115440190,91816082,91816082,91816082,91816082,66031967,104049403,103936882,155449613,174072210],[3829438,3829438,3829438,3829438,3829438,3616097,3616097,3239362,3616097,3616097,4794145,4330763,3396471,3396471,3396471,3396471,4330763,4330763,4330763,4330763,6094001,3790727,3794640,2480287,2186703]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[84780052,84780052,84780052,84780052,84780052,103871289,103871289,115334562,103871289,103871289,76049259,91816082,105399439,105399439,105399439,105399439,91816083,91816083,91816083,91816083,63719273,103936882,104510321,155001046,174072210],[4705761,4705761,4705761,4705761,4705761,3797412,3797412,3399428,3797412,3797412,5267270,4330763,3743786,3743786,3743786,3743786,4330763,4330763,4330763,4330763,6325821,3794640,3774701,2487757,2186703]⟩,
⟨63174,116459991940,22085913915,0,0,0,0,[116335981,116335981,116335981,116335981,116335981,121153441,121153441,134523979,121153441,121153441,88518916,107199618,122681591,122681591,122681591,122681591,107199618,107199618,107199618,107199618,67699885,109977436,110391600,155773121,174072210],[3371389,3371389,3371389,3371389,3371389,3236503,3236503,2894688,3236503,3236503,4497299,3681193,3193715,3193715,3193715,3193715,3681193,3681193,3681193,3681193,5942605,3584606,3570206,2474900,2186703]⟩]
private theorem success : checkAll pk1_30_26_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_10_0 lg mn ≤ 107862028118541785 := by decide +kernel
theorem cert : Cert pk1_30_26_10_0 ![5000000000000,1490000000000,0,0] 107862028118541785 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_10_0 107862028118541785 ≤ 110336812082626213 := by decide +kernel
end pk1_30_26_10_0_v

namespace pk1_30_26_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![544056092247,0,0,45545029],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![698929951986,14649115878,10097525790,479407738],
![1913342400,60807541765,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2220179208897,400716855722,0,1850873837],
![4094530840597,0,67900215982,0],
![0,0,0,0],
![40800751580979,714927184789,28607634209,0],
![20480870470784,189824517244,26602254590,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029074997,123307986825,27495681755,382307369]
  | some i => match i.val with
    | 1 => ![440665677612,128430738193,17217761270,406538938]
    | 3 => ![415912314697,128430738193,17217761270,432250768]
    | 4 => ![415912314697,128430738193,17217761270,432250768]
    | 5 => ![1119084637250,112382615572,17187740829,598533721]
    | 7 => ![1263679222788,112382615572,17187740829,598533721]
    | 9 => ![1135584806897,112410473137,17187740829,598533721]
    | 10 => ![1173516848108,112565159854,17187740829,598533721]
    | 12 => ![1045540648452,112382615572,18536098372,598530733]
    | 13 => ![1377980108926,112382615572,17187740829,598533721]
    | 15 => ![1109179169876,112382615572,17187740829,598533721]
    | 16 => ![1163984984479,112484552643,17187740829,598533721]
    | 17 => ![1198454566870,112400007538,17187740829,598533721]
    | 18 => ![1068084789888,112616318460,23018342925,538843693]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,84037095,84037095,93311459,84037095,84037095,94717737,86721645,131272764,131272764,131272764,131272764,86721645,86721645,86721645,86721645,64796372,115463910,112196064,148117535,167105505],[5986083,5986083,5986083,5986083,5986083,4749949,4749949,4255234,4749949,4749949,4184366,4590283,2966086,2966086,2966086,2966086,4590283,4590283,4590283,4590283,6215241,3395806,3507463,2602390,2286179]⟩,
⟨66736,128372183885,17208940183,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463910,112196064,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2603635,2286179]⟩,
⟨66736,128372183885,17208940183,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463911,112196064,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2603635,2286179]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850,107555850,107555850,107555850,107555850,112399742,112399742,124804219,112399742,112399742,115182346,98102844,159635411,159635411,159635411,159635411,98102845,98102845,98102845,98102845,71329163,115463910,112196064,149384627,167105505],[3668806,3668806,3668806,3668806,3668806,3500381,3500381,3134283,3500381,3500381,3403690,4041266,2410580,2410580,2410580,2410580,4041266,4041266,4041266,4041266,5629587,3395806,3507463,2581289,2286179]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922,121452922,121452922,121452922,121452922,112399742,112399742,125398593,112399742,112399742,122233256,98102844,169407524,169407524,169407524,169407524,98102844,98102844,98102844,98102844,73579981,115463910,112196064,149821193,167105505],[3228118,3228118,3228118,3228118,3228118,3500381,3500381,3117641,3500381,3500381,3206269,4041266,2247842,2247842,2247842,2247842,4041266,4041266,4041266,4041266,5450408,3395806,3507463,2574019,2286179]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679,109141679,109141679,109141679,109141679,113514862,113514862,125398593,113514862,113514862,115986943,98102844,160750531,160750531,160750531,160750531,98102844,98102844,98102844,98102844,71586010,115463910,112196064,149434445,167105505],[3613666,3613666,3613666,3613666,3613666,3461608,3461608,3117641,3461608,3461608,3381162,4041266,2392010,2392010,2392010,2392010,4041266,4041266,4041266,4041266,5609141,3395806,3507463,2580459,2286179]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,116078427,116078427,125398593,116078427,116078427,117836642,98102844,163314096,163314096,163314096,163314096,98102844,98102844,98102844,98102844,72176477,115463910,112196064,149548971,167105505],[3486904,3486904,3486904,3486904,3486904,3378600,3378600,3117641,3378600,3378600,3329371,4041266,2349318,2349318,2349318,2349318,4041266,4041266,4041266,4041266,5562136,3395806,3507463,2578552,2286179]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462,100487462,100487462,100487462,100487462,107429408,107429408,119285357,107429408,107429408,111596082,98102844,154665077,154665077,154665077,154665077,98102845,98102845,98102845,98102845,70184342,115463910,113785804,149162579,167105505],[3940459,3940459,3940459,3940459,3940459,3673203,3673203,3288808,3673203,3673203,3528325,4041266,2493352,2493352,2493352,2493352,4041266,4041266,4041266,4041266,5720722,3395806,3452187,2584987,2286179]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593,125398593,125398593,125398593,125398593,112399742,112399742,125398593,112399742,112399742,127806945,98102845,177132302,177132302,177132302,177132302,98102845,98102845,98102844,98102844,75359236,115463910,112196064,150166295,167105505],[3117641,3117641,3117641,3117641,3117641,3500381,3500381,3117641,3500381,3500381,3050208,4041266,2149742,2149742,2149742,2149742,4041266,4041266,4041266,4041266,5315002,3395806,3507463,2568272,2286179]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,111730305,111730305,124060902,111730305,111730305,114699324,98102844,158965974,158965974,158965974,158965974,98102844,98102844,98102844,98102844,71174971,115463910,112196064,149354720,167105505],[3701908,3701908,3701908,3701908,3701908,3523658,3523658,3155096,3523658,3523658,3420424,4041266,2421728,2421728,2421728,2421728,4041266,4041266,4041266,4041266,5641862,3395806,3507463,2581787,2286179]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235,111871235,111871235,111871235,111871235,115434225,115434225,125398593,115434225,115434225,117371828,98102845,162669894,162669894,162669894,162669894,98102845,98102845,98102845,98102845,72028098,115463910,112196064,149520192,167105505],[3518758,3518758,3518758,3518758,3518758,3396638,3396638,3117641,3396638,3396638,3342386,4041266,2360046,2360046,2360046,2360046,4041266,4041266,4041266,4041266,5573948,3395806,3507463,2579031,2286179]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095932,125398593,113095932,113095932,119052676,98102844,164999442,164999442,164999442,164999442,98102844,98102844,98102844,98102844,72564664,115463910,112196064,149624264,167105505],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3117641,3476175,3476175,3295323,4041266,2321251,2321251,2321251,2321251,4041266,4041266,4041266,4041266,5531234,3395806,3507463,2577298,2286179]⟩,
⟨50132,112564878237,10287271130,0,0,0,0,[102654210,102654210,102654210,102654210,102654210,108953018,108953018,120977112,108953018,108953018,112695418,103181646,156188687,156188687,156188687,156188687,103181646,103181646,103181646,103181646,70535276,115696237,119069092,149230646,167105505],[3848863,3848863,3848863,3848863,3848863,3620226,3620226,3241440,3620226,3620226,3490101,3826566,2467979,2467979,2467979,2467979,3826566,3826566,3826566,3826566,5692785,3389301,3294863,2583853,2286179]⟩,
⟨72374,123251736976,27482154441,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,134698307,134698307,149563661,134698307,134698307,131271514,120189544,181933976,181933976,181933976,181933976,120189544,120189544,120189544,120189544,76465209,126324936,124307053,150380809,167105505],[2790530,2790530,2790530,2790530,2790530,2890859,2890859,2578307,2890859,2890859,2966113,3263491,2091747,2091747,2091747,2091747,3263491,3263491,3263491,3263491,5238496,3091704,3148203,2564699,2286179]⟩]
private theorem success : checkAll pk1_30_26_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_16_0 lg mn ≤ 116102180756520654 := by decide +kernel
theorem cert : Cert pk1_30_26_16_0 ![5000000000000,1490000000000,0,0] 116102180756520654 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_16_0 116102180756520654 ≤ 118709626115965526 := by decide +kernel
end pk1_30_26_16_0_v

namespace pk1_30_26_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![544056092247,0,0,45545029],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![124624687343,52043873599,0,95901856],
![0,0,8349019391,410095458],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,308949570509,59669132986,1943005647],
![3492077870855,109013494125,0,0],
![41663864952020,0,0,196524127],
![0,908281801652,61435337955,0],
![20482783813183,2636475513,3754140239,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029074997,125002117935,27171685049,382306856]
  | some i => match i.val with
    | 1 => ![440665677612,128430738193,17217761270,406538938]
    | 3 => ![415912314697,128430738193,17217761270,432250768]
    | 4 => ![415912314697,128430738193,17217761270,432250768]
    | 5 => ![1119084637250,112382615572,17187740829,652425002]
    | 7 => ![1263679222788,112382615572,17187740829,652425002]
    | 9 => ![1135584806897,112410473137,17187740829,652425002]
    | 10 => ![1173516848108,112565159854,17187740829,652425002]
    | 12 => ![1045540648452,112382615572,18536098148,652422221]
    | 13 => ![1377980108926,112382615572,17187740829,652425002]
    | 15 => ![1109179169876,112382615572,17187740829,652425002]
    | 16 => ![1163984984479,112484552643,17187740829,652425002]
    | 17 => ![1198454566870,112400007538,17187740829,652425002]
    | 18 => ![1063925318758,112778964223,23064106103,611954740]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,84037095,84037095,93311459,84037095,84037095,66712717,80791520,92459585,92459585,92459585,92459585,80791520,80791520,80791520,80791520,60738826,103358207,100432974,148117535,167105505],[5986083,5986083,5986083,5986083,5986083,4749949,4749949,4255234,4749949,4749949,6032210,4942982,4298261,4298261,4298261,4298261,4942982,4942982,4942982,4942982,6644697,3819102,3942763,2602390,2286179]⟩,
⟨66736,128372183885,17208940183,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,103358207,100432974,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,128372183885,17208940183,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,103358206,100432974,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850,107555850,107555850,107555850,107555850,112399742,112399742,124804219,112399742,112399742,87177326,91816082,120822232,120822232,120822232,120822232,91816082,91816082,91816082,91816082,67271617,103358206,100432974,149384627,167105505],[3668806,3668806,3668806,3668806,3668806,3500381,3500381,3134283,3500381,3500381,4565061,4330763,3245776,3245776,3245776,3245776,4330763,4330763,4330763,4330763,5981479,3819102,3942763,2581289,2286179]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922,121452922,121452922,121452922,121452922,112399742,112399742,125398593,112399742,112399742,94228235,91816082,130594345,130594345,130594345,130594345,91816083,91816083,91816083,91816083,69522435,103358207,100432974,149821193,167105505],[3228118,3228118,3228118,3228118,3228118,3500381,3500381,3117641,3500381,3500381,4208928,4330763,2980984,2980984,2980984,2980984,4330763,4330763,4330763,4330763,5777174,3819102,3942763,2574019,2286179]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679,109141679,109141679,109141679,109141679,113514862,113514862,125398593,113514862,113514862,87981922,91816082,121937352,121937352,121937352,121937352,91816082,91816082,91816082,91816082,67528464,103358207,100432974,149434445,167105505],[3613666,3613666,3613666,3613666,3613666,3461608,3461608,3117641,3461608,3461608,4524422,4330763,3214554,3214554,3214554,3214554,4330763,4330763,4330763,4330763,5958165,3819102,3942763,2580459,2286179]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,116078427,116078427,125398593,116078427,116078427,89831621,91816082,124500917,124500917,124500917,124500917,91816082,91816082,91816082,91816082,68118931,103358207,100432974,149548971,167105505],[3486904,3486904,3486904,3486904,3486904,3378600,3378600,3117641,3378600,3378600,4430996,4330763,3142775,3142775,3142775,3142775,4330763,4330763,4330763,4330763,5904569,3819102,3942763,2578552,2286179]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462,100487462,100487462,100487462,100487462,107429408,107429408,119285357,107429408,107429408,83591062,91816082,115851898,115851898,115851898,115851898,91816083,91816083,91816083,91816083,66126796,103949432,102022714,149162579,167105505],[3940459,3940459,3940459,3940459,3940459,3673203,3673203,3288808,3673203,3673203,4776477,4330763,3384943,3384943,3384943,3384943,4330763,4330763,4330763,4330763,6085394,3794203,3875558,2584987,2286179]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593,125398593,125398593,125398593,125398593,112399743,112399743,125398593,112399743,112399743,99801924,91816083,138319123,138319123,138319123,138319123,91816083,91816083,91816083,91816083,71301690,103358207,100432974,150166295,167105505],[3117641,3117641,3117641,3117641,3117641,3500381,3500381,3117641,3500381,3500381,3969439,4330763,2811345,2811345,2811345,2811345,4330763,4330763,4330763,4330763,5631774,3819102,3942763,2568272,2286179]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,111730305,111730305,124060902,111730305,111730305,86694304,91816083,120152795,120152795,120152795,120152795,91816083,91816083,91816083,91816083,67117425,103358207,100432974,149354720,167105505],[3701908,3701908,3701908,3701908,3701908,3523658,3523658,3155096,3523658,3523658,4591909,4330763,3264520,3264520,3264520,3264520,4330763,4330763,4330763,4330763,5995475,3819102,3942763,2581787,2286179]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235,111871235,111871235,111871235,111871235,115434225,115434225,125398593,115434225,115434225,89366808,91816083,123856715,123856715,123856715,123856715,91816083,91816083,91816083,91816083,67970552,103358207,100432974,149520192,167105505],[3518758,3518758,3518758,3518758,3518758,3396638,3396638,3117641,3396638,3396638,4454473,4330763,3160813,3160813,3160813,3160813,4330763,4330763,4330763,4330763,5918037,3819102,3942763,2579031,2286179]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095932,125398593,113095932,113095932,91047655,91816082,126186263,126186263,126186263,126186263,91816082,91816082,91816082,91816082,68507118,103358207,100432974,149624264,167105505],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3117641,3476175,3476175,4369576,4330763,3095587,3095587,3095587,3095587,4330763,4330763,4330763,4330763,5869333,3819102,3942763,2577298,2286179]⟩,
⟨50132,112727450834,10251812680,0,0,0,0,[102254436,102254436,102254436,102254436,102254436,108671906,108671906,120664976,108671906,108671906,84487565,94698049,117094395,117094395,117094395,117094395,94698049,94698049,94698049,94698049,66412982,104706732,107359944,149218087,167105505],[3865763,3865763,3865763,3865763,3865763,3630000,3630000,3250180,3630000,3630000,4723157,4185199,3350154,3350154,3350154,3350154,4185199,4185199,4185199,4185199,6059417,3767872,3675618,2584062,2286179]⟩,
⟨72374,124945105985,27158303485,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,134698307,134698307,149563661,134698307,134698307,103266494,125059470,143120797,143120797,143120797,143120797,125059470,125059470,125059470,125059470,72407663,114219232,112162064,150380809,167105505],[2790530,2790530,2790530,2790530,2790530,2890859,2890859,2578307,2890859,2890859,3822979,3127136,2705899,2705899,2705899,2705899,3127136,3127136,3127136,3127136,5543732,3437117,3508646,2564699,2286179]⟩]
private theorem success : checkAll pk1_30_26_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_24_0 lg mn ≤ 113743917505187019 := by decide +kernel
theorem cert : Cert pk1_30_26_24_0 ![5000000000000,1490000000000,0,0] 113743917505187019 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_24_0 113743917505187019 ≤ 116347473455636071 := by decide +kernel
end pk1_30_26_24_0_v

namespace pk1_30_26_26_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54895689157,0,0,520961333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,17122283],
![849920281185,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![22611502661,33226861593,0,137128840],
![0,18959041044,8944865183,407245200],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,417963064632,59669132986,2139529772],
![3492077870854,0,0,0],
![41663864952020,0,0,0],
![0,908281801652,61435337955,0],
![20482783813183,2636475514,3754140239,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942746304328,116513185161,22096962026,461885777]
  | some i => match i.val with
    | 1 => ![440665677613,131070937896,16621915479,406538938]
    | 3 => ![415912314698,131070937896,16621915479,431587658]
    | 4 => ![415912314698,131070937896,16621915479,431587658]
    | 5 => ![757384725949,112287349832,16591895037,642471023]
    | 7 => ![981363483093,112240586535,16591895037,642471023]
    | 9 => ![778207504173,112323501911,16591895037,642471023]
    | 10 => ![829016951058,112373984679,16591895037,642471023]
    | 12 => ![700030589348,112240586535,16983731503,642468243]
    | 13 => ![1018360521315,112240586535,16591895037,642471023]
    | 15 => ![823398652898,112240586535,16591895037,642471023]
    | 16 => ![682246984851,112240586535,16591895037,649502925]
    | 17 => ![835597411345,112299476935,16591895037,642471023]
    | 18 => ![687028070006,112240586535,17078390185,644695762]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2863447,100334165,3946940,[61152837,61152837,61152837,61152837,61152837,90931436,90931436,100966662,90931436,90931436,66712717,80791520,92459585,92459585,92459585,92459585,80791520,80791520,80791520,80791520,60738826,103358206,100432974,148117535,167105505],[6596965,6596965,6596965,6596965,6596965,4375446,4375446,3920202,4375446,4375446,6032210,4942982,4298261,4298261,4298261,4298261,4942982,4942982,4942982,4942982,6644697,3819102,3942763,2602390,2286179]⟩,
⟨66736,131011195900,16613362431,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,89258511,89258511,99109113,89258511,89258511,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,103358206,100432974,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,4459943,4459943,3998727,4459943,4459943,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,131011195900,16613362431,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,89258511,89258511,99109113,89258511,89258511,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,103358206,100432974,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,4459943,4459943,3998727,4459943,4459943,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,108586317,108586318,120614223,108586318,108586318,79480085,91816082,110154346,110154346,110154346,110154346,91816082,91816082,91816082,91816082,64814475,103358206,100432974,148908043,167105505],[4247622,4247622,4247622,4247622,4247622,3632976,3632976,3251601,3632976,3632976,5029942,4330763,3578455,3578455,3578455,3578455,4330763,4330763,4330763,4330763,6213383,3819102,3942763,2589226,2286179]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310,121051310,121051310,121051310,121051310,106714413,106714413,121051310,106714413,106714413,90402036,91816082,125291476,125291476,125291476,125291476,91816083,91816083,91816083,91816083,68301022,103358206,100432974,149584289,167105505],[3239362,3239362,3239362,3239362,3239362,3698063,3698063,3239362,3698063,3698063,4402185,4330763,3120640,3120640,3120640,3120640,4330763,4330763,4330763,4330763,5888040,3819102,3942763,2577964,2286179]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722,96031722,96031722,96031722,96031722,110033461,110033461,121051310,110033461,110033461,80495474,91816082,111561611,111561611,111561611,111561611,91816082,91816082,91816082,91816082,65138611,103358206,100432974,148970912,167105505],[4128820,4128820,4128820,4128820,4128820,3582658,3582658,3239362,3582658,3582658,4960590,4330763,3529524,3529524,3529524,3529524,4330763,4330763,4330763,4330763,6180105,3819102,3942763,2588179,2286179]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,112054253,112054253,121051310,112054253,112054253,82973108,91816082,114995454,114995454,114995454,114995454,91816082,91816082,91816082,91816082,65929531,103358206,100432974,149124318,167105505],[3863766,3863766,3863766,3863766,3863766,3512394,3512394,3239362,3512394,3512394,4813230,4330763,3410127,3410127,3410127,3410127,4330763,4330763,4330763,4330763,6103299,3819102,3942763,2585624,2286179]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585,86384585,86384585,86384585,86384585,104750039,104750039,116310292,104750039,104750039,76683307,91816082,106278189,106278189,106278189,106278189,91816083,91816083,91816083,91816083,63921676,103833523,100894839,148734877,167105505],[4610330,4610330,4610330,4610330,4610330,3766366,3766366,3372108,3766366,3766366,5223409,4330763,3713231,3713231,3713231,3713231,4330763,4330763,4330763,4330763,6305041,3799009,3923238,2592109,2286179]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310,121051310,121051310,121051310,121051310,106714413,106714413,121051310,106714413,106714413,92206133,91816083,127791839,127791839,127791839,127791839,91816083,91816083,91816083,91816083,68876932,103358207,100432974,149695992,167105505],[3239362,3239362,3239362,3239362,3239362,3698063,3698063,3239362,3698063,3698063,4311062,4330763,3050631,3050631,3050631,3050631,4330763,4330763,4330763,4330763,5835765,3819102,3942763,2576104,2286179]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[101608375,101608375,101608375,101608375,101608375,106714413,106714413,121051310,106714413,106714413,82699147,91816082,114615762,114615762,114615762,114615762,91816082,91816083,91816083,91816083,65842076,103358206,100432974,149107355,167105505],[3893074,3893074,3893074,3893074,3893074,3698063,3698063,3239362,3698063,3698063,4829524,4330763,3423329,3423329,3423329,3423329,4330763,4330763,4330763,4330763,6111237,3819102,3942763,2585906,2286179]⟩,
⟨48940,112189315334,10866363364,0,0,0,0,[84190090,84190090,84190090,84190090,84190090,103548187,103548187,114975802,103548187,103548187,75816129,91816082,105076336,105076336,105076336,105076336,91816082,91816082,91816082,91816082,63644853,103358207,100432974,148681184,167105505],[4740849,4740849,4740849,4740849,4740849,3811071,3811071,3410810,3811071,3811071,5283397,4330763,3755020,3755020,3755020,3755020,4330763,4330763,4330763,4330763,6333461,3819102,3942763,2593004,2286179]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,109071757,109071757,121051310,109071757,109071757,83294000,91816082,115440190,115440190,115440190,115440190,91816082,91816082,91816082,91816082,66031967,103358206,100432974,149144186,167105505],[3829438,3829438,3829438,3829438,3829438,3616097,3616097,3239362,3616097,3616097,4794145,4330763,3396471,3396471,3396471,3396471,4330763,4330763,4330763,4330763,6094001,3819102,3942763,2585293,2286179]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[84780052,84780052,84780052,84780052,84780052,103871289,103871289,115334562,103871289,103871289,76049259,91816082,105399439,105399439,105399439,105399439,91816083,91816083,91816083,91816083,63719273,103948348,101006414,148695619,167105505],[4705761,4705761,4705761,4705761,4705761,3797412,3797412,3399428,3797412,3797412,5267270,4330763,3743786,3743786,3743786,3743786,4330763,4330763,4330763,4330763,6325821,3794241,3918521,2592763,2286179]⟩,
⟨63174,116459991940,22085913915,0,0,0,0,[116335981,116335981,116335981,116335981,116335981,121153441,121153441,134523979,121153441,121153441,88518916,107199618,122681591,122681591,122681591,122681591,107199618,107199618,107199618,107199618,67699885,109977436,106887692,149467694,167105505],[3371389,3371389,3371389,3371389,3371389,3236503,3236503,2894688,3236503,3236503,4497299,3681193,3193715,3193715,3193715,3193715,3681193,3681193,3681193,3681193,5942605,3584606,3692038,2579906,2286179]⟩]
private theorem success : checkAll pk1_30_26_26_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_26_0 lg mn ≤ 105718843258291750 := by decide +kernel
theorem cert : Cert pk1_30_26_26_0 ![5000000000000,1490000000000,0,0] 105718843258291750 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_26_0 105718843258291750 ≤ 108214763117958050 := by decide +kernel
end pk1_30_26_26_0_v

namespace pk1_30_26_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54895689157,0,0,520961333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![849920281185,0,0,17122283],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![647364610304,15780824812,305993737,0],
![1734061290,59817861867,10387377846,527557861],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2169731365899,259589152987,0,1674687739],
![4094530840596,141127702738,67900215982,0],
![42889165728390,0,0,176186100],
![0,902115226520,33449212670,0],
![21290784895530,0,28030710654,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942746293281,118463954541,21721045309,461885953]
  | some i => match i.val with
    | 1 => ![440665661627,131070937896,16621915479,406538938]
    | 3 => ![415912303649,131070937896,16621915479,431587658]
    | 4 => ![415912303649,131070937896,16621915479,431587658]
    | 5 => ![757384709964,112287349832,16591895011,581930158]
    | 7 => ![981363467108,112240586535,16591895011,578806343]
    | 9 => ![778207488188,112323501911,16591895011,578806343]
    | 10 => ![829016935073,112373984679,16591895011,578806343]
    | 12 => ![700030573363,112240586535,16983731477,631621587]
    | 13 => ![1030924918505,112240586535,16591895011,578806343]
    | 15 => ![833363721906,112240586535,16591895011,578806343]
    | 16 => ![700030573363,112240586535,16591895011,631621587]
    | 17 => ![835597395359,112299476935,16591895011,578806343]
    | 18 => ![700030708173,112240586535,19604313320,631621587]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2863447,100334165,3946940,[61152837,61152837,61152837,61152837,61152837,90931436,90931436,100966662,90931436,90931436,97177741,88973974,134682172,134682172,134682172,134682172,88973974,88973974,88973974,88973974,64796372,115463911,112196064,154422962,174072210],[6596965,6596965,6596965,6596965,6596965,4375446,4375446,3920202,4375446,4375446,4080373,4474315,2891214,2891214,2891214,2891214,4474315,4474315,4474315,4474315,6215241,3395806,3507463,2497384,2186703]⟩,
⟨66736,131011195900,16613362431,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,89258511,89258511,99109113,89258511,89258511,95970669,87868804,133009248,133009248,133009248,133009248,87868804,87868804,87868804,87868804,64411046,115463910,112196064,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,4459943,4459943,3998727,4459943,4459943,4131400,4530136,2927952,2927952,2927952,2927952,4530136,4530136,4530136,4530136,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,131011195900,16613362431,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,89258511,89258511,99109113,89258511,89258511,95970669,87868804,133009248,133009248,133009248,133009248,87868804,87868804,87868804,87868804,64411046,115463910,112196064,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,4459943,4459943,3998727,4459943,4459943,4131400,4530136,2927952,2927952,2927952,2927952,4530136,4530136,4530136,4530136,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,108586317,108586318,120614223,108586318,108586318,109945109,98102844,152376933,152376933,152376933,152376933,98102845,98102845,98102845,98102845,68872021,115463910,112196064,155213470,174072210],[4247622,4247622,4247622,4247622,4247622,3632976,3632976,3251601,3632976,3632976,3585730,4041266,2531457,2531457,2531457,2531457,4041266,4041266,4041266,4041266,5836211,3395806,3507463,2484220,2186703]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310,121051310,121051310,121051310,121051310,106714413,106714413,121051310,106714413,106714413,120867060,98102844,167514063,167514063,167514063,167514063,98102844,98102845,98102845,98102845,72358568,115463910,112196064,155889716,174072210],[3239362,3239362,3239362,3239362,3239362,3698063,3698063,3239362,3698063,3698063,3244521,4041266,2279375,2279375,2279375,2279375,4041266,4041266,4041266,4041266,5547640,3395806,3507463,2472958,2186703]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722,96031722,96031722,96031722,96031722,110033461,110033461,121051310,110033461,110033461,110960498,98102844,153784198,153784198,153784198,153784198,98102845,98102845,98102845,98102845,69196157,115463910,112196064,155276339,174072210],[4128820,4128820,4128820,4128820,4128820,3582658,3582658,3239362,3582658,3582658,3550425,4041266,2508022,2508022,2508022,2508022,4041266,4041266,4041266,4041266,5806790,3395806,3507463,2483173,2186703]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,112054253,112054253,121051310,112054253,112054253,113438132,98102844,157218041,157218041,157218041,157218041,98102844,98102844,98102844,98102844,69987077,115463910,112196064,155429745,174072210],[3863766,3863766,3863766,3863766,3863766,3512394,3512394,3239362,3512394,3512394,3464276,4041266,2450837,2450837,2450837,2450837,4041266,4041266,4041266,4041266,5736426,3395806,3507463,2480618,2186703]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585,86384585,86384585,86384585,86384585,104750039,104750039,116310292,104750039,104750039,107148331,98102844,148500776,148500776,148500776,148500776,98102844,98102844,98102844,98102844,67979222,115463910,112657928,155040304,174072210],[4610330,4610330,4610330,4610330,4610330,3766366,3766366,3372108,3766366,3766366,3682976,4041266,2596008,2596008,2596008,2596008,4041266,4041266,4041266,4041266,5917250,3395806,3491404,2487104,2186703]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310,121051310,121051310,121051310,121051310,106714413,106714413,121051310,106714413,106714413,123283836,98102845,170863562,170863562,170863562,170863562,98102845,98102845,98102845,98102845,73130060,115463911,112196064,156039354,174072210],[3239362,3239362,3239362,3239362,3239362,3698063,3698063,3239362,3698063,3698063,3176853,4041266,2225457,2225457,2225457,2225457,4041266,4041266,4041266,4041266,5486225,3395806,3507463,2470466,2186703]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[102838049,102838049,102838049,102838049,102838049,106714413,106714413,121051310,106714413,106714413,113650090,98102844,157511801,157511801,157511801,157511801,98102845,98102844,98102844,98102844,70054739,115463910,112196064,155442869,174072210],[3841091,3841091,3841091,3841091,3841091,3698063,3698063,3239362,3698063,3698063,3456906,4041266,2445945,2445945,2445945,2445945,4041266,4041266,4041266,4041266,5731039,3395806,3507463,2480399,2186703]⟩,
⟨48940,112189315334,10866363364,0,0,0,0,[86384585,86384585,86384585,86384585,86384585,104750039,104750039,116310292,104750039,104750039,107148331,98102844,148500776,148500776,148500776,148500776,98102845,98102845,98102845,98102845,67979222,115463910,112196064,155040304,174072210],[4610330,4610330,4610330,4610330,4610330,3766366,3766366,3372108,3766366,3766366,3682976,4041266,2596008,2596008,2596008,2596008,4041266,4041266,4041266,4041266,5917250,3395806,3507463,2487104,2186703]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,109071757,109071757,121051310,109071757,109071757,113759024,98102844,157662778,157662778,157662778,157662778,98102844,98102844,98102844,98102844,70089513,115463910,112196064,155449613,174072210],[3829438,3829438,3829438,3829438,3829438,3616097,3616097,3239362,3616097,3616097,3453118,4041266,2443431,2443431,2443431,2443431,4041266,4041266,4041266,4041266,5728271,3395806,3507463,2480287,2186703]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[86384585,86384585,86384585,86384585,86384585,104750039,104750039,116310292,104750039,104750039,107148331,98102844,148500776,148500776,148500776,148500776,98102844,98102844,98102844,98102844,67979222,115463910,115747238,155040304,174072210],[4610330,4610330,4610330,4610330,4610330,3766366,3766366,3372108,3766366,3766366,3682976,4041266,2596008,2596008,2596008,2596008,4041266,4041266,4041266,4041266,5917250,3395806,3387873,2487104,2186703]⟩,
⟨63174,118409883770,21710166304,0,0,0,0,[116335981,116335981,116335981,116335981,116335981,121153441,121153441,134523979,121153441,121153441,118983940,108939289,164904178,164904178,164904178,164904178,108939289,108939289,108939289,108939289,71757431,121650626,118207684,155773121,174072210],[3371389,3371389,3371389,3371389,3371389,3236503,3236503,2894688,3236503,3236503,3297248,3620703,2322838,2322838,2322838,2322838,3620703,3620703,3620703,3620703,5595494,3222582,3318982,2474900,2186703]⟩]
private theorem success : checkAll pk1_30_26_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_2_0 lg mn ≤ 110218185362314540 := by decide +kernel
theorem cert : Cert pk1_30_26_2_0 ![5000000000000,1490000000000,0,0] 110218185362314540 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_2_0 110218185362314540 ≤ 112695440209599707 := by decide +kernel
end pk1_30_26_2_0_v

namespace pk1_30_26_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![544056092247,0,0,45545029],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![124624687343,29577502736,8349019391,95901856],
![0,22466370865,0,410095458],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,417956495981,0,2013920367],
![3492077870854,0,62641783633,0],
![0,0,0,0],
![43752279099431,908288370303,40812583160,0],
![21292518956820,0,27674278913,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029059014,125002117935,27171685049,382306856]
  | some i => match i.val with
    | 1 => ![440665661628,128430738193,17217761270,406538938]
    | 3 => ![415912303650,128443268192,17217761270,432250768]
    | 4 => ![415912303650,128443268192,17217761270,432250768]
    | 5 => ![1119084621267,112382615572,17187740803,652424719]
    | 7 => ![1263679206804,112382615572,17187740803,652424719]
    | 9 => ![1135584790915,112410473137,17187740803,652424719]
    | 10 => ![1173516832125,112565159854,17187740803,652424719]
    | 12 => ![1045540637406,112382615572,18022224494,652422221]
    | 13 => ![1377980092943,112382615572,17187740803,652424719]
    | 15 => ![1109179153893,112382615572,17187740803,652424719]
    | 16 => ![1163984968496,113967009012,17187740803,652424719]
    | 17 => ![1198454550886,112400007538,17187740803,652424719]
    | 18 => ![1063925307712,112778964223,18063590002,621984786]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,84037095,84037095,93311459,84037095,84037095,66712717,80791520,92459585,92459585,92459585,92459585,80791520,80791520,80791520,80791520,60738826,103705392,103936882,154422962,174072210],[5986083,5986083,5986083,5986083,5986083,4749949,4749949,4255234,4749949,4749949,6032210,4942982,4298261,4298261,4298261,4298261,4942982,4942982,4942982,4942982,6644697,3804426,3794640,2497384,2186703]⟩,
⟨66736,128372183885,17208940183,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,103358206,103936882,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,128372183885,17208940183,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353501,103358207,103936882,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3794640,2498629,2186703]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850,107555850,107555850,107555850,107555850,112399742,112399742,124804219,112399742,112399742,87177326,91816082,120822232,120822232,120822232,120822232,91816082,91816083,91816083,91816083,67271617,103936882,103936882,155690054,174072210],[3668806,3668806,3668806,3668806,3668806,3500381,3500381,3134283,3500381,3500381,4565061,4330763,3245776,3245776,3245776,3245776,4330763,4330763,4330763,4330763,5981479,3794640,3794640,2476283,2186703]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922,121452922,121452922,121452922,121452922,112399742,112399742,125398593,112399742,112399742,94228235,91816083,130594345,130594345,130594345,130594345,91816083,91816083,91816083,91816083,69522435,103936882,103936882,156126620,174072210],[3228118,3228118,3228118,3228118,3228118,3500381,3500381,3117641,3500381,3500381,4208928,4330763,2980984,2980984,2980984,2980984,4330763,4330763,4330763,4330763,5777174,3794640,3794640,2469013,2186703]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679,109141679,109141679,109141679,109141679,113514862,113514862,125398593,113514862,113514862,87981922,91816082,121937352,121937352,121937352,121937352,91816082,91816082,91816082,91816082,67528464,103990109,103936882,155739872,174072210],[3613666,3613666,3613666,3613666,3613666,3461608,3461608,3117641,3461608,3461608,4524422,4330763,3214554,3214554,3214554,3214554,4330763,4330763,4330763,4330763,5958165,3792789,3794640,2475453,2186703]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,116078427,116078427,125398593,116078427,116078427,89831621,91816082,124500917,124500917,124500917,124500917,91816082,91816082,91816082,91816082,68118931,104285667,103936882,155854398,174072210],[3486904,3486904,3486904,3486904,3486904,3378600,3378600,3117641,3378600,3378600,4430996,4330763,3142775,3142775,3142775,3142775,4330763,4330763,4330763,4330763,5904569,3782512,3794640,2473546,2186703]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462,100487462,100487462,100487462,100487462,107429408,107429408,119285357,107429408,107429408,83591062,91816082,115851898,115851898,115851898,115851898,91816083,91816083,91816083,91816083,66126796,103936882,104920500,155468006,174072210],[3940459,3940459,3940459,3940459,3940459,3673203,3673203,3288808,3673203,3673203,4776477,4330763,3384943,3384943,3384943,3384943,4330763,4330763,4330763,4330763,6085394,3794640,3760439,2479981,2186703]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593,125398593,125398593,125398593,125398593,112399742,112399742,125398593,112399742,112399742,99801924,91816083,138319123,138319123,138319123,138319123,91816083,91816083,91816083,91816083,71301690,103936882,103936882,156471722,174072210],[3117641,3117641,3117641,3117641,3117641,3500381,3500381,3117641,3500381,3500381,3969439,4330763,2811345,2811345,2811345,2811345,4330763,4330763,4330763,4330763,5631774,3794640,3794640,2463266,2186703]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,111730305,111730305,124060902,111730305,111730305,86694304,91816082,120152795,120152795,120152795,120152795,91816082,91816083,91816082,91816082,67117425,103936882,103936882,155660147,174072210],[3701908,3701908,3701908,3701908,3701908,3523658,3523658,3155096,3523658,3523658,4591909,4330763,3264520,3264520,3264520,3264520,4330763,4330763,4330763,4330763,5995475,3794640,3794640,2476781,2186703]⟩,
⟨48940,113914961183,10507410016,0,0,0,0,[111871235,111871235,111871235,111871235,111871235,115434225,115434225,125398593,115434225,115434225,89366808,91816082,123856715,123856715,123856715,123856715,91816082,91816082,91816082,91816082,67970552,106964169,103936882,155825619,174072210],[3518758,3518758,3518758,3518758,3518758,3396638,3396638,3117641,3396638,3396638,4454473,4330763,3160813,3160813,3160813,3160813,4330763,4330763,4330763,4330763,5918037,3689379,3794640,2474025,2186703]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095932,125398593,113095932,113095932,91047655,91816082,126186263,126186263,126186263,126186263,91816082,91816082,91816082,91816082,68507118,103970112,103936882,155929691,174072210],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3117641,3476175,3476175,4369576,4330763,3095587,3095587,3095587,3095587,4330763,4330763,4330763,4330763,5869333,3793484,3794640,2472292,2186703]⟩,
⟨50132,112727450834,10251812680,0,0,0,0,[102254436,102254436,102254436,102254436,102254436,108671906,108671906,120664976,108671906,108671906,84487565,94698049,117094395,117094395,117094395,117094395,94698049,94698049,94698049,94698049,66412982,104694182,104969259,155523514,174072210],[3865763,3865763,3865763,3865763,3865763,3630000,3630000,3250180,3630000,3630000,4723157,4185199,3350154,3350154,3350154,3350154,4185199,4185199,4185199,4185199,6059417,3768308,3758743,2479056,2186703]⟩,
⟨72374,124945105985,27158303485,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,134698307,134698307,149563661,134698307,134698307,103266494,125059470,143120797,143120797,143120797,143120797,125059470,125059470,125059470,125059470,72407663,114219232,115665971,156686236,174072210],[2790530,2790530,2790530,2790530,2790530,2890859,2890859,2578307,2890859,2890859,3822979,3127136,2705899,2705899,2705899,2705899,3127136,3127136,3127136,3127136,5543732,3437117,3390149,2459693,2186703]⟩]
private theorem success : checkAll pk1_30_26_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_8_0 lg mn ≤ 115887869756130407 := by decide +kernel
theorem cert : Cert pk1_30_26_8_0 ![5000000000000,1490000000000,0,0] 115887869756130407 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_8_0 115887869756130407 ≤ 118470289810997838 := by decide +kernel
end pk1_30_26_8_0_v

namespace pk1_30_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,45545029],
![544056092247,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1247134379990,93595766820,2953218505,0],
![3564970708,8716540,8646319738,483998613],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973598,426637905230,76072567970,1472710889],
![6102981255730,0,0,0],
![42451190241639,0,0,153778059],
![0,641854860282,53098350585,0],
![21975223618832,216200207555,3949794324,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029112165,122835458905,27586051081,382307505]
  | some i => match i.val with
    | 1 => ![440665796022,128430738193,17217761270,406538938]
    | 3 => ![415912069843,128430738193,17217761270,432250768]
    | 4 => ![415912069843,128430738193,17217761270,432250768]
    | 5 => ![1119084755661,112382615572,17187740278,530475239]
    | 7 => ![1263679341198,112382615572,17187740278,530475239]
    | 9 => ![1135584925308,112410473137,17187740278,530475239]
    | 10 => ![1173516966518,112565159854,17187740278,530475239]
    | 12 => ![1045540461031,112382615572,18022223969,539848529]
    | 13 => ![1304732695965,112382615572,17187740278,530475239]
    | 15 => ![1109179288287,112382615572,17187740278,530475239]
    | 16 => ![1163985102889,112484552643,17187740278,530475239]
    | 17 => ![1198454354071,112400007538,17187740278,530475239]
    | 18 => ![1073411741463,112408026520,18084934478,524337935]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,84037095,84037095,93311459,84037095,84037095,121449995,91930650,168321974,168321974,168321974,168321974,91930650,91930650,91930650,91930650,67388104,127199363,123599381,159667295,179897305],[5986083,5986083,5986083,5986083,5986083,4749949,4749949,4255234,4749949,4749949,3228199,4324977,2265920,2265920,2265920,2265920,4324977,4324977,4324977,4324977,5970905,3067220,3168018,2410049,2116346]⟩,
⟨66736,128372183885,17208940183,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,127199362,123599381,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,128372183885,17208940183,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,127199362,123599381,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850,107555850,107555850,107555850,107555850,112399742,112399742,124804219,112399742,112399742,141914604,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,73920895,127199362,123599381,160934387,179897305],[3668806,3668806,3668806,3668806,3668806,3500381,3500381,3134283,3500381,3500381,2732387,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5423269,3067220,3168018,2388948,2116346]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922,121452922,121452922,121452922,121452922,112399742,112399742,125398593,112399742,112399742,146945236,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,76171713,127199363,123599381,161370953,179897305],[3228118,3228118,3228118,3228118,3228118,3500381,3500381,3117641,3500381,3500381,2621913,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5258799,3067220,3168018,2381678,2116346]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679,109141679,109141679,109141679,109141679,113514862,113514862,125398593,113514862,113514862,142719201,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,74177742,127199363,123599381,160984205,179897305],[3613666,3613666,3613666,3613666,3613666,3461608,3461608,3117641,3461608,3461608,2714718,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5402823,3067220,3168018,2388118,2116346]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,116078427,116078427,125398593,116078427,116078427,144568900,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,74768209,127199362,123599381,161098731,179897305],[3486904,3486904,3486904,3486904,3486904,3378600,3378600,3117641,3378600,3378600,2674098,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5355886,3067220,3168018,2386211,2116346]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462,100487462,100487462,100487462,100487462,107429408,107429408,119285357,107429408,107429408,138328340,104706585,191714287,191714287,191714287,191714287,104706585,104706585,104706585,104706585,72776074,127199363,124582999,160712339,179897305],[3940459,3940459,3940459,3940459,3940459,3673203,3673203,3288808,3673203,3673203,2811143,3767877,1973618,1973618,1973618,1973618,3767877,3767877,3767877,3767877,5514404,3067220,3140477,2392646,2116346]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593,125398593,125398593,125398593,125398593,112399742,112399742,125398593,112399742,112399742,146945236,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,76810768,127199363,123599381,161494903,179897305],[3117641,3117641,3117641,3117641,3117641,3500381,3500381,3117641,3500381,3500381,2621913,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5214592,3067220,3168018,2379613,2116346]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,111730305,111730305,124060902,111730305,111730305,141431582,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,73766703,127199363,123599381,160904480,179897305],[3701908,3701908,3701908,3701908,3701908,3523658,3523658,3155096,3523658,3523658,2742994,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5435544,3067220,3168018,2389446,2116346]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235,111871235,111871235,111871235,111871235,115434225,115434225,125398593,115434225,115434225,144104086,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,74619830,127199363,123599381,161069952,179897305],[3518758,3518758,3518758,3518758,3518758,3396638,3396638,3117641,3396638,3396638,2684305,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5367630,3067220,3168018,2386690,2116346]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095932,125398593,113095932,113095932,145784934,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,75156396,127199363,123599381,161174023,179897305],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3117641,3476175,3476175,2647393,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5329034,3067220,3168018,2384957,2116346]⟩,
⟨50132,112356679996,10332680918,0,0,0,0,[103166181,103166181,103166181,103166181,103166181,109313024,109313024,121376849,109313024,109313024,139687432,105735340,193597903,193597903,193597903,193597903,105735340,105735340,105735340,105735340,73209929,127235078,124656916,160796489,179897305],[3827220,3827220,3827220,3827220,3827220,3607708,3607708,3230248,3607708,3607708,2781297,3732106,1950868,1950868,1950868,1950868,3732106,3732106,3732106,3732106,5479867,3066220,3138408,2391244,2116346]⟩,
⟨72374,122779421622,27572483115,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,134698307,134698307,149563661,134698307,134698307,158003772,119599754,218983186,202924354,218983186,218983186,119599754,119599754,119599754,119599754,79056941,136663815,135816889,161930568,179897305],[2790530,2790530,2790530,2790530,2790530,2890859,2890859,2578307,2890859,2890859,2437752,3280005,1705974,1838221,1705974,1705974,3280005,3280005,3280005,3280005,5059213,2847696,2866295,2372358,2116346]⟩]
private theorem success : checkAll pk1_30_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_2_0_0 lg mn ≤ 122132666425727467 := by decide +kernel
theorem cert : Cert pk1_30_2_0_0 ![5000000000000,1490000000000,0,0] 122132666425727467 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_2_0_0 122132666425727467 ≤ 124689978361285594 := by decide +kernel
end pk1_30_2_0_0_v

namespace pk1_30_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54895689157,0,0,520961333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![849920281185,0,0,17122283],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1254181453021,14422798209,12195384034,493504253],
![3352320183,79323714188,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1729409715886,426637905230,76072567970,1467397975],
![6102981255730,0,0,0],
![42451190241639,0,0,159090973],
![0,858055067835,53098350585,0],
![21975436269356,0,3949794325,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942746059475,118237934382,21764599795,461885923]
  | some i => match i.val with
    | 1 => ![440665796022,131070937896,16621915479,406538938]
    | 3 => ![415912069843,131070937896,16621915479,431587658]
    | 4 => ![415912069843,131070937896,16621915479,431587658]
    | 5 => ![757384844358,112287349832,16591894486,581930158]
    | 7 => ![980957539276,112240586535,16591894486,549392345]
    | 9 => ![778207622582,112323501911,16591894486,565654086]
    | 10 => ![829017069468,112373984679,16591894486,549392345]
    | 12 => ![700030376549,112240586535,16983731853,631621587]
    | 13 => ![1030925052899,112240586535,16591894486,549392345]
    | 15 => ![833363525092,112240586535,16591894486,549392345]
    | 16 => ![700030376549,112240586535,16591894486,631621587]
    | 17 => ![835597529755,112299476935,16591894486,549392345]
    | 18 => ![700030474367,112240586535,17107645595,631621587]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2863447,100334165,3946940,[61152837,61152837,61152837,61152837,61152837,90931436,90931436,100966662,90931436,90931436,126768133,95956174,175692576,175692576,175692576,175692576,95956174,95956174,95956174,95956174,67388104,127199363,123599381,159667295,179897305],[6596965,6596965,6596965,6596965,6596965,4375446,4375446,3920202,4375446,4375446,3079295,4132013,2167131,2167131,2167131,2167131,4132013,4132013,4132013,4132013,5970905,3067220,3168018,2410049,2116346]⟩,
⟨66736,131011195900,16613362431,128310011,3036123,94698049,4185199,[58098202,58098202,58098202,58098202,58098201,89258511,89258511,99109113,89258511,89258511,125561062,95042491,174019651,174019651,174019651,174019651,95042491,95042491,95042491,95042491,67002779,127199362,123599381,159592557,179897305],[6952844,6952844,6952844,6952844,6952844,4459943,4459943,3998727,4459943,4459943,3113092,4170638,2187337,2187337,2187337,2187337,4170638,4170638,4170638,4170638,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,131011195900,16613362431,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,89258511,89258511,99109113,89258511,89258511,125561062,95042491,174019651,174019651,174019651,174019651,95042491,95042491,95042491,95042491,67002779,127199362,123599381,159592557,179897305],[6952844,6952844,6952844,6952844,6952844,4459943,4459943,3998727,4459943,4459943,3113092,4170638,2187337,2187337,2187337,2187337,4170638,4170638,4170638,4170638,6005881,3067220,3168018,2411294,2116346]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,108586317,108586318,120614223,108586318,108586318,139535502,103503337,193387337,193387337,193387337,193387337,103503337,103503337,103503337,103503337,71463753,127199363,123599381,160457803,179897305],[4247622,4247622,4247622,4247622,4247622,3632976,3632976,3251601,3632976,3632976,2784633,3812967,1953411,1953411,1953411,1953411,3812967,3812967,3812967,3812967,5618873,3067220,3168018,2396885,2116346]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310,121051310,121051310,121051310,121051310,106714413,106714413,121051310,106714413,106714413,150437644,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,74943976,127199362,123599381,161132823,179897305],[3239362,3239362,3239362,3239362,3239362,3698063,3698063,3239362,3698063,3698063,2563753,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5343728,3067220,3168018,2385643,2116346]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722,96031722,96031722,96031722,96031722,110033461,110033461,121051310,110033461,110033461,140550891,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,71787889,127199362,123599381,160520672,179897305],[4128820,4128820,4128820,4128820,4128820,3582658,3582658,3239362,3582658,3582658,2762335,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5593070,3067220,3168018,2395838,2116346]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,112054253,112054253,121051310,112054253,112054253,143028525,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,72578809,127199362,123599381,160674078,179897305],[3863766,3863766,3863766,3863766,3863766,3512394,3512394,3239362,3512394,3512394,2707925,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5530108,3067220,3168018,2393283,2116346]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585,86384585,86384585,86384585,86384585,104750039,104750039,116310292,104750039,104750039,136738723,103503336,189511180,189511180,189511180,189511180,103503336,103503336,103503336,103503336,70570954,127199363,124061245,160284636,179897305],[4610330,4610330,4610330,4610330,4610330,3766366,3766366,3372108,3766366,3766366,2846051,3812967,2000228,2000228,2000228,2000228,3812967,3812967,3812967,3812967,5689945,3067220,3155086,2399768,2116346]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310,121051310,121051310,121051310,121051310,106714413,106714413,121051310,106714413,106714413,152874229,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,75721792,127199362,123599381,161283687,179897305],[3239362,3239362,3239362,3239362,3239362,3698063,3698063,3239362,3698063,3698063,2523176,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5289922,3067220,3168018,2383131,2116346]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[102838049,102838049,102838049,102838049,102838049,106714413,106714413,121051310,106714413,106714413,143240483,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,72646471,127199363,123599381,160687201,179897305],[3841091,3841091,3841091,3841091,3841091,3698063,3698063,3239362,3698063,3698063,2703270,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5524721,3067220,3168018,2393064,2116346]⟩,
⟨48940,112189315334,10866363364,0,0,0,0,[86384585,86384585,86384585,86384585,86384585,104750039,104750039,116310292,104750039,104750039,136738723,103503336,189511180,189511180,189511180,189511180,103503336,103503336,103503336,103503336,70570954,127199362,123599381,160284636,179897305],[4610330,4610330,4610330,4610330,4610330,3766366,3766366,3372108,3766366,3766366,2846051,3812967,2000228,2000228,2000228,2000228,3812967,3812967,3812967,3812967,5689945,3067220,3168018,2399768,2116346]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,109071757,109071757,121051310,109071757,109071757,143349417,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,72681245,127199362,123599381,160693946,179897305],[3829438,3829438,3829438,3829438,3829438,3616097,3616097,3239362,3616097,3616097,2700878,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5521953,3067220,3168018,2392952,2116346]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[86384585,86384585,86384585,86384585,86384585,104750039,104750039,116310292,104750039,104750039,136738723,103503336,189511180,189511180,189511180,189511180,103503336,103503336,103503336,103503336,70570954,127199363,124207304,160284636,179897305],[4610330,4610330,4610330,4610330,4610330,3766366,3766366,3372108,3766366,3766366,2846051,3812967,2000228,2000228,2000228,2000228,3812967,3812967,3812967,3812967,5689945,3067220,3150996,2399768,2116346]⟩,
⟨63174,118183965286,21753701196,0,0,0,0,[116335981,116335981,116335981,116335981,116335981,121153441,121153441,134523979,121153441,121153441,148574332,112462211,205914582,205914582,205914582,202924354,112462211,112462211,112462211,112462211,74349163,132967453,129662338,161017453,179897305],[3371389,3371389,3371389,3371389,3371389,3236503,3236503,2894688,3236503,3236503,2594783,3498209,1813596,1813596,1813596,1838221,3498209,3498209,3498209,3498209,5389176,2928870,3001451,2387565,2116346]⟩]
private theorem success : checkAll pk1_30_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_2_2_0 lg mn ≤ 114165825757612402 := by decide +kernel
theorem cert : Cert pk1_30_2_2_0 ![5000000000000,1490000000000,0,0] 114165825757612402 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_2_2_0 114165825757612402 ≤ 116615691711898643 := by decide +kernel
end pk1_30_2_2_0_v

namespace pk1_30_30_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![228790756897,0,0,39971203],
![0,0,0,2898047],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![961047699770,84989947454,8167645578,0],
![1875572253,0,0,500553686],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2273326796463,400814718826,68965396787,530586268],
![4094530840596,0,0,1274305195],
![0,0,0,0],
![42889165728390,902115226520,33803071111,0],
![21290643384568,0,27676852214,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029059014,113676833909,29337606378,382307490]
  | some i => match i.val with
    | 1 => ![440665661628,124599244967,18082460676,406538938]
    | 3 => ![415912303650,124599244967,18082460676,432250768]
    | 4 => ![415912303650,124599244967,18082460676,432250768]
    | 5 => ![1072235771528,102751462655,18052440210,626045929]
    | 7 => ![1234465911143,102751462655,18052440210,626045929]
    | 9 => ![1068997209988,102876099305,18052440210,626045929]
    | 10 => ![1173516832125,103162628251,18079069658,626045929]
    | 12 => ![998784804390,102751462655,18781723276,605054556]
    | 13 => ![1376946389674,102751462655,18052440210,626045929]
    | 15 => ![1109179153893,102751462655,18052440210,626045929]
    | 16 => ![1122958441657,103366460719,18052440210,626045929]
    | 17 => ![1198454550886,102829275506,18052440210,626045929]
    | 18 => ![1138330778860,103506153648,22820431619,511419009]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,75466498,75466498,69653538,75466498,75466498,92126086,84348781,153603424,153603424,153603424,153603424,84348781,84348781,84348781,84348781,64796372,115463910,112196064,154422962,174072210],[5986083,5986083,5986083,5986083,5986083,5307582,5307582,5765273,5307582,5307582,4315105,4731411,2511032,2511032,2511032,2511032,4731411,4731411,4731411,4731411,6215241,3395806,3507463,2497384,2186703]⟩,
⟨66736,124542414249,18073250605,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,73453926,73453926,67795989,73453926,73453926,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,115463910,112196064,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,5460443,5460443,5933882,5460443,5460443,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,124542414249,18073250605,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,73453926,73453926,67795989,73453926,73453926,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,115463910,112196064,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,5460443,5460443,5933882,5460443,5460443,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,102704460117,14587121316,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,104400062,104400062,97630684,104400062,104400062,110306180,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,70599892,115463910,112196064,155548606,174072210],[3831998,3831998,3831998,3831998,3831998,3778535,3778535,4061226,3778535,3778535,3573176,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5687642,3395806,3507463,2478639,2186703]⟩,
⟨49888,102704460117,12446734469,0,0,0,0,[118645210,118645210,118645210,118645210,118645210,104400062,104400062,109804656,104400062,104400062,118217065,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,73125235,115463911,112196064,156038418,174072210],[3306732,3306732,3306732,3306732,3306732,3778535,3778535,3590614,3778535,3778535,3318720,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5486609,3395806,3507463,2470482,2186703]⟩,
⟨53272,102829040700,15494605172,0,0,0,0,[102741905,102741905,102741905,102741905,102741905,105515182,105515183,97387662,105515183,105515183,110148260,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,70549480,115463911,112196064,155538828,174072210],[3845156,3845156,3845156,3845156,3845156,3739761,3739761,4071499,3739761,3739761,3578667,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5691655,3395806,3507463,2478801,2186703]⟩,
⟨58946,103115440751,18069890469,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,108078747,108078748,105230963,108078748,108078748,115244990,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,72176477,115463911,112196064,155854398,174072210],[3486904,3486904,3486904,3486904,3486904,3650625,3650625,3749644,3650625,3650625,3401936,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5562136,3395806,3507463,2473546,2186703]⟩,
⟨51784,102704460117,12969862798,0,0,0,0,[95993731,95993731,95993731,95993731,95993731,99806624,99806624,92118817,99806624,99806624,106724462,95976096,177943551,177943551,177943551,177943551,95976096,95976096,95976096,95976096,69456522,115463911,113055681,155326839,174072210],[4130426,4130426,4130426,4130426,4130426,3969241,3969241,4315473,3969241,3969241,3697714,4131171,2139944,2139944,2139944,2139944,4131171,4131171,4131171,4131171,5783156,3395806,3477574,2482332,2186703]⟩,
⟨46746,102704460117,10389388376,0,0,0,0,[131707428,131707428,131707428,131707428,131707428,104400062,104400062,120496567,104400062,104400062,125164877,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,75343142,115463910,112196064,156468601,174072210],[2956540,2956540,2956540,2956540,2956540,3778535,3778535,3254895,3778535,3778535,3124185,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5316115,3395806,3507463,2463318,2186703]⟩,
⟨49416,102704460117,12270808535,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,104400062,104400062,100402980,104400062,104400062,112107673,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,71174971,115463910,112196064,155660147,174072210],[3701908,3701908,3701908,3701908,3701908,3778535,3778535,3944031,3778535,3778535,3510537,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5641862,3395806,3507463,2476781,2186703]⟩,
⟨48940,103319181525,12711448917,0,0,0,0,[107928138,107928138,107928138,107928138,107928138,109902430,109902430,101436972,109902430,109902430,112779581,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,71389460,115463910,112196064,155701750,174072210],[3655861,3655861,3655861,3655861,3655861,3587214,3587214,3900320,3587214,3587214,3487174,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5624787,3395806,3507463,2476088,2186703]⟩,
⟨54848,102782237963,15118408326,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,105096251,105096252,107102304,105096252,105096252,116461024,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,72564664,115463910,112196064,155929691,174072210],[3403640,3403640,3403640,3403640,3403640,3754328,3754328,3684576,3754328,3754328,3367888,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5531234,3395806,3507463,2472292,2186703]⟩,
⟨50132,103458811614,12273380846,0,0,0,0,[109405579,109405579,109405579,109405579,109405579,111152258,111152258,102590530,111152258,111152258,113529185,103945026,189289184,189289184,189289184,189289184,103945026,103945026,103945026,103945026,71628752,116214157,117816558,155748162,174072210],[3604490,3604490,3604490,3604490,3604490,3543757,3543757,3851555,3543757,3543757,3461110,3794356,2002909,2002909,2002909,2002909,3794356,3794356,3794356,3794356,5605738,3374800,3329934,2475315,2186703]⟩,
⟨72374,113624916614,29323250478,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,136413246,136413246,125905739,136413246,136413246,128679863,117816680,202924354,214550172,202924354,214550172,117816680,117816680,117816680,117816680,76465209,126324936,125458923,156686236,174072210],[2790530,2790530,2790530,2790530,2790530,2853199,2853199,3103441,2853199,2853199,3025767,3329930,1838221,1742481,1838221,1742481,3329930,3329930,3329930,3329930,5238496,3091704,3115952,2459693,2186703]⟩]
private theorem success : checkAll pk1_30_30_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_0_0 lg mn ≤ 116812775170176439 := by decide +kernel
theorem cert : Cert pk1_30_30_0_0 ![5000000000000,1490000000000,0,0] 116812775170176439 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_0_0 116812775170176439 ≤ 119397548133318681 := by decide +kernel
end pk1_30_30_0_0_v

namespace pk1_30_30_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54895689157,0,0,520961333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![479784449328,0,0,39898300],
![0,0,0,0],
![0,591635448,0,4694114],
![0,0,0,0],
![0,0,0,0],
![352566163035,60673866197,0,546164467],
![0,0,6319598800,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2574005243724,418483205973,63706964438,599417955],
![3492077870854,0,0,1360725149],
![43752279099431,0,0,0],
![0,706296977193,40533087421,0],
![21292518956820,201991393112,27953774652,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942746293283,106210907112,24082229261,461888639]
  | some i => match i.val with
    | 1 => ![440665661629,124158180373,18182001057,406538938]
    | 3 => ![415912303651,124158180373,18182001057,431587658]
    | 4 => ![415912303651,124158180373,18182001057,431587658]
    | 5 => ![757384709966,102634277536,18151980589,666987445]
    | 7 => ![1016492155398,102634277536,18151980589,666987445]
    | 9 => ![775183881286,102662533887,18151980589,666987445]
    | 10 => ![829016935075,102712847446,18178610038,666987445]
    | 12 => ![714835946592,102634277536,18151980589,666987445]
    | 13 => ![1061835660260,102634277536,18151980589,666987445]
    | 15 => ![859358328569,102634277536,18151980589,666987445]
    | 16 => ![672401119112,103811232869,18151980589,666987445]
    | 17 => ![835597395361,102643756042,18151980589,666987445]
    | 18 => ![705163817294,102634277536,18679281194,666984844]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124101548067,18172746208,135946600,2863447,100334165,3946940,[61152837,61152837,61152837,61152837,61152837,79299382,79299382,73191187,79299382,79299382,64753350,78418656,107964386,107964386,107964386,107964386,78418656,78418656,78418656,78418656,60738826,103705392,103936882,154422962,174072210],[6596965,6596965,6596965,6596965,6596965,5042442,5042442,5481358,5042442,5042442,6219658,5103367,3654601,3654601,3654601,3654601,5103367,5103367,5103367,5103367,6644697,3804426,3794640,2497384,2186703]⟩,
⟨66736,124101548067,18172746208,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,77286811,77286811,71333638,77286811,77286811,63546279,76956848,105951815,105951815,105951815,105951815,76956849,76956849,76956849,76956849,60353500,103358206,103936882,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,5181662,5181662,5629231,5181662,5181662,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,124101548067,18172746208,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,77286811,77286811,71333638,77286811,77286811,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,103358207,103936882,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,5181662,5181662,5629231,5181662,5181662,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3819102,3794640,2498629,2186703]⟩,
⟨53888,102587327713,14613105306,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,100586637,100586638,92838748,100586637,100586637,77520718,87986220,129251642,129251642,129251642,129251642,87986220,87986220,87986220,87986220,64814475,103936882,103936882,155213470,174072210],[4247622,4247622,4247622,4247622,4247622,3936267,3936267,4279110,3936267,3936267,5165482,4524205,3010470,3010470,3010470,3010470,4524205,4524205,4524205,4524205,6213383,3794640,3794640,2484220,2186703]⟩,
⟨49888,102587327713,12472110987,0,0,0,0,[125436334,125436334,125436334,125436334,125436334,100586637,100586637,112282502,108644954,108644954,90155649,87986220,150318081,150318081,150318081,150318081,87986220,87986220,87986220,87986220,68847845,103936882,103936882,155995778,174072210],[3116584,3116584,3116584,3116584,3116584,3936267,3936267,3504458,3630937,3630937,4414630,4524205,2565744,2565744,2565744,2565744,4524205,4524205,4524205,4524205,5838406,3794640,3794640,2471192,2186703]⟩,
⟨53272,102615571353,15539607266,0,0,0,0,[95658604,95658604,95658604,95658604,95658604,102033781,102033781,94174423,102033781,102033781,78388666,87986221,130698786,130698786,130698786,130698786,87986221,87986221,87986221,87986221,65091544,103990871,103936882,155267210,174072210],[4144593,4144593,4144593,4144593,4144593,3875091,3875091,4211646,3875091,3875091,5105441,4524205,2978690,2978690,2978690,2978690,4524205,4524205,4524205,4524205,6184937,3792762,3794640,2483325,2186703]⟩,
⟨58946,102665862278,18169386071,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,104054573,104054574,98214122,106410615,106410615,81013741,87986220,135075619,135075619,135075619,135075619,87986220,87986220,87986220,87986220,65929531,104087004,103936882,155429745,174072210],[3863766,3863766,3863766,3863766,3863766,3790547,3790547,4036562,3708627,3708627,4929765,4524205,2882574,2882574,2882574,2882574,4524205,4524205,4524205,4524205,6103299,3789420,3794640,2480618,2186703]⟩,
⟨51784,102587327713,12995997532,0,0,0,0,[88211587,88211587,88211587,88211587,88211587,97127255,97127255,89645832,97127255,97127255,75445899,87986220,125792260,125792260,125792260,125792260,87986220,87986220,87986220,87986220,64152143,103936882,103936882,155085005,174072210],[4512822,4512822,4512822,4512822,4512822,4082507,4082507,4440380,4082507,4082507,5309007,4524205,3106619,3106619,3106619,3106619,4524205,4524205,4524205,4524205,6281381,3794640,3794640,2486359,2186703]⟩,
⟨46746,102587327713,10414640979,0,0,0,0,[131031796,131031796,131031796,131031796,131031796,100586637,100586637,115685148,108644954,108644954,92366755,87986220,154004696,154004696,154004696,154004696,87986220,87986220,87986220,87986220,69553683,103936882,103936882,156132681,174072210],[2971377,2971377,2971377,2971377,2971377,3936267,3936267,3389612,3630937,3630937,4302950,4524205,2504350,2504350,2504350,2504350,4524205,4524205,4524205,4524205,5774337,3794640,3794640,2468912,2186703]⟩,
⟨49416,102587327713,12296038749,0,0,0,0,[106045839,106045839,106045839,106045839,106045839,100586638,100586638,100490985,108644954,108644954,82493291,87986220,137542498,137542498,137542498,137542498,87986220,87986220,87986220,87986220,66401838,103936882,103936882,155521353,174072210],[3721310,3721310,3721310,3721310,3721310,3936267,3936267,3940310,3630937,3630937,4841768,4524205,2828400,2828400,2828400,2828400,4524205,4524205,4524205,4524205,6060428,3794640,3794640,2479092,2186703]⟩,
⟨48940,103763753595,12618973029,0,0,0,0,[82975087,82975087,82975087,82975087,82975087,93677145,93677145,86461474,93677145,93677145,73376641,87986220,122342150,122342150,122342150,122342150,87986220,87986220,87986220,87986220,63491586,106185681,103936882,154956884,174072210],[4813113,4813113,4813113,4813113,4813113,4236763,4236763,4605757,4236763,4236763,5466595,4524205,3203220,3203220,3203220,3203220,4524205,4524205,4524205,4524205,6349196,3716448,3794640,2488493,2186703]⟩,
⟨54848,102596801955,15159719431,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,101072077,101072078,98707940,106945645,106945645,81334634,87986220,135610649,135610649,135610649,135610649,87986220,87986220,87986220,87986220,66031967,103954992,103936882,155449613,174072210],[3829438,3829438,3829438,3829438,3829438,3915745,3915745,4015686,3690023,3690023,4910680,4524205,2870824,2870824,2870824,2870824,4524205,4524205,4524205,4524205,6094001,3794010,3794640,2480287,2186703]⟩,
⟨50132,102587327713,12463458814,0,0,0,0,[87018010,87018010,87018010,87018010,87018010,96340857,96340857,88920008,96340857,96340857,74974245,87986220,125005862,125005862,125005862,125005862,87986220,87986220,87986220,87986220,64001579,103936882,104558419,155055802,174072210],[4573108,4573108,4573108,4573108,4573108,4115751,4115751,4477041,4115751,4115751,5341634,4524205,3128637,3128637,3128637,3128637,4524205,4524205,4524205,4524205,6296838,3794640,3773028,2486845,2186703]⟩,
⟨63174,106162348350,24070288081,0,0,0,0,[116335981,116335981,116335981,116335981,116335981,115657237,115657237,106748504,115657237,115657237,86559549,104172548,144322241,144322241,144322241,144322241,104172548,104172548,104172548,104172548,67699885,109977436,110892768,155773121,174072210],[3371389,3371389,3371389,3371389,3371389,3390393,3390393,3696878,3390393,3390393,4599923,3786445,2679515,2679515,2679515,2679515,3786445,3786445,3786445,3786445,5942605,3584606,3552780,2474900,2186703]⟩]
private theorem success : checkAll pk1_30_30_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_10_0 lg mn ≤ 106508813909055220 := by decide +kernel
theorem cert : Cert pk1_30_30_10_0 ![5000000000000,1490000000000,0,0] 106508813909055220 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_10_0 106508813909055220 ≤ 108983613037416275 := by decide +kernel
end pk1_30_30_10_0_v

namespace pk1_30_30_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,228172272],
![10543246980,16435973876,0,0],
![0,0,0,0],
![0,0,0,444771487],
![570619178338,57106308105,1120084686,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2621342426515,302314579472,65562123438,485921680],
![3492077870854,115765762621,0,1291038340],
![43752279099431,0,0,54360245],
![0,705316591241,41756788402,0],
![21292518956819,202971779064,27684261454,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029059014,104658632886,31062306076,382310165]
  | some i => match i.val with
    | 1 => ![440665661628,113567320850,20572168388,406538938]
    | 3 => ![415912303650,113801825932,20572168388,433499974]
    | 4 => ![415912303650,113801825932,20572168388,433499974]
    | 5 => ![1072235771528,90760361081,20542147920,756065186]
    | 7 => ![1243886488550,90760361081,20542147920,756065186]
    | 9 => ![1001984687923,91035649865,20542147920,756065186]
    | 10 => ![1173516832125,91555585943,20647808454,750603514]
    | 12 => ![985730275349,91561613381,21900050382,699580994]
    | 13 => ![1373969483239,90760361081,20542147920,756065186]
    | 15 => ![1109179153893,90760361081,20542147920,756065186]
    | 16 => ![1004831098014,92278934587,20542147920,756065186]
    | 17 => ![1198454550886,91864579596,20542147920,756065186]
    | 18 => ![1232807278920,92521690790,23436354158,646186398]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113515452820,20561838327,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,74737790,74737790,53275960,75864421,75864421,62445033,75623200,136839670,136839670,136839670,136839670,75623200,75623200,75623200,75623200,60738826,103705392,102812166,154422962,174072210],[5986083,5986083,5986083,5986083,5986083,5358239,5358239,7602357,5280056,5280056,6456640,5296742,2843834,2843834,2843834,2843834,5296742,5296742,5296742,5296742,6644697,3804426,3842185,2497384,2186703]⟩,
⟨66736,113515452820,20561838327,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,72092659,72092659,51418411,73219290,73219290,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358206,102812166,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,5568808,5568808,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3842185,2498629,2186703]⟩,
⟨66736,113515452820,20561838327,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,72092659,72092659,51418411,73219290,73219290,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358206,102812166,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,5568808,5568808,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3842185,2498629,2186703]⟩,
⟨53888,90718752715,17245962911,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,98492310,98492310,81253106,115703589,115703589,80625128,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66542346,103936882,102812166,155548606,174072210],[3831998,3831998,3831998,3831998,3831998,4024802,4024802,4915529,3389096,3389096,4952878,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6047674,3794640,3842185,2478639,2186703]⟩,
⟨49888,90718752715,15043415659,0,0,0,0,[106603833,106603833,106603833,106603833,106603833,98492310,98492310,94134004,134045855,134045855,88995386,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,69214332,103936882,102812166,156066861,174072210],[3701908,3701908,3701908,3701908,3701908,4024802,4024802,4213688,2905188,2905188,4473233,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5805140,3794640,3842185,2470008,2186703]⟩,
⟨53272,90993917661,17989601866,0,0,0,0,[96301306,96301306,96301306,96301306,96301306,100406547,100406547,75981388,108196717,108196717,77199463,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,65448792,104462874,102812166,155336501,174072210],[4117423,4117423,4117423,4117423,4117423,3943880,3943880,5271965,3646523,3646523,5187704,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6148261,3776351,3842185,2482171,2186703]⟩,
⟨58946,91513619847,20637473723,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,103994052,103994052,88853386,126526309,126526309,85563937,78169359,146831634,146831634,146831634,146831634,78169359,78169359,78169359,78169359,68118931,105456311,102905321,155854398,174072210],[3486904,3486904,3486904,3486904,3486904,3792652,3792652,4480406,3086066,3086066,4659138,5120612,2624408,2624408,2624408,2624408,5120612,5120612,5120612,5120612,5904569,3741808,3838247,2473546,2186703]⟩,
⟨51784,91519644574,15465433411,0,0,0,0,[94739065,94739065,94739065,94739065,94739065,104022218,104022218,74761620,106459780,106459780,76406834,82768741,155471013,155471013,155471013,155471013,82768741,82768741,82768741,82768741,65195766,105467828,104413138,155287425,174072210],[4183465,4183465,4183465,4183465,4183465,3791672,3791672,5356342,3706917,3706917,5242534,4825385,2479931,2479931,2479931,2479931,4825385,4825385,4825385,4825385,6174237,3741408,3778080,2482988,2186703]⟩,
⟨46746,90718752715,12973389881,0,0,0,0,[106603833,106603833,106603833,106603833,106603833,98492310,98492310,103895605,138733145,138733145,95338665,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,71239257,103936882,102812166,156459613,174072210],[3701908,3701908,3701908,3701908,3701908,4024802,4024802,3796385,2802253,2802253,4158118,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5636744,3794640,3842185,2463467,2186703]⟩,
⟨49416,90718752715,14852519126,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,98492310,98492310,84025403,119651311,119651311,82426620,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,67117425,103936882,102812166,155660147,174072210],[3701908,3701908,3701908,3701908,3701908,4024802,4024802,4750644,3278562,3278562,4845733,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5995475,3794640,3842185,2476781,2186703]⟩,
⟨48940,92236643094,15016739006,0,0,0,0,[96574877,96574877,96574877,96574877,96574877,107374248,107374248,76194987,108500879,108500879,77338263,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,65493100,105806695,102812166,155345095,174072210],[4105858,4105858,4105858,4105858,4105858,3675121,3675121,5257189,3635947,3635947,5178103,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6143712,3729625,3842185,2482028,2186703]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,105437974,105437974,90724727,129191079,129191079,86779971,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,68507118,105806695,102812166,155929691,174072210],[3403640,3403640,3403640,3403640,3403640,3742446,3742446,4385886,3011800,3011800,4586814,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5869333,3729625,3842185,2472292,2186703]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792,118485792,118485792,118485792,118485792,108508644,108508644,93302609,132861957,132861957,88455129,88292530,165846779,165846779,165846779,165846779,88292530,88292530,88292530,88292530,69041869,107302240,106224002,156033410,174072210],[3311195,3311195,3311195,3311195,3311195,3635677,3635677,4255681,2931186,2931186,4500521,4508734,2307140,2307140,2307140,2307140,4508734,4508734,4508734,4508734,5820794,3677624,3715115,2470565,2186703]⟩,
⟨72374,104610772411,31047174324,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,149274338,149274338,109528162,155966978,155966978,98998810,115591104,216942228,216942228,216942228,216942228,115591104,115591104,115591104,115591104,72407663,114219232,115173299,156686236,174072210],[2790530,2790530,2790530,2790530,2790530,2583126,2583126,3600228,2471671,2471671,4003390,3392245,1722782,1722782,1722782,1722782,3392245,3392245,3392245,3392245,5543732,3437117,3403943,2459693,2186703]⟩]
private theorem success : checkAll pk1_30_30_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_12_0 lg mn ≤ 113292946170890007 := by decide +kernel
theorem cert : Cert pk1_30_30_12_0 ![5000000000000,1490000000000,0,0] 113292946170890007 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_12_0 113292946170890007 ≤ 115874525849326647 := by decide +kernel
end pk1_30_30_12_0_v
end
end Band78A1.Early80

import ProximityPrize.SubmissionLower.Mid80_Profile4
-- Adapted finite validity checks from RKursatV PR #811 (2e8a9191).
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

section Prof_pk2_29_12_4_0
def pk2_29_12_4_0 : Profile := ⟨HS264, ML513, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_29_12_4_0_seedTab (i : ℕ) : Mass := ML514.getD i (fun _ => 0)
private theorem pk2_29_12_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_4_0.cutWeight 0) i k = pk2_29_12_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_12_4_0.cutWeight 0) pk2_29_12_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_12_4_0_seedLimit_eq : pk2_29_12_4_0.seedLimit = (11717568296 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_4_0.cutWeight 0) pk2_29_12_4_0.history pk2_29_12_4_0_seedTab pk2_29_12_4_0_seedRun]; decide +kernel
private def pk2_29_12_4_0_pointTab (i : ℕ) : Mass := ML515.getD i (fun _ => 0)
private theorem pk2_29_12_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_4_0.cutWeight 2) i k = pk2_29_12_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_12_4_0.cutWeight 2) pk2_29_12_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_12_4_0_pointLimit_eq : pk2_29_12_4_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_4_0.cutWeight 2) (fun _ => pk2_29_12_4_0.initialMass) pk2_29_12_4_0_pointTab pk2_29_12_4_0_pointRun]; decide +kernel
theorem pk2_29_12_4_0_valid : pk2_29_12_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_12_4_0 W72 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_12_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_12_4_0
section Prof_pk2_29_12_8_0
def pk2_29_12_8_0 : Profile := ⟨HS357, ML628, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_29_12_8_0_seedTab (i : ℕ) : Mass := ML629.getD i (fun _ => 0)
private theorem pk2_29_12_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_8_0.cutWeight 0) i k = pk2_29_12_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_12_8_0.cutWeight 0) pk2_29_12_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_12_8_0_seedLimit_eq : pk2_29_12_8_0.seedLimit = (13994707225 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_8_0.cutWeight 0) pk2_29_12_8_0.history pk2_29_12_8_0_seedTab pk2_29_12_8_0_seedRun]; decide +kernel
private def pk2_29_12_8_0_pointTab (i : ℕ) : Mass := ML630.getD i (fun _ => 0)
private theorem pk2_29_12_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_8_0.cutWeight 2) i k = pk2_29_12_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_12_8_0.cutWeight 2) pk2_29_12_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_12_8_0_pointLimit_eq : pk2_29_12_8_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_8_0.cutWeight 2) (fun _ => pk2_29_12_8_0.initialMass) pk2_29_12_8_0_pointTab pk2_29_12_8_0_pointRun]; decide +kernel
theorem pk2_29_12_8_0_valid : pk2_29_12_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_12_8_0 W63 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_12_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_12_8_0
section Prof_pk2_29_13_12_0
def pk2_29_13_12_0 : Profile := ⟨HS77, ML211, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_29_13_12_0_seedTab (i : ℕ) : Mass := ML212.getD i (fun _ => 0)
private theorem pk2_29_13_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_12_0.cutWeight 0) i k = pk2_29_13_12_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_12_0.cutWeight 0) pk2_29_13_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_12_0_seedLimit_eq : pk2_29_13_12_0.seedLimit = (11617905431 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_12_0.cutWeight 0) pk2_29_13_12_0.history pk2_29_13_12_0_seedTab pk2_29_13_12_0_seedRun]; decide +kernel
private def pk2_29_13_12_0_pointTab (i : ℕ) : Mass := ML213.getD i (fun _ => 0)
private theorem pk2_29_13_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_12_0.cutWeight 2) i k = pk2_29_13_12_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_12_0.cutWeight 2) pk2_29_13_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_12_0_pointLimit_eq : pk2_29_13_12_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_12_0.cutWeight 2) (fun _ => pk2_29_13_12_0.initialMass) pk2_29_13_12_0_pointTab pk2_29_13_12_0_pointRun]; decide +kernel
theorem pk2_29_13_12_0_valid : pk2_29_13_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_13_12_0 W39 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_13_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_13_12_0
section Prof_pk2_29_13_13_0
def pk2_29_13_13_0 : Profile := ⟨HS171, ML211, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_29_13_13_0_seedTab (i : ℕ) : Mass := ML212.getD i (fun _ => 0)
private theorem pk2_29_13_13_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_13_0.cutWeight 0) i k = pk2_29_13_13_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_13_0.cutWeight 0) pk2_29_13_13_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_13_0_seedLimit_eq : pk2_29_13_13_0.seedLimit = (11617905431 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_13_0.cutWeight 0) pk2_29_13_13_0.history pk2_29_13_13_0_seedTab pk2_29_13_13_0_seedRun]; decide +kernel
private def pk2_29_13_13_0_pointTab (i : ℕ) : Mass := ML213.getD i (fun _ => 0)
private theorem pk2_29_13_13_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_13_0.cutWeight 2) i k = pk2_29_13_13_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_13_0.cutWeight 2) pk2_29_13_13_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_13_0_pointLimit_eq : pk2_29_13_13_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_13_0.cutWeight 2) (fun _ => pk2_29_13_13_0.initialMass) pk2_29_13_13_0_pointTab pk2_29_13_13_0_pointRun]; decide +kernel
theorem pk2_29_13_13_0_valid : pk2_29_13_13_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_13_13_0 W39 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_13_13_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_13_13_0
section Prof_pk2_29_13_5_0
def pk2_29_13_5_0 : Profile := ⟨HS265, ML516, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_29_13_5_0_seedTab (i : ℕ) : Mass := ML514.getD i (fun _ => 0)
private theorem pk2_29_13_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_5_0.cutWeight 0) i k = pk2_29_13_5_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_5_0.cutWeight 0) pk2_29_13_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_5_0_seedLimit_eq : pk2_29_13_5_0.seedLimit = (11698579256 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_5_0.cutWeight 0) pk2_29_13_5_0.history pk2_29_13_5_0_seedTab pk2_29_13_5_0_seedRun]; decide +kernel
private def pk2_29_13_5_0_pointTab (i : ℕ) : Mass := ML515.getD i (fun _ => 0)
private theorem pk2_29_13_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_5_0.cutWeight 2) i k = pk2_29_13_5_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_5_0.cutWeight 2) pk2_29_13_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_5_0_pointLimit_eq : pk2_29_13_5_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_5_0.cutWeight 2) (fun _ => pk2_29_13_5_0.initialMass) pk2_29_13_5_0_pointTab pk2_29_13_5_0_pointRun]; decide +kernel
theorem pk2_29_13_5_0_valid : pk2_29_13_5_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_13_5_0 W72 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_13_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_13_5_0
section Prof_pk2_29_13_8_0
def pk2_29_13_8_0 : Profile := ⟨HS358, ML631, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_29_13_8_0_seedTab (i : ℕ) : Mass := ML629.getD i (fun _ => 0)
private theorem pk2_29_13_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_8_0.cutWeight 0) i k = pk2_29_13_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_8_0.cutWeight 0) pk2_29_13_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_8_0_seedLimit_eq : pk2_29_13_8_0.seedLimit = (13975718185 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_8_0.cutWeight 0) pk2_29_13_8_0.history pk2_29_13_8_0_seedTab pk2_29_13_8_0_seedRun]; decide +kernel
private def pk2_29_13_8_0_pointTab (i : ℕ) : Mass := ML630.getD i (fun _ => 0)
private theorem pk2_29_13_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_8_0.cutWeight 2) i k = pk2_29_13_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_8_0.cutWeight 2) pk2_29_13_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_8_0_pointLimit_eq : pk2_29_13_8_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_8_0.cutWeight 2) (fun _ => pk2_29_13_8_0.initialMass) pk2_29_13_8_0_pointTab pk2_29_13_8_0_pointRun]; decide +kernel
theorem pk2_29_13_8_0_valid : pk2_29_13_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_13_8_0 W45 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_13_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_13_8_0
section Prof_pk2_29_16_0_0
def pk2_29_16_0_0 : Profile := ⟨HS78, ML214, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_29_16_0_0_seedTab (i : ℕ) : Mass := ML215.getD i (fun _ => 0)
private theorem pk2_29_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_0_0.cutWeight 0) i k = pk2_29_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_16_0_0.cutWeight 0) pk2_29_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_16_0_0_seedLimit_eq : pk2_29_16_0_0.seedLimit = (15699762884 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_0_0.cutWeight 0) pk2_29_16_0_0.history pk2_29_16_0_0_seedTab pk2_29_16_0_0_seedRun]; decide +kernel
private def pk2_29_16_0_0_pointTab (i : ℕ) : Mass := ML216.getD i (fun _ => 0)
private theorem pk2_29_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_0_0.cutWeight 2) i k = pk2_29_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_16_0_0.cutWeight 2) pk2_29_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_16_0_0_pointLimit_eq : pk2_29_16_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_0_0.cutWeight 2) (fun _ => pk2_29_16_0_0.initialMass) pk2_29_16_0_0_pointTab pk2_29_16_0_0_pointRun]; decide +kernel
theorem pk2_29_16_0_0_valid : pk2_29_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_16_0_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_16_0_0
section Prof_pk2_29_16_16_0
def pk2_29_16_16_0 : Profile := ⟨HS172, ML389, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_29_16_16_0_seedTab (i : ℕ) : Mass := ML390.getD i (fun _ => 0)
private theorem pk2_29_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_16_0.cutWeight 0) i k = pk2_29_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_16_16_0.cutWeight 0) pk2_29_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_16_16_0_seedLimit_eq : pk2_29_16_16_0.seedLimit = (15673473512 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_16_0.cutWeight 0) pk2_29_16_16_0.history pk2_29_16_16_0_seedTab pk2_29_16_16_0_seedRun]; decide +kernel
private def pk2_29_16_16_0_pointTab (i : ℕ) : Mass := ML391.getD i (fun _ => 0)
private theorem pk2_29_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_16_0.cutWeight 2) i k = pk2_29_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_16_16_0.cutWeight 2) pk2_29_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_16_16_0_pointLimit_eq : pk2_29_16_16_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_16_0.cutWeight 2) (fun _ => pk2_29_16_16_0.initialMass) pk2_29_16_16_0_pointTab pk2_29_16_16_0_pointRun]; decide +kernel
theorem pk2_29_16_16_0_valid : pk2_29_16_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_16_16_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_16_16_0
section Prof_pk2_29_17_0_0
def pk2_29_17_0_0 : Profile := ⟨HS266, ML217, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_29_17_0_0_seedTab (i : ℕ) : Mass := ML215.getD i (fun _ => 0)
private theorem pk2_29_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_0_0.cutWeight 0) i k = pk2_29_17_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_17_0_0.cutWeight 0) pk2_29_17_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_17_0_0_seedLimit_eq : pk2_29_17_0_0.seedLimit = (15642795764 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_0_0.cutWeight 0) pk2_29_17_0_0.history pk2_29_17_0_0_seedTab pk2_29_17_0_0_seedRun]; decide +kernel
private def pk2_29_17_0_0_pointTab (i : ℕ) : Mass := ML216.getD i (fun _ => 0)
private theorem pk2_29_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_0_0.cutWeight 2) i k = pk2_29_17_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_17_0_0.cutWeight 2) pk2_29_17_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_17_0_0_pointLimit_eq : pk2_29_17_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_0_0.cutWeight 2) (fun _ => pk2_29_17_0_0.initialMass) pk2_29_17_0_0_pointTab pk2_29_17_0_0_pointRun]; decide +kernel
theorem pk2_29_17_0_0_valid : pk2_29_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_17_0_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_17_0_0
section Prof_pk2_29_17_16_0
def pk2_29_17_16_0 : Profile := ⟨HS359, ML632, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_29_17_16_0_seedTab (i : ℕ) : Mass := ML390.getD i (fun _ => 0)
private theorem pk2_29_17_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_16_0.cutWeight 0) i k = pk2_29_17_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_17_16_0.cutWeight 0) pk2_29_17_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_17_16_0_seedLimit_eq : pk2_29_17_16_0.seedLimit = (15616506392 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_16_0.cutWeight 0) pk2_29_17_16_0.history pk2_29_17_16_0_seedTab pk2_29_17_16_0_seedRun]; decide +kernel
private def pk2_29_17_16_0_pointTab (i : ℕ) : Mass := ML391.getD i (fun _ => 0)
private theorem pk2_29_17_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_16_0.cutWeight 2) i k = pk2_29_17_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_17_16_0.cutWeight 2) pk2_29_17_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_17_16_0_pointLimit_eq : pk2_29_17_16_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_16_0.cutWeight 2) (fun _ => pk2_29_17_16_0.initialMass) pk2_29_17_16_0_pointTab pk2_29_17_16_0_pointRun]; decide +kernel
theorem pk2_29_17_16_0_valid : pk2_29_17_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_17_16_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_17_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_17_16_0
section Prof_pk2_29_17_1_0
def pk2_29_17_1_0 : Profile := ⟨HS79, ML217, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_29_17_1_0_seedTab (i : ℕ) : Mass := ML215.getD i (fun _ => 0)
private theorem pk2_29_17_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_1_0.cutWeight 0) i k = pk2_29_17_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_17_1_0.cutWeight 0) pk2_29_17_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_17_1_0_seedLimit_eq : pk2_29_17_1_0.seedLimit = (15642795764 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_1_0.cutWeight 0) pk2_29_17_1_0.history pk2_29_17_1_0_seedTab pk2_29_17_1_0_seedRun]; decide +kernel
private def pk2_29_17_1_0_pointTab (i : ℕ) : Mass := ML216.getD i (fun _ => 0)
private theorem pk2_29_17_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_1_0.cutWeight 2) i k = pk2_29_17_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_17_1_0.cutWeight 2) pk2_29_17_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_17_1_0_pointLimit_eq : pk2_29_17_1_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_1_0.cutWeight 2) (fun _ => pk2_29_17_1_0.initialMass) pk2_29_17_1_0_pointTab pk2_29_17_1_0_pointRun]; decide +kernel
theorem pk2_29_17_1_0_valid : pk2_29_17_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_17_1_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_17_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_17_1_0
section Prof_pk2_29_1_0_0
def pk2_29_1_0_0 : Profile := ⟨HS173, ML392, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_29_1_0_0_seedTab (i : ℕ) : Mass := ML209.getD i (fun _ => 0)
private theorem pk2_29_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_0_0.cutWeight 0) i k = pk2_29_1_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_1_0_0.cutWeight 0) pk2_29_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_1_0_0_seedLimit_eq : pk2_29_1_0_0.seedLimit = (15670191692 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_0_0.cutWeight 0) pk2_29_1_0_0.history pk2_29_1_0_0_seedTab pk2_29_1_0_0_seedRun]; decide +kernel
private def pk2_29_1_0_0_pointTab (i : ℕ) : Mass := ML210.getD i (fun _ => 0)
private theorem pk2_29_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_0_0.cutWeight 2) i k = pk2_29_1_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_1_0_0.cutWeight 2) pk2_29_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_1_0_0_pointLimit_eq : pk2_29_1_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_0_0.cutWeight 2) (fun _ => pk2_29_1_0_0.initialMass) pk2_29_1_0_0_pointTab pk2_29_1_0_0_pointRun]; decide +kernel
theorem pk2_29_1_0_0_valid : pk2_29_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_1_0_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_1_0_0
section Prof_pk2_29_1_1_0
def pk2_29_1_1_0 : Profile := ⟨HS267, ML392, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_29_1_1_0_seedTab (i : ℕ) : Mass := ML209.getD i (fun _ => 0)
private theorem pk2_29_1_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_1_0.cutWeight 0) i k = pk2_29_1_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_1_1_0.cutWeight 0) pk2_29_1_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_1_1_0_seedLimit_eq : pk2_29_1_1_0.seedLimit = (15670191692 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_1_0.cutWeight 0) pk2_29_1_1_0.history pk2_29_1_1_0_seedTab pk2_29_1_1_0_seedRun]; decide +kernel
private def pk2_29_1_1_0_pointTab (i : ℕ) : Mass := ML210.getD i (fun _ => 0)
private theorem pk2_29_1_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_1_0.cutWeight 2) i k = pk2_29_1_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_1_1_0.cutWeight 2) pk2_29_1_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_1_1_0_pointLimit_eq : pk2_29_1_1_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_1_0.cutWeight 2) (fun _ => pk2_29_1_1_0.initialMass) pk2_29_1_1_0_pointTab pk2_29_1_1_0_pointRun]; decide +kernel
theorem pk2_29_1_1_0_valid : pk2_29_1_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_1_1_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_1_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_1_1_0
section Prof_pk2_29_21_0_0
def pk2_29_21_0_0 : Profile := ⟨HS360, ML633, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_29_21_0_0_seedTab (i : ℕ) : Mass := ML634.getD i (fun _ => 0)
private theorem pk2_29_21_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_0_0.cutWeight 0) i k = pk2_29_21_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_21_0_0.cutWeight 0) pk2_29_21_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_21_0_0_seedLimit_eq : pk2_29_21_0_0.seedLimit = (14051528404 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_0_0.cutWeight 0) pk2_29_21_0_0.history pk2_29_21_0_0_seedTab pk2_29_21_0_0_seedRun]; decide +kernel
private def pk2_29_21_0_0_pointTab (i : ℕ) : Mass := ML635.getD i (fun _ => 0)
private theorem pk2_29_21_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_0_0.cutWeight 2) i k = pk2_29_21_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_21_0_0.cutWeight 2) pk2_29_21_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_21_0_0_pointLimit_eq : pk2_29_21_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_0_0.cutWeight 2) (fun _ => pk2_29_21_0_0.initialMass) pk2_29_21_0_0_pointTab pk2_29_21_0_0_pointRun]; decide +kernel
theorem pk2_29_21_0_0_valid : pk2_29_21_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_21_0_0 W46 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_21_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_21_0_0
section Prof_pk2_29_21_5_0
def pk2_29_21_5_0 : Profile := ⟨HS80, ML218, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_29_21_5_0_seedTab (i : ℕ) : Mass := ML203.getD i (fun _ => 0)
private theorem pk2_29_21_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_5_0.cutWeight 0) i k = pk2_29_21_5_0_seedTab i k := running_eq_table_fast 25 (pk2_29_21_5_0.cutWeight 0) pk2_29_21_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_21_5_0_seedLimit_eq : pk2_29_21_5_0.seedLimit = (11712838994 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_5_0.cutWeight 0) pk2_29_21_5_0.history pk2_29_21_5_0_seedTab pk2_29_21_5_0_seedRun]; decide +kernel
private def pk2_29_21_5_0_pointTab (i : ℕ) : Mass := ML204.getD i (fun _ => 0)
private theorem pk2_29_21_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_5_0.cutWeight 2) i k = pk2_29_21_5_0_pointTab i k := running_eq_table_fast 25 (pk2_29_21_5_0.cutWeight 2) pk2_29_21_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_21_5_0_pointLimit_eq : pk2_29_21_5_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_5_0.cutWeight 2) (fun _ => pk2_29_21_5_0.initialMass) pk2_29_21_5_0_pointTab pk2_29_21_5_0_pointRun]; decide +kernel
theorem pk2_29_21_5_0_valid : pk2_29_21_5_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_21_5_0 W38 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_21_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_21_5_0
section Prof_pk2_29_24_0_0
def pk2_29_24_0_0 : Profile := ⟨HS174, ML393, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_29_24_0_0_seedTab (i : ℕ) : Mass := ML220.getD i (fun _ => 0)
private theorem pk2_29_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_0_0.cutWeight 0) i k = pk2_29_24_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_0_0.cutWeight 0) pk2_29_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_0_0_seedLimit_eq : pk2_29_24_0_0.seedLimit = (15672530222 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_0_0.cutWeight 0) pk2_29_24_0_0.history pk2_29_24_0_0_seedTab pk2_29_24_0_0_seedRun]; decide +kernel
private def pk2_29_24_0_0_pointTab (i : ℕ) : Mass := ML221.getD i (fun _ => 0)
private theorem pk2_29_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_0_0.cutWeight 2) i k = pk2_29_24_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_0_0.cutWeight 2) pk2_29_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_0_0_pointLimit_eq : pk2_29_24_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_0_0.cutWeight 2) (fun _ => pk2_29_24_0_0.initialMass) pk2_29_24_0_0_pointTab pk2_29_24_0_0_pointRun]; decide +kernel
theorem pk2_29_24_0_0_valid : pk2_29_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_24_0_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_24_0_0
section Prof_pk2_29_24_16_0
def pk2_29_24_16_0 : Profile := ⟨HS268, ML517, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_29_24_16_0_seedTab (i : ℕ) : Mass := ML223.getD i (fun _ => 0)
private theorem pk2_29_24_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_16_0.cutWeight 0) i k = pk2_29_24_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_16_0.cutWeight 0) pk2_29_24_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_16_0_seedLimit_eq : pk2_29_24_16_0.seedLimit = (15646017746 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_16_0.cutWeight 0) pk2_29_24_16_0.history pk2_29_24_16_0_seedTab pk2_29_24_16_0_seedRun]; decide +kernel
private def pk2_29_24_16_0_pointTab (i : ℕ) : Mass := ML224.getD i (fun _ => 0)
private theorem pk2_29_24_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_16_0.cutWeight 2) i k = pk2_29_24_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_16_0.cutWeight 2) pk2_29_24_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_16_0_pointLimit_eq : pk2_29_24_16_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_16_0.cutWeight 2) (fun _ => pk2_29_24_16_0.initialMass) pk2_29_24_16_0_pointTab pk2_29_24_16_0_pointRun]; decide +kernel
theorem pk2_29_24_16_0_valid : pk2_29_24_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_24_16_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_24_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_24_16_0
section Prof_pk2_29_24_24_0
def pk2_29_24_24_0 : Profile := ⟨HS361, ML636, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_29_24_24_0_seedTab (i : ℕ) : Mass := ML223.getD i (fun _ => 0)
private theorem pk2_29_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_24_0.cutWeight 0) i k = pk2_29_24_24_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_24_0.cutWeight 0) pk2_29_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_24_0_seedLimit_eq : pk2_29_24_24_0.seedLimit = (15620837750 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_24_0.cutWeight 0) pk2_29_24_24_0.history pk2_29_24_24_0_seedTab pk2_29_24_24_0_seedRun]; decide +kernel
private def pk2_29_24_24_0_pointTab (i : ℕ) : Mass := ML224.getD i (fun _ => 0)
private theorem pk2_29_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_24_0.cutWeight 2) i k = pk2_29_24_24_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_24_0.cutWeight 2) pk2_29_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_24_0_pointLimit_eq : pk2_29_24_24_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_24_0.cutWeight 2) (fun _ => pk2_29_24_24_0.initialMass) pk2_29_24_24_0_pointTab pk2_29_24_24_0_pointRun]; decide +kernel
theorem pk2_29_24_24_0_valid : pk2_29_24_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_24_24_0 W42 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_24_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_24_24_0
section Prof_pk2_29_24_8_0
def pk2_29_24_8_0 : Profile := ⟨HS81, ML219, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_29_24_8_0_seedTab (i : ℕ) : Mass := ML220.getD i (fun _ => 0)
private theorem pk2_29_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_8_0.cutWeight 0) i k = pk2_29_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_8_0.cutWeight 0) pk2_29_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_8_0_seedLimit_eq : pk2_29_24_8_0.seedLimit = (15635209181 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_8_0.cutWeight 0) pk2_29_24_8_0.history pk2_29_24_8_0_seedTab pk2_29_24_8_0_seedRun]; decide +kernel
private def pk2_29_24_8_0_pointTab (i : ℕ) : Mass := ML221.getD i (fun _ => 0)
private theorem pk2_29_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_8_0.cutWeight 2) i k = pk2_29_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_8_0.cutWeight 2) pk2_29_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_8_0_pointLimit_eq : pk2_29_24_8_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_8_0.cutWeight 2) (fun _ => pk2_29_24_8_0.initialMass) pk2_29_24_8_0_pointTab pk2_29_24_8_0_pointRun]; decide +kernel
theorem pk2_29_24_8_0_valid : pk2_29_24_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_24_8_0 W41 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_24_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_24_8_0
section Prof_pk2_29_25_0_0
def pk2_29_25_0_0 : Profile := ⟨HS175, ML394, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_29_25_0_0_seedTab (i : ℕ) : Mass := ML220.getD i (fun _ => 0)
private theorem pk2_29_25_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_0_0.cutWeight 0) i k = pk2_29_25_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_0_0.cutWeight 0) pk2_29_25_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_0_0_seedLimit_eq : pk2_29_25_0_0.seedLimit = (15615563102 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_0_0.cutWeight 0) pk2_29_25_0_0.history pk2_29_25_0_0_seedTab pk2_29_25_0_0_seedRun]; decide +kernel
private def pk2_29_25_0_0_pointTab (i : ℕ) : Mass := ML221.getD i (fun _ => 0)
private theorem pk2_29_25_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_0_0.cutWeight 2) i k = pk2_29_25_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_0_0.cutWeight 2) pk2_29_25_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_0_0_pointLimit_eq : pk2_29_25_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_0_0.cutWeight 2) (fun _ => pk2_29_25_0_0.initialMass) pk2_29_25_0_0_pointTab pk2_29_25_0_0_pointRun]; decide +kernel
theorem pk2_29_25_0_0_valid : pk2_29_25_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_0_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_0_0
section Prof_pk2_29_25_16_0
def pk2_29_25_16_0 : Profile := ⟨HS269, ML518, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_29_25_16_0_seedTab (i : ℕ) : Mass := ML223.getD i (fun _ => 0)
private theorem pk2_29_25_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_16_0.cutWeight 0) i k = pk2_29_25_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_16_0.cutWeight 0) pk2_29_25_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_16_0_seedLimit_eq : pk2_29_25_16_0.seedLimit = (15589050626 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_16_0.cutWeight 0) pk2_29_25_16_0.history pk2_29_25_16_0_seedTab pk2_29_25_16_0_seedRun]; decide +kernel
private def pk2_29_25_16_0_pointTab (i : ℕ) : Mass := ML224.getD i (fun _ => 0)
private theorem pk2_29_25_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_16_0.cutWeight 2) i k = pk2_29_25_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_16_0.cutWeight 2) pk2_29_25_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_16_0_pointLimit_eq : pk2_29_25_16_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_16_0.cutWeight 2) (fun _ => pk2_29_25_16_0.initialMass) pk2_29_25_16_0_pointTab pk2_29_25_16_0_pointRun]; decide +kernel
theorem pk2_29_25_16_0_valid : pk2_29_25_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_16_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_16_0
section Prof_pk2_29_25_1_0
def pk2_29_25_1_0 : Profile := ⟨HS362, ML394, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_29_25_1_0_seedTab (i : ℕ) : Mass := ML220.getD i (fun _ => 0)
private theorem pk2_29_25_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_1_0.cutWeight 0) i k = pk2_29_25_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_1_0.cutWeight 0) pk2_29_25_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_1_0_seedLimit_eq : pk2_29_25_1_0.seedLimit = (15615563102 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_1_0.cutWeight 0) pk2_29_25_1_0.history pk2_29_25_1_0_seedTab pk2_29_25_1_0_seedRun]; decide +kernel
private def pk2_29_25_1_0_pointTab (i : ℕ) : Mass := ML221.getD i (fun _ => 0)
private theorem pk2_29_25_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_1_0.cutWeight 2) i k = pk2_29_25_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_1_0.cutWeight 2) pk2_29_25_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_1_0_pointLimit_eq : pk2_29_25_1_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_1_0.cutWeight 2) (fun _ => pk2_29_25_1_0.initialMass) pk2_29_25_1_0_pointTab pk2_29_25_1_0_pointRun]; decide +kernel
theorem pk2_29_25_1_0_valid : pk2_29_25_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_1_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_1_0
section Prof_pk2_29_25_24_0
def pk2_29_25_24_0 : Profile := ⟨HS82, ML222, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_29_25_24_0_seedTab (i : ℕ) : Mass := ML223.getD i (fun _ => 0)
private theorem pk2_29_25_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_24_0.cutWeight 0) i k = pk2_29_25_24_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_24_0.cutWeight 0) pk2_29_25_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_24_0_seedLimit_eq : pk2_29_25_24_0.seedLimit = (15563870630 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_24_0.cutWeight 0) pk2_29_25_24_0.history pk2_29_25_24_0_seedTab pk2_29_25_24_0_seedRun]; decide +kernel
private def pk2_29_25_24_0_pointTab (i : ℕ) : Mass := ML224.getD i (fun _ => 0)
private theorem pk2_29_25_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_24_0.cutWeight 2) i k = pk2_29_25_24_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_24_0.cutWeight 2) pk2_29_25_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_24_0_pointLimit_eq : pk2_29_25_24_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_24_0.cutWeight 2) (fun _ => pk2_29_25_24_0.initialMass) pk2_29_25_24_0_pointTab pk2_29_25_24_0_pointRun]; decide +kernel
theorem pk2_29_25_24_0_valid : pk2_29_25_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_24_0 W42 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_24_0
section Prof_pk2_29_25_25_0
def pk2_29_25_25_0 : Profile := ⟨HS176, ML222, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_29_25_25_0_seedTab (i : ℕ) : Mass := ML223.getD i (fun _ => 0)
private theorem pk2_29_25_25_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_25_0.cutWeight 0) i k = pk2_29_25_25_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_25_0.cutWeight 0) pk2_29_25_25_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_25_0_seedLimit_eq : pk2_29_25_25_0.seedLimit = (15563870630 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_25_0.cutWeight 0) pk2_29_25_25_0.history pk2_29_25_25_0_seedTab pk2_29_25_25_0_seedRun]; decide +kernel
private def pk2_29_25_25_0_pointTab (i : ℕ) : Mass := ML224.getD i (fun _ => 0)
private theorem pk2_29_25_25_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_25_0.cutWeight 2) i k = pk2_29_25_25_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_25_0.cutWeight 2) pk2_29_25_25_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_25_0_pointLimit_eq : pk2_29_25_25_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_25_0.cutWeight 2) (fun _ => pk2_29_25_25_0.initialMass) pk2_29_25_25_0_pointTab pk2_29_25_25_0_pointRun]; decide +kernel
theorem pk2_29_25_25_0_valid : pk2_29_25_25_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_25_0 W42 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_25_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_25_0
section Prof_pk2_29_25_8_0
def pk2_29_25_8_0 : Profile := ⟨HS270, ML519, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_29_25_8_0_seedTab (i : ℕ) : Mass := ML220.getD i (fun _ => 0)
private theorem pk2_29_25_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_8_0.cutWeight 0) i k = pk2_29_25_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_8_0.cutWeight 0) pk2_29_25_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_8_0_seedLimit_eq : pk2_29_25_8_0.seedLimit = (15578242061 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_8_0.cutWeight 0) pk2_29_25_8_0.history pk2_29_25_8_0_seedTab pk2_29_25_8_0_seedRun]; decide +kernel
private def pk2_29_25_8_0_pointTab (i : ℕ) : Mass := ML221.getD i (fun _ => 0)
private theorem pk2_29_25_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_8_0.cutWeight 2) i k = pk2_29_25_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_8_0.cutWeight 2) pk2_29_25_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_8_0_pointLimit_eq : pk2_29_25_8_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_8_0.cutWeight 2) (fun _ => pk2_29_25_8_0.initialMass) pk2_29_25_8_0_pointTab pk2_29_25_8_0_pointRun]; decide +kernel
theorem pk2_29_25_8_0_valid : pk2_29_25_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_8_0 W41 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_8_0
section Prof_pk2_29_28_12_0
def pk2_29_28_12_0 : Profile := ⟨HS363, ML637, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_29_28_12_0_seedTab (i : ℕ) : Mass := ML206.getD i (fun _ => 0)
private theorem pk2_29_28_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_12_0.cutWeight 0) i k = pk2_29_28_12_0_seedTab i k := running_eq_table_fast 25 (pk2_29_28_12_0.cutWeight 0) pk2_29_28_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_28_12_0_seedLimit_eq : pk2_29_28_12_0.seedLimit = (11630328299 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_12_0.cutWeight 0) pk2_29_28_12_0.history pk2_29_28_12_0_seedTab pk2_29_28_12_0_seedRun]; decide +kernel
private def pk2_29_28_12_0_pointTab (i : ℕ) : Mass := ML207.getD i (fun _ => 0)
private theorem pk2_29_28_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_12_0.cutWeight 2) i k = pk2_29_28_12_0_pointTab i k := running_eq_table_fast 25 (pk2_29_28_12_0.cutWeight 2) pk2_29_28_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_28_12_0_pointLimit_eq : pk2_29_28_12_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_12_0.cutWeight 2) (fun _ => pk2_29_28_12_0.initialMass) pk2_29_28_12_0_pointTab pk2_29_28_12_0_pointRun]; decide +kernel
theorem pk2_29_28_12_0_valid : pk2_29_28_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_28_12_0 W39 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_28_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_28_12_0
section Prof_pk2_29_28_4_0
def pk2_29_28_4_0 : Profile := ⟨HS83, ML225, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_29_28_4_0_seedTab (i : ℕ) : Mass := ML226.getD i (fun _ => 0)
private theorem pk2_29_28_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_4_0.cutWeight 0) i k = pk2_29_28_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_28_4_0.cutWeight 0) pk2_29_28_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_28_4_0_seedLimit_eq : pk2_29_28_4_0.seedLimit = (11691201668 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_4_0.cutWeight 0) pk2_29_28_4_0.history pk2_29_28_4_0_seedTab pk2_29_28_4_0_seedRun]; decide +kernel
private def pk2_29_28_4_0_pointTab (i : ℕ) : Mass := ML227.getD i (fun _ => 0)
private theorem pk2_29_28_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_4_0.cutWeight 2) i k = pk2_29_28_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_28_4_0.cutWeight 2) pk2_29_28_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_28_4_0_pointLimit_eq : pk2_29_28_4_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_4_0.cutWeight 2) (fun _ => pk2_29_28_4_0.initialMass) pk2_29_28_4_0_pointTab pk2_29_28_4_0_pointRun]; decide +kernel
theorem pk2_29_28_4_0_valid : pk2_29_28_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_28_4_0 W43 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_28_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_28_4_0
section Prof_pk2_29_28_8_0
def pk2_29_28_8_0 : Profile := ⟨HS177, ML395, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_29_28_8_0_seedTab (i : ℕ) : Mass := ML236.getD i (fun _ => 0)
private theorem pk2_29_28_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_8_0.cutWeight 0) i k = pk2_29_28_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_28_8_0.cutWeight 0) pk2_29_28_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_28_8_0_seedLimit_eq : pk2_29_28_8_0.seedLimit = (13988141053 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_8_0.cutWeight 0) pk2_29_28_8_0.history pk2_29_28_8_0_seedTab pk2_29_28_8_0_seedRun]; decide +kernel
private def pk2_29_28_8_0_pointTab (i : ℕ) : Mass := ML237.getD i (fun _ => 0)
private theorem pk2_29_28_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_8_0.cutWeight 2) i k = pk2_29_28_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_28_8_0.cutWeight 2) pk2_29_28_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_28_8_0_pointLimit_eq : pk2_29_28_8_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_8_0.cutWeight 2) (fun _ => pk2_29_28_8_0.initialMass) pk2_29_28_8_0_pointTab pk2_29_28_8_0_pointRun]; decide +kernel
theorem pk2_29_28_8_0_valid : pk2_29_28_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_28_8_0 W63 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_28_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_28_8_0
section Prof_pk2_29_29_0_0
def pk2_29_29_0_0 : Profile := ⟨HS271, ML520, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_29_29_0_0_seedTab (i : ℕ) : Mass := ML521.getD i (fun _ => 0)
private theorem pk2_29_29_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_0_0.cutWeight 0) i k = pk2_29_29_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_0_0.cutWeight 0) pk2_29_29_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_0_0_seedLimit_eq : pk2_29_29_0_0.seedLimit = (14011737310 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_0_0.cutWeight 0) pk2_29_29_0_0.history pk2_29_29_0_0_seedTab pk2_29_29_0_0_seedRun]; decide +kernel
private def pk2_29_29_0_0_pointTab (i : ℕ) : Mass := ML522.getD i (fun _ => 0)
private theorem pk2_29_29_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_0_0.cutWeight 2) i k = pk2_29_29_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_0_0.cutWeight 2) pk2_29_29_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_0_0_pointLimit_eq : pk2_29_29_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_0_0.cutWeight 2) (fun _ => pk2_29_29_0_0.initialMass) pk2_29_29_0_0_pointTab pk2_29_29_0_0_pointRun]; decide +kernel
theorem pk2_29_29_0_0_valid : pk2_29_29_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_0_0 W46 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_0_0
section Prof_pk2_29_29_12_0
def pk2_29_29_12_0 : Profile := ⟨HS364, ML228, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_29_29_12_0_seedTab (i : ℕ) : Mass := ML206.getD i (fun _ => 0)
private theorem pk2_29_29_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_12_0.cutWeight 0) i k = pk2_29_29_12_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_12_0.cutWeight 0) pk2_29_29_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_12_0_seedLimit_eq : pk2_29_29_12_0.seedLimit = (11611339259 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_12_0.cutWeight 0) pk2_29_29_12_0.history pk2_29_29_12_0_seedTab pk2_29_29_12_0_seedRun]; decide +kernel
private def pk2_29_29_12_0_pointTab (i : ℕ) : Mass := ML207.getD i (fun _ => 0)
private theorem pk2_29_29_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_12_0.cutWeight 2) i k = pk2_29_29_12_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_12_0.cutWeight 2) pk2_29_29_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_12_0_pointLimit_eq : pk2_29_29_12_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_12_0.cutWeight 2) (fun _ => pk2_29_29_12_0.initialMass) pk2_29_29_12_0_pointTab pk2_29_29_12_0_pointRun]; decide +kernel
theorem pk2_29_29_12_0_valid : pk2_29_29_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_12_0 W39 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_12_0
section Prof_pk2_29_29_13_0
def pk2_29_29_13_0 : Profile := ⟨HS84, ML228, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_29_29_13_0_seedTab (i : ℕ) : Mass := ML206.getD i (fun _ => 0)
private theorem pk2_29_29_13_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_13_0.cutWeight 0) i k = pk2_29_29_13_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_13_0.cutWeight 0) pk2_29_29_13_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_13_0_seedLimit_eq : pk2_29_29_13_0.seedLimit = (11611339259 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_13_0.cutWeight 0) pk2_29_29_13_0.history pk2_29_29_13_0_seedTab pk2_29_29_13_0_seedRun]; decide +kernel
private def pk2_29_29_13_0_pointTab (i : ℕ) : Mass := ML207.getD i (fun _ => 0)
private theorem pk2_29_29_13_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_13_0.cutWeight 2) i k = pk2_29_29_13_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_13_0.cutWeight 2) pk2_29_29_13_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_13_0_pointLimit_eq : pk2_29_29_13_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_13_0.cutWeight 2) (fun _ => pk2_29_29_13_0.initialMass) pk2_29_29_13_0_pointTab pk2_29_29_13_0_pointRun]; decide +kernel
theorem pk2_29_29_13_0_valid : pk2_29_29_13_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_13_0 W39 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_13_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_13_0
section Prof_pk2_29_29_16_0
def pk2_29_29_16_0 : Profile := ⟨HS178, ML396, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_29_29_16_0_seedTab (i : ℕ) : Mass := ML397.getD i (fun _ => 0)
private theorem pk2_29_29_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_16_0.cutWeight 0) i k = pk2_29_29_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_16_0.cutWeight 0) pk2_29_29_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_16_0_seedLimit_eq : pk2_29_29_16_0.seedLimit = (13985201398 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_16_0.cutWeight 0) pk2_29_29_16_0.history pk2_29_29_16_0_seedTab pk2_29_29_16_0_seedRun]; decide +kernel
private def pk2_29_29_16_0_pointTab (i : ℕ) : Mass := ML398.getD i (fun _ => 0)
private theorem pk2_29_29_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_16_0.cutWeight 2) i k = pk2_29_29_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_16_0.cutWeight 2) pk2_29_29_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_16_0_pointLimit_eq : pk2_29_29_16_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_16_0.cutWeight 2) (fun _ => pk2_29_29_16_0.initialMass) pk2_29_29_16_0_pointTab pk2_29_29_16_0_pointRun]; decide +kernel
theorem pk2_29_29_16_0_valid : pk2_29_29_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_16_0 W46 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_16_0
section Prof_pk2_29_29_17_0
def pk2_29_29_17_0 : Profile := ⟨HS272, ML396, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_29_29_17_0_seedTab (i : ℕ) : Mass := ML397.getD i (fun _ => 0)
private theorem pk2_29_29_17_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_17_0.cutWeight 0) i k = pk2_29_29_17_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_17_0.cutWeight 0) pk2_29_29_17_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_17_0_seedLimit_eq : pk2_29_29_17_0.seedLimit = (13985201398 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_17_0.cutWeight 0) pk2_29_29_17_0.history pk2_29_29_17_0_seedTab pk2_29_29_17_0_seedRun]; decide +kernel
private def pk2_29_29_17_0_pointTab (i : ℕ) : Mass := ML398.getD i (fun _ => 0)
private theorem pk2_29_29_17_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_17_0.cutWeight 2) i k = pk2_29_29_17_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_17_0.cutWeight 2) pk2_29_29_17_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_17_0_pointLimit_eq : pk2_29_29_17_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_17_0.cutWeight 2) (fun _ => pk2_29_29_17_0.initialMass) pk2_29_29_17_0_pointTab pk2_29_29_17_0_pointRun]; decide +kernel
theorem pk2_29_29_17_0_valid : pk2_29_29_17_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_17_0 W46 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_17_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_17_0
section Prof_pk2_29_29_1_0
def pk2_29_29_1_0 : Profile := ⟨HS365, ML520, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_29_29_1_0_seedTab (i : ℕ) : Mass := ML521.getD i (fun _ => 0)
private theorem pk2_29_29_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_1_0.cutWeight 0) i k = pk2_29_29_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_1_0.cutWeight 0) pk2_29_29_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_1_0_seedLimit_eq : pk2_29_29_1_0.seedLimit = (14011737310 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_1_0.cutWeight 0) pk2_29_29_1_0.history pk2_29_29_1_0_seedTab pk2_29_29_1_0_seedRun]; decide +kernel
private def pk2_29_29_1_0_pointTab (i : ℕ) : Mass := ML522.getD i (fun _ => 0)
private theorem pk2_29_29_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_1_0.cutWeight 2) i k = pk2_29_29_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_1_0.cutWeight 2) pk2_29_29_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_1_0_pointLimit_eq : pk2_29_29_1_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_1_0.cutWeight 2) (fun _ => pk2_29_29_1_0.initialMass) pk2_29_29_1_0_pointTab pk2_29_29_1_0_pointRun]; decide +kernel
theorem pk2_29_29_1_0_valid : pk2_29_29_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_1_0 W46 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_1_0
section Prof_pk2_29_29_20_0
def pk2_29_29_20_0 : Profile := ⟨HS85, ML229, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_29_29_20_0_seedTab (i : ℕ) : Mass := ML230.getD i (fun _ => 0)
private theorem pk2_29_29_20_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_20_0.cutWeight 0) i k = pk2_29_29_20_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_20_0.cutWeight 0) pk2_29_29_20_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_20_0_seedLimit_eq : pk2_29_29_20_0.seedLimit = (11645676716 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_20_0.cutWeight 0) pk2_29_29_20_0.history pk2_29_29_20_0_seedTab pk2_29_29_20_0_seedRun]; decide +kernel
private def pk2_29_29_20_0_pointTab (i : ℕ) : Mass := ML231.getD i (fun _ => 0)
private theorem pk2_29_29_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_20_0.cutWeight 2) i k = pk2_29_29_20_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_20_0.cutWeight 2) pk2_29_29_20_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_20_0_pointLimit_eq : pk2_29_29_20_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_20_0.cutWeight 2) (fun _ => pk2_29_29_20_0.initialMass) pk2_29_29_20_0_pointTab pk2_29_29_20_0_pointRun]; decide +kernel
theorem pk2_29_29_20_0_valid : pk2_29_29_20_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_20_0 W43 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_20_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_20_0
section Prof_pk2_29_29_21_0
def pk2_29_29_21_0 : Profile := ⟨HS179, ML229, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_29_29_21_0_seedTab (i : ℕ) : Mass := ML230.getD i (fun _ => 0)
private theorem pk2_29_29_21_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_21_0.cutWeight 0) i k = pk2_29_29_21_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_21_0.cutWeight 0) pk2_29_29_21_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_21_0_seedLimit_eq : pk2_29_29_21_0.seedLimit = (11645676716 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_21_0.cutWeight 0) pk2_29_29_21_0.history pk2_29_29_21_0_seedTab pk2_29_29_21_0_seedRun]; decide +kernel
private def pk2_29_29_21_0_pointTab (i : ℕ) : Mass := ML231.getD i (fun _ => 0)
private theorem pk2_29_29_21_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_21_0.cutWeight 2) i k = pk2_29_29_21_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_21_0.cutWeight 2) pk2_29_29_21_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_21_0_pointLimit_eq : pk2_29_29_21_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_21_0.cutWeight 2) (fun _ => pk2_29_29_21_0.initialMass) pk2_29_29_21_0_pointTab pk2_29_29_21_0_pointRun]; decide +kernel
theorem pk2_29_29_21_0_valid : pk2_29_29_21_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_21_0 W43 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_21_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_21_0
section Prof_pk2_29_29_24_0
def pk2_29_29_24_0 : Profile := ⟨HS273, ML523, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_29_29_24_0_seedTab (i : ℕ) : Mass := ML386.getD i (fun _ => 0)
private theorem pk2_29_29_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_24_0.cutWeight 0) i k = pk2_29_29_24_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_24_0.cutWeight 0) pk2_29_29_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_24_0_seedLimit_eq : pk2_29_29_24_0.seedLimit = (13954750450 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_24_0.cutWeight 0) pk2_29_29_24_0.history pk2_29_29_24_0_seedTab pk2_29_29_24_0_seedRun]; decide +kernel
private def pk2_29_29_24_0_pointTab (i : ℕ) : Mass := ML387.getD i (fun _ => 0)
private theorem pk2_29_29_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_24_0.cutWeight 2) i k = pk2_29_29_24_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_24_0.cutWeight 2) pk2_29_29_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_24_0_pointLimit_eq : pk2_29_29_24_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_24_0.cutWeight 2) (fun _ => pk2_29_29_24_0.initialMass) pk2_29_29_24_0_pointTab pk2_29_29_24_0_pointRun]; decide +kernel
theorem pk2_29_29_24_0_valid : pk2_29_29_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_24_0 W73 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_24_0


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

private def quote90 (z x y q t f n : Nat) (v w : List (Nat × Nat)) : Ticket :=
  ⟨z,x,y,q,t,f,n,v.map Prod.fst,v.map Prod.snd,w.map Prod.fst,w.map Prod.snd⟩
private def vx0:Vec:=![0,0,0,0]
private def vx1:Vec:=![5000000000000,1490000000000,0,0]
private def vx2:Vec:=![1856443296684,80683537023,12552338184,224588257]
private def vx3:Vec:=![2458473881262,134545535606,24734594496,470704587]
private def vx4:Vec:=![574946430655,53264214917,8003432515,325182630]
private def vx5:Vec:=![1233111520834,68792617745,10494902534,264512445]
private def vx6:Vec:=![1889963928216,123367352253,23091681682,506272005]
private def vx7:Vec:=![1278710302011,108586756921,21102181920,556381657]
private def vx8:Vec:=![1278710298670,108586649079,21102182222,556381642]
private def vx9:Vec:=![2458473881262,134545535606,24734594497,470704588]
private def vx10:Vec:=![2458473881262,134545434782,24734594077,470705043]
private def vx11:Vec:=![2458473881262,134545434783,24734594077,470705044]
private def vx12:Vec:=![2458473910207,134545368401,24734594244,470704329]
private def vx13:Vec:=![2458473910207,134545598478,24734594246,470704329]
private def vx14:Vec:=![1889963934079,123367539251,23091682047,506272567]
private def vx15:Vec:=![26577749408261,0,0,0]
private def vx16:Vec:=![2458473886440,134545398938,24734594496,470704863]
private def vx17:Vec:=![2458473886440,134545386083,24734594075,470704951]
private def vx18:Vec:=![2458473898898,134545347450,24734594497,470705022]
private def vx19:Vec:=![2458473886440,134545398938,24734594495,470704863]
private def vx20:Vec:=![2458473886440,134545434783,24734594077,470704951]
private def vx21:Vec:=![2458473886440,134545398938,24734594496,470704864]
private def vx22:Vec:=![2458473898898,134545347450,24734594496,470705022]
private def vx23:Vec:=![1278710298670,108586673747,21102182586,556381643]
private def vx24:Vec:=![1889963928216,123367352253,23091682046,506272005]
private def vx25:Vec:=![1889963949802,123367350138,23091682047,506273205]
private def vx26:Vec:=![1278710298670,108586649078,21102182587,556381643]
private def vx27:Vec:=![1889963923369,123367438427,23091681626,506272931]
private def vx28:Vec:=![1889963923369,123367389728,23091681625,506272932]
private def vx29:Vec:=![1889963949802,123367350138,23091682046,506273204]
private def vx30:Vec:=![1278710303119,108586683690,21102182166,556382268]
private def vx31:Vec:=![1889963940102,123367438428,23091681862,506273204]
private def vx32:Vec:=![1889963928216,123367352253,23091681394,506272005]
private def vx33:Vec:=![2458473872520,134545434783,24734594076,470704197]
private def vx34:Vec:=![1278710303119,108586667846,21102182587,556381484]
private def vx35:Vec:=![26707074473190,0,0,0]
private def vx36:Vec:=![1278710298670,108586649079,21102181964,556381642]
private def vx37:Vec:=![1278710302011,108586756920,21102181920,556381657]
private def vx38:Vec:=![1278710313107,108586676204,21102182586,556381394]
private def vx39:Vec:=![26838815956501,0,0,0]
private def vx40:Vec:=![2458473872520,134545347450,24734594076,470704196]
private def vx41:Vec:=![2458473872520,134545348558,24734594076,470704197]
private def vx42:Vec:=![1278710298670,108586673748,21102182586,556381643]
private def vx43:Vec:=![1278710303119,108586683690,21102182167,556382267]
private def vx44:Vec:=![26707074473191,0,0,0]
private def vx45:Vec:=![6497447474564,125053047078,54039964812,0]
private def vx46:Vec:=![29895531462965,408654891784,0,0]
private def vx47:Vec:=![26577749408261,203453639022,0,0]
private def vx48:Vec:=![4482456885255,184455799738,45524527379,245945762]
private def vx49:Vec:=![26838815956501,204493724001,0,0]
private def vx50:Vec:=![4482456885255,184455799738,45524527378,245945762]
private def rt0:Nat×Nat:=(170456489,1529890)
private def rt1:Nat×Nat:=(202924386,1260898)
private def rt2:Nat×Nat:=(146945252,1798459)
private def rt3:Nat×Nat:=(129133709,2066761)
private def rt4:Nat×Nat:=(118916216,2262996)
private def rt5:Nat×Nat:=(250671290,991188)
private def rt6:Nat×Nat:=(101452736,2674906)
private def rt7:Nat×Nat:=(111017616,2433995)
private def rt8:Nat×Nat:=(115173309,2334881)
private def rt9:Nat×Nat:=(61759603,4477099)
private def rt10:Nat×Nat:=(58375516,4744722)
private def rt11:Nat×Nat:=(103936890,2602873)
private def rt12:Nat×Nat:=(67782571,4071088)
private def rt13:Nat×Nat:=(124640788,2153051)
private def rt14:Nat×Nat:=(52610033,5279919)
private def rt15:Nat×Nat:=(47881041,5815068)
private def rt16:Nat×Nat:=(134761449,1981988)
private def rt17:Nat×Nat:=(146856485,1799796)
private def rt18:Nat×Nat:=(94698056,2870771)
private def rt19:Nat×Nat:=(124840903,2149207)
private def rt20:Nat×Nat:=(152106445,1739503)
private def rt21:Nat×Nat:=(102771088,2636678)
private def rt22:Nat×Nat:=(143212513,1854687)
private def rt23:Nat×Nat:=(149525600,1768984)
private def rt24:Nat×Nat:=(139055090,1917312)
private def rt25:Nat×Nat:=(327800896,720094)
private def rt26:Nat×Nat:=(46686162,5970308)
private def rt27:Nat×Nat:=(114749288,2344994)
private def rt28:Nat×Nat:=(171767955,1519024)
private def rt29:Nat×Nat:=(48717804,5715703)
private def rt30:Nat×Nat:=(124250567,2160545)
private def rt31:Nat×Nat:=(141708579,1877341)
private def rt32:Nat×Nat:=(134761623,1981986)
private def rt33:Nat×Nat:=(139940978,1903967)
private def rt34:Nat×Nat:=(143212668,1854685)
private def rt35:Nat×Nat:=(45017099,6196547)
private def rt36:Nat×Nat:=(151341567,1748240)
private def rt37:Nat×Nat:=(146542872,1804521)
private def rt38:Nat×Nat:=(90240669,3025200)
private def rt39:Nat×Nat:=(159154060,1658998)
private def rt40:Nat×Nat:=(77280097,3554598)
private def rt41:Nat×Nat:=(69083845,3990068)
private def rt42:Nat×Nat:=(61159058,4524592)
private def rt43:Nat×Nat:=(216816129,1182427)
private def rt44:Nat×Nat:=(104370944,2592521)
private def rt45:Nat×Nat:=(203888051,1255455)
private def rt46:Nat×Nat:=(122145302,2200978)
private def rt47:Nat×Nat:=(160358840,1645235)
private def rt48:Nat×Nat:=(76480405,3592543)
private def rt49:Nat×Nat:=(133377833,2002830)
private def rt50:Nat×Nat:=(102265761,2651330)
private def rt51:Nat×Nat:=(61009832,4536393)
private def rt52:Nat×Nat:=(53571243,5185805)
private def rt53:Nat×Nat:=(199860939,1286278)
private def rt54:Nat×Nat:=(86967603,3138598)
private def rt55:Nat×Nat:=(112086814,2408495)
private def rt56:Nat×Nat:=(125424878,2137992)
private def rt57:Nat×Nat:=(133888681,1995135)
private def rt58:Nat×Nat:=(146473114,1805571)
private def rt59:Nat×Nat:=(72289746,3809074)
private def rt60:Nat×Nat:=(47036479,5924794)
private def rt61:Nat×Nat:=(210838010,1216196)
private def rt62:Nat×Nat:=(173498508,1504687)
private def rt63:Nat×Nat:=(210384130,1218760)
private def rt64:Nat×Nat:=(131186367,2035841)
private def rt65:Nat×Nat:=(156386504,1690612)
private def rt66:Nat×Nat:=(89140738,3063308)
private def rt67:Nat×Nat:=(79766743,3436608)
private def rt68:Nat×Nat:=(71159659,3870782)
private def rt69:Nat×Nat:=(86265110,3167257)
private def rt70:Nat×Nat:=(120178247,2238757)
private def rt71:Nat×Nat:=(155672343,1698769)
private def rt72:Nat×Nat:=(88733158,3077429)
private def rt73:Nat×Nat:=(48487717,5743025)
private def rt74:Nat×Nat:=(70248016,3920562)
private def rt75:Nat×Nat:=(70416887,3911341)
private def rt76:Nat×Nat:=(64393920,4291588)
private def rt77:Nat×Nat:=(91325180,2987626)
private def rt78:Nat×Nat:=(139055245,1917309)
private def rt79:Nat×Nat:=(216674117,1183229)
private def rt80:Nat×Nat:=(90102043,3030003)
private def rt81:Nat×Nat:=(75644313,3632215)
private def rt82:Nat×Nat:=(48324238,5762438)
private def rt83:Nat×Nat:=(167529301,1563327)
private def rt84:Nat×Nat:=(95492163,2847744)
private def rt85:Nat×Nat:=(160233130,1646671)
private def rt86:Nat×Nat:=(148498744,1780714)
private def rt87:Nat×Nat:=(72689321,3787256)
private def rt88:Nat×Nat:=(63344993,4365454)
private def rt89:Nat×Nat:=(71890077,3830898)
private def rt90:Nat×Nat:=(225301192,1134497)
private def rt91:Nat×Nat:=(106251158,2547677)
private def rt92:Nat×Nat:=(236582318,1070773)
private def rt93:Nat×Nat:=(83939009,3262154)
private def rt94:Nat×Nat:=(106198993,2548921)
private def rt95:Nat×Nat:=(135338158,1973301)
private def rt96:Nat×Nat:=(63476833,4356170)
private def rt97:Nat×Nat:=(58912470,4702258)
private def rt98:Nat×Nat:=(156478065,1689566)
private def rt99:Nat×Nat:=(76416195,3595590)
private def rt100:Nat×Nat:=(54327263,5111782)
private def rt101:Nat×Nat:=(105411318,2567707)
private def rt102:Nat×Nat:=(176995958,1475711)
private def rt103:Nat×Nat:=(102103743,2656029)
private def rt104:Nat×Nat:=(92797527,2936616)
private def rt105:Nat×Nat:=(59293802,4672101)
private def rt106:Nat×Nat:=(29668532,9470750)
private def rt107:Nat×Nat:=(60187886,4601395)
private def rt108:Nat×Nat:=(194746028,1328655)
private def rt109:Nat×Nat:=(141518684,1880202)
private def rt110:Nat×Nat:=(34607117,8100443)
private def rt111:Nat×Nat:=(70206682,3922819)
private def rt112:Nat×Nat:=(84180031,3252321)
private def rt113:Nat×Nat:=(150249421,1760716)
private def rt114:Nat×Nat:=(134704443,1982847)
private def rt115:Nat×Nat:=(134719667,1982618)
private def rt116:Nat×Nat:=(65150004,4238343)
private def rt117:Nat×Nat:=(34940414,8021327)
private def rt118:Nat×Nat:=(57994466,4778348)
private def rt119:Nat×Nat:=(136066515,1962330)
private def rt120:Nat×Nat:=(146231440,1809212)
private def rt121:Nat×Nat:=(156266565,1691982)
private def rt122:Nat×Nat:=(139055228,1917310)
private def rt123:Nat×Nat:=(101721227,2667120)
private def rt124:Nat×Nat:=(137376956,1942590)
private def rt125:Nat×Nat:=(69859223,3941792)
private def rt126:Nat×Nat:=(49734458,5594976)
private def rt127:Nat×Nat:=(71777911,3837023)
private def rt128:Nat×Nat:=(111148993,2430862)
private def rt129:Nat×Nat:=(99899075,2719957)
private def rt130:Nat×Nat:=(47144296,5910787)
private def rt131:Nat×Nat:=(65543606,4210626)
private def rt132:Nat×Nat:=(56208405,4935961)
private def rt133:Nat×Nat:=(48061788,5793604)
private def rt134:Nat×Nat:=(149906321,1764635)
private def rt135:Nat×Nat:=(114516572,2350544)
private def rt136:Nat×Nat:=(105867651,2556824)
private def rt137:Nat×Nat:=(189844333,1369264)
private def rt138:Nat×Nat:=(184935653,1409932)
private def rt139:Nat×Nat:=(114736379,2345302)
private def rt140:Nat×Nat:=(114641674,2347561)
private def rt141:Nat×Nat:=(149711969,1766855)
private def rt142:Nat×Nat:=(181850646,1435491)
private def rt143:Nat×Nat:=(151153828,1750385)
private def rt144:Nat×Nat:=(49175938,5661299)
private def rt145:Nat×Nat:=(132720646,2012730)
private def rt146:Nat×Nat:=(67575248,4083996)
private def rt147:Nat×Nat:=(58240047,4756676)
private def rt148:Nat×Nat:=(50093431,5552348)
private def rt149:Nat×Nat:=(135113775,1976681)
private def rt150:Nat×Nat:=(147097523,1796720)
private def rt151:Nat×Nat:=(166593057,1574022)
private def rt152:Nat×Nat:=(84354113,3245219)
private def rt153:Nat×Nat:=(152725082,1732436)
private def rt154:Nat×Nat:=(75757487,3626845)
private def rt155:Nat×Nat:=(138953906,1918836)
private def rt156:Nat×Nat:=(134133960,1991440)
private def rt157:Nat×Nat:=(121908360,2205529)
private def rt158:Nat×Nat:=(57814141,4794261)
private def rt159:Nat×Nat:=(31748140,8841564)
private def rt160:Nat×Nat:=(47803403,5825154)
private def rt161:Nat×Nat:=(160674098,1641634)
private def rt162:Nat×Nat:=(157118970,1682245)
private def rt163:Nat×Nat:=(80275589,3412463)
private def rt164:Nat×Nat:=(139104557,1916566)
private def rt165:Nat×Nat:=(180036781,1450518)
private def rt166:Nat×Nat:=(142582276,1864180)
private def rt167:Nat×Nat:=(75320734,3647569)
private def rt168:Nat×Nat:=(90025983,3032638)
private def rt169:Nat×Nat:=(135452373,1971581)
private def rt170:Nat×Nat:=(103014074,2629632)
private def rt171:Nat×Nat:=(48599533,5729747)
private def rt172:Nat×Nat:=(48004595,5800396)
private def rt173:Nat×Nat:=(70129119,3927054)
private def rt174:Nat×Nat:=(129975139,2054086)
private def rt175:Nat×Nat:=(147042930,1797344)
private def rt176:Nat×Nat:=(130175254,2051072)
private def rt177:Nat×Nat:=(74761624,3674098)
private def rt178:Nat×Nat:=(81544397,3359846)
private def rt179:Nat×Nat:=(206792469,1239048)
private def rt180:Nat×Nat:=(99448305,2733028)
private def rt181:Nat×Nat:=(84787359,3227544)
private def rt182:Nat×Nat:=(138367583,1927668)
private def rt183:Nat×Nat:=(49044127,5676952)
private def rt184:Nat×Nat:=(142478090,1865750)
private def rt185:Nat×Nat:=(125416183,2138159)
private def rt186:Nat×Nat:=(178282247,1465054)
private def rt187:Nat×Nat:=(121476031,2213832)
private def rt188:Nat×Nat:=(132799581,2011540)
private def rt189:Nat×Nat:=(125351557,2139400)
private def rt190:Nat×Nat:=(127198815,2103922)
private def rt191:Nat×Nat:=(103341609,2620134)
private def rt192:Nat×Nat:=(101854159,2663266)
private def rt193:Nat×Nat:=(149821442,1765605)
private def rt194:Nat×Nat:=(138769101,1921620)
private def rt195:Nat×Nat:=(143564839,1849380)
private def rt196:Nat×Nat:=(152347483,1736749)
private def rt197:Nat×Nat:=(143577155,1849194)
private def rt198:Nat×Nat:=(152355909,1736653)
private def rt199:Nat×Nat:=(97863633,2778979)
private def rt200:Nat×Nat:=(115028976,2338323)
private def rt201:Nat×Nat:=(150249559,1760714)
private def rt202:Nat×Nat:=(47184202,5905602)
private def rt203:Nat×Nat:=(202458081,1264761)
private def rt204:Nat×Nat:=(148447158,1781303)
private def rt205:Nat×Nat:=(91413323,2984573)
private def rt206:Nat×Nat:=(231454153,1099741)
private def rt207:Nat×Nat:=(131343898,2033468)
private def rt208:Nat×Nat:=(185106823,1408514)
private def rt209:Nat×Nat:=(125213065,2142060)
private def rt210:Nat×Nat:=(137521610,1940411)
private def rt211:Nat×Nat:=(126560217,2116187)
private def rt212:Nat×Nat:=(127213447,2103641)
private def rt213:Nat×Nat:=(60330038,4590153)
private def rt214:Nat×Nat:=(32355430,8673162)
private def rt215:Nat×Nat:=(149906459,1764633)
private def rt216:Nat×Nat:=(115834781,2322177)
private def rt217:Nat×Nat:=(149559442,1768597)
private def rt218:Nat×Nat:=(103584113,2613102)
private def rt219:Nat×Nat:=(140847591,1890311)
private def rt220:Nat×Nat:=(150751912,1754976)
private def rt221:Nat×Nat:=(138980286,1918438)
private def rt222:Nat×Nat:=(284305601,872970)
private def rt223:Nat×Nat:=(176720818,1477991)
private def rt224:Nat×Nat:=(116414563,2311042)
private def rt225:Nat×Nat:=(182880917,1426955)
private def rt226:Nat×Nat:=(217385599,1179210)
private def rt227:Nat×Nat:=(148376495,1782110)
private def rt228:Nat×Nat:=(139971069,1903514)
private def rt229:Nat×Nat:=(162064438,1625752)
private def rt230:Nat×Nat:=(152188346,1738567)
private def rt231:Nat×Nat:=(93761768,2903209)
private def rt232:Nat×Nat:=(165749033,1583663)
private def rt233:Nat×Nat:=(137861107,1935297)
private def rt234:Nat×Nat:=(139244212,1914463)
private def rt235:Nat×Nat:=(188617318,1379430)
private def rt236:Nat×Nat:=(244871614,1023949)
private def rt237:Nat×Nat:=(204505155,1251969)
private def rt238:Nat×Nat:=(181534194,1438113)
private def rt239:Nat×Nat:=(139398068,1912145)
private def rt240:Nat×Nat:=(183304327,1423447)
private def rt241:Nat×Nat:=(150746048,1755043)
private def rt242:Nat×Nat:=(195518068,1322258)
private def rt243:Nat×Nat:=(217141423,1180590)
private def rt244:Nat×Nat:=(204775912,1250439)
private def rt245:Nat×Nat:=(152094166,1739643)
private def rt246:Nat×Nat:=(122489266,2194372)
private def rt247:Nat×Nat:=(193162106,1341777)
private def rt248:Nat×Nat:=(126533580,2116698)
private def rt249:Nat×Nat:=(77000825,3567849)
private def rt250:Nat×Nat:=(120632602,2230031)
private def rt251:Nat×Nat:=(69586676,3958761)
private def rt252:Nat×Nat:=(102444818,2646138)
private def rt253:Nat×Nat:=(139612791,1908911)
private def rt254:Nat×Nat:=(96893385,2807113)
private def rt255:Nat×Nat:=(140931586,1889045)
private def rt256:Nat×Nat:=(129327480,2063842)
private def rt257:Nat×Nat:=(80404011,3406370)
private def rt258:Nat×Nat:=(139954572,1903762)
private def rt259:Nat×Nat:=(150140966,1761955)
private def rt260:Nat×Nat:=(126237903,2122377)
private def rt261:Nat×Nat:=(111326612,2426626)
private def rt262:Nat×Nat:=(139148300,1915908)
private def rt263:Nat×Nat:=(149589368,1768256)
private def rt264:Nat×Nat:=(104749915,2583482)
private def rt265:Nat×Nat:=(133617897,1999214)
private def rt266:Nat×Nat:=(86494898,3157882)
private def rt267:Nat×Nat:=(128546281,2078043)
private def rt268:Nat×Nat:=(79529637,3447858)
private def rt269:Nat×Nat:=(124171348,2162067)
private def rt270:Nat×Nat:=(59670499,4642311)
private def rt271:Nat×Nat:=(49572862,5614165)
private def rt272:Nat×Nat:=(101800554,2664820)
private def rt273:Nat×Nat:=(48877862,5696696)
private def rt274:Nat×Nat:=(96575066,2816343)
private def rt275:Nat×Nat:=(204239817,1253468)
private def rt276:Nat×Nat:=(129159682,2066370)
private def rt277:Nat×Nat:=(127528382,2097592)
private def rt278:Nat×Nat:=(165384811,1587824)
private def rt279:Nat×Nat:=(84408555,3242998)
private def rt280:Nat×Nat:=(135126091,1976495)
private def rt281:Nat×Nat:=(147105949,1796624)
private def rt282:Nat×Nat:=(165823069,1582817)
private def rt283:Nat×Nat:=(84388808,3243804)
private def rt284:Nat×Nat:=(154765880,1709124)
private def rt285:Nat×Nat:=(75679121,3630563)
private def rt286:Nat×Nat:=(55014930,5044451)
private def rt287:Nat×Nat:=(149638879,1767690)
private def rt288:Nat×Nat:=(71343859,3860724)
private def rt289:Nat×Nat:=(131862007,2025663)
private def rt290:Nat×Nat:=(63163352,4378246)
private def rt291:Nat×Nat:=(116239694,2314400)
private def rt292:Nat×Nat:=(79978973,3426537)
private def rt293:Nat×Nat:=(71758648,3838075)
private def rt294:Nat×Nat:=(226084077,1130075)
private def rt295:Nat×Nat:=(98087456,2772489)
private def rt296:Nat×Nat:=(71692346,3841695)
private def rt297:Nat×Nat:=(48701852,5717597)
private def rt298:Nat×Nat:=(135908863,1964704)
private def rt299:Nat×Nat:=(65015374,4247824)
private def rt300:Nat×Nat:=(119942357,2243288)
private def rt301:Nat×Nat:=(56832736,4880866)
private def rt302:Nat×Nat:=(49458089,5627794)
private def rt303:Nat×Nat:=(147583171,1791172)
private def rt304:Nat×Nat:=(81253171,3371727)
private def rt305:Nat×Nat:=(76083007,3611399)
private def rt306:Nat×Nat:=(117379879,2292502)
private def rt307:Nat×Nat:=(104877288,2580444)
private def rt308:Nat×Nat:=(103258485,2622545)
private def rt309:Nat×Nat:=(49175538,5661347)
private def rt310:Nat×Nat:=(101904334,2661811)
private def rt311:Nat×Nat:=(48532053,5737760)
private def rt312:Nat×Nat:=(167256436,1566444)
private def rt313:Nat×Nat:=(95505299,2847363)
private def rt314:Nat×Nat:=(144921501,1828944)
private def rt315:Nat×Nat:=(149919360,1764486)
private def rt316:Nat×Nat:=(182700763,1428448)
private def rt317:Nat×Nat:=(150379547,1759229)
private def rt318:Nat×Nat:=(139414484,1911898)
private def rt319:Nat×Nat:=(133623610,1999128)
private def rt320:Nat×Nat:=(149087368,1773990)
private def rt321:Nat×Nat:=(140773910,1891420)
private def rt322:Nat×Nat:=(140448739,1896319)
private def rt323:Nat×Nat:=(149969309,1763915)
private def rt324:Nat×Nat:=(142546155,1864724)
private def rt325:Nat×Nat:=(95845029,2837512)
private def rt326:Nat×Nat:=(129498704,2061263)
private def rt327:Nat×Nat:=(115818486,2322490)
private def rt328:Nat×Nat:=(134957879,1979029)
private def rt329:Nat×Nat:=(80823167,3389270)
private def rt330:Nat×Nat:=(112904529,2388992)
private def rt331:Nat×Nat:=(130323299,2048842)
private def rt332:Nat×Nat:=(155139709,1704854)
private def rt333:Nat×Nat:=(80382118,3407408)
private def rt334:Nat×Nat:=(64650555,4273515)
private def rt335:Nat×Nat:=(145760680,1816303)
private def rt336:Nat×Nat:=(160827809,1639878)
private def rt337:Nat×Nat:=(206423673,1241132)
private def rt338:Nat×Nat:=(130540736,2045566)
private def rt339:Nat×Nat:=(149955788,1764070)
private def rt340:Nat×Nat:=(207659310,1234152)
private def rt341:Nat×Nat:=(218205669,1174578)
private def rt342:Nat×Nat:=(265421550,939344)
private def rt343:Nat×Nat:=(81292074,3370140)
private def rt344:Nat×Nat:=(62881749,4398077)
private def rt345:Nat×Nat:=(83873307,3264834)
private def rt346:Nat×Nat:=(57250704,4843982)
private def rt347:Nat×Nat:=(77530286,3542727)
private def rt348:Nat×Nat:=(87278769,3127817)
private def rt349:Nat×Nat:=(74050993,3712902)
private def rt350:Nat×Nat:=(75551968,3636597)
private def rt351:Nat×Nat:=(49203581,5658017)
private def rt352:Nat×Nat:=(61065039,4532027)
private def rt353:Nat×Nat:=(95700350,2841707)
private def rt354:Nat×Nat:=(62268977,4441229)
private def rt355:Nat×Nat:=(85550471,3196412)
private def rt356:Nat×Nat:=(55664790,4983933)
private def rt357:Nat×Nat:=(203481957,1257749)
private def rt358:Nat×Nat:=(211348765,1213311)
private def rt359:Nat×Nat:=(85697540,3190412)
private def rt360:Nat×Nat:=(49279337,5649021)
private def rt361:Nat×Nat:=(129248467,2065032)
private def rt362:Nat×Nat:=(84097616,3255683)
private def rt363:Nat×Nat:=(135577178,1969701)
private def rt364:Nat×Nat:=(75032853,3661229)
private def rt365:Nat×Nat:=(70889489,3885535)
private def rt366:Nat×Nat:=(74382418,3694805)
private def rt367:Nat×Nat:=(69365433,3972536)
private def rt368:Nat×Nat:=(227320630,1123090)
private def rt369:Nat×Nat:=(70864384,3886906)
private def rt370:Nat×Nat:=(65847400,4191575)
private def rt371:Nat×Nat:=(57730462,4801645)
private def rt372:Nat×Nat:=(81579147,3358428)
private def rt373:Nat×Nat:=(81904187,3345168)
private def rt374:Nat×Nat:=(95721532,2841093)
private def rt375:Nat×Nat:=(98276747,2767000)
private def rt376:Nat×Nat:=(84516637,3238589)
private def rt377:Nat×Nat:=(140310385,1898403)
private def rt378:Nat×Nat:=(75510829,3638549)
private def rt379:Nat×Nat:=(96211028,2826899)
private def rt380:Nat×Nat:=(78416941,3500655)
private def rt381:Nat×Nat:=(80231698,3414546)
private def rt382:Nat×Nat:=(78647956,3489694)
private def rt383:Nat×Nat:=(74550575,3685623)
private def rt384:Nat×Nat:=(97770286,2781686)
private def rt385:Nat×Nat:=(86636557,3152103)
private def rt386:Nat×Nat:=(74174065,3706182)
private def rt387:Nat×Nat:=(97760224,2781977)
private def rt388:Nat×Nat:=(87891195,3106599)
private def rt389:Nat×Nat:=(69157081,3985509)
private def rt390:Nat×Nat:=(84274331,3248474)
private def rt391:Nat×Nat:=(95565581,2845615)
private def rt392:Nat×Nat:=(86896949,3141480)
private def rt393:Nat×Nat:=(76508302,3591219)
private def rt394:Nat×Nat:=(80246159,3413860)
private def rt395:Nat×Nat:=(66503959,4150697)
private def rt396:Nat×Nat:=(75203455,3653134)
private def rt397:Nat×Nat:=(67976566,4059010)
private def rt398:Nat×Nat:=(99923434,2719251)
private def rt399:Nat×Nat:=(65081004,4243202)
private def rt400:Nat×Nat:=(76470760,3593001)
private def rt401:Nat×Nat:=(78284828,3506924)
private def rt402:Nat×Nat:=(57944911,4782721)
private def rt403:Nat×Nat:=(71599064,3846789)
private def rt404:Nat×Nat:=(79542286,3447258)
private def rt405:Nat×Nat:=(64509026,4283482)
private def rt406:Nat×Nat:=(59005677,4694887)
private def rt407:Nat×Nat:=(85555668,3196200)
private def rt408:Nat×Nat:=(57328968,4837075)
private def rt409:Nat×Nat:=(67939730,4061303)
private def rt410:Nat×Nat:=(63238557,4372950)
private def rt411:Nat×Nat:=(75104040,3657851)
private def rt412:Nat×Nat:=(67620771,4081162)
private def rt413:Nat×Nat:=(100035798,2715993)
private def rt414:Nat×Nat:=(65775292,4196065)
private def rt415:Nat×Nat:=(83504877,3279865)
private def rt416:Nat×Nat:=(77763328,3531669)
private def rt417:Nat×Nat:=(123552448,2173953)
private def rt418:Nat×Nat:=(57178454,4850358)
private def rt419:Nat×Nat:=(47555378,5857378)
private def rt420:Nat×Nat:=(46870888,5946308)
private def rt421:Nat×Nat:=(92222547,2956536)
private def rt422:Nat×Nat:=(85224029,3209729)
private def rt423:Nat×Nat:=(73628039,3735997)
private def rt424:Nat×Nat:=(149654985,1767506)
private def rt425:Nat×Nat:=(140649514,1893294)
private def rt426:Nat×Nat:=(150616401,1756524)
private def rt427:Nat×Nat:=(139203624,1915074)
private def rt428:Nat×Nat:=(149627217,1767823)
private def rt429:Nat×Nat:=(106224343,2548316)
private def rt430:Nat×Nat:=(232712413,1092633)
private def rt431:Nat×Nat:=(140970197,1888464)
private def rt432:Nat×Nat:=(144125416,1840936)
private def rt433:Nat×Nat:=(152994385,1729360)
private def rt434:Nat×Nat:=(144028223,1842400)
private def rt435:Nat×Nat:=(145689001,1817383)
private def rt436:Nat×Nat:=(153800696,1720149)
private def rt437:Nat×Nat:=(144615297,1833556)
private def rt438:Nat×Nat:=(153066138,1728540)
private def rt439:Nat×Nat:=(146564616,1804193)
private def rt440:Nat×Nat:=(145474715,1820611)
private def rt441:Nat×Nat:=(153654095,1721824)
private def rt442:Nat×Nat:=(149237885,1772271)
private def rt443:Nat×Nat:=(156228610,1692415)
private def rt444:Nat×Nat:=(205752987,1244920)
private def rt445:Nat×Nat:=(143401635,1851838)
private def rt446:Nat×Nat:=(152235830,1738025)
private def rt447:Nat×Nat:=(66340345,4160884)
private def rt448:Nat×Nat:=(43165403,6468074)
private def rt449:Nat×Nat:=(105012439,2577221)
private def rt450:Nat×Nat:=(145518669,1819948)
private def rt451:Nat×Nat:=(153684165,1721480)
private def rt452:Nat×Nat:=(144506508,1835195)
private def rt453:Nat×Nat:=(152991712,1729390)
private def rt454:Nat×Nat:=(146204466,1809618)
private def rt455:Nat×Nat:=(154153343,1716121)
private def rt456:Nat×Nat:=(148869954,1776473)
private def rt457:Nat×Nat:=(155976895,1695291)
private def rt458:Nat×Nat:=(135733155,1967351)
private def rt459:Nat×Nat:=(147521263,1791880)
private def rt460:Nat×Nat:=(139407416,1912004)
private def rt461:Nat×Nat:=(149766638,1766231)
private def rt462:Nat×Nat:=(114980893,2339470)
private def rt463:Nat×Nat:=(116148957,2316143)
private def rt464:Nat×Nat:=(138668245,1923139)
private def rt465:Nat×Nat:=(134950571,1979139)
private def rt466:Nat×Nat:=(146985870,1797995)
private def rt467:Nat×Nat:=(123558464,2173838)
private def rt468:Nat×Nat:=(138508806,1925540)
private def rt469:Nat×Nat:=(176432134,1480382)
private def rt470:Nat×Nat:=(186034598,1400827)
private def rt471:Nat×Nat:=(114614117,2348218)
private def rt472:Nat×Nat:=(300165209,817227)
private def rt473:Nat×Nat:=(103420006,2617861)
private def rt474:Nat×Nat:=(192249747,1349336)
private def rt475:Nat×Nat:=(93993820,2895170)
private def rt476:Nat×Nat:=(60045082,4612688)
private def rt477:Nat×Nat:=(29972797,9373126)
private def rt478:Nat×Nat:=(60805141,4552581)
private def rt479:Nat×Nat:=(132733186,2012541)
private def rt480:Nat×Nat:=(149800112,1765848)
private def rt481:Nat×Nat:=(136146624,1961123)
private def rt482:Nat×Nat:=(86992083,3137750)
private def rt483:Nat×Nat:=(40693929,6867112)
private def rt484:Nat×Nat:=(82554861,3318622)
private def rt485:Nat×Nat:=(136646949,1953586)
private def rt486:Nat×Nat:=(124410254,2157478)
private def rt487:Nat×Nat:=(129668699,2058702)
private def rt488:Nat×Nat:=(221745458,1154583)
private def rt489:Nat×Nat:=(161006694,1637835)
private def rt490:Nat×Nat:=(205121948,1248485)
private def rt491:Nat×Nat:=(123502060,2174921)
private def rt492:Nat×Nat:=(125452886,2137454)
private def rt493:Nat×Nat:=(87201231,3130503)
private def rt494:Nat×Nat:=(71045592,3877011)
private def rt495:Nat×Nat:=(238808870,1058196)
private def rt496:Nat×Nat:=(110388028,2449011)
private def rt497:Nat×Nat:=(59201907,4679368)
private def rt498:Nat×Nat:=(98779683,2752416)
private def rt499:Nat×Nat:=(52976264,5244061)
private def rt500:Nat×Nat:=(97346803,2793965)
private def rt501:Nat×Nat:=(47259957,5895760)
private def rt502:Nat×Nat:=(229782592,1109183)
private def rt503:Nat×Nat:=(106826975,2533943)
private def rt504:Nat×Nat:=(57292088,4840330)
private def rt505:Nat×Nat:=(148823517,1777004)
private def rt506:Nat×Nat:=(79815150,3434311)
private def rt507:Nat×Nat:=(79742627,3437752)
private def rt508:Nat×Nat:=(163142860,1613433)
private def rt509:Nat×Nat:=(144476039,1835654)
private def rt510:Nat×Nat:=(139076635,1916987)
private def rt511:Nat×Nat:=(208594452,1228869)
private def rt512:Nat×Nat:=(140183146,1900319)
private def rt513:Nat×Nat:=(124580327,2154212)
private def rt514:Nat×Nat:=(137422343,1941906)
private def rt515:Nat×Nat:=(124253293,2160493)
private def rt516:Nat×Nat:=(156300407,1691595)
private def rt517:Nat×Nat:=(107186003,2525381)
private def rt518:Nat×Nat:=(151942460,1741376)
private def rt519:Nat×Nat:=(157659558,1676069)
private def rt520:Nat×Nat:=(150934489,1752890)
private def rt521:Nat×Nat:=(156969970,1683947)
private def rt522:Nat×Nat:=(150054855,1762938)
private def rt523:Nat×Nat:=(156368182,1690821)
private def rt524:Nat×Nat:=(120563872,2231351)
private def rt525:Nat×Nat:=(226801536,1126022)
private def rt526:Nat×Nat:=(140640164,1893435)
private def rt527:Nat×Nat:=(78606947,3491639)
private def rt528:Nat×Nat:=(35770377,7832702)
private def rt529:Nat×Nat:=(72566563,3793959)
private def rt530:Nat×Nat:=(111578440,2420620)
private def rt531:Nat×Nat:=(44414176,6281918)
private def rt532:Nat×Nat:=(140571137,1894475)
private def rt533:Nat×Nat:=(235660985,1075977)
private def rt534:Nat×Nat:=(148084259,1785448)
private def rt535:Nat×Nat:=(210668293,1217155)
private def rt536:Nat×Nat:=(181169299,1441136)
private def rt537:Nat×Nat:=(181083066,1441850)
private def rt538:Nat×Nat:=(111563526,2420975)
private def rt539:Nat×Nat:=(126037906,2126218)
private def rt540:Nat×Nat:=(114550218,2349742)
private def rt541:Nat×Nat:=(72954639,3772768)
private def rt542:Nat×Nat:=(35201105,7959446)
private def rt543:Nat×Nat:=(71411693,3857020)
private def rt544:Nat×Nat:=(150835791,1754018)
private def rt545:Nat×Nat:=(216750321,1182799)
private def rt546:Nat×Nat:=(142432607,1866435)
private def rt547:Nat×Nat:=(151836276,1742589)
private def rt548:Nat×Nat:=(146073101,1811597)
private def rt549:Nat×Nat:=(154326863,1714139)
private def rt550:Nat×Nat:=(204754699,1250559)
private def rt551:Nat×Nat:=(150059629,1762884)
private def rt552:Nat×Nat:=(92450286,2948646)
private def rt553:Nat×Nat:=(104583961,2587440)
private def rt554:Nat×Nat:=(95051686,2860517)
private def rt555:Nat×Nat:=(30241854,9287137)
private def rt556:Nat×Nat:=(61350972,4509415)
private def rt557:Nat×Nat:=(139065164,1917160)
private def rt558:Nat×Nat:=(149532492,1768905)
private def rt559:Nat×Nat:=(102534252,2643545)
private def rt560:Nat×Nat:=(139265702,1914139)
private def rt561:Nat×Nat:=(149669687,1767338)
private def rt562:Nat×Nat:=(93674668,2906227)
private def rt563:Nat×Nat:=(60950933,4541051)
private def rt564:Nat×Nat:=(162462874,1621201)
private def rt565:Nat×Nat:=(231107334,1101700)
private def rt566:Nat×Nat:=(137237937,1944684)
private def rt567:Nat×Nat:=(148550736,1780120)
private def rt568:Nat×Nat:=(136164233,1960858)
private def rt569:Nat×Nat:=(147816178,1788511)
private def rt570:Nat×Nat:=(138113571,1931494)
private def rt571:Nat×Nat:=(138141824,1931068)
private def rt572:Nat×Nat:=(149169116,1773056)
private def rt573:Nat×Nat:=(140786821,1891226)
private def rt574:Nat×Nat:=(150978650,1752386)
private def rt575:Nat×Nat:=(217908014,1176259)
private def rt576:Nat×Nat:=(150601747,1756691)
private def rt577:Nat×Nat:=(156719103,1686812)
private def rt578:Nat×Nat:=(152725909,1732427)
private def rt579:Nat×Nat:=(158172316,1670212)
private def rt580:Nat×Nat:=(151652205,1744692)
private def rt581:Nat×Nat:=(157437758,1678603)
private def rt582:Nat×Nat:=(150614063,1756550)
private def rt583:Nat×Nat:=(156727529,1686716)
private def rt584:Nat×Nat:=(153652601,1721841)
private def rt585:Nat×Nat:=(158806298,1662970)
private def rt586:Nat×Nat:=(152526448,1734705)
private def rt587:Nat×Nat:=(155913229,1696018)
private def rt588:Nat×Nat:=(161247580,1635083)
private def rt589:Nat×Nat:=(156274793,1691888)
private def rt590:Nat×Nat:=(160600230,1642478)
private def rt591:Nat×Nat:=(143091579,1856509)
private def rt592:Nat×Nat:=(163609738,1608100)
private def rt593:Nat×Nat:=(169715551,1538353)
private def rt594:Nat×Nat:=(143261980,1853942)
private def rt595:Nat×Nat:=(152140287,1739116)
private def rt596:Nat×Nat:=(191601718,1354705)
private def rt597:Nat×Nat:=(59842684,4628694)
private def rt598:Nat×Nat:=(38937592,7183328)
private def rt599:Nat×Nat:=(143361047,1852449)
private def rt600:Nat×Nat:=(152208062,1738342)
private def rt601:Nat×Nat:=(118253354,2275726)
private def rt602:Nat×Nat:=(63420141,4360162)
private def rt603:Nat×Nat:=(272826025,913319)
private def rt604:Nat×Nat:=(145208172,1824626)
private def rt605:Nat×Nat:=(153471744,1723907)
private def rt606:Nat×Nat:=(137067605,1947250)
private def rt607:Nat×Nat:=(148434205,1781451)
private def rt608:Nat×Nat:=(136055444,1962496)
private def rt609:Nat×Nat:=(147741752,1789361)
private def rt610:Nat×Nat:=(240078367,1051024)
private def rt611:Nat×Nat:=(136757108,1951927)
private def rt612:Nat×Nat:=(148221784,1783877)
private def rt613:Nat×Nat:=(140418890,1896768)
private def rt614:Nat×Nat:=(150726935,1755261)
private def rt615:Nat×Nat:=(209394364,1224351)
private def rt616:Nat×Nat:=(135390297,1972516)
private def rt617:Nat×Nat:=(147286702,1794559)
private def rt618:Nat×Nat:=(94630486,2873112)
private def rt619:Nat×Nat:=(140065799,1902087)
private def rt620:Nat×Nat:=(150217061,1761085)
private def rt621:Nat×Nat:=(140780172,1891326)
private def rt622:Nat×Nat:=(150705788,1755503)
private def rt623:Nat×Nat:=(144518288,1835018)
private def rt624:Nat×Nat:=(226905142,1125437)
private def rt625:Nat×Nat:=(67276545,4102594)
private def rt626:Nat×Nat:=(36103674,7758649)
private def rt627:Nat×Nat:=(54361563,5108424)
private def rt628:Nat×Nat:=(90015313,3033008)
private def rt629:Nat×Nat:=(48275867,5768182)
private def rt630:Nat×Nat:=(145380581,1822029)
private def rt631:Nat×Nat:=(153589695,1722560)
private def rt632:Nat×Nat:=(194054688,1334382)
private def rt633:Nat×Nat:=(78443708,3499385)
private def rt634:Nat×Nat:=(42069928,6638077)
private def rt635:Nat×Nat:=(144371624,1837227)
private def rt636:Nat×Nat:=(152899433,1730445)
private def rt637:Nat×Nat:=(89025564,3067298)
private def rt638:Nat×Nat:=(47745057,5832735)
private def rt639:Nat×Nat:=(145294282,1823328)
private def rt640:Nat×Nat:=(153163363,1727430)
private def rt641:Nat×Nat:=(131576821,2029959)
private def rt642:Nat×Nat:=(70565617,3903220)
private def rt643:Nat×Nat:=(149004432,1774937)
private def rt644:Nat×Nat:=(156068896,1694240)
private def rt645:Nat×Nat:=(155590367,1699706)
private def rt646:Nat×Nat:=(312891677,772497)
private def rt647:Nat×Nat:=(136929517,1949330)
private def rt648:Nat×Nat:=(148339735,1782530)
private def rt649:Nat×Nat:=(135920560,1964528)
private def rt650:Nat×Nat:=(147649473,1790415)
private def rt651:Nat×Nat:=(135342835,1973231)
private def rt652:Nat×Nat:=(147254231,1794930)
private def rt653:Nat×Nat:=(137748647,1936991)
private def rt654:Nat×Nat:=(148900130,1776129)
private def rt655:Nat×Nat:=(136843218,1950630)
private def rt656:Nat×Nat:=(140553368,1894743)
private def rt657:Nat×Nat:=(150818936,1754210)
private def rt658:Nat×Nat:=(147638352,1790542)
private def rt659:Nat×Nat:=(134810916,1981243)
private def rt660:Nat×Nat:=(146890327,1799287)
private def rt661:Nat×Nat:=(136797588,1951317)
private def rt662:Nat×Nat:=(148249478,1783561)
private def rt663:Nat×Nat:=(135789617,1966501)
private def rt664:Nat×Nat:=(147559890,1791438)
private def rt665:Nat×Nat:=(134909983,1979751)
private def rt666:Nat×Nat:=(146958102,1798313)
private def rt667:Nat×Nat:=(142934884,1858869)
private def rt668:Nat×Nat:=(207018375,1237772)
private def rt669:Nat×Nat:=(159999442,1649341)

namespace pk2_29_12_4_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,176913965585,918302300,98797709],
vx0,
![0,0,0,1928320447],
![488284495761,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,221225367382,196843081831,0],
![18267277176613,505881024941,0,0],
![30320760653500,20845645863,0,0],
![0,509320469876,0,0],
![26371851282980,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx7
  | some i => match i.val with
    | 1 => ![720380391536,55813609402,13372967326,223248057]
    | 3 => ![1387723429491,70052089373,21622314806,190114817]
    | 4 => ![1049135779371,69641499644,17402803846,206925257]
    | 5 => vx7
    | 7 => vx7
    | 9 => ![1328604353086,108586756921,24158996321,556381394]
    | 10 => vx7
    | 12 => ![2304535484146,120060717015,33886107621,498323605]
    | 13 => vx7
    | 15 => ![2035624361986,117134215550,30534912681,511675187]
    | 16 => ![3227389133146,175840165572,45386792158,452505767]
    | 17 => ![2374170717039,114426759695,30658103218,524026787]
    | 18 => vx7
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt0,rt1,rt3,rt203,rt5,rt204,rt1,rt227,rt205,(239727933,1053004),(141287333,1883687),rt2,(195567520,1321849),rt2,rt2,(128409740,2080665),rt2,(61081318,4530740),(32659695,8591237),rt5,(227085699,1124417),rt339,rt516] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt144,rt144,rt144,rt517,rt144,rt144,rt144,rt517,rt144,rt144,rt339,(150094280,1762488),rt339,rt516],
quote90 11901 70051277540 6422297246 249911215 995481 173652070 1503415 [rt0,rt1,rt3,rt0,rt2,rt1,rt2,rt0,rt2,rt8,rt468,rt3,(194150371,1333590),rt8,rt8,rt2,rt1,rt3,rt3,(83682270,3272628),(44879408,6216044),rt1,(235634246,1076128),rt518,rt519] [rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt11,rt18,rt3,rt146,rt146,rt146,rt3,rt146,rt146,rt146,(146846328,1799949),rt146,rt146,(153850777,1719577),(155744518,1697945),rt518,rt519],
quote90 11901 69640713468 6438093379 170456489 1529890 172304923 1514576 [rt1,rt0,rt1,rt0,rt1,(253842145,980043),rt1,rt469,rt0,rt470,rt471,rt0,(167329415,1565610),rt2,rt1,rt0,rt0,(152078224,1739825),rt5,(72121966,3818236),(38679530,7233214),rt25,rt1,rt520,rt521] [rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt211,rt211,rt211,rt147,rt147,rt147,rt211,rt147,rt147,rt147,rt211,rt147,rt147,(152414470,1735984),(152854442,1730958),rt520,rt521],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt0,rt1,rt1,rt1,rt3,rt53,rt2,rt37,rt3,rt54,rt38,rt11,rt228,rt3,rt3,rt2,rt2,rt212,rt2,rt213,rt214,rt0,rt2,rt134,rt121] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt29,rt29,rt29,rt136,rt29,rt29,rt29,rt136,rt29,rt29,rt193,rt215,rt134,rt121],
quote90 11901 108585844240 4666334022 170456489 1529890 0 0 [rt0,rt1,rt2,rt25,rt0,rt53,rt1,rt37,rt1,rt58,rt38,rt1,rt228,rt1,rt247,rt3,(148787021,1777421),rt212,rt1,rt213,rt214,rt1,rt1,rt134,rt121] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt29,rt29,rt29,rt136,rt29,rt29,rt29,rt136,rt29,rt29,rt193,rt215,rt134,rt121],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt1,rt1,rt5,rt1,rt1,rt340,rt0,rt229,rt2,rt230,rt231,rt1,(143923380,1843979),rt0,rt2,rt3,(169441170,1541488),(130805526,2041578),(248290022,1004639),(68704871,4013664),(33269038,8430969),rt5,(229969219,1108129),rt522,rt523] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt101,rt101,rt101,rt148,rt148,rt148,rt524,rt148,rt148,rt148,rt524,rt148,rt148,rt193,(152000168,1740717),rt522,rt523],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt2,rt3,rt1,rt1,rt53,rt2,rt37,rt2,rt58,rt38,rt2,rt228,rt0,rt247,rt1,rt2,rt212,rt2,rt213,rt214,rt5,rt525,rt134,rt121] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt29,rt29,rt29,rt136,rt29,rt29,rt29,rt136,rt29,rt29,rt193,rt215,rt134,rt121],
quote90 11901 120059860128 3827298981 250671290 991188 0 0 [rt1,rt2,rt2,rt2,rt2,rt0,rt1,rt1,rt1,rt2,(162634823,1619237),rt18,rt8,rt8,rt3,rt0,rt0,rt2,rt2,(95354491,2851736),(51139308,5438874),rt0,(240049127,1051190),(152960190,1729750),(158355822,1668116)] [rt248,rt248,rt248,rt248,rt248,rt248,rt248,rt248,rt8,rt18,rt2,rt249,rt249,rt249,rt8,rt249,rt249,rt249,rt2,rt249,rt249,(152960190,1729750),(158662573,1664612),(152960190,1729750),(158355822,1668116)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt2,rt5,rt0,rt5,rt1,rt53,rt1,rt37,rt2,rt58,rt38,(236779360,1069660),rt228,rt0,rt247,rt0,rt3,rt212,rt0,rt213,rt214,rt1,rt1,rt134,rt121] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt29,rt29,rt29,rt136,rt29,rt29,rt29,rt136,rt29,rt29,rt193,rt215,rt134,rt121],
quote90 11901 117133384626 3479606887 202924386 1260898 0 0 [rt1,rt1,rt0,rt0,rt0,rt2,rt0,(212047943,1209361),rt3,rt3,(143657324,1847987),rt0,rt0,rt11,rt2,rt2,rt0,rt0,rt2,(86173135,3171009),(46215277,6031486),rt2,(236576386,1070806),(152159645,1738895),(157808141,1674372)] [rt250,rt250,rt250,rt250,rt250,rt250,rt250,rt250,rt11,rt3,rt18,rt251,rt251,rt251,rt8,rt251,rt251,rt251,rt3,rt251,rt251,(152159645,1738895),(156367234,1690832),(152159645,1738895),(157808141,1674372)],
quote90 0 175839378168 0 202924386 1260898 0 0 [rt1,rt0,rt5,rt1,rt25,rt1,rt0,rt5,rt1,rt0,rt0,rt1,rt3,rt1,rt25,rt0,rt1,rt2,rt3,(126863216,2110367),(68037675,4055205),rt1,rt5,(155707514,1698368),(160235361,1646646)] [rt341,rt341,rt341,rt341,rt341,rt341,rt341,rt1,(222620584,1149639),(222620584,1149639),rt1,rt252,rt252,rt252,(222620584,1149639),rt252,rt252,rt252,rt0,rt252,rt252,(164405219,1599013),(166539754,1574631),(155707514,1698368),(160235361,1646646)],
quote90 11901 114425954791 4429413578 202924386 1260898 0 0 [rt18,rt3,rt8,rt3,rt2,rt0,rt1,(208716213,1228182),rt2,rt2,rt3,rt2,rt11,rt1,rt2,rt1,rt3,rt8,rt2,(86510644,3157240),(52414399,5301063),rt1,rt1,(153167493,1727382),(158497645,1666496)] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,(151809580,1742894),(151809580,1742894),rt2,rt125,rt125,rt125,rt2,rt125,rt125,rt125,(151809580,1742894),rt125,(78920738,3476750),(151419020,1747355),(156451611,1689868),(153167493,1727382),(158497645,1666496)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt0,rt2,rt5,rt2,rt53,rt1,rt37,rt0,rt58,rt38,rt0,rt228,rt1,rt247,rt1,rt3,rt212,(218024537,1175601),rt213,rt214,rt1,rt1,rt134,rt121] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt29,rt29,rt29,rt136,rt29,rt29,rt29,rt136,rt29,rt29,rt193,rt215,rt134,rt121],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt1,rt3,rt0,rt1,rt53,rt5,rt37,rt0,rt58,rt38,(236779360,1069660),rt3,rt0,rt247,rt0,rt2,rt212,rt1,rt213,rt214,rt1,rt525,rt134,rt121] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt29,rt29,rt29,rt136,rt29,rt29,rt29,rt136,rt29,rt29,rt193,rt215,rt134,rt121]]
private theorem success : checkAll pk2_29_12_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22233158671689328,40813042395013648,38826469500814184,51497710070028856,34499124204818528,46643936399260448,47922761383494576,54158930423826864⟩,⟨22233152183279896,35237526327119524,34301014604461608,44297709440050456,31309966677795504,40981369609485472,41671968370735672,48335691994174872⟩,⟨22233151226018976,31530815400118092,29021323837933692,37109397268854160,27384856749933244,35330032573772484,33628421798270840,40364006878931440⟩,⟨19585978436593472,29368558407845832,29021314328010060,35228440449414140,27384847240009612,33482307755979260,33628412288347208,38797582233970464⟩,⟨18201813540836832,28669793514380312,27972934492175008,34105590494177432,26827776001389532,32734124811721940,32580263716932728,37564335854083424⟩,⟨10066938712069050,28458756412107364,26751543642403688,33426115140848744,22425085256274824,31607634058638860,31206117614041928,36507424947795024⟩,⟨8186791740795934,20295342322844828,21984509157525012,32006865284996708,18721896093237864,30281179030107152,27117779059254720,34377923740974248⟩,⟨8186786790722030,17388156230693916,20180493911211816,29600560378909784,18373917935518860,27505868386565796,27117774109180816,32634807130720596⟩,⟨17941075160,12935050809617960,17781748325957624,27158075388110376,10550797678973252,23469230735978080,23909912100343236,30753065252921280⟩,⟨15989488804,11347928260664390,17781746374371268,26007603858345768,10550795727386896,21884144973716284,23909910148756880,29913412607767068⟩,⟨15841132646,11347928112308232,17781746226015110,26007603709989608,10550795579030738,21884144825360128,23909910000400720,29913412459410912⟩,⟨14373603160,9491511262239222,9104947289998840,24828370924827416,10550794111501252,20259432451888316,19655727027896928,29052769030974372⟩,⟨14273365044,9491511162001106,9104947189760724,18596444078396784,10048375928506082,19746674199762148,19153308844901760,28851607116157828⟩]
private theorem credit : claim92 pk2_29_12_4_0 mn introIndices startCap (flat92 56181780342117472) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_12_4_0 lg 56181780342117472 ≤ 96522175944910129 := by decide +kernel
theorem cert : Cert pk2_29_12_4_0 vx1 96522175944910129 := approve _ lg mn tickets _ success 56181780342117472 qs92 credit amount
theorem total : totalFee pk2_29_12_4_0 96522175944910129 ≤ 99966104906142508 := by decide +kernel
end pk2_29_12_4_0_v
namespace pk2_29_12_8_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,96280333035,4823686766,207945327],
vx0,
![0,0,0,1309433486],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,258102182424,175105400645,341679852],
![16665130317938,523098053673,0,448303308],
![28154901388065,0,0,0],
![0,556705904515,0,0],
vx35] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx6
  | some i => match i.val with
    | 1 => ![720380425973,55813535393,13372966690,223248205]
    | 3 => ![1192435681973,67656730633,25407561635,192341465]
    | 4 => ![965260794108,67742778465,18726410010,207215945]
    | 5 => vx32
    | 7 => vx32
    | 9 => ![1971971328768,124746916924,26752709504,486550310]
    | 10 => vx6
    | 12 => ![2608370070807,135531646365,38972150669,444884830]
    | 13 => vx32
    | 15 => ![2399219371886,130485217244,34485697301,458578170]
    | 16 => ![3481495799118,172238359461,53632361627,387719990]
    | 17 => ![3137643520807,130485217244,31518953941,429887234]
    | 18 => vx32
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt0,rt1,rt3,(274343249,907986),rt5,rt232,rt25,rt1,rt233,rt5,rt2,rt1,rt1,rt2,rt2,rt526,rt2,rt527,rt528,rt5,(211188469,1214216),rt234,rt424] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt96,rt96,rt96,rt27,rt96,rt96,rt96,rt27,rt96,rt529,rt234,(139586864,1909301),rt234,rt424],
quote90 11901 67655934624 6514456200 239966834 1051654 165495009 1586565 [rt0,rt1,rt3,rt0,rt2,rt1,rt2,rt0,rt2,rt8,rt0,rt3,(192137755,1350264),rt8,rt8,rt2,rt1,rt3,rt3,rt530,rt531,rt1,rt1,rt425,rt426] [rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt11,rt18,rt3,rt80,rt80,rt80,rt3,rt80,rt80,rt80,rt184,rt80,rt80,(142774599,1861283),(147829737,1788356),rt425,rt426],
quote90 11901 67741991528 6511145227 170456489 1529890 165795388 1583134 [rt1,rt0,rt1,rt0,rt1,rt25,rt1,(202925723,1260891),rt0,rt0,rt3,rt0,rt0,rt2,rt1,rt0,rt0,(158270141,1669095),rt5,(93273915,2920111),(40254380,6944631),rt25,rt1,(139973218,1903482),(150153723,1761809)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt167,rt167,rt167,rt3,rt167,rt167,rt167,rt3,rt167,(81663159,3355001),(141075614,1886876),(143253606,1854068),(139973218,1903482),(150153723,1761809)],
quote90 11901 123366550277 4211176221 202924386 1260898 0 0 [rt0,rt1,rt1,rt1,rt3,rt1,rt2,rt47,rt3,rt54,rt49,rt11,rt141,rt3,rt3,rt2,rt2,rt119,rt2,rt48,rt110,rt0,rt1,rt24,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt9,rt9,rt9,rt7,rt9,rt9,rt9,rt7,rt9,rt111,rt194,rt122,rt24,rt23],
quote90 11901 123366550277 4061973469 170456489 1529890 0 0 [rt0,rt1,rt2,rt25,rt0,rt5,rt1,rt47,rt1,rt0,rt49,rt1,rt141,rt1,rt1,rt3,rt235,rt119,rt1,rt48,rt110,rt1,rt1,rt24,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt9,rt9,rt9,rt7,rt9,rt9,rt9,rt7,rt9,rt111,rt194,rt122,rt24,rt23],
quote90 11901 124746126335 4120632867 245437632 1020751 0 0 [rt1,rt1,rt5,rt1,rt1,rt5,rt0,(185782646,1402915),rt2,rt2,(139165230,1915653),rt1,(156208120,1692649),rt0,rt2,rt3,rt1,(141970577,1873395),rt5,(86510619,3157241),(36108754,7757520),rt5,(214177941,1197330),(139299225,1913634),(149692621,1767076)] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt216,rt216,rt216,rt125,rt125,rt125,rt216,rt125,rt125,rt125,rt216,rt125,(73253020,3756475),(139382415,1912381),(141562782,1879537),(139299225,1913634),(149692621,1767076)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt2,rt3,rt1,rt1,rt5,rt2,rt47,rt1,rt0,rt49,rt2,rt141,rt5,rt236,rt1,rt2,rt119,rt2,rt48,rt110,rt5,rt63,rt24,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt9,rt9,rt9,rt7,rt9,rt9,rt9,rt7,rt9,rt111,rt194,rt122,rt24,rt23],
quote90 11901 135530747310 3148831811 250671290 991188 0 0 [rt1,rt2,rt2,rt2,rt2,rt0,rt1,rt1,rt1,rt2,(184076918,1417047),rt18,rt8,rt8,rt3,rt0,rt0,rt2,rt2,(119988540,2242401),(47761845,5830554),rt0,rt0,(141193776,1885096),(150988749,1752270)] [rt253,rt253,rt253,rt253,rt253,rt253,rt253,rt253,rt8,rt54,rt2,rt254,rt254,rt254,rt8,rt254,rt254,rt254,rt2,rt254,rt254,(144141888,1840687),(149932262,1764339),(141193776,1885096),(150988749,1752270)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt5,rt0,rt5,rt1,rt342,rt1,rt47,rt1,rt0,rt49,rt472,rt141,rt5,rt1,rt0,rt3,rt119,rt0,rt48,rt110,rt1,rt1,rt24,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt9,rt9,rt9,rt7,rt9,rt9,rt9,rt7,rt9,rt111,rt194,rt122,rt24,rt23],
quote90 11901 130484423601 2841916693 202924386 1260898 0 0 [rt1,rt1,rt0,rt0,rt0,rt2,rt0,(239483950,1054382),rt3,rt3,(169316819,1542908),rt0,rt0,rt11,rt2,rt2,rt0,rt0,rt2,(107696886,2513196),(43932090,6350179),rt2,(222191400,1152064),rt532,(150562780,1757136)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt255,rt255,rt3,rt54,rt54,rt54,rt255,rt54,rt54,rt54,rt255,rt54,(89124046,3063886),(142577701,1864249),(146859349,1799753),rt532,(150562780,1757136)],
quote90 0 172237533265 0 202924386 1260898 0 0 [rt1,rt0,rt5,rt1,rt25,rt1,rt0,rt5,rt5,rt0,rt0,rt1,rt3,rt5,rt1,rt0,rt1,rt2,rt3,(160153501,1647581),(63749647,4336958),rt1,(242032503,1039986),(143793061,1845942),(152767009,1731957)] [rt237,rt237,rt237,rt237,rt237,rt237,rt237,rt237,rt1,rt1,rt2,rt256,rt256,rt256,rt0,rt256,rt256,rt256,rt237,rt256,rt256,(150671787,1755891),(159973502,1649637),(143793061,1845942),(152767009,1731957)],
quote90 11901 130484423601 3773059817 202924386 1260898 0 0 [rt18,rt3,rt8,rt3,rt2,rt0,rt1,(218881563,1170760),rt2,rt2,rt3,rt2,rt11,rt1,rt2,rt1,rt3,rt8,rt2,(99568822,2729533),(57453369,4826097),rt1,rt1,(142769417,1861361),(152066699,1739957)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,(174724149,1494533),rt0,rt2,rt257,rt257,rt257,rt2,rt257,rt257,rt257,(174724149,1494533),rt257,(116554362,2308357),(144827333,1830362),(144827333,1830362),(142769417,1861361),(152066699,1739957)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt0,rt2,rt5,rt2,rt1,rt1,rt47,rt5,rt2,rt49,rt5,rt141,rt5,rt1,rt0,rt3,rt119,rt1,rt48,rt110,rt1,rt1,rt24,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt9,rt9,rt9,rt7,rt9,rt9,rt9,rt7,rt9,rt111,rt194,rt122,rt24,rt23],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt1,rt3,rt0,rt1,rt1,rt5,rt47,rt5,rt1,rt49,rt5,rt3,rt5,rt0,rt0,rt2,rt119,rt1,rt48,rt110,rt1,rt63,rt24,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt9,rt9,rt9,rt7,rt9,rt9,rt9,rt7,rt9,rt111,rt194,rt122,rt24,rt23]]
private theorem success : checkAll pk2_29_12_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28806560689497484,47386444412821800,45399871518622344,58071112087837008,41072526222626688,53217338417068600,54496163401302736,60732332441635024⟩,⟨28806556040034236,41810930183873864,40874418461215944,50871113296804800,37883370534549840,47554773466239808,48245372227490016,54909095850929208⟩,⟨27224474256876308,36501820860748128,35594728459501456,43682801890421928,33958261371501008,41903437195340256,40201826419838608,46937411500499216⟩,⟨21628689958123620,34344296647211604,35594726711981632,41801852833385720,33105331915559700,40055720139950840,40201824672318784,45370994617942048⟩,⟨20152664029270640,33436037331428200,34042943155307588,40478213025023208,31549548803983072,39121888942242480,38982526783812400,44117127308648384⟩,⟨13047929775307042,33176756942654564,32306658118497308,39597940917268168,26536376316204708,36685431880592984,37316642047742064,42993391411724840⟩,⟨10776731576392094,23807609823501896,26804163733693504,37763316352057688,22134548773169336,34876753328069476,32487765124149376,40384575432108808⟩,⟨10776722576290882,20596714175124776,24336824560958000,35132088891137104,22134539773068124,31817427150451444,32487756124048164,38488595658767920⟩,⟨5567207512,13743985592660080,21624803792341724,32225013576251788,13080898707771544,26935579159993472,28726283887971692,36206410045196776⟩,⟨3885240700,12057605993459824,21624802110374912,30924372656995400,13080897025804732,25235616686342988,28726282206004880,35288601472772896⟩,⟨3761056144,12057605869275268,21624801986190356,30924372532810844,13080896901620176,25235616562158432,28726282081820324,35288601348588340⟩,⟨2828799032,10174649276667122,11262403676866102,29591216382331916,13080895969363064,23493155818425556,24343296817430132,34347848353612736⟩,⟨2728288400,10174649176156490,11262403576355470,21437050024223560,12457996195492238,22858941120688332,23720397043559308,34121341968755396⟩]
private theorem credit : claim92 pk2_29_12_8_0 mn introIndices startCap (flat92 62755168794995944) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_12_8_0 lg 62755168794995944 ≤ 102397304360004738 := by decide +kernel
theorem cert : Cert pk2_29_12_8_0 vx1 102397304360004738 := approve _ lg mn tickets _ success 62755168794995944 qs92 credit amount
theorem total : totalFee pk2_29_12_8_0 102397304360004738 ≤ 105841233321237117 := by decide +kernel
end pk2_29_12_8_0_v
namespace pk2_29_13_12_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,12724217858,540076208,50767300],
vx0,
![0,112079836033,0,2021263851],
![10247365586,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![331300261463,771831613287,181378510663,137047673],
![16963074245853,0,0,40684322],
![925872981612,0,0,0],
![27200790466150,359562489894,0,0],
![26707074473190,177988316575,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx8
  | some i => match i.val with
    | 1 => ![720380386672,55813538277,13372967326,223247340]
    | 3 => ![1305883058491,69211064631,23208622326,184914927]
    | 4 => ![1005908865111,69785424526,18084955266,204553387]
    | 5 => vx36
    | 7 => vx8
    | 9 => ![1328604353086,108586738643,24158996321,556381394]
    | 10 => vx8
    | 12 => ![2178135390146,114426799871,36203968612,490631377]
    | 13 => vx8
    | 15 => ![1922014078146,121350133624,31903567781,507400937]
    | 16 => ![2981883732146,188093774314,49699296081,438010057]
    | 17 => ![1962653289046,112744234498,27882501996,504739357]
    | 18 => vx36
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt0,rt0,rt0,rt203,rt5,rt204,rt2,rt227,rt205,rt533,rt473,rt0,rt474,rt0,rt534,rt475,rt1,rt476,rt477,rt5,rt535,rt164,rt217] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt73,rt73,rt73,rt218,rt73,rt73,rt73,rt218,rt73,rt478,rt164,(139243049,1914480),rt164,rt217],
quote90 11901 69210275859 6454654131 246419756 1015204 170892567 1526277 [rt3,rt3,rt0,rt0,rt0,rt0,rt1,rt1,rt1,rt2,rt479,rt8,rt480,rt8,rt11,rt0,rt1,rt481,rt11,rt482,rt483,rt1,rt0,rt219,rt220] [rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt3,rt11,rt8,rt74,rt74,rt74,rt11,rt74,rt74,rt74,rt3,rt74,rt484,(143483390,1850607),(145979799,1813002),rt219,rt220],
quote90 11901 69784640740 6432555890 237959878 1062991 172777179 1510663 [rt0,rt1,rt0,rt0,rt1,(247085834,1011441),rt5,rt536,rt0,rt537,rt538,rt0,rt539,rt0,rt0,rt0,(179922017,1451469),rt540,rt1,rt541,rt542,rt5,(215551182,1189573),rt258,rt259] [rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt97,rt97,rt97,rt260,rt97,rt97,rt97,rt260,rt97,rt543,(141239955,1884400),(142470438,1865865),rt258,rt259],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt2,rt1,rt0,rt0,rt1,rt3,rt1,rt37,rt8,rt11,rt38,rt8,rt103,rt11,rt137,rt1,rt120,rt104,rt0,rt105,rt106,rt1,rt1,rt24,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt15,rt50,rt15,rt15,rt15,rt50,rt15,rt107,rt221,rt122,rt24,rt23],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt3,rt2,rt3,rt5,rt0,rt53,rt2,rt37,rt0,rt58,rt38,rt1,rt103,rt1,rt2,rt0,rt120,rt104,rt1,rt105,rt106,rt25,rt63,rt24,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt15,rt50,rt15,rt15,rt15,rt50,rt15,rt107,rt221,rt122,rt24,rt23],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt1,rt2,rt0,rt2,rt2,rt1,rt1,rt229,rt0,rt230,rt231,rt1,(106056054,2552330),rt2,rt0,rt2,(166885588,1570680),(96389606,2821721),rt1,(67043145,4117126),(30582140,9183980),rt5,(213551813,1200866),rt427,rt428] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt101,rt101,rt101,rt126,rt126,rt126,rt429,rt126,rt126,rt126,rt429,rt126,(62041303,4457262),(139353431,1912818),(141148937,1885771),rt427,rt428],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt0,rt0,rt1,rt0,rt53,rt1,rt37,rt2,rt58,rt38,rt0,rt103,rt0,rt137,rt2,rt120,rt104,rt0,rt105,rt106,rt5,rt63,rt24,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt15,rt50,rt15,rt15,rt15,rt50,rt15,rt107,rt221,rt122,rt24,rt23],
quote90 11901 114425954791 4074370772 250671290 991188 0 0 [rt1,rt0,rt1,rt0,rt2,rt1,rt1,(208716213,1228182),rt1,rt18,(153714557,1721133),rt8,rt2,rt18,rt2,rt0,rt0,(157550946,1677310),rt3,(100668560,2697644),(46137898,6041539),rt1,rt2,(141732667,1876978),(151357423,1748059)] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt3,rt11,rt3,rt343,rt343,rt343,rt8,rt343,rt343,rt343,rt3,rt343,(93598919,2908851),(145706870,1817114),(149398918,1770431),(141732667,1876978),(151357423,1748059)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt5,rt2,rt5,rt1,rt53,rt5,rt37,rt0,rt58,rt38,rt430,rt103,rt2,rt137,rt2,rt120,rt104,rt3,rt105,rt106,rt5,rt63,rt24,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt15,rt50,rt15,rt15,rt15,rt50,rt15,rt107,rt221,rt122,rt24,rt23],
quote90 11901 121349343159 3278238632 250671290 991188 0 0 [rt0,rt2,rt0,rt1,rt1,rt2,rt2,(221552491,1155673),rt8,rt11,(135639663,1968759),rt2,(153062531,1728581),rt3,rt0,rt11,rt0,(139111691,1916459),rt1,(88886638,3072111),(41448063,6741587),rt0,rt1,rt431,rt544] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,(101156655,2683491),rt2,rt127,rt127,rt127,rt2,rt127,rt127,rt127,rt8,rt127,(84084756,3256208),(143791401,1845967),(146453438,1805868),rt431,rt544],
quote90 0 188092984468 0 250671290 991188 0 0 [rt1,rt2,rt5,rt0,rt25,rt5,rt0,rt25,rt1,rt1,rt0,rt25,rt2,rt0,rt25,rt2,rt0,rt0,rt0,(137642060,1938597),(60855327,4548612),rt1,rt1,rt432,rt433] [rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt1,rt128,rt128,rt128,(237395343,1066180),rt128,rt128,rt128,rt0,rt128,(123455838,2175809),(151717911,1743941),(158642293,1664844),rt432,rt433],
quote90 11901 112743444557 4498182396 250671290 991188 0 0 [rt2,rt8,rt18,rt11,rt2,rt0,rt0,(193628428,1337914),rt0,rt1,rt54,rt3,rt2,rt2,rt3,rt0,rt3,rt8,rt3,(77870021,3526606),(42192205,6617724),rt0,(217410368,1179070),(141091180,1886641),(150918559,1753072)] [rt261,rt261,rt261,rt261,rt261,rt261,rt261,rt261,rt485,rt485,rt485,rt344,rt344,rt344,rt485,rt344,rt344,rt344,rt485,rt344,(85594381,3194620),(143699283,1847354),(143699283,1847354),(141091180,1886641),(150918559,1753072)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt1,rt3,rt5,rt0,rt53,rt0,rt37,rt3,rt58,rt38,rt1,rt103,rt0,rt137,rt0,rt120,rt104,(214279725,1196755),rt105,rt106,rt1,rt1,rt24,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt15,rt50,rt15,rt15,rt15,rt50,rt15,rt107,rt221,rt122,rt24,rt23],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt1,rt3,rt2,(310326163,781514),rt53,rt5,rt37,rt0,rt58,rt38,rt430,rt103,rt2,rt137,rt0,rt120,rt104,rt1,rt105,rt106,rt1,rt63,rt24,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt15,rt50,rt15,rt15,rt15,rt50,rt15,rt107,rt221,rt122,rt24,rt23]]
private theorem success : checkAll pk2_29_13_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19634232238198964,38214115961523280,36227543067323816,48898783636538496,31900197771328164,44045009965770080,45323834950004216,51560003990336496⟩,⟨19634224814310720,32638598958150352,31702087235492436,41698782071081280,28711039308826328,38382442240516288,39073041001766496,45736764625205696⟩,⟨19634224092649524,28931888266748644,26422396704564236,34510470135484708,24785929616563788,32731105440402996,31029494664901388,37765079745561992⟩,⟨16987058440691728,26769638411944088,26422394332108308,32629520453512392,24785927244107860,30883387760077480,31029492292445460,36198662238068720⟩,⟨15602900366665616,26070880340209076,25374021318003764,31506677320006188,24228862827218292,30135211637550676,29981350542761488,34965422679912180⟩,⟨12968678148362912,25859843321284268,21952369540733080,30827202050025140,19826172165451316,29008720967815052,28607204523218364,33908511856971404⟩,⟨6878906665469302,17890605616678210,19385598294516812,29407954421988672,16104502324183782,27544756681482360,24518868196246576,31779012877966048⟩,⟨5805758062207250,15246766501047698,17181148091114370,27001649830472184,16104497688680350,24798024309844304,24518863560743144,30035896582282888⟩,⟨9005630896,12227640399904552,14906069665213700,24650672744468036,13027973886818500,20631663025466588,21311005292942560,28154158445520560⟩,⟨6893570068,10727315417380700,14906067553152872,23455013812866800,13027971774757672,19698692920933600,21311003180881732,27314505639891880⟩,⟨5084778496,10727313608589128,14906065744361300,23455012004075228,13027969965966100,19698691112142028,21311001372090160,27314503831100308⟩,⟨3604052196,9134632005980874,7967817379482813,22229462283320008,9390627585452088,18742397439131768,17358441360882704,26453860389466960⟩,⟨3503472732,9134631905401410,7967817278903349,17102445680832030,8943454914329772,18284884698878452,16911268689760388,26252698474309068⟩]
private theorem credit : claim92 pk2_29_13_12_0 mn introIndices startCap (flat92 53582836323839632) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_13_12_0 lg 53582836323839632 ≤ 90396240088077175 := by decide +kernel
theorem cert : Cert pk2_29_13_12_0 vx1 90396240088077175 := approve _ lg mn tickets _ success 53582836323839632 qs92 credit amount
theorem total : totalFee pk2_29_13_12_0 90396240088077175 ≤ 93802229389247854 := by decide +kernel
end pk2_29_13_12_0_v
namespace pk2_29_13_13_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,9495590340,540076208,0],
![0,115308463551,0,10418397],
![0,0,0,44898297],
![10247365586,0,0,2016714457],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![331300261463,767829495106,181378510663,137047673],
![16963074245853,0,0,40684322],
![28126663447762,0,0,0],
![0,541552924649,0,0],
vx35] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1282094379450,108686646744,21158028104,554761906]
  | some i => match i.val with
    | 1 => ![720380386672,55813538277,13372967326,223247340]
    | 3 => ![1305883058491,69211064631,23208622326,184914927]
    | 4 => ![1005908865111,69785424526,18084955266,204553387]
    | 5 => vx8
    | 7 => vx36
    | 9 => ![1328604353086,108586635130,24158996321,556381394]
    | 10 => vx8
    | 12 => ![2413252213146,131113375556,40151696161,475238597]
    | 13 => vx36
    | 15 => ![2247622201636,121350239059,37370685928,486082017]
    | 16 => ![3636130554443,197488346310,60684423760,395175117]
    | 17 => ![1771529943146,109512036850,25337269574,541398530]
    | 18 => ![1310020575678,109168269078,21426940661,547469177]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt0,rt0,rt0,rt203,rt5,rt204,rt2,rt227,rt205,rt533,rt473,rt2,rt474,rt3,rt534,rt475,rt0,rt476,rt477,rt25,rt535,rt164,rt217] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt73,rt73,rt73,rt218,rt73,rt73,rt73,rt218,rt73,rt478,rt164,(139243049,1914480),rt164,rt217],
quote90 11901 69210275859 6454654131 246419756 1015204 170892567 1526277 [rt1,rt1,rt0,rt0,rt0,rt3,rt0,rt545,rt2,rt3,rt479,rt3,rt480,rt11,rt3,rt2,rt0,rt481,rt11,rt482,rt483,rt0,rt0,rt219,rt220] [rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt3,rt8,rt3,rt74,rt74,rt74,rt3,rt74,rt74,rt74,rt2,rt74,rt484,(143483390,1850607),(145979799,1813002),rt219,rt220],
quote90 11901 69784640740 6432555890 237959878 1062991 172777179 1510663 [rt1,rt1,rt2,rt1,rt5,rt1,rt1,rt536,rt2,rt537,rt538,rt1,rt539,rt0,rt0,rt2,rt0,rt540,rt1,rt541,rt542,rt5,rt1,rt258,rt259] [rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt97,rt97,rt97,rt260,rt97,rt97,rt97,rt260,rt97,rt543,(141239955,1884400),(142470438,1865865),rt258,rt259],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt2,rt0,rt1,rt3,rt0,rt0,rt3,rt37,rt2,rt18,rt38,rt54,rt103,rt8,rt2,rt1,rt3,rt104,rt1,rt105,rt106,rt0,rt63,rt24,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt18,rt15,rt15,rt15,rt54,rt15,rt15,rt15,rt50,rt15,rt107,rt221,rt122,rt24,rt23],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt0,rt0,rt2,rt0,rt2,rt53,rt1,rt37,rt0,rt58,rt38,rt2,rt103,rt0,rt137,rt0,rt120,rt104,rt0,rt105,rt106,rt1,rt1,rt24,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt15,rt50,rt15,rt15,rt15,rt50,rt15,rt107,rt221,rt122,rt24,rt23],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt1,rt1,rt5,rt0,rt1,rt340,rt3,rt229,rt0,rt230,rt231,rt0,(106056054,2552330),rt0,rt0,rt0,(166885588,1570680),(96389606,2821721),rt1,(67043145,4117126),(30582140,9183980),rt25,rt1,rt427,rt428] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt101,rt101,rt101,rt126,rt126,rt126,rt429,rt126,rt126,rt126,rt429,rt126,(62041303,4457262),(139353431,1912818),(141148937,1885771),rt427,rt428],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt0,rt3,rt0,rt0,rt53,rt2,rt37,rt0,rt58,rt38,rt2,rt103,rt2,rt137,rt0,rt120,rt104,rt1,rt105,rt106,rt5,rt63,rt24,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt15,rt50,rt15,rt15,rt15,rt50,rt15,rt107,rt221,rt122,rt24,rt23],
quote90 11901 131112591028 3342587602 250671290 991188 0 0 [rt1,rt3,rt0,rt0,rt1,rt2,rt0,(245495911,1020422),rt0,rt8,rt2,rt8,rt2,rt18,rt2,rt0,rt2,rt2,rt8,(111484250,2422866),(50443121,5514118),rt1,rt0,rt546,rt547] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt8,rt2,rt168,rt168,rt168,rt8,rt168,rt168,rt168,rt3,rt168,(102332828,2649386),(147465253,1792519),(152102841,1739544),rt546,rt547],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt2,rt25,rt0,rt5,rt0,rt53,rt0,rt37,rt0,rt58,rt38,rt430,rt103,rt0,rt137,rt2,rt120,rt104,rt0,rt105,rt106,rt5,rt1,rt24,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt15,rt50,rt15,rt15,rt15,rt50,rt15,rt107,rt221,rt122,rt24,rt23],
quote90 11901 121349343159 3278238632 250671290 991188 0 0 [rt2,rt2,rt0,rt2,rt1,rt1,rt3,rt1,rt8,rt2,(158618353,1665117),rt2,rt0,rt18,rt2,rt3,rt2,(162553594,1620165),rt0,(103865045,2604956),(47410270,5876231),rt1,(227242683,1123530),(141939529,1873862),(151498944,1746442)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt11,rt345,rt345,rt345,rt2,rt345,rt345,rt345,rt8,rt345,(96180151,2827795),(146226545,1809285),(150198039,1761303),(141939529,1873862),(151498944,1746442)],
quote90 0 197487554302 0 250671290 991188 0 0 [rt5,rt2,rt5,rt2,rt5,rt25,rt2,rt1,rt2,rt0,rt0,rt5,rt2,rt2,rt5,rt1,rt3,rt0,rt2,(167738300,1560940),(72835240,3779288),rt5,rt5,rt548,rt549] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt1,rt1,rt169,rt169,rt169,rt5,rt169,rt169,rt169,rt1,rt169,(147759217,1789161),(156610867,1688049),(166166353,1578896),rt548,rt549],
quote90 11901 109511247610 4630291170 202924386 1260898 0 0 [rt3,rt3,rt8,rt2,rt0,rt0,rt1,(175953203,1484350),rt2,rt1,(125019752,2145772),rt0,rt8,rt2,rt3,rt0,rt3,(128277700,2083201),rt3,(70896782,3885136),(38692549,7230697),rt2,rt1,(140522208,1895212),(150529306,1757519)] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt486,rt486,rt486,rt346,rt346,rt346,rt486,rt346,rt346,rt346,rt486,rt346,(78494707,3496965),(141955973,1873615),(141955973,1873615),(140522208,1895212),(150529306,1757519)],
quote90 11901 109167477782 4917346062 175841686 1485274 0 0 [rt3,rt0,rt0,rt1,rt1,rt550,rt1,(148798137,1777294),rt3,rt551,rt552,rt0,rt553,rt0,(192693090,1345663),rt0,rt2,rt554,(217495153,1178592),(60183551,4601738),rt555,rt5,(210720667,1216859),rt262,rt263] [(102972731,2630831),rt170,rt170,rt170,rt170,rt170,rt170,rt170,rt11,rt11,rt11,rt171,rt171,rt171,rt264,rt171,rt171,rt171,rt264,rt171,rt556,(139214448,1914911),(139277666,1913959),rt262,rt263],
quote90 11901 108685863174 4935875749 172093201 1516330 0 0 [rt0,rt0,rt0,rt3,rt5,(200389864,1281896),rt5,(146930692,1798679),rt0,(146860750,1799732),(90479488,3016926),(233312909,1089241),(102371808,2648255),rt1,(190334211,1365206),rt2,(146608778,1803528),(93041160,2928175),rt1,(59446805,4660001),(29730497,9450868),rt1,(210442001,1218433),rt557,rt558] [rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt172,rt172,rt172,rt559,rt172,rt172,rt172,rt559,rt172,(60313594,4591453),(139005595,1918057),(139093479,1916733),rt557,rt558]]
private theorem success : checkAll pk2_29_13_13_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨16788419137368708,35368302860693028,33381729966493564,46052970535708240,29054384670497908,41199196864939824,42478021849173960,48714190889506240⟩,⟨16788411713480460,29792785857320088,28856274134662172,38852968970251024,25865226207996064,35536629139686036,36227227900936240,42890951524375432⟩,⟨16788410991819256,26086075165918372,23576583603733968,31664657034654440,21940116515733516,29885292339572764,28183681564071120,34919266644731720⟩,⟨14141245262564656,23923825233817020,23576581153981244,29783707275385324,21940114065980792,28037574581950448,28183679114318396,33352849059941648⟩,⟨12757087263632018,23225067237175500,22528208214970192,28660864216972616,21383049724184720,27289398534517128,27135537439727920,32119609576878604⟩,⟨2980218663108184,23014030542601748,21306817772897832,27981389271342884,17485588365062866,26162908189132924,25761391744536092,31062699078289168⟩,⟨2184091772923723,14564344608148196,16070645891731654,26562143213333424,14072559492956494,24836456958443800,21673056987591388,28933201669310892⟩,⟨19957653828,11591927376909518,12783411473652186,24043203413104392,13697765562128152,22252115725067428,21673054772735276,27190087794275040⟩,⟨15940079080,11591923359334770,7857512546708019,17778360951622656,9398255421196170,19837618654631196,18183519113008076,25308346060057216⟩,⟨8770800880,10169596261313540,7857505377429819,16561071769471494,9398248251917970,18394263732144032,18183511943729876,24434126995435564⟩,⟨7272250976,10169594762763636,7857503878879915,16561070270921590,8918543343114100,18278185867555932,18183510445179972,24434125496885660⟩,⟨6492210316,8711716055761373,7857503098839255,15313355427686144,8918542563073440,16936418152193192,16776039169702378,23538057524117960⟩,⟨512331224,8711710075882281,6601639884255998,15313349447807052,7625701453453410,16544759691531632,14227340825378184,23146399063456400⟩]
private theorem credit : claim92 pk2_29_13_13_0 mn introIndices startCap (flat92 50737023223009376) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_13_13_0 lg 50737023223009376 ≤ 87550426987242079 := by decide +kernel
theorem cert : Cert pk2_29_13_13_0 vx1 87550426987242079 := approve _ lg mn tickets _ success 50737023223009376 qs92 credit amount
theorem total : totalFee pk2_29_13_13_0 87550426987242079 ≤ 90956416288412758 := by decide +kernel
end pk2_29_13_13_0_v
namespace pk2_29_13_5_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,12131345769,918302300,115894385],
![0,164782619817,0,0],
vx0,
![488284495761,0,0,1911223771],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,221225367382,196843081831,0],
![18267277176613,505881024941,0,0],
![30320760653500,357782109189,0,0],
vx0,
![26371851282980,172384006550,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1284515612223,108716309812,21174528561,554283506]
  | some i => match i.val with
    | 1 => ![720380391536,55813609401,13372967326,223248057]
    | 3 => ![1387723429491,70052089372,21622314806,190114817]
    | 4 => ![1049135779371,69641499644,17402803846,206925257]
    | 5 => vx37
    | 7 => vx37
    | 9 => ![1328604353086,108586756920,24158996321,556381394]
    | 10 => vx37
    | 12 => ![2648885568146,123808104582,38177428681,481226929]
    | 13 => vx37
    | 15 => ![2396255482167,121058810088,35029130346,493769747]
    | 16 => ![4015410384076,197488346310,55207184041,413380687]
    | 17 => ![1675964543451,109512259131,26052800281,546449467]
    | 18 => ![1309723330146,109077824318,21488668176,548430687]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt2,rt1,rt0,rt203,rt5,rt204,rt1,rt227,rt205,(239727933,1053004),(141287333,1883687),rt0,(195567520,1321849),rt0,(150639840,1756256),(128409740,2080665),rt3,(61081318,4530740),(32659695,8591237),rt5,(227085699,1124417),rt339,rt516] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt144,rt144,rt144,rt517,rt144,rt144,rt144,rt517,rt144,rt144,rt339,(150094280,1762488),rt339,rt516],
quote90 11901 70051277540 6422297246 202924386 1260898 173652070 1503415 [rt0,rt0,rt3,rt1,rt0,rt3,rt1,rt1,rt3,rt3,rt468,rt8,(194150371,1333590),rt3,rt8,rt0,rt0,(176454592,1480196),rt8,(83682270,3272628),(44879408,6216044),rt1,(235634246,1076128),rt518,rt519] [rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt8,rt3,rt3,rt146,rt146,rt146,(146846328,1799949),rt146,rt146,rt146,rt3,rt146,rt146,(153850777,1719577),(155744518,1697945),rt518,rt519],
quote90 11901 69640713468 6438093379 228984198 1113693 172304923 1514576 [rt1,rt2,rt0,rt3,rt1,rt1,rt5,rt469,rt0,rt470,rt471,rt0,(167329415,1565610),rt0,rt0,rt1,rt0,rt2,rt1,(72121966,3818236),(38679530,7233214),rt1,(231261696,1100828),rt520,rt521] [rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt211,rt211,rt211,rt147,rt147,rt147,rt211,rt147,rt147,rt147,rt211,rt147,rt147,(152414470,1735984),(152854442,1730958),rt520,rt521],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt0,rt1,rt3,rt0,rt5,rt0,rt0,rt37,rt3,rt3,rt38,rt8,rt228,rt8,rt0,rt0,rt2,rt212,rt3,rt213,rt214,rt0,rt2,rt134,rt121] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt29,rt29,rt29,rt11,rt29,rt29,rt29,rt136,rt29,rt29,rt193,rt215,rt134,rt121],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt0,rt3,rt0,rt1,rt3,rt53,rt2,rt37,rt0,rt58,rt38,rt3,rt228,rt0,rt247,rt0,(148787021,1777421),rt212,rt2,rt213,rt214,rt5,rt525,rt134,rt121] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt29,rt29,rt29,rt136,rt29,rt29,rt29,rt136,rt29,rt29,rt193,rt215,rt134,rt121],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt0,rt0,rt1,rt2,rt0,rt340,rt0,rt229,rt1,rt230,rt231,rt0,(143923380,1843979),rt2,rt0,rt0,(169441170,1541488),(130805526,2041578),rt1,(68704871,4013664),(33269038,8430969),rt1,rt1,rt522,rt523] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt101,rt101,rt101,rt148,rt148,rt148,rt524,rt148,rt148,rt148,rt524,rt148,rt148,rt193,(152000168,1740717),rt522,rt523],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt0,rt2,rt0,rt1,rt53,rt2,rt37,rt0,rt58,rt38,rt0,rt228,rt2,rt247,rt2,rt2,rt212,rt0,rt213,rt214,rt5,rt525,rt134,rt121] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt29,rt29,rt29,rt136,rt29,rt29,rt29,rt136,rt29,rt29,rt193,rt215,rt134,rt121],
quote90 11901 123807313343 3662956500 202924386 1260898 0 0 [rt2,rt0,rt0,rt3,rt0,rt1,rt2,rt1,rt3,rt2,(186936167,1393358),rt2,rt8,rt8,rt8,rt0,rt0,rt1,rt8,(107111536,2527157),(57444700,4826862),rt0,(244496092,1026070),(153985316,1718040),(159057146,1660105)] [rt265,rt265,rt265,rt265,rt265,rt265,rt265,rt265,rt2,rt18,rt8,rt266,rt266,rt266,rt8,rt266,rt266,rt266,rt8,rt266,rt266,(153985316,1718040),(161601834,1631037),(153985316,1718040),(159057146,1660105)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt5,rt1,rt5,rt2,rt53,rt5,rt37,rt1,rt58,rt38,(236779360,1069660),rt228,rt0,rt247,rt0,(148787021,1777421),rt212,rt0,rt213,rt214,rt1,rt1,rt134,rt121] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt29,rt29,rt29,rt136,rt29,rt29,rt29,rt136,rt29,rt29,rt193,rt215,rt134,rt121],
quote90 11901 121058020059 3292153196 250671290 991188 0 0 [rt0,rt0,rt2,rt0,rt2,rt0,rt2,rt1,rt3,rt18,rt2,rt2,rt2,rt8,rt0,rt18,rt0,rt0,rt1,(98486061,2760930),(52818793,5259479),rt0,(241233607,1044499),(153233239,1726631),(158542624,1665982)] [rt267,rt267,rt267,rt267,rt267,rt267,rt267,rt267,rt8,rt8,rt8,rt268,rt268,rt268,rt8,rt268,rt268,rt268,rt8,rt268,rt268,(153233239,1726631),(159445465,1655669),(153233239,1726631),(158542624,1665982)],
quote90 0 197487554302 0 250671290 991188 0 0 [rt5,rt2,rt5,rt0,rt25,rt1,rt2,rt5,rt1,rt2,rt1,rt5,rt0,rt0,rt5,rt0,rt2,rt0,rt5,(153768399,1720518),(82467127,3322202),rt25,rt5,(158053444,1671570),(161840292,1628313)] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt1,rt1,rt269,rt269,rt269,(269834005,923835),rt269,rt269,rt269,rt0,rt269,rt269,(170298641,1531693),(173266050,1506613),(158053444,1671570),(161840292,1628313)],
quote90 11901 109511247610 4630291170 224961680 1136415 0 0 [rt8,rt2,rt11,rt2,rt1,rt1,rt0,(180922163,1443183),rt0,rt2,(118275548,2275300),rt2,rt2,rt2,rt3,rt5,rt2,rt2,rt3,(73893375,3721509),(39629550,7056870),rt2,(231931710,1097043),(151088942,1751126),rt121] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt487,rt487,rt487,rt270,rt270,rt270,rt487,rt270,rt270,rt270,rt487,rt270,rt270,(150074589,1762713),(153297294,1725900),(151088942,1751126),rt121],
quote90 11901 109076960133 4920828647 175801778 1485605 0 0 [rt2,rt3,rt1,rt5,rt3,(204708229,1250822),rt1,(149226804,1772397),rt3,rt3,(92429304,2949373),rt2,(142427736,1866508),rt0,(196552336,1313690),rt0,(151398415,1747591),(129446201,2062054),(221851134,1153986),(61388904,4506415),(32923308,8520257),rt5,rt1,(149998646,1763580),(156329728,1691260)] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,(103913301,2603557),(103913301,2603557),(103913301,2603557),rt271,rt271,rt271,(107725758,2512507),rt271,rt271,rt271,(107725758,2512507),rt271,rt271,rt339,(150171176,1761609),(149998646,1763580),(156329728,1691260)],
quote90 11901 108715414398 4934738792 172418200 1513637 0 0 [rt3,rt1,rt2,rt2,rt1,(200768302,1278761),rt0,(147045276,1797317),rt2,rt2,(90650359,3011006),rt1,(140430932,1896587),rt0,rt0,rt1,rt2,(127631395,2095614),rt1,(60528247,4574478),(32461731,8644540),rt1,rt1,(149923603,1764438),(156278388,1691847)] [rt272,rt272,rt272,rt272,rt272,rt272,rt272,rt272,(101913328,2661550),(101913328,2661550),(101913328,2661550),rt273,rt273,rt273,(106215469,2548528),rt273,rt273,rt273,(106215469,2548528),rt273,rt273,(149856886,1765200),(149956012,1764067),(149923603,1764438),(156278388,1691847)]]
private theorem success : checkAll pk2_29_13_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨16788471406833944,35368355130158260,33381782235958796,46053022805173472,29054436939963140,41199249134405056,42478074118639192,48714243158971472⟩,⟨16788464918539072,29792839062378704,28856327339720784,38853022175309632,25865279413054680,35536682344744644,36227281105994848,42891004729434040⟩,⟨16788463961278152,26086128135377272,23576636573192864,31664710004113336,21940169485192420,29885345309031660,28183734533530016,34919319614190616⟩,⟨14141291171918570,23923871143170932,23576627063335156,29783753184739240,21940159975334712,28037620491304364,28183725023672308,33352894969295564⟩,⟨12757126276225620,23225106249769100,22528247227563792,28660903229566216,21383088736778324,27289437547110728,27135576452321520,32119648589472200⟩,⟨2801882264505468,23014069147500656,20175205645433632,27981427876242100,18411012149780636,26162946794032212,25761430349435276,31062737683188384⟩,⟨2801868632151464,14571811180785164,15211385332814438,26562168892819112,14738262073832474,24836482637929580,21673082667077136,28933227348796668⟩,⟨46640621060,11745926327197764,13196265865348000,23836921278925860,13796084556697396,22411966932144672,21673081455702488,27190114477242272⟩,⟨32562266760,11745912248843464,7852093277208594,17791969458177400,9500846049080970,19609250952913092,18262925679182008,25308362682244896⟩,⟨31698722636,10304699153817536,7852092413664470,16572351885311950,9500845185536846,18196618437918828,18262924815637884,24443891020778944⟩,⟨30342569584,10304697797664484,7852091057511418,16572350529158898,9500843829383794,18196617081765776,18262923459484832,24443889664625892⟩,⟨18891559720,8714445071252463,7852079606501554,15322231951094676,8935954767676044,16950008765903948,16788015482617880,23557795645746156⟩,⟨8817251204,8714434996943947,6607795697093419,15322221876786160,7635892436790173,16557828991850124,14243679316632388,23165615871692328⟩]
private theorem credit : claim92 pk2_29_13_5_0 mn introIndices startCap (flat92 50737093077069136) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_13_5_0 lg 50737093077069136 ≤ 91077488679869651 := by decide +kernel
theorem cert : Cert pk2_29_13_5_0 vx1 91077488679869651 := approve _ lg mn tickets _ success 50737093077069136 qs92 credit amount
theorem total : totalFee pk2_29_13_5_0 91077488679869651 ≤ 94483477981040330 := by decide +kernel
end pk2_29_13_5_0_v
namespace pk2_29_13_8_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,16832177318,4823686766,1517378813],
vx0,
![0,79448155717,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,258102182424,175105400645,341679852],
![16665130317938,523078454545,0,448303308],
![28154901388065,0,0,0],
![0,556725503642,0,0],
vx44] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx6
  | some i => match i.val with
    | 1 => ![720380425972,55813535393,13372966690,223248205]
    | 3 => ![1192435681972,67656730633,25407561635,192341465]
    | 4 => ![901973829972,64628475358,19725127390,211359425]
    | 5 => vx6
    | 7 => vx32
    | 9 => ![1960710628806,124746916924,26874702701,487287610]
    | 10 => vx6
    | 12 => ![2599800861967,139062562730,38828270438,445445470]
    | 13 => vx6
    | 15 => ![2399219371886,130485217244,34626344194,458578170]
    | 16 => ![3476978768647,172068137033,53556516870,388014910]
    | 17 => ![2739477614527,129825361004,28647389464,436301490]
    | 18 => vx6
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt5,rt2,rt1,rt2,rt1,rt1,rt232,rt1,rt2,rt233,rt1,(154744287,1709371),rt1,rt0,rt0,rt0,rt526,rt0,rt527,rt528,rt25,(211188469,1214216),rt234,rt424] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt96,rt96,rt96,rt27,rt96,rt96,rt96,rt27,rt96,rt529,rt234,(139586864,1909301),rt234,rt424],
quote90 11901 67655934624 6514456200 170456489 1529890 165495009 1586565 [rt0,rt1,rt1,rt1,rt0,rt0,rt5,(249322609,998806),rt1,rt2,rt3,rt11,(192137755,1350264),rt18,rt2,rt2,rt0,rt0,rt8,rt530,rt531,rt2,rt2,rt425,rt426] [rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt8,rt3,rt3,rt80,rt80,rt80,rt184,rt80,rt80,rt80,rt8,rt80,rt80,(142774599,1861283),(147829737,1788356),rt425,rt426],
quote90 11901 64627690761 6630965524 202924386 1260898 154925041 1707306 [rt0,rt2,rt0,rt0,rt5,rt5,rt5,rt0,rt0,rt1,(150676436,1755838),rt1,rt2,rt2,rt2,rt1,rt1,rt3,rt5,(96010127,2832725),(39095530,7152796),rt1,(217771019,1177033),(139784813,1906320),(150024829,1763281)] [rt185,rt185,rt185,rt185,rt185,rt185,rt185,rt185,rt185,rt185,rt185,rt347,rt347,rt347,rt185,rt347,rt347,rt347,rt185,rt347,(79312225,3458174),(140602304,1894005),(143937659,1843764),(139784813,1906320),(150024829,1763281)],
quote90 11901 123366550277 4211176221 211850218 1210478 0 0 [rt2,rt2,rt2,rt1,rt2,rt2,rt1,rt47,rt3,rt2,rt49,rt2,rt141,rt2,rt0,rt0,rt235,rt119,rt2,rt48,rt110,rt1,rt63,rt24,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt11,rt11,rt9,rt9,rt9,rt7,rt9,rt9,rt9,rt7,rt9,rt111,rt194,rt122,rt24,rt23],
quote90 11901 123366550277 4061973469 202924386 1260898 0 0 [rt0,rt0,rt0,rt5,rt2,rt5,rt0,rt47,rt3,rt1,rt49,rt0,rt141,rt0,rt0,rt3,rt2,rt119,rt2,rt48,rt110,rt5,rt1,rt24,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt9,rt9,rt9,rt7,rt9,rt9,rt9,rt7,rt9,rt111,rt194,rt122,rt24,rt23],
quote90 11901 124746126335 4120632867 246556834 1014429 0 0 [rt2,rt3,rt2,rt0,rt1,rt5,rt0,(186629820,1395896),rt1,rt0,(138370531,1927623),rt0,rt2,rt2,rt5,rt1,rt1,(141159857,1885607),rt1,(86844846,3143606),(35902556,7803334),rt5,(214304359,1196616),rt560,rt561] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt173,rt173,rt173,rt8,rt173,rt173,rt173,rt8,rt173,(72834710,3779317),(139298198,1913650),(141646339,1878279),rt560,rt561],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt0,rt2,rt0,rt0,rt5,rt0,rt47,rt5,rt0,rt49,rt2,rt2,rt5,rt1,rt0,rt235,rt119,rt1,rt48,rt110,rt1,rt63,rt24,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt9,rt9,rt9,rt7,rt9,rt9,rt9,rt7,rt9,rt111,rt194,rt122,rt24,rt23],
quote90 11901 139061779088 2993980372 250671290 991188 0 0 [rt5,rt1,rt1,rt0,rt1,rt3,rt1,rt5,rt0,rt3,rt0,rt11,rt8,rt18,rt8,rt3,rt1,rt2,rt3,(119594347,2249972),(47604936,5850940),rt1,rt3,(141168266,1885480),(150971296,1752470)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt8,rt54,rt3,rt274,rt274,rt274,rt8,rt274,rt274,rt274,rt11,rt274,rt274,(144077801,1841653),(149833714,1765464),(141168266,1885480),(150971296,1752470)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt5,rt0,rt1,rt0,rt342,rt5,rt47,rt5,rt0,rt49,rt5,rt141,rt1,rt0,rt0,rt3,rt119,rt2,rt48,rt110,rt5,rt63,rt24,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt9,rt9,rt9,rt7,rt9,rt9,rt9,rt7,rt9,rt111,rt194,rt122,rt24,rt23],
quote90 11901 130484423601 2841916693 202924386 1260898 0 0 [rt2,rt1,rt2,rt0,rt1,rt0,rt2,(240460665,1048865),rt8,rt11,(169316819,1542908),rt1,(190052228,1367542),rt8,rt3,rt8,rt1,rt0,rt3,(108082220,2504006),(43932090,6350179),rt2,(222337148,1151240),rt532,rt23] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt255,rt255,rt255,rt348,rt348,rt348,rt255,rt348,rt348,rt348,rt3,rt348,(89124046,3063886),(142577701,1864249),(146955682,1798340),rt532,rt23],
quote90 0 172067229541 0 327800896 720094 0 0 [rt1,rt0,rt5,rt3,rt5,rt5,rt2,rt5,rt1,rt0,rt0,rt5,rt2,rt0,rt1,rt0,rt0,rt1,rt1,(159945707,1649955),(63666934,4342783),rt5,(241953907,1040430),(143779614,1846144),(152757809,1732062)] [rt275,rt275,rt275,rt275,rt275,rt275,rt275,rt275,rt2,rt0,rt0,rt276,rt276,rt276,rt3,rt276,rt276,rt276,rt0,rt276,rt276,(150638004,1756277),(159921554,1650231),(143779614,1846144),(152757809,1732062)],
quote90 11901 129824568353 3800029915 250671290 991188 0 0 [rt8,rt3,rt18,rt0,rt2,rt2,rt3,(198940146,1293907),rt0,rt3,rt3,rt0,rt11,rt3,rt8,rt0,rt11,rt18,rt3,(91701523,2974588),(50162554,5544441),rt1,(216141340,1186239),(141584082,1879217),rt23] [rt277,rt277,rt277,rt277,rt277,rt277,rt277,rt277,(160918552,1638842),(160918552,1638842),rt2,rt349,rt349,rt349,rt3,rt349,rt349,rt349,rt3,rt349,(101763649,2665890),(142860508,1859989),(142860508,1859989),(141584082,1879217),rt23],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt1,rt1,rt5,rt0,rt5,rt0,rt47,rt5,rt1,rt49,rt5,rt141,rt5,rt1,rt0,rt0,rt3,rt2,rt48,rt110,rt25,rt63,rt24,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt9,rt9,rt9,rt7,rt9,rt9,rt9,rt7,rt9,rt111,rt194,rt122,rt24,rt23],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt5,rt0,rt1,rt5,rt342,rt5,rt47,rt1,rt1,rt49,rt472,rt2,rt1,rt1,rt1,rt3,rt119,rt1,rt48,rt110,rt1,rt63,rt24,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt9,rt9,rt9,rt7,rt9,rt9,rt9,rt7,rt9,rt111,rt194,rt122,rt24,rt23]]
private theorem success : checkAll pk2_29_13_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25980844496885112,44560728220209424,42574155326009960,55245395895224632,38246810030014304,50391622224456216,51670447208690360,57906616249022640⟩,⟨25980839847430560,38985213991270184,38048702268612264,48045397104201120,35057654341946164,44729057273636128,45419656034886336,52083379658325520⟩,⟨24398757737206760,33676104341078588,32769011939831924,40857085370752400,31132544851831476,39077720675670720,37376109900169072,44111694980829680⟩,⟨18802973352169284,31518580041257268,32769010106027308,38976136227431392,30279615309605368,37230003533996512,37376108066364456,42545278011987712⟩,⟨17326947423316306,30610320725473856,31217226549353256,37652496419068880,28723832198028732,36296172336288144,36156810177858064,41291410702694048⟩,⟨10222212726224014,30372902014612848,29480941069414356,36772223868185224,23710659267121732,33852988025035812,34490924998659096,40167674362641928⟩,⟨7819452892368320,20966457058088720,23978446684610540,34943845623272252,19350551283599720,32019704038372432,29662048075066412,37558858383025888⟩,⟨7819451431866556,17809948769919818,21500199922720644,32311126002672220,19350549823097956,28977924643741088,29662046614564648,35662886149284440⟩,⟨7027009572,13106429315434512,18764049834688404,29410890166260332,15520573680320000,24007649725430508,25900574360309616,33380700517534744⟩,⟨5351292808,11498277665677878,18764048158971640,28104527713663572,15520572004603236,22966289025773804,25900572684592852,32462891951360904⟩,⟨5158025746,11498277472410816,18764047965704576,28104527520396512,15520571811336174,22966288832506744,25900572491325792,32462891758093840⟩,⟨2526391712,9849921117385916,9970500679878162,26765505092460496,11811361209145662,21898893201334272,21781859362632116,31522137063741312⟩,⟨2423362520,9849921014356724,9970500576848970,19820419167843172,11248915454556758,21325132522878964,21219413608043208,31295630676365412⟩]
private theorem credit : claim92 pk2_29_13_8_0 mn introIndices startCap (flat92 59929452602369328) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_13_8_0 lg 59929452602369328 ≤ 99571588167373533 := by decide +kernel
theorem cert : Cert pk2_29_13_8_0 vx1 99571588167373533 := approve _ lg mn tickets _ success 59929452602369328 qs92 credit amount
theorem total : totalFee pk2_29_13_8_0 99571588167373533 ≤ 102977577468544212 := by decide +kernel
end pk2_29_13_8_0_v
namespace pk2_29_16_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,7787365052,1651183765,1673912072],
vx0,
vx0,
![110282368806,160146718220,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,69156709910,128664863964,0],
![9144780401149,459934102582,0,1576814643],
vx45,
vx46,
vx47] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx9
  | some i => match i.val with
    | 1 => ![720380400232,55813557906,13372966706,223247297]
    | 3 => ![1433907814571,71743744632,20727126773,147200581]
    | 4 => ![1073239900602,68528737533,17022420573,165899617]
    | 5 => vx9
    | 7 => vx9
    | 9 => ![2580960863430,136565381876,29628438670,447036002]
    | 10 => vx9
    | 12 => ![3604031862255,154880756101,36501527735,330268338]
    | 13 => vx9
    | 15 => ![3218370144076,150006540178,32540090390,353344898]
    | 16 => vx48
    | 17 => ![3461562408330,145626993328,32141114918,374080418]
    | 18 => vx9
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt0,rt0,rt2,rt5,rt0,rt165,rt2,rt2,rt142,rt1,rt1,rt1,rt0,rt25,rt0,(193456157,1339341),rt2,rt350,rt351,rt1,rt1,rt195,rt196] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt51,rt51,rt51,rt174,rt51,rt51,rt51,rt174,rt51,rt352,(106963672,2530683),rt434,rt195,rt196],
quote90 11901 71742963012 6357210965 250671290 991188 179202845 1457427 [rt2,rt1,rt0,rt2,rt3,rt2,rt2,rt0,rt2,rt8,rt3,rt8,rt1,rt8,rt11,rt0,rt8,rt0,rt3,rt353,rt354,rt2,rt2,rt435,rt436] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt2,rt8,rt18,rt40,rt40,rt40,rt11,rt40,rt40,rt40,rt3,rt40,rt40,(112051644,2409334),(149065319,1774242),rt435,rt436],
quote90 11901 68527953159 6480905966 223979160 1141965 168538756 1551796 [rt1,rt1,rt2,rt2,rt1,rt5,rt5,(205380209,1247026),rt0,rt0,rt0,rt2,rt0,rt2,rt1,rt2,rt0,rt2,rt1,rt355,rt356,rt1,(221689831,1154897),rt437,rt438] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt41,rt41,rt41,rt175,rt41,rt41,rt41,rt175,rt41,rt41,(109514174,2469853),(146527849,1804747),rt437,rt438],
quote90 11901 134544546632 3767153075 202924386 1260898 0 0 [rt3,rt2,rt1,rt0,rt0,rt2,rt3,rt28,rt3,rt8,rt62,rt3,rt357,rt8,rt0,rt1,rt0,rt0,rt1,rt59,rt60,rt0,rt0,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt4,rt10,rt10,rt10,rt8,rt10,rt10,rt10,rt30,rt10,rt10,rt94,rt34,rt22,rt20],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt2,rt0,rt3,rt5,rt1,rt222,rt0,rt28,rt1,rt0,rt0,rt0,rt357,rt0,rt0,rt3,rt0,rt138,rt0,rt59,rt60,rt5,rt79,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt94,rt34,rt22,rt20],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt1,rt2,rt0,rt0,rt2,rt5,rt0,rt1,rt1,rt0,rt0,rt1,rt2,rt1,rt0,rt0,rt358,rt0,(309699172,783718),rt359,rt360,rt5,rt488,rt197,rt198] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt42,rt42,rt42,rt176,rt42,rt42,rt42,rt176,rt42,rt42,(106990403,2530046),rt439,rt197,rt198],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt0,rt2,rt0,rt0,rt5,rt3,rt28,rt5,rt0,rt2,rt1,rt0,rt1,rt206,rt1,rt2,rt0,rt3,rt59,rt60,rt5,rt1,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt94,rt34,rt22,rt20],
quote90 11901 154879863871 2300287043 250671290 991188 0 0 [rt2,rt1,rt0,rt2,rt1,rt1,rt1,rt5,rt2,rt8,rt0,rt11,rt8,rt11,rt8,rt2,rt2,rt0,rt11,(104527921,2588777),(68012782,4056755),rt0,rt0,(146622825,1803316),(154439557,1712852)] [rt278,rt278,rt278,rt278,rt278,rt278,rt278,rt278,rt18,rt3,rt18,rt279,rt279,rt279,rt11,rt279,rt279,rt279,rt3,rt279,rt279,(114166254,2358900),(151272211,1749032),(146622825,1803316),(154439557,1712852)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt25,rt3,rt1,rt3,rt5,rt1,rt28,rt25,rt3,rt62,rt5,rt0,rt1,rt0,rt25,rt0,rt2,rt2,rt59,rt60,rt0,rt79,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt94,rt34,rt22,rt20],
quote90 11901 150005758017 1909512589 250671290 991188 0 0 [rt1,rt1,rt0,rt1,rt1,rt2,rt0,(225972791,1130703),rt3,rt8,(227125619,1124191),rt2,rt0,rt3,rt0,rt11,rt0,rt2,rt0,rt562,rt563,rt0,(224762714,1137539),rt440,rt441] [rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt3,rt71,rt81,rt81,rt81,rt489,rt81,rt81,rt81,rt2,rt81,rt81,(111545223,2421412),(148558898,1780027),rt440,rt441],
quote90 0 184455011816 0 202924386 1260898 0 0 [rt5,rt0,rt5,rt1,rt5,rt5,rt1,rt5,rt1,rt0,rt2,rt1,rt2,rt0,rt1,rt0,rt1,rt1,rt1,rt361,rt362,rt1,(238218089,1061533),rt442,rt443] [rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt2,rt0,rt2,rt44,rt44,rt44,rt1,rt44,rt44,rt44,rt3,rt44,rt44,(120438673,2233756),(157452348,1678436),rt442,rt443],
quote90 11901 145626153843 3154175681 250671290 991188 0 0 [rt11,rt2,rt3,rt3,rt3,rt1,rt1,(223202129,1146354),rt0,rt2,rt3,rt2,rt18,rt2,rt8,rt1,rt3,rt8,rt11,(92581584,2944097),(65404027,4220455),rt1,rt1,(146198695,1809705),(154149395,1716166)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt564,rt564,rt2,rt177,rt177,rt177,rt564,rt177,rt177,rt177,rt564,rt177,(81170910,3375083),(110540703,2445370),(148285627,1783148),(146198695,1809705),(154149395,1716166)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt2,rt2,rt5,rt0,rt5,rt2,rt28,rt25,rt1,rt2,rt1,rt0,rt5,rt206,rt1,rt0,rt0,rt2,rt59,rt60,rt5,rt1,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt94,rt34,rt22,rt20],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt2,rt2,rt0,rt5,rt5,rt1,rt28,rt0,rt1,rt62,rt0,rt2,rt1,rt0,rt25,rt186,rt138,rt2,rt59,rt60,rt5,rt79,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt94,rt34,rt22,rt20]]
private theorem success : checkAll pk2_29_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨34587927962468664,53167811685792984,51181238791593512,63852479360808184,46853893495597864,58998705690039776,60277530674273912,66513699714606200⟩,⟨34587927025974936,47592301169814560,46655789447156640,56652484282745488,43664741520490536,53336144452180504,54026743213430712,60690466836869912⟩,⟨30431074057220096,40466583593836408,41376099470283312,49464172901203776,39739632382282856,47684808206122232,45983197430620456,52718782511281056⟩,⟨23409237350502204,38132728982555968,41376084286122944,47583210407527024,37066831304806808,45837077714092240,45983182246460088,51152352192083344⟩,⟨21841197639612288,37081036349043480,39379753300148496,46022185902074864,35524730988786212,44629932558408720,44585086550065856,49868105141094592⟩,⟨15536644596144028,36611013334386712,37187432859952688,44904541225317160,30210974446749668,41278635629191728,42649322114286840,48660923436872008⟩,⟨13508945551470610,26187334846345664,31001488000102952,42534956472004056,25662981109996620,39005173748360176,37191028988737128,45606578517516624⟩,⟨11715899319056130,23143331883844976,29106672178807480,39765841259541400,24764962309930580,35801796090336608,37191021591206440,43586054566456128⟩,⟨26097428912,14518804538117080,25628514649836948,36441336427381856,15369714064213994,29976083672677104,32960173676374456,40954610782129248⟩,⟨25819076800,12737359052318568,25628514371484836,35114609550557976,15369713785861882,28183890804329520,32960173398022344,39973697975463664⟩,⟨25553442768,12737358786684536,25628514105850804,35114609284923944,15369713520227850,28183890538695488,32960173132388312,39973697709829632⟩,⟨22933124976,10722683576542354,13117137838448502,33754711901172596,15369710899910058,26346890513632336,28486825805233588,38968259747990528⟩,⟨22826974112,10722683470391490,13117137732297638,23839798375715016,14637820890578950,25602880553334328,27754935795902480,38719995458657856⟩]
private theorem credit : claim92 pk2_29_16_0_0 mn introIndices startCap (flat92 68536535257321296) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_16_0_0 lg 68536535257321296 ≤ 114319727290099646 := by decide +kernel
theorem cert : Cert pk2_29_16_0_0 vx1 114319727290099646 := approve _ lg mn tickets _ success 68536535257321296 qs92 credit amount
theorem total : totalFee pk2_29_16_0_0 114319727290099646 ≤ 117763656251332025 := by decide +kernel
end pk2_29_16_0_0_v
namespace pk2_29_16_16_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,7598055217,1651183765,111669208],
![0,8083149969,0,14748040],
![0,0,0,1547494826],
![110282368806,152252878087,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,69156709910,116495210204,0],
![5469566930429,363850807619,0,1912698866],
![9115534601955,142643138510,53871065132,0],
![28113860898054,486108010336,0,0],
vx49] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx10
  | some i => match i.val with
    | 1 => ![720380400232,55813541633,13372966706,223247297]
    | 3 => ![1433907814571,71743744632,20727126353,147200581]
    | 4 => ![1073239900602,68528737533,17022420447,165899617]
    | 5 => vx10
    | 7 => vx10
    | 9 => ![2580960875942,136565315944,29628438787,447036002]
    | 10 => vx10
    | 12 => ![3593975759322,157425835480,36398234777,318218066]
    | 13 => vx10
    | 15 => ![3218370144076,150006540178,32540090390,353344898]
    | 16 => vx48
    | 17 => ![3474067108255,138028924977,32263710417,429887234]
    | 18 => vx10
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt2,rt1,rt2,rt0,rt1,rt1,rt165,rt0,rt0,rt142,rt3,rt0,rt1,rt0,rt0,rt2,(193456157,1339341),rt2,rt350,rt351,(179322713,1456434),rt0,rt149,rt150] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt51,rt51,rt51,rt174,rt51,rt51,rt51,rt174,rt51,rt352,(98560371,2758775),rt363,rt149,rt150],
quote90 11901 71742963012 6357210965 250671290 991188 179202845 1457427 [rt0,rt0,rt2,rt3,rt5,rt0,rt0,rt565,rt0,rt0,rt0,rt8,rt1,rt3,rt8,rt1,rt2,rt2,rt8,rt353,rt354,(195009460,1326472),(212742839,1205436),rt566,rt567] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt2,rt2,rt11,rt40,rt40,rt40,rt3,rt40,rt40,rt40,rt3,rt40,rt40,(103716284,2609270),(140614274,1893825),rt566,rt567],
quote90 11901 68527953159 6480905966 202924386 1260898 168538756 1551796 [rt3,rt0,rt2,rt2,rt25,rt5,rt5,rt1,rt2,rt2,rt1,rt3,rt3,rt2,rt1,rt0,rt1,rt0,rt5,rt355,rt356,(187080254,1392164),rt1,rt568,rt569] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt41,rt41,rt41,rt175,rt41,rt41,rt41,rt175,rt41,rt41,(101178814,2682849),(138076804,1932048),rt568,rt569],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt0,rt0,rt0,rt0,rt2,rt0,rt3,rt28,rt8,rt3,rt62,rt18,rt0,rt11,rt0,rt1,rt0,rt0,rt2,rt59,rt60,rt0,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt18,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt199,rt32,rt16,rt17],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt3,rt2,rt2,rt1,rt3,rt5,rt2,rt28,rt3,rt1,rt2,rt3,rt1,rt2,rt1,rt5,rt0,rt138,rt3,rt59,rt60,rt223,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt199,rt32,rt16,rt17],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt0,rt0,rt3,rt0,rt2,rt1,rt1,rt0,rt5,rt1,rt2,rt2,rt0,rt5,rt0,rt0,rt358,rt3,rt1,rt359,rt360,(179413668,1455681),(208959393,1226808),rt280,rt281] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt42,rt42,rt42,rt176,rt42,rt42,rt42,rt176,rt42,rt42,(98584727,2758069),rt570,rt280,rt281],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt3,rt1,rt1,rt1,rt0,rt222,rt5,rt28,rt1,rt2,rt2,rt2,rt0,rt5,rt1,rt2,rt2,rt2,rt0,rt59,rt60,rt223,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt199,rt32,rt16,rt17],
quote90 11901 157425035721 2188669945 250671290 991188 0 0 [rt5,rt2,rt2,rt3,rt0,rt0,rt3,rt5,rt2,rt11,rt2,rt8,rt8,rt2,rt8,rt2,rt1,rt1,rt3,(104244926,2595526),(67828647,4068219),rt0,rt0,rt571,rt572] [rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt3,rt3,rt8,rt112,rt112,rt112,rt8,rt112,rt112,rt112,rt3,rt112,rt112,(105756930,2559464),(142750418,1861648),rt571,rt572],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt0,rt5,rt2,rt1,rt5,rt28,rt5,rt3,rt3,rt5,rt2,rt5,rt0,rt0,rt186,rt0,rt1,rt59,rt60,rt223,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt199,rt32,rt16,rt17],
quote90 11901 150005758017 1909512589 250671290 991188 0 0 [rt0,rt0,rt1,rt0,rt1,rt1,rt0,rt1,rt2,rt8,rt2,rt1,rt0,rt11,rt2,rt3,rt2,rt1,rt0,rt562,rt563,rt0,rt1,(137023651,1947912),(148404135,1781794)] [rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt3,rt2,rt71,rt81,rt81,rt81,rt2,rt81,rt81,rt81,rt2,rt81,rt81,(103209863,2623954),(140107853,1901453),(137023651,1947912),(148404135,1781794)],
quote90 0 184455011816 0 250671290 991188 0 0 [rt5,rt5,rt25,rt2,rt5,rt25,rt1,rt1,rt0,rt2,rt1,rt0,rt2,rt1,rt0,rt1,rt1,rt1,rt1,rt361,rt362,(221217648,1157564),rt1,rt573,rt574] [rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt0,rt0,rt0,rt44,rt44,rt44,rt2,rt44,rt44,rt44,rt3,rt44,rt44,(112103313,2408101),(149001303,1774973),rt573,rt574],
quote90 11901 138028098627 3464729083 250671290 991188 0 0 [rt18,rt8,rt11,rt2,rt0,rt0,rt2,(224053485,1141545),rt2,rt2,rt2,rt0,rt11,rt2,rt11,rt1,rt8,rt3,rt3,(92917462,2932461),(65632998,4204924),(199048416,1293010),rt0,(137784857,1936446),(148924903,1775846)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,(163052275,1614468),(163052275,1614468),rt364,rt364,rt364,rt2,rt364,rt364,rt364,(163052275,1614468),rt364,(81455079,3363490),(99107204,2742919),(139918552,1904305),(137784857,1936446),(148924903,1775846)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt0,rt1,rt25,rt0,rt5,rt0,rt28,rt5,rt2,rt0,rt1,rt2,rt1,rt206,rt5,rt2,rt0,rt0,rt59,rt60,rt223,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt199,rt32,rt16,rt17],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt3,rt0,rt1,rt5,rt5,rt1,rt28,rt1,rt2,rt62,rt2,rt1,rt0,rt1,rt5,rt2,rt0,rt0,rt59,rt60,rt223,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt199,rt32,rt16,rt17]]
private theorem success : checkAll pk2_29_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨34587898534264896,53167782257589216,51181209363389744,63852449932604416,46853864067394096,58998676261836008,60277501246070144,66513670286402432⟩,⟨34587897816114888,47592271959954512,46655760237296592,56652455072885440,43664712310630488,53336115242320456,54026714003570664,60690437627009864⟩,⟨30431044861923632,40466554398539944,41376070274986848,49464143705907312,39739603186986392,47684779010825768,45983168235323992,52718753315984592⟩,⟨23409214166981660,38132705799035424,41376061102602400,47583187224006480,37066808121286264,45837054530571696,45983159062939544,51152329008562800⟩,⟨21841180278376780,37081018987807976,39379735938912992,46022168540839360,35524713627550700,44629915197173216,44585069188830352,49868087779859088⟩,⟨20842620472793016,36610995026790568,35065016878658492,44904522917721016,30210956139153544,41278617321595616,42649303806690688,48660905129275864⟩,⟨13445755486527454,26207279056259184,31001472232603300,42534940704504408,25662965342496924,39005157980860528,37191013221237472,45606562750016984⟩,⟨11655754198220774,23143321940777440,29121696030181860,39765831316473840,24764952366863040,35801786147269036,37191011648138872,43586044623388568⟩,⟨17565017608,14267721115034200,25628506117425636,36441327894970552,19460239731398340,28623694445705608,32960165143963144,40954602249717944⟩,⟨17286665504,12517082364287424,25628505839073532,35114601018146680,19460239453046236,27499343895659360,32960164865611040,39973689443052368⟩,⟨17021031468,12517082098653388,25628505573439496,35114600752512644,19460239187412200,27499343630025324,32960164599977004,39973689177418336⟩,⟨14765549240,10722675408966618,13117129670872766,33754703733596860,15369702732334322,26346882346056600,28486817637657852,38968251580414792⟩,⟨14663071280,10722675306488658,13117129568394806,23839790211812184,14637812726676118,25602872389431496,27754927631999648,38719987294755024⟩]
private theorem credit : claim92 pk2_29_16_16_0 mn introIndices startCap (flat92 68536502689209632) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_16_16_0 lg 68536502689209632 ≤ 112307576899163077 := by decide +kernel
theorem cert : Cert pk2_29_16_16_0 vx1 112307576899163077 := approve _ lg mn tickets _ success 68536502689209632 qs92 credit amount
theorem total : totalFee pk2_29_16_16_0 112307576899163077 ≤ 115751505860395456 := by decide +kernel
end pk2_29_16_16_0_v
namespace pk2_29_17_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,11162712313,173723815,100660239],
![0,0,0,1573251834],
![0,0,1477459951,0],
![110282368806,156771370959,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,529090812492,128664863964,1576814643],
![9144780401149,0,0,0],
vx45,
vx46,
vx47] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx3
  | some i => match i.val with
    | 1 => ![720380400232,55813557906,13372966705,223247297]
    | 3 => ![1433907814571,71393155276,20727126772,160407698]
    | 4 => ![1073239900602,68528737533,17022420572,165899617]
    | 5 => vx3
    | 7 => vx3
    | 9 => ![2580960863430,136565381876,29628438669,447036002]
    | 10 => vx3
    | 12 => ![3603162792255,155100597340,36492602296,329226995]
    | 13 => vx3
    | 15 => ![3218370144076,150006540178,32540090389,353344898]
    | 16 => vx50
    | 17 => ![3509558430316,138028967840,30390909718,429887234]
    | 18 => vx3
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt1,rt1,rt0,rt5,rt1,rt165,rt0,rt1,rt142,rt0,rt0,rt0,rt3,rt0,rt0,rt0,rt1,rt350,rt351,rt5,rt575,rt195,rt196] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt51,rt51,rt51,rt174,rt51,rt51,rt51,rt174,rt51,rt352,(106963672,2530683),rt434,rt195,rt196],
quote90 11901 71392370382 6370699744 255310561 974882 178052477 1466958 [rt0,rt2,rt0,rt1,rt0,rt0,rt5,rt565,rt2,rt2,rt1,rt11,rt1,rt8,rt3,rt1,rt3,rt0,rt3,rt353,rt354,rt1,rt1,rt435,rt436] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt8,rt2,rt8,rt40,rt40,rt40,rt8,rt40,rt40,rt40,rt11,rt40,rt40,(112051644,2409334),(149065319,1774242),rt435,rt436],
quote90 11901 68527953159 6480905966 170456489 1529890 168538756 1551796 [rt0,rt2,rt0,rt0,rt0,rt5,rt5,(205380209,1247026),rt3,rt0,rt0,rt0,rt0,rt0,rt1,rt2,rt1,rt1,rt5,rt355,rt356,rt1,(221689831,1154897),rt437,rt438] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt41,rt41,rt41,rt175,rt41,rt41,rt41,rt175,rt41,rt41,(109514174,2469853),(146527849,1804747),rt437,rt438],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt0,rt2,rt0,rt1,rt1,rt0,rt0,rt28,rt2,rt11,rt2,rt54,rt0,rt8,rt2,rt3,rt0,rt0,rt0,rt59,rt60,rt2,rt2,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt8,rt4,rt8,rt10,rt10,rt10,rt11,rt10,rt10,rt10,rt30,rt10,rt10,rt94,rt34,rt22,rt20],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt0,rt1,rt0,rt5,rt2,rt5,rt0,rt28,rt0,rt0,rt2,rt1,rt357,rt0,rt1,rt1,rt186,rt138,rt0,rt59,rt60,rt5,rt79,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt94,rt34,rt22,rt20],
quote90 11901 136564509477 3647907074 250671290 991188 0 0 [rt2,rt0,rt2,rt0,rt0,rt1,rt2,rt444,rt1,rt1,rt2,rt1,rt0,rt5,rt1,rt0,rt358,rt3,rt1,rt359,rt360,rt5,rt488,rt197,rt198] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt42,rt42,rt42,rt176,rt42,rt42,rt42,rt176,rt42,rt42,(106990403,2530046),rt439,rt197,rt198],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt1,rt0,rt1,rt1,rt5,rt0,rt28,rt5,rt1,rt2,rt1,rt0,rt5,rt206,rt0,rt2,rt0,rt2,rt59,rt60,rt5,rt1,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt94,rt34,rt22,rt20],
quote90 11901 155099799486 2290641889 250671290 991188 0 0 [rt3,rt1,rt1,rt2,rt2,rt0,rt0,rt5,rt0,rt18,rt1,rt8,rt8,rt3,rt3,rt0,rt2,rt0,rt8,(104503466,2589360),(67996870,4057746),rt1,rt1,(146620238,1803355),(154437787,1712872)] [rt282,rt282,rt282,rt282,rt282,rt282,rt282,rt282,rt3,rt2,rt2,rt283,rt283,rt283,rt3,rt283,rt283,rt283,rt11,rt283,rt283,(114252423,2356844),(151266098,1749102),(146620238,1803355),(154437787,1712872)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt3,rt5,rt1,rt5,rt2,rt5,rt1,rt28,rt5,rt3,rt2,(283717999,875036),rt1,rt25,rt0,rt5,rt2,rt138,rt1,rt59,rt60,rt1,rt1,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt94,rt34,rt22,rt20],
quote90 11901 150005758017 1909512589 250671290 991188 0 0 [rt2,rt3,rt0,rt3,rt1,rt0,rt1,rt1,rt8,rt8,rt1,rt0,rt0,rt2,rt2,rt11,rt0,rt1,rt0,rt562,rt563,rt0,rt1,rt440,rt441] [rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt3,rt71,rt81,rt81,rt81,rt489,rt81,rt81,rt81,rt489,rt81,rt81,(111545223,2421412),(148558898,1780027),rt440,rt441],
quote90 0 184455011816 0 250671290 991188 0 0 [rt5,rt0,rt5,rt1,rt1,rt1,rt2,rt5,rt3,rt2,rt2,rt0,rt1,rt0,rt1,rt5,rt2,rt0,rt0,rt361,rt362,rt5,(238218089,1061533),rt442,rt443] [rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt1,rt1,rt0,rt44,rt44,rt44,rt1,rt44,rt44,rt44,rt0,rt44,rt44,(120438673,2233756),(157452348,1678436),rt442,rt443],
quote90 11901 138028098627 3464729083 250671290 991188 0 0 [rt18,rt3,rt8,rt3,rt3,rt2,rt2,rt1,rt2,rt1,rt3,rt0,rt8,rt1,rt18,rt0,rt2,rt3,rt2,(87786501,3110226),(66282881,4164462),rt5,(222535584,1150119),(146341579,1807553),rt20] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt2,(154048425,1717320),rt365,rt365,rt365,rt2,rt365,rt365,rt365,(154048425,1717320),rt365,(82261629,3330585),(107563829,2516369),(146976647,1798101),(146341579,1807553),rt20],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt0,rt0,rt1,rt2,rt5,rt2,rt28,rt1,rt0,rt0,rt5,rt2,rt1,rt206,rt5,rt186,rt0,rt0,rt59,rt60,rt5,rt1,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt94,rt34,rt22,rt20],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt1,rt1,rt5,rt5,rt1,rt28,rt2,rt1,rt62,rt0,rt0,rt2,rt3,rt5,rt0,rt138,rt0,rt59,rt60,rt5,rt1,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt94,rt34,rt22,rt20]]
private theorem success : checkAll pk2_29_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨31581945423923148,50161829147247472,48175256253048000,60846496822262672,43847910957052344,55992723151494256,57271548135728400,63507717176060680⟩,⟨31581943783434180,44586317927273808,43649806204615888,53646501040204736,40658758277949784,50330161209639752,51020759970889960,57684483594329160⟩,⟨27425090814794924,37460600351411240,38370116227858136,46458189658778608,36733649139857688,44678824963697072,42977214188195280,49712799268855888⟩,⟨20403254110047784,35126745742101548,38370101045668520,44577227167072600,34060848064352388,42831094473637832,42977199006005664,48146368951628920⟩,⟨18835214401034500,34075053110465696,36373770061570712,43016202663497080,32518747750208420,41623949319830960,41579103311488080,46862121902516816⟩,⟨12530661357610148,33605030095852920,34181449621418888,41898557986783352,27204991208215860,38272652390657952,39643338875753008,45654940198338216⟩,⟨10497503240346010,23183076406858420,27995504761597784,39528973233498912,22656997871491528,35999190509855044,34185045750231956,42600595279011488⟩,⟨8704725462134920,20137354480477072,26101993888827784,36759863856173416,21758984906562584,32795818686968652,34185044187838436,40580077163088160⟩,⟨24897455664,13865997717688266,22622537246797168,33435359024342108,14037509792030898,28205350021868864,29954196273334676,37948633379089504⟩,⟨24619352752,12164651081274606,22622536968694256,32108632147767432,14037509513927986,26466964439491352,29954195995231764,36967720572673112⟩,⟨24353751010,12164650815672864,22622536703092512,32108631882165688,14037509248326244,26466964173889608,29954195729630024,36967720307071368⟩,⟨20286207064,10420766730860400,11708176519119728,30748733051188176,14009849754505966,24685115169464204,25718005987418628,35962280898006112⟩,⟨20180064944,10420766624718280,11708176412977608,22128922857630944,13342714911778184,24005860375769520,25050871144690848,35714016608682184⟩]
private theorem credit : claim92 pk2_29_17_0_0 mn introIndices startCap (flat92 65530552717898288) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_17_0_0 lg 65530552717898288 ≤ 111313744751073110 := by decide +kernel
theorem cert : Cert pk2_29_17_0_0 vx1 111313744751073110 := approve _ lg mn tickets _ success 65530552717898288 qs92 credit amount
theorem total : totalFee pk2_29_17_0_0 111313744751073110 ≤ 114719734052243789 := by decide +kernel
end pk2_29_17_0_0_v
namespace pk2_29_17_16_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,10988081832,0,199962108],
![0,0,0,1473949965],
![0,0,1651183765,0],
![110282368806,156946001440,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,433007517529,116495210204,1912698866],
![5469566930429,0,0,0],
![37229395500008,141848596601,53871065132,0],
![0,486902552245,0,0],
![26838815956500,204493724001,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx11
  | some i => match i.val with
    | 1 => ![720380400233,55813541633,13372966706,223247297]
    | 3 => ![1433907814573,71070284647,20727126353,172570949]
    | 4 => ![1073239900602,68528737533,17022420548,165899617]
    | 5 => vx11
    | 7 => vx11
    | 9 => ![2580960863430,136565315945,29628438787,447036002]
    | 10 => vx11
    | 12 => ![3593975759322,157425835480,36398234777,318218066]
    | 13 => vx11
    | 15 => ![3219901940257,149551688098,32555824029,355498738]
    | 16 => ![4482456885257,184455799738,45524527379,245945762]
    | 17 => ![3448346564257,138028923536,31969713627,429887234]
    | 18 => vx11
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt1,rt0,rt2,rt5,rt25,rt165,rt1,rt0,rt142,rt3,rt2,rt0,rt1,rt5,rt3,rt0,rt2,rt350,rt351,(179322713,1456434),rt490,rt149,rt150] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt51,rt51,rt51,rt174,rt51,rt51,rt51,rt174,rt51,rt352,(98560371,2758775),rt363,rt149,rt150],
quote90 11901 71069486226 6383122460 250671290 991188 170456489 1529890 [rt1,rt1,rt0,rt0,rt2,rt1,rt2,rt1,rt3,rt8,rt0,rt11,rt3,rt8,rt8,rt0,rt2,rt0,rt11,rt353,rt354,rt0,(212742839,1205436),rt566,rt567] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt18,rt8,rt3,rt40,rt40,rt40,rt18,rt40,rt40,rt40,rt8,rt40,rt40,(103716284,2609270),(140614274,1893825),rt566,rt567],
quote90 11901 68527953159 6480905966 223979160 1141965 168538756 1551796 [rt0,rt0,rt1,rt2,rt5,rt1,rt25,(205380209,1247026),rt0,rt3,rt0,rt1,rt1,rt2,rt0,rt1,rt1,rt3,rt5,rt355,rt356,(187080254,1392164),(208903766,1227122),rt568,rt569] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt41,rt41,rt41,rt175,rt41,rt41,rt41,rt175,rt41,rt41,(101178814,2682849),(138076804,1932048),rt568,rt569],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt0,rt0,rt0,rt1,rt0,rt1,rt3,rt28,rt2,rt8,rt0,rt11,rt2,rt2,rt3,rt0,rt0,rt0,rt0,rt59,rt60,rt223,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt8,rt4,rt4,rt10,rt10,rt10,rt18,rt10,rt10,rt10,rt30,rt10,rt10,rt199,rt32,rt16,rt17],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt0,rt0,rt1,rt5,rt3,rt5,rt1,rt28,rt0,rt0,rt62,rt2,rt357,rt0,rt0,rt0,rt0,rt138,rt1,rt59,rt60,rt223,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt199,rt32,rt16,rt17],
quote90 11901 136564509477 3647907074 250671290 991188 0 0 [rt0,rt0,rt2,rt2,rt1,rt5,rt1,rt444,rt5,rt0,(182142614,1433072),rt1,rt0,rt25,rt0,rt2,rt358,(193754011,1336873),rt1,rt359,rt360,rt0,(208959393,1226808),rt280,rt281] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt42,rt42,rt42,rt176,rt42,rt42,rt42,rt176,rt42,rt42,(98584727,2758069),rt570,rt280,rt281],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt0,rt1,rt3,rt3,rt5,rt3,rt28,rt5,rt0,rt2,rt3,rt2,rt25,rt206,rt1,rt186,rt138,rt2,rt59,rt60,rt223,rt0,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt199,rt32,rt16,rt17],
quote90 11901 157425035721 2188669945 170456489 1529890 0 0 [rt0,rt1,rt1,rt0,rt0,rt1,rt3,rt5,rt0,rt3,rt0,rt2,rt8,rt11,rt3,rt1,rt0,rt0,rt8,(104244926,2595526),(67828647,4068219),rt0,rt0,rt571,rt572] [rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt8,rt2,rt11,rt112,rt112,rt112,rt3,rt112,rt112,rt112,rt11,rt112,rt112,(105756930,2559464),(142750418,1861648),rt571,rt572],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt5,rt2,rt5,rt0,rt222,rt25,rt28,rt5,rt0,rt2,rt5,rt0,rt1,rt1,rt5,rt0,rt138,rt0,rt59,rt60,rt0,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt199,rt32,rt16,rt17],
quote90 11901 149550858299 1931240118 250671290 991188 0 0 [rt1,rt2,rt2,rt0,rt2,rt1,rt2,(226082049,1130086),rt2,rt2,rt2,rt0,rt2,rt8,rt2,rt3,rt2,rt0,rt1,(93717772,2904733),(60978980,4538833),(193460647,1339304),(211992952,1209672),(137028210,1947843),(148407255,1781759)] [rt284,rt284,rt284,rt284,rt284,rt284,rt284,rt284,(155746430,1697923),(155746430,1697923),rt3,rt285,rt285,rt285,(161080781,1636989),rt285,rt285,rt285,(161080781,1636989),rt285,rt285,(103220640,2623642),(140118629,1901291),(137028210,1947843),(148407255,1781759)],
quote90 0 184455011816 0 202924386 1260898 0 0 [rt1,rt2,rt5,rt0,rt1,rt1,rt0,(316142492,761071),rt0,rt2,rt2,rt1,rt3,rt0,rt1,rt5,rt2,rt2,rt1,rt361,rt362,(221217648,1157564),(225432023,1133758),rt573,rt574] [rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt2,rt2,rt1,rt44,rt44,rt44,rt0,rt44,rt44,rt44,rt3,rt44,rt44,(112103313,2408101),(149001303,1774973),rt573,rt574],
quote90 11901 138028098627 3464729083 250671290 991188 0 0 [rt8,rt8,rt11,rt18,rt0,rt2,rt2,(222011841,1153078),rt1,rt2,rt8,rt2,rt8,rt2,rt8,rt1,rt2,rt11,rt54,(92111991,2960367),(65162028,4237497),rt0,rt1,(137708287,1937599),(148872519,1776444)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,(153700445,1721295),rt2,rt3,rt366,rt366,rt366,(161638828,1630614),rt366,rt366,rt366,rt3,rt366,(80870573,3387336),(99107204,2742919),(139717184,1907338),(137708287,1937599),(148872519,1776444)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt1,rt2,rt5,rt0,rt5,rt0,rt28,rt25,rt0,rt62,rt1,rt0,rt5,rt206,rt5,rt0,rt0,rt0,rt59,rt60,rt223,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt199,rt32,rt16,rt17],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt0,rt2,rt3,rt5,rt5,rt1,rt0,rt1,rt1,rt62,rt1,rt1,rt0,rt1,rt5,rt0,rt0,rt1,rt59,rt60,rt223,rt1,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt199,rt32,rt16,rt17]]
private theorem success : checkAll pk2_29_17_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨31581923205677844,50161806929002168,48175234034802696,60846474604017368,43847888738807040,55992700933248952,57271525917483096,63507694957815376⟩,⟨31581920126536268,44586294270375896,43649782547717976,53646477383306824,40658734621051872,50330137552741840,51020736313992048,57684459937431248⟩,⟨27425067160671028,37460576697287344,38370092573734240,46458166004654712,36733625485733792,44678801309573176,42977190534071384,49712775614731992⟩,⟨20403236463991984,35126728096045748,38370083399612720,44577209521016800,34060830418296588,42831076827582032,42977181359949864,48146351305573120⟩,⟨18835202573737828,34075041283169024,36373758234274040,43016190836200408,32518735922911748,41623937492534288,41579091484191408,46862110075220144⟩,⟨12530650120083708,33605018858326540,34181438383892448,41898546749256912,27204979970689420,38272641153131496,39643327638226568,45654928960811776⟩,⟨10439779318038278,23201302887770012,27995496064114104,39528964536015248,22656989174007848,35999181812371364,34185037052748276,42600586581527808⟩,⟨8649778029731594,20137345772288276,26115719861692672,36759855147984680,21758976198373796,32795809978779900,34185035479649684,40580068454899408⟩,⟨17599582320,14204656478261444,22622529948923824,33435351726468764,14009847067881222,28214485946560344,29954188975461328,37948626081216160⟩,⟨16019836952,12461754422604526,22622528369178456,32108623548251632,14009845488135854,26471583890903428,29954187395715960,36967711973157312⟩,⟨15754201396,12461754156968970,22622528103542900,32108623282616076,14009845222500298,26471583625267872,29954187130080404,36967711707521760⟩,⟨12911201168,10420759355854504,11708169144113832,30748725676182280,14009842379500070,24685107794458308,25717998612412732,35962273523000216⟩,⟨12808723204,10420759253376540,11708169041635868,22128915486289204,13342707540436444,24005853004427780,25050863773349108,35714009237340444⟩]
private theorem credit : claim92 pk2_29_17_16_0 mn introIndices startCap (flat92 65530527360636832) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_17_16_0 lg 65530527360636832 ≤ 109301601570222263 := by decide +kernel
theorem cert : Cert pk2_29_17_16_0 vx1 109301601570222263 := approve _ lg mn tickets _ success 65530527360636832 qs92 credit amount
theorem total : totalFee pk2_29_17_16_0 109301601570222263 ≤ 112707590871392942 := by decide +kernel
end pk2_29_17_16_0_v
namespace pk2_29_17_1_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,6685051007,417417299,199962108],
![0,0,0,1473949965],
![0,0,1233766467,0],
![110282368806,161249032265,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,529090812492,530267869,1576814643],
![9144780401149,0,128134596095,0],
vx45,
vx46,
vx47] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx3
  | some i => match i.val with
    | 1 => ![720380400232,55813557906,13372966705,223247297]
    | 3 => ![1433907814571,71070284647,20727126772,172570949]
    | 4 => ![1073239900602,68528737533,17022420572,165899617]
    | 5 => vx3
    | 7 => vx3
    | 9 => ![2580960863430,136565381876,29628438669,447036002]
    | 10 => vx3
    | 12 => ![3593975759322,157425835480,36398235196,318218066]
    | 13 => vx3
    | 15 => ![3218370144076,150006540178,32540090389,353344898]
    | 16 => vx50
    | 17 => ![2993697909162,138028903088,29702037176,429887234]
    | 18 => vx3
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt2,rt2,rt0,rt5,rt1,rt165,rt1,rt2,rt142,rt2,rt0,rt1,rt0,rt5,rt3,rt0,rt1,rt350,rt351,rt1,rt575,rt195,rt196] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt51,rt51,rt51,rt174,rt51,rt51,rt51,rt174,rt51,rt352,(106963672,2530683),rt434,rt195,rt196],
quote90 11901 71069486226 6383122460 250671290 991188 176993026 1475735 [rt0,rt0,rt3,rt0,rt0,rt2,rt0,rt565,rt0,rt18,rt0,rt11,rt0,rt11,rt8,rt0,rt2,rt0,rt11,rt353,rt354,rt2,rt1,rt435,rt436] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt18,rt8,rt2,rt40,rt40,rt40,rt54,rt40,rt40,rt40,rt3,rt40,rt40,(112051644,2409334),(149065319,1774242),rt435,rt436],
quote90 11901 68527953159 6480905966 202924386 1260898 168538756 1551796 [rt1,rt1,rt2,rt1,rt1,rt5,rt1,rt1,rt0,rt0,rt0,rt0,rt3,rt0,rt1,rt0,rt3,rt2,(309167686,785586),rt355,rt356,rt1,(221689831,1154897),rt437,rt438] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt41,rt41,rt41,rt175,rt41,rt41,rt41,rt175,rt41,rt41,(109514174,2469853),(146527849,1804747),rt437,rt438],
quote90 11901 134544546632 3767153075 202924386 1260898 0 0 [rt0,rt1,rt0,rt3,rt0,rt3,rt1,rt28,rt11,rt3,rt62,rt2,rt2,rt8,rt206,rt1,rt186,rt138,rt2,rt59,rt60,rt1,rt0,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt11,rt10,rt10,rt94,rt34,rt22,rt20],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt2,rt0,rt3,rt5,rt2,rt1,rt1,rt28,rt0,rt2,rt2,rt2,rt357,rt3,rt3,rt2,rt186,rt138,rt1,rt59,rt60,rt5,rt1,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt94,rt34,rt22,rt20],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt2,rt2,rt0,rt0,rt0,rt5,rt2,rt444,rt0,rt5,rt0,rt0,rt1,rt0,rt0,rt2,rt358,(193754011,1336873),rt5,rt359,rt360,rt5,rt488,rt197,rt198] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt42,rt42,rt42,rt176,rt42,rt42,rt42,rt176,rt42,rt42,(106990403,2530046),rt439,rt197,rt198],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt3,rt0,rt3,rt2,rt2,rt1,rt3,rt28,rt1,rt0,rt3,rt1,rt2,rt0,rt1,rt2,rt186,rt138,rt0,rt59,rt60,rt5,rt79,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt94,rt34,rt22,rt20],
quote90 11901 157425035721 2188669945 250671290 991188 0 0 [rt0,rt2,rt0,rt0,rt3,rt0,rt2,rt1,rt1,rt18,rt0,rt3,rt11,rt11,rt8,rt0,rt0,rt0,rt3,(104244926,2595526),(67828647,4068219),rt1,rt1,(146592888,1803767),(154419076,1713086)] [rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt8,rt11,rt8,rt112,rt112,rt112,rt11,rt112,rt112,rt112,rt3,rt112,rt112,(114187788,2358386),(151201463,1749840),(146592888,1803767),(154419076,1713086)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt5,rt3,rt5,rt1,rt5,rt5,rt28,rt25,rt1,rt2,rt1,rt2,rt1,rt0,rt5,rt2,rt2,rt2,rt59,rt60,rt1,rt1,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt94,rt34,rt22,rt20],
quote90 11901 150005758017 1909512589 250671290 991188 0 0 [rt0,rt0,rt5,rt2,rt2,rt3,rt0,rt1,rt18,rt3,rt2,rt2,rt2,rt8,rt0,rt2,rt0,rt2,rt1,rt562,rt563,rt0,(224762714,1137539),rt440,rt441] [rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt2,rt71,rt81,rt81,rt81,rt489,rt81,rt81,rt81,rt489,rt81,rt81,(111545223,2421412),(148558898,1780027),rt440,rt441],
quote90 0 184455011816 0 250671290 991188 0 0 [rt1,rt2,rt5,rt2,rt5,rt5,rt2,rt1,rt0,rt2,rt0,rt3,rt3,rt1,rt2,rt5,rt0,rt3,rt1,rt361,rt362,rt1,(238218089,1061533),rt442,rt443] [rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt2,rt1,rt2,rt44,rt44,rt44,rt1,rt44,rt44,rt44,rt2,rt44,rt44,(120438673,2233756),(157452348,1678436),rt442,rt443],
quote90 11901 138028098627 3464729083 272495678 914480 0 0 [rt3,rt3,rt3,rt3,rt1,rt0,rt1,(206264084,1242033),rt0,rt2,rt3,rt0,rt18,rt1,rt8,rt2,rt8,rt3,rt11,(85899178,3182186),(56836963,4880493),rt0,(221821726,1154152),(144805868,1830686),(153196514,1727051)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,(144804966,1830699),(144804966,1830699),rt3,rt367,rt367,rt367,(150139317,1761973),rt367,rt367,rt367,(150139317,1761973),rt367,(70538592,3904695),(107563829,2516369),(146615026,1803434),(144805868,1830686),(153196514,1727051)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt0,rt1,rt25,rt1,rt1,rt0,rt28,rt25,rt2,rt0,rt1,rt1,rt5,rt1,rt5,rt0,rt0,rt1,rt59,rt60,rt5,rt79,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt94,rt34,rt22,rt20],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt0,rt3,rt0,rt1,rt222,rt5,rt28,rt2,rt1,rt62,rt2,rt1,rt0,rt2,rt1,rt2,rt138,rt0,rt59,rt60,(252525400,984671),rt79,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt94,rt34,rt22,rt20]]
private theorem success : checkAll pk2_29_17_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨27942172857597436,46522056580921752,44535483686722296,57206724255936968,40208138390726640,52352950585168552,53631775569402688,59867944609734976⟩,⟨27942169560649420,40946543704489048,40010031981831136,50006726817419984,37018984055165024,46690386986854992,47380985748105208,54044709371544392⟩,⟨23785316592010160,33820826128626468,34730342005073376,42818415435993848,33093874917072924,41039050740912288,39337439965410488,46073025046071128⟩,⟨16763479887263024,31486971519316788,34730326822883768,40937452944287848,30421073841567632,39191320250853064,39337424783220880,44506594728844160⟩,⟨15195440178249738,30435278887680936,32733995838785960,39376428440712328,28878973527423668,37984175097046192,37939329088703296,43222347679732048⟩,⟨8890887134825263,29965255873068160,30541675398634068,38258783763998544,23565216985431028,34632878167873120,36003564652968172,42015165975553392⟩,⟨6800013792737538,19561537362469268,24355730538812952,35889199010714120,19017223648706220,32359416287070220,30545271527447124,38960821056226672⟩,⟨5010012390724338,16497580133281430,22475954222685416,33120089508977444,18119210559366580,29156044339772536,30545269840642428,36940302815892160⟩,⟨30750305816,13718234788108228,18982762899601160,29795584677146200,12363278308673020,26081482346475424,26314421926138668,34308859031893504⟩,⟨30472202916,12035019290643068,18982762621498260,28468857800571516,12363278030570120,24398266849010268,26314421648035768,33327946225477128⟩,⟨30206601104,12035019025041256,18982762355896448,28468857534969704,12363277764968308,24398266583408456,26314421382433956,33327945959875316⟩,⟨28642490526,10055202890779458,10838559307922832,27108961207425552,12363276200857730,22672969419451560,23201806866290040,32322509054243424⟩,⟨16980087056,10055191228375988,10002138456871976,20057312705160908,11774538464246296,22072111731873224,21776659941031220,32074233208658152⟩]
private theorem credit : claim92 pk2_29_17_1_0 mn introIndices startCap (flat92 61890780151572576) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_17_1_0 lg 61890780151572576 ≤ 107673972184747398 := by decide +kernel
theorem cert : Cert pk2_29_17_1_0 vx1 107673972184747398 := approve _ lg mn tickets _ success 61890780151572576 qs92 credit amount
theorem total : totalFee pk2_29_17_1_0 107673972184747398 ≤ 111079961485918077 := by decide +kernel
end pk2_29_17_1_0_v
namespace pk2_29_1_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,11135335031,185071003,1673912072],
![0,0,1466112763,0],
vx0,
![110282368806,156798748241,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,69156709910,1804089309,1269341994],
![12811998293611,537220888141,139752572813,0],
![35089528811347,115548430535,51422052335,0],
![0,544326361788,0,0],
![26360447061981,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx12
  | some i => match i.val with
    | 1 => ![720380400232,55813597498,13372966756,223247920]
    | 3 => ![1433907814571,71743744632,20727126825,147200581]
    | 4 => ![1073239900602,68528737533,17022420625,165899617]
    | 5 => vx12
    | 7 => vx12
    | 9 => ![2580960863430,136565400889,29628438669,447104717]
    | 10 => vx12
    | 12 => ![3601636273255,155487063699,36476920184,327397522]
    | 13 => vx12
    | 15 => ![3223350233255,148527602353,32591244814,360347634]
    | 16 => vx50
    | 17 => ![3183669309728,138028914728,30379562555,431409717]
    | 18 => vx12
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt5,rt0,rt2,rt2,rt3,rt5,rt5,rt165,rt0,rt2,rt142,rt0,rt2,rt2,rt8,rt5,(186327591,1398400),rt2,rt0,rt350,rt351,rt0,(228554528,1116120),rt576,rt577] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt51,rt51,rt51,rt174,rt51,rt51,rt51,rt174,rt51,rt352,(115809627,2322660),(151065115,1751398),rt576,rt577],
quote90 11901 71742963012 6357210965 250671290 991188 179202845 1457427 [rt0,rt2,rt3,rt2,rt2,rt0,rt0,rt565,rt0,rt3,rt2,rt8,rt0,rt3,rt3,rt1,rt0,rt2,rt18,rt353,rt354,rt3,(236175419,1073071),rt578,rt579] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt8,rt8,rt18,rt40,rt40,rt40,rt18,rt40,rt40,rt40,rt8,rt40,rt40,(120881627,2225248),(156102211,1693859),rt578,rt579],
quote90 11901 68527953159 6480905966 202924386 1260898 168538756 1551796 [rt0,rt0,rt2,rt2,rt1,rt5,rt5,rt1,rt1,rt1,rt2,rt2,rt1,rt2,rt2,rt8,rt2,rt2,rt5,rt355,rt356,rt1,(232336345,1094757),rt580,rt581] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt41,rt41,rt41,rt175,rt41,rt41,rt41,rt175,rt41,rt41,(118344157,2273982),(153564741,1722845),rt580,rt581],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt0,rt2,rt1,rt0,rt2,rt0,rt1,rt28,rt3,rt0,rt62,rt11,rt1,rt2,rt2,rt1,rt0,rt0,rt1,rt59,rt60,rt1,rt0,rt113,rt98] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt8,rt4,rt8,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt200,rt201,rt113,rt98],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt1,rt0,rt2,rt5,rt2,rt5,rt1,rt28,rt1,rt0,rt2,rt0,rt357,rt0,rt1,rt0,rt186,rt138,rt2,rt59,rt60,rt5,rt0,rt113,rt98] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt200,rt201,rt113,rt98],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt2,rt1,rt0,rt1,rt0,rt1,rt3,rt444,rt25,rt1,rt3,rt0,rt0,rt5,rt0,rt3,rt358,rt0,rt1,rt359,rt360,rt1,(232391972,1094443),rt582,rt583] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt42,rt42,rt42,rt176,rt42,rt42,rt42,rt176,rt42,rt42,(115835718,2322159),(153601508,1722425),rt582,rt583],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt2,rt2,rt0,rt0,rt5,rt1,rt28,rt5,rt1,rt2,rt0,rt3,rt25,rt206,rt0,rt3,rt0,rt1,rt59,rt60,rt5,rt368,rt113,rt98] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt200,rt201,rt113,rt98],
quote90 11901 155486210646 2273696042 170456489 1529890 0 0 [rt0,rt0,rt1,rt3,rt1,rt1,rt1,rt5,rt0,rt3,rt1,rt3,rt2,rt18,rt18,rt1,rt0,rt0,rt11,(104460502,2590385),(67968915,4059486),rt3,(239488844,1054355),rt584,rt585] [rt151,rt151,rt151,rt151,rt151,rt151,rt151,rt151,rt8,rt11,rt2,rt152,rt152,rt152,rt3,rt152,rt152,rt152,rt8,rt152,rt152,(123071665,2183187),(158292248,1668842),rt584,rt585],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt5,rt0,rt5,rt2,rt1,rt5,rt28,rt5,rt1,rt0,rt1,rt0,rt5,rt1,rt1,rt0,rt138,rt2,rt59,rt60,rt5,rt368,rt113,rt98] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt200,rt201,rt113,rt98],
quote90 11901 148526704001 1980157147 250671290 991188 0 0 [rt0,rt2,rt0,rt0,rt0,rt2,rt0,(226328030,1128697),rt3,rt11,rt2,rt1,rt0,rt2,rt1,rt8,rt0,rt1,rt1,(93814817,2901371),(61042123,4533839),rt0,rt1,rt586,(158035858,1671771)] [rt153,rt153,rt153,rt153,rt153,rt153,rt153,rt153,rt587,rt587,rt587,rt154,rt154,rt154,rt588,rt154,rt154,rt154,rt588,rt154,rt154,(120410243,2234302),(155630827,1699244),rt586,(158035858,1671771)],
quote90 0 184455011816 0 250671290 991188 0 0 [rt5,rt1,rt5,rt1,rt5,rt5,rt1,rt5,rt0,rt1,rt3,rt3,rt0,rt3,rt0,rt5,rt0,rt2,rt3,rt361,rt362,rt5,(248864603,1001393),rt589,rt590] [rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt0,rt2,rt0,rt44,rt44,rt44,(222150480,1152295),rt44,rt44,rt44,rt1,rt44,rt44,(129268656,2064728),(164489240,1598054),rt589,rt590],
quote90 11901 138028098627 3464729083 278711512 892632 0 0 [rt8,rt8,rt2,rt2,rt0,rt1,rt3,(210969125,1215455),rt1,rt1,rt8,rt0,rt2,rt3,rt3,rt0,rt3,rt3,rt2,(87755413,3111303),(60315528,4591300),rt5,(233170339,1090046),(152408319,1736055),rt98] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,(153993871,1717943),rt2,rt369,rt369,rt369,(153993871,1717943),rt369,rt369,rt369,rt2,rt369,(74855732,3669633),(116395417,2311409),(154001877,1717851),(152408319,1736055),rt98],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt2,rt2,rt5,rt0,rt5,rt2,rt28,rt5,rt2,rt0,rt5,rt1,rt25,rt206,rt5,rt0,rt2,rt1,rt59,rt60,rt5,rt368,rt113,rt98] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt200,rt201,rt113,rt98],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt0,rt1,rt0,rt5,rt5,rt28,rt2,rt2,rt62,rt2,rt1,rt2,rt0,rt5,rt186,rt2,rt2,rt59,rt60,rt1,rt368,rt113,rt98] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt200,rt201,rt113,rt98]]
private theorem success : checkAll pk2_29_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨31581913093658140,50161796816982456,48175223922782992,60846464491997664,43847878626787344,55992690821229264,57271515805463392,63507684845795680⟩,⟨31581912130131380,44586286273971008,43649774551313088,53646469386901936,40658726624646984,50330129556336952,51020728317587160,57684451941026352⟩,⟨27425059155366172,37460568691982480,38370084568429344,46458157999349864,36733617480428936,44678793304268176,42977182528766560,49712767609427136⟩,⟨20403233835282948,35126725467336708,38370080770903640,44577206892307760,34060827789587552,42831074198872880,42977178731240856,48146348676864096⟩,⟨18835205107325188,34075043816756368,36373760767861344,43016193369787752,32518738456499108,41623940026121536,41579094017778776,46862112608807480⟩,⟨17836505607632598,33605012820693640,32059087736187396,41898540711624400,27204973933056924,38272635115499056,39643321600594072,45654922923179232⟩,⟨10487898898771298,23186093614430464,27995491620540020,39528960092441032,22656984730433644,35999177368797228,34185032609174192,42600582137953680⟩,⟨8695578542946071,20137337358871308,26104259216617576,36759846734567400,21758967784956664,32795801565362652,34185027066232504,40580060041482176⟩,⟨9948807120,13865982769039722,22622522298148652,33435344075693560,14009839417106022,28214478295785144,29954181324686160,37948618430440944⟩,⟨7338356336,12164633800278190,22622519687697868,32108614866771008,14009836806655238,26471575209422812,29954178714235376,36967703291676688⟩,⟨7072754590,12164633534676444,22622519422096120,32108614601169264,14009836541053492,26471574943821064,29954178448633632,36967703026074944⟩,⟨5303849272,10420751748502608,11708161536761936,30748718068830384,14009834772148174,24685100187106412,25717991005060836,35962265915648320⟩,⟨5199534608,10420751644187944,11708161432447272,22128907877100608,13342699931247848,24005845395239184,25050856164160512,35714001628151848⟩]
private theorem credit : claim92 pk2_29_1_0_0 mn introIndices startCap (flat92 65530531366406688) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_1_0_0 lg 65530531366406688 ≤ 112718450992301842 := by decide +kernel
theorem cert : Cert pk2_29_1_0_0 vx1 112718450992301842 := approve _ lg mn tickets _ success 65530531366406688 qs92 credit amount
theorem total : totalFee pk2_29_1_0_0 112718450992301842 ≤ 116124440293472521 := by decide +kernel
end pk2_29_1_0_0_v
namespace pk2_29_1_1_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,5954153539,0,1673912072],
![0,0,1651183765,0],
vx0,
![110282368806,161979929733,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,69156709910,141556662121,0],
![12811998293611,537220888141,0,1269341994],
![5035123445619,115548430535,51422052335,0],
![30054405365728,345779155450,0,0],
![26360447061981,198547206339,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx13
  | some i => match i.val with
    | 1 => ![720380400232,55813597498,13372966758,223247920]
    | 3 => ![1433907814571,71743744632,20727126827,147200581]
    | 4 => ![1073239900602,68528737533,17022420627,165899617]
    | 5 => vx13
    | 7 => vx13
    | 9 => ![2580960863430,136565400889,29628438670,447104717]
    | 10 => vx13
    | 12 => ![3601636273255,155487063699,36476920186,327397522]
    | 13 => vx13
    | 15 => ![3223350133146,148527602353,32591245092,360347634]
    | 16 => vx48
    | 17 => ![2976355722736,138028899567,28111885897,431409717]
    | 18 => vx13
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt3,rt0,rt0,rt0,rt0,rt5,rt5,rt165,rt0,rt1,rt142,rt0,rt1,rt1,rt2,rt5,(186327591,1398400),rt0,rt2,rt350,rt351,rt5,(228554528,1116120),rt576,rt577] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt51,rt51,rt51,rt174,rt51,rt51,rt51,rt174,rt51,rt352,(115809627,2322660),(151065115,1751398),rt576,rt577],
quote90 11901 71742963012 6357210965 202924386 1260898 179202845 1457427 [rt0,rt1,rt2,rt0,rt1,rt0,rt2,rt0,rt0,rt3,rt1,rt8,rt0,rt3,rt3,rt0,rt1,rt0,rt2,rt353,rt354,rt2,(236175419,1073071),rt578,rt579] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt3,rt2,rt8,rt40,rt40,rt40,rt11,rt40,rt40,rt40,rt11,rt40,rt40,(120881627,2225248),(156102211,1693859),rt578,rt579],
quote90 11901 68527953159 6480905966 223979160 1141965 168538756 1551796 [rt5,rt2,rt0,rt0,rt5,rt1,rt5,rt0,rt0,rt2,rt2,rt2,rt1,rt1,rt1,rt0,rt1,rt0,rt5,rt355,rt356,rt1,rt1,rt580,rt581] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt41,rt41,rt41,rt175,rt41,rt41,rt41,rt175,rt41,rt41,(118344157,2273982),(153564741,1722845),rt580,rt581],
quote90 11901 134544546632 3767153075 202924386 1260898 0 0 [rt0,rt0,rt0,rt0,rt0,rt3,rt0,rt28,rt11,rt8,rt62,rt8,rt3,rt8,rt2,rt0,rt2,rt2,rt0,rt59,rt60,rt2,rt1,rt113,rt98] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt8,rt8,rt10,rt10,rt10,rt8,rt10,rt10,rt10,rt30,rt10,rt10,rt200,rt201,rt113,rt98],
quote90 11901 134544546632 3604922226 202924386 1260898 0 0 [rt2,rt1,rt1,rt5,rt2,rt1,rt3,rt28,rt1,rt0,rt0,rt0,rt357,rt2,rt0,rt2,rt186,rt138,rt0,rt59,rt60,rt5,rt368,rt113,rt98] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt200,rt201,rt113,rt98],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt2,rt0,rt3,rt2,rt1,rt5,rt0,rt1,rt0,rt5,rt0,rt0,rt1,rt5,rt5,rt0,rt358,(193754011,1336873),rt5,rt359,rt360,rt1,rt1,rt582,rt583] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt42,rt42,rt42,rt176,rt42,rt42,rt42,rt176,rt42,rt42,(115835718,2322159),(153601508,1722425),rt582,rt583],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt0,rt2,rt0,rt3,rt5,rt1,rt28,rt5,rt2,rt62,rt0,rt0,rt5,rt206,rt0,rt0,rt3,rt0,rt59,rt60,rt5,rt1,rt113,rt98] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt200,rt201,rt113,rt98],
quote90 11901 155486210646 2273696042 250671290 991188 0 0 [rt0,rt2,rt1,rt2,rt0,rt0,rt2,rt5,rt0,rt11,rt2,rt3,rt3,rt3,rt11,rt3,rt0,rt0,rt2,(104460502,2590385),(67968915,4059486),rt1,(239488844,1054355),rt584,rt585] [rt151,rt151,rt151,rt151,rt151,rt151,rt151,rt151,rt8,rt11,rt3,rt152,rt152,rt152,rt3,rt152,rt152,rt152,rt11,rt152,rt152,(123071665,2183187),(158292248,1668842),rt584,rt585],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt5,rt0,rt5,rt2,rt5,rt5,rt28,rt1,rt1,rt0,rt5,rt2,rt5,rt0,rt1,rt0,rt138,rt2,rt59,rt60,rt5,rt368,rt113,rt98] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt200,rt201,rt113,rt98],
quote90 11901 148526704001 1980157147 202924386 1260898 0 0 [rt0,rt0,rt2,rt1,rt0,rt2,rt1,(226328030,1128697),rt2,rt3,rt2,rt0,rt0,rt11,rt0,rt11,rt0,rt2,rt2,(93814817,2901371),(61042123,4533839),rt1,(235462238,1077100),rt586,rt98] [rt153,rt153,rt153,rt153,rt153,rt153,rt153,rt153,rt587,rt2,rt2,rt154,rt154,rt154,rt588,rt154,rt154,rt154,rt588,rt154,rt154,(120410243,2234302),(155630827,1699244),rt586,rt98],
quote90 0 184455011816 0 202924386 1260898 0 0 [rt5,rt1,rt1,rt1,rt1,rt1,rt3,rt5,rt3,rt0,rt1,rt3,rt1,rt0,rt0,rt1,rt0,rt1,rt0,rt361,rt362,rt1,rt1,rt589,rt590] [rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt1,rt0,rt1,rt44,rt44,rt44,rt2,rt44,rt44,rt44,rt1,rt44,rt44,(129268656,2064728),(164489240,1598054),rt589,rt590],
quote90 11901 138028098627 3464729083 250671290 991188 0 0 [rt11,rt18,rt3,rt2,rt0,rt1,rt0,(195221369,1324717),rt0,rt0,rt3,rt0,rt0,rt2,rt3,rt0,rt8,rt11,rt8,(81542600,3359919),(56519408,4908516),rt1,(230820415,1103320),(151791149,1743104),(157532814,1677517)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt591,rt591,rt370,rt370,rt370,rt591,rt370,rt370,rt370,rt591,rt370,(70144485,3926215),(116395417,2311409),(152562773,1734290),(151791149,1743104),(157532814,1677517)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt0,rt5,rt0,rt5,rt1,rt28,rt25,rt0,rt62,rt5,rt2,rt25,rt1,rt5,rt186,rt3,rt1,rt59,rt60,rt5,rt1,rt113,rt98] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt200,rt201,rt113,rt98],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt0,rt2,rt1,rt5,rt5,rt0,rt28,rt1,rt0,rt62,rt2,rt0,rt2,rt3,rt1,rt0,rt138,rt1,rt59,rt60,rt1,rt368,rt113,rt98] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt10,rt30,rt10,rt10,rt10,rt30,rt10,rt10,rt200,rt201,rt113,rt98]]
private theorem success : checkAll pk2_29_1_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨27942207913205504,46522091636529816,44535518742330360,57206759311545032,40208173446334704,52352985640776616,53631810625010752,59867979665343040⟩,⟨27942206948639008,40946581092478640,40010069369820720,50006764205409568,37019021443154608,46690424374844584,47381023136094792,54044746759533976⟩,⟨23785353973642648,33820863510258956,34730379386705840,42818452817626312,33093912298705388,41039088122544632,39337477347042992,46073062427703592⟩,⟨16763513486284364,31487005118338124,34730360421905080,40937486543309160,30421107440588956,39191353849874280,39337458382242232,44506628327865488⟩,⟨15195470104140332,30435308813571536,32734025764676536,39376458366602912,28879003453314252,37984205022936688,37939359014593920,43222377605622624⟩,⟨8890916889099030,29965285627341432,30541705152907748,38258813518272224,23565246739704728,34632907922146844,36003594407241880,42015195729827048⟩,⟨6848165936411234,19546360652070400,24355758658179808,35889227130080836,19017251768073356,32359444406437032,30545299646813984,38960849175593472⟩,⟨5055845580043114,16497604395968490,22464526253714616,33120113771664448,18119234822053692,29156068602459680,30545294103329544,36940327078579232⟩,⟨40673001124,13379578652357006,18982772822296496,29795594599841436,15439364353115282,25064503837082964,26314431848834004,34308868954588796⟩,⟨38115214960,11737914992809384,18982770264510332,28468865443583500,15439361795329118,23883502569607512,26314429291047840,33327953868489160⟩,⟨37849580896,11737914727175320,18982769998876268,28468865177949436,15439361529695054,23883502303973448,26314429025413776,33327953602855096⟩,⟨36206316654,10055210454605586,10838566871748960,27108968771251624,12363283764683856,22672976983277688,23201814430116168,32322516618069552⟩,⟨21011148104,10055195259437036,10002142487933022,20057316736221952,11774542495307344,22072115762934272,21776663972092264,32074237239719192⟩]
private theorem credit : claim92 pk2_29_1_1_0 mn introIndices startCap (flat92 61890826187709032) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_1_1_0 lg 61890826187709032 ≤ 109078745813543520 := by decide +kernel
theorem cert : Cert pk2_29_1_1_0 vx1 109078745813543520 := approve _ lg mn tickets _ success 61890826187709032 qs92 credit amount
theorem total : totalFee pk2_29_1_1_0 109078745813543520 ≤ 112484735114714199 := by decide +kernel
end pk2_29_1_1_0_v
namespace pk2_29_21_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,2957896455,821495625,167318016],
![0,0,0,1670395891],
![0,187852770772,301069308,0],
![467385109169,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,517510337302,130836395246,1377444829],
![9356187619236,0,0,0],
![36392978937528,130030099215,54039964812,0],
![0,403559727237,0,0],
![26577749408261,192275642667,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx14
  | some i => match i.val with
    | 1 => ![720380425972,55813537651,13372966645,223247322]
    | 3 => ![1438918724793,71808405740,20630001733,147023124]
    | 4 => ![1078943557486,68273422483,16932412345,157760030]
    | 5 => vx14
    | 7 => vx14
    | 9 => ![2101371326806,125185277873,25263213047,481396146]
    | 10 => vx14
    | 12 => ![3052009702435,139062645971,35027975567,374080514]
    | 13 => vx14
    | 15 => ![2690282618806,139062562730,31312388707,374080418]
    | 16 => ![3848855547806,186088446364,47025505847,235056546]
    | 17 => ![2687365096806,130485258557,31282420137,429887234]
    | 18 => vx14
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt2,rt2,rt0,rt1,rt25,rt232,rt5,rt1,rt233,rt1,rt2,rt1,rt0,rt2,(168854250,1548192),rt2,rt0,(68466887,4028481),(44328663,6294027),rt1,(217478456,1178686),rt445,rt446] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt286,rt286,rt286,(120146235,2239372),rt286,rt286,rt286,(120146235,2239372),rt286,rt286,(106730628,2536241),(143744303,1846676),rt445,rt446],
quote90 11901 71807620292 6354723327 250671290 991188 179414999 1455670 [rt2,rt2,rt1,rt2,rt2,rt2,rt0,(216145109,1186218),rt0,rt11,rt2,rt2,rt0,rt2,rt3,rt0,rt0,rt0,rt3,(88349174,3090732),(57485812,4823234),rt8,rt0,(145540715,1819616),(153699248,1721308)] [rt287,rt287,rt287,rt287,rt287,rt287,rt287,rt287,rt8,rt11,rt11,rt288,rt288,rt288,rt3,rt288,rt288,rt288,rt3,rt288,rt288,(111701200,2417692),(148714875,1778245),(145540715,1819616),(153699248,1721308)],
quote90 11901 68272637278 6490729045 222794841 1148655 167647586 1561976 [rt0,rt0,rt2,rt2,rt5,rt1,rt1,(190467405,1364102),rt1,rt2,(163165495,1613175),rt2,rt0,rt2,rt2,rt1,(192904558,1343911),rt2,rt0,(78218792,3510057),(50894311,5465353),rt0,(221167001,1157850),(144469073,1835759),(152966101,1729683)] [rt289,rt289,rt289,rt289,rt289,rt289,rt289,rt289,(135811505,1966171),(135811505,1966171),(135811505,1966171),rt290,rt290,rt290,(137258954,1944367),rt290,rt290,rt290,(137258954,1944367),rt290,rt290,(109168605,2478095),(146182279,1809952),(144469073,1835759),(152966101,1729683)],
quote90 11901 123366550277 4211176221 202924386 1260898 0 0 [rt2,rt1,rt2,rt1,rt0,rt1,rt0,rt47,rt2,rt8,rt49,rt8,rt0,rt3,rt1,rt0,rt592,rt593,rt0,rt447,rt448,rt2,rt0,rt22,rt20] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt11,rt7,rt7,rt52,rt52,rt52,rt11,rt52,rt52,rt52,rt8,rt52,rt52,rt94,rt34,rt22,rt20],
quote90 11901 123366550277 4061973469 211850218 1210478 0 0 [rt1,rt0,rt2,rt1,rt0,rt5,rt2,rt47,rt1,rt1,rt49,rt1,(186735504,1395021),rt0,rt1,rt0,rt592,rt593,rt1,rt447,rt448,rt1,rt1,rt22,rt20] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt52,rt52,rt52,rt224,rt52,rt52,rt52,rt224,rt52,rt52,rt94,rt34,rt22,rt20],
quote90 11901 125184454096 4103100110 231772524 1097942 0 0 [rt0,rt2,rt2,rt0,rt1,rt5,rt1,(175438919,1488611),rt1,rt1,rt3,rt0,rt1,rt3,rt2,rt0,rt186,rt0,rt5,rt59,rt60,rt1,rt1,(143841870,1845207),(152537010,1734584)] [rt291,rt291,rt291,rt291,rt291,rt291,rt291,rt291,(123435803,2176193),(123435803,2176193),(123435803,2176193),rt10,rt10,rt10,(126854617,2110532),rt10,rt10,rt10,(126854617,2110532),rt10,rt10,(106957513,2530830),(144700018,1832280),(143841870,1845207),(152537010,1734584)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt2,rt0,rt2,rt0,rt1,rt2,rt47,rt5,rt1,rt49,rt0,rt2,rt5,rt0,rt1,rt592,rt593,rt0,rt447,rt448,rt1,rt1,rt22,rt20] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt52,rt52,rt52,rt224,rt52,rt52,rt52,rt224,rt52,rt52,rt94,rt34,rt22,rt20],
quote90 11901 139061779088 2993980372 202924386 1260898 0 0 [rt0,rt2,rt0,rt5,rt1,rt1,rt0,(243249772,1033110),rt2,rt2,rt2,rt8,rt8,rt11,rt3,rt1,rt0,rt2,rt11,(99042521,2744795),(64443616,4288088),rt0,rt0,(146671909,1802577),(154473137,1712468)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt11,rt11,rt18,rt292,rt292,rt292,rt3,rt292,rt292,rt292,rt3,rt292,rt292,(112394569,2401155),(151388211,1747707),(146671909,1802577),(154473137,1712468)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt1,rt0,rt5,rt0,rt1,rt5,rt47,rt1,rt0,rt49,rt5,rt0,rt5,rt1,rt3,rt592,rt2,rt1,rt447,rt448,rt5,rt79,rt22,rt20] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt52,rt52,rt52,rt224,rt52,rt52,rt52,rt224,rt52,rt52,rt94,rt34,rt22,rt20],
quote90 11901 139061779088 2432233559 250671290 991188 0 0 [rt1,rt0,rt1,rt2,rt3,rt0,rt0,(217447085,1178863),rt8,rt8,rt0,rt0,rt2,rt3,rt1,rt8,rt1,rt2,rt1,(88862830,3072936),(57820031,4793741),rt0,(225192984,1135108),(145595052,1818798),(153736422,1720884)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,(155937193,1695744),rt293,rt293,rt293,(155937193,1695744),rt293,rt293,rt293,rt2,rt293,rt293,(111829614,2414629),(148843289,1776778),(145595052,1818798),(153736422,1720884)],
quote90 0 186087653048 0 202924386 1260898 0 0 [rt1,rt3,rt1,rt3,rt5,rt1,rt1,rt5,rt1,rt1,rt0,rt5,rt1,rt1,rt3,rt0,rt1,rt3,rt0,(131912465,2024903),(79034652,3471345),rt5,(241476007,1043130),(149044109,1774484),(156096041,1693930)] [rt294,rt294,rt294,rt294,rt294,rt294,rt294,rt294,rt1,rt0,rt2,rt295,rt295,rt295,rt0,rt295,rt295,rt295,(231481024,1099589),rt295,rt295,(122592023,2192399),(159605698,1653839),(149044109,1774484),(156096041,1693930)],
quote90 11901 130484423601 3773059817 250671290 991188 0 0 [rt3,rt18,rt8,rt8,rt2,rt3,rt2,(217238969,1180039),rt1,rt2,rt8,rt2,rt3,rt1,rt18,rt2,rt8,rt18,rt11,(88780725,3075781),(57766608,4798455),rt1,(225161929,1135284),(145586366,1818929),(153730480,1720951)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,(135276010,1974237),rt3,(155793114,1697390),rt296,rt296,rt296,(155793114,1697390),rt296,rt296,rt296,rt3,rt296,rt296,(109034011,2481305),(148822762,1777012),(145586366,1818929),(153730480,1720951)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt3,rt0,rt2,rt5,rt1,rt342,rt2,rt47,rt1,rt1,rt49,rt5,rt0,rt1,(212405633,1207341),rt0,rt2,rt593,rt1,rt447,rt448,rt1,rt1,rt22,rt20] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt52,rt52,rt52,rt224,rt52,rt52,rt52,rt224,rt52,rt52,rt94,rt34,rt22,rt20],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt0,rt3,rt1,rt5,rt1,(325234899,729113),rt47,rt1,rt0,rt49,(260368200,957105),rt3,rt5,rt0,rt1,rt2,rt2,rt2,rt447,rt448,rt5,rt1,rt22,rt20] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt52,rt52,rt52,rt224,rt52,rt52,rt52,rt224,rt52,rt52,rt94,rt34,rt22,rt20]]
private theorem success : checkAll pk2_29_21_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25980896356383088,44560780079707408,42574207185507944,55245447754722616,38246861889512288,50391674083954200,51670499068188344,57906668108520624⟩,⟨25980894350414556,38985268494254192,38048756771596272,48045451607185120,35057708844930164,44729111776620128,45419710537870336,52083434161309520⟩,⟨24398812632966504,33676159236838332,32769066835591668,40857140266512144,31132599747591220,39077775571430464,37376164795928816,44111749876589424⟩,⟨18803014843281700,31518621532369684,32769051597139724,38976177718543808,30279656800717784,37230045025108928,37376149557476872,42545319503100128⟩,⟨17326975892848794,30610349195006352,31217255018885752,37652524888601376,28723860667561228,36296200805820640,36156838647390560,41291439172226552⟩,⟨10222241191035836,30103705569240108,29480969534226140,36772252332997008,23710687731933536,33935854923750524,34490953463470892,40167702827453696⟩,⟨7139193351216695,20576568544697436,23978470340437736,34866947876189576,19695173072810272,32128121568978200,29662071730893608,37558882038853064⟩,⟨7139187966049287,17350340210978710,22194651450802196,32252692639781048,18851178127902084,29143049295453460,29662066345726200,35662905880445976⟩,⟨24183011860,13693265876882390,19183555788830956,29272219188999920,11811382865765810,25233976455371876,25900591516311916,33380717673537024⟩,⟨23790110340,12013113128904732,19183555395929436,28034345986261720,11811382472864290,23587032063745684,25900591123410396,32462910390178432⟩,⟨23512039308,12013112850833700,19183555117858404,28034345708190688,11811382194793258,23587031785674652,25900590845339364,32462910112107400⟩,⟨20343747048,9849938934741252,9970518497233498,26765522909815832,11811379026500998,21898911018689608,21781877179987452,31522154881096648⟩,⟨20237449712,9849938828443916,9970518390936162,19820436981930364,11248933268643950,21325150336966156,21219431422130400,31295648490452604⟩]
private theorem credit : claim92 pk2_29_21_0_0 mn introIndices startCap (flat92 59929500188419168) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_21_0_0 lg 59929500188419168 ≤ 103168938298772033 := by decide +kernel
theorem cert : Cert pk2_29_21_0_0 vx1 103168938298772033 := approve _ lg mn tickets _ success 59929500188419168 qs92 credit amount
theorem total : totalFee pk2_29_21_0_0 103168938298772033 ≤ 106574927599942712 := by decide +kernel
end pk2_29_21_0_0_v
namespace pk2_29_21_5_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,222544090603,740418133,224556468],
vx0,
vx0,
![847749515809,0,0,1823686237],
vx0,
vx0,
![0,0,0,1118217992],
vx0,
vx0,
vx0,
vx0,
vx0,
![0,100959362162,454054940,0],
![9591176490217,399480145391,132753986567,0],
![36388879274568,134720828429,54039964812,0],
![0,576482047062,0,0],
vx15] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1287855172145,108754865074,21196114606,553657634]
  | some i => match i.val with
    | 1 => ![720380392948,55813538277,13372967271,223247340]
    | 3 => ![1438240618985,71799658511,20643143163,147047162]
    | 4 => ![1078171988490,68307964154,16944590863,157620852]
    | 5 => vx38
    | 7 => vx38
    | 9 => ![1328604353086,108586676204,24158996266,556381394]
    | 10 => vx38
    | 12 => ![2727715186846,131492372112,35986059615,372564846]
    | 13 => vx38
    | 15 => ![2500207331145,121350216516,33649145557,429887234]
    | 16 => ![4317434791006,197488346310,52315332098,206168050]
    | 17 => ![1736825820227,109923389829,25353795147,536733746]
    | 18 => ![1316171142145,109259338175,21486969966,545793046]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt0,rt2,rt0,rt203,rt1,rt204,rt0,rt227,rt205,(237815200,1063809),(169762065,1537822),rt2,(194007133,1334776),rt0,rt2,(154289151,1714570),rt2,(60593964,4569281),(39241856,7126511),rt1,rt1,rt594,rt595] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt297,rt297,rt297,(106330791,2545778),rt297,rt297,rt297,(106330791,2545778),rt297,rt297,(106386813,2544441),(143400488,1851855),rt594,rt595],
quote90 11901 71798871882 6355059915 250671290 991188 179386294 1455908 [rt0,rt1,rt0,rt0,rt1,rt1,rt2,(198934493,1293954),rt0,rt8,(142073891,1871838),rt11,rt0,rt11,rt2,rt0,rt0,rt0,rt3,(80512255,3401954),(52386591,5304068),rt3,rt0,(145399041,1821750),(153602324,1722415)] [rt298,rt298,rt298,rt298,rt298,rt298,rt298,rt298,rt11,rt3,rt8,rt299,rt299,rt299,rt11,rt299,rt299,rt299,rt8,rt299,rt299,(111366386,2425677),(148380060,1782069),(145399041,1821750),(153602324,1722415)],
quote90 11901 68307182622 6489399940 222955085 1147750 167768165 1560598 [rt1,rt2,rt3,rt0,rt5,rt1,rt5,(173250103,1506745),rt0,(189360624,1373272),(116663249,2306266),rt2,rt0,rt2,rt2,rt0,rt0,(180048075,1450425),(254340944,978290),(70379235,3913397),(45793374,6086630),rt1,(220659444,1160717),(144327121,1837897),(152868987,1730792)] [rt300,rt300,rt300,rt300,rt300,rt300,rt300,rt300,rt491,rt491,rt491,rt301,rt301,rt301,rt491,rt301,rt301,rt301,rt491,rt301,rt301,(108833131,2486096),(145846805,1815006),(144327121,1837897),(152868987,1730792)],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt0,rt1,rt3,rt0,rt2,rt53,rt2,rt37,rt3,rt8,rt38,rt8,(168445802,1552858),rt18,rt596,rt3,(147585101,1791150),(153092858,1728235),rt2,rt597,rt598,rt1,rt1,rt22,rt20] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt82,rt82,rt82,rt11,rt82,rt82,rt82,rt11,rt82,rt82,rt94,rt34,rt22,rt20],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt1,rt0,rt0,rt1,rt2,rt0,rt1,rt37,rt2,rt58,rt38,rt1,(168445802,1552858),rt1,rt596,rt1,(147585101,1791150),(153092858,1728235),rt2,rt597,rt598,rt1,rt79,rt22,rt20] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt82,rt82,rt82,rt449,rt82,rt82,rt82,rt449,rt82,rt82,rt94,rt34,rt22,rt20],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt2,rt0,rt0,rt2,rt0,rt340,rt0,rt229,rt2,rt230,rt231,rt0,rt2,rt0,rt2,rt1,(168239250,1555217),(156684937,1687203),rt1,(68217517,4044008),(39851200,7017055),rt5,(219841800,1165336),rt599,rt600] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt101,rt101,rt101,rt302,rt302,rt302,(119708660,2247776),rt302,rt302,rt302,(119708660,2247776),rt302,rt302,rt94,(145306376,1823146),rt599,rt600],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt1,rt0,rt1,rt1,rt53,rt2,rt37,rt2,rt58,rt38,rt2,(168445802,1552858),rt2,rt596,rt0,(147585101,1791150),rt2,rt0,rt597,rt598,rt1,rt1,rt22,rt20] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt82,rt82,rt82,rt449,rt82,rt82,rt82,rt449,rt82,rt82,rt94,rt34,rt22,rt20],
quote90 11901 131491529794 3325969453 250671290 991188 0 0 [rt0,rt1,rt1,rt0,rt0,rt1,rt0,(246331145,1015704),rt0,rt8,(192499297,1347268),rt3,rt8,rt8,rt11,rt1,rt0,rt0,rt2,(100620431,2699040),(65470309,4215787),rt0,rt1,(147526183,1791823),(155057575,1705792)] [rt303,rt303,rt303,rt303,rt303,rt303,rt303,rt303,rt8,rt18,rt8,rt304,rt304,rt304,rt11,rt304,rt304,rt304,rt11,rt304,rt304,rt8,(153407104,1724645),(147526183,1791823),(155057575,1705792)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt5,rt5,rt5,rt2,rt53,rt1,rt37,rt1,rt58,rt38,rt1,rt3,rt0,rt596,rt1,rt3,(153092858,1728235),rt0,rt597,rt598,rt5,rt1,rt22,rt20] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt82,rt82,rt82,rt449,rt82,rt82,rt82,rt449,rt82,rt82,rt94,rt34,rt22,rt20],
quote90 11901 121349343159 3278238632 202924386 1260898 0 0 [rt0,rt0,rt0,rt1,rt0,rt0,rt2,(223976337,1141981),rt18,rt3,(176443696,1480287),rt1,rt1,rt2,rt1,rt18,rt1,rt0,rt1,(94217927,2887405),(61304414,4513097),rt1,rt1,(146848894,1799911),(154594219,1711085)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt2,rt8,rt305,rt305,rt305,rt3,rt305,rt305,rt305,rt8,rt305,rt305,(111199659,2429654),(151806478,1742929),(146848894,1799911),(154594219,1711085)],
quote90 0 197487554302 0 250671290 991188 0 0 [rt5,rt0,rt5,rt2,rt5,rt5,rt0,rt5,rt1,rt0,rt2,rt1,rt0,rt0,rt1,rt0,rt0,rt1,rt1,(145358163,1822366),(94579656,2874873),(303361148,805994),rt1,(152258759,1737763),(158295293,1668807)] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt306,rt306,rt306,rt5,rt306,rt306,rt306,rt1,rt306,rt306,(127577863,2096642),(164591537,1596885),(152258759,1737763),(158295293,1668807)],
quote90 11901 109922569099 4613479330 232603554 1093248 0 0 [rt2,rt3,rt3,rt8,rt2,rt0,rt0,(176067963,1483399),rt0,rt2,(122570628,2192810),rt3,rt3,rt2,rt3,rt2,rt3,rt3,rt11,(71490939,3852693),(47326142,5887161),rt5,(221079933,1158342),(144576317,1834143),rt20] [rt307,rt307,rt307,rt307,rt307,rt307,rt307,rt307,rt492,rt492,rt492,rt371,rt371,rt371,rt492,rt371,rt371,rt371,rt492,rt371,(58735008,4716292),(106722714,2536430),(146124731,1810819),(144576317,1834143),rt20],
quote90 11901 109258526707 4913843037 176667234 1478435 0 0 [rt5,rt0,rt0,rt5,rt3,(205715988,1245129),rt0,(149215008,1772532),rt0,(150764134,1754836),(92884325,2933609),rt2,(171413213,1521963),rt0,(194977048,1326741),rt0,(150185017,1761451),(155789806,1697428),(220073086,1164029),(60896897,4545324),(39623533,7057951),rt5,(217072860,1180977),(143324033,1853007),(152182740,1738631)] [rt308,rt308,rt308,rt308,rt308,rt308,rt308,rt308,(104424856,2591235),(104424856,2591235),(104424856,2591235),rt309,rt309,rt309,(106862379,2533099),rt309,rt309,rt309,(106862379,2533099),rt309,rt309,(106462546,2542635),(143476221,1850715),(143324033,1853007),(152182740,1738631)],
quote90 11901 108754074740 4933251371 172866441 1509924 0 0 [rt2,rt1,rt1,rt0,rt5,(201290245,1274437),rt1,(147195180,1795604),rt0,(147520617,1791887),(90886025,3002841),rt1,(169170191,1544583),rt0,(192425687,1347878),rt2,(148219780,1783900),rt2,rt3,(60100033,4608342),(39105040,7151088),(252678384,984133),rt1,(143239737,1854277),(152125070,1739290)] [rt310,rt310,rt310,rt310,rt310,rt310,rt310,rt310,(102178275,2653867),(102178275,2653867),(102178275,2653867),rt311,rt311,rt311,(105464037,2566450),rt311,rt311,rt311,(105464037,2566450),rt311,rt311,(106263330,2547387),(143277005,1853715),(143239737,1854277),(152125070,1739290)]]
private theorem success : checkAll pk2_29_21_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨16788425267467022,35368308990791348,33381736096591884,46052976665806560,29054390800596228,41199202995038144,42478027979272280,48714197019604560⟩,⟨16788424072829490,29792798216669120,28856286494011204,38852981329600064,25865238567345096,35536641499035072,36227240260285280,42890963883724464⟩,⟨16788423217304730,26086087391403848,23576595829219440,31664669260139912,21940128741218992,29885304565058260,28183693789556592,34919278870217192⟩,⟨14141255933465162,23923835904717520,23576591824881744,29783717946285828,21940124736881296,28037585252850968,28183689785218896,33352859730842144⟩,⟨12757096343982192,23225076317525652,22528217295320344,28660873297322768,21383058804534872,27289407614867292,27135546520078072,32119618657228760⟩,⟨6004109437213998,23014039584576512,19106565804025496,27981398313317580,18247680728571868,26162917231107592,25761400786510792,31062708120263872⟩,⟨2744654008032162,14398220172219558,15363001444294640,26562147564463992,14738240745477252,24836461309574360,21673061338721940,28933206020441444⟩,⟨22125269208,11600273314847572,13755123963846396,23873303887823608,13929127330357524,22411942416792816,21673056940350656,27190089961890420⟩,⟨16266747596,11600267456325960,7870985200937064,17801612359685510,9691770272141858,19441565521558828,18370386809403292,25308346386725732⟩,⟨10533837676,10176918019173296,7870979468027144,16583124766806456,9691764539231938,18186007876445576,18370381076493372,24457057270095264⟩,⟨9644822652,10176917130158272,7870978579012120,16583123877791432,9691763650216914,18186006987430552,18370380187478348,24457056381080240⟩,⟨7057891016,8717987246377823,7870975992080484,15334177384391434,8948581304196380,16968298187821438,16819550238385850,23584488325835052⟩,⟨2136833480,8717982325320287,6616192274847093,15334172463333898,7649719208447698,16575421317171346,14265909346461308,23191611455184960⟩]
private theorem credit : claim92 pk2_29_21_5_0 mn introIndices startCap (flat92 50737029394266080) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_21_5_0 lg 50737029394266080 ≤ 90974216393024625 := by decide +kernel
theorem cert : Cert pk2_29_21_5_0 vx1 90974216393024625 := approve _ lg mn tickets _ success 50737029394266080 qs92 credit amount
theorem total : totalFee pk2_29_21_5_0 90974216393024625 ≤ 94380205694195304 := by decide +kernel
end pk2_29_21_5_0_v
namespace pk2_29_24_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,5903164803,216225548],
![0,0,0,1153204226],
![0,121904049751,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,596911328847,136877466624,1584012926],
![10196719381398,0,0,0],
![35451322326085,109419525315,41575381115,0],
![0,605951569734,0,0],
vx15] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx16
  | some i => match i.val with
    | 1 => ![720380400233,55813541633,13372966663,223247297]
    | 3 => ![1376691435533,71005463537,21836147568,149227651]
    | 4 => ![1036696670572,70233826244,17599102227,171437825]
    | 5 => vx16
    | 7 => vx16
    | 9 => ![2580960868200,136565353185,29628438627,447212003]
    | 10 => vx16
    | 12 => ![3463500802487,155956857516,37259330056,325172982]
    | 13 => vx16
    | 15 => ![3128835684947,147833203335,33088701639,363634866]
    | 16 => ![4358865054960,180742109751,48417439916,252969714]
    | 17 => ![3483744082727,145627031349,30970646363,374080418]
    | 18 => vx16
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt3,rt1,rt2,rt0,rt1,rt165,rt1,rt5,rt142,rt0,rt3,rt0,rt0,rt1,rt1,rt0,rt2,rt493,rt202,rt5,rt575,rt195,rt196] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt75,rt75,rt75,rt13,rt75,rt75,rt75,rt13,rt75,rt494,(115446272,2329638),rt434,rt195,rt196],
quote90 11901 71004672770 6385616107 250671290 991188 176780360 1477497 [rt0,rt2,rt0,rt2,rt0,rt2,rt2,rt495,rt2,rt2,rt0,rt8,rt0,rt18,rt3,rt0,rt2,rt0,rt18,rt496,rt497,rt1,rt0,rt450,rt451] [rt65,rt65,rt65,rt65,rt65,rt65,rt65,rt65,rt3,rt3,rt18,rt66,rt66,rt66,rt11,rt66,rt66,rt66,rt18,rt66,rt66,(120403433,2234432),(149824922,1765565),rt450,rt451],
quote90 11901 70233040058 6415304075 231567070 1099103 174248471 1498474 [rt1,rt2,rt2,rt2,rt1,rt5,rt5,rt1,rt2,rt2,rt2,rt0,rt2,rt3,rt1,rt1,rt0,rt1,rt5,rt498,rt499,rt5,(222287429,1151521),rt452,rt453] [rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt67,rt67,rt67,rt33,rt67,rt67,rt67,rt33,rt67,rt67,(118446548,2272016),(146922836,1798797),rt452,rt453],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt1,rt2,rt2,rt2,rt0,rt0,rt1,rt28,rt11,rt3,rt62,rt3,rt0,rt2,rt0,rt0,rt0,rt102,rt1,rt93,rt35,rt0,rt1,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt18,rt4,rt8,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt11,rt12,rt12,rt139,rt34,rt22,rt20],
quote90 11901 134544546632 3604922226 202924386 1260898 0 0 [rt2,rt0,rt3,rt0,rt1,rt1,rt0,rt28,rt3,rt1,rt0,rt0,rt108,rt0,rt2,rt1,rt0,rt102,rt3,rt93,rt35,rt5,rt79,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt139,rt34,rt22,rt20],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt2,rt1,rt0,rt2,rt1,rt5,rt2,rt1,rt5,rt2,(182142614,1433072),rt0,rt3,rt5,rt0,rt2,rt1,(185814315,1402652),rt5,rt500,rt501,rt5,rt488,rt197,rt198] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt68,rt68,rt68,rt19,rt68,rt68,rt68,rt19,rt68,rt68,(115468534,2329211),rt439,rt197,rt198],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt0,rt2,rt1,rt0,rt1,rt1,rt28,rt1,rt1,rt62,rt1,rt0,rt5,rt5,rt2,rt2,rt0,rt0,rt93,rt35,rt5,rt79,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt139,rt34,rt22,rt20],
quote90 11901 155956055317 2253091265 202924386 1260898 0 0 [rt1,rt2,rt2,rt1,rt0,rt2,rt2,rt1,rt1,rt8,rt0,rt3,rt2,rt2,rt3,rt0,rt0,rt2,rt2,rt601,rt602,rt3,rt2,rt454,rt455] [rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt11,rt18,rt3,rt84,rt84,rt84,rt8,rt84,rt84,rt84,rt3,rt84,rt84,(121796041,2207686),(151791254,1743103),rt454,rt455],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt5,rt2,rt5,rt2,rt1,rt1,rt28,rt5,rt2,rt0,rt5,rt108,rt25,rt2,rt5,rt0,rt0,rt2,rt93,rt35,rt603,rt79,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt139,rt34,rt22,rt20],
quote90 11901 147832400691 2013319391 202924386 1260898 0 0 [rt1,rt1,rt2,rt0,rt2,rt1,rt0,rt502,rt8,rt11,rt0,rt0,rt0,rt2,rt0,rt3,rt1,rt1,rt1,rt503,rt504,rt3,rt1,rt604,rt605] [rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt2,rt3,rt69,rt69,rt69,rt36,rt69,rt69,rt69,rt2,rt69,rt69,(119145274,2258596),(148934659,1775734),rt604,rt605],
quote90 0 180741298782 0 202924386 1260898 0 0 [rt0,rt1,rt5,rt2,rt5,rt1,rt2,rt5,rt0,rt0,rt0,rt0,rt2,rt2,rt2,rt25,rt1,rt0,rt1,rt505,rt506,(311397434,777748),(241215926,1044599),rt456,rt457] [rt61,rt61,rt61,rt61,rt61,rt61,rt61,rt61,rt1,rt0,rt2,rt70,rt70,rt70,rt0,rt70,rt70,rt70,rt0,rt70,rt70,(129786240,2056931),(159433795,1655802),rt456,rt457],
quote90 11901 145626153843 3154175681 250671290 991188 0 0 [rt11,rt11,rt2,rt3,rt1,rt2,rt1,(215073874,1192269),rt0,rt0,rt11,rt2,rt8,rt1,rt11,rt0,rt2,rt8,rt8,(101024084,2687335),(63790813,4334059),rt3,rt1,(146264730,1808710),rt20] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt3,rt2,(168508460,1552142),rt372,rt372,rt372,(168508460,1552142),rt372,rt372,rt372,(168508460,1552142),rt372,(96050286,2831560),(118425370,2272423),(147483936,1792306),(146264730,1808710),rt20],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt3,rt0,rt5,rt0,rt1,rt1,rt28,rt1,rt0,rt3,rt5,rt0,rt5,rt0,rt5,rt1,rt0,rt2,rt93,rt35,rt0,rt1,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt139,rt34,rt22,rt20],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt3,rt0,rt0,rt0,rt5,rt1,rt1,rt28,rt3,rt1,rt62,rt0,rt2,rt0,rt0,rt5,rt0,rt0,rt2,rt93,rt35,rt5,rt79,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt139,rt34,rt22,rt20]]
private theorem success : checkAll pk2_29_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨34587891785890268,53167775509214584,51181202615015128,63852443184229800,46853857319019472,58998669513461392,60277494497695520,66513663538027808⟩,⟨34587889444923508,47592263588763144,46655751866105216,56652446701694072,43664703939439152,53336106871129072,54026705632379288,60690429255818488⟩,⟨30431036155447476,40466545692063784,41376061568510688,49464134999431160,39739594480510256,47684770304349496,45983159528847832,52718744609508440⟩,⟨23409207972830504,38132699604884264,41376054908451240,47583181029855320,37066801927135104,45837048336420456,45983152868788384,51152322814411640⟩,⟨21841176503629468,37081015213060664,39379732164165672,46022164766092040,35524709852803392,44629911422425840,44585065414083048,49868084005111768⟩,⟨15536623701145788,36610992439388544,37187411964954544,44904520330319016,30210953551751504,41278614734193608,42649301219288664,48660902541873856⟩,⟨13373783699640804,26230016355130052,31001470520208344,42534938992109464,25662963630102072,39005156268465584,37191011508842512,45606561037622040⟩,⟨12021890513221334,23143320134971548,29030159694174312,39765829510667928,24764950561057112,35801784341463148,37191009842332944,43586042817582656⟩,⟨16070504112,14267719620520704,25628504622912124,36441326400457056,19260186007280020,28689832667918604,32960163649449632,40954600755204456⟩,⟨15282362584,12517080359984504,25628503834770596,35114599013843760,19260185219138492,27532820019576024,32960162861308104,39973687438749456⟩,⟨15151311556,12517080228933476,25628503703719568,35114598882792732,19260185088087464,27532819888524996,32960162730257076,39973687307698432⟩,⟨10902449368,10722671545866746,13117125807772894,33754699870496988,15369698869234450,26346878482956728,28486813774557980,38968247717314920⟩,⟨10796239936,10722671439657314,13117125701563462,23839786344980840,14637808859844774,25602868522600152,27754923765168304,38719983427923680⟩]
private theorem credit : claim92 pk2_29_24_0_0 mn introIndices startCap (flat92 68536495903117104) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_24_0_0 lg 68536495903117104 ≤ 113123031773290404 := by decide +kernel
theorem cert : Cert pk2_29_24_0_0 vx1 113123031773290404 := approve _ lg mn tickets _ success 68536495903117104 qs92 credit amount
theorem total : totalFee pk2_29_24_0_0 113123031773290404 ≤ 116566960734522783 := by decide +kernel
end pk2_29_24_0_0_v
namespace pk2_29_24_16_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,121904049751,0,215577223],
![0,0,3921154096,0],
![0,0,1982010708,0],
![0,0,0,1153852551],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,127963902655,98912735666,0],
![4829890343684,328264487810,0,2652918258],
![9865493557505,167602645206,67201558633,0],
![28113860898054,688451388225,0,0],
vx39] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx17
  | some i => match i.val with
    | 1 => ![720380400233,55813541633,13372966662,223247297]
    | 3 => ![1376691435533,70800307606,21836147924,156955834]
    | 4 => ![1036696670572,70233826244,17599101651,171437825]
    | 5 => vx17
    | 7 => vx17
    | 9 => ![2580960875943,136565360824,29628438785,447036002]
    | 10 => vx17
    | 12 => ![3463977231000,155819952612,37265267455,325821307]
    | 13 => vx17
    | 15 => ![3128835684947,147833209733,33088701638,363634866]
    | 16 => ![4358865059752,180742133793,48417439562,252969714]
    | 17 => ![3482644430772,144763656732,31117565155,380421298]
    | 18 => vx17
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt3,rt1,rt2,rt2,rt2,rt5,rt5,rt165,rt0,rt2,rt142,rt1,rt1,rt0,rt1,rt5,rt0,rt0,rt1,rt493,rt202,(162835026,1616950),rt490,rt149,rt150] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt75,rt75,rt75,rt13,rt75,rt75,rt75,rt13,rt75,rt494,(89548713,3049173),rt363,rt149,rt150],
quote90 11901 70799524322 6393509034 250671290 991188 176107225 1483074 [rt2,rt1,rt2,rt0,rt1,rt3,rt1,rt495,rt1,rt8,rt2,rt18,rt0,rt3,rt3,rt0,rt0,rt0,rt3,rt496,rt497,rt0,(213892084,1198944),rt606,rt607] [rt65,rt65,rt65,rt65,rt65,rt65,rt65,rt65,rt18,rt2,rt8,rt66,rt66,rt66,rt11,rt66,rt66,rt66,rt18,rt66,rt66,(95345413,2851999),(141373877,1882383),rt606,rt607],
quote90 11901 70233040058 6415304075 231567070 1099103 174248471 1498474 [rt2,rt1,rt0,rt2,rt5,rt5,rt1,rt1,rt0,rt2,rt1,rt0,rt3,rt0,rt0,rt2,rt2,rt1,rt5,rt498,rt499,(169789168,1537512),(209501363,1223746),rt608,rt609] [rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt67,rt67,rt67,rt33,rt67,rt67,rt67,rt33,rt67,rt67,(92443326,2948887),(138471791,1926098),rt608,rt609],
quote90 11901 134544546632 3767153075 202924386 1260898 0 0 [rt2,rt0,rt2,rt1,rt0,rt2,rt0,rt28,rt8,rt2,rt62,rt2,rt0,rt8,rt1,rt2,rt2,rt0,rt0,rt93,rt35,rt85,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt18,rt4,rt8,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt8,rt12,rt12,rt72,rt32,rt16,rt17],
quote90 11901 134544546632 3604922226 202924386 1260898 0 0 [rt1,rt2,rt2,rt25,rt0,rt1,rt2,rt28,rt1,rt0,rt0,rt0,rt108,rt1,rt0,rt0,rt0,rt102,rt1,rt93,rt35,rt85,rt1,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt72,rt32,rt16,rt17],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt2,rt0,rt2,rt0,rt2,rt1,rt2,rt444,rt5,rt2,rt0,rt0,rt1,rt25,rt2,rt1,rt610,rt0,rt1,rt500,rt501,(162925981,1615911),(208959393,1226808),rt280,rt281] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt68,rt68,rt68,rt19,rt68,rt68,rt68,rt19,rt68,rt68,(89597397,3047487),rt570,rt280,rt281],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt1,rt2,rt0,rt2,rt5,rt0,rt28,rt5,rt2,rt0,rt0,rt0,rt25,rt5,rt0,rt1,rt102,rt1,rt93,rt35,rt85,rt1,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt72,rt32,rt16,rt17],
quote90 11901 155819120648 2259096459 202924386 1260898 0 0 [rt3,rt1,rt1,rt2,rt0,rt2,rt2,rt5,rt0,rt8,rt0,rt3,rt8,rt11,rt8,rt1,rt1,rt0,rt2,(118269620,2275414),(63428865,4359548),(182338907,1431446),rt1,(137754820,1936898),(148904353,1776080)] [rt312,rt312,rt312,rt312,rt312,rt312,rt312,rt312,rt2,rt3,rt11,rt313,rt313,rt313,rt8,rt313,rt313,rt313,rt3,rt313,rt313,(97315811,2794864),(143344276,1852702),(137754820,1936898),(148904353,1776080)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt1,rt1,rt5,rt1,rt1,rt5,rt28,rt5,rt0,rt2,rt1,rt0,rt5,rt2,rt5,rt1,rt0,rt0,rt93,rt35,rt85,rt1,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt72,rt32,rt16,rt17],
quote90 11901 147832400691 2013319391 202924386 1260898 0 0 [rt0,rt3,rt0,rt0,rt0,rt0,rt1,rt502,rt8,rt8,rt3,rt0,rt0,rt3,rt3,rt8,rt1,rt0,rt2,rt503,rt504,rt3,rt1,rt611,rt612] [rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt2,rt36,rt36,rt69,rt69,rt69,rt36,rt69,rt69,rt69,rt2,rt69,rt69,(94418356,2880461),(140483614,1895793),rt611,rt612],
quote90 0 180741298782 0 250671290 991188 0 0 [rt0,rt0,rt5,rt0,rt5,rt1,rt2,rt5,rt3,rt1,rt3,rt0,rt2,rt0,rt0,rt5,rt0,rt0,rt2,rt505,rt506,(202012825,1268450),(228429860,1116824),rt613,rt614] [rt61,rt61,rt61,rt61,rt61,rt61,rt61,rt61,rt61,rt0,rt2,rt70,rt70,rt70,rt0,rt70,rt70,rt70,rt0,rt70,rt70,(104954285,2578608),(150982750,1752339),rt613,rt614],
quote90 11901 144762861181 3189460825 250671290 991188 0 0 [rt11,rt11,rt3,rt3,rt0,rt0,rt0,(216094140,1186506),rt3,rt0,rt8,rt0,rt8,rt1,rt3,rt5,rt3,rt3,rt2,(101426600,2675664),(63770680,4335477),rt0,rt2,(137810392,1936061),(148942372,1775646)] [rt314,rt314,rt314,rt314,rt314,rt314,rt314,rt314,(149603575,1768093),(168455277,1552750),(168455277,1552750),rt373,rt373,rt373,rt2,rt373,rt373,rt373,(168455277,1552750),rt373,(96019972,2832439),(93105056,2925961),(139133521,1916130),(137810392,1936061),(148942372,1775646)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt3,rt2,rt0,rt1,rt1,rt1,rt3,rt28,rt25,rt2,rt0,rt5,rt3,rt1,rt5,rt1,rt0,rt0,rt0,rt93,rt35,rt85,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt72,rt32,rt16,rt17],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt2,rt0,rt0,rt0,rt1,rt5,rt28,rt0,rt0,rt62,rt0,rt108,rt1,rt0,rt5,rt2,rt0,rt0,rt93,rt35,rt85,rt1,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt72,rt32,rt16,rt17]]
private theorem success : checkAll pk2_29_24_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨34587886858116680,53167770581441000,51181197687241528,63852438256456200,46853852391245880,58998664585687792,60277489569921928,66513658610254216⟩,⟨34587884784512104,47592258928351728,46655747205693808,56652442041282656,43664699279027704,53336102210717672,54026700971967880,60690424595407080⟩,⟨30431031561612432,40466541098228744,41376056974675648,49464130405596112,39739589886675192,47684765710514568,45983154935012792,52718740015673392⟩,⟨23409204205467276,38132695837521040,41376051141088016,47583177262492096,37066798159771888,45837044569057312,45983149101425160,51152319047048416⟩,⟨21841173538006060,37081012247437256,39379729198542272,46022161800468640,35524706887179980,44629908456802496,44585062448459632,49868081039488368⟩,⟨15536620627472926,36610989365715648,37187408891281624,44904517256646096,30210950478078604,41278611660520696,42649298145615760,48660899468200944⟩,⟨13377128445796010,26228955974743048,31001467780925884,42534936252827000,25662960890819544,39005153529183120,37191008769560056,45606558298339576⟩,⟨12025278504400816,23143315636468468,29029307073250600,39765825012164848,24764946062554020,35801779842960052,37191005343829872,43586038319079576⟩,⟨11872464856,14267715422481448,25628500424872876,36441322202417800,15369699839249938,29976069447713048,32960159451410388,40954596557165192⟩,⟨10963599096,12517076041221016,25628499516007116,35114594695080272,15369698930384178,28183875948851816,32960158542544628,39973683119985960⟩,⟨10840358796,12517075917980716,25628499392766816,35114594571839972,15369698807143878,28183875825611516,32960158419304328,39973682996745664⟩,⟨9795457368,10722670438874746,13117124700780894,33754698763504988,15369697762242450,26346877375964728,28486812667565980,38968246610322920⟩,⟨9692929584,10722670336346962,13117124598253110,23839785241670488,14637807756534422,25602867419289800,27754922661857952,38719982324613328⟩]
private theorem credit : claim92 pk2_29_24_16_0 mn introIndices startCap (flat92 68536490974466016) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_24_16_0 lg 68536490974466016 ≤ 111190009811872110 := by decide +kernel
theorem cert : Cert pk2_29_24_16_0 vx1 111190009811872110 := approve _ lg mn tickets _ success 68536490974466016 qs92 credit amount
theorem total : totalFee pk2_29_24_16_0 111190009811872110 ≤ 114633938773104489 := by decide +kernel
end pk2_29_24_16_0_v
namespace pk2_29_24_24_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,85102336680,2983588212,118642149],
![0,0,0,55742322],
![0,0,197186104,0],
![0,0,0,1378562322],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,567126275847,22500331333,0],
![6947688430395,0,116778579751,1408149893],
![9174159008092,117418767853,29557773702,0],
![26687397360757,460045369267,0,0],
vx49] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2458473872530,134545434783,24734594076,470704197]
  | some i => match i.val with
    | 1 => ![720380400232,55813571758,13372966712,223247960]
    | 3 => ![928436571571,67773429576,29421296910,187844865]
    | 4 => ![813267120571,62718006243,21124982316,205298977]
    | 5 => vx33
    | 7 => vx33
    | 9 => ![2458473872520,134545434783,31359373409,470704197]
    | 10 => vx33
    | 12 => ![3099432880920,147119483861,41240342700,367014059]
    | 13 => vx33
    | 15 => ![3037946178255,145627003236,35020773089,376832037]
    | 16 => ![3777155757256,191200884509,60239547326,297118130]
    | 17 => ![3372815543255,145627003236,30950147819,376832037]
    | 18 => vx33
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt3,rt2,rt0,rt2,rt5,rt1,rt0,rt2,rt1,rt142,rt0,rt0,rt3,rt2,rt5,rt2,rt0,rt0,rt507,rt202,rt615,rt490,rt149,rt150] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt76,rt76,rt76,rt13,rt76,rt76,rt76,rt13,rt76,rt374,rt8,rt363,rt149,rt150],
quote90 11901 67772594972 6509967784 226779767 1126145 159470348 1655385 [rt0,rt0,rt3,rt1,rt5,rt1,rt0,rt1,rt0,rt3,rt3,rt8,rt0,rt2,rt8,rt1,rt2,rt2,rt11,(123710655,2170915),(50993914,5454588),rt0,rt1,rt458,rt459] [rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt8,rt8,rt8,rt129,rt129,rt129,rt8,rt129,rt129,rt129,rt3,rt129,(103450210,2616985),(118490443,2271173),(146569185,1804124),rt458,rt459],
quote90 11901 62717195042 6704470359 198648513 1296323 139688597 1907769 [rt1,rt0,rt2,rt0,rt1,rt1,rt5,(233870222,1086093),rt0,rt2,rt0,rt3,rt1,rt1,rt1,rt0,rt0,rt0,rt1,(100981025,2688584),(48885048,5695842),rt1,rt0,rt616,rt617] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt178,rt178,rt178,rt3,rt178,rt178,rt178,rt3,rt178,(99172002,2741040),(117088298,2298102),(140886778,1889720),rt616,rt617],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt0,rt2,rt1,rt0,rt0,rt0,rt1,rt28,rt3,rt8,rt0,rt11,rt0,rt8,rt2,rt3,rt0,rt3,rt0,rt48,rt35,rt1,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt8,rt4,rt8,rt9,rt9,rt9,rt8,rt9,rt9,rt9,rt11,rt9,rt77,rt135,rt32,rt16,rt17],
quote90 11901 134544546632 3604922226 202924386 1260898 0 0 [rt2,rt0,rt1,rt1,rt1,rt5,rt0,rt28,rt1,rt1,rt2,rt1,rt108,rt2,rt0,rt2,rt235,rt102,rt2,rt48,rt35,rt179,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt4,rt9,rt77,rt135,rt32,rt16,rt17],
quote90 11901 134544546632 3728703959 287700604 861038 0 0 [rt2,rt0,rt0,rt0,rt1,rt1,rt2,(217773368,1177020),rt5,rt3,rt0,rt2,rt2,rt5,rt8,rt2,rt1,rt102,rt5,rt618,rt35,rt179,rt1,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt99,rt99,rt99,rt4,rt99,rt99,rt99,rt4,rt99,rt77,rt135,(139299143,1913635),rt16,rt17],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt3,rt0,rt0,rt0,rt0,rt222,rt0,rt28,rt5,rt2,rt0,rt2,rt2,rt5,rt236,rt1,rt235,rt102,rt2,rt48,rt35,rt179,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt4,rt9,rt77,rt135,rt32,rt16,rt17],
quote90 11901 147118680374 2640649438 327800896 720094 0 0 [rt3,rt0,rt2,rt1,rt2,rt3,rt0,rt5,rt2,rt8,rt1,rt18,rt2,rt18,rt8,rt1,rt2,rt0,rt11,(121701634,2209499),(56753695,4887841),rt1,rt1,(136669576,1953245),(148161900,1784562)] [rt315,rt315,rt315,rt315,rt315,rt315,rt315,rt315,rt8,rt3,rt11,rt375,rt375,rt375,rt18,rt375,rt375,rt375,rt3,rt375,(115134950,2335796),(118119493,2278297),(146066930,1811690),(136669576,1953245),(148161900,1784562)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt2,rt0,rt1,rt1,rt1,rt28,rt5,rt1,rt0,rt472,rt108,rt25,rt0,rt5,rt2,rt2,rt2,rt48,rt35,rt179,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt4,rt9,rt77,rt135,rt32,rt16,rt17],
quote90 11901 145626153843 2118697106 250671290 991188 0 0 [rt0,rt2,rt0,rt1,rt0,rt1,rt2,(243199755,1033393),rt2,rt8,rt2,rt0,rt2,rt3,rt1,rt8,rt2,rt3,rt0,(104661718,2585586),(55627813,4987196),rt2,(214547304,1195243),(136486531,1956003),(148036673,1785992)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt376,rt376,rt376,rt2,rt376,rt376,rt376,rt2,rt376,(112850897,2390271),(117705532,2286248),(141806951,1875859),(136486531,1956003),(148036673,1785992)],
quote90 0 191200037564 0 250671290 991188 0 0 [rt5,rt1,rt5,rt1,rt1,rt5,rt2,rt5,rt2,rt2,rt1,rt2,rt1,rt0,rt1,rt1,rt0,rt1,rt0,(173754250,1502568),(69163472,3985111),(235783405,1075286),(240680749,1047622),(138687149,1922854),(149542191,1768794)] [rt316,rt316,rt316,rt316,rt316,rt316,rt316,rt316,rt0,rt3,rt2,rt377,rt377,rt377,rt2,rt377,rt377,rt377,rt3,rt377,rt3,(130241200,2050078),(159080084,1659843),(138687149,1922854),(149542191,1768794)],
quote90 11901 145626153843 3154175681 250671290 991188 0 0 [rt2,rt3,rt3,rt2,rt0,rt1,rt0,(214931523,1193073),rt1,rt0,rt8,rt2,rt11,rt1,rt3,rt0,rt2,rt18,rt2,(93509320,2911955),rt9,rt1,rt1,(137483433,1940986),(148718688,1778201)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt508,rt508,rt508,rt378,rt378,rt378,rt508,rt378,rt378,rt378,rt508,rt378,(125290323,2140576),(117705532,2286248),(139018851,1917857),(137483433,1940986),(148718688,1778201)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt0,rt2,rt5,rt2,rt5,rt1,rt28,rt0,rt2,rt3,rt5,rt0,rt25,rt1,rt5,rt0,rt3,rt1,rt48,rt35,rt179,rt1,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt4,rt9,rt77,rt135,rt32,rt16,rt17],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt0,rt0,rt1,rt5,rt1,rt28,rt1,rt1,rt62,rt1,rt108,rt3,rt1,rt5,rt235,rt0,rt2,rt48,rt35,rt179,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt4,rt9,rt77,rt135,rt32,rt16,rt17]]
private theorem success : checkAll pk2_29_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨34587900249450108,53167783972774440,51181211078574968,63852451647789640,46853865782579320,58998677977021232,60277502961255368,66513672001587656⟩,⟨34587895585772644,47592269729612280,46655758006954360,56652452842543208,43664710080288256,53336113011978224,54026711773228432,60690435396667632⟩,⟨30431042471291456,40466552007907768,41376067884354656,49464141315275152,39739600796354208,47684776620193592,45983165844691784,52718750925352416⟩,⟨23409213233912908,38132704865966672,41376060169533632,47583186290937728,37066807188217512,45837053597502944,45983158129870760,51152328075494040⟩,⟨21841180732441560,37081019441872768,39379736392977768,46022168994904152,35524714081615484,44629915651238008,44585069642895128,49868088233923872⟩,⟨15536627594282482,37061888108985272,37187415858091200,44904524223455688,30210957444888200,41139882696111800,42649305112425328,48660906435010528⟩,⟨12854789972146686,26631881322855784,31001474304949908,42663768998696768,25177144316589480,38979325753707728,37191015293584080,45606564822363616⟩,⟨12854788272491598,23324093121748396,28389142224356488,39863729179097792,25177142616934392,35665513592460144,37191013593928992,43586046569178712⟩,⟨19588560368,14267723138576960,25282269965372116,36555800499016520,15369707555345450,29976077163808560,32960167167505884,40954604273260704⟩,⟨16577965688,12517081655587608,25282266954777436,35172542208220080,15369704544750770,28183881563218408,32960164156911204,39973688734352552⟩,⟨16352077476,12517081429699396,25282266728889224,35172541982331868,15369704318862558,28183881337330196,32960163931022992,39973688508464336⟩,⟨11606461888,10722672249879266,13117126511785414,33754700574509508,15369699573246970,26346879186969248,28486814478570500,38968248421327440⟩,⟨11504106320,10722672147523698,13117126409429846,23839787052847224,14637809567711158,25602869230466536,27754924473034688,38719984135790064⟩]
private theorem credit : claim92 pk2_29_24_24_0 mn introIndices startCap (flat92 68536513728540048) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_24_24_0 lg 68536513728540048 ≤ 109922495190533870 := by decide +kernel
theorem cert : Cert pk2_29_24_24_0 vx1 109922495190533870 := approve _ lg mn tickets _ success 68536513728540048 qs92 credit amount
theorem total : totalFee pk2_29_24_24_0 109922495190533870 ≤ 113366424151766249 := by decide +kernel
end pk2_29_24_24_0_v
namespace pk2_29_24_8_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,7598055217,0,1552946793],
![0,0,3180774316,0],
![0,77504281463,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,725146932617,175105400645,0],
![12803193881134,0,0,790750108],
![3845159462509,22969934279,0,0],
![27603168403911,600967270071,0,0],
vx44] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx18
  | some i => match i.val with
    | 1 => ![720380400232,55813541633,13372966712,223247325]
    | 3 => ![941537924571,67401771187,29217548732,208768505]
    | 4 => ![720380400232,57183323577,22590801155,223247325]
    | 5 => vx18
    | 7 => vx18
    | 9 => ![2458473898898,134545347450,31359373697,470705022]
    | 10 => vx18
    | 12 => ![3108946789756,147350406770,40306637754,412997062]
    | 13 => vx18
    | 15 => ![2715403859255,138971725900,36128609697,438763142]
    | 16 => ![3753038091076,190126269312,59834600497,370827882]
    | 17 => ![3037946178255,138028894894,32263710837,429887234]
    | 18 => vx18
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt3,rt2,rt2,rt0,(297991934,824866),rt5,rt165,rt2,rt0,rt142,rt0,rt2,rt5,rt0,rt1,rt2,rt2,rt0,rt507,rt202,rt1,(211618027,1211790),rt460,rt461] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt76,rt76,rt76,rt13,rt76,rt76,rt76,rt13,rt76,rt374,(139440583,1911505),(139870800,1905024),rt460,rt461],
quote90 11901 67400978613 6524265434 229979921 1108068 161720680 1629679 [rt0,rt1,rt0,rt0,rt2,rt2,rt1,rt5,rt0,rt8,rt0,rt3,rt3,rt8,rt8,rt0,rt0,(201438523,1273208),rt3,(123152440,2181636),(51233814,5428660),rt0,rt1,rt619,rt620] [rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt18,rt3,rt8,rt180,rt180,rt180,rt95,rt180,rt180,rt180,rt11,rt180,rt11,(141445673,1881301),(150723253,1755303),rt619,rt620],
quote90 11901 57182532157 6917412203 175960032 1484294 123734175 2170463 [rt0,rt2,rt0,rt2,rt25,rt5,rt1,rt1,rt1,rt1,rt0,rt0,rt0,rt2,rt1,rt2,rt2,rt0,rt5,(104996968,2577590),rt202,rt1,(221170187,1157832),rt460,rt461] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt181,rt181,rt181,rt13,rt181,rt181,rt181,rt13,rt181,rt374,(139440583,1911505),(146184385,1809921),rt460,rt461],
quote90 11901 134544546632 3767153075 202924386 1260898 0 0 [rt0,rt0,rt0,rt0,rt0,rt3,rt1,rt28,rt2,rt3,rt2,rt3,rt0,rt18,rt0,rt0,rt235,rt0,rt1,rt48,rt35,rt2,rt63,rt24,rt23] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt8,rt4,rt18,rt9,rt9,rt9,rt8,rt9,rt9,rt9,rt4,rt9,rt77,rt182,rt78,rt24,rt23],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt0,rt2,rt3,rt5,rt0,rt1,rt3,rt28,rt2,rt0,rt62,rt0,rt108,rt0,rt236,rt3,rt2,rt0,rt0,rt48,rt35,rt1,rt1,rt24,rt23] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt4,rt9,rt77,rt182,rt78,rt24,rt23],
quote90 11901 134544546632 3728703959 287700604 861038 0 0 [rt2,rt3,rt1,rt0,rt2,rt25,rt2,(217773368,1177020),rt1,rt0,rt3,rt1,rt0,rt5,rt0,rt1,rt1,rt102,rt1,rt618,rt35,rt1,rt1,rt24,rt23] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt99,rt99,rt99,rt4,rt99,rt99,rt99,rt4,rt99,rt77,rt182,(143592765,1848959),rt24,rt23],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt0,rt0,rt2,rt3,rt1,rt0,rt28,rt1,rt1,rt62,rt2,rt0,rt5,rt1,rt2,rt2,rt0,rt2,rt48,rt35,rt5,rt63,rt24,rt23] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt4,rt9,rt77,rt182,rt78,rt24,rt23],
quote90 11901 147349620500 2630521687 250671290 991188 0 0 [rt0,rt0,rt1,rt0,rt0,rt1,rt1,rt1,rt0,rt8,rt0,rt3,rt11,rt8,rt11,rt1,rt0,rt0,rt8,(119143539,2258630),(56927904,4872468),rt2,rt3,(140991540,1888142),(150850392,1753851)] [rt317,rt317,rt317,rt317,rt317,rt317,rt317,rt317,rt18,rt11,rt3,rt379,rt379,rt379,rt11,rt379,rt379,rt379,rt11,rt379,(115488363,2328830),(144264996,1838833),(149721028,1766752),(140991540,1888142),(150850392,1753851)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt1,rt1,rt2,rt1,rt25,rt28,rt5,rt2,rt62,rt472,rt0,rt5,rt1,rt5,rt2,rt0,rt0,rt48,rt35,rt5,rt63,rt24,rt23] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt4,rt9,rt77,rt182,rt78,rt24,rt23],
quote90 11901 138970922247 2436573185 250671290 991188 0 0 [rt0,rt0,rt1,rt5,rt0,rt0,rt0,(250893064,990408),rt3,rt2,rt2,rt0,rt2,rt3,rt2,rt3,rt2,rt0,rt3,(107696886,2513196),(49721741,5596486),rt0,(222191400,1152064),(139819967,1905790),(150048879,1763006)] [rt207,rt207,rt207,rt207,rt207,rt207,rt207,rt207,rt3,rt207,rt207,rt54,rt54,rt54,rt3,rt54,rt54,rt54,rt207,rt54,(100869382,2691821),(140696999,1892579),(146859365,1799753),(139819967,1905790),(150048879,1763006)],
quote90 0 190125409090 0 250671290 991188 0 0 [rt5,rt1,rt5,rt2,rt5,rt5,rt1,rt1,rt1,rt2,rt1,rt0,rt0,rt2,rt2,rt5,rt0,rt1,rt0,(172644805,1511760),(68721854,4012607),rt1,(246757193,1013297),(142908992,1859259),(152162187,1738866)] [rt238,rt238,rt238,rt238,rt238,rt238,rt238,rt238,rt3,rt2,rt0,rt318,rt318,rt318,rt238,rt318,rt318,rt318,rt0,rt318,rt318,(150104551,1762371),(163096345,1613965),(142908992,1859259),(152162187,1738866)],
quote90 11901 138028098627 3464729083 295997272 831877 0 0 [rt2,rt3,rt3,rt8,rt0,rt2,rt0,(224053485,1141545),rt2,rt0,rt2,rt0,rt3,rt1,rt0,rt0,rt8,rt11,rt2,(97108121,2800886),(55627813,4987196),rt0,(218186323,1174687),rt621,rt622] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt2,rt2,rt380,rt380,rt380,rt2,rt380,rt380,rt380,rt2,rt380,(112850897,2390271),(143621280,1848529),(144212174,1839629),rt621,rt622],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt1,rt2,rt5,rt0,rt5,rt1,rt28,rt5,rt2,rt62,rt1,rt0,rt0,rt1,rt25,rt0,rt2,rt2,rt48,rt35,rt5,rt1,rt24,rt23] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt4,rt9,rt77,rt182,rt78,rt24,rt23],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt0,rt2,rt0,rt25,rt5,rt5,rt28,rt0,rt2,rt62,rt3,rt0,rt0,rt0,rt5,rt2,rt2,rt0,rt48,rt35,rt5,rt63,rt24,rt23] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt4,rt9,rt77,rt182,rt78,rt24,rt23]]
private theorem success : checkAll pk2_29_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨34587879452638472,53167763175962792,51181190281763328,63852430850977992,46853844985767672,58998657180209584,60277482164443720,66513651204776008⟩,⟨34587875417431768,47592249561271400,46655737838613480,56652432674202328,43664689911947376,53336092843637344,54026691604887544,60690415228326744⟩,⟨30431022476161932,40466532012778248,41376047889225136,49464121320145616,39739580801224688,47684756625063936,45983145849562288,52718730930222896⟩,⟨23409197359580308,38132688991634080,41376044295201040,47583170416605128,37066791313884912,45837037723170248,45983142255538192,51152312201161456⟩,⟨21841168852407192,37081007561838384,39379724512943392,46022157114869768,35524702201581116,44629903771203544,44585057762860768,49868076353889488⟩,⟨15536616380097304,37061876894799968,37187404643905776,44904513009270256,30210946230702784,41139871481926288,42649293898239992,48660895220825072⟩,⟨12985664708838770,26676556109935012,31001464461898824,42663759155645640,25030531089324824,39005150210155976,37191005450533000,45606554979312424⟩,⟨12985663504102498,23389464428944864,28558534116250716,39863719830965496,24984635759314364,35649937421630408,37191004245796728,43586037221046360⟩,⟨11305926984,14267714855943576,25443959590708628,36568868347448920,19460233472307716,28623688186614984,32960158884872580,40954595990627304⟩,⟨9643182248,12517074720804168,25443957927963892,35203847205349548,19460231809562980,27499336252176104,32960157222127844,39973681799569104⟩,⟨7689303836,12517072766925756,25443955974085480,35203845251471136,19460229855684568,27499334298297692,32960155268249432,39973679845690688⟩,⟨6628135872,10722667271553250,13117121533459398,33804699223964668,15369694594920954,26346874208643232,28486809500244480,38968243443001424⟩,⟨6521755744,10722667165173122,13117121427079270,23839782070496652,14637804585360582,25602864248115960,27754919490684108,38719979153439488⟩]
private theorem credit : claim92 pk2_29_24_8_0 mn introIndices startCap (flat92 68536483760923024) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_24_8_0 lg 68536483760923024 ≤ 110793237430055970 := by decide +kernel
theorem cert : Cert pk2_29_24_8_0 vx1 110793237430055970 := approve _ lg mn tickets _ success 68536483760923024 qs92 credit amount
theorem total : totalFee pk2_29_24_8_0 110793237430055970 ≤ 114237166391288349 := by decide +kernel
end pk2_29_24_8_0_v
namespace pk2_29_25_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,7598055217,203033982,216225548],
![0,114305994534,5700130822,0],
vx0,
![0,0,0,1153204226],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,596911328847,136877466624,0],
![10196719381398,0,0,1584012926],
![35451322326085,109419525315,41575381115,0],
![0,605951569734,0,0],
vx15] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx19
  | some i => match i.val with
    | 1 => ![720380400233,55813541633,13372966662,223247297]
    | 3 => ![1376691435533,71005463537,21836147567,149227651]
    | 4 => ![1036696670572,70233826244,17599102226,171437825]
    | 5 => vx19
    | 7 => vx19
    | 9 => ![2580960868200,136565353185,29628438626,447212003]
    | 10 => vx19
    | 12 => ![3463500802487,155956857516,37259330055,325172982]
    | 13 => vx19
    | 15 => ![3128835684947,147833203335,33088701638,363634866]
    | 16 => ![4358865054960,180742109751,48417439915,252969714]
    | 17 => ![3510113396400,138028960788,30361599526,433820883]
    | 18 => vx19
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt1,rt0,rt0,rt1,rt1,rt25,rt165,rt0,rt0,rt142,rt0,rt1,rt1,rt0,rt1,rt1,(185516462,1405120),rt2,rt493,rt202,rt1,rt575,rt195,rt196] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt75,rt75,rt75,rt13,rt75,rt75,rt75,rt13,rt75,rt494,(115446272,2329638),rt434,rt195,rt196],
quote90 11901 71004672770 6385616107 202924386 1260898 176780360 1477497 [rt1,rt0,rt0,rt1,rt1,rt0,rt2,rt495,rt0,rt11,rt0,rt2,rt1,rt8,rt2,rt0,rt0,rt1,rt3,rt496,rt497,rt3,rt3,rt450,rt451] [rt65,rt65,rt65,rt65,rt65,rt65,rt65,rt65,rt11,rt2,rt2,rt66,rt66,rt66,rt18,rt66,rt66,rt66,rt18,rt66,rt66,(120403433,2234432),(149824922,1765565),rt450,rt451],
quote90 11901 70233040058 6415304075 170456489 1529890 174248471 1498474 [rt0,rt0,rt0,rt2,rt0,rt1,rt25,(209384940,1224404),rt1,rt1,rt1,rt2,rt1,rt2,rt2,rt3,rt0,rt3,rt25,rt498,rt499,rt1,(222287429,1151521),rt452,rt453] [rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt67,rt67,rt67,rt33,rt67,rt67,rt67,rt33,rt67,rt67,(118446548,2272016),(146922836,1798797),rt452,rt453],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt0,rt0,rt1,rt0,rt1,rt0,rt2,rt28,rt2,rt3,rt0,rt8,rt0,rt3,rt0,rt0,rt0,rt102,rt2,rt93,rt35,rt0,rt3,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt18,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt139,rt34,rt22,rt20],
quote90 11901 134544546632 3604922226 202924386 1260898 0 0 [rt0,rt0,rt0,rt1,rt1,rt5,rt2,rt28,rt0,rt0,rt62,rt0,rt108,rt0,rt3,rt0,rt2,rt102,rt3,rt93,rt35,rt1,rt1,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt139,rt34,rt22,rt20],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt0,rt1,rt1,rt2,rt2,rt1,rt0,rt1,rt5,rt2,rt0,rt1,rt0,rt1,rt1,rt0,rt610,rt2,rt1,rt500,rt501,rt1,rt1,rt197,rt198] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt68,rt68,rt68,rt19,rt68,rt68,rt68,rt19,rt68,rt68,(115468534,2329211),rt439,rt197,rt198],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt0,rt2,rt2,rt1,rt1,rt0,rt28,rt5,rt2,rt2,rt1,rt108,rt1,rt5,rt1,rt1,rt102,rt1,rt93,rt35,rt5,rt1,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt139,rt34,rt22,rt20],
quote90 11901 155956055317 2253091265 202924386 1260898 0 0 [rt0,rt1,rt2,rt0,rt2,rt0,rt2,rt1,rt1,rt2,rt2,rt54,rt11,rt2,rt54,rt1,rt2,rt2,rt8,rt601,rt602,rt0,rt0,rt454,rt455] [rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt3,rt11,rt3,rt84,rt84,rt84,rt3,rt84,rt84,rt84,rt3,rt84,rt84,(121796041,2207686),(151791254,1743103),rt454,rt455],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt25,rt0,rt25,rt2,rt5,rt5,rt28,rt5,rt0,rt0,rt5,rt3,rt5,rt2,rt5,rt0,rt102,rt0,rt93,rt35,rt5,rt1,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt139,rt34,rt22,rt20],
quote90 11901 147832400691 2013319391 170456489 1529890 0 0 [rt8,rt1,rt1,rt0,rt1,rt1,rt0,rt502,rt3,rt8,rt0,rt1,rt2,rt11,rt2,rt11,rt0,rt2,rt1,rt503,rt504,rt0,(225331223,1134327),rt604,rt605] [rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt69,rt69,rt69,rt36,rt69,rt69,rt69,rt2,rt69,rt69,(119145274,2258596),(148934659,1775734),rt604,rt605],
quote90 0 180741298782 0 327800896 720094 0 0 [rt5,rt1,rt5,rt3,rt5,rt5,rt3,rt1,rt0,rt0,rt0,rt0,rt0,rt1,rt3,rt1,rt2,rt0,rt2,rt505,rt506,rt5,(241215926,1044599),rt456,rt457] [rt61,rt61,rt61,rt61,rt61,rt61,rt61,rt61,rt0,rt0,rt0,rt70,rt70,rt70,rt2,rt70,rt70,rt70,rt2,rt70,rt70,(129786240,2056931),(159433795,1655802),rt456,rt457],
quote90 11901 138028098627 3464729083 250671290 991188 0 0 [rt2,rt8,rt3,rt2,rt0,rt2,rt1,rt0,rt1,rt0,rt3,rt0,rt18,rt1,rt11,rt3,rt2,rt8,rt3,(99355463,2735720),(64273664,4300056),rt5,rt0,(146343231,1807528),(154248277,1715037)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,(169783949,1537572),(169783949,1537572),rt381,rt381,rt381,rt2,rt381,rt381,rt381,rt2,rt381,(96777319,2810479),(115946107,2320039),(147066781,1797071),(146343231,1807528),(154248277,1715037)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt2,rt1,rt1,rt0,rt5,rt2,rt28,rt25,rt0,rt2,rt1,rt2,rt5,rt5,rt5,rt3,rt102,rt0,rt93,rt35,rt603,rt79,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt139,rt34,rt22,rt20],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt3,rt2,rt0,rt0,rt5,rt5,rt5,rt28,rt3,rt0,rt62,rt1,rt108,rt0,rt0,rt5,rt1,rt0,rt0,rt93,rt35,rt5,rt79,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt139,rt34,rt22,rt20]]
private theorem success : checkAll pk2_29_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨31581915001193404,50161798724517728,48175225830318264,60846466399532936,43847880534322608,55992692728764520,57271517712998656,63507686753330944⟩,⟨31581912660746508,44586286804586144,43649775081928224,53646469917517072,40658727155262088,50330130086952088,51020728848202288,57684452471641480⟩,⟨27425059371386012,37460568908002328,38370084784449248,46458158215369720,36733617696448776,44678793520288040,42977182744786392,49712767825446976⟩,⟨20403231189068644,35126722821122412,38370078124689408,44577204246093496,34060825143373252,42831071552658608,42977176085026552,48146346030649792⟩,⟨18835199720158680,34075038429589872,36373755380694904,43016187982621288,32518733069332604,41623934638955056,41579088630612288,46862107221640992⟩,⟨12530646917719064,33605015655961760,34181435181527800,41898543546892288,27204976768324764,38272637950766848,39643324435861928,45654925758447104⟩,⟨10367806916242690,23224039571731928,27995493736810256,39528962208711368,22656986846703928,35999179485067488,34185034725444428,42600584254223936⟩,⟨9015913730094600,20137343351844764,26024182911047564,36759852727541168,21758973777930332,32795807558336372,34185033059206196,40580066034455888⟩,⟨15490772080,13865988311004682,22622527840113604,33435349617658520,14036206861852442,28205768269891740,29954186866651108,37948623972405904⟩,⟨14702879688,12164641164801542,22622527052221212,32108622231294360,14036206073960050,26467170990215384,29954186078758716,36967710656200040⟩,⟨14571860934,12164641033782788,22622526921202456,32108622100275608,14036205942941296,26467170859196632,29954185947739960,36967710525181288⟩,⟨9513423084,10420755958076420,11708165746335748,30748722278404196,14009838981721986,24685104396680224,25717995214634648,35962270125222132⟩,⟨9407222396,10420755851875732,11708165640135060,22128912084788396,13342704138935636,24005849602926972,25050860371848300,35714005835839636⟩]
private theorem credit : claim92 pk2_29_25_0_0 mn introIndices startCap (flat92 65530519117542744) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_25_0_0 lg 65530519117542744 ≤ 110117054987756332 := by decide +kernel
theorem cert : Cert pk2_29_25_0_0 vx1 110117054987756332 := approve _ lg mn tickets _ success 65530519117542744 qs92 credit amount
theorem total : totalFee pk2_29_25_0_0 110117054987756332 ≤ 113523044288927011 := by decide +kernel
end pk2_29_25_0_0_v
namespace pk2_29_25_16_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,160483226],
![0,0,0,1208946548],
![0,121904049751,5903164803,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,456228390465,98912735666,0],
![4829890343685,0,0,2652918258],
![9697368658303,167602645206,67201558632,0],
![28281985797256,483957664225,0,0],
vx49] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx20
  | some i => match i.val with
    | 1 => ![720380400232,55813541633,13372966663,223247297]
    | 3 => ![1376691435532,71005454967,21836147925,149227651]
    | 4 => ![1036696670571,70233826244,17599101643,171437825]
    | 5 => vx20
    | 7 => vx20
    | 9 => ![2580960873567,136565360824,29628438627,447036002]
    | 10 => vx20
    | 12 => ![3463500805239,155956847274,37259329742,325172968]
    | 13 => vx20
    | 15 => ![3128835684946,147833209733,33088702012,363634866]
    | 16 => ![4358865059751,180742133793,48417439563,252969714]
    | 17 => ![3515134977900,142407460652,29645748387,397727106]
    | 18 => vx20
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt3,rt0,rt0,rt1,rt0,(297991934,824866),rt5,rt165,rt0,rt1,rt142,rt0,rt0,rt0,rt1,rt5,rt0,rt0,rt1,rt493,rt202,(162835026,1616950),rt490,rt149,rt150] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt75,rt75,rt75,rt13,rt75,rt75,rt75,rt13,rt75,rt494,(89548713,3049173),rt363,rt149,rt150],
quote90 11901 71004672770 6385616107 202924386 1260898 176780360 1477497 [rt2,rt0,rt1,rt0,rt1,rt1,rt2,rt495,rt0,rt8,rt0,rt8,rt1,rt8,rt2,rt3,rt0,rt0,rt2,rt496,rt497,rt0,rt1,rt606,rt607] [rt65,rt65,rt65,rt65,rt65,rt65,rt65,rt65,rt3,rt8,rt2,rt66,rt66,rt66,rt18,rt66,rt66,rt66,rt18,rt66,rt66,(95345413,2851999),(141373877,1882383),rt606,rt607],
quote90 11901 70233040058 6415304075 202924386 1260898 174248471 1498474 [rt0,rt1,rt1,rt2,rt1,rt1,rt5,rt1,rt1,rt2,rt0,rt1,rt0,rt2,rt1,rt0,rt0,rt2,rt1,rt498,rt499,(169789168,1537512),rt1,rt608,rt609] [rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt67,rt67,rt67,rt33,rt67,rt67,rt67,rt33,rt67,rt67,(92443326,2948887),(138471791,1926098),rt608,rt609],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt1,rt0,rt2,rt2,rt1,rt3,rt0,rt28,rt8,rt18,rt2,rt3,rt108,rt11,rt0,rt1,rt1,rt102,rt1,rt93,rt35,rt85,rt1,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt8,rt8,rt4,rt12,rt12,rt12,rt8,rt12,rt12,rt12,rt8,rt12,rt12,rt72,rt32,rt16,rt17],
quote90 11901 134544546632 3604922226 202924386 1260898 0 0 [rt0,rt1,rt2,rt5,rt2,rt1,rt2,rt28,rt1,rt1,rt2,rt3,rt108,rt1,rt3,rt1,rt2,rt102,rt0,rt93,rt35,rt85,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt72,rt32,rt16,rt17],
quote90 11901 136564509477 3647907074 250671290 991188 0 0 [rt2,rt1,rt0,rt1,rt2,rt5,rt0,rt444,rt5,rt0,rt0,rt0,rt3,rt5,rt2,rt0,rt610,(185814315,1402652),rt5,rt500,rt501,(162925981,1615911),rt1,rt280,rt281] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt68,rt68,rt68,rt19,rt68,rt68,rt68,rt19,rt68,rt68,(89597397,3047487),rt570,rt280,rt281],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt8,rt1,rt1,rt0,rt1,rt5,rt0,rt28,rt5,rt0,rt0,rt1,rt2,rt1,rt1,rt2,rt0,rt2,rt1,rt93,rt35,rt85,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt72,rt32,rt16,rt17],
quote90 11901 155956055317 2253091265 327800896 720094 0 0 [rt0,rt1,rt1,rt3,rt0,rt1,rt3,rt1,rt0,rt3,rt0,rt3,rt8,rt2,rt18,rt2,rt2,rt0,rt8,rt601,rt602,(182328433,1431532),rt0,(137753402,1936919),(148903383,1776092)] [rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt8,rt3,rt3,rt84,rt84,rt84,rt11,rt84,rt84,rt84,rt11,rt84,rt84,(97311744,2794982),(143340209,1852763),(137753402,1936919),(148903383,1776092)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt5,rt1,rt5,rt0,rt1,rt5,rt28,rt5,rt0,rt0,rt5,rt3,rt5,rt2,rt1,rt1,rt2,rt0,rt93,rt35,rt85,rt0,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt72,rt32,rt16,rt17],
quote90 11901 147832400691 2013319391 250671290 991188 0 0 [rt1,rt2,rt1,rt2,rt0,rt0,rt2,rt502,rt2,rt3,rt2,rt2,rt2,rt3,rt0,rt8,rt3,rt1,rt0,rt503,rt504,(174970889,1492489),(212545158,1206553),rt611,rt612] [rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt69,rt69,rt69,rt2,rt69,rt69,rt69,rt2,rt69,rt69,(94418356,2880461),(140483614,1895793),rt611,rt612],
quote90 0 180741298782 0 250671290 991188 0 0 [rt0,rt2,rt5,rt0,rt5,rt5,rt0,rt5,rt3,rt0,rt2,rt1,rt1,rt0,rt0,rt5,rt1,rt0,rt0,rt505,rt506,(202012825,1268450),(228429860,1116824),rt613,rt614] [rt61,rt61,rt61,rt61,rt61,rt61,rt61,rt61,rt0,rt61,rt1,rt70,rt70,rt70,rt2,rt70,rt70,rt70,rt0,rt70,rt70,(104954285,2578608),(150982750,1752339),rt613,rt614],
quote90 11901 142406672863 3285764718 250671290 991188 0 0 [rt8,rt8,rt8,rt3,rt0,rt2,rt0,(205873194,1244241),rt0,rt1,rt8,rt1,rt54,rt0,rt8,rt0,rt3,rt18,rt8,(97394227,2792590),(64365614,4293581),(183463599,1422128),rt0,(137907116,1934604),(149008544,1774890)] [rt239,rt239,rt239,rt239,rt239,rt239,rt239,rt239,rt239,rt3,(170026843,1534797),rt382,rt382,rt382,rt2,rt382,rt382,rt382,rt3,rt382,(96915769,2806464),(92096962,2960887),(138125427,1931315),(137907116,1934604),(149008544,1774890)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt2,rt1,rt5,rt0,rt5,rt2,rt28,rt5,rt1,rt3,rt5,rt108,rt1,rt5,rt5,rt0,rt102,rt3,rt93,rt35,rt85,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt72,rt32,rt16,rt17],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt2,rt0,rt1,rt5,rt5,rt28,rt2,rt0,rt62,rt2,rt2,rt0,rt2,rt5,rt1,rt102,rt2,rt93,rt35,rt85,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt72,rt32,rt16,rt17]]
private theorem success : checkAll pk2_29_25_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨31581918214765656,50161801938089984,48175229043890520,60846469613105192,43847883747894864,55992695942336776,57271520926570912,63507689966903200⟩,⟨31581916670020360,44586290813860000,43649779091202072,53646473926790928,40658731164535968,50330134096225944,51020732857476144,57684456480915336⟩,⟨27425063448047192,37460572984663496,38370088861110392,46458162292030864,36733621773109952,44678797596949192,42977186821447544,49712771902108152⟩,⟨20403232880998840,35126724513052612,38370079816619576,44577205938023656,34060826835303448,42831073244588784,42977177776956728,48146347722579984⟩,⟨18835199111252508,34075037820683704,36373754771788704,43016187373715080,32518732460426428,41623934030048872,41579088021706088,46862106612734816⟩,⟨12530646217540300,33605014955782736,34181434481348996,41898542846713480,27204976068145972,38272637250588136,39643323735683136,45654925058268312⟩,⟨10367805329264800,23224037984754036,27995492149832144,39528960621733184,22656985259725816,35999177898089376,34185033138466316,42600582667245824⟩,⟨9015912831002316,20137342452752700,26024182011955276,36759851828448824,21758972878838080,32795806659244084,34185032160113908,40580065135363600⟩,⟨14276370144,13865987096602746,22622526625711668,33435348403256584,14009843744669046,28214482623348168,29954185652249172,37948622758003968⟩,⟨13274317496,12164639736239350,22622525623659020,32108620802732168,14009842742616398,26471581145383972,29954184650196524,36967709227637848⟩,⟨13151045646,12164639612967500,22622525500387168,32108620679460320,14009842619344548,26471581022112120,29954184526924672,36967709104366000⟩,⟨12654879224,10420759099532560,11708168887791888,30748725419860336,14009842123178126,24685107538136364,25717998356090788,35962273266678272⟩,⟨12552333948,10420758996987284,11708168785246612,22128915229899948,13342707284047188,24005852748038524,25050863516959852,35714008980951188⟩]
private theorem credit : claim92 pk2_29_25_16_0 mn introIndices startCap (flat92 65530522331978240) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_25_16_0 lg 65530522331978240 ≤ 108184041169330697 := by decide +kernel
theorem cert : Cert pk2_29_25_16_0 vx1 108184041169330697 := approve _ lg mn tickets _ success 65530522331978240 qs92 credit amount
theorem total : totalFee pk2_29_25_16_0 108184041169330697 ≤ 111590030470501376 := by decide +kernel
end pk2_29_25_16_0_v
namespace pk2_29_25_1_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,121904049751,5903164803,1369429773],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,127963902655,136877466624,0],
![10196719381398,468947426192,0,1584012926],
![5555790863121,109419525315,41575381115,0],
![29895531462965,605951569734,0,0],
vx15] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx21
  | some i => match i.val with
    | 1 => ![720380400232,55813541633,13372966663,223247297]
    | 3 => ![1376691435532,71005463537,21836147568,149227651]
    | 4 => ![1036696670571,70233826244,17599102227,171437825]
    | 5 => vx21
    | 7 => vx21
    | 9 => ![2580960868200,136565353185,29628438657,447212004]
    | 10 => vx21
    | 12 => ![3463500802486,155956857516,37259330056,325172962]
    | 13 => vx21
    | 15 => ![3128835576832,147833203335,33088701639,363634866]
    | 16 => ![4358865054960,180742109751,48417439916,252969714]
    | 17 => ![2986897665780,139944263038,27793732496,416296504]
    | 18 => vx21
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt2,rt0,rt1,rt1,rt5,rt0,rt0,rt0,rt142,rt2,rt2,rt0,rt0,rt5,rt2,rt0,rt0,rt493,rt202,rt1,rt1,rt195,rt196] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt75,rt75,rt75,rt13,rt75,rt75,rt75,rt13,rt75,rt494,(115446272,2329638),rt434,rt195,rt196],
quote90 11901 71004672770 6385616107 202924386 1260898 176780360 1477497 [rt0,rt1,rt2,rt2,rt0,rt0,rt0,rt495,rt0,rt18,rt2,rt2,rt1,rt11,rt2,rt3,rt2,rt3,rt8,rt496,rt497,rt1,rt3,rt450,rt451] [rt65,rt65,rt65,rt65,rt65,rt65,rt65,rt65,rt3,rt8,rt8,rt66,rt66,rt66,rt8,rt66,rt66,rt66,rt2,rt66,rt66,(120403433,2234432),(149824922,1765565),rt450,rt451],
quote90 11901 70233040058 6415304075 231567070 1099103 174248471 1498474 [rt0,rt2,rt0,rt1,rt5,rt1,rt1,rt1,rt3,rt3,rt1,rt1,rt0,rt0,rt0,rt0,(243612158,1031063),rt2,rt1,rt498,rt499,rt1,rt0,rt452,rt453] [rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt67,rt67,rt67,rt33,rt67,rt67,rt67,rt33,rt67,rt67,(118446548,2272016),(146922836,1798797),rt452,rt453],
quote90 11901 134544546632 3767153075 202924386 1260898 0 0 [rt0,rt0,rt0,rt2,rt0,rt2,rt0,rt28,rt2,rt8,rt62,rt8,rt2,rt3,rt2,rt2,rt0,rt2,rt0,rt93,rt35,rt2,rt0,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt8,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt139,rt34,rt22,rt20],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt2,rt0,rt1,rt0,rt1,rt222,rt1,rt28,rt2,rt3,rt0,rt0,rt108,rt0,rt0,rt0,rt0,rt102,rt1,rt93,rt35,rt603,rt79,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt139,rt34,rt22,rt20],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt3,rt2,rt0,rt1,rt1,rt5,rt2,rt1,rt5,rt3,rt2,rt2,rt0,rt5,rt1,rt0,rt610,(185814315,1402652),rt25,rt500,rt501,(280796456,885304),rt488,rt197,rt198] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt68,rt68,rt68,rt19,rt68,rt68,rt68,rt19,rt68,rt68,(115468534,2329211),rt439,rt197,rt198],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt0,rt0,rt3,rt0,rt5,rt2,rt28,rt5,rt0,rt3,rt0,rt0,rt25,rt5,rt0,rt3,rt0,rt2,rt93,rt35,rt5,rt1,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt139,rt34,rt22,rt20],
quote90 11901 155956055317 2253091265 202924386 1260898 0 0 [rt2,rt1,rt0,rt1,rt1,rt1,rt2,rt1,rt3,rt3,rt0,rt2,rt54,rt8,rt8,rt1,rt1,rt0,rt3,rt601,rt602,rt1,rt0,rt454,rt455] [rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt3,rt3,rt2,rt84,rt84,rt84,rt3,rt84,rt84,rt84,rt11,rt84,rt84,(121796041,2207686),(151791254,1743103),rt454,rt455],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt3,rt25,rt2,rt25,rt0,rt1,rt5,rt28,rt1,rt1,rt0,rt5,rt0,rt25,rt3,rt25,rt0,rt3,rt0,rt93,rt35,rt5,rt1,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt139,rt34,rt22,rt20],
quote90 11901 147832400691 2013319391 250671290 991188 0 0 [rt3,rt3,rt1,rt2,rt0,rt0,rt0,rt502,rt11,rt18,rt0,rt0,rt1,rt3,rt1,rt8,rt2,rt2,rt0,rt503,rt504,rt2,(225331223,1134327),rt22,rt20] [rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt69,rt69,rt69,rt36,rt69,rt69,rt69,rt36,rt69,rt69,(119145274,2258596),(148934659,1775734),rt22,rt20],
quote90 0 180741298782 0 250671290 991188 0 0 [rt1,rt0,rt5,rt0,rt1,rt25,rt0,rt25,rt0,rt2,rt2,rt1,rt0,rt0,rt0,rt5,rt1,rt0,rt0,rt505,rt506,rt5,(241215926,1044599),rt456,rt457] [rt61,rt61,rt61,rt61,rt61,rt61,rt61,rt61,rt2,rt0,rt2,rt70,rt70,rt70,rt1,rt70,rt70,rt70,rt1,rt70,rt70,(129786240,2056931),(159433795,1655802),rt456,rt457],
quote90 11901 139943402516 3386445348 202924386 1260898 0 0 [rt8,rt8,rt8,rt2,rt0,rt2,rt1,(193011968,1343021),rt2,rt0,rt8,rt1,rt11,rt0,rt2,rt2,rt8,rt3,rt0,(92320209,2953153),(54693064,5075966),rt0,rt1,(144785624,1830991),rt20] [rt319,rt319,rt319,rt319,rt319,rt319,rt319,rt319,rt509,rt509,rt509,rt383,rt383,rt383,rt509,rt383,rt383,rt383,rt509,rt383,(82351740,3326909),(116571075,2308036),(145307968,1823122),(144785624,1830991),rt20],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt2,rt1,rt5,rt2,rt5,rt1,rt28,rt5,rt0,rt62,rt5,rt0,rt5,rt1,rt5,rt0,rt2,rt0,rt93,rt35,rt603,rt79,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt139,rt34,rt22,rt20],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt1,rt2,rt0,rt1,rt5,rt1,rt28,rt0,rt2,rt62,rt2,rt0,rt0,rt0,rt0,rt1,rt0,rt1,rt93,rt35,rt5,rt79,rt22,rt20] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt12,rt4,rt12,rt12,rt139,rt34,rt22,rt20]]
private theorem success : checkAll pk2_29_25_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨27942145614461312,46522029337785632,44535456443586168,57206697012800840,40208111147590512,52352923342032440,53631748326266568,59867917366598848⟩,⟨27942143273503248,40946517417342880,40010005694684960,50006700530273808,37018957768018856,46690360699708824,47380959460959032,54044683084398216⟩,⟨23785289984029028,33820799520645336,34730315397092232,42818388828012696,33093848309091784,41039024132931120,39337413357429360,46072998438089992⟩,⟨16763461799740906,31486953431794672,34730308735361640,40937434856765720,30421055754045520,39191302163330920,39337406695698768,44506576641322048⟩,⟨15195430328954290,30435269038385484,32733985989490496,39376418591416872,28878963678128208,37984165247750712,37939319239407848,43222337830436592⟩,⟨14196523942969534,29965241159749320,28419400076729880,38258769050679624,23565202272112112,34632863454554192,36003549939649256,42015151262234480⟩,⟨6728032420001338,19584265075490596,24355719240568940,35889187712470132,19017212350462656,32359404988826216,30545260229203116,38960809757982664⟩,⟨5376139264388187,16497568886138336,22384408445341164,33120078261834820,18119199312223956,29156033092630008,30545258593499792,36940291568749520⟩,⟨17791197372,13379555770553254,18982749940492712,29795571718037668,15439341471311512,25064480955279212,26314408967030220,34308846072785056⟩,⟨17134739924,11737894012334348,18982749284035264,28468844463108448,15439340814854064,23883481589132476,26314408310572772,33327932888014132⟩,⟨17003688880,11737893881283304,18982749152984220,28468844332057404,15439340683803020,23883481458081432,26314408179521728,33327932756963088⟩,⟨11804733238,10055186053022170,10838542470165544,27108944369668200,12363259363100440,22672952581694272,23201790028532752,32322492216486136⟩,⟨7728520344,10055181976809276,10002129205305262,20057303453594192,11774529212679584,22072102480306512,21776650689464504,32074223957091432⟩]
private theorem credit : claim92 pk2_29_25_1_0 mn introIndices startCap (flat92 61890749731673896) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_25_1_0 lg 61890749731673896 ≤ 106477285601491301 := by decide +kernel
theorem cert : Cert pk2_29_25_1_0 vx1 106477285601491301 := approve _ lg mn tickets _ success 61890749731673896 qs92 credit amount
theorem total : totalFee pk2_29_25_1_0 106477285601491301 ≤ 109883274902661980 := by decide +kernel
end pk2_29_25_1_0_v
namespace pk2_29_25_24_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,62224755,116665343],
![0,85102336680,0,68022826],
vx0,
![0,0,3118549561,1368258625],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,567126275847,17220785049,0],
![6947688430395,0,122058126035,1408149893],
![35861556368848,117471901005,29557773702,0],
![0,664485960115,0,0],
vx39] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2458473872530,134545347450,24734594076,470704196]
  | some i => match i.val with
    | 1 => ![720380400233,55813571758,13372966712,223247959]
    | 3 => ![928436571572,67773429576,29421296910,187844888]
    | 4 => ![813267120572,62718006243,21124982316,205298977]
    | 5 => vx40
    | 7 => vx40
    | 9 => ![2511395501931,135418103406,30611507389,460478002]
    | 10 => vx40
    | 12 => ![3082232414256,146701961075,41011423056,368990866]
    | 13 => ![2458473872530,134545347450,24734594076,470704196]
    | 15 => ![2797981221256,140675641282,35978976820,415339536]
    | 16 => ![3789633806027,191756883897,60449060406,296077922]
    | 17 => ![3022393195967,138028901715,30345930566,435922616]
    | 18 => vx40
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt2,rt1,rt0,rt5,rt5,rt165,rt3,rt0,rt142,rt3,rt0,rt1,rt2,rt5,(196662662,1312776),rt0,rt1,rt507,rt202,rt615,rt1,rt149,rt150] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt76,rt76,rt76,rt13,rt76,rt76,rt76,rt13,rt76,rt374,rt8,rt363,rt149,rt150],
quote90 11901 67772594972 6509967784 226779767 1126145 159470348 1655385 [rt0,rt1,rt2,rt3,rt1,rt2,rt0,rt5,rt1,rt3,(196533497,1313846),rt2,rt3,rt8,rt18,rt0,rt0,rt0,rt18,(123710655,2170915),(50993914,5454588),rt0,(221752342,1154544),rt458,rt459] [rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt8,rt8,rt18,rt129,rt129,rt129,rt11,rt129,rt129,rt129,rt11,rt129,(103450210,2616985),(118490443,2271173),(146569185,1804124),rt458,rt459],
quote90 11901 62717195042 6704470359 198648513 1296323 139688597 1907769 [rt1,rt2,rt1,rt1,rt5,rt5,rt1,(233870222,1086093),rt0,rt2,rt0,rt1,rt2,rt0,rt2,rt2,rt0,rt0,rt5,(100981025,2688584),(48885048,5695842),(211436457,1212816),(213155125,1203107),rt616,rt617] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt178,rt178,rt178,rt3,rt178,rt178,rt178,rt3,rt178,(99172002,2741040),(117088298,2298102),(140886778,1889720),rt616,rt617],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt5,rt2,rt0,rt0,rt1,rt3,rt0,rt28,rt3,rt11,rt2,rt8,rt108,rt11,rt0,rt2,rt0,rt102,rt0,rt48,rt35,rt1,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt4,rt8,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt18,rt9,rt77,rt135,rt32,rt16,rt17],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt5,rt0,rt1,rt5,rt0,rt1,rt2,rt28,rt2,rt1,rt0,rt1,rt108,rt0,rt0,rt0,rt0,rt102,rt2,rt48,rt35,rt1,rt1,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt4,rt9,rt77,rt135,rt32,rt16,rt17],
quote90 11901 135417289882 3693794933 280839447 885153 0 0 [rt2,rt3,rt2,rt0,rt0,rt5,rt0,(212579854,1206357),rt25,rt2,rt0,rt0,rt3,rt5,rt1,rt0,(228326193,1117410),rt0,rt5,(92581538,2944099),(45986146,6061255),(207955940,1232476),rt1,(134918996,1979615),(146964268,1798242)] [rt187,rt187,rt187,rt187,rt187,rt187,rt187,rt187,rt187,rt187,rt187,rt177,rt177,rt177,rt187,rt177,rt177,rt177,rt187,rt177,(93291064,2919517),(114838632,2342863),(138786906,1921351),(134918996,1979615),(146964268,1798242)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt1,rt2,rt0,rt2,rt5,rt3,rt28,rt1,rt3,rt2,rt2,rt108,rt1,rt236,rt0,rt2,rt2,rt2,rt48,rt35,rt179,rt1,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt4,rt9,rt77,rt135,rt32,rt16,rt17],
quote90 11901 146701153461 2658959849 250671290 991188 0 0 [rt2,rt0,rt3,rt1,rt0,rt2,rt1,rt5,rt0,rt54,rt1,rt11,rt3,rt3,rt3,rt1,rt1,rt0,rt11,(121074456,2221545),(56438735,4915635),rt0,rt2,(136618370,1954017),(148126869,1784962)] [rt320,rt320,rt320,rt320,rt320,rt320,rt320,rt320,rt8,rt8,rt8,rt384,rt384,rt384,rt8,rt384,rt384,rt384,rt8,rt384,(114495997,2351035),(118003690,2280521),(145910136,1814052),(136618370,1954017),(148126869,1784962)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt5,rt1,rt5,rt0,rt222,rt5,rt28,rt5,rt1,rt62,rt5,rt2,rt5,rt2,rt5,rt0,rt102,rt0,rt48,rt35,rt179,rt1,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt4,rt9,rt77,rt135,rt32,rt16,rt17],
quote90 11901 140674795027 2355190533 202924386 1260898 0 0 [rt0,rt0,rt0,rt2,rt0,rt2,rt0,rt1,rt8,rt3,rt2,rt2,rt1,rt8,rt0,rt2,rt1,rt2,rt1,(107286933,2522973),(51233814,5428660),rt0,(215540261,1189634),(135772158,1966764),(147547946,1791575)] [rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt385,rt385,rt385,rt95,rt385,rt385,rt385,rt3,rt385,rt11,(116332244,2312623),(142463255,1865973),(135772158,1966764),(147547946,1791575)],
quote90 0 191756032809 0 250671290 991188 0 0 [rt1,rt3,rt0,rt0,rt1,rt5,rt2,rt25,rt1,rt0,rt1,rt3,rt2,rt0,rt1,rt5,rt3,rt0,rt1,(174328258,1497813),(69391958,3970885),(236057733,1073736),(240897861,1046395),(138724296,1922294),(149567605,1768504)] [rt240,rt240,rt240,rt240,rt240,rt240,rt240,rt240,rt240,rt0,rt0,rt321,rt321,rt321,rt0,rt321,rt321,rt321,rt2,rt321,rt321,(130382111,2047956),(159223586,1658203),(138724296,1922294),(149567605,1768504)],
quote90 11901 138028098627 3464729083 202924386 1260898 0 0 [rt11,rt8,rt18,rt8,rt0,rt0,rt1,(210735571,1216775),rt0,rt0,rt3,rt0,rt8,rt0,rt0,rt2,rt3,rt11,rt18,(91853930,2969307),(55343022,5012327),rt2,rt2,(136440230,1956700),rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,(146192954,1809791),rt386,rt386,rt386,(146192954,1809791),rt386,rt386,rt386,(146192954,1809791),rt386,(112273147,2404051),(115598167,2326721),(138605004,1924091),(136440230,1956700),rt17],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt0,rt25,rt1,rt1,rt0,rt28,rt5,rt1,rt2,rt5,rt2,rt25,rt1,rt5,rt0,rt2,rt2,rt48,rt35,rt179,rt1,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt4,rt9,rt77,rt135,rt32,rt16,rt17],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt1,rt3,rt1,rt1,rt5,rt5,rt28,rt0,rt2,rt62,rt2,rt0,rt3,rt0,rt1,rt0,rt0,rt0,rt48,rt35,rt0,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt4,rt9,rt77,rt135,rt32,rt16,rt17]]
private theorem success : checkAll pk2_29_25_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨31581901246412632,50161784969736960,48175212075537488,60846452644752160,43847866779541832,55992678973983744,57271503958217888,63507672998550168⟩,⟨31581896512783024,44586270656622656,43649758933964736,53646453769553584,40658711007298632,50330113938988600,51020712700238808,57684436323678008⟩,⟨27425043398299976,37460552934916312,38370068811363208,46458142242283680,36733601723362760,44678777547202152,42977166771700368,49712751852360960⟩,⟨20403219919583964,35126711551637720,38370066855204696,44577192976608776,34060813873888576,42831060283174016,42977164815541856,48146334761165104⟩,⟨18835192981936984,34075031691368172,36373748642473192,43016181244399560,32518726331110908,41623927900733448,41579081892390576,46862100483419304⟩,⟨17879182450165218,33861087226390864,32042009308742396,41898535218458816,27204968439891240,38193835807298944,39643316107428392,45654917430013736⟩,⟨10001317763580844,23724039776900680,27995486742950340,39568551110952760,22248085416777036,35999172491207740,34185027731584512,42600577260364192⟩,⟨10001315198978244,20429304421221288,25466033169528568,36789934024428832,22055908275246680,32697626876100800,34185025166981912,40580058142231736⟩,⟨8467167720,13865981287400322,22373089209294960,33517807737663784,14009837935466622,28214476814145744,29954179843046640,37948616948801584⟩,⟨5453661000,12164631915582854,22373086195788240,32150354597976844,14009834921959902,26471573324727476,29954176829539920,36967701406981376⟩,⟨4472717198,12164630934639052,22373085214844440,32150353617033040,14009833941016100,26471572343783672,29954175848596120,36967700426037576⟩,⟨2851957020,10420749296610356,11708159084869684,30748715616938132,14009832320255922,24685097735214160,25717988553168584,35962263463756068⟩,⟨2749601448,10420749194254784,11708158982514112,22128905427167448,13342697481314688,24005842945306024,25050853714227352,35713999178218688⟩]
private theorem credit : claim92 pk2_29_25_24_0 mn introIndices startCap (flat92 65530514720228432) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_25_24_0 lg 65530514720228432 ≤ 106916496182573756 := by decide +kernel
theorem cert : Cert pk2_29_25_24_0 vx1 106916496182573756 := approve _ lg mn tickets _ success 65530514720228432 qs92 credit amount
theorem total : totalFee pk2_29_25_24_0 106916496182573756 ≤ 110322485483744435 := by decide +kernel
end pk2_29_25_24_0_v
namespace pk2_29_25_25_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,7830016915,3180774316,184688168],
![0,0,0,47383271],
![0,77272319765,0,1320875354],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,164765615726,19910054448,1408149893],
![6947688430395,402360660121,119368856636,0],
![9175792397806,117434627188,29557773702,0],
![26685763971043,664523233931,0,0],
vx39] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2458473872530,134545348558,24734594076,470704197]
  | some i => match i.val with
    | 1 => ![720380400232,55813571758,13372966712,223247960]
    | 3 => ![928436571571,67773429576,29421296910,187844889]
    | 4 => ![720380400232,58640714085,22590801752,223247297]
    | 5 => ![2458473872530,134545348558,24734594076,470704197]
    | 7 => vx41
    | 9 => ![2458473872530,134545348558,31359373409,470704197]
    | 10 => vx41
    | 12 => ![3116523911626,147534343144,41006874304,365049890]
    | 13 => vx41
    | 15 => ![2745498722255,139592694033,36546073196,423760817]
    | 16 => ![3780880242255,191366837463,60302083316,296807586]
    | 17 => ![3047502158824,138028901715,28078253956,435922617]
    | 18 => vx41
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt3,rt2,rt1,rt5,rt5,rt165,rt0,rt2,rt142,rt2,rt2,rt0,rt0,rt1,rt2,rt2,rt0,rt507,rt202,rt615,rt490,rt149,rt150] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt76,rt76,rt76,rt13,rt76,rt76,rt76,rt13,rt76,rt374,rt8,rt363,rt149,rt150],
quote90 11901 67772594972 6509967784 226779767 1126145 159470348 1655385 [rt2,rt0,rt0,rt3,rt2,rt1,rt2,rt5,rt0,rt8,rt0,rt3,rt1,rt8,rt3,rt2,rt0,rt0,rt2,(123710655,2170915),(50993914,5454588),rt2,rt1,rt458,rt459] [rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt18,rt8,rt3,rt129,rt129,rt129,rt8,rt129,rt129,rt129,rt11,rt129,(103450210,2616985),(118490443,2271173),(146569185,1804124),rt458,rt459],
quote90 11901 58639902754 6861341004 175960032 1484294 123734175 2170463 [rt2,rt3,rt0,rt2,rt5,rt25,rt5,rt1,rt0,rt5,rt3,rt2,rt3,rt0,rt1,rt1,rt0,rt2,rt1,(104996968,2577590),rt202,rt615,(214674109,1194527),rt149,rt150] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt181,rt181,rt181,rt13,rt181,rt181,rt181,rt13,rt181,rt374,(115957438,2319821),(141890764,1874597),rt149,rt150],
quote90 11901 134544546632 3767153075 202924386 1260898 0 0 [rt1,rt2,rt1,rt3,rt0,rt3,rt1,rt28,rt2,rt8,rt62,rt18,rt108,rt8,rt0,rt1,rt2,rt2,rt0,rt48,rt35,rt1,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt8,rt11,rt8,rt9,rt9,rt9,rt8,rt9,rt9,rt9,rt4,rt9,rt77,rt135,rt32,rt16,rt17],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt2,rt0,rt0,rt1,rt1,rt222,rt2,rt28,rt0,rt2,rt2,rt2,rt108,rt2,rt2,rt2,rt0,rt102,rt0,rt48,rt35,rt179,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt4,rt9,rt77,rt135,rt32,rt16,rt17],
quote90 11901 134544546632 3728703959 287700604 861038 0 0 [rt1,rt1,rt2,rt0,rt0,rt5,rt0,rt1,rt5,rt2,rt62,rt0,rt0,rt1,rt0,rt1,rt1,rt3,rt5,rt618,rt35,rt179,rt1,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt99,rt99,rt99,rt4,rt99,rt99,rt99,rt4,rt99,rt77,rt135,(139299143,1913635),rt16,rt17],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt1,rt2,rt0,rt2,rt222,rt1,rt28,rt5,rt1,rt0,rt2,rt0,rt5,rt1,rt0,rt0,rt102,rt0,rt48,rt35,rt179,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt4,rt9,rt77,rt135,rt32,rt16,rt17],
quote90 11901 147533545745 2622455747 250671290 991188 0 0 [rt0,rt0,rt0,rt0,rt1,rt2,rt0,rt1,rt1,rt11,rt0,rt11,rt8,rt18,rt18,rt2,rt0,rt0,rt18,(121061995,2221784),(57066648,4860224),rt1,rt0,(136720456,1952479),(148196709,1784164)] [rt241,rt241,rt241,rt241,rt241,rt241,rt241,rt241,rt2,rt18,rt241,rt387,rt387,rt387,rt11,rt387,rt387,rt387,rt3,rt387,(115769829,2323424),(118234558,2276087),(145907020,1814099),(136720456,1952479),(148196709,1784164)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt25,rt0,rt25,rt2,rt5,rt5,rt28,rt1,rt2,rt0,rt1,rt108,rt5,rt0,rt25,rt2,rt102,rt1,rt48,rt35,rt1,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt4,rt9,rt77,rt135,rt32,rt16,rt17],
quote90 11901 139591887983 2406913789 202924386 1260898 0 0 [rt2,rt0,rt1,rt2,rt0,rt1,rt0,(253792116,980219),rt3,rt0,rt0,rt0,rt2,rt2,rt3,rt8,rt0,(197660083,1304512),rt0,(108840622,2485917),(50272807,5532525),rt0,(216127926,1186315),(135615918,1969117),(147441057,1792796)] [rt188,rt188,rt188,rt188,rt188,rt188,rt188,rt188,rt188,rt188,rt188,rt388,rt388,rt388,rt188,rt388,rt388,rt388,rt188,rt388,(101987316,2659405),(116031893,2318391),(142851677,1860122),(135615918,1969117),(147441057,1792796)],
quote90 0 191365992621 0 250671290 991188 0 0 [rt5,rt1,rt1,rt1,rt1,rt25,rt2,rt5,rt3,rt2,rt1,rt0,rt2,rt2,rt0,rt5,rt0,rt3,rt2,(173925581,1501149),(69231671,3980865),(235865288,1074823),(240745553,1047256),(138698236,1922687),(149549777,1768708)] [rt225,rt225,rt225,rt225,rt225,rt225,rt225,rt225,rt225,rt2,rt225,rt322,rt322,rt322,rt0,rt322,rt322,rt322,rt2,rt322,rt322,(130283259,2049445),(159122917,1659353),(138698236,1922687),(149549777,1768708)],
quote90 11901 138028098627 3464729083 250671290 991188 0 0 [rt3,rt3,rt3,rt3,rt2,rt0,rt3,(194987814,1326651),rt0,rt0,rt2,rt2,rt11,rt0,rt8,rt2,rt3,rt8,rt11,(85641117,3192714),(55802792,4971754),rt1,rt0,(136514979,1955574),rt2] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,(147407475,1793179),rt2,rt2,rt389,rt389,rt389,(147407475,1793179),rt389,rt389,rt389,(147407475,1793179),rt389,(113205874,2381805),(115598167,2326721),(137051801,1947488),(136514979,1955574),rt2],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt1,rt2,rt1,rt0,rt1,rt0,rt28,rt5,rt0,rt2,rt5,rt0,rt25,rt1,rt5,rt2,rt102,rt2,rt48,rt35,rt179,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt4,rt9,rt77,rt135,rt32,rt16,rt17],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt0,rt2,rt5,rt5,rt25,rt28,rt0,rt1,rt62,rt1,rt0,rt1,rt1,rt1,rt0,rt3,rt2,rt48,rt35,rt179,rt45,rt16,rt17] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt4,rt9,rt77,rt135,rt32,rt16,rt17]]
private theorem success : checkAll pk2_29_25_25_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨27942116659366108,46522000382690432,44535427488490976,57206668057705640,40208082192495320,52352894386937232,53631719371171368,59867888411503656⟩,⟨27942111922700228,40946486066539864,40009974343881944,50006669179470800,37018926417215840,46690329348905808,47380928110156016,54044651733595208⟩,⟨23785258912426736,33820768449043044,34730284325489948,42818357756410424,33093817237489504,41038993061328736,39337382285827088,46072967366487704⟩,⟨16763435358950398,31486926991004156,34730282294571132,40937408415975224,30421029313255008,39191275722540336,39337380254908272,44506550200531536⟩,⟨15195408349149312,30435247058580488,32733964009685508,39376396611611888,28878941698323220,37984143267945656,37939297259602872,43222315850631600⟩,⟨8890855989043097,30416116503745856,30541644252851864,38258752618216344,23565185839648844,34494111090872416,36003533507185972,42015134829771168⟩,⟨6182561217384374,19931613853741284,24355704114925936,36017998808672776,18496975195166696,32359389863183176,30545245103560104,38960794632339616⟩,⟨6182559568123222,16630557608804696,21786105603879800,33217959039467760,18496973545905544,29031116160761892,30545243454298952,36940276429548648⟩,⟨6940547364,13379544919903246,18665396016621480,29900478373228152,12363254498914566,26081458536716972,26314398116380240,34308835222135040⟩,⟨5503992412,11737882381586836,18665394580066528,28521939224206124,12363253062359614,24398241880799764,26314396679825288,33327921257266620⟩,⟨5286967958,11737882164562382,18665394363042072,28521939007181672,12363252845335160,24398241663775312,26314396462800832,33327921040242168⟩,⟨3606360486,10055177854649418,10838534271792792,27108936171295448,12363251164727688,22672944383321520,23201781830160000,32322484018113384⟩,⟨2348302952,10055176596591884,10002123825087870,20057298073376800,11774523832462192,22072097100089120,21776645309247112,32074218576874040⟩]
private theorem credit : claim92 pk2_29_25_25_0 mn introIndices startCap (flat92 61890730138456048) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_25_25_0 lg 61890730138456048 ≤ 103276711600441084 := by decide +kernel
theorem cert : Cert pk2_29_25_25_0 vx1 103276711600441084 := approve _ lg mn tickets _ success 61890730138456048 qs92 credit amount
theorem total : totalFee pk2_29_25_25_0 103276711600441084 ≤ 106682700901611763 := by decide +kernel
end pk2_29_25_25_0_v
namespace pk2_29_25_8_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,7598055217,0,1552946793],
![0,0,3180774316,0],
vx0,
![0,77504281463,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,725146932617,16426852835,0],
![12803193881134,0,158678547811,790750108],
![3157924953995,22815288723,0,0],
![28290402912425,601121915627,0,0],
vx44] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx22
  | some i => match i.val with
    | 1 => ![720380400232,55813541633,13372966712,223247325]
    | 3 => ![941537924571,67401771187,29217548732,208768505]
    | 4 => ![735074879571,56923349237,22358912484,222285185]
    | 5 => vx22
    | 7 => vx22
    | 9 => ![2458473898898,134545347450,31359373696,470705022]
    | 10 => vx22
    | 12 => ![3100465699255,147144529490,40014896096,413553322]
    | 13 => vx22
    | 15 => ![2669710417255,138935909670,36096674102,441754682]
    | 16 => ![4042140712126,177794483926,55187689711,351900442]
    | 17 => ![3037946178255,138028894894,31401005674,429887234]
    | 18 => vx22
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt1,rt0,rt2,rt0,rt1,rt5,rt165,rt0,rt1,rt142,rt0,rt0,rt0,rt5,rt25,rt0,rt2,rt0,rt507,rt202,rt1,(211618027,1211790),rt460,rt461] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt76,rt76,rt76,rt13,rt76,rt76,rt76,rt13,rt76,rt374,(139440583,1911505),(139870800,1905024),rt460,rt461],
quote90 11901 67400978613 6524265434 229979921 1108068 161720680 1629679 [rt2,rt3,rt0,rt0,rt0,rt0,rt2,rt5,rt0,rt11,rt0,rt2,rt0,rt3,rt8,rt1,rt8,rt0,rt8,(123152440,2181636),(51233814,5428660),rt3,rt0,rt619,rt620] [rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt3,rt3,rt3,rt180,rt180,rt180,rt3,rt180,rt180,rt180,rt11,rt180,rt11,(141445673,1881301),(150723253,1755303),rt619,rt620],
quote90 11901 56922551612 6927414752 179549292 1454557 126258124 2121989 [rt1,rt0,rt1,rt0,rt5,rt5,rt5,rt1,rt2,rt1,(182887656,1426899),rt0,rt0,rt2,rt1,rt1,rt1,rt3,rt25,(104361656,2592742),(47453271,5870644),rt5,rt1,(139451161,1911345),(149796566,1765889)] [rt189,rt189,rt189,rt189,rt189,rt189,rt189,rt189,rt189,rt189,rt189,rt390,rt390,rt390,rt189,rt390,rt390,rt390,rt189,rt390,(96267388,2825265),(139573808,1909498),(146025557,1812313),(139451161,1911345),(149796566,1765889)],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt2,rt0,rt1,rt0,rt1,rt2,rt3,rt28,rt8,rt3,rt62,rt2,rt108,rt2,rt1,rt3,rt0,rt3,rt0,rt48,rt35,rt3,rt63,rt24,rt23] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt18,rt9,rt9,rt9,rt11,rt9,rt9,rt9,rt4,rt9,rt77,rt182,rt78,rt24,rt23],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt1,rt0,rt2,rt1,rt1,rt222,rt2,rt28,rt0,rt2,rt2,rt1,rt108,rt2,rt236,rt0,rt0,rt102,rt1,rt48,rt35,rt5,rt63,rt24,rt23] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt4,rt9,rt77,rt182,rt78,rt24,rt23],
quote90 11901 134544546632 3728703959 287700604 861038 0 0 [rt1,rt0,rt2,rt0,rt2,rt5,rt2,rt1,rt5,rt1,rt0,rt2,rt2,rt5,rt0,rt0,rt0,rt102,rt25,rt618,rt35,rt5,rt1,rt24,rt23] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt99,rt99,rt99,rt4,rt99,rt99,rt99,rt4,rt99,rt77,rt182,(143592765,1848959),rt24,rt23],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt0,rt2,rt1,rt2,rt1,rt0,rt28,rt1,rt0,rt2,rt2,rt0,rt5,rt236,rt2,rt235,rt0,rt1,rt48,rt35,rt5,rt63,rt24,rt23] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt4,rt9,rt77,rt182,rt78,rt24,rt23],
quote90 11901 147143746622 2639550171 202924386 1260898 0 0 [rt2,rt2,rt0,rt1,rt2,rt1,rt0,rt5,rt1,rt2,rt2,rt3,rt2,rt2,rt8,rt0,rt0,rt0,rt8,(118344246,2273981),(56772604,4886172),rt0,rt1,(140966291,1888523),(150833119,1754048)] [rt323,rt323,rt323,rt323,rt323,rt323,rt323,rt323,rt8,rt3,rt8,rt391,rt391,rt391,rt8,rt391,rt391,rt391,rt8,rt391,rt8,(144188102,1839991),(149521205,1769034),(140966291,1888523),(150833119,1754048)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt1,rt25,rt1,rt1,rt5,rt28,rt1,rt2,rt0,rt5,rt108,rt5,rt0,rt5,rt2,rt2,rt0,rt48,rt35,rt5,rt63,rt24,rt23] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt4,rt9,rt77,rt182,rt78,rt24,rt23],
quote90 11901 138935118021 2438283315 202924386 1260898 0 0 [rt0,rt2,rt3,rt1,rt1,rt0,rt2,rt5,rt8,rt8,rt2,rt1,rt0,rt8,rt0,rt8,rt1,rt0,rt0,(107609392,2515283),(48885048,5695842),rt1,(222158306,1152251),(139683938,1907839),(149955817,1764070)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt392,rt392,rt392,rt3,rt392,rt392,rt392,rt3,rt392,(99172002,2741040),(140282726,1898819),(146837491,1800083),(139683938,1907839),(149955817,1764070)],
quote90 0 177793672922 0 250671290 991188 0 0 [rt5,rt2,rt5,rt2,rt5,rt1,rt1,rt1,rt1,rt2,rt0,rt0,rt0,rt2,rt2,rt5,rt3,rt2,rt1,(159913543,1650322),(74015610,3714834),rt1,(241941742,1040499),(143769647,1846295),(152750990,1732140)] [rt242,rt242,rt242,rt242,rt242,rt242,rt242,rt242,rt242,rt0,rt3,rt3,rt3,rt3,rt0,rt3,rt3,rt3,rt0,rt3,(150153809,1761808),(152725655,1732430),(159913529,1650322),(143769647,1846295),(152750990,1732140)],
quote90 11901 138028098627 3464729083 202924386 1260898 0 0 [rt3,rt8,rt8,rt8,rt1,rt0,rt2,(218062481,1175387),rt0,rt0,rt11,rt2,rt8,rt2,rt3,rt0,rt11,rt8,rt3,(94744547,2869423),(55627813,4987196),rt2,rt1,rt621,rt622] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt2,rt2,rt393,rt393,rt393,rt2,rt393,rt393,rt393,rt2,rt393,(112850897,2390271),(143621280,1848529),(143621280,1848529),rt621,rt622],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt0,rt2,rt5,rt0,rt1,rt0,rt28,rt5,rt0,rt2,rt5,rt108,rt5,rt236,rt5,rt0,rt0,rt0,rt48,rt35,rt5,rt1,rt24,rt23] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt4,rt9,rt77,rt182,rt78,rt24,rt23],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt0,rt2,rt2,rt5,rt5,rt5,rt28,rt2,rt0,rt62,rt0,rt0,rt3,rt0,rt5,rt0,rt2,rt2,rt48,rt35,rt5,rt63,rt24,rt23] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt4,rt9,rt77,rt182,rt78,rt24,rt23]]
private theorem success : checkAll pk2_29_25_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨31581905055529356,50161788778853672,48175215884654208,60846456453868880,43847870588658560,55992682783100480,57271507767334608,63507676807666896⟩,⟨31581901020322660,44586275164162288,43649763441504368,53646458277093216,40658715514838264,50330118446528232,51020717207778440,57684440831217632⟩,⟨27425047968887344,37460557505503656,38370073381950552,46458146812871016,36733606293950104,44678782117789504,42977171342287696,49712756422948304⟩,⟨20403222852605324,35126714484659096,38370069788226064,44577195909630144,34060816806909936,42831063216195392,42977167748563208,48146337694186464⟩,⟨18835194345723264,34075033055154460,36373750006259464,43016182608185840,32518727694897184,41623929264519728,41579083256176840,46862101847205584⟩,⟨17911551937350334,34055899075121136,31549300939578100,41898535189591584,27574014975544256,38133893662247720,39643316078561224,45654917401146448⟩,⟨9921369170227976,23552961695204544,27652800546622864,39657781335995584,22453440015969468,35999172390506008,34185027630882908,42600577159662448⟩,⟨9921366481814476,20280105789838628,25642606794255104,36775463912604480,21906777835423524,32746930926854132,34185024942469408,40580057917719136⟩,⟨8205729368,14082654699724222,22498358328717672,33476391885002012,14009837674028270,28214476552707392,29954179581608376,37948616687363208⟩,⟨6871227704,12354721280069816,22498356994216008,32129392568134140,14009836339526606,26471574742294180,29954178247106712,36967702824548064⟩,⟨6646988496,12354721055830608,22498356769976800,32129392343894932,14009836115287398,26471574518054972,29954178022867504,36967702600308856⟩,⟨5676255368,10420752120908704,11708161909168032,30748718441236480,14009835144554270,24685100559512508,25717991377466932,35962266288054416⟩,⟨5569883980,10420752014537316,11708161802796644,22128908247449980,13342700301597220,24005845765588556,25050856534509884,35714001998501220⟩]
private theorem credit : claim92 pk2_29_25_8_0 mn introIndices startCap (flat92 65530509363813912) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_25_8_0 lg 65530509363813912 ≤ 107787263032966250 := by decide +kernel
theorem cert : Cert pk2_29_25_8_0 vx1 107787263032966250 := approve _ lg mn tickets _ success 65530509363813912 qs92 credit amount
theorem total : totalFee pk2_29_25_8_0 107787263032966250 ≤ 111193252334136929 := by decide +kernel
end pk2_29_25_8_0_v
namespace pk2_29_28_12_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,15356316338,540076208,0],
vx0,
![0,0,0,2072031150],
![10247365586,109447737554,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![331300261463,314147112087,17423534485,177731995],
![13706080121451,408038012795,163954976179,0],
![2814733759706,0,0,0],
![28568923812458,409202169561,0,0],
![26707074473190,177995125313,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx23
  | some i => match i.val with
    | 1 => ![720380386672,55813538277,13372967271,223247340]
    | 3 => ![1305883058491,69211064631,23208622271,184914928]
    | 4 => ![1005908865111,69785424526,18084955211,204553388]
    | 5 => vx23
    | 7 => vx23
    | 9 => ![1310020579046,108586952028,24360319441,556381394]
    | 10 => vx23
    | 12 => ![2149979486146,121350215939,35731215052,492475358]
    | 13 => vx23
    | 15 => ![1922014044119,121350133624,31903567726,507400938]
    | 16 => ![2981883732146,188093774314,49699296196,438010058]
    | 17 => ![2486441525711,114426747816,29519741046,485656194]
    | 18 => vx23
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt0,rt0,rt2,rt203,rt1,rt204,rt0,rt227,rt205,rt533,rt473,rt0,rt474,rt1,rt534,rt475,rt0,rt476,rt477,rt1,rt535,rt164,rt217] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt73,rt73,rt73,rt218,rt73,rt73,rt73,rt218,rt73,rt478,rt164,(139243065,1914480),rt164,rt217],
quote90 11901 69210275859 6454654131 202924386 1260898 170892567 1526277 [rt1,rt1,rt1,rt1,rt2,rt0,rt2,rt545,rt2,rt11,rt479,rt3,rt480,rt8,rt3,rt0,rt1,rt481,rt11,rt482,rt483,rt2,rt3,rt219,rt220] [rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt2,rt2,rt3,rt74,rt74,rt74,rt18,rt74,rt74,rt74,rt2,rt74,rt484,(144412926,1836605),(145979815,1813002),rt219,rt220],
quote90 11901 69784640740 6432555890 202924386 1260898 172777179 1510663 [rt0,rt0,rt1,rt1,rt5,(247085834,1011441),rt1,rt536,rt0,rt537,rt538,rt0,rt539,rt2,rt0,rt1,rt2,rt540,rt5,rt541,rt542,rt1,rt1,rt258,rt259] [rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt97,rt97,rt97,rt260,rt97,rt97,rt97,rt260,rt97,rt543,(141693257,1877572),(142470454,1865865),rt258,rt259],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt3,rt1,rt3,rt0,rt0,rt2,rt1,rt37,rt2,rt3,rt38,rt18,rt103,rt8,rt2,rt1,rt120,rt104,rt0,rt105,rt106,rt2,rt63,rt24,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt15,rt50,rt15,rt15,rt15,rt18,rt15,rt107,rt155,rt78,rt24,rt23],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt0,rt0,rt2,rt5,rt0,rt53,rt0,rt37,rt3,rt58,rt38,rt3,rt103,rt2,rt2,rt2,rt120,rt104,rt0,rt105,rt106,rt5,rt1,rt24,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt15,rt50,rt15,rt15,rt15,rt50,rt15,rt107,rt155,rt78,rt24,rt23],
quote90 11901 108585844240 4767031115 175841686 1485274 0 0 [rt2,rt0,rt0,rt1,rt0,rt550,rt0,(159797580,1651647),rt0,rt551,rt552,rt0,rt553,rt2,rt2,rt0,(168245881,1555141),rt554,(226772231,1126188),(66112565,4175066),rt555,rt1,(213760438,1199688),rt262,rt263] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt11,rt11,rt11,rt183,rt183,rt183,rt264,rt183,rt183,rt183,rt264,rt183,rt556,(139237776,1914560),(141286845,1883694),rt262,rt263],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt0,rt2,rt1,rt2,rt53,rt0,rt37,rt3,rt58,rt38,rt1,rt103,rt0,rt0,rt0,rt120,rt104,rt0,rt105,rt106,rt5,rt63,rt24,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt15,rt50,rt15,rt15,rt15,rt50,rt15,rt107,rt155,rt78,rt24,rt23],
quote90 11901 121349343159 3770749418 288587818 857919 0 0 [rt0,rt2,rt2,rt1,rt3,rt1,rt0,rt1,rt2,rt8,(151727540,1743831),rt11,rt2,rt8,rt18,rt2,rt0,(155523874,1700465),rt2,(99373345,2735202),(45622333,6110849),rt2,rt2,(141648847,1878241),(151300079,1748714)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt394,rt394,rt394,rt2,rt394,rt394,rt394,rt8,rt394,(92553003,2945088),(146853133,1799847),(149075130,1774130),(141648847,1878241),(151300079,1748714)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt1,rt0,rt5,rt0,rt53,rt1,rt37,rt1,rt58,rt38,rt1,rt103,rt2,rt0,rt0,rt120,rt104,rt0,rt105,rt106,rt5,rt63,rt24,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt15,rt50,rt15,rt15,rt15,rt50,rt15,rt107,rt155,rt78,rt24,rt23],
quote90 11901 121349343159 3278238632 250671290 991188 0 0 [rt1,rt0,rt2,rt0,rt2,rt2,rt0,rt1,rt3,rt8,(135639663,1968759),rt0,(153062531,1728581),rt3,rt1,rt8,rt1,(139111691,1916459),rt2,(88886638,3072111),(41448063,6741587),rt1,rt1,rt431,rt23] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,(110790274,2439418),rt8,rt3,rt127,rt127,rt127,rt3,rt127,rt127,rt127,rt11,rt127,(84084756,3256208),(144786321,1830980),(146453454,1805867),rt431,rt23],
quote90 0 188092984468 0 250671290 991188 0 0 [rt5,rt0,rt5,rt2,rt1,rt5,rt1,rt0,rt0,rt2,rt2,rt5,rt0,rt0,rt1,rt2,rt0,rt1,rt5,(137642060,1938597),(60855327,4548612),rt5,(240018445,1051363),rt432,rt433] [rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt1,rt128,rt128,rt128,rt1,rt128,rt128,rt128,rt1,rt128,(123455838,2175809),(154395467,1713355),(158642309,1664843),rt432,rt433],
quote90 11901 114425954791 4429413578 250671290 991188 0 0 [rt2,rt3,rt8,rt8,rt2,rt1,rt0,(204998141,1249184),rt0,rt1,rt18,rt0,rt11,rt2,rt18,rt0,rt8,rt3,rt3,(82355607,3326751),(51783291,5369273),rt0,(219106988,1169487),(142650491,1863153),rt23] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt623,rt623,rt623,rt395,rt395,rt395,rt623,rt395,rt395,rt395,rt3,rt395,(105051602,2576287),(144820696,1830462),(144820696,1830462),(142650491,1863153),rt23],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt0,rt0,rt5,rt0,rt53,rt0,rt37,rt1,rt58,rt38,rt1,rt103,rt0,rt137,rt3,rt120,rt104,(214279725,1196755),rt105,rt106,rt1,rt63,rt24,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt15,rt50,rt15,rt15,rt15,rt50,rt15,rt107,rt155,rt78,rt24,rt23],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt0,rt1,rt1,rt5,rt53,rt1,rt37,rt0,rt58,rt38,rt430,rt103,rt0,rt137,rt2,rt120,rt104,rt0,rt105,rt106,rt5,rt1,rt24,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt15,rt50,rt15,rt15,rt15,rt50,rt15,rt107,rt155,rt78,rt24,rt23]]
private theorem success : checkAll pk2_29_28_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22233141074479280,40813024797803600,38826451903604136,51497692472818808,34499106607608480,46643918802050400,47922743786284528,54158912826616816⟩,⟨22233133676142476,35237507819982112,34300996097324188,44297690932913040,31309948170658080,40981351102348048,41671949863598256,48335673487037456⟩,⟨22233132969182112,31530797143281236,29021305581096820,37109379012017296,27384838493096372,35330014316935636,33628403541433976,40363988622094576⟩,⟨19585965503087400,29368545474339768,29021301394503988,35228427515908072,27384834306503540,33482294822473208,33628399354841144,38797569300464392⟩,⟨18201805750424940,28669785723968424,27972926701763112,34105582703765536,26827768210977640,32734117021310056,32580255926520840,37564328063671536⟩,⟨10066930057021298,28494826520161260,26751534987355780,33426106485800832,22425076601226824,31596524245713488,31206108958993996,36507416292747160⟩,⟨9300530431306796,20504288267394932,21984502043525508,32017166389026252,18703406073192208,30143660430491128,27117771945255152,34377916626974728⟩,⟨8243028507009427,17814334057363198,19820456348122268,29608383809601748,18703398383246904,27396925004411120,27117764255309848,32634797276849668⟩,⟨11493856708,12629513476286732,17504970025395952,27249573104650292,10767932683505794,23397434665935820,23909905653124752,30753058805702840⟩,⟨9435637664,11079879272984252,17504967967176908,26053914226890840,10767930625286750,21847800462633340,23909903594905708,29913406053915936⟩,⟨7607845140,11079877445191728,17504966139384384,26053912399098316,10767928797494226,21847798634840816,23909901767113184,29913404226123412⟩,⟨6670571932,9491503559207994,9104939586967612,24828363221796188,10550786408470024,20259424748857084,19655719324865700,29052761327943144⟩,⟨6564553080,9491503453189142,9104939480948760,18596436369584820,10048368219694118,19746666490950180,19153301136089796,28851599407345864⟩]
private theorem credit : claim92 pk2_29_28_12_0 mn introIndices startCap (flat92 56181745111857888) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_28_12_0 lg 56181745111857888 ≤ 93103630068101155 := by decide +kernel
theorem cert : Cert pk2_29_28_12_0 vx1 93103630068101155 := approve _ lg mn tickets _ success 56181745111857888 qs92 credit amount
theorem total : totalFee pk2_29_28_12_0 93103630068101155 ≤ 96547559029333534 := by decide +kernel
end pk2_29_28_12_0_v
namespace pk2_29_28_4_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,6923388368,0,111575694],
![0,175964328600,0,0],
![0,0,0,41959176],
![414596831171,0,0,1988664919],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![40522347974,562510450848,7283948953,718302525],
![10952939774555,0,139492795003,0],
![35419746326894,103464265528,41211680495,0],
![0,407847383943,0,0],
![26577749408261,177476656361,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx34
  | some i => match i.val with
    | 1 => ![720380390364,55813587535,13372967272,223247959]
    | 3 => ![1387723429490,71147886144,21622314752,148836882]
    | 4 => ![1049135779371,69641499644,17402803792,152972630]
    | 5 => vx34
    | 7 => vx34
    | 9 => ![1328604353086,108586667846,24158996267,556381394]
    | 10 => vx34
    | 12 => ![2313032730145,131113439992,33991998447,374080540]
    | 13 => vx34
    | 15 => ![2050913362145,128702135966,30725444842,387863660]
    | 16 => ![3209626226145,175130527272,45165429547,262267730]
    | 17 => ![2489857542145,114426749266,29416650530,499488469]
    | 18 => ![1278710303119,108598466432,21102182587,556381484]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt3,rt1,rt1,rt1,rt1,rt203,(301075995,814026),rt204,rt1,rt227,rt205,(229853714,1108781),(135450224,1971613),rt1,(187512237,1388585),rt0,(144435095,1836271),(123104652,2182553),rt3,(58565421,4729703),(32052405,8754754),rt1,(216958280,1181624),rt594,rt595] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt130,rt130,rt130,rt21,rt130,rt130,rt130,rt21,rt130,(48261537,5769884),rt8,(143400488,1851855),rt594,rt595],
quote90 11901 71147024438 6380139238 202924386 1260898 177247445 1473628 [rt0,rt0,rt0,rt0,rt5,rt2,rt0,rt1,rt0,rt3,rt468,rt18,rt0,rt0,rt8,rt0,(200173930,1283685),rt0,rt3,(81166374,3375268),(44272118,6302033),rt0,rt0,(145248652,1824016),(153499438,1723591)] [rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt115,(142431413,1866453),(142431413,1866453),(142431413,1866453),rt131,rt131,rt131,rt8,rt131,rt131,rt131,rt11,rt131,(66660848,4140929),(120176920,2238783),(149050726,1774408),(145248652,1824016),(153499438,1723591)],
quote90 11901 69640713468 6438093379 228984198 1113693 172304923 1514576 [rt2,rt1,rt3,rt0,rt1,rt5,rt1,rt469,rt1,rt470,rt471,rt0,(161492306,1632288),rt1,rt1,rt1,rt0,(146773136,1801052),(251546830,988110),(69606070,3957554),(38072240,7350611),(280428231,886598),rt1,(144240681,1839199),(152809850,1731468)] [rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt132,rt132,rt132,rt46,rt132,rt132,rt132,rt46,rt132,(57325646,4837368),(117933471,2281870),(146160650,1810278),(144240681,1839199),(152809850,1731468)],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt1,rt0,rt2,rt1,rt0,rt0,rt0,rt37,rt3,rt58,rt38,rt2,rt156,rt8,rt2,rt2,rt166,rt157,rt1,rt158,rt159,rt2,rt3,rt22,rt20] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt26,rt26,rt26,rt6,rt26,rt26,rt26,rt6,rt26,rt160,rt462,rt34,rt22,rt20],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt0,rt0,rt2,rt5,rt0,rt53,rt2,rt37,rt2,rt3,rt38,rt1,rt156,rt2,rt2,rt2,rt166,rt157,rt2,rt158,rt159,rt5,rt79,rt22,rt20] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt26,rt26,rt26,rt6,rt26,rt26,rt26,rt6,rt26,rt160,rt462,rt34,rt22,rt20],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt2,rt0,rt0,rt1,rt0,rt340,rt0,rt229,rt2,rt230,rt231,rt2,(138086271,1931905),rt1,rt2,rt1,(163236424,1612365),(125500438,2136541),rt1,(66188974,4170308),(32661748,8590684),rt5,(219841800,1165336),rt599,rt600] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt101,rt101,rt101,rt133,rt133,rt133,rt463,rt133,rt133,rt133,rt463,rt133,(49179030,5660932),rt462,(145306376,1823146),rt599,rt600],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt1,rt0,rt2,rt0,rt53,rt0,rt37,rt1,rt58,rt38,rt1,rt156,rt3,rt208,rt2,rt166,rt157,rt1,rt158,rt159,(273418371,911237),rt79,rt22,rt20] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt26,rt26,rt26,rt6,rt26,rt26,rt26,rt6,rt26,rt160,rt462,rt34,rt22,rt20],
quote90 11901 131112591028 3342587602 310474161 780994 0 0 [rt0,rt0,rt0,rt2,rt5,rt2,rt2,(236055485,1073749),rt1,rt8,(163234474,1612387),rt3,rt11,rt8,rt3,rt0,rt1,rt0,rt8,(93128707,2925142),(50687608,5487694),rt2,rt1,(146291678,1808304),(154213008,1715439)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt8,rt3,(106715267,2536608),rt396,rt396,rt396,rt11,rt396,rt396,rt396,rt11,rt396,(76320696,3600121),(122363587,2196786),(152041309,1740247),(146291678,1808304),(154213008,1715439)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt5,rt1,rt5,rt0,rt53,rt5,rt37,rt0,rt58,rt38,rt624,rt156,rt0,rt208,rt1,rt166,rt157,rt2,rt158,rt159,(273418371,911237),rt79,rt22,rt20] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt26,rt26,rt26,rt6,rt26,rt26,rt26,rt6,rt26,rt160,rt462,rt34,rt22,rt20],
quote90 11901 128701262682 2927086411 202924386 1260898 0 0 [rt2,rt0,rt5,rt0,rt1,rt1,rt0,rt1,rt3,rt8,(144736291,1831734),rt2,rt0,rt2,rt1,rt11,rt2,rt0,rt2,(84179244,3252353),(45887944,6074013),rt1,(226646410,1126898),(145511352,1820059),(153679160,1721538)] [rt324,rt324,rt324,rt324,rt324,rt324,rt324,rt324,rt8,rt2,rt11,rt397,rt397,rt397,rt8,rt397,rt397,rt397,rt2,rt397,(69093807,3989448),(121576765,2211898),(149803943,1765804),(145511352,1820059),(153679160,1721538)],
quote90 0 175129735631 0 202924386 1260898 0 0 [rt25,rt1,rt5,rt1,rt5,rt1,rt1,(313648753,769836),rt0,rt2,rt0,rt1,rt2,rt1,rt1,rt0,rt2,rt1,rt0,(123740845,2170335),(67105128,4113267),rt1,(241610124,1042372),(148960826,1775435),(156039064,1694580)] [rt243,rt243,rt243,rt243,rt243,rt243,rt243,rt1,rt1,rt1,rt243,rt398,rt398,rt398,rt243,rt398,rt398,rt398,rt2,rt398,(101040675,2686854),(131467165,2031611),(159694344,1652826),(148960826,1775435),(156039064,1694580)],
quote90 11901 114425954791 4429413578 202924386 1260898 0 0 [rt3,rt3,rt3,rt54,rt0,rt0,rt3,(204282237,1253228),rt1,rt3,rt8,rt2,rt8,rt0,rt8,rt0,rt3,rt8,rt3,(80593507,3398639),(53925448,5151124),rt0,(225290146,1134560),(146818083,1800375),(154573140,1711326)] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt3,(141426142,1881596),(141426142,1881596),rt399,rt399,rt399,rt3,rt399,rt399,rt399,(141426142,1881596),rt399,(81195935,3374062),(116918699,2301359),(147787836,1788834),(146818083,1800375),(154573140,1711326)],
quote90 11901 108597575849 4939272524 171638965 1520093 0 0 [rt2,rt0,rt1,rt25,rt0,rt53,rt2,rt37,rt0,rt58,rt38,rt0,rt156,rt0,rt208,rt0,rt166,rt157,(208932435,1226960),rt158,rt159,rt5,rt79,rt22,rt20] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt26,rt26,rt26,rt6,rt26,rt26,rt26,rt6,rt26,rt160,(114985489,2339361),rt34,rt22,rt20],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt3,rt2,rt0,rt1,rt5,rt53,rt5,rt37,rt0,rt58,rt38,rt624,rt156,rt2,rt208,rt0,rt166,rt157,rt0,rt158,rt159,rt5,rt79,rt22,rt20] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt26,rt26,rt26,rt6,rt26,rt26,rt26,rt6,rt26,rt160,rt462,rt34,rt22,rt20]]
private theorem success : checkAll pk2_29_28_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22233136305438180,40813020028762496,38826447134563032,51497687703777704,34499101838567376,46643914033009296,47922739017243424,54158908057575712⟩,⟨22233125875109180,35237500018948816,34300988296290892,44297683131879736,31309940369624784,40981343301314752,41671942062564960,48335665686004152⟩,⟨22233124932281812,31530789106380936,29021297544196528,37109370975116992,27384830456196076,35330006280035248,33628395504533676,40363980585194272⟩,⟨19585958098438568,29368538069690932,29021293989855160,35228420111259244,27384826901854708,33482287417824304,33628391950192308,38797561895815560⟩,⟨18201798950270548,28669778923814036,27972919901608732,34105575903611152,26827761410823252,32734110221155620,32580249126366448,37564321263517136⟩,⟨10066924528915922,28458742228954412,26751529459250600,33426100957695648,22425071073121764,31607619875485676,31206103430888848,36507410764641920⟩,⟨7675798171012170,20724274178252020,21984497232744584,32006853360216328,18520301729932472,30281167105326724,27117767134474316,34377911816193816⟩,⟨7675792956938506,17591418081321236,20154516826106408,29600548190129640,18520296515858808,27457457616974256,27117761920400652,32634794941940404⟩,⟨9231621216,12629511214051240,17658771370442826,27198721486537960,10767930421270306,23397432403700336,23909903390889304,30753056543467328⟩,⟨7005034608,11079876842381196,17658769143856218,26028173233436596,10767928194683698,21847798032030284,23909901164302696,29913403623312864⟩,⟨6824436252,11079876661782840,17658768963257862,26028173052838240,10767928014085342,21847797851431928,23909900983704340,29913403442714508⟩,⟨5544127724,9491502432763786,9104938460523404,24828362095352092,10550785282025816,20259423622412880,19655718198421492,29052760201498928⟩,⟨5438042280,9491502326678342,9104938354437960,18596435243074020,10048367093183318,19746665364439384,19153300009578996,28851598280835064⟩]
private theorem credit : claim92 pk2_29_28_4_0 mn introIndices startCap (flat92 56181753174239688) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_28_4_0 lg 56181753174239688 ≤ 95370289581483759 := by decide +kernel
theorem cert : Cert pk2_29_28_4_0 vx1 95370289581483759 := approve _ lg mn tickets _ success 56181753174239688 qs92 credit amount
theorem total : totalFee pk2_29_28_4_0 95370289581483759 ≤ 98814218542716138 := by decide +kernel
end pk2_29_28_4_0_v
namespace pk2_29_28_8_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,8577355487,4823686766,38924532],
![0,87702977548,0,0],
![0,0,0,1478454281],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,258102182424,16673593333,341679852],
![13404866313843,465347253149,158431807313,448303308],
![31415165392160,19160448228,0,0],
![0,595296256811,0,0],
vx35] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx24
  | some i => match i.val with
    | 1 => ![720380425973,55813535393,13372966690,223248205]
    | 3 => ![1192435681973,67656730633,25407561635,192341465]
    | 4 => ![932321124254,66121849339,19246221657,209372365]
    | 5 => vx24
    | 7 => vx24
    | 9 => ![1960710628807,124746916924,26874702646,487287610]
    | 10 => vx24
    | 12 => ![2580148372807,139062562730,38498294086,446731730]
    | 13 => vx24
    | 15 => ![2367640697097,130485217244,34485697246,460645530]
    | 16 => ![3486105238807,172412104209,53709755226,387417770]
    | 17 => ![3100465647397,130485287544,30561083090,429887234]
    | 18 => vx24
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt5,rt0,rt2,rt0,rt1,rt5,rt232,rt5,rt3,rt233,rt1,(154744287,1709371),rt5,rt1,rt3,rt0,rt526,rt3,rt527,rt528,rt1,(211188469,1214216),rt234,rt424] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt96,rt96,rt96,rt27,rt96,rt96,rt96,rt27,rt96,rt529,rt234,(139586880,1909301),rt234,rt424],
quote90 11901 67655934624 6514456200 170456489 1529890 165495009 1586565 [rt0,rt0,rt0,rt1,rt0,rt2,rt0,(249322609,998806),rt1,rt8,rt0,rt2,(192137755,1350264),rt3,rt3,rt1,rt1,rt2,rt3,rt530,rt531,rt2,rt1,rt425,rt426] [rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt3,rt3,rt3,rt80,rt80,rt80,rt184,rt80,rt80,rt80,rt11,rt80,rt80,(143524028,1849994),(147829753,1788356),rt425,rt426],
quote90 11901 66121063347 6573509177 227728654 1120785 160137600 1647763 [rt1,rt2,rt0,rt0,rt5,rt5,rt25,(206535525,1240500),rt2,rt2,(152818110,1731373),rt0,rt2,rt0,rt0,rt1,rt1,(155898677,1696184),rt1,rt18,(39651223,7052977),rt5,(217274744,1179837),(139875157,1904959),(150086636,1762575)] [rt190,rt190,rt190,rt190,rt190,rt190,rt190,rt190,rt190,rt190,rt190,rt400,rt400,rt400,rt190,rt400,rt400,rt400,rt190,rt400,(80439547,3404920),(141165740,1885518),(143609657,1848705),(139875157,1904959),(150086636,1762575)],
quote90 11901 123366550277 4211176221 211850218 1210478 0 0 [rt1,rt0,rt2,rt0,rt0,rt0,rt0,rt47,rt3,rt54,rt49,rt8,rt141,rt11,rt0,rt1,rt2,rt119,rt0,rt48,rt110,rt1,rt63,rt24,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt9,rt9,rt9,rt7,rt9,rt9,rt9,rt11,rt9,rt111,rt464,rt78,rt24,rt23],
quote90 11901 123366550277 4061973469 211850218 1210478 0 0 [rt0,rt1,rt3,rt5,rt0,rt5,rt0,rt47,rt0,rt2,rt49,rt0,rt141,rt0,rt1,rt1,rt235,rt119,rt1,rt48,rt110,rt1,rt1,rt24,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt9,rt9,rt9,rt7,rt9,rt9,rt9,rt7,rt9,rt111,rt464,rt78,rt24,rt23],
quote90 11901 124746126335 4120632867 246556834 1014429 0 0 [rt1,rt0,rt0,rt0,rt2,rt5,rt0,(186629820,1395896),rt0,rt2,(138370531,1927623),rt0,rt2,rt2,rt0,rt2,rt1,(141159857,1885607),rt5,(86844846,3143606),(35902556,7803334),rt1,rt1,rt560,rt561] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt173,rt173,rt173,rt8,rt173,rt173,rt173,rt8,rt173,(72834710,3779317),(139309658,1913477),(141646355,1878278),rt560,rt561],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt1,rt0,rt2,rt2,rt5,rt2,rt47,rt5,rt0,rt49,rt0,rt141,rt5,rt236,rt2,rt2,rt119,rt2,rt48,rt110,rt1,rt63,rt24,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt9,rt9,rt9,rt7,rt9,rt9,rt9,rt7,rt9,rt111,rt464,rt78,rt24,rt23],
quote90 11901 139061779088 2993980372 250671290 991188 0 0 [rt1,rt1,rt1,rt0,rt0,rt0,rt0,rt5,rt1,rt8,rt2,rt8,rt8,rt8,rt11,rt1,rt0,rt0,rt2,(118690302,2267334),(47245077,5897693),rt0,rt2,(141109760,1886361),(150931271,1752927)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt8,rt8,rt3,rt325,rt325,rt325,rt18,rt325,rt325,rt325,rt3,rt325,rt325,(144925696,1828881),(149607719,1768046),(141109760,1886361),(150931271,1752927)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt5,rt1,rt1,rt0,rt5,rt5,rt47,rt5,rt0,rt49,rt472,rt2,rt1,rt1,rt1,rt0,rt119,rt0,rt48,rt110,rt5,rt63,rt24,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt9,rt9,rt9,rt7,rt9,rt9,rt9,rt7,rt9,rt111,rt464,rt78,rt24,rt23],
quote90 11901 130484423601 2841916693 250671290 991188 0 0 [rt2,rt2,rt2,rt2,rt0,rt0,rt3,(239483950,1054382),rt3,rt2,(167088259,1568365),rt0,rt0,rt8,rt2,rt8,rt0,rt0,rt1,(107696886,2513196),(43353853,6439096),rt0,(222191400,1152064),(140477128,1895891),(150498465,1757871)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt510,rt510,rt510,rt54,rt54,rt54,rt510,rt54,rt54,rt54,rt510,rt54,(87950989,3104528),(142999029,1857903),(146859365,1799753),(140477128,1895891),(150498465,1757871)],
quote90 0 172411314819 0 250671290 991188 0 0 [rt1,rt1,rt5,rt0,rt5,rt5,rt0,rt1,rt5,rt5,rt0,rt5,rt1,rt5,rt3,rt1,rt0,rt0,rt2,(160365538,1645159),(63834049,4331014),rt25,rt1,(143806783,1845735),(152776397,1731850)] [rt244,rt244,rt244,rt244,rt244,rt244,rt244,rt244,rt0,rt0,rt2,rt326,rt326,rt326,rt0,rt326,rt326,rt326,rt244,rt326,rt326,(153139416,1727703),(160026528,1649031),(143806783,1845735),(152776397,1731850)],
quote90 11901 130484423601 3773059817 250671290 991188 0 0 [rt11,rt2,rt8,rt2,rt2,rt1,rt5,(212229685,1208335),rt1,rt1,rt2,rt0,rt11,rt1,rt2,rt0,rt11,rt3,rt11,(96944519,2805630),(56772604,4886172),rt2,(218124442,1175037),(142658739,1863029),rt23] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,(170119003,1533745),(170119003,1533745),rt401,rt401,rt401,rt2,rt401,rt401,rt401,(170119003,1533745),rt401,rt8,(144171273,1840245),(144171273,1840245),(142658739,1863029),rt23],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt3,rt2,rt2,rt25,rt0,rt5,rt0,rt47,rt5,rt1,rt8,rt5,rt141,rt1,rt236,rt1,rt3,rt119,rt2,rt48,rt110,rt1,rt63,rt24,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt9,rt9,rt9,rt7,rt9,rt9,rt9,rt7,rt9,rt111,rt464,rt78,rt24,rt23],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt0,rt2,rt0,rt5,rt0,(325234899,729113),rt47,rt5,rt1,rt49,rt5,rt3,rt1,rt0,rt0,rt2,rt119,rt0,rt48,rt110,rt5,rt63,rt24,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt9,rt9,rt9,rt7,rt9,rt9,rt9,rt7,rt9,rt111,rt464,rt78,rt24,rt23]]
private theorem success : checkAll pk2_29_28_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28806556243879644,47386439967203960,45399867073004504,58071107642219168,41072521777008848,53217333971450760,54496158955684896,60732327996017184⟩,⟨28806551594416396,41810925738256024,40874414015598104,50871108851186960,37883366088932000,47554769020621968,48245367781872176,54909091405311368⟩,⟨27224469859665304,36501816463537136,35594724062290464,43682797493210936,33958256974290016,41903432798129264,40201822022627616,46937407103288224⟩,⟨21628685365573424,34344292054661404,35594722119431440,41801848240835528,33105327323009508,40055715547400648,40201820079768592,45370990025391856⟩,⟨20152659246949328,33436032549106884,34042938372986276,40478208242701896,31549544021661760,39121884159921168,38982522001491088,44117122526327072⟩,⟨13047924552274228,33198613840663008,32306652895464476,39597935694235336,26536371093171888,36678699851085888,37316636824709240,42993386188692016⟩,⟨10571257091161480,23661495506145264,26804158402618204,37769557341279896,22091971913283124,34908720083937848,32487759793074076,40384570101033504⟩,⟨10571256416184480,20518617076521808,24432894948797176,35136838506204632,22091971238306124,31831504813209248,32487759118097076,38488598652816832⟩,⟨8520102184,13538517671142988,21660566829437548,32213193807430976,13080901660666216,26935582112888144,28726286840866364,36206412998091448⟩,⟨7016497752,11877349400539684,21660565325833116,30918391447631040,13080900157061784,25235619817600040,28726285337261932,35288604604029952⟩,⟨6838069224,11877349222111156,21660565147404588,30918391269202512,13080899978633256,25235619639171512,28726285158833404,35288604425601424⟩,⟨3005684508,10174649453552598,11262403853751578,29591216559217400,13080896146248540,23493155995311032,24343296994315608,34347848530498216⟩,⟨2899472136,10174649347340226,11262403747539206,21437050195407296,12457996366675974,22858941291872068,23720397214743044,34121342139939140⟩]
private theorem credit : claim92 pk2_29_28_8_0 mn introIndices startCap (flat92 62755164349378104) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_28_8_0 lg 62755164349378104 ≤ 102505836391480010 := by decide +kernel
theorem cert : Cert pk2_29_28_8_0 vx1 102505836391480010 := approve _ lg mn tickets _ success 62755164349378104 qs92 credit amount
theorem total : totalFee pk2_29_28_8_0 102505836391480010 ≤ 105949765352712389 := by decide +kernel
end pk2_29_28_8_0_v
namespace pk2_29_29_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,12779161451,0,1880253316],
![0,497109521,688090269,0],
![0,139298145590,0,0],
![18202020611,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,197828056990,143597183667,1040919182],
![10736581498737,379467291437,0,0],
![35461768146585,110674068794,41713651055,0],
![0,593642639865,0,0],
vx15] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx25
  | some i => match i.val with
    | 1 => ![720380425972,55813587534,13372966795,223247960]
    | 3 => ![1385128167495,71114414082,21672617011,148928792]
    | 4 => ![1046209498972,69780839626,17448981473,152590042]
    | 5 => vx25
    | 7 => vx25
    | 9 => ![2087324868829,124746987999,25503046361,486472685]
    | 10 => vx25
    | 12 => ![2913254307337,139062668189,35844018467,374080418]
    | 13 => vx25
    | 15 => ![2589251108449,139062588019,31806261447,374080418]
    | 16 => ![3835527516319,185585957362,47337469887,235976322]
    | 17 => ![2648770532806,130485309298,31674723517,433969625]
    | 18 => vx25
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt0,rt0,rt0,(274343249,907986),rt5,rt232,rt5,rt2,rt233,rt5,rt2,rt5,rt0,rt2,rt3,(141950605,1873695),rt3,rt625,rt626,(273864979,909667),(217478456,1178686),rt445,rt446] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt100,rt100,rt100,rt327,rt100,rt100,rt100,rt327,rt100,rt627,rt8,(143744303,1846676),rt445,rt446],
quote90 11901 71113537241 6381427632 250671290 991188 177137567 1474538 [rt0,rt0,rt1,rt2,rt3,rt0,rt1,rt1,rt0,rt3,rt2,rt3,rt1,rt3,rt2,rt3,rt0,rt0,rt18,rt628,rt629,rt0,rt1,rt630,rt631] [rt86,rt86,rt86,rt86,rt86,rt86,rt86,rt86,rt2,rt2,rt18,rt87,rt87,rt87,rt3,rt87,rt87,rt87,rt11,rt87,rt87,(120165993,2238993),(149428995,1770087),rt630,rt631],
quote90 11901 69780054000 6432732361 202924386 1260898 172762129 1510788 [rt1,rt2,rt0,rt1,rt5,rt5,rt25,rt632,rt3,rt0,rt3,rt0,rt0,rt0,rt3,rt0,rt2,(165408419,1587554),(283484830,875855),rt633,rt634,rt5,rt1,rt635,rt636] [rt57,rt57,rt57,rt57,rt57,rt57,rt57,rt57,rt57,rt57,rt57,rt88,rt88,rt88,rt328,rt88,rt88,rt88,rt328,rt88,rt88,(117965100,2281262),(146536094,1804623),rt635,rt636],
quote90 11901 123366550277 4211176221 211850218 1210478 0 0 [rt1,rt0,rt2,rt2,rt1,rt0,rt2,rt47,rt8,rt8,rt49,rt3,rt2,rt3,rt0,rt0,rt3,rt124,rt1,rt116,rt117,rt5,rt2,rt22,rt20] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt11,rt7,rt11,rt14,rt14,rt14,rt55,rt14,rt14,rt14,rt55,rt14,rt14,rt140,rt34,rt22,rt20],
quote90 11901 123366550277 4061973469 211850218 1210478 0 0 [rt2,rt0,rt1,rt5,rt2,rt1,rt1,rt47,rt0,rt3,rt49,rt1,rt143,rt0,rt0,rt2,rt2,rt124,rt2,rt116,rt117,(272600829,914110),rt79,rt22,rt20] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt14,rt14,rt14,rt55,rt14,rt14,rt14,rt55,rt14,rt14,rt140,rt34,rt22,rt20],
quote90 11901 124746126335 4120632867 233972832 1085513 0 0 [rt2,rt2,rt0,rt2,rt2,rt1,rt1,(177104430,1474812),rt2,rt1,(147305916,1794339),rt1,(166787616,1571799),rt1,rt0,rt1,(176967104,1475950),rt2,rt1,(71756483,3838193),(38554289,7257425),rt1,rt0,(143800054,1845837),(152508402,1734911)] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,(122610716,2192040),(122610716,2192040),(122610716,2192040),rt402,rt402,rt402,(123679914,2171505),rt402,rt402,rt402,(123679914,2171505),rt402,(58051471,4773317),(115219241,2333999),(144864287,1829806),(143800054,1845837),(152508402,1734911)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt1,rt1,rt2,rt0,rt5,rt1,rt47,rt5,rt0,rt49,rt2,rt143,rt5,rt511,rt1,rt2,rt124,rt0,rt116,rt117,rt1,rt79,rt22,rt20] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt14,rt14,rt14,rt55,rt14,rt14,rt14,rt55,rt14,rt14,rt140,rt34,rt22,rt20],
quote90 11901 139061779088 2993980372 250671290 991188 0 0 [rt0,rt2,rt2,rt0,rt1,rt1,rt0,(248916735,1001099),rt1,rt11,rt2,rt3,rt11,rt3,rt3,rt1,rt0,rt2,rt2,(100087913,2714481),(53677878,5175364),rt2,rt0,(146258836,1808799),(154190539,1715696)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt0,rt18,rt8,rt329,rt329,rt329,rt11,rt329,rt329,rt329,rt18,rt329,rt329,(119890471,2244284),(151947145,1741323),(146258836,1808799),(154190539,1715696)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt5,rt2,rt1,rt1,rt5,rt5,rt47,rt5,rt1,rt49,rt5,rt143,rt1,rt1,rt0,rt3,rt124,rt2,rt116,rt117,rt5,rt79,rt22,rt20] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt14,rt14,rt14,rt55,rt14,rt14,rt14,rt55,rt14,rt14,rt140,rt34,rt22,rt20],
quote90 11901 139061779088 2432233559 250671290 991188 0 0 [rt2,rt1,rt2,rt0,rt0,rt0,rt2,rt1,rt3,rt54,rt2,rt1,rt2,rt2,rt2,rt8,rt3,rt2,rt0,rt637,rt638,rt0,(225704769,1132217),rt639,rt20] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt245,rt2,rt89,rt89,rt89,rt640,rt89,rt89,rt89,rt2,rt89,rt89,(119890471,2244284),(149181558,1772914),rt639,rt20],
quote90 0 185585169990 0 202924386 1260898 0 0 [rt5,rt2,rt5,rt2,rt1,rt5,rt2,rt5,rt5,rt2,rt0,rt5,rt0,rt25,rt2,rt3,rt2,rt1,rt2,rt641,rt642,rt1,rt0,rt643,rt644] [rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt1,rt0,rt0,rt91,rt91,rt91,rt1,rt91,rt91,rt91,(226370390,1128457),rt91,rt91,(131248378,2034907),(159819372,1651398),rt643,rt644],
quote90 11901 130484423601 3773059817 250671290 991188 0 0 [rt3,rt3,rt8,rt11,rt0,rt5,rt0,(219963298,1164650),rt0,rt0,rt8,rt0,rt8,rt0,rt3,rt2,rt0,rt3,rt8,(88665187,3079784),(48834915,5701796),rt2,(225568461,1132987),(145471471,1820659),(153651876,1721849)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt645,rt645,rt403,rt403,rt403,rt645,rt403,rt403,rt403,rt645,rt403,(73531084,3741291),(117091660,2298038),(149091463,1773943),(145471471,1820659),(153651876,1721849)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt2,rt0,rt5,rt0,rt5,rt3,rt47,rt5,rt0,rt49,rt1,rt143,rt5,rt511,rt5,rt2,rt124,rt3,rt116,rt117,rt5,rt79,rt22,rt20] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt14,rt14,rt14,rt55,rt14,rt14,rt14,rt55,rt14,rt14,rt140,rt34,rt22,rt20],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt0,rt2,rt0,rt5,rt5,(325234899,729113),rt47,rt1,rt3,rt49,rt5,rt143,rt646,rt0,rt0,rt161,rt124,rt1,rt116,rt117,rt1,rt79,rt22,rt20] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt14,rt14,rt14,rt55,rt14,rt14,rt14,rt55,rt14,rt14,rt140,rt34,rt22,rt20]]
private theorem success : checkAll pk2_29_29_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25980867442342664,44560751165666976,42574178271467512,55245418840682184,38246832975471856,50391645169913768,51670470154147912,57906639194480192⟩,⟨25980856073382304,38985230217221928,38048718494564008,48045413330152864,35057670567897908,44729073499587872,45419672260838080,52083395884277264⟩,⟨24398774152573032,33676120756444860,32769028355198196,40857101786118672,31132561267197748,39077737091036992,37376126315535344,44111711396195952⟩,⟨18802987684721668,31518594373809652,32769024438579692,38976150559983776,30279629642157752,37230017866548896,37376122398916840,42545292344540096⟩,⟨17326959685454930,30610332987612488,31217238811491888,37652508681207512,28723844460167364,36296184598426776,36156822439996696,41291422964832680⟩,⟨10222225102654636,30127102624821412,29480953445844940,36772236244615808,23710671643552336,33928634791073176,34490937375089692,40167686739072512⟩,⟨8264077003066777,20194387662487788,23978458958231848,34873625963687260,19695161690604288,32128110186772336,29662060348687720,37558870656647184⟩,⟨7476628535916561,17329994209725158,22110275673008116,32257763504767188,18851165619640232,29143036787191652,29662053837464400,35662893372184176⟩,⟨14050949252,13783932478874664,19183545656768340,29272209056937312,11811372733703202,25233966323309268,25900581384249304,33380707541474416⟩,⟨13264363312,12092653357573950,19183544870182400,28034335460514692,11811371947117262,23587021537998656,25900580597663364,32462899864431408⟩,⟨13163532536,12092653256743174,19183544769351624,28034335359683916,11811371846286486,23587021437167880,25900580496832588,32462899763600632⟩,⟨6259623164,9849924850617368,9970504413109614,26765508825691948,11811364942377114,21898896934565720,21781863095863568,31522140796972764⟩,⟨6153121432,9849924744115636,9970504306607882,19820422897602084,11248919184315670,21325136252637876,21219417337802120,31295634406124324⟩]
private theorem credit : claim92 pk2_29_29_0_0 mn introIndices startCap (flat92 59929484405018704) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_0_0 lg 59929484405018704 ≤ 101998068916411577 := by decide +kernel
theorem cert : Cert pk2_29_29_0_0 vx1 101998068916411577 := approve _ lg mn tickets _ success 59929484405018704 qs92 credit amount
theorem total : totalFee pk2_29_29_0_0 101998068916411577 ≤ 105404058217582256 := by decide +kernel
end pk2_29_29_0_0_v
namespace pk2_29_29_12_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,13972388129,540076208,0],
![0,110831665763,0,0],
![0,0,0,2072031150],
![10247365586,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![331300261463,715521952116,181378510663,137047673],
![13706080121451,0,0,40684322],
![31383657572164,5808292883,0,0],
![0,410063858182,0,0],
![26707074473191,177988316575,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx26
  | some i => match i.val with
    | 1 => ![720380386672,55813538277,13372967272,223247340]
    | 3 => ![1305883058490,69211064631,23208622272,184914928]
    | 4 => ![1005908865111,69785424526,18084955212,204553388]
    | 5 => vx26
    | 7 => vx26
    | 9 => ![1328604353086,108586738642,24158996267,556381394]
    | 10 => vx26
    | 12 => ![2207724155476,121350194831,35413064627,488693958]
    | 13 => vx26
    | 15 => ![1922014078145,121350133624,31903567727,507400938]
    | 16 => ![2981883732145,188093774314,49699296197,438010058]
    | 17 => ![2082214407166,113434398308,28618030972,496912298]
    | 18 => vx26
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt3,rt0,rt2,rt2,rt0,rt203,rt0,rt204,rt0,rt3,rt205,rt0,rt473,rt0,rt474,rt2,rt534,rt475,rt0,rt476,rt477,rt5,rt535,rt164,rt217] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt73,rt73,rt73,rt218,rt73,rt73,rt73,rt218,rt73,rt478,rt164,(139243065,1914480),rt164,rt217],
quote90 11901 69210275859 6454654131 202924386 1260898 170892567 1526277 [rt0,rt3,rt0,rt1,rt2,rt2,rt0,rt545,rt0,rt18,rt479,rt11,rt480,rt11,rt3,rt3,rt2,rt481,rt11,rt482,rt483,rt1,rt0,rt219,rt220] [rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt3,rt8,rt3,rt74,rt74,rt74,rt3,rt74,rt74,rt74,rt18,rt74,rt484,(144412926,1836605),(145979815,1813002),rt219,rt220],
quote90 11901 69784640740 6432555890 202924386 1260898 172777179 1510663 [rt0,rt2,rt2,rt1,rt5,(247085834,1011441),rt5,rt536,rt0,rt537,rt538,rt3,rt539,rt0,rt2,rt1,rt0,rt540,(263648096,945577),rt541,rt542,rt5,(215551182,1189573),rt258,rt259] [rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt97,rt97,rt97,rt260,rt97,rt97,rt97,rt260,rt97,rt543,(141693257,1877572),(142470454,1865865),rt258,rt259],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt2,rt5,rt0,rt3,rt1,rt0,rt1,rt37,rt8,rt11,rt38,rt8,rt103,rt2,rt3,rt2,rt3,rt104,rt0,rt105,rt106,rt2,rt63,rt24,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt15,rt50,rt15,rt15,rt15,rt50,rt15,rt107,rt155,rt78,rt24,rt23],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt3,rt0,rt2,rt5,rt2,rt53,rt2,rt37,rt0,rt3,rt38,rt1,rt103,rt0,rt137,rt2,rt120,rt104,rt2,rt105,rt106,rt25,rt63,rt24,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt15,rt50,rt15,rt15,rt15,rt50,rt15,rt107,rt155,rt78,rt24,rt23],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt3,rt2,rt0,rt0,rt1,rt340,rt2,rt229,rt0,rt230,rt231,rt2,(106056054,2552330),rt1,rt0,rt0,(166885588,1570680),(96389606,2821721),(229964210,1108157),(67043145,4117126),(30582140,9183980),rt1,rt1,rt427,rt428] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt101,rt101,rt101,rt126,rt126,rt126,rt429,rt126,rt126,rt126,rt429,rt126,(62041303,4457262),(139406262,1912022),(141148953,1885771),rt427,rt428],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt3,rt0,rt3,rt1,rt0,rt53,rt3,rt37,rt0,rt58,rt38,rt0,rt103,rt0,rt137,rt0,rt120,rt104,rt2,rt105,rt106,rt5,rt63,rt24,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt15,rt50,rt15,rt15,rt15,rt50,rt15,rt107,rt155,rt78,rt24,rt23],
quote90 11901 121349343159 3770749418 250671290 991188 0 0 [rt0,rt0,rt2,rt0,rt0,rt0,rt1,(223976337,1141981),rt0,rt11,(155802685,1697281),rt11,rt3,rt3,rt8,rt0,rt2,(159681167,1652977),rt3,(98501699,2760477),(46679697,5971148),rt1,rt0,(141820753,1875651),(151417685,1747371)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt2,rt3,rt404,rt404,rt404,rt3,rt404,rt404,rt404,rt3,rt404,rt18,(147376668,1793531),(148857219,1776619),(141820753,1875651),(151417685,1747371)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt5,rt2,rt5,rt0,rt53,rt1,rt37,rt2,rt58,rt38,rt1,rt103,rt1,rt137,rt2,rt120,rt104,rt1,rt105,rt106,rt25,rt63,rt24,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt15,rt50,rt15,rt15,rt15,rt50,rt15,rt107,rt155,rt78,rt24,rt23],
quote90 11901 121349343159 3278238632 202924386 1260898 0 0 [rt1,rt0,rt1,rt0,rt1,rt2,rt1,(221552491,1155673),rt8,rt8,(135639663,1968759),rt3,(153062531,1728581),rt3,rt3,rt11,rt1,(139111691,1916459),rt1,(88886638,3072111),(41448063,6741587),rt1,(221577275,1155533),rt431,rt544] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt3,rt127,rt127,rt127,rt8,rt127,rt127,rt127,rt8,rt127,(84084756,3256208),(144786321,1830980),(146453454,1805867),rt431,rt544],
quote90 0 188092984468 0 250671290 991188 0 0 [rt1,rt0,rt5,rt0,rt5,rt5,rt0,rt1,rt0,rt0,rt1,rt5,rt2,rt0,rt25,rt0,rt2,rt2,rt2,(137642060,1938597),(60855327,4548612),rt1,(240018445,1051363),rt432,rt433] [rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt1,rt128,rt128,rt128,(237395343,1066180),rt128,rt128,rt128,rt0,rt128,(123455838,2175809),(154395467,1713355),(158642309,1664843),rt432,rt433],
quote90 11901 113433611101 4469973392 170456489 1529890 0 0 [rt3,rt3,rt3,rt3,rt0,rt0,rt0,(198736268,1295596),rt2,rt1,rt2,rt0,rt3,rt0,rt3,rt1,rt18,rt3,rt8,(79885169,3430988),(44381488,6286547),rt3,rt1,(141447112,1881280),(151162064,1750291)] [rt330,rt330,rt330,rt330,rt330,rt330,rt330,rt330,rt512,rt512,rt512,rt405,rt405,rt405,rt512,rt405,rt405,rt405,rt512,rt405,(90035730,3032300),(144203086,1839766),(144203086,1839766),(141447112,1881280),(151162064,1750291)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt2,rt1,rt2,rt5,rt1,rt53,rt0,rt37,rt1,rt3,rt38,rt0,rt103,rt0,rt137,rt1,rt3,rt104,(214279725,1196755),rt105,rt106,rt5,rt1,rt24,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt15,rt50,rt15,rt15,rt15,rt50,rt15,rt107,rt155,rt78,rt24,rt23],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt2,rt3,rt2,(310326163,781514),rt53,rt1,rt37,rt2,rt58,rt38,rt430,rt103,rt3,rt137,rt2,rt120,rt104,rt0,rt105,rt106,rt5,rt63,rt24,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt15,rt50,rt15,rt15,rt15,rt50,rt15,rt107,rt155,rt78,rt24,rt23]]
private theorem success : checkAll pk2_29_29_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19634233951045540,38214117674369856,36227544780170392,48898785349385072,31900199484174740,44045011678616656,45323836662850792,51560005703183072⟩,⟨19634226552197576,32638600696037208,31702088973379292,41698783808968128,28711041046713184,38382443978403152,39073042739653360,45736766363092544⟩,⟨19634225844969932,28931890019069052,26422398456884644,34510471887805116,24785931368884196,32731107192723432,31029496417221796,37765081497882400⟩,⟨16987060004756108,26769639976008472,26422395896172692,32629522017576776,24785928808172244,30883389324141888,31029493856509844,36198663802133096⟩,⟨15602901822971192,26070881796514676,25374022774309364,31506678776311788,24228864283523892,30135213093856296,29981351999067088,34965424136217780⟩,⟨7468027078786769,25859844778825604,24152632009121448,30827203507566504,19826173622992684,29008722425356428,28607205980759728,33908513314512768⟩,⟨6776008647301672,17923118046090654,19385599590827336,29407955718299192,16104503620494272,27544757977792912,24518869492557100,31779014174276572⟩,⟨5503693590822885,15246767660769946,17256665658613368,27001650990194488,16104498848402620,24798025469566624,24518864720465448,30035897742005192⟩,⟨10142327024,12406203174785534,14906070801909848,24650673881164156,9418731299638694,21824924332097208,21311006429638688,28154159582216688⟩,⟨8042415100,10883968800952320,14906068701997924,23455014961711824,9418729199726770,20302689958263996,21311004329726764,27314506788736912⟩,⟨6214466868,10883966973004088,14906066874049692,23455013133763592,9418727371778538,20302688130315764,21311002501778532,27314504960788680⟩,⟨3764997516,9134632166926194,7967817540428133,22229462444265328,9390627746397408,18742397600077088,17358441521828024,26453860550412280⟩,⟨3658969920,9134632060898598,7967817434400537,17102445836329218,8943455069826960,18284884854375640,16911268845257576,26252698629806256⟩]
private theorem credit : claim92 pk2_29_29_12_0 mn introIndices startCap (flat92 53582837989301648) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_12_0 lg 53582837989301648 ≤ 90504722945525776 := by decide +kernel
theorem cert : Cert pk2_29_29_12_0 vx1 90504722945525776 := approve _ lg mn tickets _ success 53582837989301648 qs92 credit amount
theorem total : totalFee pk2_29_29_12_0 90504722945525776 ≤ 93910712246696455 := by decide +kernel
end pk2_29_29_12_0_v
namespace pk2_29_29_13_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,16686636237,540076208,0],
![0,0,0,66160719],
vx0,
![10247365586,108117417654,0,2005870431],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![331300261463,314147112087,10138352877,137047673],
![13706080121451,411328152617,171240157787,40684322],
![31383657572164,10081843879,0,0],
![0,573825311172,0,0],
vx35] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1282094360704,108686646744,21158028104,554761906]
  | some i => match i.val with
    | 1 => ![720380386672,55813538277,13372967271,223247340]
    | 3 => ![1305883058491,69211064631,23208622271,184914928]
    | 4 => ![1003239061456,69645673448,18127084971,204728588]
    | 5 => vx42
    | 7 => vx42
    | 9 => ![1310020579046,108586635130,24360319441,556381394]
    | 10 => vx42
    | 12 => ![2413252213146,131113375556,40151696106,475238598]
    | 13 => vx42
    | 15 => ![2292911267386,114426807602,38131113100,485656194]
    | 16 => ![3636130554443,197488346310,60684423760,395175118]
    | 17 => ![1805563608146,109512036850,25372644758,541398530]
    | 18 => ![1310020579046,109168269078,21426940606,547469178]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt1,rt1,rt3,rt2,rt203,(301075995,814026),rt204,rt0,rt227,rt205,rt533,rt473,rt0,rt474,rt1,rt2,rt475,rt0,rt476,rt477,rt5,rt1,rt164,rt217] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt73,rt73,rt73,rt218,rt73,rt73,rt73,rt218,rt73,rt478,rt164,(139243065,1914480),rt164,rt217],
quote90 11901 69210275859 6454654131 246419756 1015204 170892567 1526277 [rt1,rt0,rt0,rt1,rt0,rt1,rt0,rt545,rt1,rt3,rt479,rt8,rt480,rt18,rt3,rt2,rt2,rt481,rt3,rt482,rt483,rt0,rt0,rt219,rt220] [rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt3,rt3,rt3,rt74,rt74,rt74,rt2,rt74,rt74,rt74,rt3,rt74,rt484,(144412926,1836605),(145979815,1813002),rt219,rt220],
quote90 11901 69644889743 6437932700 238514216 1059860 172318627 1514462 [rt0,rt2,rt3,rt2,rt5,rt1,rt5,(181461866,1438712),rt1,(180777259,1444384),(111375121,2425469),rt2,(125826429,2130280),rt0,rt2,rt0,(180206677,1449111),(114358015,2354326),rt5,(73070063,3766465),(35152220,7971050),rt1,(215594840,1189326),(139946624,1903882),(150135529,1762017)] [rt209,rt209,rt209,rt209,rt209,rt209,rt209,rt209,rt209,rt209,rt209,rt406,rt406,rt406,(126026090,2126445),rt406,rt406,rt406,(126026090,2126445),rt406,(71312522,3862435),(141669052,1877937),(142499310,1865430),(139946624,1903882),(150135529,1762017)],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt3,rt0,rt1,rt0,rt3,rt0,rt0,rt37,rt3,rt11,rt38,rt8,rt103,rt3,rt0,rt0,rt120,rt104,rt2,rt105,rt106,rt0,rt63,rt24,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt18,rt6,rt15,rt15,rt15,rt50,rt15,rt15,rt15,rt50,rt15,rt107,rt155,rt78,rt24,rt23],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt0,rt1,rt2,rt5,rt0,rt53,rt2,rt37,rt1,rt58,rt38,rt0,rt103,rt0,rt137,rt1,rt120,rt104,rt1,rt105,rt106,rt5,rt63,rt24,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt15,rt50,rt15,rt15,rt15,rt50,rt15,rt107,rt155,rt78,rt24,rt23],
quote90 11901 108585844240 4767031115 175841686 1485274 0 0 [rt0,rt2,rt0,rt3,rt0,rt550,rt0,(159797580,1651647),rt0,rt551,rt552,rt0,rt553,rt2,rt1,rt0,(168245881,1555141),rt554,(226772231,1126188),(66112565,4175066),rt555,rt5,(213760438,1199688),rt262,rt263] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt11,rt11,rt11,rt183,rt183,rt183,rt264,rt183,rt183,rt183,rt264,rt183,rt556,(139237776,1914560),(141286845,1883694),rt262,rt263],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt0,rt3,rt3,rt1,rt53,rt2,rt37,rt0,rt58,rt38,rt0,rt103,rt0,rt137,rt3,rt120,rt104,rt1,rt105,rt106,rt5,rt63,rt24,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt15,rt50,rt15,rt15,rt15,rt50,rt15,rt107,rt155,rt78,rt24,rt23],
quote90 11901 131112591028 3342587602 202924386 1260898 0 0 [rt1,rt0,rt0,rt2,rt0,rt3,rt3,(245495911,1020422),rt1,rt18,(170307136,1531596),rt11,rt8,rt2,rt8,rt1,rt0,rt0,rt8,(111484250,2422866),(50443121,5514118),rt1,rt0,rt546,rt547] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt3,rt11,rt2,rt168,rt168,rt168,rt8,rt168,rt168,rt168,rt11,rt168,(102332828,2649386),(149240057,1772246),(152102857,1739544),rt546,rt547],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt5,rt0,rt5,rt0,rt53,rt1,rt37,rt0,rt58,rt38,rt430,rt103,rt1,rt137,rt2,rt120,rt104,rt1,rt105,rt106,rt1,rt63,rt24,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt15,rt50,rt15,rt15,rt15,rt50,rt15,rt107,rt155,rt78,rt24,rt23],
quote90 11901 114425954791 3608922774 250671290 991188 0 0 [rt2,rt2,rt0,rt2,rt1,rt2,rt1,rt1,rt8,rt3,(161814484,1628608),rt0,rt2,rt3,rt1,rt11,rt0,rt2,rt0,(105948408,2554898),(48239559,5772494),rt2,rt1,(142074354,1871831),(151591182,1745389)] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt3,rt8,rt2,rt407,rt407,rt407,rt2,rt407,rt407,rt407,rt18,rt407,(97862513,2779011),(148149004,1784709),(150718896,1755353),(142074354,1871831),(151591182,1745389)],
quote90 0 197487554302 0 250671290 991188 0 0 [rt1,rt0,rt5,rt2,rt5,rt5,rt1,rt5,rt1,rt2,rt0,rt5,rt0,rt2,rt5,rt0,rt2,rt1,rt0,(167738300,1560940),(72835240,3779288),rt1,rt1,rt548,rt549] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt1,rt1,rt5,rt5,rt169,rt169,rt169,rt5,rt169,rt169,rt169,rt0,rt169,(147759217,1789161),(160327097,1645598),(166166369,1578896),rt548,rt549],
quote90 11901 109511247610 4630291170 232776488 1092271 0 0 [rt3,rt11,rt3,rt8,rt2,rt0,rt0,(176198864,1482315),rt0,rt1,(127421551,2099644),rt0,rt8,rt1,rt18,rt0,rt8,rt18,rt2,(70993700,3879844),(39315736,7113240),rt1,rt0,(140623525,1893686),(150598621,1756727)] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt513,rt513,rt513,rt408,rt408,rt408,rt513,rt408,rt408,rt408,rt513,rt408,(79758952,3436977),(141980219,1873249),(141980219,1873249),(140623525,1893686),(150598621,1756727)],
quote90 11901 109167477782 4917346062 175841686 1485274 0 0 [rt3,rt0,rt2,rt5,rt0,rt550,rt0,(148798137,1777294),rt0,rt551,rt552,rt0,rt553,rt0,(192693090,1345663),rt0,(148425752,1781548),rt554,(217495153,1178592),(60183551,4601738),rt555,rt5,(210720667,1216859),rt262,rt263] [rt170,rt170,rt170,(102972731,2630831),rt170,rt170,rt170,rt170,rt11,rt11,rt11,rt171,rt171,rt171,rt264,rt171,rt171,rt171,rt264,rt171,rt556,(139237776,1914560),(139277682,1913959),rt262,rt263],
quote90 11901 108685863174 4935875749 172093201 1516330 0 0 [rt2,rt0,rt1,rt3,rt1,(200389864,1281896),rt5,(146930692,1798679),rt3,(146860750,1799732),(90479488,3016926),(233312909,1089241),(102371808,2648255),rt1,(190334211,1365206),rt0,(146608778,1803528),(93041160,2928175),rt2,(59446805,4660001),(29730497,9450868),rt5,(210442001,1218433),rt557,rt558] [rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt172,rt172,rt172,rt559,rt172,rt172,rt172,rt559,rt172,(60313594,4591453),(138984587,1918374),(139093495,1916733),rt557,rt558]]
private theorem success : checkAll pk2_29_29_13_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨16788427290788798,35368311014113116,33381738119913652,46052978689128328,29054392823917996,41199205018359912,42478030002594048,48714199042926328⟩,⟨16788419892451990,29792794036291616,28856282313633700,38852977149222552,25865234386967600,35536637318657564,36227236079907768,42890959703346960⟩,⟨16788419638017542,26086083812116656,23576592249932252,31664665680852728,21940125161931804,29885300985771052,28183690210269408,34919275290930008⟩,⟨14141252171856910,23923832143109276,23576588063273500,29783714184677588,21940120975273052,28037581491242712,28183686023610656,33352855969233912⟩,⟨12757092419130768,23225072392674240,22528213370468936,28660869372471364,21383054879683464,27289403690015872,27135542595226664,32119614732377356⟩,⟨5920322869222527,23050114633921996,19106562090269404,27981394599561500,18273456354580508,26151812359474092,25761397072754700,31062704406507776⟩,⟨2184091733265748,14564344568490226,15339059095153152,26572451391704500,14738236354688722,24836456918785828,21673056947933416,28933201629652920⟩,⟨19931381368,11591927350637060,12783411447379798,23875387636516444,13697765535855708,22411940222904968,21673054746462816,27190087768002580⟩,⟨13333258740,11591920752514432,8483111440986952,17571526828112318,9398252814375830,19877653774160184,18183516506187752,25308343453236876⟩,⟨9197353696,10169596687866358,8483107305081908,16456379699921954,9398248678470786,18394264158696852,18183512370282708,24434127421988380⟩,⟨7697791352,10169595188304014,8483105805519564,16456378200359610,8918543768654419,18394262659134508,18183510870720364,24434125922426036⟩,⟨6389893244,8711715953444301,7857502996522163,15313355325369048,8918542460756311,16936418049876114,16776039067385230,23538057421800892⟩,⟨417101540,8711709980652597,6601639789026314,15313349352577344,7625701358223728,16544759596301942,14227340730148502,23146398968226720⟩]
private theorem credit : claim92 pk2_29_29_13_0 mn introIndices startCap (flat92 50737031328167408) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_13_0 lg 50737031328167408 ≤ 87658916284397977 := by decide +kernel
theorem cert : Cert pk2_29_29_13_0 vx1 87658916284397977 := approve _ lg mn tickets _ success 50737031328167408 qs92 credit amount
theorem total : totalFee pk2_29_29_13_0 87658916284397977 ≤ 91064905585568656 := by decide +kernel
end pk2_29_29_13_0_v
namespace pk2_29_29_16_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,152574416561,688090269,146557261],
![0,0,0,37122724],
vx0,
![18202020611,0,0,1696573332],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,197828056990,4481322076,0],
![5380198281524,238907963021,101289400574,2106526735],
![9700427308194,161157990326,67201558633,0],
![28278927147365,490402319105,0,0],
![26838815956500,193315727646,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx27
  | some i => match i.val with
    | 1 => ![720380425972,55813591463,13372966872,223247253]
    | 3 => ![1385128173865,71114331201,21672617011,148928884]
    | 4 => ![1046209498972,69780839626,17448981052,152590042]
    | 5 => vx27
    | 7 => vx27
    | 9 => ![2085257297479,124746938560,25525445085,485656194]
    | 10 => vx27
    | 12 => ![2893393628689,144592389415,35596513006,349907906]
    | 13 => vx27
    | 15 => ![2589251108449,139062562730,31806261451,374080418]
    | 16 => ![3835527516319,185585957362,47337469869,235976322]
    | 17 => ![2805568362589,130485275293,30020704413,429887234]
    | 18 => vx27
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt1,rt0,rt2,rt2,rt5,rt5,rt232,rt25,rt0,rt233,rt1,(156186146,1692900),rt1,rt1,rt0,(165918610,1581726),rt3,rt1,rt625,rt626,(161629780,1630717),(204692391,1250911),rt465,rt466] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt100,rt100,rt100,rt327,rt100,rt100,rt100,rt327,rt100,rt627,(89263183,3059066),(135293258,1973977),rt465,rt466],
quote90 11901 71113537241 6381427632 250671290 991188 177137567 1474538 [rt0,rt1,rt3,rt0,rt0,rt1,rt2,rt1,rt2,rt0,rt2,rt8,rt2,rt3,rt2,rt0,rt2,rt2,rt3,rt628,rt629,(176244118,1481940),rt1,rt647,rt648] [rt86,rt86,rt86,rt86,rt86,rt86,rt86,rt86,rt3,rt18,(153796973,1720192),rt87,rt87,rt87,rt3,rt87,rt87,rt87,rt8,rt87,rt87,(94949485,2863480),(140977950,1888347),rt647,rt648],
quote90 11901 69780054000 6432732361 229591800 1110261 172762129 1510788 [rt2,rt2,rt0,rt2,rt1,rt1,rt5,rt632,rt2,rt1,(160855393,1639563),rt1,rt0,rt1,rt0,rt1,(193459248,1339315),rt2,rt1,rt633,rt634,(168793061,1548891),rt0,rt649,rt650] [rt57,rt57,rt57,rt57,rt57,rt57,rt57,rt57,rt57,rt57,rt57,rt88,rt88,rt88,rt328,rt88,rt88,rt88,rt328,rt88,rt88,(92056584,2962286),(138085049,1931924),rt649,rt650],
quote90 11901 123366550277 4211176221 211850218 1210478 0 0 [rt0,rt1,rt1,rt2,rt0,rt1,rt1,rt47,rt3,rt3,rt49,rt8,rt143,rt8,rt0,rt1,rt2,rt124,rt0,rt116,rt117,rt2,rt45,rt16,rt17] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt54,rt7,rt7,rt14,rt14,rt14,rt55,rt14,rt14,rt14,rt18,rt14,rt14,rt72,rt32,rt16,rt17],
quote90 11901 123366550277 4061973469 211850218 1210478 0 0 [rt0,rt2,rt2,rt5,rt1,rt5,rt0,rt47,rt1,rt2,rt49,rt0,rt143,rt0,rt1,rt1,rt161,rt124,rt1,rt116,rt117,rt85,rt45,rt16,rt17] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt14,rt14,rt14,rt55,rt14,rt14,rt14,rt55,rt14,rt14,rt72,rt32,rt16,rt17],
quote90 11901 124746126335 4120632867 234178324 1084352 0 0 [rt1,rt0,rt2,rt2,rt1,rt5,rt0,(177259976,1473524),rt0,rt1,(147160005,1796006),rt0,(166623835,1573670),rt2,rt1,rt0,(177118447,1474696),(151436954,1747150),rt1,(71817849,3834842),(38516429,7264744),(164526613,1597627),(206410086,1241208),rt651,rt652] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt246,rt246,rt246,rt118,rt118,rt118,rt467,rt118,rt118,rt118,rt467,rt118,rt118,(89323409,3056979),(136428584,1956876),rt651,rt652],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt1,rt2,rt0,rt0,rt5,rt2,rt47,rt5,rt3,rt49,rt1,rt2,rt646,rt1,rt0,rt3,rt124,rt0,rt116,rt117,rt85,rt45,rt16,rt17] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt14,rt14,rt14,rt55,rt14,rt14,rt14,rt55,rt14,rt14,rt72,rt32,rt16,rt17],
quote90 11901 144591542522 2751475666 202924386 1260898 0 0 [rt1,rt0,rt0,rt2,rt2,rt0,rt2,(247197947,1010808),rt0,rt11,rt0,rt3,rt8,rt2,rt11,rt3,rt2,rt1,rt11,(99409815,2734144),(53314209,5210972),rt2,rt3,rt653,rt654] [rt162,rt162,rt162,rt162,rt162,rt162,rt162,rt162,rt2,rt8,rt8,rt163,rt163,rt163,rt3,rt163,rt163,rt163,rt3,rt163,rt163,(97298111,2795377),(143326576,1852969),rt653,rt654],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt5,rt0,rt1,rt0,rt342,rt5,rt47,rt5,rt0,rt49,rt5,rt143,rt5,rt0,rt2,rt161,rt124,rt0,rt116,rt117,rt85,rt45,rt16,rt17] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt14,rt14,rt14,rt55,rt14,rt14,rt14,rt55,rt14,rt14,rt72,rt32,rt16,rt17],
quote90 11901 139061779088 2432233559 202924386 1260898 0 0 [rt2,rt2,rt0,rt0,rt0,rt0,rt3,(220876755,1159490),rt2,rt8,rt2,rt2,rt1,rt3,rt0,rt0,rt2,rt2,rt3,rt637,rt638,rt0,(212918704,1204443),rt655,(148280695,1783205)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt245,rt245,rt245,rt89,rt89,rt89,rt3,rt89,rt89,rt89,rt2,rt89,rt89,(94702048,2870655),(140730513,1892074),rt655,(148280695,1783205)],
quote90 0 185585169990 0 327800896 720094 0 0 [rt5,rt2,rt1,rt0,rt5,rt5,rt1,rt25,rt1,rt3,rt0,rt5,rt1,rt25,rt0,rt0,rt5,rt0,rt1,rt641,rt642,rt1,(229013220,1113529),rt656,rt657] [rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt2,rt1,rt2,rt91,rt91,rt91,rt2,rt91,rt91,rt91,rt1,rt91,rt91,(105339862,2569412),(151368327,1747934),rt656,rt657],
quote90 11901 130484423601 3773059817 275419236 904204 0 0 [rt2,rt11,rt3,rt11,rt2,rt0,rt2,rt1,rt2,rt1,rt8,rt2,rt18,rt1,rt3,rt2,rt0,rt3,rt8,(84133628,3254214),(51706041,5377622),rt2,rt0,(137487192,1940929),rt2] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt658,rt3,rt658,rt409,rt409,rt409,rt658,rt409,rt409,rt409,rt658,rt409,(77854159,3527359),(91778534,2971920),(139507529,1910496),(137487192,1940929),rt2],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt1,rt1,rt0,rt1,rt5,rt2,rt47,rt25,rt2,rt49,rt5,rt3,rt5,rt511,rt3,rt161,rt3,rt3,rt116,rt117,rt85,rt45,rt16,rt17] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt14,rt14,rt14,rt55,rt14,rt14,rt14,rt55,rt14,rt14,rt72,rt32,rt16,rt17],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt0,rt1,rt1,rt1,rt5,rt5,rt47,rt5,rt1,rt49,rt5,rt143,rt1,rt1,rt0,rt161,rt124,rt3,rt116,rt117,rt85,rt45,rt16,rt17] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt14,rt14,rt14,rt55,rt14,rt14,rt14,rt55,rt14,rt14,rt72,rt32,rt16,rt17]]
private theorem success : checkAll pk2_29_29_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25980873418534792,44560757141859104,42574184247659640,55245424816874312,38246838951663984,50391651146105896,51670476130340040,57906645170672320⟩,⟨25980871209424288,38985245353263912,38048733630605992,48045428466194848,35057685703939892,44729088635629856,45419687396880064,52083411020319248⟩,⟨24398789337275880,33676135941147708,32769043539901044,40857116970821520,31132576451900596,39077752275739840,37376141500238192,44111726580898800⟩,⟨18802997765077228,31518604454165212,32769034518935252,38976160640339336,30279639722513312,37230027946904456,37376132479272400,42545302424895656⟩,⟨17326964837254122,30610338139411680,31217243963291080,37652513833006704,28723849611966556,36296189750225968,36156827591795888,41291428116631872⟩,⟨16215810537880728,30131119857760024,27083523768988468,36772239456925776,23710674855862304,33927402920112780,34490940587399664,40167689951382464⟩,⟨8126457209239503,20233282719621736,23978460028771228,34874773897263392,19695162761143760,32128111257311688,29662061419227100,37558871727186552⟩,⟨7341145758224845,17326511456678688,22144150470994580,32258638296592320,18851168902491068,29143040070042472,29662057120315216,35662896655034988⟩,⟨16376189456,13422609965795520,19183547982008556,29272211382177516,11811375058943406,25233968648549472,25900583709489512,33380709866714620⟩,⟨16066771252,11775665657652644,19183547672590352,28034338262922632,11811374749525202,23587024340406596,25900583400071308,32462902666839344⟩,⟨15966521836,11775665557403228,19183547572340936,28034338162673216,11811374649275786,23587024240157180,25900583299821892,32462902566589928⟩,⟨12630563132,9849931221557336,9970510784049582,26765515196631916,11811371313317082,21898903305505692,21781869466803536,31522147167912732⟩,⟨12528086672,9849931119080876,9970510681573122,19820429272567324,11248925559280910,21325142627603116,21219423712767360,31295640781089564⟩]
private theorem credit : claim92 pk2_29_29_16_0 mn introIndices startCap (flat92 59929487467995808) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_16_0 lg 59929487467995808 ≤ 100073969255349183 := by decide +kernel
theorem cert : Cert pk2_29_29_16_0 vx1 100073969255349183 := approve _ lg mn tickets _ success 59929487467995808 qs92 credit amount
theorem total : totalFee pk2_29_29_16_0 100073969255349183 ≤ 103479958556519862 := by decide +kernel
end pk2_29_29_16_0_v
namespace pk2_29_29_17_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,3418626785,688090269,1880253316],
vx0,
vx0,
![18202020611,149155789776,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,436736020010,797791827,2106526735],
![5380198281524,0,104972930824,0],
![9700427308194,161157990326,67201558633,0],
![28278927147365,683718046750,0,0],
![26838815956500,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx28
  | some i => match i.val with
    | 1 => ![720380425972,55813591464,13372966871,223247253]
    | 3 => ![1385128167495,71114331201,21672617281,148928792]
    | 4 => ![1046209498972,69780839626,17448981156,152590042]
    | 5 => vx28
    | 7 => vx28
    | 9 => ![2085257297479,124746938561,25525445085,485656194]
    | 10 => vx28
    | 12 => ![2893393628689,144592389416,35596513005,349907906]
    | 13 => vx28
    | 15 => ![2589251108449,139062562730,31806261450,374080418]
    | 16 => ![3835527520817,185585957362,47337469869,235976322]
    | 17 => ![2339478001986,131058107515,27895774858,426160082]
    | 18 => vx28
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt0,rt0,rt0,rt1,rt5,rt232,rt25,rt1,rt233,rt5,(156186146,1692900),rt1,rt2,rt1,(165918610,1581726),(141950605,1873695),rt3,rt625,rt626,(161629780,1630717),(204692391,1250911),rt465,rt466] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt100,rt100,rt100,rt327,rt100,rt100,rt100,rt327,rt100,rt627,(89263183,3059066),(135293258,1973977),rt465,rt466],
quote90 11901 71113537241 6381427632 254193488 978808 177137567 1474538 [rt3,rt0,rt3,rt1,rt0,rt1,rt0,(223385494,1145318),rt3,rt2,rt2,rt3,rt1,rt11,rt11,rt0,rt1,rt0,rt2,rt628,rt629,rt0,(213293065,1202328),rt647,rt648] [rt86,rt86,rt86,rt86,rt86,rt86,rt86,rt86,rt8,rt11,rt18,rt87,rt87,rt87,rt3,rt87,rt87,rt87,rt8,rt87,rt87,(94949485,2863480),(140977950,1888347),rt647,rt648],
quote90 11901 69780054000 6432732361 229591800 1110261 172762129 1510788 [rt0,rt0,rt1,rt1,rt5,rt1,rt25,rt632,rt2,rt0,rt2,rt1,(181996430,1434283),rt2,rt2,rt0,rt0,(165408419,1587554),(283484830,875855),rt633,rt634,(168793061,1548891),(208916240,1227052),rt649,rt650] [rt57,rt57,rt57,rt57,rt57,rt57,rt57,rt57,rt57,rt57,rt57,rt88,rt88,rt88,rt328,rt88,rt88,rt88,rt328,rt88,rt88,(92056584,2962286),(138085049,1931924),rt649,rt650],
quote90 11901 123366550277 4211176221 211850218 1210478 0 0 [rt2,rt2,rt0,rt0,rt3,rt0,rt2,rt47,rt2,rt54,rt49,rt8,rt143,rt3,rt3,rt1,rt161,rt124,rt1,rt116,rt117,rt2,rt45,rt16,rt17] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt14,rt14,rt14,rt55,rt14,rt14,rt14,rt11,rt14,rt14,rt72,rt32,rt16,rt17],
quote90 11901 123366550277 4061973469 211850218 1210478 0 0 [rt1,rt0,rt0,rt5,rt2,rt5,rt2,rt47,rt0,rt0,rt49,rt1,rt143,rt2,rt2,rt0,rt161,rt124,rt1,rt116,rt117,rt85,rt45,rt16,rt17] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt14,rt14,rt14,rt55,rt14,rt14,rt14,rt55,rt14,rt14,rt72,rt32,rt16,rt17],
quote90 11901 124746126335 4120632867 234178324 1084352 0 0 [rt3,rt0,rt0,rt2,rt2,(293395844,841020),rt3,(177259976,1473524),rt3,rt0,(147160005,1796006),rt2,(166623835,1573670),rt2,rt1,rt1,(177118447,1474696),(151436954,1747150),rt5,(71817849,3834842),(38516429,7264744),(164526613,1597627),(206410086,1241208),rt651,rt652] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt246,rt246,rt246,rt118,rt118,rt118,rt467,rt118,rt118,rt118,rt467,rt118,rt118,(89323409,3056979),(136428584,1956876),rt651,rt652],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt3,rt2,rt0,rt1,rt1,rt5,rt1,rt47,rt25,rt0,rt49,rt2,rt2,rt1,rt1,rt0,rt161,rt124,rt0,rt116,rt117,rt85,rt45,rt16,rt17] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt14,rt14,rt14,rt55,rt14,rt14,rt14,rt55,rt14,rt14,rt72,rt32,rt16,rt17],
quote90 11901 144591542522 2751475666 202924386 1260898 0 0 [rt1,rt2,rt0,rt1,rt0,rt2,rt0,rt1,rt1,rt3,rt0,rt11,rt18,rt8,rt3,rt5,rt2,rt1,rt11,(99409815,2734144),(53314209,5210972),rt0,rt1,rt653,rt654] [rt162,rt162,rt162,rt162,rt162,rt162,rt162,rt162,rt11,rt2,rt18,rt163,rt163,rt163,rt8,rt163,rt163,rt163,rt2,rt163,rt163,(97298111,2795377),(143326576,1852969),rt653,rt654],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt1,rt1,rt1,rt2,rt342,rt1,rt47,rt5,rt1,rt49,rt5,rt143,rt5,rt2,rt2,rt161,rt124,rt2,rt116,rt117,rt85,rt45,rt16,rt17] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt14,rt14,rt14,rt55,rt14,rt14,rt14,rt55,rt14,rt14,rt72,rt32,rt16,rt17],
quote90 11901 139061779088 2432233559 250671290 991188 0 0 [rt1,rt0,rt0,rt1,rt0,rt0,rt2,rt1,rt3,rt3,rt0,rt1,rt3,rt2,rt0,rt3,rt1,(187721605,1386851),rt2,rt637,rt638,rt2,(212918704,1204443),rt655,rt2] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt245,rt245,rt89,rt89,rt89,rt2,rt89,rt89,rt89,rt640,rt89,rt89,(94702048,2870655),(140730513,1892074),rt655,rt2],
quote90 0 185585169990 0 202924386 1260898 0 0 [rt5,rt1,rt5,rt3,rt1,rt1,rt0,rt5,rt25,rt3,rt0,rt5,rt3,rt25,rt0,rt3,rt1,rt2,rt3,rt641,rt642,(203005931,1260438),(229013220,1113529),rt656,rt657] [rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt0,rt1,rt3,rt91,rt91,rt91,rt2,rt91,rt91,rt91,(226370390,1128457),rt91,rt91,(105339862,2569412),(151368327,1747934),rt656,rt657],
quote90 11901 131057284805 3749645405 202924386 1260898 0 0 [rt2,rt18,rt3,rt3,rt1,rt1,rt1,(193720597,1337150),rt3,rt1,rt8,rt1,rt8,rt2,rt2,rt2,rt8,rt8,rt8,(78311902,3505639),(43171463,6467142),(170115601,1533784),rt2,(136099647,1961830),(147771992,1789015)] [rt331,rt331,rt331,rt331,rt331,rt331,rt331,rt331,rt514,rt514,rt514,rt410,rt410,rt410,rt514,rt410,rt410,rt410,rt514,rt410,(65003583,4248655),(92023633,2963428),(138052097,1932420),(136099647,1961830),(147771992,1789015)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt1,rt0,rt1,rt2,rt5,rt0,rt47,rt5,rt0,rt49,(255696430,973525),rt143,rt1,rt511,rt2,rt161,rt124,rt8,rt116,rt117,rt85,rt45,rt16,rt17] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt14,rt14,rt14,rt55,rt14,rt14,rt14,rt55,rt14,rt14,rt72,rt32,rt16,rt17],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt0,rt2,rt1,rt0,rt5,rt1,rt47,rt1,rt0,rt49,rt1,rt143,rt5,rt1,rt1,rt161,rt124,rt0,rt116,rt117,rt85,rt45,rt16,rt17] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt14,rt14,rt14,rt55,rt14,rt14,rt14,rt55,rt14,rt14,rt72,rt32,rt16,rt17]]
private theorem success : checkAll pk2_29_29_17_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22559353168824096,41139236892148416,39152663997948952,51823904567163624,34825318701953296,46970130896395216,48248955880629344,54485124920961632⟩,⟨22559351154595924,35563725298435552,34627213575777636,44623908411366480,31636165649111528,41307568580801504,41998167342051712,48661890965490896⟩,⟨20977269270426784,30254615874298612,29347523473051956,37435596903972424,27711056385051496,35656232208890740,33954621433389100,40690206514049704⟩,⟨15381480907094660,28097087596182644,29347517660952692,35554643782356772,26858122864530744,33808511088921884,33954615621289836,39123785566913088⟩,⟨13905451079616336,27188824381773888,27795730205653292,34231000075368916,25302335854328772,32874675992588172,32735313834158100,37869914358994088⟩,⟨6800716721469651,26709608264265040,26059445064659860,33350727863430724,20289163262367292,30505891326617692,31069428993904628,36746178357887376⟩,⟨4704946836851704,16811772347233904,20556949656383576,31453263524875732,16273652388756050,28706600884923980,26240551046839448,34137361354798856⟩,⟨3919635386050677,13905001084504342,18722640098820404,28837127924418140,15429658530316920,25721529697868244,26240546748141044,32241386282860772⟩,⟨13047790856,12988472882356710,15762038224938782,25850701625107704,10585482072042152,23070633204907968,22479073952419744,29959200109644804⟩,⟨12738621776,11394796519866668,15762037915769702,24612828506101948,10585481762873072,21538712511338176,22479073643250664,29041392910018656⟩,⟨12634971868,11394796416216760,15762037812119794,24612828402452040,10585481659223164,21538712407688268,22479073539600756,29041392806368748⟩,⟨10279618676,9456732802511194,9439769844403960,23344006417016252,10585479303869972,19968491658324344,20025238868655256,28100638388297068⟩,⟨6823099880,9456729345992398,8406207214240812,17862929737133330,9784907256070120,19467928256290636,18191107647211052,27874128647431568⟩]
private theorem credit : claim92 pk2_29_29_17_0 mn introIndices startCap (flat92 56507967217600576) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_17_0 lg 56507967217600576 ≤ 96652449004689877 := by decide +kernel
theorem cert : Cert pk2_29_29_17_0 vx1 96652449004689877 := approve _ lg mn tickets _ success 56507967217600576 qs92 credit amount
theorem total : totalFee pk2_29_29_17_0 96652449004689877 ≤ 100058438305860556 := by decide +kernel
end pk2_29_29_17_0_v
namespace pk2_29_29_1_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,9367586391,0,138104142],
![0,0,688090269,0],
![0,143206830171,0,1742149175],
![18202020611,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,197828056990,15503673,1040919182],
![10736581498737,379467291437,143581679995,0],
![5401170434309,105684430756,41713651055,0],
![30060597712277,598632277902,0,0],
vx15] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx29
  | some i => match i.val with
    | 1 => ![720380425971,55813587534,13372966795,223247959]
    | 3 => ![1385128167495,71114414082,21672617011,148928792]
    | 4 => ![1046209498971,69780839626,17448981472,152590042]
    | 5 => vx29
    | 7 => vx29
    | 9 => ![2085257297479,124746987999,25525445331,486472684]
    | 10 => vx29
    | 12 => ![2897257564716,143516616646,35644664226,354610578]
    | 13 => vx29
    | 15 => ![2589251108449,139062588019,31806261446,374080418]
    | 16 => ![3835527516319,185585957362,47337469886,235976322]
    | 17 => ![2326673784606,124746987999,28659394081,486472684]
    | 18 => vx29
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt0,rt1,rt3,rt1,rt1,rt232,rt5,rt1,rt233,(264042535,944191),(156186146,1692900),rt5,rt1,rt1,(165918610,1581726),(141950605,1873695),rt2,rt625,rt626,(273864979,909667),(217478456,1178686),rt445,rt446] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt100,rt100,rt100,rt327,rt100,rt100,rt100,rt327,rt100,rt627,rt8,(143744303,1846676),rt445,rt446],
quote90 11901 71113537241 6381427632 202924386 1260898 177137567 1474538 [rt1,rt1,rt0,rt0,rt0,rt2,rt1,rt1,rt2,rt3,rt0,rt11,rt0,rt11,rt3,rt1,rt2,(189808617,1369560),rt2,rt628,rt629,rt2,rt0,rt630,rt631] [rt86,rt86,rt86,rt86,rt86,rt86,rt86,rt86,rt11,rt2,rt11,rt87,rt87,rt87,rt2,rt87,rt87,rt87,rt3,rt87,rt87,(120165993,2238993),(149428995,1770087),rt630,rt631],
quote90 11901 69780054000 6432732361 170456489 1529890 172762129 1510788 [rt2,rt1,rt2,rt0,rt5,rt5,rt5,rt632,rt1,rt0,(160855393,1639563),rt2,rt0,rt0,rt1,rt1,rt0,rt2,rt1,rt633,rt634,rt1,rt1,rt635,rt636] [rt57,rt57,rt57,rt57,rt57,rt57,rt57,rt57,rt57,rt57,rt57,rt88,rt88,rt88,rt328,rt88,rt88,rt88,rt328,rt88,rt88,(117965100,2281262),(146536094,1804623),rt635,rt636],
quote90 11901 123366550277 4211176221 202924386 1260898 0 0 [rt0,rt0,rt0,rt0,rt2,rt0,rt3,rt47,rt2,rt2,rt49,rt3,rt2,rt11,rt1,rt1,rt2,rt3,rt0,rt116,rt117,rt1,rt2,rt22,rt20] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt18,rt7,rt7,rt14,rt14,rt14,rt11,rt14,rt14,rt14,rt55,rt14,rt14,rt140,rt34,rt22,rt20],
quote90 11901 123366550277 4061973469 202924386 1260898 0 0 [rt0,rt1,rt1,rt5,rt0,rt5,rt2,rt47,rt0,rt2,rt3,rt0,rt143,rt0,rt1,rt1,rt161,rt124,rt0,rt116,rt117,rt1,rt79,rt22,rt20] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt14,rt14,rt14,rt55,rt14,rt14,rt14,rt55,rt14,rt14,rt140,rt34,rt22,rt20],
quote90 11901 124746126335 4120632867 234178324 1084352 0 0 [rt0,rt0,rt1,rt1,rt1,rt1,rt1,(177259976,1473524),rt2,rt0,rt2,rt1,(166623835,1573670),rt2,rt2,rt0,(177118447,1474696),(151436954,1747150),(259539893,960016),(71817849,3834842),(38516429,7264744),(276564614,900178),(219196152,1168983),(143793899,1845929),(152504191,1734959)] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt246,rt246,rt246,rt118,rt118,rt118,rt467,rt118,rt118,rt118,rt467,rt118,rt118,(115219241,2333999),(144879629,1829575),(143793899,1845929),(152504191,1734959)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt2,rt0,rt0,rt3,rt5,rt2,rt47,rt5,rt8,rt49,rt0,rt143,rt5,rt1,rt1,rt161,rt124,rt1,rt116,rt117,rt1,rt79,rt22,rt20] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt14,rt14,rt14,rt55,rt14,rt14,rt14,rt55,rt14,rt14,rt140,rt34,rt22,rt20],
quote90 11901 143515746736 2798654093 250671290 991188 0 0 [rt1,rt0,rt0,rt0,rt2,rt0,rt2,rt1,rt0,rt3,rt1,rt2,rt3,rt8,rt8,rt0,rt0,rt0,rt2,(99541737,2730319),(53384960,5204045),rt0,rt0,(146211214,1809516),(154157959,1716068)] [rt332,rt332,rt332,rt332,rt332,rt332,rt332,rt332,rt3,rt8,rt18,rt333,rt333,rt333,rt8,rt333,rt333,rt333,rt2,rt333,rt333,(121343812,2216372),(151810601,1742882),(146211214,1809516),(154157959,1716068)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt3,rt5,rt0,rt1,rt2,rt342,rt1,rt47,rt1,rt0,rt49,rt1,rt143,rt1,rt1,rt1,rt161,rt124,rt1,rt116,rt117,rt5,rt79,rt22,rt20] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt14,rt14,rt14,rt55,rt14,rt14,rt14,rt55,rt14,rt14,rt140,rt34,rt22,rt20],
quote90 11901 139061779088 2432233559 291800491 846627 0 0 [rt3,rt2,rt0,rt1,rt1,rt0,rt1,(220876755,1159490),rt2,rt3,rt0,rt2,rt2,rt11,rt2,rt3,rt1,(187721605,1386851),rt0,rt637,rt638,rt2,(225704769,1132217),rt639,(153530655,1723234)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt245,rt245,rt245,rt89,rt89,rt89,rt640,rt89,rt89,rt89,rt640,rt89,rt89,(119890471,2244284),(149181558,1772914),rt639,(153530655,1723234)],
quote90 0 185585169990 0 202924386 1260898 0 0 [rt5,rt2,rt5,rt1,rt5,rt1,rt0,rt1,rt5,rt1,rt0,rt1,rt3,rt5,rt0,rt5,rt2,rt1,rt2,rt641,rt642,rt5,(241799286,1041303),rt643,rt644] [rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt2,rt1,rt3,rt91,rt91,rt91,rt0,rt91,rt91,rt91,(226370390,1128457),rt91,rt91,(131248378,2034907),(159819372,1651398),rt643,rt644],
quote90 11901 124746126335 4007599799 250671290 991188 0 0 [rt3,rt11,rt3,rt18,rt2,rt1,rt2,(199023511,1293216),rt0,rt1,rt18,rt0,rt2,rt0,rt8,rt2,rt2,rt3,rt11,rt257,(42937003,6503196),rt0,(222443767,1150638),(144512593,1835103),(152995874,1729343)] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,(136670209,1953236),(136670209,1953236),(136670209,1953236),rt334,rt334,rt334,(137739407,1937130),rt334,rt334,rt334,(137739407,1937130),rt334,rt334,(115219241,2333999),(147026169,1797535),(144512593,1835103),(152995874,1729343)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt0,rt0,rt25,rt0,rt5,rt2,rt47,rt5,rt0,rt49,rt5,rt3,rt646,rt511,rt1,rt161,rt124,rt2,rt116,rt117,rt1,rt79,rt22,rt20] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt14,rt14,rt14,rt55,rt14,rt14,rt14,rt55,rt14,rt14,rt140,rt34,rt22,rt20],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt1,rt0,rt3,rt1,rt1,rt5,rt47,rt25,rt3,rt49,rt5,rt3,rt646,rt0,rt3,rt161,rt124,rt3,rt116,rt117,rt5,rt79,rt22,rt20] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt14,rt14,rt14,rt55,rt14,rt14,rt14,rt55,rt14,rt14,rt140,rt34,rt22,rt20]]
private theorem success : checkAll pk2_29_29_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22559359064731136,41139242788055456,39152669893855992,51823910463070664,34825324597860336,46970136792302256,48248961776536384,54485130816868672⟩,⟨22559347695770788,35563721839610416,34627210116952500,44623904952541344,31636162190286392,41307565121976368,41998163883226576,48661887506665760⟩,⟨20977265775078928,30254612378950756,29347519977704100,37435593408624568,27711052889703640,35656228713542884,33954617938041244,40690203018701848⟩,⟨15381479309198322,28097085998286300,29347516063056348,35554642184460428,26858121266634408,33808509491025540,33954614023393492,39123783969016752⟩,⟨13905451311808226,27188824613965776,27795730437845180,34231000307560804,25302336086520660,32874676224780060,32735314066349988,37869914591185984⟩,⟨6800716722615408,26709608265410812,26059445065805676,33350727864576540,20289163263513076,30505891327763512,31069428995050436,36746178359033208⟩,⟨4731043211958094,16803528386598788,20556950578221252,31453264446713408,16273653310592552,28706601806761684,26240551968677124,34137362276636552⟩,⟨3945992931225007,13905000299023966,18716049730674756,28837127138936488,15429657744835250,25721528912386328,26240545962659392,32241385497379140⟩,⟨12605143648,12944194854539010,15762037782291558,25850701182460736,10585481629394944,23070632762260760,22479073509772516,29959199666997600⟩,⟨11818806840,11355950847417494,15762036995954750,24612827586287220,10585480843058136,21538711591523240,22479072723435708,29041391990203724⟩,⟨11718008152,11355950746618806,15762036895156062,24612827485488532,10585480742259448,21538711490724552,22479072622637020,29041391889405036⟩,⟨6322686404,9456728845578922,9439765887471686,23344002460084096,10585475346937700,19968487701392072,20025234911722984,28100634431364796⟩,⟨4852982152,9456727375874670,8406205244123084,17862927767015602,9784905285952392,19467926286172908,18191105677093324,27874126677313844⟩]
private theorem credit : claim92 pk2_29_29_1_0 mn introIndices startCap (flat92 56507976022104544) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_1_0 lg 56507976022104544 ≤ 98576560533792562 := by decide +kernel
theorem cert : Cert pk2_29_29_1_0 vx1 98576560533792562 := approve _ lg mn tickets _ success 56507976022104544 qs92 credit amount
theorem total : totalFee pk2_29_29_1_0 98576560533792562 ≤ 101982549834963241 := by decide +kernel
end pk2_29_29_1_0_v
namespace pk2_29_29_20_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,14488386294,0,219329304],
vx0,
![0,168399330674,0,1922870484],
![414596831171,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![40522347974,223827709521,504993143,1794470927],
![5554534737650,197375716120,107943319236,0],
![37979354455558,166066306029,67201558633,0],
![0,664029025010,0,0],
vx39] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx30
  | some i => match i.val with
    | 1 => ![720380390364,55813538277,13372966851,223247340]
    | 3 => ![1387723429491,71147817339,21622314360,148836882]
    | 4 => ![1049135779372,69641499644,17402803371,152972630]
    | 5 => vx30
    | 7 => vx30
    | 9 => ![1328604353087,108586683690,24158995941,556382268]
    | 10 => vx30
    | 12 => ![2309426826146,130464065590,33947063339,377792010]
    | 13 => vx30
    | 15 => ![2038008651167,131113373950,30564625859,374080418]
    | 16 => ![3213701713007,175293335640,45216218146,245276626]
    | 17 => ![1971073045939,114426773889,29730468706,485656194]
    | 18 => vx30
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt1,rt2,rt1,rt203,rt1,rt204,rt2,rt3,rt205,(229853714,1108781),(135450224,1971613),rt0,(187512237,1388585),rt2,(144435095,1836271),(123104652,2182553),rt2,(58565421,4729703),(32052405,8754754),(160598441,1642498),(204172214,1253850),rt659,rt660] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt130,rt130,rt130,rt21,rt130,rt130,rt130,rt21,rt130,(48261537,5769884),(88920978,3070922),(134949443,1979156),rt659,rt660],
quote90 11901 71147024438 6380139238 202924386 1260898 177247445 1473628 [rt2,rt2,rt1,rt2,rt0,rt1,rt1,rt1,rt0,rt2,rt468,rt11,rt0,rt8,rt2,rt2,(200173930,1283685),rt2,rt3,(81166374,3375268),(44272118,6302033),(175269834,1490012),rt1,rt661,rt662] [rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt3,rt11,rt8,rt131,rt131,rt131,rt3,rt131,rt131,rt131,rt11,rt131,(66660848,4140929),(94571216,2875165),(140599681,1894045),rt661,rt662],
quote90 11901 69640713468 6438093379 202924386 1260898 172304923 1514576 [rt0,rt1,rt0,rt2,rt5,rt1,rt1,rt469,rt1,rt470,rt471,rt1,rt3,rt1,rt0,rt0,(171663721,1519888),(146773136,1801052),rt1,(69606070,3957554),(38072240,7350611),(167826055,1559937),rt0,rt663,rt664] [rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt132,rt132,rt132,rt46,rt132,rt132,rt132,rt46,rt132,(57325646,4837368),(91681140,2975294),(137709605,1937579),rt663,rt664],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt3,rt2,rt0,rt2,rt0,rt0,rt0,rt37,rt2,rt8,rt38,rt8,rt156,rt3,rt0,rt0,rt166,rt157,rt0,rt158,rt159,rt85,rt45,rt16,rt17] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt18,rt6,rt54,rt26,rt26,rt26,rt6,rt26,rt26,rt26,rt18,rt26,rt160,rt72,rt32,rt16,rt17],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt0,rt1,rt0,rt1,rt1,rt53,rt0,rt37,rt1,rt58,rt38,rt1,rt156,rt2,rt208,rt2,rt166,rt157,rt1,rt158,rt159,rt85,rt45,rt16,rt17] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt26,rt26,rt26,rt6,rt26,rt26,rt26,rt6,rt26,rt160,rt72,rt32,rt16,rt17],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt1,rt3,rt1,rt0,rt1,rt340,rt2,rt229,rt0,rt230,rt231,rt1,(138086271,1931905),rt2,rt0,rt2,(163236424,1612365),(125500438,2136541),(239197920,1055998),(66188974,4170308),(32661748,8590684),(161330039,1634141),(207055734,1237561),rt665,rt666] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt101,rt101,rt101,rt133,rt133,rt133,rt463,rt133,rt133,rt133,rt463,rt133,(49179030,5660932),rt72,(136855331,1950447),rt665,rt666],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt3,rt2,rt0,rt3,rt53,rt1,rt37,rt0,rt3,rt38,rt2,rt156,rt3,rt208,rt0,rt3,rt157,rt0,rt158,rt159,rt85,rt45,rt16,rt17] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt26,rt26,rt26,rt6,rt26,rt26,rt26,rt6,rt26,rt160,rt72,rt32,rt16,rt17],
quote90 11901 130463277467 3371062888 202924386 1260898 0 0 [rt3,rt3,rt2,rt3,rt1,rt3,rt3,rt1,rt1,rt3,(162980009,1615294),rt8,rt3,rt8,rt18,rt0,rt1,(196114007,1317321),rt3,(93005596,2929407),(50621582,5494830),rt2,rt0,(137829879,1935767),(148955704,1775494)] [rt335,rt335,rt335,rt335,rt335,rt335,rt335,rt335,rt2,rt18,rt2,rt411,rt411,rt411,rt8,rt411,rt411,rt411,rt3,rt411,(76221282,3604838),(97531022,2788623),(143559486,1849460),(137829879,1935767),(148955704,1775494)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt2,rt5,rt1,rt1,rt2,rt53,rt1,rt37,rt1,rt58,rt38,rt624,rt156,rt0,rt208,rt2,rt166,rt157,rt1,rt158,rt159,rt85,rt45,rt16,rt17] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt26,rt26,rt26,rt6,rt26,rt26,rt26,rt6,rt26,rt160,rt72,rt32,rt16,rt17],
quote90 11901 131112591028 2811913319 250671290 991188 0 0 [rt2,rt3,rt2,rt0,rt0,rt0,rt1,rt0,rt8,rt3,(143825587,1845452),rt0,rt0,rt3,rt2,rt8,rt0,rt0,rt2,(83738644,3270328),(45651646,6106698),rt0,rt1,(137021871,1947939),(148402917,1781808)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt3,rt3,rt2,rt412,rt412,rt412,rt3,rt412,rt412,rt412,rt2,rt412,(68738013,4011601),(95214284,2855802),(141242748,1884358),(137021871,1947939),(148402917,1781808)],
quote90 0 175292553130 0 250671290 991188 0 0 [rt1,rt1,rt0,rt1,rt5,rt5,rt0,rt5,rt0,rt0,rt3,rt0,rt0,rt0,rt5,rt0,rt1,rt2,rt1,(123879992,2167662),(67179754,4108621),(202773501,1262148),(228876689,1114300),(140521895,1895217),(150797404,1754456)] [rt226,rt226,rt226,rt226,rt226,rt226,rt226,rt226,rt226,rt226,rt1,rt413,rt413,rt413,rt1,rt413,rt413,rt413,rt1,rt413,(101153040,2683596),(105249621,2571564),(151278086,1748965),(140521895,1895217),(150797404,1754456)],
quote90 11901 114425954791 4429413578 202924386 1260898 0 0 [rt11,rt11,rt3,rt8,rt0,rt3,rt2,rt1,rt0,rt2,rt3,rt3,rt18,rt1,rt11,rt2,rt8,rt3,rt3,(81453283,3363563),(44425990,6280245),rt0,rt2,(136822604,1950940),(148266592,1783366)] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt667,rt667,rt667,rt414,rt414,rt414,rt3,rt414,rt414,rt414,rt667,rt414,(66892533,4126504),(91231845,2990860),(140671408,1892964),(136822604,1950940),(148266592,1783366)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt0,rt1,rt5,rt2,rt53,rt0,rt37,rt0,rt58,rt38,rt2,rt156,rt2,rt208,rt0,rt166,rt157,(208932435,1226960),rt158,rt159,rt85,rt45,rt16,rt17] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt26,rt26,rt26,rt6,rt26,rt26,rt26,rt6,rt26,rt160,rt72,rt32,rt16,rt17],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt1,rt2,rt0,rt5,rt53,rt1,rt37,rt2,rt58,rt38,rt624,rt156,rt0,rt208,rt0,rt166,rt157,rt1,rt158,rt159,rt85,rt45,rt16,rt17] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt26,rt26,rt26,rt6,rt26,rt26,rt26,rt6,rt26,rt160,rt72,rt32,rt16,rt17]]
private theorem success : checkAll pk2_29_29_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19634235708420600,38214119431744920,36227546537545464,48898787106760136,31900201241549804,44045013435991720,45323838420225856,51560007460558144⟩,⟨19634233364377592,32638607508217224,31702095785559304,41698790621148160,28711047858893200,38382450790583168,39073049551833376,45736773175272568⟩,⟨19634232534074256,28931896708173376,26422405145988968,34510478576909436,24785938057988520,32731113881827796,31029503106326116,37765088186986720⟩,⟨16987063471742960,26769643442995328,26422399363159552,32629525484563636,24785932275159104,30883392791128776,31029497323496700,36198667269119952⟩,⟨15602902193908980,26070882167452464,25374023145247160,31506679147249576,24228864654461684,30135213464794112,29981352370004876,34965424507155576⟩,⟨7468027707738445,25859845407776548,24152632638072964,30827204136518020,19826174251944032,29008723054308172,28607206609711188,33908513943464336⟩,⟨6397284913024057,17646823080861082,19385597319216244,29407953446687884,15967652071648366,27682267191798388,24518867220945904,31779011902665472⟩,⟨5135460178622430,14945883782759734,17576246777199954,27001652260842096,15887813283596070,24869666061323524,24518865991113120,30035899012652928⟩,⟨2420884695621931,12336132091693294,15088088602213310,24590497709954484,9390634982248928,21834214461022704,21311007288160636,28154160440738712⟩,⟨10593588156,11119536911908322,15088088194952430,23424557534872604,9390634574988048,20307394485814124,21311006880899756,27314509339909968⟩,⟨10389912720,11119536708232886,15088087991276994,23424557331197168,9390634371312612,20307394282138688,21311006677224320,27314509136234532⟩,⟨8455165716,9134636857094394,7967822230596333,22229467134433636,9390632436565608,18742402290245288,17358446211996224,26453865240580476⟩,⟨8352761924,9134636754690602,7967822128192541,17102450530121222,8943459763618964,18284889548167644,16911273539049580,26252703323598260⟩]
private theorem credit : claim92 pk2_29_29_20_0 mn introIndices startCap (flat92 53582839429856192) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_20_0 lg 53582839429856192 ≤ 90859153504253473 := by decide +kernel
theorem cert : Cert pk2_29_29_20_0 vx1 90859153504253473 := approve _ lg mn tickets _ success 53582839429856192 qs92 credit amount
theorem total : totalFee pk2_29_29_20_0 90859153504253473 ≤ 94265142805424152 := by decide +kernel
end pk2_29_29_20_0_v
namespace pk2_29_29_21_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,9417748344,0,167318016],
vx0,
![0,0,0,1974881773],
![414596831171,173469968624,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![40522347974,223827709521,108448312378,1794470927],
![5554534737651,197375716120,0,0],
![9780695866454,173786948742,67201558633,0],
![28198658589105,477791640957,0,0],
![26838815956501,178516741340,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1285410483144,108736174744,21185678107,553960274]
  | some i => match i.val with
    | 1 => ![720380390364,55813538277,13372966852,223247340]
    | 3 => ![1387723429489,71147817339,21622314332,148836882]
    | 4 => ![1049135779370,69641499644,17402803372,152972630]
    | 5 => vx43
    | 7 => vx43
    | 9 => ![1328604353085,108586873174,24158995942,556382267]
    | 10 => vx43
    | 12 => ![2614125223144,131113404378,37744241827,374080514]
    | 13 => vx43
    | 15 => ![2405879111659,121350185879,35149061167,429887234]
    | 16 => ![4066650523144,197488346310,55845743767,206168050]
    | 17 => ![1694050247565,109512036850,25844697930,541398530]
    | 18 => ![1310236916144,109290277116,21495068167,544988818]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt1,rt2,rt3,rt2,rt203,rt1,rt204,rt0,rt227,rt205,rt1,(135450224,1971613),rt0,(187512237,1388585),rt2,(144435095,1836271),(123104652,2182553),rt0,(58565421,4729703),(32052405,8754754),(160598441,1642498),(204172214,1253850),rt659,rt660] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt130,rt130,rt130,rt21,rt130,rt130,rt130,rt21,rt130,(48261537,5769884),(88920978,3070922),(134949443,1979156),rt659,rt660],
quote90 11901 71147024438 6380139238 250671290 991188 177247445 1473628 [rt0,rt2,rt0,rt0,rt2,rt2,rt0,rt1,rt3,rt3,rt468,rt2,rt2,rt11,rt11,rt0,rt0,rt2,rt8,(81166374,3375268),(44272118,6302033),(175269834,1490012),rt1,rt661,rt662] [rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt3,rt8,rt8,rt131,rt131,rt131,rt11,rt131,rt131,rt131,rt8,rt131,(66660848,4140929),(94571216,2875165),(140599681,1894045),rt661,rt662],
quote90 11901 69640713468 6438093379 202924386 1260898 172304923 1514576 [rt2,rt2,rt1,rt0,rt5,rt5,rt1,rt469,rt0,rt470,rt471,rt0,(161492306,1632288),rt2,rt2,rt3,(171663721,1519888),(146773136,1801052),(251546830,988110),(69606070,3957554),(38072240,7350611),(167826055,1559937),(208348210,1230260),rt663,rt664] [rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt132,rt132,rt132,rt46,rt132,rt132,rt132,rt46,rt132,(57325646,4837368),(91681140,2975294),(137709605,1937579),rt663,rt664],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt0,rt0,rt0,rt0,rt1,rt0,rt3,rt37,rt3,rt58,rt38,rt11,rt156,rt3,rt2,rt1,rt166,rt157,rt1,rt158,rt159,rt85,rt45,rt16,rt17] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt26,rt26,rt26,rt6,rt26,rt26,rt26,rt6,rt26,rt160,rt72,rt32,rt16,rt17],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt0,rt0,rt2,rt1,rt2,rt53,rt0,rt37,rt0,rt58,rt38,rt2,rt156,rt2,rt2,rt1,rt166,rt157,rt2,rt158,rt159,rt85,rt1,rt16,rt17] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt26,rt26,rt26,rt6,rt26,rt26,rt26,rt6,rt26,rt160,rt72,rt32,rt16,rt17],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt1,rt0,rt2,rt0,rt2,rt1,rt0,rt229,rt2,rt230,rt231,rt1,(138086271,1931905),rt2,rt1,rt1,(163236424,1612365),(125500438,2136541),(239197920,1055998),(66188974,4170308),(32661748,8590684),(161330039,1634141),(207055734,1237561),rt665,rt666] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt101,rt101,rt101,rt133,rt133,rt133,rt463,rt133,rt133,rt133,rt463,rt133,(49179030,5660932),rt72,(136855331,1950447),rt665,rt666],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt0,rt2,rt0,rt0,rt53,rt0,rt37,rt1,rt58,rt38,rt1,rt156,rt0,rt208,rt0,rt166,rt157,rt2,rt158,rt159,rt85,rt45,rt16,rt17] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt26,rt26,rt26,rt6,rt26,rt26,rt26,rt6,rt26,rt160,rt72,rt32,rt16,rt17],
quote90 11901 131112591028 3342587602 327800896 720094 0 0 [rt0,rt1,rt1,rt2,rt0,rt1,rt2,rt1,rt3,rt2,rt0,rt18,rt3,rt3,rt3,rt3,rt3,rt2,rt11,(103408824,2618185),(56200912,4936622),(189591940,1371355),rt0,(138736963,1922104),(149576271,1768405)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt3,rt11,rt18,rt415,rt415,rt415,rt8,rt415,rt415,rt415,rt3,rt415,(84622118,3234285),(97762816,2781902),(146160294,1810283),(138736963,1922104),(149576271,1768405)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt2,rt1,rt2,rt1,rt1,rt53,rt1,rt37,rt1,rt58,rt38,rt1,rt156,rt3,rt208,rt2,rt166,rt157,rt2,rt158,rt159,rt85,rt45,rt16,rt17] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt26,rt26,rt26,rt6,rt26,rt26,rt26,rt6,rt26,rt160,rt72,rt32,rt16,rt17],
quote90 11901 121349343159 3278238632 250671290 991188 0 0 [rt0,rt0,rt2,rt0,rt1,rt2,rt1,(223976337,1141981),rt8,rt3,rt2,rt1,rt2,rt8,rt2,rt3,rt1,rt1,rt2,(96298741,2824356),(52387721,5303946),(185013696,1409285),(218444402,1173229),rt16,(149152144,1773250)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt3,rt8,rt416,rt416,rt416,rt3,rt416,rt416,rt416,rt3,rt416,(78880569,3478656),(94194011,2888234),(144382773,1837059),rt16,(149152144,1773250)],
quote90 0 197487554302 0 202924386 1260898 0 0 [rt1,rt1,rt5,rt0,rt5,rt5,rt5,rt5,rt0,rt1,rt1,rt5,rt0,rt0,rt5,rt3,rt0,rt0,rt2,(153001980,1729273),(82798096,3308699),(221525400,1155826),(239891741,1052079),(143061113,1856967),(152534571,1734612)] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt1,rt5,rt5,rt417,rt417,rt417,rt5,rt417,rt417,rt417,rt0,rt417,(124669689,2152496),(112530118,2397922),(158558583,1665800),(143061113,1856967),(152534571,1734612)],
quote90 11901 109511247610 4630291170 227389293 1122702 0 0 [rt3,rt3,rt8,rt3,rt1,rt0,rt0,(179477010,1455156),rt1,rt3,(119551886,2250787),rt2,rt18,rt1,rt3,rt0,rt3,rt8,rt3,(70807335,3890021),(39353427,7106470),(169364290,1542366),rt2,(135997911,1963363),(147702391,1789811)] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt515,rt515,rt515,rt418,rt418,rt418,rt515,rt418,rt418,rt418,rt515,rt418,(59254739,4675190),(89129091,3063711),(138009921,1933055),(135997911,1963363),(147702391,1789811)],
quote90 11901 109289492080 4912651672 175870705 1485034 0 0 [rt0,rt2,rt0,rt5,rt2,(204788489,1250368),rt0,(149271244,1771889),rt2,(150084393,1762601),(92465543,2948118),rt2,(136631304,1953822),rt0,(188553187,1379961),rt1,(145236908,1824193),(124178083,2161937),(212822392,1204987),(58890540,4703992),(32325421,8681242),(160926233,1638754),(204295186,1253155),(134855303,1980574),(146920694,1798829)] [rt191,rt191,rt191,rt191,rt191,rt191,rt191,rt191,rt191,rt191,rt191,rt419,rt419,rt419,rt191,rt419,rt419,rt419,rt191,rt419,(48672619,5721068),(89002258,3068106),(135030723,1977932),(134855303,1980574),(146920694,1798829)],
quote90 11901 108735383403 4933970503 172538294 1512642 0 0 [rt2,rt1,rt3,rt1,rt5,(200908142,1277602),rt1,(147122705,1796432),rt0,rt2,(90713499,3008819),(227802949,1120365),(134664695,1983446),rt0,(185839244,1402446),rt1,(143146438,1855682),(122390721,2196265),rt3,(58042897,4774074),(31870824,8806482),(160380428,1644989),(203974575,1254966),(134781395,1981688),(146870131,1799591)] [rt192,rt192,rt192,rt192,rt192,rt192,rt192,rt192,rt192,rt192,rt192,rt420,rt420,rt420,rt192,rt420,rt420,rt420,rt192,rt420,(47988129,5802351),(88790347,3075447),(134818812,1981124),(134781395,1981688),(146870131,1799591)]]
private theorem success : checkAll pk2_29_29_21_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨16788422075357678,35368305798681996,33381732904482532,46052973473697208,29054387608486876,41199199802928792,42478024787162928,48714193827495208⟩,⟨16788419745888318,29792793889727952,28856282167070028,38852977002658880,25865234240403928,35536637172093892,36227235933344096,42890959556783288⟩,⟨16788418915326134,26086083089425256,23576591527240844,31664664958161320,21940124439240396,29885300263079656,28183689487578000,34919274568238600⟩,⟨14141249854366396,23923829825618764,23576585745782984,29783711867187072,21940118657782536,28037579173752200,28183683706120140,33352853651743396⟩,⟨12757088577826952,23225068551370432,22528209529165120,28660865531167548,21383051038379652,27289399848712060,27135538753922848,32119610891073540⟩,⟨2611188432815534,23014030927625196,21306818157921584,27981389656366640,17599136631722426,26162908574156756,25761392129559812,31062699463312924⟩,⟨2611186849528950,14562654950544264,15965208081747556,26562142722011072,14072559001634216,24836456467121540,21673056496269096,28933201177988628⟩,⟨18809891764,11693185379004590,13394064143181314,24017887477878008,13843158180387772,22252114577305368,21673053624973192,27190086646512976⟩,⟨8897287404,11693175466400230,8822497888172069,17477008716197092,9617159692341604,19589464587811244,18300945496618536,25308339017265540⟩,⟨5227110704,10258427431915208,8822494217995369,16415101876937570,9617156022164904,18185125917579728,18300941826441836,24448532461119880⟩,⟨4404698384,10258426609502888,8822493395583049,16415101054525250,9617155199752584,18185125095167408,18300941004029516,24448531638707560⟩,⟨3684414308,8716265595921865,7864575148227628,15326649585931278,8938852191457680,16956848970295892,16803423655271000,23567232960305304⟩,⟨2241179468,8716264152687025,6610386231188882,15326648142696438,7640557240012871,16564438794948000,14250941230022286,23174822784957416⟩]
private theorem credit : claim92 pk2_29_29_21_0 mn introIndices startCap (flat92 50737025797670760) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_21_0 lg 50737025797670760 ≤ 88013339872237057 := by decide +kernel
theorem cert : Cert pk2_29_29_21_0 vx1 88013339872237057 := approve _ lg mn tickets _ success 50737025797670760 qs92 credit amount
theorem total : totalFee pk2_29_29_21_0 88013339872237057 ≤ 91419329173407736 := by decide +kernel
end pk2_29_29_21_0_v
namespace pk2_29_29_24_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,96280333035,4823686766,144560535],
vx0,
![0,0,0,1372818278],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,258102182424,139461559010,341679852],
![7526473961048,309737016346,0,1062113834],
![35851280796645,94364683915,29375125775,0],
![0,482386530282,0,0],
![26838815956500,193315727646,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx31
  | some i => match i.val with
    | 1 => ![720380425973,55813571758,13372966690,223247959]
    | 3 => ![1192435681973,68610801930,25407562233,156401479]
    | 4 => ![965260783973,67742778465,18726410010,165374789]
    | 5 => vx31
    | 7 => vx31
    | 9 => ![1971971328768,124746940689,26752709504,486665404]
    | 10 => vx31
    | 12 => ![2737932764437,146608272965,36860931904,341095659]
    | 13 => vx31
    | 15 => ![2341167905664,134524574628,33697601967,410624224]
    | 16 => ![3514156647012,189525539661,54180753727,258156402]
    | 17 => ![2933860129740,130485232093,28456214509,442037584]
    | 18 => vx31
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt1,rt1,rt8,rt5,rt5,rt232,rt1,(223767685,1143160),rt233,rt5,(154744287,1709371),rt1,rt0,rt0,rt3,rt526,rt3,rt527,rt528,rt1,rt1,rt465,rt466] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt96,rt96,rt96,rt27,rt96,rt96,rt96,rt27,rt96,rt529,rt8,(135293258,1973977),rt465,rt466],
quote90 11901 68609985757 6477749825 202924386 1260898 168825088 1548525 [rt1,rt0,rt0,rt1,rt1,rt1,rt0,(249322609,998806),rt2,rt8,(171174807,1523938),rt3,rt0,rt8,rt3,rt2,rt0,rt0,rt3,rt530,rt531,rt1,(217163474,1180465),(136355873,1957971),(147947286,1787013)] [rt184,rt184,rt184,rt184,rt184,rt184,rt184,rt184,rt184,rt184,rt11,rt80,rt80,rt80,rt3,rt80,rt80,rt80,rt54,rt80,rt80,(118722698,2266712),(143536132,1849812),(136355873,1957971),(147947286,1787013)],
quote90 11901 67741991528 6511145227 235774487 1075336 165795388 1583134 [rt0,rt3,rt2,rt3,rt1,rt5,rt5,(202925723,1260891),rt2,rt1,(155142714,1704819),rt0,rt2,rt2,rt2,rt0,rt0,(158270141,1669095),rt25,(93273915,2920111),(40254380,6944631),rt1,(210240000,1219574),(135679577,1968158),(147484608,1792298)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt167,rt167,rt167,rt3,rt167,rt167,rt167,rt3,rt167,(81663159,3355001),(118396432,2272978),(138960000,1918744),(135679577,1968158),(147484608,1792298)],
quote90 11901 123366550277 4211176221 211850218 1210478 0 0 [rt5,rt1,rt2,rt2,rt2,rt1,rt2,rt47,rt2,rt3,rt49,rt3,rt141,rt8,rt2,rt0,rt2,rt119,rt2,rt48,rt110,rt0,rt45,rt16,rt17] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt9,rt9,rt9,rt7,rt9,rt9,rt9,rt7,rt9,rt111,rt140,rt32,rt16,rt17],
quote90 11901 123366550277 4061973469 211850218 1210478 0 0 [rt2,rt0,rt1,rt5,rt1,rt5,rt2,rt47,rt0,rt0,rt49,rt0,rt141,rt0,rt1,rt0,rt2,rt119,rt0,rt48,rt110,rt668,rt45,rt16,rt17] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt9,rt9,rt9,rt7,rt9,rt9,rt9,rt7,rt9,rt111,rt140,rt32,rt16,rt17],
quote90 11901 124746126335 4120632867 245437632 1020751 0 0 [rt0,rt3,rt1,rt2,rt0,rt5,rt1,(185782646,1402915),rt3,rt0,(139165230,1915653),rt3,rt3,rt0,rt3,rt3,rt1,(141970577,1873395),(312637527,773390),(86510619,3157241),(36108754,7757520),rt1,rt1,(135005584,1978311),(147023506,1797565)] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt216,rt216,rt216,rt125,rt125,rt125,rt216,rt125,rt125,rt125,rt216,rt125,(73253020,3756475),(115212351,2334131),(137269176,1944213),(135005584,1978311),(147023506,1797565)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt0,rt3,rt2,rt2,rt1,rt1,rt47,rt5,rt0,rt49,rt2,rt141,rt5,rt1,rt1,rt0,rt119,rt0,rt48,rt110,rt668,rt45,rt16,rt17] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt9,rt9,rt9,rt7,rt9,rt9,rt9,rt7,rt9,rt111,rt140,rt32,rt16,rt17],
quote90 11901 146607423393 2663070329 327800896 720094 0 0 [rt3,rt0,rt1,rt2,rt3,rt0,rt0,rt1,rt0,rt2,(193220368,1341294),rt3,rt11,rt8,rt11,rt0,rt0,(197115379,1309025),rt11,(114204379,2357990),(50134267,5547499),rt0,rt1,(137285842,1943962),(148583509,1779745)] [rt336,rt336,rt336,rt336,rt336,rt336,rt336,rt336,rt8,rt8,rt8,rt421,rt421,rt421,rt2,rt421,rt421,rt421,rt18,rt421,(101706263,2667554),(121275709,2217680),(144192616,1839923),(137285842,1943962),(148583509,1779745)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt5,rt0,rt5,rt1,rt5,rt5,rt47,rt5,rt2,rt49,rt1,rt2,rt5,rt2,rt3,rt2,rt119,rt0,rt48,rt110,rt1,rt45,rt16,rt17] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt9,rt9,rt9,rt7,rt9,rt9,rt9,rt7,rt9,rt111,rt140,rt32,rt16,rt17],
quote90 11901 134523714562 2648986671 202924386 1260898 0 0 [rt0,rt0,rt2,rt3,rt0,rt0,rt3,(234011064,1085297),rt3,rt3,(165220034,1589706),rt1,(185453730,1405640),rt18,rt1,rt2,rt0,rt2,rt0,(105537721,2564693),(42869110,6513636),rt0,(214878642,1193372),rt16,(147775434,1788976)] [rt210,rt210,rt210,rt210,rt210,rt210,rt210,rt210,rt3,rt3,rt210,rt422,rt422,rt422,rt210,rt422,rt422,rt422,rt210,rt422,rt54,(117924222,2282048),(142025952,1872560),rt16,(147775434,1788976)],
quote90 0 189524678363 0 250671290 991188 0 0 [rt1,rt0,rt5,rt3,rt1,rt5,rt5,rt25,rt5,rt1,rt0,rt5,rt1,rt1,rt1,rt2,rt0,rt0,rt0,(161655944,1630419),(64347700,4294843),rt1,(236104706,1073471),(139596651,1909154),(150164413,1761687)] [rt337,rt337,rt337,rt337,rt337,rt337,rt337,rt337,rt0,rt2,rt0,rt338,rt338,rt338,rt1,rt338,rt338,rt338,rt1,rt338,rt338,(132830218,2011079),(156055508,1694393),(139596651,1909154),(150164413,1761687)],
quote90 11901 130484423601 3773059817 250671290 991188 0 0 [rt3,rt2,rt18,rt8,rt1,rt0,rt0,(197612542,1304906),rt0,rt1,rt11,rt0,rt3,rt0,rt2,rt0,rt3,rt8,rt3,(91177756,2992734),(53721894,5171055),rt2,rt1,(137869115,1935176),rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt669,rt669,rt3,rt423,rt423,rt423,rt669,rt423,rt423,rt423,rt669,rt423,(108984402,2482488),(116803901,2303564),(138435960,1926638),(137869115,1935176),rt17],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt2,rt2,rt5,rt1,rt0,rt2,rt47,rt1,rt0,rt3,rt1,rt141,rt5,rt1,rt0,rt2,rt119,rt2,rt48,rt110,rt668,rt45,rt16,rt17] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt9,rt9,rt9,rt7,rt9,rt9,rt9,rt7,rt9,rt111,rt140,rt32,rt16,rt17],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt0,rt0,rt2,rt5,rt5,rt1,rt47,rt5,rt0,rt49,rt5,rt2,rt5,rt0,rt1,rt0,rt119,rt2,rt48,rt110,rt668,rt45,rt16,rt17] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt9,rt9,rt9,rt7,rt9,rt9,rt9,rt7,rt9,rt111,rt140,rt32,rt16,rt17]]
private theorem success : checkAll pk2_29_29_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25980879507137448,44560763230461760,42574190336262296,55245430905476968,38246845040266640,50391657234708552,51670482218942696,57906651259274976⟩,⟨25980873387179536,38985247531019160,38048735808361240,48045430643950096,35057687881695140,44729090813385104,45419689574635312,52083413198074496⟩,⟨24398791622507832,33676138226379660,32769045825132996,40857119256053472,31132578737132548,39077754560971792,37376143785470144,44111728866130752⟩,⟨18802999439982828,31518606129070812,32769036193840852,38976162315244936,30279641397418912,37230029621810056,37376134154178000,42545304099801256⟩,⟨17326965923446170,30610339225603728,31217245049483128,37652514919198752,28723850698158604,36296190836418016,36156828677987936,41291429202823920⟩,⟨10222231561114180,30351058728461752,29480959904304444,36772242703075312,23710678102011852,33859733666400152,34490943833549204,40167693197532000⟩,⟨7521177372262713,20458265605576592,23978463230199168,34937615848563380,19480323257917956,32128114458739624,29662064620655044,37558874928614496⟩,⟨7521172656425413,17352153458430830,21935325723301692,32306392671906700,19007192166775448,29091460573474280,29662059904817744,35662899439537512⟩,⟨19213332876,13106441501757816,19052493616135256,29315543335420352,12048991297281228,25155413585706172,25900586546632944,33380712703858048⟩,⟨15720114928,11498288034499998,19052490122917308,28056269937995644,12048987804063280,23547260118448352,25900583053414996,32462902320183024⟩,⟨15593286590,11498287907671660,19052489996088968,28056269811167304,12048987677234942,23547259991620016,25900582926586656,32462902193354688⟩,⟨13646405768,9849932237399972,9970511799892218,26765516212474556,11811372329159720,21898904321348328,21781870482646172,31522148183755372⟩,⟨13541647956,9849932132642160,9970511695134406,19820430286128612,11248926572842196,21325143641164400,21219424726328644,31295641794650856⟩]
private theorem credit : claim92 pk2_29_29_24_0 mn introIndices startCap (flat92 59929493328391936) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_24_0 lg 59929493328391936 ≤ 98814304795683696 := by decide +kernel
theorem cert : Cert pk2_29_29_24_0 vx1 98814304795683696 := approve _ lg mn tickets _ success 59929493328391936 qs92 credit amount
theorem total : totalFee pk2_29_29_24_0 98814304795683696 ≤ 102220294096854375 := by decide +kernel
end pk2_29_29_24_0_v

end
end Band78A1.Early80

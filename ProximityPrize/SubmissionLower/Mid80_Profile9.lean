import ProximityPrize.SubmissionLower.Mid80_Profile5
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

section Prof_pk2_29_29_25_0
def pk2_29_29_25_0 : Profile := ⟨HS366, ML523, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_29_29_25_0_seedTab (i : ℕ) : Mass := ML386.getD i (fun _ => 0)
private theorem pk2_29_29_25_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_25_0.cutWeight 0) i k = pk2_29_29_25_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_25_0.cutWeight 0) pk2_29_29_25_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_25_0_seedLimit_eq : pk2_29_29_25_0.seedLimit = (13954750450 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_25_0.cutWeight 0) pk2_29_29_25_0.history pk2_29_29_25_0_seedTab pk2_29_29_25_0_seedRun]; decide +kernel
private def pk2_29_29_25_0_pointTab (i : ℕ) : Mass := ML387.getD i (fun _ => 0)
private theorem pk2_29_29_25_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_25_0.cutWeight 2) i k = pk2_29_29_25_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_25_0.cutWeight 2) pk2_29_29_25_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_25_0_pointLimit_eq : pk2_29_29_25_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_25_0.cutWeight 2) (fun _ => pk2_29_29_25_0.initialMass) pk2_29_29_25_0_pointTab pk2_29_29_25_0_pointRun]; decide +kernel
theorem pk2_29_29_25_0_valid : pk2_29_29_25_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_25_0 W73 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_25_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_25_0
section Prof_pk2_29_29_28_0
def pk2_29_29_28_0 : Profile := ⟨HS86, ML232, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_29_29_28_0_seedTab (i : ℕ) : Mass := ML233.getD i (fun _ => 0)
private theorem pk2_29_29_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_28_0.cutWeight 0) i k = pk2_29_29_28_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_28_0.cutWeight 0) pk2_29_29_28_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_28_0_seedLimit_eq : pk2_29_29_28_0.seedLimit = (11596937696 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_28_0.cutWeight 0) pk2_29_29_28_0.history pk2_29_29_28_0_seedTab pk2_29_29_28_0_seedRun]; decide +kernel
private def pk2_29_29_28_0_pointTab (i : ℕ) : Mass := ML234.getD i (fun _ => 0)
private theorem pk2_29_29_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_28_0.cutWeight 2) i k = pk2_29_29_28_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_28_0.cutWeight 2) pk2_29_29_28_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_28_0_pointLimit_eq : pk2_29_29_28_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_28_0.cutWeight 2) (fun _ => pk2_29_29_28_0.initialMass) pk2_29_29_28_0_pointTab pk2_29_29_28_0_pointRun]; decide +kernel
theorem pk2_29_29_28_0_valid : pk2_29_29_28_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_28_0 W44 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_28_0
section Prof_pk2_29_29_29_0
def pk2_29_29_29_0 : Profile := ⟨HS180, ML232, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_29_29_29_0_seedTab (i : ℕ) : Mass := ML233.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 0) i k = pk2_29_29_29_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_29_0_seedLimit_eq : pk2_29_29_29_0.seedLimit = (11596937696 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0.history pk2_29_29_29_0_seedTab pk2_29_29_29_0_seedRun]; decide +kernel
private def pk2_29_29_29_0_pointTab (i : ℕ) : Mass := ML234.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 2) i k = pk2_29_29_29_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_29_0.cutWeight 2) pk2_29_29_29_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_29_0_pointLimit_eq : pk2_29_29_29_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0.cutWeight 2) (fun _ => pk2_29_29_29_0.initialMass) pk2_29_29_29_0_pointTab pk2_29_29_29_0_pointRun]; decide +kernel
theorem pk2_29_29_29_0_valid : pk2_29_29_29_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_29_0 W44 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_29_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_29_0
section Prof_pk2_29_29_4_0
def pk2_29_29_4_0 : Profile := ⟨HS274, ML524, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_29_29_4_0_seedTab (i : ℕ) : Mass := ML226.getD i (fun _ => 0)
private theorem pk2_29_29_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_4_0.cutWeight 0) i k = pk2_29_29_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_4_0.cutWeight 0) pk2_29_29_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_4_0_seedLimit_eq : pk2_29_29_4_0.seedLimit = (11672212628 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_4_0.cutWeight 0) pk2_29_29_4_0.history pk2_29_29_4_0_seedTab pk2_29_29_4_0_seedRun]; decide +kernel
private def pk2_29_29_4_0_pointTab (i : ℕ) : Mass := ML227.getD i (fun _ => 0)
private theorem pk2_29_29_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_4_0.cutWeight 2) i k = pk2_29_29_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_4_0.cutWeight 2) pk2_29_29_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_4_0_pointLimit_eq : pk2_29_29_4_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_4_0.cutWeight 2) (fun _ => pk2_29_29_4_0.initialMass) pk2_29_29_4_0_pointTab pk2_29_29_4_0_pointRun]; decide +kernel
theorem pk2_29_29_4_0_valid : pk2_29_29_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_4_0 W43 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_4_0
section Prof_pk2_29_29_5_0
def pk2_29_29_5_0 : Profile := ⟨HS367, ML524, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_29_29_5_0_seedTab (i : ℕ) : Mass := ML226.getD i (fun _ => 0)
private theorem pk2_29_29_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_5_0.cutWeight 0) i k = pk2_29_29_5_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_5_0.cutWeight 0) pk2_29_29_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_5_0_seedLimit_eq : pk2_29_29_5_0.seedLimit = (11672212628 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_5_0.cutWeight 0) pk2_29_29_5_0.history pk2_29_29_5_0_seedTab pk2_29_29_5_0_seedRun]; decide +kernel
private def pk2_29_29_5_0_pointTab (i : ℕ) : Mass := ML227.getD i (fun _ => 0)
private theorem pk2_29_29_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_5_0.cutWeight 2) i k = pk2_29_29_5_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_5_0.cutWeight 2) pk2_29_29_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_5_0_pointLimit_eq : pk2_29_29_5_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_5_0.cutWeight 2) (fun _ => pk2_29_29_5_0.initialMass) pk2_29_29_5_0_pointTab pk2_29_29_5_0_pointRun]; decide +kernel
theorem pk2_29_29_5_0_valid : pk2_29_29_5_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_5_0 W43 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_5_0
section Prof_pk2_29_29_8_0
def pk2_29_29_8_0 : Profile := ⟨HS87, ML235, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_29_29_8_0_seedTab (i : ℕ) : Mass := ML236.getD i (fun _ => 0)
private theorem pk2_29_29_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_8_0.cutWeight 0) i k = pk2_29_29_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_8_0.cutWeight 0) pk2_29_29_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_8_0_seedLimit_eq : pk2_29_29_8_0.seedLimit = (13969152013 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_8_0.cutWeight 0) pk2_29_29_8_0.history pk2_29_29_8_0_seedTab pk2_29_29_8_0_seedRun]; decide +kernel
private def pk2_29_29_8_0_pointTab (i : ℕ) : Mass := ML237.getD i (fun _ => 0)
private theorem pk2_29_29_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_8_0.cutWeight 2) i k = pk2_29_29_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_8_0.cutWeight 2) pk2_29_29_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_8_0_pointLimit_eq : pk2_29_29_8_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_8_0.cutWeight 2) (fun _ => pk2_29_29_8_0.initialMass) pk2_29_29_8_0_pointTab pk2_29_29_8_0_pointRun]; decide +kernel
theorem pk2_29_29_8_0_valid : pk2_29_29_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_8_0 W45 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_8_0
section Prof_pk2_29_29_9_0
def pk2_29_29_9_0 : Profile := ⟨HS181, ML235, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_29_29_9_0_seedTab (i : ℕ) : Mass := ML236.getD i (fun _ => 0)
private theorem pk2_29_29_9_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_9_0.cutWeight 0) i k = pk2_29_29_9_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_9_0.cutWeight 0) pk2_29_29_9_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_9_0_seedLimit_eq : pk2_29_29_9_0.seedLimit = (13969152013 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_9_0.cutWeight 0) pk2_29_29_9_0.history pk2_29_29_9_0_seedTab pk2_29_29_9_0_seedRun]; decide +kernel
private def pk2_29_29_9_0_pointTab (i : ℕ) : Mass := ML237.getD i (fun _ => 0)
private theorem pk2_29_29_9_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_9_0.cutWeight 2) i k = pk2_29_29_9_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_9_0.cutWeight 2) pk2_29_29_9_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_9_0_pointLimit_eq : pk2_29_29_9_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_9_0.cutWeight 2) (fun _ => pk2_29_29_9_0.initialMass) pk2_29_29_9_0_pointTab pk2_29_29_9_0_pointRun]; decide +kernel
theorem pk2_29_29_9_0_valid : pk2_29_29_9_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_9_0 W45 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_9_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_9_0
section Prof_pk2_29_4_0_0
def pk2_29_4_0_0 : Profile := ⟨HS275, ML525, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_29_4_0_0_seedTab (i : ℕ) : Mass := ML239.getD i (fun _ => 0)
private theorem pk2_29_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_0_0.cutWeight 0) i k = pk2_29_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_4_0_0.cutWeight 0) pk2_29_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_4_0_0_seedLimit_eq : pk2_29_4_0_0.seedLimit = (14097913372 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_0_0.cutWeight 0) pk2_29_4_0_0.history pk2_29_4_0_0_seedTab pk2_29_4_0_0_seedRun]; decide +kernel
private def pk2_29_4_0_0_pointTab (i : ℕ) : Mass := ML240.getD i (fun _ => 0)
private theorem pk2_29_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_0_0.cutWeight 2) i k = pk2_29_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_4_0_0.cutWeight 2) pk2_29_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_4_0_0_pointLimit_eq : pk2_29_4_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_0_0.cutWeight 2) (fun _ => pk2_29_4_0_0.initialMass) pk2_29_4_0_0_pointTab pk2_29_4_0_0_pointRun]; decide +kernel
theorem pk2_29_4_0_0_valid : pk2_29_4_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_4_0_0 W74 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_4_0_0
section Prof_pk2_29_4_4_0
def pk2_29_4_4_0 : Profile := ⟨HS368, ML638, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_29_4_4_0_seedTab (i : ℕ) : Mass := ML400.getD i (fun _ => 0)
private theorem pk2_29_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_4_0.cutWeight 0) i k = pk2_29_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_4_4_0.cutWeight 0) pk2_29_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_4_4_0_seedLimit_eq : pk2_29_4_4_0.seedLimit = (11759223962 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_4_0.cutWeight 0) pk2_29_4_4_0.history pk2_29_4_4_0_seedTab pk2_29_4_4_0_seedRun]; decide +kernel
private def pk2_29_4_4_0_pointTab (i : ℕ) : Mass := ML401.getD i (fun _ => 0)
private theorem pk2_29_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_4_0.cutWeight 2) i k = pk2_29_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_4_4_0.cutWeight 2) pk2_29_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_4_4_0_pointLimit_eq : pk2_29_4_4_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_4_0.cutWeight 2) (fun _ => pk2_29_4_4_0.initialMass) pk2_29_4_4_0_pointTab pk2_29_4_4_0_pointRun]; decide +kernel
theorem pk2_29_4_4_0_valid : pk2_29_4_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_4_4_0 W64 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_4_4_0
section Prof_pk2_29_5_0_0
def pk2_29_5_0_0 : Profile := ⟨HS88, ML238, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_29_5_0_0_seedTab (i : ℕ) : Mass := ML239.getD i (fun _ => 0)
private theorem pk2_29_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_0_0.cutWeight 0) i k = pk2_29_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_5_0_0.cutWeight 0) pk2_29_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_5_0_0_seedLimit_eq : pk2_29_5_0_0.seedLimit = (14078924332 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_0_0.cutWeight 0) pk2_29_5_0_0.history pk2_29_5_0_0_seedTab pk2_29_5_0_0_seedRun]; decide +kernel
private def pk2_29_5_0_0_pointTab (i : ℕ) : Mass := ML240.getD i (fun _ => 0)
private theorem pk2_29_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_0_0.cutWeight 2) i k = pk2_29_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_5_0_0.cutWeight 2) pk2_29_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_5_0_0_pointLimit_eq : pk2_29_5_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_0_0.cutWeight 2) (fun _ => pk2_29_5_0_0.initialMass) pk2_29_5_0_0_pointTab pk2_29_5_0_0_pointRun]; decide +kernel
theorem pk2_29_5_0_0_valid : pk2_29_5_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_5_0_0 W46 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_5_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_5_0_0
section Prof_pk2_29_5_4_0
def pk2_29_5_4_0 : Profile := ⟨HS182, ML399, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_29_5_4_0_seedTab (i : ℕ) : Mass := ML400.getD i (fun _ => 0)
private theorem pk2_29_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_4_0.cutWeight 0) i k = pk2_29_5_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_5_4_0.cutWeight 0) pk2_29_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_5_4_0_seedLimit_eq : pk2_29_5_4_0.seedLimit = (11740234922 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_4_0.cutWeight 0) pk2_29_5_4_0.history pk2_29_5_4_0_seedTab pk2_29_5_4_0_seedRun]; decide +kernel
private def pk2_29_5_4_0_pointTab (i : ℕ) : Mass := ML401.getD i (fun _ => 0)
private theorem pk2_29_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_4_0.cutWeight 2) i k = pk2_29_5_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_5_4_0.cutWeight 2) pk2_29_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_5_4_0_pointLimit_eq : pk2_29_5_4_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_4_0.cutWeight 2) (fun _ => pk2_29_5_4_0.initialMass) pk2_29_5_4_0_pointTab pk2_29_5_4_0_pointRun]; decide +kernel
theorem pk2_29_5_4_0_valid : pk2_29_5_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_5_4_0 W64 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_5_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_5_4_0
section Prof_pk2_29_8_0_0
def pk2_29_8_0_0 : Profile := ⟨HS276, ML526, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_29_8_0_0_seedTab (i : ℕ) : Mass := ML242.getD i (fun _ => 0)
private theorem pk2_29_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_0_0.cutWeight 0) i k = pk2_29_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_8_0_0.cutWeight 0) pk2_29_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_8_0_0_seedLimit_eq : pk2_29_8_0_0.seedLimit = (15698896850 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_0_0.cutWeight 0) pk2_29_8_0_0.history pk2_29_8_0_0_seedTab pk2_29_8_0_0_seedRun]; decide +kernel
private def pk2_29_8_0_0_pointTab (i : ℕ) : Mass := ML243.getD i (fun _ => 0)
private theorem pk2_29_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_0_0.cutWeight 2) i k = pk2_29_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_8_0_0.cutWeight 2) pk2_29_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_8_0_0_pointLimit_eq : pk2_29_8_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_0_0.cutWeight 2) (fun _ => pk2_29_8_0_0.initialMass) pk2_29_8_0_0_pointTab pk2_29_8_0_0_pointRun]; decide +kernel
theorem pk2_29_8_0_0_valid : pk2_29_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_8_0_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_8_0_0
section Prof_pk2_29_8_8_0
def pk2_29_8_8_0 : Profile := ⟨HS369, ML639, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_29_8_8_0_seedTab (i : ℕ) : Mass := ML242.getD i (fun _ => 0)
private theorem pk2_29_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_8_0.cutWeight 0) i k = pk2_29_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_8_8_0.cutWeight 0) pk2_29_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_8_8_0_seedLimit_eq : pk2_29_8_8_0.seedLimit = (15641775353 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_8_0.cutWeight 0) pk2_29_8_8_0.history pk2_29_8_8_0_seedTab pk2_29_8_8_0_seedRun]; decide +kernel
private def pk2_29_8_8_0_pointTab (i : ℕ) : Mass := ML243.getD i (fun _ => 0)
private theorem pk2_29_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_8_0.cutWeight 2) i k = pk2_29_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_8_8_0.cutWeight 2) pk2_29_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_8_8_0_pointLimit_eq : pk2_29_8_8_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_8_0.cutWeight 2) (fun _ => pk2_29_8_8_0.initialMass) pk2_29_8_8_0_pointTab pk2_29_8_8_0_pointRun]; decide +kernel
theorem pk2_29_8_8_0_valid : pk2_29_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_8_8_0 W41 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_8_8_0
section Prof_pk2_29_9_0_0
def pk2_29_9_0_0 : Profile := ⟨HS89, ML241, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_29_9_0_0_seedTab (i : ℕ) : Mass := ML242.getD i (fun _ => 0)
private theorem pk2_29_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_0_0.cutWeight 0) i k = pk2_29_9_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_9_0_0.cutWeight 0) pk2_29_9_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_9_0_0_seedLimit_eq : pk2_29_9_0_0.seedLimit = (15641929730 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_0_0.cutWeight 0) pk2_29_9_0_0.history pk2_29_9_0_0_seedTab pk2_29_9_0_0_seedRun]; decide +kernel
private def pk2_29_9_0_0_pointTab (i : ℕ) : Mass := ML243.getD i (fun _ => 0)
private theorem pk2_29_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_0_0.cutWeight 2) i k = pk2_29_9_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_9_0_0.cutWeight 2) pk2_29_9_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_9_0_0_pointLimit_eq : pk2_29_9_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_0_0.cutWeight 2) (fun _ => pk2_29_9_0_0.initialMass) pk2_29_9_0_0_pointTab pk2_29_9_0_0_pointRun]; decide +kernel
theorem pk2_29_9_0_0_valid : pk2_29_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_9_0_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_9_0_0
section Prof_pk2_29_9_1_0
def pk2_29_9_1_0 : Profile := ⟨HS183, ML241, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_29_9_1_0_seedTab (i : ℕ) : Mass := ML242.getD i (fun _ => 0)
private theorem pk2_29_9_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_1_0.cutWeight 0) i k = pk2_29_9_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_9_1_0.cutWeight 0) pk2_29_9_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_9_1_0_seedLimit_eq : pk2_29_9_1_0.seedLimit = (15641929730 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_1_0.cutWeight 0) pk2_29_9_1_0.history pk2_29_9_1_0_seedTab pk2_29_9_1_0_seedRun]; decide +kernel
private def pk2_29_9_1_0_pointTab (i : ℕ) : Mass := ML243.getD i (fun _ => 0)
private theorem pk2_29_9_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_1_0.cutWeight 2) i k = pk2_29_9_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_9_1_0.cutWeight 2) pk2_29_9_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_9_1_0_pointLimit_eq : pk2_29_9_1_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_1_0.cutWeight 2) (fun _ => pk2_29_9_1_0.initialMass) pk2_29_9_1_0_pointTab pk2_29_9_1_0_pointRun]; decide +kernel
theorem pk2_29_9_1_0_valid : pk2_29_9_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_9_1_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_9_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_9_1_0
section Prof_pk2_29_9_8_0
def pk2_29_9_8_0 : Profile := ⟨HS277, ML527, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_29_9_8_0_seedTab (i : ℕ) : Mass := ML242.getD i (fun _ => 0)
private theorem pk2_29_9_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_8_0.cutWeight 0) i k = pk2_29_9_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_9_8_0.cutWeight 0) pk2_29_9_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_9_8_0_seedLimit_eq : pk2_29_9_8_0.seedLimit = (15584808233 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_8_0.cutWeight 0) pk2_29_9_8_0.history pk2_29_9_8_0_seedTab pk2_29_9_8_0_seedRun]; decide +kernel
private def pk2_29_9_8_0_pointTab (i : ℕ) : Mass := ML243.getD i (fun _ => 0)
private theorem pk2_29_9_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_8_0.cutWeight 2) i k = pk2_29_9_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_9_8_0.cutWeight 2) pk2_29_9_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_9_8_0_pointLimit_eq : pk2_29_9_8_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_8_0.cutWeight 2) (fun _ => pk2_29_9_8_0.initialMass) pk2_29_9_8_0_pointTab pk2_29_9_8_0_pointRun]; decide +kernel
theorem pk2_29_9_8_0_valid : pk2_29_9_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_9_8_0 W41 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_9_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_9_8_0
section Prof_pk2_4_0_0_0
def pk2_4_0_0_0 : Profile := ⟨HS370, ML640, [], [], ![0, 0, 0, 0], 0, 0, 320, 8360⟩
private def pk2_4_0_0_0_seedTab (i : ℕ) : Mass := ML403.getD i (fun _ => 0)
private theorem pk2_4_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_0_0_0.cutWeight 0) i k = pk2_4_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_4_0_0_0.cutWeight 0) pk2_4_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_4_0_0_0_seedLimit_eq : pk2_4_0_0_0.seedLimit = (16401164237 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_4_0_0_0.cutWeight 0) pk2_4_0_0_0.history pk2_4_0_0_0_seedTab pk2_4_0_0_0_seedRun]; decide +kernel
private def pk2_4_0_0_0_pointTab (i : ℕ) : Mass := ML404.getD i (fun _ => 0)
private theorem pk2_4_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_0_0_0.cutWeight 2) i k = pk2_4_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_4_0_0_0.cutWeight 2) pk2_4_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_4_0_0_0_pointLimit_eq : pk2_4_0_0_0.pointLimit = 1146264737163 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_4_0_0_0.cutWeight 2) (fun _ => pk2_4_0_0_0.initialMass) pk2_4_0_0_0_pointTab pk2_4_0_0_0_pointRun]; decide +kernel
theorem pk2_4_0_0_0_valid : pk2_4_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_4_0_0_0 W65 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_4_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_4_0_0_0
section Prof_pk2_4_4_0_0
def pk2_4_4_0_0 : Profile := ⟨HS90, ML244, [], [], ![0, 0, 0, 0], 0, 0, 320, 8360⟩
private def pk2_4_4_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem pk2_4_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_4_0_0.cutWeight 0) i k = pk2_4_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_4_4_0_0.cutWeight 0) pk2_4_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_4_4_0_0_seedLimit_eq : pk2_4_4_0_0.seedLimit = (14554199617 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_4_4_0_0.cutWeight 0) pk2_4_4_0_0.history pk2_4_4_0_0_seedTab pk2_4_4_0_0_seedRun]; decide +kernel
private def pk2_4_4_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem pk2_4_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_4_0_0.cutWeight 2) i k = pk2_4_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_4_4_0_0.cutWeight 2) pk2_4_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_4_4_0_0_pointLimit_eq : pk2_4_4_0_0.pointLimit = 1146264737163 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_4_4_0_0.cutWeight 2) (fun _ => pk2_4_4_0_0.initialMass) pk2_4_4_0_0_pointTab pk2_4_4_0_0_pointRun]; decide +kernel
theorem pk2_4_4_0_0_valid : pk2_4_4_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_4_4_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_4_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_4_4_0_0
section Prof_pk2_5_0_0_0
def pk2_5_0_0_0 : Profile := ⟨HS184, ML402, [], [], ![0, 0, 0, 0], 0, 0, 320, 8360⟩
private def pk2_5_0_0_0_seedTab (i : ℕ) : Mass := ML403.getD i (fun _ => 0)
private theorem pk2_5_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_0_0_0.cutWeight 0) i k = pk2_5_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_5_0_0_0.cutWeight 0) pk2_5_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_5_0_0_0_seedLimit_eq : pk2_5_0_0_0.seedLimit = (16131690557 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_5_0_0_0.cutWeight 0) pk2_5_0_0_0.history pk2_5_0_0_0_seedTab pk2_5_0_0_0_seedRun]; decide +kernel
private def pk2_5_0_0_0_pointTab (i : ℕ) : Mass := ML404.getD i (fun _ => 0)
private theorem pk2_5_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_0_0_0.cutWeight 2) i k = pk2_5_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_5_0_0_0.cutWeight 2) pk2_5_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_5_0_0_0_pointLimit_eq : pk2_5_0_0_0.pointLimit = 1077298685313 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_5_0_0_0.cutWeight 2) (fun _ => pk2_5_0_0_0.initialMass) pk2_5_0_0_0_pointTab pk2_5_0_0_0_pointRun]; decide +kernel
theorem pk2_5_0_0_0_valid : pk2_5_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_5_0_0_0 W65 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_5_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_5_0_0_0
section Prof_pk2_5_4_0_0
def pk2_5_4_0_0 : Profile := ⟨HS1, ML3, [], [], ![0, 0, 0, 0], 0, 0, 320, 8360⟩
private def pk2_5_4_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem pk2_5_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_4_0_0.cutWeight 0) i k = pk2_5_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_5_4_0_0.cutWeight 0) pk2_5_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_5_4_0_0_seedLimit_eq : pk2_5_4_0_0.seedLimit = (14464375057 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_5_4_0_0.cutWeight 0) pk2_5_4_0_0.history pk2_5_4_0_0_seedTab pk2_5_4_0_0_seedRun]; decide +kernel
private def pk2_5_4_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem pk2_5_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_4_0_0.cutWeight 2) i k = pk2_5_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_5_4_0_0.cutWeight 2) pk2_5_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_5_4_0_0_pointLimit_eq : pk2_5_4_0_0.pointLimit = 1077298685313 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_5_4_0_0.cutWeight 2) (fun _ => pk2_5_4_0_0.initialMass) pk2_5_4_0_0_pointTab pk2_5_4_0_0_pointRun]; decide +kernel
theorem pk2_5_4_0_0_valid : pk2_5_4_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_5_4_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_5_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_5_4_0_0
section Prof_pk2_5_5_0_0
def pk2_5_5_0_0 : Profile := ⟨HS188, ML410, [], [], ![0, 0, 0, 0], 0, 0, 320, 8360⟩
private def pk2_5_5_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem pk2_5_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_5_0_0.cutWeight 0) i k = pk2_5_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_5_5_0_0.cutWeight 0) pk2_5_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_5_5_0_0_seedLimit_eq : pk2_5_5_0_0.seedLimit = (14445386017 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_5_5_0_0.cutWeight 0) pk2_5_5_0_0.history pk2_5_5_0_0_seedTab pk2_5_5_0_0_seedRun]; decide +kernel
private def pk2_5_5_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem pk2_5_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_5_0_0.cutWeight 2) i k = pk2_5_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_5_5_0_0.cutWeight 2) pk2_5_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_5_5_0_0_pointLimit_eq : pk2_5_5_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_5_5_0_0.cutWeight 2) (fun _ => pk2_5_5_0_0.initialMass) pk2_5_5_0_0_pointTab pk2_5_5_0_0_pointRun]; decide +kernel
theorem pk2_5_5_0_0_valid : pk2_5_5_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_5_5_0_0 W67 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_5_5_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_5_5_0_0
section Prof_pk2_8_8_8_0
def pk2_8_8_8_0 : Profile := ⟨HS278, ML528, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def pk2_8_8_8_0_seedTab (i : ℕ) : Mass := ML529.getD i (fun _ => 0)
private theorem pk2_8_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_8_8_8_0.cutWeight 0) i k = pk2_8_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_8_8_8_0.cutWeight 0) pk2_8_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_8_8_8_0_seedLimit_eq : pk2_8_8_8_0.seedLimit = (153145224843 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_8_8_8_0.cutWeight 0) pk2_8_8_8_0.history pk2_8_8_8_0_seedTab pk2_8_8_8_0_seedRun]; decide +kernel
private def pk2_8_8_8_0_pointTab (i : ℕ) : Mass := ML530.getD i (fun _ => 0)
private theorem pk2_8_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_8_8_8_0.cutWeight 2) i k = pk2_8_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_8_8_8_0.cutWeight 2) pk2_8_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_8_8_8_0_pointLimit_eq : pk2_8_8_8_0.pointLimit = 1146264737163 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_8_8_8_0.cutWeight 2) (fun _ => pk2_8_8_8_0.initialMass) pk2_8_8_8_0_pointTab pk2_8_8_8_0_pointRun]; decide +kernel
theorem pk2_8_8_8_0_valid : pk2_8_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_8_8_8_0 W75 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_8_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_8_8_8_0
section Prof_p_1_1_1_0_0
def p_1_1_1_0_0 : Profile := ⟨HS371, ML412, [], [], ![0, 0, 0, 0], 0, 0, 320, 8360⟩
private def p_1_1_1_0_0_seedTab (i : ℕ) : Mass := ML7.getD i (fun _ => 0)
private theorem p_1_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_1_1_0_0.cutWeight 0) i k = p_1_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_1_1_1_0_0.cutWeight 0) p_1_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_1_1_1_0_0_seedLimit_eq : p_1_1_1_0_0.seedLimit = 2130723181 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_1_1_1_0_0.cutWeight 0) p_1_1_1_0_0.history p_1_1_1_0_0_seedTab p_1_1_1_0_0_seedRun]; decide +kernel
private def p_1_1_1_0_0_pointTab (i : ℕ) : Mass := ML8.getD i (fun _ => 0)
private theorem p_1_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_1_1_0_0.cutWeight 2) i k = p_1_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_1_1_1_0_0.cutWeight 2) p_1_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_1_1_1_0_0_pointLimit_eq : p_1_1_1_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_1_1_1_0_0.cutWeight 2) (fun _ => p_1_1_1_0_0.initialMass) p_1_1_1_0_0_pointTab p_1_1_1_0_0_pointRun]; decide +kernel
theorem p_1_1_1_0_0_valid : p_1_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_1_1_1_0_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_1_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_1_1_1_0_0
section Prof_p_8_8_8_0_0
def p_8_8_8_0_0 : Profile := ⟨HS91, ML245, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def p_8_8_8_0_0_seedTab (i : ℕ) : Mass := ML118.getD i (fun _ => 0)
private theorem p_8_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_8_8_8_0_0.cutWeight 0) i k = p_8_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_8_8_8_0_0.cutWeight 0) p_8_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_8_8_8_0_0_seedLimit_eq : p_8_8_8_0_0.seedLimit = (50140715197 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_8_8_8_0_0.cutWeight 0) p_8_8_8_0_0.history p_8_8_8_0_0_seedTab p_8_8_8_0_0_seedRun]; decide +kernel
private def p_8_8_8_0_0_pointTab (i : ℕ) : Mass := ML119.getD i (fun _ => 0)
private theorem p_8_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_8_8_8_0_0.cutWeight 2) i k = p_8_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_8_8_8_0_0.cutWeight 2) p_8_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_8_8_8_0_0_pointLimit_eq : p_8_8_8_0_0.pointLimit = 1146264737163 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_8_8_8_0_0.cutWeight 2) (fun _ => p_8_8_8_0_0.initialMass) p_8_8_8_0_0_pointTab p_8_8_8_0_0_pointRun]; decide +kernel
theorem p_8_8_8_0_0_valid : p_8_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_8_8_8_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_8_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_8_8_8_0_0
section Prof_p_7_1_1_0_0
def p_7_1_1_0_0 : Profile := ⟨HS185, ML405, [], [], ![0, 0, 0, 0], 0, 0, 320, 8360⟩
private def p_7_1_1_0_0_seedTab (i : ℕ) : Mass := ML406.getD i (fun _ => 0)
private theorem p_7_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_7_1_1_0_0.cutWeight 0) i k = p_7_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_7_1_1_0_0.cutWeight 0) p_7_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_7_1_1_0_0_seedLimit_eq : p_7_1_1_0_0.seedLimit = 1716252901 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_7_1_1_0_0.cutWeight 0) p_7_1_1_0_0.history p_7_1_1_0_0_seedTab p_7_1_1_0_0_seedRun]; decide +kernel
private def p_7_1_1_0_0_pointTab (i : ℕ) : Mass := ML407.getD i (fun _ => 0)
private theorem p_7_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_7_1_1_0_0.cutWeight 2) i k = p_7_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_7_1_1_0_0.cutWeight 2) p_7_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_7_1_1_0_0_pointLimit_eq : p_7_1_1_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_7_1_1_0_0.cutWeight 2) (fun _ => p_7_1_1_0_0.initialMass) p_7_1_1_0_0_pointTab p_7_1_1_0_0_pointRun]; decide +kernel
theorem p_7_1_1_0_0_valid : p_7_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_7_1_1_0_0 W66 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_7_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_7_1_1_0_0
section Prof_pk2_13_13_1_0
def pk2_13_13_1_0 : Profile := ⟨HS279, ML170, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def pk2_13_13_1_0_seedTab (i : ℕ) : Mass := ML171.getD i (fun _ => 0)
private theorem pk2_13_13_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_1_0.cutWeight 0) i k = pk2_13_13_1_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_1_0.cutWeight 0) pk2_13_13_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_1_0_seedLimit_eq : pk2_13_13_1_0.seedLimit = (14129050495 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_1_0.cutWeight 0) pk2_13_13_1_0.history pk2_13_13_1_0_seedTab pk2_13_13_1_0_seedRun]; decide +kernel
private def pk2_13_13_1_0_pointTab (i : ℕ) : Mass := ML172.getD i (fun _ => 0)
private theorem pk2_13_13_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_1_0.cutWeight 2) i k = pk2_13_13_1_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_1_0.cutWeight 2) pk2_13_13_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_1_0_pointLimit_eq : pk2_13_13_1_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_1_0.cutWeight 2) (fun _ => pk2_13_13_1_0.initialMass) pk2_13_13_1_0_pointTab pk2_13_13_1_0_pointRun]; decide +kernel
theorem pk2_13_13_1_0_valid : pk2_13_13_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_1_0 W29 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_1_0
section Prof_p_15_13_1_0_0
def p_15_13_1_0_0 : Profile := ⟨HS372, ML641, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def p_15_13_1_0_0_seedTab (i : ℕ) : Mass := ML642.getD i (fun _ => 0)
private theorem p_15_13_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_13_1_0_0.cutWeight 0) i k = p_15_13_1_0_0_seedTab i k := running_eq_table_fast 25 (p_15_13_1_0_0.cutWeight 0) p_15_13_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_13_1_0_0_seedLimit_eq : p_15_13_1_0_0.seedLimit = 1593077767 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_13_1_0_0.cutWeight 0) p_15_13_1_0_0.history p_15_13_1_0_0_seedTab p_15_13_1_0_0_seedRun]; decide +kernel
private def p_15_13_1_0_0_pointTab (i : ℕ) : Mass := ML643.getD i (fun _ => 0)
private theorem p_15_13_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_13_1_0_0.cutWeight 2) i k = p_15_13_1_0_0_pointTab i k := running_eq_table_fast 25 (p_15_13_1_0_0.cutWeight 2) p_15_13_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_13_1_0_0_pointLimit_eq : p_15_13_1_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_13_1_0_0.cutWeight 2) (fun _ => p_15_13_1_0_0.initialMass) p_15_13_1_0_0_pointTab p_15_13_1_0_0_pointRun]; decide +kernel
theorem p_15_13_1_0_0_valid : p_15_13_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_13_1_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_13_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_13_1_0_0
section Prof_pk1_12_12_12_0
def pk1_12_12_12_0 : Profile := ⟨HS92, ML246, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def pk1_12_12_12_0_seedTab (i : ℕ) : Mass := ML118.getD i (fun _ => 0)
private theorem pk1_12_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_12_12_12_0.cutWeight 0) i k = pk1_12_12_12_0_seedTab i k := running_eq_table_fast 25 (pk1_12_12_12_0.cutWeight 0) pk1_12_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_12_12_12_0_seedLimit_eq : pk1_12_12_12_0.seedLimit = 1994881749 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_12_12_12_0.cutWeight 0) pk1_12_12_12_0.history pk1_12_12_12_0_seedTab pk1_12_12_12_0_seedRun]; decide +kernel
private def pk1_12_12_12_0_pointTab (i : ℕ) : Mass := ML119.getD i (fun _ => 0)
private theorem pk1_12_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_12_12_12_0.cutWeight 2) i k = pk1_12_12_12_0_pointTab i k := running_eq_table_fast 25 (pk1_12_12_12_0.cutWeight 2) pk1_12_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_12_12_12_0_pointLimit_eq : pk1_12_12_12_0.pointLimit = 1185247972323 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_12_12_12_0.cutWeight 2) (fun _ => pk1_12_12_12_0.initialMass) pk1_12_12_12_0_pointTab pk1_12_12_12_0_pointRun]; decide +kernel
theorem pk1_12_12_12_0_valid : pk1_12_12_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_12_12_12_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_12_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_12_12_12_0
section Prof_pk1_14_12_12_0
def pk1_14_12_12_0 : Profile := ⟨HS186, ML408, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def pk1_14_12_12_0_seedTab (i : ℕ) : Mass := ML28.getD i (fun _ => 0)
private theorem pk1_14_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_12_12_0.cutWeight 0) i k = pk1_14_12_12_0_seedTab i k := running_eq_table_fast 25 (pk1_14_12_12_0.cutWeight 0) pk1_14_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_12_12_0_seedLimit_eq : pk1_14_12_12_0.seedLimit = 1592228525 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_12_12_0.cutWeight 0) pk1_14_12_12_0.history pk1_14_12_12_0_seedTab pk1_14_12_12_0_seedRun]; decide +kernel
private def pk1_14_12_12_0_pointTab (i : ℕ) : Mass := ML29.getD i (fun _ => 0)
private theorem pk1_14_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_12_12_0.cutWeight 2) i k = pk1_14_12_12_0_pointTab i k := running_eq_table_fast 25 (pk1_14_12_12_0.cutWeight 2) pk1_14_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_12_12_0_pointLimit_eq : pk1_14_12_12_0.pointLimit = 1110810504483 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_12_12_0.cutWeight 2) (fun _ => pk1_14_12_12_0.initialMass) pk1_14_12_12_0_pointTab pk1_14_12_12_0_pointRun]; decide +kernel
theorem pk1_14_12_12_0_valid : pk1_14_12_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_12_12_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_12_12_0
section Prof_pk2_13_13_13_0
def pk2_13_13_13_0 : Profile := ⟨HS280, ML360, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def pk2_13_13_13_0_seedTab (i : ℕ) : Mass := ML361.getD i (fun _ => 0)
private theorem pk2_13_13_13_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_13_0.cutWeight 0) i k = pk2_13_13_13_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_13_0.cutWeight 0) pk2_13_13_13_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_13_0_seedLimit_eq : pk2_13_13_13_0.seedLimit = (11710183991 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_13_0.cutWeight 0) pk2_13_13_13_0.history pk2_13_13_13_0_seedTab pk2_13_13_13_0_seedRun]; decide +kernel
private def pk2_13_13_13_0_pointTab (i : ℕ) : Mass := ML362.getD i (fun _ => 0)
private theorem pk2_13_13_13_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_13_0.cutWeight 2) i k = pk2_13_13_13_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_13_0.cutWeight 2) pk2_13_13_13_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_13_0_pointLimit_eq : pk2_13_13_13_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_13_0.cutWeight 2) (fun _ => pk2_13_13_13_0.initialMass) pk2_13_13_13_0_pointTab pk2_13_13_13_0_pointRun]; decide +kernel
theorem pk2_13_13_13_0_valid : pk2_13_13_13_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_13_0 W58 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_13_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_13_0
section Prof_pk2_5_5_1_0
def pk2_5_5_1_0 : Profile := ⟨HS373, ML410, [], [], ![0, 0, 0, 0], 0, 0, 320, 8360⟩
private def pk2_5_5_1_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem pk2_5_5_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_5_1_0.cutWeight 0) i k = pk2_5_5_1_0_seedTab i k := running_eq_table_fast 25 (pk2_5_5_1_0.cutWeight 0) pk2_5_5_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_5_5_1_0_seedLimit_eq : pk2_5_5_1_0.seedLimit = (14445386017 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_5_5_1_0.cutWeight 0) pk2_5_5_1_0.history pk2_5_5_1_0_seedTab pk2_5_5_1_0_seedRun]; decide +kernel
private def pk2_5_5_1_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem pk2_5_5_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_5_1_0.cutWeight 2) i k = pk2_5_5_1_0_pointTab i k := running_eq_table_fast 25 (pk2_5_5_1_0.cutWeight 2) pk2_5_5_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_5_5_1_0_pointLimit_eq : pk2_5_5_1_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_5_5_1_0.cutWeight 2) (fun _ => pk2_5_5_1_0.initialMass) pk2_5_5_1_0_pointTab pk2_5_5_1_0_pointRun]; decide +kernel
theorem pk2_5_5_1_0_valid : pk2_5_5_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_5_5_1_0 W67 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_5_5_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_5_5_1_0
section Prof_pk2_5_5_5_0
def pk2_5_5_5_0 : Profile := ⟨HS93, ML247, [], [], ![0, 0, 0, 0], 0, 0, 320, 8360⟩
private def pk2_5_5_5_0_seedTab (i : ℕ) : Mass := ML248.getD i (fun _ => 0)
private theorem pk2_5_5_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_5_5_0.cutWeight 0) i k = pk2_5_5_5_0_seedTab i k := running_eq_table_fast 25 (pk2_5_5_5_0.cutWeight 0) pk2_5_5_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_5_5_5_0_seedLimit_eq : pk2_5_5_5_0.seedLimit = (12020534189 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_5_5_5_0.cutWeight 0) pk2_5_5_5_0.history pk2_5_5_5_0_seedTab pk2_5_5_5_0_seedRun]; decide +kernel
private def pk2_5_5_5_0_pointTab (i : ℕ) : Mass := ML249.getD i (fun _ => 0)
private theorem pk2_5_5_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_5_5_0.cutWeight 2) i k = pk2_5_5_5_0_pointTab i k := running_eq_table_fast 25 (pk2_5_5_5_0.cutWeight 2) pk2_5_5_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_5_5_5_0_pointLimit_eq : pk2_5_5_5_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_5_5_5_0.cutWeight 2) (fun _ => pk2_5_5_5_0.initialMass) pk2_5_5_5_0_pointTab pk2_5_5_5_0_pointRun]; decide +kernel
theorem pk2_5_5_5_0_valid : pk2_5_5_5_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_5_5_5_0 W49 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_5_5_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_5_5_5_0
section Prof_pk1_14_14_14_0
def pk1_14_14_14_0 : Profile := ⟨HS187, ML409, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def pk1_14_14_14_0_seedTab (i : ℕ) : Mass := ML13.getD i (fun _ => 0)
private theorem pk1_14_14_14_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_14_0.cutWeight 0) i k = pk1_14_14_14_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_14_0.cutWeight 0) pk1_14_14_14_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_14_0_seedLimit_eq : pk1_14_14_14_0.seedLimit = 1293735445 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_14_0.cutWeight 0) pk1_14_14_14_0.history pk1_14_14_14_0_seedTab pk1_14_14_14_0_seedRun]; decide +kernel
private def pk1_14_14_14_0_pointTab (i : ℕ) : Mass := ML14.getD i (fun _ => 0)
private theorem pk1_14_14_14_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_14_0.cutWeight 2) i k = pk1_14_14_14_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_14_0.cutWeight 2) pk1_14_14_14_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_14_0_pointLimit_eq : pk1_14_14_14_0.pointLimit = 1073002037103 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_14_0.cutWeight 2) (fun _ => pk1_14_14_14_0.initialMass) pk1_14_14_14_0_pointTab pk1_14_14_14_0_pointRun]; decide +kernel
theorem pk1_14_14_14_0_valid : pk1_14_14_14_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_14_14_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_14_14_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_14_14_0
section Prof_p_4_4_4_0_0
def p_4_4_4_0_0 : Profile := ⟨HS2, ML6, [], [], ![0, 0, 0, 0], 0, 0, 320, 8360⟩
private def p_4_4_4_0_0_seedTab (i : ℕ) : Mass := ML7.getD i (fun _ => 0)
private theorem p_4_4_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_4_4_4_0_0.cutWeight 0) i k = p_4_4_4_0_0_seedTab i k := running_eq_table_fast 25 (p_4_4_4_0_0.cutWeight 0) p_4_4_4_0_0_seedTab (by decide) (by decide +kernel)
theorem p_4_4_4_0_0_seedLimit_eq : p_4_4_4_0_0.seedLimit = 2059633387 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_4_4_4_0_0.cutWeight 0) p_4_4_4_0_0.history p_4_4_4_0_0_seedTab p_4_4_4_0_0_seedRun]; decide +kernel
private def p_4_4_4_0_0_pointTab (i : ℕ) : Mass := ML8.getD i (fun _ => 0)
private theorem p_4_4_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_4_4_4_0_0.cutWeight 2) i k = p_4_4_4_0_0_pointTab i k := running_eq_table_fast 25 (p_4_4_4_0_0.cutWeight 2) p_4_4_4_0_0_pointTab (by decide) (by decide +kernel)
theorem p_4_4_4_0_0_pointLimit_eq : p_4_4_4_0_0.pointLimit = 1146264737163 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_4_4_4_0_0.cutWeight 2) (fun _ => p_4_4_4_0_0.initialMass) p_4_4_4_0_0_pointTab p_4_4_4_0_0_pointRun]; decide +kernel
theorem p_4_4_4_0_0_valid : p_4_4_4_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_4_4_4_0_0 W2 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_4_4_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_4_4_4_0_0
section Prof_p_2_2_0_0_0
def p_2_2_0_0_0 : Profile := ⟨HS3, ML9, [], [], ![0, 0, 0, 0], 0, 0, 320, 8360⟩
private def p_2_2_0_0_0_seedTab (i : ℕ) : Mass := ML10.getD i (fun _ => 0)
private theorem p_2_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_2_2_0_0_0.cutWeight 0) i k = p_2_2_0_0_0_seedTab i k := running_eq_table_fast 25 (p_2_2_0_0_0.cutWeight 0) p_2_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_2_2_0_0_0_seedLimit_eq : p_2_2_0_0_0.seedLimit = 1697139135 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_2_2_0_0_0.cutWeight 0) p_2_2_0_0_0.history p_2_2_0_0_0_seedTab p_2_2_0_0_0_seedRun]; decide +kernel
private def p_2_2_0_0_0_pointTab (i : ℕ) : Mass := ML11.getD i (fun _ => 0)
private theorem p_2_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_2_2_0_0_0.cutWeight 2) i k = p_2_2_0_0_0_pointTab i k := running_eq_table_fast 25 (p_2_2_0_0_0.cutWeight 2) p_2_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_2_2_0_0_0_pointLimit_eq : p_2_2_0_0_0.pointLimit = 1146264737163 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_2_2_0_0_0.cutWeight 2) (fun _ => p_2_2_0_0_0.initialMass) p_2_2_0_0_0_pointTab p_2_2_0_0_0_pointRun]; decide +kernel
theorem p_2_2_0_0_0_valid : p_2_2_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_2_2_0_0_0 W3 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_2_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_2_2_0_0_0
section Prof_p_8_8_0_0_0
def p_8_8_0_0_0 : Profile := ⟨HS95, ML251, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def p_8_8_0_0_0_seedTab (i : ℕ) : Mass := ML118.getD i (fun _ => 0)
private theorem p_8_8_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_8_8_0_0_0.cutWeight 0) i k = p_8_8_0_0_0_seedTab i k := running_eq_table_fast 25 (p_8_8_0_0_0.cutWeight 0) p_8_8_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_8_8_0_0_0_seedLimit_eq : p_8_8_0_0_0.seedLimit = 2029855259 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_8_8_0_0_0.cutWeight 0) p_8_8_0_0_0.history p_8_8_0_0_0_seedTab p_8_8_0_0_0_seedRun]; decide +kernel
private def p_8_8_0_0_0_pointTab (i : ℕ) : Mass := ML119.getD i (fun _ => 0)
private theorem p_8_8_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_8_8_0_0_0.cutWeight 2) i k = p_8_8_0_0_0_pointTab i k := running_eq_table_fast 25 (p_8_8_0_0_0.cutWeight 2) p_8_8_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_8_8_0_0_0_pointLimit_eq : p_8_8_0_0_0.pointLimit = 1146264737163 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_8_8_0_0_0.cutWeight 2) (fun _ => p_8_8_0_0_0.initialMass) p_8_8_0_0_0_pointTab p_8_8_0_0_0_pointRun]; decide +kernel
theorem p_8_8_0_0_0_valid : p_8_8_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_8_8_0_0_0 W6 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_8_8_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_8_8_0_0_0
section Prof_p_4_4_0_0_0
def p_4_4_0_0_0 : Profile := ⟨HS96, ML252, [], [], ![0, 0, 0, 0], 0, 0, 320, 8360⟩
private def p_4_4_0_0_0_seedTab (i : ℕ) : Mass := ML7.getD i (fun _ => 0)
private theorem p_4_4_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_4_4_0_0_0.cutWeight 0) i k = p_4_4_0_0_0_seedTab i k := running_eq_table_fast 25 (p_4_4_0_0_0.cutWeight 0) p_4_4_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_4_4_0_0_0_seedLimit_eq : p_4_4_0_0_0.seedLimit = 2094460997 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_4_4_0_0_0.cutWeight 0) p_4_4_0_0_0.history p_4_4_0_0_0_seedTab p_4_4_0_0_0_seedRun]; decide +kernel
private def p_4_4_0_0_0_pointTab (i : ℕ) : Mass := ML8.getD i (fun _ => 0)
private theorem p_4_4_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_4_4_0_0_0.cutWeight 2) i k = p_4_4_0_0_0_pointTab i k := running_eq_table_fast 25 (p_4_4_0_0_0.cutWeight 2) p_4_4_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_4_4_0_0_0_pointLimit_eq : p_4_4_0_0_0.pointLimit = 1146264737163 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_4_4_0_0_0.cutWeight 2) (fun _ => p_4_4_0_0_0.initialMass) p_4_4_0_0_0_pointTab p_4_4_0_0_0_pointRun]; decide +kernel
theorem p_4_4_0_0_0_valid : p_4_4_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_4_4_0_0_0 W50 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_4_4_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_4_4_0_0_0
section Prof_p_8_0_0_0_0
def p_8_0_0_0_0 : Profile := ⟨HS189, ML411, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def p_8_0_0_0_0_seedTab (i : ℕ) : Mass := ML115.getD i (fun _ => 0)
private theorem p_8_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_8_0_0_0_0.cutWeight 0) i k = p_8_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_8_0_0_0_0.cutWeight 0) p_8_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_8_0_0_0_0_seedLimit_eq : p_8_0_0_0_0.seedLimit = 2050081368 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_8_0_0_0_0.cutWeight 0) p_8_0_0_0_0.history p_8_0_0_0_0_seedTab p_8_0_0_0_0_seedRun]; decide +kernel
private def p_8_0_0_0_0_pointTab (i : ℕ) : Mass := ML116.getD i (fun _ => 0)
private theorem p_8_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_8_0_0_0_0.cutWeight 2) i k = p_8_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_8_0_0_0_0.cutWeight 2) p_8_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_8_0_0_0_0_pointLimit_eq : p_8_0_0_0_0.pointLimit = 1146264737163 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_8_0_0_0_0.cutWeight 2) (fun _ => p_8_0_0_0_0.initialMass) p_8_0_0_0_0_pointTab p_8_0_0_0_0_pointRun]; decide +kernel
theorem p_8_0_0_0_0_valid : p_8_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_8_0_0_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_8_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_8_0_0_0_0
section Prof_p_1_1_0_0_0
def p_1_1_0_0_0 : Profile := ⟨HS190, ML412, [], [], ![0, 0, 0, 0], 0, 0, 320, 8360⟩
private def p_1_1_0_0_0_seedTab (i : ℕ) : Mass := ML7.getD i (fun _ => 0)
private theorem p_1_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_1_0_0_0.cutWeight 0) i k = p_1_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_1_1_0_0_0.cutWeight 0) p_1_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_1_1_0_0_0_seedLimit_eq : p_1_1_0_0_0.seedLimit = 2130723181 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_1_1_0_0_0.cutWeight 0) p_1_1_0_0_0.history p_1_1_0_0_0_seedTab p_1_1_0_0_0_seedRun]; decide +kernel
private def p_1_1_0_0_0_pointTab (i : ℕ) : Mass := ML8.getD i (fun _ => 0)
private theorem p_1_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_1_0_0_0.cutWeight 2) i k = p_1_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_1_1_0_0_0.cutWeight 2) p_1_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_1_1_0_0_0_pointLimit_eq : p_1_1_0_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_1_1_0_0_0.cutWeight 2) (fun _ => p_1_1_0_0_0.initialMass) p_1_1_0_0_0_pointTab p_1_1_0_0_0_pointRun]; decide +kernel
theorem p_1_1_0_0_0_valid : p_1_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_1_1_0_0_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_1_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_1_1_0_0_0
section Prof_pk2_8_8_0_0
def pk2_8_8_0_0 : Profile := ⟨HS282, ML534, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def pk2_8_8_0_0_seedTab (i : ℕ) : Mass := ML529.getD i (fun _ => 0)
private theorem pk2_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_8_8_0_0.cutWeight 0) i k = pk2_8_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_8_8_0_0.cutWeight 0) pk2_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_8_8_0_0_seedLimit_eq : pk2_8_8_0_0.seedLimit = 6146145433 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_8_8_0_0.cutWeight 0) pk2_8_8_0_0.history pk2_8_8_0_0_seedTab pk2_8_8_0_0_seedRun]; decide +kernel
private def pk2_8_8_0_0_pointTab (i : ℕ) : Mass := ML530.getD i (fun _ => 0)
private theorem pk2_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_8_8_0_0.cutWeight 2) i k = pk2_8_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_8_8_0_0.cutWeight 2) pk2_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_8_8_0_0_pointLimit_eq : pk2_8_8_0_0.pointLimit = 1146264737163 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_8_8_0_0.cutWeight 2) (fun _ => pk2_8_8_0_0.initialMass) pk2_8_8_0_0_pointTab pk2_8_8_0_0_pointRun]; decide +kernel
theorem pk2_8_8_0_0_valid : pk2_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_8_8_0_0 W76 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_8_8_0_0
section Prof_p_2_2_2_0_0
def p_2_2_2_0_0 : Profile := ⟨HS283, ML535, [], [], ![0, 0, 0, 0], 0, 0, 320, 8360⟩
private def p_2_2_2_0_0_seedTab (i : ℕ) : Mass := ML336.getD i (fun _ => 0)
private theorem p_2_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_2_2_2_0_0.cutWeight 0) i k = p_2_2_2_0_0_seedTab i k := running_eq_table_fast 25 (p_2_2_2_0_0.cutWeight 0) p_2_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_2_2_2_0_0_seedLimit_eq : p_2_2_2_0_0.seedLimit = 1548482577 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_2_2_2_0_0.cutWeight 0) p_2_2_2_0_0.history p_2_2_2_0_0_seedTab p_2_2_2_0_0_seedRun]; decide +kernel
private def p_2_2_2_0_0_pointTab (i : ℕ) : Mass := ML337.getD i (fun _ => 0)
private theorem p_2_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_2_2_2_0_0.cutWeight 2) i k = p_2_2_2_0_0_pointTab i k := running_eq_table_fast 25 (p_2_2_2_0_0.cutWeight 2) p_2_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_2_2_2_0_0_pointLimit_eq : p_2_2_2_0_0.pointLimit = 1146264737163 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_2_2_2_0_0.cutWeight 2) (fun _ => p_2_2_2_0_0.initialMass) p_2_2_2_0_0_pointTab p_2_2_2_0_0_pointRun]; decide +kernel
theorem p_2_2_2_0_0_valid : p_2_2_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_2_2_2_0_0 W57 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_2_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_2_2_2_0_0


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
private def vx2:Vec:=![1233111520834,68792617745,10494902534,264512445]
private def vx3:Vec:=![2144254638523,114491107650,16953919168,429532490]
private def vx4:Vec:=![574946430655,53264214917,8003432515,325182630]
private def vx5:Vec:=![1856443296684,80683537023,12552338184,224588257]
private def vx6:Vec:=![25122010101851,0,0,0]
private def vx7:Vec:=![1567778436688,59223334966,4718754320,178676067]
private def vx8:Vec:=![1889963940102,123367438428,23091681861,506273204]
private def vx9:Vec:=![1278710298670,108586673748,21102182166,556381642]
private def vx10:Vec:=![1889963928216,123367639807,23091682047,506272005]
private def vx11:Vec:=![1889963928216,123367336465,23091682047,506271992]
private def vx12:Vec:=![1889963934079,123367453124,23091681862,506273204]
private def vx13:Vec:=![1889963934079,123367602123,23091681861,506273204]
private def vx14:Vec:=![2458473886440,134545348558,24734594011,470704114]
private def vx15:Vec:=![2458473886440,134545347450,24734594011,470704114]
private def vx16:Vec:=![2458473886440,134545516433,24734594011,470704114]
private def vx17:Vec:=![1889963920996,123367358496,23091681636,506272114]
private def vx18:Vec:=![1889963920996,123367354485,23091681635,506272113]
private def vx19:Vec:=![1889963920996,123367358495,23091681636,506272113]
private def vx20:Vec:=![3486888656964,150901720326,27360553375,422345981]
private def vx21:Vec:=![1889963923369,123367350139,23091681637,506272128]
private def vx22:Vec:=![2322629136576,115181939472,18364266421,395424188]
private def vx23:Vec:=![1643633395989,102375705684,16641322597,438597945]
private def vx24:Vec:=![1889963920996,123367358496,23091681635,506271906]
private def vx25:Vec:=![2144254645114,114490980004,16953919374,429532503]
private def vx26:Vec:=![2144254639553,114490952910,16953919376,429532490]
private def vx27:Vec:=![3486888656964,150901721721,27360553330,422344811]
private def vx28:Vec:=![1278710303119,108586667846,21102182587,556381484]
private def vx29:Vec:=![1278710313107,108586757678,21102181992,556382676]
private def vx30:Vec:=![1278710313107,108586757678,21102181991,556382676]
private def vx31:Vec:=![478314692287,31364744823,3624590114,142034207]
private def vx32:Vec:=![1515229173735,101591014274,15341267406,477363321]
private def vx33:Vec:=![2144254641506,114490952910,16953919375,429532552]
private def vx34:Vec:=![1278710298670,108586673747,21102182166,556381642]
private def vx35:Vec:=![1278710303119,108586667845,21102182587,556381485]
private def vx36:Vec:=![2458473870258,134545352768,24734594086,470704117]
private def vx37:Vec:=![2458473870258,134545352768,24734594084,470704116]
private def vx38:Vec:=![1515229162174,101591020549,15341267404,477363290]
private def vx39:Vec:=![1278710298670,108586673747,21102182222,556381642]
private def vx40:Vec:=![2144254632650,114490952910,16953919375,429532490]
private def vx41:Vec:=![1164446075197,92504086398,14324132360,512602426]
private def vx42:Vec:=![26360447061981,0,0,0]
private def vx43:Vec:=![2458473872520,134545636162,24734594131,470704114]
private def vx44:Vec:=![2458473872520,134545348557,24734593862,470704114]
private def vx45:Vec:=![25297004233451,0,0,0]
private def vx46:Vec:=![0,0,157282875,0]
private def vx47:Vec:=![2144254643553,114490978433,16953919420,429532490]
private def vx48:Vec:=![2144254643553,114490978433,16953919375,429532490]
private def vx49:Vec:=![867039903889,46172425747,2699214416,231852765]
private def rt0:Nat×Nat:=(170456489,1529890)
private def rt1:Nat×Nat:=(202924386,1260898)
private def rt2:Nat×Nat:=(146945252,1798459)
private def rt3:Nat×Nat:=(129133709,2066761)
private def rt4:Nat×Nat:=(250671290,991188)
private def rt5:Nat×Nat:=(111017616,2433995)
private def rt6:Nat×Nat:=(115173309,2334881)
private def rt7:Nat×Nat:=(101452736,2674906)
private def rt8:Nat×Nat:=(118916216,2262996)
private def rt9:Nat×Nat:=(103936890,2602873)
private def rt10:Nat×Nat:=(103377428,2619096)
private def rt11:Nat×Nat:=(59588243,4648816)
private def rt12:Nat×Nat:=(61759603,4477099)
private def rt13:Nat×Nat:=(94698056,2870771)
private def rt14:Nat×Nat:=(327800896,720094)
private def rt15:Nat×Nat:=(131540992,2030499)
private def rt16:Nat×Nat:=(64122264,4310718)
private def rt17:Nat×Nat:=(114749288,2344994)
private def rt18:Nat×Nat:=(67782571,4071088)
private def rt19:Nat×Nat:=(102771088,2636678)
private def rt20:Nat×Nat:=(124640788,2153051)
private def rt21:Nat×Nat:=(93544212,2910746)
private def rt22:Nat×Nat:=(149525600,1768984)
private def rt23:Nat×Nat:=(47881041,5815068)
private def rt24:Nat×Nat:=(52610033,5279919)
private def rt25:Nat×Nat:=(98935012,2747912)
private def rt26:Nat×Nat:=(181103710,1441679)
private def rt27:Nat×Nat:=(53571243,5185805)
private def rt28:Nat×Nat:=(48324238,5762438)
private def rt29:Nat×Nat:=(104504932,2589325)
private def rt30:Nat×Nat:=(139055090,1917312)
private def rt31:Nat×Nat:=(90528956,3015212)
private def rt32:Nat×Nat:=(83918506,3262990)
private def rt33:Nat×Nat:=(189931564,1368542)
private def rt34:Nat×Nat:=(54449544,5099809)
private def rt35:Nat×Nat:=(177858310,1468567)
private def rt36:Nat×Nat:=(46686162,5970308)
private def rt37:Nat×Nat:=(184666804,1412159)
private def rt38:Nat×Nat:=(110315244,2450747)
private def rt39:Nat×Nat:=(124840903,2149207)
private def rt40:Nat×Nat:=(160358840,1645235)
private def rt41:Nat×Nat:=(126437629,2118541)
private def rt42:Nat×Nat:=(133377833,2002830)
private def rt43:Nat×Nat:=(156478065,1689566)
private def rt44:Nat×Nat:=(86967603,3138598)
private def rt45:Nat×Nat:=(156373650,1690758)
private def rt46:Nat×Nat:=(150249421,1760716)
private def rt47:Nat×Nat:=(101471376,2674365)
private def rt48:Nat×Nat:=(95996894,2833108)
private def rt49:Nat×Nat:=(111977104,2411111)
private def rt50:Nat×Nat:=(150077360,1762681)
private def rt51:Nat×Nat:=(150077459,1762680)
private def rt52:Nat×Nat:=(146542872,1804521)
private def rt53:Nat×Nat:=(156266565,1691982)
private def rt54:Nat×Nat:=(190712883,1362069)
private def rt55:Nat×Nat:=(58978492,4697037)
private def rt56:Nat×Nat:=(59634677,4645144)
private def rt57:Nat×Nat:=(171767955,1519024)
private def rt58:Nat×Nat:=(90240669,3025200)
private def rt59:Nat×Nat:=(102536472,2643481)
private def rt60:Nat×Nat:=(139940978,1903967)
private def rt61:Nat×Nat:=(196146969,1317048)
private def rt62:Nat×Nat:=(194872559,1327606)
private def rt63:Nat×Nat:=(139055189,1917310)
private def rt64:Nat×Nat:=(149906321,1764635)
private def rt65:Nat×Nat:=(176318305,1481325)
private def rt66:Nat×Nat:=(199860939,1286278)
private def rt67:Nat×Nat:=(125424878,2137992)
private def rt68:Nat×Nat:=(134761449,1981988)
private def rt69:Nat×Nat:=(146856485,1799796)
private def rt70:Nat×Nat:=(45017099,6196547)
private def rt71:Nat×Nat:=(60721902,4559163)
private def rt72:Nat×Nat:=(136180324,1960615)
private def rt73:Nat×Nat:=(76121512,3609572)
private def rt74:Nat×Nat:=(71145536,3871553)
private def rt75:Nat×Nat:=(129144715,2066595)
private def rt76:Nat×Nat:=(90695503,3009442)
private def rt77:Nat×Nat:=(98217273,2768724)
private def rt78:Nat×Nat:=(210384130,1218760)
private def rt79:Nat×Nat:=(76480405,3592543)
private def rt80:Nat×Nat:=(102265761,2651330)
private def rt81:Nat×Nat:=(61144180,4525769)
private def rt82:Nat×Nat:=(184666903,1412159)
private def rt83:Nat×Nat:=(87342188,3125620)
private def rt84:Nat×Nat:=(93909551,2898089)
private def rt85:Nat×Nat:=(69859223,3941792)
private def rt86:Nat×Nat:=(167211117,1566962)
private def rt87:Nat×Nat:=(142906256,1859300)
private def rt88:Nat×Nat:=(86836416,3143950)
private def rt89:Nat×Nat:=(49801873,5586970)
private def rt90:Nat×Nat:=(146473114,1805571)
private def rt91:Nat×Nat:=(122145302,2200978)
private def rt92:Nat×Nat:=(156386504,1690612)
private def rt93:Nat×Nat:=(140450928,1896286)
private def rt94:Nat×Nat:=(190539295,1363507)
private def rt95:Nat×Nat:=(112086814,2408495)
private def rt96:Nat×Nat:=(169390824,1542063)
private def rt97:Nat×Nat:=(185078992,1408744)
private def rt98:Nat×Nat:=(90102043,3030003)
private def rt99:Nat×Nat:=(132793110,2011638)
private def rt100:Nat×Nat:=(150249559,1760714)
private def rt101:Nat×Nat:=(105012439,2577221)
private def rt102:Nat×Nat:=(89140738,3063308)
private def rt103:Nat×Nat:=(79766743,3436608)
private def rt104:Nat×Nat:=(71159659,3870782)
private def rt105:Nat×Nat:=(210838010,1216196)
private def rt106:Nat×Nat:=(120178247,2238757)
private def rt107:Nat×Nat:=(64516387,4282963)
private def rt108:Nat×Nat:=(98001004,2774995)
private def rt109:Nat×Nat:=(74761624,3674098)
private def rt110:Nat×Nat:=(116414563,2311042)
private def rt111:Nat×Nat:=(63476833,4356170)
private def rt112:Nat×Nat:=(48487717,5743025)
private def rt113:Nat×Nat:=(70248016,3920562)
private def rt114:Nat×Nat:=(58912470,4702258)
private def rt115:Nat×Nat:=(105411318,2567707)
private def rt116:Nat×Nat:=(70416887,3911341)
private def rt117:Nat×Nat:=(73291532,3754372)
private def rt118:Nat×Nat:=(143212513,1854687)
private def rt119:Nat×Nat:=(152106445,1739503)
private def rt120:Nat×Nat:=(186321203,1398453)
private def rt121:Nat×Nat:=(168376610,1553648)
private def rt122:Nat×Nat:=(65796591,4194739)
private def rt123:Nat×Nat:=(34607117,8100443)
private def rt124:Nat×Nat:=(70206682,3922819)
private def rt125:Nat×Nat:=(114641674,2347561)
private def rt126:Nat×Nat:=(83939009,3262154)
private def rt127:Nat×Nat:=(149373537,1770721)
private def rt128:Nat×Nat:=(149906459,1764633)
private def rt129:Nat×Nat:=(173498508,1504687)
private def rt130:Nat×Nat:=(179934074,1451369)
private def rt131:Nat×Nat:=(79846092,3432843)
private def rt132:Nat×Nat:=(136066515,1962330)
private def rt133:Nat×Nat:=(135338158,1973301)
private def rt134:Nat×Nat:=(189931663,1368541)
private def rt135:Nat×Nat:=(104363720,2592693)
private def rt136:Nat×Nat:=(128164869,2085368)
private def rt137:Nat×Nat:=(134761623,1981986)
private def rt138:Nat×Nat:=(29668532,9470750)
private def rt139:Nat×Nat:=(60187886,4601395)
private def rt140:Nat×Nat:=(134719667,1982618)
private def rt141:Nat×Nat:=(141518684,1880202)
private def rt142:Nat×Nat:=(55014930,5044451)
private def rt143:Nat×Nat:=(149638879,1767690)
private def rt144:Nat×Nat:=(71343859,3860724)
private def rt145:Nat×Nat:=(131862007,2025663)
private def rt146:Nat×Nat:=(63163352,4378246)
private def rt147:Nat×Nat:=(156106893,1693806)
private def rt148:Nat×Nat:=(79517422,3448438)
private def rt149:Nat×Nat:=(71758648,3838075)
private def rt150:Nat×Nat:=(213345076,1202034)
private def rt151:Nat×Nat:=(100659985,2697893)
private def rt152:Nat×Nat:=(48701852,5717597)
private def rt153:Nat×Nat:=(135908863,1964704)
private def rt154:Nat×Nat:=(65015374,4247824)
private def rt155:Nat×Nat:=(119942357,2243288)
private def rt156:Nat×Nat:=(56832736,4880866)
private def rt157:Nat×Nat:=(49458089,5627794)
private def rt158:Nat×Nat:=(74379165,3694982)
private def rt159:Nat×Nat:=(143417427,1851600)
private def rt160:Nat×Nat:=(67635423,4080250)
private def rt161:Nat×Nat:=(203944039,1255138)
private def rt162:Nat×Nat:=(95488377,2847854)
private def rt163:Nat×Nat:=(86054496,3175849)
private def rt164:Nat×Nat:=(149969309,1763915)
private def rt165:Nat×Nat:=(166463936,1575497)
private def rt166:Nat×Nat:=(94884902,2865353)
private def rt167:Nat×Nat:=(66234220,4167491)
private def rt168:Nat×Nat:=(146071824,1811616)
private def rt169:Nat×Nat:=(81633830,3356197)
private def rt170:Nat×Nat:=(76657855,3584123)
private def rt171:Nat×Nat:=(66308048,4162895)
private def rt172:Nat×Nat:=(139295558,1913689)
private def rt173:Nat×Nat:=(91388195,2985443)
private def rt174:Nat×Nat:=(102768534,2636752)
private def rt175:Nat×Nat:=(120830387,2226232)
private def rt176:Nat×Nat:=(113953675,2363970)
private def rt177:Nat×Nat:=(108755522,2487947)
private def rt178:Nat×Nat:=(127046842,2106841)
private def rt179:Nat×Nat:=(114924887,2340806)
private def rt180:Nat×Nat:=(162046275,1625960)
private def rt181:Nat×Nat:=(115834781,2322177)
private def rt182:Nat×Nat:=(102103743,2656029)
private def rt183:Nat×Nat:=(92797527,2936616)
private def rt184:Nat×Nat:=(59293802,4672101)
private def rt185:Nat×Nat:=(194746028,1328655)
private def rt186:Nat×Nat:=(129590811,2059875)
private def rt187:Nat×Nat:=(57976022,4779975)
private def rt188:Nat×Nat:=(165749033,1583663)
private def rt189:Nat×Nat:=(149711969,1766855)
private def rt190:Nat×Nat:=(49734458,5594976)
private def rt191:Nat×Nat:=(47144296,5910787)
private def rt192:Nat×Nat:=(65543606,4210626)
private def rt193:Nat×Nat:=(56208405,4935961)
private def rt194:Nat×Nat:=(48061788,5793604)
private def rt195:Nat×Nat:=(65560194,4209457)
private def rt196:Nat×Nat:=(75320734,3647569)
private def rt197:Nat×Nat:=(64393920,4291588)
private def rt198:Nat×Nat:=(99448305,2733028)
private def rt199:Nat×Nat:=(91325180,2987626)
private def rt200:Nat×Nat:=(138522306,1925337)
private def rt201:Nat×Nat:=(76416195,3595590)
private def rt202:Nat×Nat:=(85880932,3182930)
private def rt203:Nat×Nat:=(107022193,2529287)
private def rt204:Nat×Nat:=(106932191,2531434)
private def rt205:Nat×Nat:=(58375516,4744722)
private def rt206:Nat×Nat:=(80846704,3388309)
private def rt207:Nat×Nat:=(164587990,1596926)
private def rt208:Nat×Nat:=(159207835,1658383)
private def rt209:Nat×Nat:=(129134425,2066750)
private def rt210:Nat×Nat:=(146231440,1809212)
private def rt211:Nat×Nat:=(103309343,2621070)
private def rt212:Nat×Nat:=(101854159,2663266)
private def rt213:Nat×Nat:=(227320630,1123090)
private def rt214:Nat×Nat:=(63848396,4330004)
private def rt215:Nat×Nat:=(147382897,1793460)
private def rt216:Nat×Nat:=(149555861,1768638)
private def rt217:Nat×Nat:=(34940414,8021327)
private def rt218:Nat×Nat:=(161038676,1637470)
private def rt219:Nat×Nat:=(147798014,1788718)
private def rt220:Nat×Nat:=(143924548,1843961)
private def rt221:Nat×Nat:=(195931937,1318830)
private def rt222:Nat×Nat:=(149388094,1770555)
private def rt223:Nat×Nat:=(203888051,1255455)
private def rt224:Nat×Nat:=(138668245,1923139)
private def rt225:Nat×Nat:=(139055245,1917309)
private def rt226:Nat×Nat:=(66340345,4160884)
private def rt227:Nat×Nat:=(43165403,6468074)
private def rt228:Nat×Nat:=(153092858,1728235)
private def rt229:Nat×Nat:=(59842684,4628694)
private def rt230:Nat×Nat:=(38937592,7183328)
private def rt231:Nat×Nat:=(113129537,2383626)
private def rt232:Nat×Nat:=(139055228,1917310)
private def rt233:Nat×Nat:=(196847484,1311244)
private def rt234:Nat×Nat:=(173806881,1502132)
private def rt235:Nat×Nat:=(149060826,1774293)
private def rt236:Nat×Nat:=(103921018,2603333)
private def rt237:Nat×Nat:=(178513698,1463137)
private def rt238:Nat×Nat:=(147483389,1792312)
private def rt239:Nat×Nat:=(128904795,2071157)
private def rt240:Nat×Nat:=(129414426,2062532)
private def rt241:Nat×Nat:=(107233710,2524243)
private def rt242:Nat×Nat:=(114861112,2342327)
private def rt243:Nat×Nat:=(164278188,1600465)
private def rt244:Nat×Nat:=(129076461,2067860)
private def rt245:Nat×Nat:=(137376956,1942590)
private def rt246:Nat×Nat:=(139241765,1914500)
private def rt247:Nat×Nat:=(149595804,1768182)
private def rt248:Nat×Nat:=(88289679,3092793)
private def rt249:Nat×Nat:=(139241863,1914498)
private def rt250:Nat×Nat:=(139444913,1911440)
private def rt251:Nat×Nat:=(149640087,1767676)
private def rt252:Nat×Nat:=(80006294,3425241)
private def rt253:Nat×Nat:=(139445011,1911438)
private def rt254:Nat×Nat:=(169390923,1542062)
private def rt255:Nat×Nat:=(137496070,1940796)
private def rt256:Nat×Nat:=(81509165,3361283)
private def rt257:Nat×Nat:=(124533687,2155108)
private def rt258:Nat×Nat:=(112107136,2408010)
private def rt259:Nat×Nat:=(123867710,2167898)
private def rt260:Nat×Nat:=(85003016,3218746)
private def rt261:Nat×Nat:=(159207934,1658382)
private def rt262:Nat×Nat:=(124129756,2162866)
private def rt263:Nat×Nat:=(162297679,1623088)
private def rt264:Nat×Nat:=(139277588,1913960)
private def rt265:Nat×Nat:=(238074299,1062345)
private def rt266:Nat×Nat:=(101838321,2663725)
private def rt267:Nat×Nat:=(114980893,2339470)
private def rt268:Nat×Nat:=(218205669,1174578)
private def rt269:Nat×Nat:=(176995958,1475711)
private def rt270:Nat×Nat:=(226801536,1126022)
private def rt271:Nat×Nat:=(150580270,1756936)
private def rt272:Nat×Nat:=(190003783,1367943)
private def rt273:Nat×Nat:=(133888681,1995135)
private def rt274:Nat×Nat:=(65150004,4238343)
private def rt275:Nat×Nat:=(227060310,1124560)
private def rt276:Nat×Nat:=(101738238,2666627)
private def rt277:Nat×Nat:=(159357452,1656674)
private def rt278:Nat×Nat:=(142478090,1865750)
private def rt279:Nat×Nat:=(114971009,2339706)
private def rt280:Nat×Nat:=(134133960,1991440)
private def rt281:Nat×Nat:=(142582276,1864180)
private def rt282:Nat×Nat:=(121908360,2205529)
private def rt283:Nat×Nat:=(57814141,4794261)
private def rt284:Nat×Nat:=(31748140,8841564)
private def rt285:Nat×Nat:=(47803403,5825154)
private def rt286:Nat×Nat:=(143212668,1854685)
private def rt287:Nat×Nat:=(163609738,1608100)
private def rt288:Nat×Nat:=(123502060,2174921)
private def rt289:Nat×Nat:=(151989629,1740837)
private def rt290:Nat×Nat:=(133375445,2002866)
private def rt291:Nat×Nat:=(220923774,1159224)
private def rt292:Nat×Nat:=(80404011,3406370)
private def rt293:Nat×Nat:=(106536519,2540871)
private def rt294:Nat×Nat:=(73756009,3729009)
private def rt295:Nat×Nat:=(55871302,4965709)
private def rt296:Nat×Nat:=(158093198,1671116)
private def rt297:Nat×Nat:=(151323544,1748446)
private def rt298:Nat×Nat:=(115273658,2332954)
private def rt299:Nat×Nat:=(137861107,1935297)
private def rt300:Nat×Nat:=(148447158,1781303)
private def rt301:Nat×Nat:=(189844333,1369264)
private def rt302:Nat×Nat:=(145737015,1816659)
private def rt303:Nat×Nat:=(205157755,1248282)
private def rt304:Nat×Nat:=(155937193,1695744)
private def rt305:Nat×Nat:=(168445802,1552858)
private def rt306:Nat×Nat:=(180036781,1450518)
private def rt307:Nat×Nat:=(150258647,1760610)
private def rt308:Nat×Nat:=(139407416,1912004)
private def rt309:Nat×Nat:=(194777558,1328393)
private def rt310:Nat×Nat:=(127239615,2103138)
private def rt311:Nat×Nat:=(188617318,1379430)
private def rt312:Nat×Nat:=(152762694,1732006)
private def rt313:Nat×Nat:=(96605947,2815448)
private def rt314:Nat×Nat:=(204605237,1251404)
private def rt315:Nat×Nat:=(129390771,2062889)
private def rt316:Nat×Nat:=(118416151,2272600)
private def rt317:Nat×Nat:=(91413323,2984573)
private def rt318:Nat×Nat:=(148270872,1783317)
private def rt319:Nat×Nat:=(141960014,1873554)
private def rt320:Nat×Nat:=(205002891,1249157)
private def rt321:Nat×Nat:=(129642244,2059101)
private def rt322:Nat×Nat:=(122403871,2196012)
private def rt323:Nat×Nat:=(129740179,2057625)
private def rt324:Nat×Nat:=(121322833,2216775)
private def rt325:Nat×Nat:=(169715551,1538353)
private def rt326:Nat×Nat:=(58469911,4737257)
private def rt327:Nat×Nat:=(191601718,1354705)
private def rt328:Nat×Nat:=(71578800,3847895)
private def rt329:Nat×Nat:=(114210782,2357837)
private def rt330:Nat×Nat:=(58538723,4731815)
private def rt331:Nat×Nat:=(71692346,3841695)
private def rt332:Nat×Nat:=(148485344,1780867)
private def rt333:Nat×Nat:=(96133951,2829134)
private def rt334:Nat×Nat:=(139306964,1913518)
private def rt335:Nat×Nat:=(85831169,3184960)
private def rt336:Nat×Nat:=(154078558,1716975)
private def rt337:Nat×Nat:=(82554609,3318633)
private def rt338:Nat×Nat:=(184855926,1410593)
private def rt339:Nat×Nat:=(177987695,1467495)
private def rt340:Nat×Nat:=(185198538,1407754)
private def rt341:Nat×Nat:=(187424957,1389309)
private def rt342:Nat×Nat:=(179745258,1452934)
private def rt343:Nat×Nat:=(185198439,1407755)
private def rt344:Nat×Nat:=(179177348,1457639)
private def rt345:Nat×Nat:=(63999056,4319395)
private def rt346:Nat×Nat:=(145934946,1813678)
private def rt347:Nat×Nat:=(93494015,2912486)
private def rt348:Nat×Nat:=(191111071,1358770)
private def rt349:Nat×Nat:=(182267055,1432041)
private def rt350:Nat×Nat:=(81876664,3346290)
private def rt351:Nat×Nat:=(159012701,1660612)
private def rt352:Nat×Nat:=(145454293,1820918)
private def rt353:Nat×Nat:=(82682491,3313415)
private def rt354:Nat×Nat:=(150474657,1758143)
private def rt355:Nat×Nat:=(90106435,3029851)
private def rt356:Nat×Nat:=(140370020,1897504)
private def rt357:Nat×Nat:=(82449813,3322908)
private def rt358:Nat×Nat:=(144298452,1838329)
private def rt359:Nat×Nat:=(117160942,2296707)
private def rt360:Nat×Nat:=(84442270,3241623)
private def rt361:Nat×Nat:=(246075415,1017149)
private def rt362:Nat×Nat:=(117992675,2280733)
private def rt363:Nat×Nat:=(114038405,2361949)
private def rt364:Nat×Nat:=(119044011,2260541)
private def rt365:Nat×Nat:=(65410517,4219998)
private def rt366:Nat×Nat:=(83520486,3279228)
private def rt367:Nat×Nat:=(79360527,3455882)
private def rt368:Nat×Nat:=(86794273,3145669)
private def rt369:Nat×Nat:=(74040670,3713466)
private def rt370:Nat×Nat:=(148498744,1780714)
private def rt371:Nat×Nat:=(72689321,3787256)
private def rt372:Nat×Nat:=(63344993,4365454)
private def rt373:Nat×Nat:=(151153828,1750385)
private def rt374:Nat×Nat:=(160674098,1641634)
private def rt375:Nat×Nat:=(57994466,4778348)
private def rt376:Nat×Nat:=(80823167,3389270)
private def rt377:Nat×Nat:=(139972016,1903500)
private def rt378:Nat×Nat:=(72112860,3818733)
private def rt379:Nat×Nat:=(225301192,1134497)
private def rt380:Nat×Nat:=(106251158,2547677)
private def rt381:Nat×Nat:=(126710484,2113301)
private def rt382:Nat×Nat:=(72795503,3781458)
private def rt383:Nat×Nat:=(117781435,2284790)
private def rt384:Nat×Nat:=(63434255,4359168)
private def rt385:Nat×Nat:=(76437274,3594589)
private def rt386:Nat×Nat:=(69073545,3990710)
private def rt387:Nat×Nat:=(166562581,1574370)
private def rt388:Nat×Nat:=(85219670,3209907)
private def rt389:Nat×Nat:=(94249637,2886307)
private def rt390:Nat×Nat:=(116448194,2310396)
private def rt391:Nat×Nat:=(148704267,1778366)
private def rt392:Nat×Nat:=(114577411,2349093)
private def rt393:Nat×Nat:=(126066892,2125661)
private def rt394:Nat×Nat:=(133698656,1997997)
private def rt395:Nat×Nat:=(147302255,1794381)
private def rt396:Nat×Nat:=(171161891,1524045)
private def rt397:Nat×Nat:=(141116044,1886267)
private def rt398:Nat×Nat:=(145610394,1818567)
private def rt399:Nat×Nat:=(93732803,2904213)
private def rt400:Nat×Nat:=(114335060,2354873)
private def rt401:Nat×Nat:=(73419900,3747363)
private def rt402:Nat×Nat:=(54746066,5070776)
private def rt403:Nat×Nat:=(124202124,2161476)
private def rt404:Nat×Nat:=(70145676,3926150)
private def rt405:Nat×Nat:=(65169701,4236956)
private def rt406:Nat×Nat:=(152791366,1731679)
private def rt407:Nat×Nat:=(55339904,5012633)
private def rt408:Nat×Nat:=(147588830,1791108)
private def rt409:Nat×Nat:=(86520540,3156836)
private def rt410:Nat×Nat:=(88456022,3087030)
private def rt411:Nat×Nat:=(209935133,1221296)
private def rt412:Nat×Nat:=(126216318,2122792)
private def rt413:Nat×Nat:=(68481940,4027544)
private def rt414:Nat×Nat:=(56137412,4942225)
private def rt415:Nat×Nat:=(54830381,5062521)
private def rt416:Nat×Nat:=(110034142,2457452)
private def rt417:Nat×Nat:=(108509746,2493809)
private def rt418:Nat×Nat:=(97081084,2801670)
private def rt419:Nat×Nat:=(124872085,2148609)
private def rt420:Nat×Nat:=(139649758,1908354)
private def rt421:Nat×Nat:=(139649857,1908352)
private def rt422:Nat×Nat:=(57017519,4864559)
private def rt423:Nat×Nat:=(72417129,3802119)
private def rt424:Nat×Nat:=(66540210,4148440)
private def rt425:Nat×Nat:=(58723740,4717183)
private def rt426:Nat×Nat:=(71454163,3854701)
private def rt427:Nat×Nat:=(66733360,4136414)
private def rt428:Nat×Nat:=(77106125,3562853)
private def rt429:Nat×Nat:=(124304950,2159501)
private def rt430:Nat×Nat:=(62195692,4446389)
private def rt431:Nat×Nat:=(103224497,2623530)
private def rt432:Nat×Nat:=(116854719,2302588)
private def rt433:Nat×Nat:=(110244615,2452432)
private def rt434:Nat×Nat:=(103185217,2624669)
private def rt435:Nat×Nat:=(216762443,1182730)
private def rt436:Nat×Nat:=(105205666,2572612)
private def rt437:Nat×Nat:=(119148723,2258530)
private def rt438:Nat×Nat:=(116849158,2302695)
private def rt439:Nat×Nat:=(125239119,2141559)
private def rt440:Nat×Nat:=(116153973,2316047)
private def rt441:Nat×Nat:=(112270156,2404122)
private def rt442:Nat×Nat:=(96350473,2822856)
private def rt443:Nat×Nat:=(114182024,2358523)
private def rt444:Nat×Nat:=(104276565,2594772)
private def rt445:Nat×Nat:=(121088227,2221280)
private def rt446:Nat×Nat:=(101550786,2672063)
private def rt447:Nat×Nat:=(62156218,4449169)
private def rt448:Nat×Nat:=(77555828,3541515)
private def rt449:Nat×Nat:=(71678909,3842429)
private def rt450:Nat×Nat:=(63862439,4329015)
private def rt451:Nat×Nat:=(76593108,3587195)
private def rt452:Nat×Nat:=(71872059,3831882)
private def rt453:Nat×Nat:=(82244824,3331271)
private def rt454:Nat×Nat:=(124282876,2159925)
private def rt455:Nat×Nat:=(67326221,4099501)
private def rt456:Nat×Nat:=(115240505,2333590)
private def rt457:Nat×Nat:=(107010834,2529558)
private def rt458:Nat×Nat:=(101152990,2683597)
private def rt459:Nat×Nat:=(113507097,2374621)
private def rt460:Nat×Nat:=(105778841,2558942)
private def rt461:Nat×Nat:=(122823282,2187957)
private def rt462:Nat×Nat:=(105466534,2566390)
private def rt463:Nat×Nat:=(117617562,2287937)
private def rt464:Nat×Nat:=(115139150,2335696)
private def rt465:Nat×Nat:=(112186234,2406124)
private def rt466:Nat×Nat:=(117695429,2286442)
private def rt467:Nat×Nat:=(118615574,2268770)
private def rt468:Nat×Nat:=(105187535,2573045)
private def rt469:Nat×Nat:=(106227428,2548243)
private def rt470:Nat×Nat:=(101015654,2687580)
private def rt471:Nat×Nat:=(98850663,2750358)
private def rt472:Nat×Nat:=(97720598,2783126)
private def rt473:Nat×Nat:=(102286169,2650739)
private def rt474:Nat×Nat:=(106150661,2550074)
private def rt475:Nat×Nat:=(108175151,2501789)
private def rt476:Nat×Nat:=(118646732,2268171)
private def rt477:Nat×Nat:=(110080871,2456337)
private def rt478:Nat×Nat:=(98465905,2761515)
private def rt479:Nat×Nat:=(75320308,3647589)
private def rt480:Nat×Nat:=(202458081,1264761)
private def rt481:Nat×Nat:=(162064438,1625752)
private def rt482:Nat×Nat:=(152188346,1738567)
private def rt483:Nat×Nat:=(93761768,2903209)
private def rt484:Nat×Nat:=(78987808,3473568)
private def rt485:Nat×Nat:=(70629562,3899728)
private def rt486:Nat×Nat:=(111847542,2414201)
private def rt487:Nat×Nat:=(66070376,4177693)
private def rt488:Nat×Nat:=(87576442,3117504)
private def rt489:Nat×Nat:=(84070614,3256785)
private def rt490:Nat×Nat:=(136982738,1948528)
private def rt491:Nat×Nat:=(60208130,4599794)
private def rt492:Nat×Nat:=(48545153,5736205)
private def rt493:Nat×Nat:=(48058479,5793997)
private def rt494:Nat×Nat:=(67064768,4115780)
private def rt495:Nat×Nat:=(100413175,2705050)
private def rt496:Nat×Nat:=(83504877,3279865)
private def rt497:Nat×Nat:=(77731429,3533182)
private def rt498:Nat×Nat:=(123552448,2173953)
private def rt499:Nat×Nat:=(56296735,4928166)
private def rt500:Nat×Nat:=(47540530,5859307)
private def rt501:Nat×Nat:=(46870888,5946308)
private def rt502:Nat×Nat:=(94404873,2880928)
private def rt503:Nat×Nat:=(85172905,3211815)
private def rt504:Nat×Nat:=(69515451,3963196)
private def rt505:Nat×Nat:=(70096468,3928837)
private def rt506:Nat×Nat:=(181850646,1435491)
private def rt507:Nat×Nat:=(150972070,1752461)
private def rt508:Nat×Nat:=(82426124,3323874)
private def rt509:Nat×Nat:=(81544397,3359846)
private def rt510:Nat×Nat:=(93472121,2913244)
private def rt511:Nat×Nat:=(78416941,3500655)
private def rt512:Nat×Nat:=(80115830,3420044)
private def rt513:Nat×Nat:=(75098846,3658097)
private def rt514:Nat×Nat:=(84787359,3227544)
private def rt515:Nat×Nat:=(93806272,2901667)
private def rt516:Nat×Nat:=(74273576,3700748)
private def rt517:Nat×Nat:=(88018654,3102183)
private def rt518:Nat×Nat:=(115575583,2327155)
private def rt519:Nat×Nat:=(115679621,2325157)
private def rt520:Nat×Nat:=(129527809,2060824)
private def rt521:Nat×Nat:=(100518133,2702006)
private def rt522:Nat×Nat:=(115361791,2331261)
private def rt523:Nat×Nat:=(104066322,2599786)
private def rt524:Nat×Nat:=(160497302,1643654)
private def rt525:Nat×Nat:=(101080846,2685689)
private def rt526:Nat×Nat:=(111453555,2423598)
private def rt527:Nat×Nat:=(85415743,3201908)
private def rt528:Nat×Nat:=(105147099,2574009)
private def rt529:Nat×Nat:=(93242934,2921184)
private def rt530:Nat×Nat:=(106093387,2551440)
private def rt531:Nat×Nat:=(100178372,2711858)
private def rt532:Nat×Nat:=(123744363,2170267)
private def rt533:Nat×Nat:=(101011014,2687714)
private def rt534:Nat×Nat:=(54327263,5111782)
private def rt535:Nat×Nat:=(63661026,4343199)
private def rt536:Nat×Nat:=(54227099,5121589)
private def rt537:Nat×Nat:=(89005471,3067994)
private def rt538:Nat×Nat:=(60032956,4613647)
private def rt539:Nat×Nat:=(122321870,2197587)
private def rt540:Nat×Nat:=(78768955,3483952)
private def rt541:Nat×Nat:=(77353558,3551112)
private def rt542:Nat×Nat:=(90043565,3032029)
private def rt543:Nat×Nat:=(81088756,3378434)
private def rt544:Nat×Nat:=(86231918,3168611)
private def rt545:Nat×Nat:=(80447653,3404589)
private def rt546:Nat×Nat:=(69057626,3991701)
private def rt547:Nat×Nat:=(63375137,4363332)
private def rt548:Nat×Nat:=(86302895,3165715)
private def rt549:Nat×Nat:=(137328078,1943326)
private def rt550:Nat×Nat:=(77243266,3556346)
private def rt551:Nat×Nat:=(102989610,2630341)
private def rt552:Nat×Nat:=(82945034,3302705)
private def rt553:Nat×Nat:=(49044127,5676952)
private def rt554:Nat×Nat:=(90700135,3009282)
private def rt555:Nat×Nat:=(84208316,3251167)
private def rt556:Nat×Nat:=(136924225,1949410)
private def rt557:Nat×Nat:=(57336963,4836370)
private def rt558:Nat×Nat:=(102772549,2636635)
private def rt559:Nat×Nat:=(48488389,5742945)
private def rt560:Nat×Nat:=(48012423,5799466)
private def rt561:Nat×Nat:=(69635672,3955711)
private def rt562:Nat×Nat:=(58218746,4758556)
private def rt563:Nat×Nat:=(58021416,4775970)
private def rt564:Nat×Nat:=(53518965,5190924)
private def rt565:Nat×Nat:=(64019320,4317967)
private def rt566:Nat×Nat:=(75779447,3625803)
private def rt567:Nat×Nat:=(68922948,4000086)
private def rt568:Nat×Nat:=(93896452,2898543)
private def rt569:Nat×Nat:=(65233846,4232439)
private def rt570:Nat×Nat:=(92292007,2954130)
private def rt571:Nat×Nat:=(99853384,2721282)
private def rt572:Nat×Nat:=(98103397,2772026)
private def rt573:Nat×Nat:=(94629104,2873160)
private def rt574:Nat×Nat:=(122290071,2198198)
private def rt575:Nat×Nat:=(107801522,2510700)
private def rt576:Nat×Nat:=(143197237,1854917)
private def rt577:Nat×Nat:=(108654791,2490350)
private def rt578:Nat×Nat:=(265421550,939344)
private def rt579:Nat×Nat:=(103584113,2613102)
private def rt580:Nat×Nat:=(126237903,2122377)
private def rt581:Nat×Nat:=(207613085,1234413)
private def rt582:Nat×Nat:=(185106823,1408514)
private def rt583:Nat×Nat:=(139244212,1914463)
private def rt584:Nat×Nat:=(135811505,1966171)
private def rt585:Nat×Nat:=(47184202,5905602)
private def rt586:Nat×Nat:=(156507603,1689228)
private def rt587:Nat×Nat:=(152212477,1738292)
private def rt588:Nat×Nat:=(157844285,1673959)
private def rt589:Nat×Nat:=(151200316,1749854)
private def rt590:Nat×Nat:=(157151832,1681869)
private def rt591:Nat×Nat:=(150270963,1760470)
private def rt592:Nat×Nat:=(156516029,1689132)
private def rt593:Nat×Nat:=(155563762,1700010)
private def rt594:Nat×Nat:=(160137015,1647769)
private def rt595:Nat×Nat:=(149766638,1766231)
private def rt596:Nat×Nat:=(139683938,1907839)
private def rt597:Nat×Nat:=(149955817,1764070)
private def rt598:Nat×Nat:=(152894615,1730500)
private def rt599:Nat×Nat:=(279392526,890239)
private def rt600:Nat×Nat:=(185488939,1405348)
private def rt601:Nat×Nat:=(178420761,1463907)
private def rt602:Nat×Nat:=(133447078,2001787)
private def rt603:Nat×Nat:=(118909686,2263121)
private def rt604:Nat×Nat:=(288539812,858088)
private def rt605:Nat×Nat:=(107920774,2507856)
private def rt606:Nat×Nat:=(139816833,1905837)
private def rt607:Nat×Nat:=(146588685,1803830)
private def rt608:Nat×Nat:=(122528510,2193619)
private def rt609:Nat×Nat:=(141970960,1873389)
private def rt610:Nat×Nat:=(48021850,5798347)
private def rt611:Nat×Nat:=(97420851,2791818)
private def rt612:Nat×Nat:=(109270259,2475670)
private def rt613:Nat×Nat:=(146939157,1798551)
private def rt614:Nat×Nat:=(123631832,2172429)
private def rt615:Nat×Nat:=(148187131,1784273)
private def rt616:Nat×Nat:=(119526679,2251271)
private def rt617:Nat×Nat:=(127871558,2091001)
private def rt618:Nat×Nat:=(103784283,2607298)
private def rt619:Nat×Nat:=(120104879,2240166)
private def rt620:Nat×Nat:=(170896436,1526245)
private def rt621:Nat×Nat:=(101975846,2659737)
private def rt622:Nat×Nat:=(138742817,1922015)
private def rt623:Nat×Nat:=(141112757,1886316)
private def rt624:Nat×Nat:=(130408736,2047555)
private def rt625:Nat×Nat:=(114002513,2362805)
private def rt626:Nat×Nat:=(127529567,2097570)
private def rt627:Nat×Nat:=(73036398,3768304)
private def rt628:Nat×Nat:=(42529647,6565835)
private def rt629:Nat×Nat:=(86278941,3166693)
private def rt630:Nat×Nat:=(135565878,1969871)
private def rt631:Nat×Nat:=(115564678,2327364)
private def rt632:Nat×Nat:=(115993885,2319121)
private def rt633:Nat×Nat:=(130199093,2050713)
private def rt634:Nat×Nat:=(118332135,2274213)
private def rt635:Nat×Nat:=(73848989,3723932)
private def rt636:Nat×Nat:=(30697849,9148902)
private def rt637:Nat×Nat:=(210973913,1215428)
private def rt638:Nat×Nat:=(62276039,4440731)
private def rt639:Nat×Nat:=(127141142,2105030)
private def rt640:Nat×Nat:=(67986492,4058392)
private def rt641:Nat×Nat:=(133360426,2003092)
private def rt642:Nat×Nat:=(108454525,2495126)
private def rt643:Nat×Nat:=(117735491,2285672)
private def rt644:Nat×Nat:=(149318265,1771352)
private def rt645:Nat×Nat:=(90234144,3025426)
private def rt646:Nat×Nat:=(108586582,2491976)
private def rt647:Nat×Nat:=(90069037,3031146)
private def rt648:Nat×Nat:=(98561532,2758742)
private def rt649:Nat×Nat:=(145044785,1827087)
private def rt650:Nat×Nat:=(126789348,2111786)
private def rt651:Nat×Nat:=(144580224,1834085)
private def rt652:Nat×Nat:=(141394655,1882070)
private def rt653:Nat×Nat:=(60123878,4606457)
private def rt654:Nat×Nat:=(113557083,2373428)
private def rt655:Nat×Nat:=(144737797,1831711)
private def rt656:Nat×Nat:=(127416854,2099734)
private def rt657:Nat×Nat:=(156814163,1685726)
private def rt658:Nat×Nat:=(122650487,2191276)
private def rt659:Nat×Nat:=(122782196,2188746)
private def rt660:Nat×Nat:=(125954806,2127814)
private def rt661:Nat×Nat:=(149318929,1771345)
private def rt662:Nat×Nat:=(144202607,1839773)
private def rt663:Nat×Nat:=(126743421,2112668)
private def rt664:Nat×Nat:=(118878412,2263722)
private def rt665:Nat×Nat:=(77350167,3551273)
private def rt666:Nat×Nat:=(114316047,2355327)
private def rt667:Nat×Nat:=(140525195,1895167)
private def rt668:Nat×Nat:=(160289413,1646028)
private def rt669:Nat×Nat:=(123467200,2175590)
private def rt670:Nat×Nat:=(138803402,1921103)
private def rt671:Nat×Nat:=(132107555,2021965)
private def rt672:Nat×Nat:=(96136989,2829046)
private def rt673:Nat×Nat:=(52992654,5242456)
private def rt674:Nat×Nat:=(99431206,2733524)
private def rt675:Nat×Nat:=(108906094,2484356)
private def rt676:Nat×Nat:=(90349708,3021422)
private def rt677:Nat×Nat:=(114302084,2355660)
private def rt678:Nat×Nat:=(141637648,1878410)
private def rt679:Nat×Nat:=(119163477,2258247)
private def rt680:Nat×Nat:=(148024177,1786135)
private def rt681:Nat×Nat:=(135402138,1972337)
private def rt682:Nat×Nat:=(145754062,1816403)
private def rt683:Nat×Nat:=(244871614,1023949)
private def rt684:Nat×Nat:=(232712413,1092633)
private def rt685:Nat×Nat:=(130836968,2041104)
private def rt686:Nat×Nat:=(216674117,1183229)
private def rt687:Nat×Nat:=(142467460,1865910)
private def rt688:Nat×Nat:=(122337251,2197292)
private def rt689:Nat×Nat:=(137521610,1940411)
private def rt690:Nat×Nat:=(138677150,1923005)
private def rt691:Nat×Nat:=(147585101,1791150)
private def rt692:Nat×Nat:=(207503742,1235031)
private def rt693:Nat×Nat:=(155546391,1700208)
private def rt694:Nat×Nat:=(155793114,1697390)
private def rt695:Nat×Nat:=(142467497,1865909)
private def rt696:Nat×Nat:=(234190179,1084285)
private def rt697:Nat×Nat:=(150807658,1754339)
private def rt698:Nat×Nat:=(195234544,1324607)
private def rt699:Nat×Nat:=(103546039,2614206)
private def rt700:Nat×Nat:=(133021227,2008202)
private def rt701:Nat×Nat:=(114783693,2344173)
private def rt702:Nat×Nat:=(133997743,1993492)
private def rt703:Nat×Nat:=(111571490,2420785)
private def rt704:Nat×Nat:=(124597701,2153878)
private def rt705:Nat×Nat:=(242085337,1039688)
private def rt706:Nat×Nat:=(170124930,1533677)
private def rt707:Nat×Nat:=(108456486,2495079)
private def rt708:Nat×Nat:=(105213851,2572417)
private def rt709:Nat×Nat:=(185782646,1402915)
private def rt710:Nat×Nat:=(86510619,3157241)
private def rt711:Nat×Nat:=(134810916,1981243)
private def rt712:Nat×Nat:=(146890327,1799287)
private def rt713:Nat×Nat:=(136553950,1954987)
private def rt714:Nat×Nat:=(148082797,1785465)
private def rt715:Nat×Nat:=(135660931,1968439)
private def rt716:Nat×Nat:=(147471851,1792444)
private def rt717:Nat×Nat:=(134909983,1979751)
private def rt718:Nat×Nat:=(146958102,1798313)
private def rt719:Nat×Nat:=(106224343,2548316)
private def rt720:Nat×Nat:=(143576080,1849210)
private def rt721:Nat×Nat:=(297213780,827601)
private def rt722:Nat×Nat:=(207659310,1234152)
private def rt723:Nat×Nat:=(143261980,1853942)
private def rt724:Nat×Nat:=(152140287,1739116)
private def rt725:Nat×Nat:=(145248652,1824016)
private def rt726:Nat×Nat:=(153499438,1723591)
private def rt727:Nat×Nat:=(142431413,1866453)
private def rt728:Nat×Nat:=(144240681,1839199)
private def rt729:Nat×Nat:=(152809850,1731468)
private def rt730:Nat×Nat:=(143361047,1852449)
private def rt731:Nat×Nat:=(152208062,1738342)
private def rt732:Nat×Nat:=(116148957,2316143)
private def rt733:Nat×Nat:=(149654985,1767506)
private def rt734:Nat×Nat:=(140649514,1893294)
private def rt735:Nat×Nat:=(150616401,1756524)
private def rt736:Nat×Nat:=(139973218,1903482)
private def rt737:Nat×Nat:=(150153723,1761809)
private def rt738:Nat×Nat:=(139299225,1913634)
private def rt739:Nat×Nat:=(149692621,1767076)
private def rt740:Nat×Nat:=(150438543,1758555)
private def rt741:Nat×Nat:=(156607450,1688088)
private def rt742:Nat×Nat:=(120146235,2239372)
private def rt743:Nat×Nat:=(152577623,1734121)
private def rt744:Nat×Nat:=(158070868,1671371)
private def rt745:Nat×Nat:=(151505981,1746362)
private def rt746:Nat×Nat:=(157337721,1679746)
private def rt747:Nat×Nat:=(137258954,1944367)
private def rt748:Nat×Nat:=(186735504,1395021)
private def rt749:Nat×Nat:=(153648354,1721890)
private def rt750:Nat×Nat:=(158803392,1663003)
private def rt751:Nat×Nat:=(152631960,1733500)
private def rt752:Nat×Nat:=(158108042,1670946)
private def rt753:Nat×Nat:=(156418017,1690252)
private def rt754:Nat×Nat:=(160698214,1641359)
private def rt755:Nat×Nat:=(150298888,1760151)
private def rt756:Nat×Nat:=(156511907,1689179)
private def rt757:Nat×Nat:=(106330791,2545778)
private def rt758:Nat×Nat:=(152435949,1735739)
private def rt759:Nat×Nat:=(157973944,1672478)
private def rt760:Nat×Nat:=(151364029,1747983)
private def rt761:Nat×Nat:=(157240607,1680855)
private def rt762:Nat×Nat:=(150397955,1759019)
private def rt763:Nat×Nat:=(156579682,1688405)
private def rt764:Nat×Nat:=(119708660,2247776)
private def rt765:Nat×Nat:=(153662600,1721727)
private def rt766:Nat×Nat:=(158813138,1662892)
private def rt767:Nat×Nat:=(152779174,1731818)
private def rt768:Nat×Nat:=(156427894,1690139)
private def rt769:Nat×Nat:=(160704971,1641282)
private def rt770:Nat×Nat:=(151879239,1742098)
private def rt771:Nat×Nat:=(150737784,1755137)
private def rt772:Nat×Nat:=(140065799,1902087)
private def rt773:Nat×Nat:=(150217061,1761085)
private def rt774:Nat×Nat:=(140966291,1888523)
private def rt775:Nat×Nat:=(150833119,1754048)
private def rt776:Nat×Nat:=(152832705,1731207)
private def rt777:Nat×Nat:=(158268605,1669112)
private def rt778:Nat×Nat:=(147466301,1792507)
private def rt779:Nat×Nat:=(190283890,1365623)
private def rt780:Nat×Nat:=(181344748,1439682)
private def rt781:Nat×Nat:=(190747218,1361784)
private def rt782:Nat×Nat:=(192852921,1344339)
private def rt783:Nat×Nat:=(183102311,1425121)
private def rt784:Nat×Nat:=(190747119,1361785)
private def rt785:Nat×Nat:=(182534401,1429826)
private def rt786:Nat×Nat:=(190296206,1365521)
private def rt787:Nat×Nat:=(181353174,1439612)
private def rt788:Nat×Nat:=(179731568,1453047)
private def rt789:Nat×Nat:=(184593336,1412768)
private def rt790:Nat×Nat:=(196378707,1315128)
private def rt791:Nat×Nat:=(185514422,1405137)
private def rt792:Nat×Nat:=(170392288,1530623)
private def rt793:Nat×Nat:=(62307441,4438520)
private def rt794:Nat×Nat:=(199878641,1286132)
private def rt795:Nat×Nat:=(176649788,1478579)
private def rt796:Nat×Nat:=(213605275,1200564)
private def rt797:Nat×Nat:=(78109157,3515259)
private def rt798:Nat×Nat:=(188251727,1382459)
private def rt799:Nat×Nat:=(199642144,1288091)
private def rt800:Nat×Nat:=(73003252,3770113)
private def rt801:Nat×Nat:=(280196866,887412)
private def rt802:Nat×Nat:=(179697665,1453328)
private def rt803:Nat×Nat:=(186542428,1396620)
private def rt804:Nat×Nat:=(93063696,2927394)
private def rt805:Nat×Nat:=(187249295,1390764)
private def rt806:Nat×Nat:=(181408592,1439153)
private def rt807:Nat×Nat:=(178299591,1464911)
private def rt808:Nat×Nat:=(187249394,1390763)
private def rt809:Nat×Nat:=(100781871,2694359)
private def rt810:Nat×Nat:=(187613459,1387747)
private def rt811:Nat×Nat:=(197760470,1303680)
private def rt812:Nat×Nat:=(212368968,1207548)
private def rt813:Nat×Nat:=(190359965,1364992)
private def rt814:Nat×Nat:=(181396794,1439251)
private def rt815:Nat×Nat:=(226352482,1128559)
private def rt816:Nat×Nat:=(192655049,1345978)
private def rt817:Nat×Nat:=(182966940,1426242)
private def rt818:Nat×Nat:=(191507845,1355482)
private def rt819:Nat×Nat:=(182182098,1432745)
private def rt820:Nat×Nat:=(151964996,1741119)
private def rt821:Nat×Nat:=(240898448,1046392)
private def rt822:Nat×Nat:=(190640666,1362667)
private def rt823:Nat×Nat:=(181588831,1437660)
private def rt824:Nat×Nat:=(137921313,1934390)
private def rt825:Nat×Nat:=(193692106,1337386)
private def rt826:Nat×Nat:=(183676426,1420365)
private def rt827:Nat×Nat:=(191114118,1358744)
private def rt828:Nat×Nat:=(152136662,1739158)
private def rt829:Nat×Nat:=(173565768,1504130)
private def rt830:Nat×Nat:=(153498626,1723600)
private def rt831:Nat×Nat:=(86979366,3138190)
private def rt832:Nat×Nat:=(211083442,1214810)
private def rt833:Nat×Nat:=(167215918,1566907)
private def rt834:Nat×Nat:=(233844749,1086237)
private def rt835:Nat×Nat:=(256280681,971472)
private def rt836:Nat×Nat:=(98897041,2749013)
private def rt837:Nat×Nat:=(197460260,1306168)
private def rt838:Nat×Nat:=(152097762,1739602)
private def rt839:Nat×Nat:=(61672475,4483990)
private def rt840:Nat×Nat:=(149645980,1767609)
private def rt841:Nat×Nat:=(106955262,2530884)
private def rt842:Nat×Nat:=(136042395,1962693)
private def rt843:Nat×Nat:=(126976771,2108186)
private def rt844:Nat×Nat:=(142351975,1867649)
private def rt845:Nat×Nat:=(198525104,1297346)

namespace pk2_29_29_25_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,12409079686,3564152599,181140209],
![0,0,1259534168,0],
![0,83871253349,0,1336238604],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,258102182424,139461559010,1403793686],
![7526473961048,309737016346,0,0],
![35851280796645,107438906154,29375125775,0],
![0,469312308043,0,0],
![26838815956500,193315727646,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx8
  | some i => match i.val with
    | 1 => ![720380425973,55813571758,13372966872,223247959]
    | 3 => ![1192435681973,68610789623,25407562232,156401479]
    | 4 => ![965273058973,67743377919,18726217522,165372501]
    | 5 => vx8
    | 7 => vx8
    | 9 => ![1971971328768,124746940689,26752709886,486665404]
    | 10 => vx8
    | 12 => ![2600632239217,142224599415,38842228786,360258321]
    | 13 => vx8
    | 15 => ![2371061914807,135370137843,34485697161,404046924]
    | 16 => ![3483199582240,174940102143,53660969097,260292978]
    | 17 => ![2481317168512,126079910806,26752709529,476299404]
    | 18 => vx8
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt1,rt0,rt2,rt1,rt4,rt188,rt1,rt0,rt299,(308511314,787893),(154744287,1709371),rt14,rt3,rt1,rt2,(140640164,1893435),rt0,(78606947,3491639),(35770377,7832702),rt1,(204692391,1250911),(134950571,1979139),(146985870,1797995)] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt111,rt111,rt111,rt17,rt111,rt111,rt111,rt17,rt111,(72566563,3793959),rt6,(135293258,1973977),(134950571,1979139),(146985870,1797995)],
quote90 11901 68609985757 6477749825 170456489 1529890 168825088 1548525 [rt2,rt2,rt2,rt2,rt0,rt0,rt0,rt1,rt0,rt44,rt0,rt6,rt3,rt3,rt9,rt3,rt2,rt2,rt0,(111578440,2420620),(44414176,6281918),rt1,rt0,(136355873,1957971),(147947286,1787013)] [rt278,rt278,rt278,rt278,rt278,rt278,rt278,rt278,rt9,rt3,rt3,rt98,rt98,rt98,rt3,rt98,rt98,rt98,rt3,rt98,rt98,(118722698,2266712),(143536132,1849812),(136355873,1957971),(147947286,1787013)],
quote90 11901 67742591671 6511122137 235777466 1075319 165797482 1583110 [rt1,rt0,rt1,rt0,rt1,rt4,rt4,rt1,rt0,rt1,(155143575,1704810),rt4,(174143255,1499345),rt1,rt1,rt0,rt2,rt2,rt1,(93273387,2920129),(40254604,6944591),(213798936,1199471),(210239801,1219575),(135679613,1968158),(147484633,1792298)] [rt209,rt209,rt209,rt209,rt209,rt209,rt209,rt209,rt209,rt209,rt209,rt479,rt479,rt479,rt209,rt479,rt479,rt479,rt209,rt479,(81663612,3354982),(118396581,2272976),(138959868,1918746),(135679613,1968158),(147484633,1792298)],
quote90 11901 123366550277 4211176221 170456489 1529890 0 0 [rt0,rt0,rt0,rt0,rt2,rt0,rt0,rt40,rt6,rt3,rt42,rt13,rt189,rt3,rt1,rt2,rt2,rt132,rt0,rt79,rt123,rt2,rt223,rt68,rt69] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt5,rt5,rt12,rt12,rt12,rt5,rt12,rt12,rt12,rt5,rt12,rt124,rt125,rt137,rt68,rt69],
quote90 11901 123366550277 4061973469 211850218 1210478 0 0 [rt1,rt2,rt2,rt4,rt0,rt578,rt0,rt40,rt0,rt1,rt42,rt2,rt189,rt2,rt0,rt1,rt2,rt132,rt1,rt79,rt123,(207018375,1237772),rt223,rt68,rt69] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt12,rt5,rt12,rt12,rt12,rt5,rt12,rt124,rt125,rt137,rt68,rt69],
quote90 11901 124746126335 4120632867 245437632 1020751 0 0 [rt0,rt0,rt0,rt1,rt0,rt1,rt0,rt709,rt0,rt2,(139165230,1915653),rt0,(156208120,1692649),rt1,rt4,rt3,(213353994,1201984),(141970577,1873395),rt4,rt710,(36108754,7757520),(208821291,1227588),(207681863,1234024),(135005584,1978311),(147023506,1797565)] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt181,rt181,rt181,rt85,rt85,rt85,rt181,rt85,rt85,rt85,rt181,rt85,(73253020,3756475),(115212351,2334131),(137269176,1944213),(135005584,1978311),(147023506,1797565)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt0,rt0,rt0,rt0,rt1,rt4,rt40,rt1,rt1,rt42,rt0,rt189,rt4,rt1,rt0,rt311,rt132,rt1,rt79,rt123,(207018375,1237772),rt1,rt68,rt69] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt12,rt5,rt12,rt12,rt12,rt5,rt12,rt124,rt125,rt137,rt68,rt69],
quote90 11901 142223757536 2855313562 327800896 720094 0 0 [rt0,rt3,rt0,rt0,rt1,rt0,rt0,rt4,rt0,rt6,rt0,rt6,rt2,rt2,rt9,rt0,rt0,(187230533,1390919),rt3,(119632589,2249237),(47620158,5848962),rt3,rt1,(136877100,1950119),(148303874,1782940)] [rt312,rt312,rt312,rt312,rt312,rt312,rt312,rt312,rt9,rt6,rt6,rt313,rt313,rt313,rt2,rt313,rt313,rt313,rt3,rt313,rt313,(120059873,2241031),(145549669,1819481),(136877100,1950119),(148303874,1782940)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt4,rt2,rt4,rt4,rt4,rt4,rt40,rt4,rt3,rt42,rt4,rt189,rt1,rt0,rt1,rt311,rt132,rt2,rt79,rt123,rt1,rt223,rt68,rt69] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt12,rt5,rt12,rt12,rt12,rt5,rt12,rt124,rt125,rt137,rt68,rt69],
quote90 11901 135369326392 2608597427 316382473 760227 0 0 [rt1,rt4,rt1,rt1,rt1,rt1,rt0,rt1,rt3,rt2,(167329687,1565607),rt2,rt0,rt9,rt2,rt3,rt2,rt0,rt2,(107696886,2513196),(43416495,6429463),rt0,(215695321,1188758),(136193671,1960414),(147836318,1788281)] [rt264,rt264,rt264,rt264,rt264,rt264,rt264,rt264,rt264,rt264,rt264,rt44,rt44,rt44,rt3,rt44,rt44,rt44,rt3,rt44,(88078070,3100125),(118158757,2277543),(142565743,1864429),(136193671,1960414),(147836318,1788281)],
quote90 0 174939260093 0 250671290 991188 0 0 [rt4,rt0,rt4,rt1,rt4,rt0,rt0,rt4,rt1,rt0,rt1,rt0,rt0,rt1,rt2,rt0,rt2,rt0,rt1,(160231878,1646686),(63780845,4334761),rt0,(235566069,1076513),(139504492,1910542),(150101364,1762407)] [rt314,rt314,rt314,rt314,rt314,rt314,rt314,rt314,rt1,rt2,rt3,rt315,rt315,rt315,rt2,rt315,rt315,rt315,rt1,rt315,rt315,rt3,(155699491,1698459),(139504492,1910542),(150101364,1762407)],
quote90 11901 126079067635 3953118824 245437632 1020751 0 0 [rt44,rt2,rt6,rt3,rt1,rt1,rt0,rt709,rt2,rt0,rt6,rt2,rt13,rt0,rt6,rt0,rt6,rt3,rt3,rt710,(45435382,6137320),rt2,rt1,(136521900,1955470),(148060870,1785716)] [rt316,rt316,rt316,rt316,rt316,rt316,rt316,rt316,rt682,rt682,rt682,rt85,rt85,rt85,rt682,rt85,rt85,rt85,rt682,rt85,(92173742,2958227),(115582050,2327031),(137269176,1944213),(136521900,1955470),(148060870,1785716)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt1,rt3,rt1,rt0,rt578,rt0,rt40,rt4,rt1,rt42,rt4,rt189,rt4,rt683,rt2,rt0,rt132,rt1,rt79,rt123,rt1,rt223,rt68,rt69] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt12,rt5,rt12,rt12,rt12,rt5,rt12,rt124,rt125,rt137,rt68,rt69],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt1,rt2,rt0,rt1,rt4,rt1,rt40,rt4,rt1,rt42,rt4,rt189,rt4,rt1,rt1,rt2,rt132,rt0,rt79,rt123,(207018375,1237772),rt1,rt68,rt69] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt12,rt5,rt12,rt12,rt12,rt5,rt12,rt124,rt125,rt137,rt68,rt69]]
private theorem success : checkAll pk2_29_29_25_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22559376258810868,41139259982135192,39152687087935736,51823927657150400,34825341791940076,46970153986381992,48248978970616128,54485148010948416⟩,⟨22559371549299684,35563745693139320,34627233970481400,44623928806070256,31636186043815296,41307588975505264,41998187736755480,48661911360194664⟩,⟨20977289643560992,30254636247432820,29347543846186140,37435617277106616,27711076758185696,35656252582024948,33954641806523292,40690226887183904⟩,⟨15381497461335574,28097104150423564,29347534215193588,35554660336597676,26858139418771652,33808527643162800,33954632175530740,39123802121154000⟩,⟨13905463945089972,27188837247247536,27795743071126920,34231012940842540,25302348719802400,32874688858061816,32735326699631732,37869927224467720⟩,⟨6800729574048466,26929556741396208,26059457917238596,33350740716009460,20289176114946040,30438231679334176,31069441846483396,36746191210466136⟩,⟨4339117575801210,17483563407010612,20556961965227304,31516114583591556,15871610984110648,28641369632211408,26240563355683176,34137373663642576⟩,⟨4339113222160938,14327666464525194,18153753318605980,28884891769131896,15871606630470376,25575432549539952,26240559002042904,32241398536762632⟩,⟨24739292332,12583255524855436,15390823805588910,25973445214482496,10779037322595548,23006657025865748,22479085643921220,29959211801146280⟩,⟨23055593368,11039299143541368,15390822121889946,24674962376318048,10779035638896584,21506333906182712,22479083960222256,29041403226990248⟩,⟨22942197224,11039299030145224,15390822008493802,24674962262921904,10779035525500440,21506333792786568,22479083846826112,29041403113594104⟩,⟨17424865700,9456739947758218,9439776989650982,23344013562263276,10585486449116996,19968498803571368,20025246013902280,28100645533544092⟩,⟨11136760200,9456733659652718,8406211527901132,17862934050793650,9784911569730440,19467932569950956,18191111960871372,27874132961091888⟩]
private theorem credit : claim92 pk2_29_29_25_0 mn introIndices startCap (flat92 56507990239768904) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_25_0 lg 56507990239768904 ≤ 95392801707095968 := by decide +kernel
theorem cert : Cert pk2_29_29_25_0 vx1 95392801707095968 := approve _ lg mn tickets _ success 56507990239768904 qs92 credit amount
theorem total : totalFee pk2_29_29_25_0 95392801707095968 ≤ 98798791008266647 := by decide +kernel
end pk2_29_29_25_0_v
namespace pk2_29_29_28_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,124804053891,540076208,58956362],
vx0,
![0,0,0,161109944],
![10247365586,0,0,1851964845],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![331300261463,314147112087,146236639589,137047673],
![7823230913713,240696768655,0,651423490],
![35824229831592,89410366247,28873155215,0],
![0,665128172767,0,0],
![26838815956500,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx9
  | some i => match i.val with
    | 1 => ![720380394525,55813571758,13372966851,223247959]
    | 3 => ![1305883058491,70091813485,23208622051,151736289]
    | 4 => ![1005908865111,69785424526,18084955089,152577417]
    | 5 => vx9
    | 7 => vx9
    | 9 => ![1328604353086,108586657273,24158995941,556381394]
    | 10 => vx9
    | 12 => ![2116104452694,131113426348,35162440606,377055789]
    | 13 => vx9
    | 15 => ![1891100718146,131900845370,31384513946,370931089]
    | 16 => ![3000688541146,189088629780,50015040621,220968706]
    | 17 => ![1999620272631,114426814607,29323761906,506830809]
    | 18 => vx9
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt0,rt1,rt0,rt480,rt1,rt300,rt0,(148376495,1782110),rt317,rt1,(103420006,2617861),rt1,(192249747,1349336),rt2,(148084259,1785448),(93993820,2895170),rt1,(60045082,4612688),(29972797,9373126),(207978396,1232349),rt1,rt711,rt712] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt112,rt112,rt112,rt579,rt112,rt112,rt112,rt579,rt112,(60805141,4552581),rt6,(134949443,1979156),rt711,rt712],
quote90 11901 70090998062 6420769030 250076117 994550 173782402 1502335 [rt3,rt1,rt0,rt1,rt0,rt0,rt2,(216750321,1182799),rt0,rt3,(132733186,2012541),rt13,rt2,rt13,rt3,rt0,rt0,(136146624,1961123),rt13,(86992083,3137750),(40693929,6867112),rt0,(214364603,1196275),rt713,rt714] [rt99,rt99,rt99,rt99,rt99,rt99,rt99,rt99,rt6,rt3,rt2,rt113,rt113,rt113,rt6,rt113,rt113,rt113,rt3,rt113,(82554861,3318622),(119133466,2258823),(141686193,1877678),rt713,rt714],
quote90 11901 69784640740 6432555890 237959878 1062991 172777179 1510663 [rt2,rt0,rt0,rt2,rt4,rt0,rt1,(181169299,1441136),rt1,(181083066,1441850),(111563526,2420975),rt2,(126037906,2126218),rt3,rt2,rt2,rt2,(114550218,2349742),rt4,(72954639,3772768),(35201105,7959446),rt0,rt1,rt715,rt716] [rt67,rt67,rt67,rt67,rt67,rt67,rt67,rt67,rt67,rt67,rt67,rt114,rt114,rt114,rt580,rt114,rt114,rt114,rt580,rt114,(71411693,3857020),(118400698,2272896),(138176832,1930541),rt715,rt716],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt0,rt2,rt1,rt0,rt2,rt66,rt1,rt52,rt3,rt3,rt58,rt13,rt182,rt3,rt0,rt0,rt210,rt183,rt2,rt184,rt138,rt3,rt223,rt68,rt69] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt139,rt279,rt137,rt68,rt69],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt4,rt2,rt2,rt14,rt0,rt66,rt2,rt52,rt0,rt90,rt58,rt2,rt182,rt2,rt301,rt2,rt210,rt183,rt2,rt184,rt138,rt581,rt223,rt68,rt69] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt139,rt279,rt137,rt68,rt69],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt1,rt0,rt0,rt1,rt0,rt1,rt1,rt481,rt2,rt482,rt483,rt1,(106056054,2552330),rt3,rt3,rt1,(166885588,1570680),(96389606,2821721),(229964210,1108157),(67043145,4117126),(30582140,9183980),(208709993,1228217),(207055734,1237561),rt717,rt718] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt115,rt115,rt115,rt190,rt190,rt190,rt719,rt190,rt190,rt190,rt719,rt190,(62041303,4457262),(115020977,2338514),(136855331,1950447),rt717,rt718],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt2,rt2,rt1,rt3,rt66,rt2,rt52,rt0,rt90,rt58,rt0,rt182,rt3,rt301,rt2,rt210,rt183,rt0,rt184,rt138,rt581,rt223,rt68,rt69] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt139,rt279,rt137,rt68,rt69],
quote90 11901 131112591028 3342587602 250671290 991188 0 0 [rt0,rt2,rt0,rt0,rt1,rt0,rt2,(244183555,1027835),rt2,rt6,(149336939,1771139),rt6,rt6,rt3,rt6,rt0,rt2,(153085082,1728324),rt6,(97815058,2780387),(45002051,6198678),rt2,rt0,(137254361,1944437),(148561972,1779991)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt3,rt3,rt13,rt484,rt484,rt484,rt2,rt484,rt484,rt484,(168704522,1549902),rt484,(91294652,2988684),(121285020,2217501),(144391937,1836921),(137254361,1944437),(148561972,1779991)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt1,rt0,rt4,rt0,rt66,rt4,rt52,rt2,rt90,rt58,rt684,rt182,rt0,rt301,rt0,rt210,rt183,rt0,rt184,rt138,rt581,rt223,rt68,rt69] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt139,rt279,rt137,rt68,rt69],
quote90 11901 131900040940 2774302083 250671290 991188 0 0 [rt1,rt0,rt0,rt0,rt0,rt2,rt0,(217947952,1176034),rt6,rt2,(133458043,2001622),rt0,(150613738,1756554),rt6,rt0,rt9,rt3,(136886093,1949984),rt3,(87464573,3121380),(40882005,6835807),rt2,(214543317,1195266),(136584527,1954527),(148103716,1785226)] [rt318,rt318,rt318,rt318,rt318,rt318,rt318,rt318,rt3,rt3,rt3,rt485,rt485,rt485,rt6,rt485,rt485,rt485,rt13,rt485,(82936407,3303057),(121503424,2213306),(141804316,1875899),(136584527,1954527),(148103716,1785226)],
quote90 0 189087842158 0 250671290 991188 0 0 [rt1,rt0,rt1,rt0,rt4,rt4,rt2,rt1,rt2,rt0,rt0,rt4,rt0,rt0,rt4,rt0,rt0,rt1,rt0,(138507112,1925566),(61199664,4521381),(245470408,1020566),rt1,(139887757,1904769),(150363569,1759412)] [rt265,rt265,rt265,rt265,rt265,rt265,rt265,rt265,rt265,rt265,rt265,rt486,rt486,rt486,(238887324,1057752),rt486,rt486,rt486,rt0,rt486,(124154386,2162392),(134788817,1981576),(154564950,1711419),(139887757,1904769),(150363569,1759412)],
quote90 11901 114425954791 4429413578 202924386 1260898 0 0 [rt3,rt6,rt6,rt9,rt1,rt1,rt0,(203637174,1256872),rt1,rt0,rt44,rt2,rt9,rt2,rt3,rt1,rt3,rt9,rt2,(81818677,3348656),(42869110,6513636),(223462137,1144885),rt0,(136907589,1949660),(148324733,1782701)] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt720,rt3,rt720,rt487,rt487,rt487,rt720,rt487,rt487,rt487,rt720,rt487,rt44,(116656884,2306388),(140392842,1897161),(136907589,1949660),(148324733,1782701)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt2,rt0,rt3,rt4,rt0,rt66,rt0,rt52,rt2,rt90,rt58,rt0,rt182,rt3,rt301,rt0,rt210,rt183,rt0,rt184,rt138,rt1,rt223,rt68,rt69] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt139,rt279,rt137,rt68,rt69],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt3,rt0,rt0,rt2,rt4,rt66,rt721,rt52,rt2,rt90,rt58,rt684,rt182,rt0,rt0,rt2,rt210,rt183,rt1,rt184,rt138,rt581,rt223,rt68,rt69] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt139,rt279,rt137,rt68,rt69]]
private theorem success : checkAll pk2_29_29_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19634238517790260,38214122241114576,36227549346915120,48898789916129792,31900204050919460,44045016245361376,45323841229595512,51560010269927800⟩,⟨19634232348931756,32638606492771384,31702094770113468,41698789605702320,28711046843447360,38382449775137328,39073048536387536,45736772159826728⟩,⟨19634231674580532,28931895848679648,26422404286495240,34510477717415720,24785937198494792,32731113022334032,31029502246832396,37765087327492992⟩,⟨16987064335923044,26769644307175412,26422400227339632,32629526348743724,24785933139339184,30883393655308836,31029498187676788,36198668133300040⟩,⟨15602904707027680,26070884680571164,25374025658365856,31506681660368276,24228867167580384,30135215977912792,29981354883123576,34965427020274272⟩,⟨7468030302676278,25859848002714372,24152635233010820,30827206731455880,19826176846881892,29008725649246052,28607209204649040,33908516538402180⟩,⟨6272894967050181,17764717244806694,19385602474145296,29407958601616936,15930826625590506,27675197994142416,24518872375874960,31779017057594528⟩,⟨5547915137540303,15005603580051942,17427977688937850,27001653826091420,15930821806077994,24855448999895996,24518867556362448,30035900577902268⟩,⟨12693363532,12621325939796170,15051964450652368,24602443048877552,9390636674763424,21834216153537200,21311008980675124,28154162133253220⟩,⟨11239731420,11072697093963736,15051962997020256,23430603730432536,9390635221131312,20307395131957388,21311007527043012,27314509986053240⟩,⟨10818722448,11072696672954764,15051962576011284,23430603309423564,9390634800122340,20307394710948416,21311007106034040,27314509565044268⟩,⟨5683054244,9134634084982922,7967819458484861,22229464362322164,9390629664454136,18742399518133816,17358443439884752,26453862468469004⟩,⟨5580708288,9134633982636966,7967819356138905,17102447758067586,8943456991565328,18284886776114008,16911270766995944,26252700551544624⟩]
private theorem credit : claim92 pk2_29_29_28_0 mn introIndices startCap (flat92 53582852032249856) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_28_0 lg 53582852032249856 ≤ 89646076434709165 := by decide +kernel
theorem cert : Cert pk2_29_29_28_0 vx1 89646076434709165 := approve _ lg mn tickets _ success 53582852032249856 qs92 credit amount
theorem total : totalFee pk2_29_29_28_0 89646076434709165 ≤ 93052065735879844 := by decide +kernel
end pk2_29_29_28_0_v
namespace pk2_29_29_29_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,12771722977,540076208,167438201],
vx0,
![0,112032330915,0,0],
![10247365586,0,0,1904592950],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![331300261463,314147112087,6209356657,788471162],
![7823230913713,240696768655,140027282932,0],
![8465489784245,104475236420,28873155215,0],
![27358740047347,650063302594,0,0],
![26838815956500,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1283570243026,108730271536,21182384346,554055746]
  | some i => match i.val with
    | 1 => ![720380394525,55813571757,13372966851,223247960]
    | 3 => ![1305883058491,70091813484,23208622051,151736289]
    | 4 => ![1005908865111,69785424526,18084955089,152577417]
    | 5 => vx34
    | 7 => vx34
    | 9 => ![1328604353086,108586657272,24158995941,556381394]
    | 10 => vx34
    | 12 => ![2347310548246,145079649793,39044503226,318218066]
    | 13 => vx34
    | 15 => ![2252933610556,121350162711,37459868866,452986010]
    | 16 => ![3677328054106,197488388167,61376149306,206168050]
    | 17 => ![1649069211286,109512104196,26674026047,545053610]
    | 18 => ![1319379336146,109077786674,21402360320,548430590]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt2,rt0,rt0,rt480,(301075995,814026),rt300,rt0,rt2,rt317,(235660985,1075977),(103420006,2617861),rt0,(192249747,1349336),rt0,(148084259,1785448),(93993820,2895170),rt2,(60045082,4612688),(29972797,9373126),(207978396,1232349),rt0,rt711,rt712] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt112,rt112,rt112,rt579,rt112,rt112,rt112,rt579,rt112,(60805141,4552581),rt6,(134949443,1979156),rt711,rt712],
quote90 11901 70090998062 6420769030 250076117 994550 173782402 1502335 [rt0,rt3,rt0,rt0,rt2,rt0,rt2,(216750321,1182799),rt0,rt13,(132733186,2012541),rt3,(149800112,1765848),rt9,rt13,rt2,rt0,(136146624,1961123),rt3,(86992083,3137750),(40693929,6867112),rt0,rt1,rt713,rt714] [rt99,rt99,rt99,rt99,rt99,rt99,rt99,rt99,rt6,rt9,rt3,rt113,rt113,rt113,rt2,rt113,rt113,rt113,rt44,rt113,(82554861,3318622),(119133466,2258823),(141686193,1877678),rt713,rt714],
quote90 11901 69784640740 6432555890 237959878 1062991 172777179 1510663 [rt1,rt0,rt1,rt3,rt4,(247085834,1011441),rt0,(181169299,1441136),rt2,(181083066,1441850),(111563526,2420975),rt0,(126037906,2126218),rt0,rt1,rt1,rt0,(114550218,2349742),rt1,(72954639,3772768),(35201105,7959446),(214255676,1196891),rt1,rt715,rt716] [rt67,rt67,rt67,rt67,rt67,rt67,rt67,rt67,rt67,rt67,rt67,rt114,rt114,rt114,rt580,rt114,rt114,rt114,rt580,rt114,(71411693,3857020),(118400698,2272896),(138176832,1930541),rt715,rt716],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt0,rt0,rt0,rt0,rt2,rt2,rt0,rt52,rt9,rt9,rt58,rt6,rt182,rt3,rt3,rt2,rt210,rt183,rt1,rt184,rt138,rt1,rt223,rt68,rt69] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt139,rt279,rt137,rt68,rt69],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt1,rt0,rt0,rt1,rt1,rt66,rt1,rt52,rt0,rt3,rt58,rt2,rt182,rt0,rt0,rt0,rt210,rt183,rt3,rt184,rt138,rt581,rt223,rt68,rt69] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt139,rt279,rt137,rt68,rt69],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt1,rt0,rt2,rt2,rt2,rt722,rt2,rt481,rt0,rt482,rt483,rt0,(106056054,2552330),rt1,rt2,rt2,(166885588,1570680),(96389606,2821721),(229964210,1108157),(67043145,4117126),(30582140,9183980),(208709993,1228217),(207055734,1237561),rt717,rt718] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt115,rt115,rt115,rt190,rt190,rt190,rt719,rt190,rt190,rt190,rt719,rt190,(62041303,4457262),(115020977,2338514),(136855331,1950447),rt717,rt718],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt2,rt0,rt1,rt0,rt66,rt2,rt52,rt2,rt3,rt58,rt1,rt182,rt0,rt301,rt1,rt210,rt183,rt0,rt184,rt138,rt1,rt1,rt68,rt69] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt139,rt279,rt137,rt68,rt69],
quote90 11901 145078830755 2730105911 202924386 1260898 0 0 [rt2,rt0,rt2,rt0,rt0,rt0,rt0,(271142324,919236),rt0,rt3,(165653527,1584754),rt2,rt6,rt6,rt6,rt2,rt1,rt2,rt6,(108450846,2495214),(49235664,5654207),rt2,rt0,(137942659,1934069),(149032860,1774613)] [rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt6,rt3,rt2,rt488,rt488,rt488,rt6,rt488,rt488,rt488,rt9,rt488,(99883287,2720415),(125158638,2143105),(147050884,1797253),(137942659,1934069),(149032860,1774613)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt14,rt3,rt4,rt2,rt66,rt4,rt52,rt0,rt90,rt58,rt684,rt182,rt4,rt301,rt0,rt210,rt183,rt0,rt184,rt138,rt581,rt1,rt68,rt69] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt139,rt279,rt137,rt68,rt69],
quote90 11901 121349343159 3278238632 202924386 1260898 0 0 [rt1,rt0,rt1,rt0,rt1,rt3,rt0,rt1,rt9,rt13,(158993195,1660835),rt0,rt0,rt3,rt1,rt3,rt0,(162935993,1615797),rt4,(104109382,2598759),(47507529,5863595),rt3,(220839022,1159703),(137661700,1938301),(148840646,1776808)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt3,rt13,rt489,rt489,rt489,rt2,rt489,rt489,rt489,rt44,rt489,(96377459,2822073),(118577126,2269508),(145965518,1813217),(137661700,1938301),(148840646,1776808)],
quote90 0 197487554302 0 250671290 991188 0 0 [rt4,rt0,rt1,rt1,rt4,rt14,rt1,rt4,rt0,rt2,rt3,rt1,rt1,rt1,rt1,rt2,rt2,rt0,rt2,(169633437,1539291),(73589605,3738096),rt1,(245622732,1019706),(141902105,1874426),(151741653,1743670)] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt4,rt4,rt490,rt490,rt490,rt4,rt490,rt490,rt490,rt0,rt490,(149289583,1771680),(138783818,1921398),(162346532,1622530),(141902105,1874426),(151741653,1743670)],
quote90 11901 109511247610 4630291170 170456489 1529890 0 0 [rt9,rt9,rt2,rt6,rt1,rt0,rt1,(185236234,1407442),rt0,(188896810,1377114),rt9,rt1,rt3,rt0,rt6,rt0,rt6,rt9,rt6,(74559128,3685155),(36450171,7682071),rt0,rt0,(135864003,1965380),(147610780,1790857)] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt685,rt685,rt685,rt491,rt491,rt491,rt685,rt491,rt491,rt491,rt685,rt491,(73945645,3718654),(115293761,2332568),(138577954,1924499),(135864003,1965380),(147610780,1790857)],
quote90 11901 109076960133 4920828647 177097867 1474867 0 0 [rt0,rt0,rt2,rt4,rt0,(206217429,1242297),rt4,(148627443,1779244),rt2,(151131628,1750638),(93110734,2925765),rt1,(105325291,2569759),rt2,(192477476,1347449),rt2,rt2,(95725448,2840980),(217251786,1179966),(60116208,4607063),(30413219,9235188),(208507181,1229362),rt1,(134882520,1980164),(146939314,1798549)] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,(104679396,2585164),(104679396,2585164),(104679396,2585164),rt492,rt492,rt492,(105492421,2565773),rt492,rt492,rt492,(105492421,2565773),rt492,(61698615,4481922),rt6,(134967224,1978889),(134882520,1980164),(146939314,1798549)],
quote90 11901 108729483484 4934197497 172291303 1514688 0 0 [rt1,rt0,rt1,rt1,rt0,(200620539,1279985),rt4,(147099829,1796694),rt1,(147029806,1797493),(90583642,3013317),(233574798,1087762),(102488717,2644865),rt1,(190547857,1363436),rt0,(146773343,1801049),(93147413,2924494),rt0,(59513533,4654724),(29757522,9442197),rt1,(203971162,1254985),(134775917,1981770),(146866383,1799647)] [rt266,rt266,rt266,rt266,rt266,rt266,rt266,rt266,rt266,rt266,rt266,rt493,rt493,rt493,(102651346,2640150),rt493,rt493,rt493,(102651346,2640150),rt493,(60368418,4587118),(115030177,2338295),(134816556,1981158),(134775917,1981770),(146866383,1799647)]]
private theorem success : checkAll pk2_29_29_29_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨16788432907791462,35368316631115788,33381743736916324,46052984306131000,29054398440920668,41199210635362584,42478035619596720,48714204659929000⟩,⟨16788426739047518,29792800882887148,28856289160229232,38852983995818088,25865241233563124,35536644165253100,36227242926503304,42890966549942496⟩,⟨16788426064696294,26086090238795412,23576598676611004,31664672107531476,21940131588610556,29885307412449824,28183696636948156,34919281717608756⟩,⟨14141258726104732,23923838697357092,23576594617521316,29783720738925400,21940127529520868,28037588045490540,28183692577858468,33352862523481716⟩,⟨12757099097273048,23225079070816532,22528220048611224,28660876050613648,21383061557825752,27289410368158172,27135549273368952,32119621410519640⟩,⟨2324342615239224,23014042392959752,20175178890892420,27981401121700820,18557912439770124,26162920039490832,25761403594894032,31062710928647112⟩,⟨2195664777113136,14935740215324402,15074933913703404,26562149729343840,14738242910357100,24836463474454208,21673063503601788,28933208185321292⟩,⟨25806827720,11876931342639334,13163182160476984,23804143982823796,13788191610742720,22411946098351328,21673060621909168,27190093643448932⟩,⟨19407041500,11876924942853114,7865289347786459,17787341792718848,9505051079852220,19829293667186232,18256554279518748,25308349527019636⟩,⟨16227822364,10419632740835008,7865286168567323,16569908865655248,9505047900633084,18366484024436580,18256551100299612,24443095397186892⟩,⟨13927467256,10419630440479900,7865283868212215,16569906565300140,8930443625047205,18291935284840060,18256548799944504,24443093096831784⟩,⟨8547213960,8715728084734378,7865278487958919,15322035693506268,8930438244793909,16949897883427648,16795708185538870,23556205492199544⟩,⟨1259449464,8715720796969882,6606308868221358,15322028405741772,7634480374634296,16557787271915852,14240787983406192,23164094880687748⟩]
private theorem credit : claim92 pk2_29_29_29_0 mn introIndices startCap (flat92 50737046427346496) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_29_0 lg 50737046427346496 ≤ 86800270829689701 := by decide +kernel
theorem cert : Cert pk2_29_29_29_0 vx1 86800270829689701 := approve _ lg mn tickets _ success 50737046427346496 qs92 credit amount
theorem total : totalFee pk2_29_29_29_0 86800270829689701 ≤ 90206260130860380 := by decide +kernel
end pk2_29_29_29_0_v
namespace pk2_29_29_4_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,182887716967,0,107790074],
vx0,
![0,0,0,99631078],
![414596831171,0,0,1934778637],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![40522347974,223827709521,637937866,718302525],
![10952939774555,338682741328,146138806090,0],
![5359359544769,105660262538,41211680495,0],
![30060386782125,405651386932,0,0],
![26577749408261,177476656361,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx28
  | some i => match i.val with
    | 1 => ![720380390364,55813587535,13372967272,223247959]
    | 3 => ![1387723429490,71147886144,21622314752,148836882]
    | 4 => ![1049135779371,69641499644,17402803792,152972630]
    | 5 => vx28
    | 7 => vx28
    | 9 => ![1328604353086,108586667846,24158996267,556381394]
    | 10 => vx28
    | 12 => ![2297007472145,128380795669,33792290887,389700178]
    | 13 => vx28
    | 15 => ![2017842548145,130451087844,30313312367,377866120]
    | 16 => ![3227389133145,175840165572,45386792442,244313170]
    | 17 => ![1973939529136,114426763115,29633244675,499488469]
    | 18 => ![1278710303119,108598466432,21102182587,556381484]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt2,rt0,rt2,rt2,rt480,rt4,rt300,rt0,rt2,rt317,(229853714,1108781),(135450224,1971613),rt0,(187512237,1388585),rt3,(144435095,1836271),(123104652,2182553),rt0,(58565421,4729703),(32052405,8754754),rt1,rt1,rt723,rt724] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt191,rt191,rt191,rt19,rt191,rt191,rt191,rt19,rt191,(48261537,5769884),rt6,(143400488,1851855),rt723,rt724],
quote90 11901 71147024438 6380139238 250671290 991188 177247445 1473628 [rt6,rt1,rt0,rt2,rt2,rt4,rt2,(205734294,1245026),rt0,rt13,(138508806,1925540),rt6,rt3,rt3,rt13,rt3,rt0,rt2,rt9,(81166374,3375268),(44272118,6302033),rt1,rt0,rt725,rt726] [rt140,rt140,rt140,rt140,rt140,rt140,rt140,rt140,rt9,rt9,rt727,rt192,rt192,rt192,rt3,rt192,rt192,rt192,rt727,rt192,(66660848,4140929),(120176920,2238783),(149050726,1774408),rt725,rt726],
quote90 11901 69640713468 6438093379 228984198 1113693 172304923 1514576 [rt1,rt1,rt0,rt1,rt1,rt4,rt14,(176432134,1480382),rt0,(186034598,1400827),(114614117,2348218),rt2,(161492306,1632288),rt0,rt0,rt3,(171663721,1519888),(146773136,1801052),rt4,(69606070,3957554),(38072240,7350611),rt4,rt1,rt728,rt729] [rt91,rt91,rt91,rt91,rt91,rt91,rt91,rt91,rt91,rt91,rt91,rt193,rt193,rt193,rt91,rt193,rt193,rt193,rt91,rt193,(57325646,4837368),(117933471,2281870),(146160650,1810278),rt728,rt729],
quote90 11901 108585844240 4798309674 170456489 1529890 0 0 [rt0,rt1,rt2,rt1,rt0,rt2,rt0,rt52,rt13,rt9,rt58,rt3,rt280,rt6,rt2,rt1,rt281,rt282,rt0,rt283,rt284,rt4,rt1,rt118,rt119] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt13,rt7,rt36,rt36,rt36,rt7,rt36,rt36,rt36,rt7,rt36,rt285,rt267,rt286,rt118,rt119],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt0,rt1,rt0,rt4,rt2,rt66,rt1,rt52,rt0,rt90,rt58,rt0,rt280,rt0,rt0,rt0,rt281,rt282,rt2,rt283,rt284,rt1,rt1,rt118,rt119] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt36,rt36,rt36,rt7,rt36,rt36,rt36,rt7,rt36,rt285,rt267,rt286,rt118,rt119],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt0,rt1,rt0,rt2,rt0,rt1,rt2,rt481,rt1,rt482,rt483,rt1,rt3,rt1,rt0,rt0,(163236424,1612365),(125500438,2136541),rt1,(66188974,4170308),(32661748,8590684),rt4,rt0,rt730,rt731] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt115,rt115,rt115,rt194,rt194,rt194,rt732,rt194,rt194,rt194,rt732,rt194,(49179030,5660932),rt267,(145306376,1823146),rt730,rt731],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt3,rt2,rt0,rt2,rt0,rt66,rt0,rt52,rt1,rt90,rt58,rt0,rt280,rt0,rt582,rt0,rt281,rt282,rt0,rt283,rt284,rt4,rt686,rt118,rt119] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt36,rt36,rt36,rt7,rt36,rt36,rt36,rt7,rt36,rt285,rt267,rt286,rt118,rt119],
quote90 11901 128379974738 3462424973 202924386 1260898 0 0 [rt0,rt1,rt0,rt2,rt1,rt1,rt0,rt1,rt1,rt9,(162103550,1625306),rt2,rt3,rt9,rt2,rt2,rt2,(195219880,1324729),rt2,(92581563,2944098),(50394171,5519408),rt3,rt0,(146243971,1809023),(154180370,1715812)] [rt319,rt319,rt319,rt319,rt319,rt319,rt319,rt319,rt3,rt3,rt13,rt109,rt109,rt109,rt3,rt109,rt109,rt109,rt3,rt109,(75878866,3621086),(121471928,2213911),(151904523,1741809),(146243971,1809023),(154180370,1715812)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt1,rt1,rt4,rt1,rt66,rt1,rt52,rt0,rt90,rt58,(226905142,1125437),rt280,rt2,rt582,rt2,rt281,rt282,rt0,rt283,rt284,rt4,rt686,rt118,rt119] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt36,rt36,rt36,rt7,rt36,rt36,rt36,rt7,rt36,rt285,rt267,rt286,rt118,rt119],
quote90 11901 130450305893 2843546268 250671290 991188 0 0 [rt0,rt3,rt2,rt0,rt3,rt1,rt1,(210509053,1218054),rt3,rt13,(142402423,1866890),rt2,rt2,rt44,rt2,rt6,rt3,(175121610,1491240),rt0,(83050114,3298418),(45282382,6158984),rt0,(226219329,1129311),(145412900,1821542),(153611806,1722307)] [rt302,rt302,rt302,rt302,rt302,rt302,rt302,rt302,rt6,rt3,rt9,rt494,rt494,rt494,rt6,rt494,rt494,rt494,rt302,rt494,(68182010,4046218),(121294482,2217319),(149521661,1769029),(145412900,1821542),(153611806,1722307)],
quote90 0 175839378168 0 202924386 1260898 0 0 [rt1,rt3,rt1,rt3,rt4,rt1,rt3,rt1,rt1,rt1,rt0,rt4,rt1,rt0,rt1,rt0,rt1,rt1,rt1,(124347320,2158687),(67430385,4093016),rt1,(241839516,1041076),(149013706,1774831),(156075241,1694167)] [rt268,rt268,rt268,rt268,rt268,rt268,rt268,rt268,rt268,rt0,rt268,rt495,rt495,rt495,rt268,rt495,rt495,rt495,rt0,rt495,(101530417,2672653),(131618784,2029327),(159845962,1651094),(149013706,1774831),(156075241,1694167)],
quote90 11901 114425954791 4429413578 170456489 1529890 0 0 [rt9,rt3,rt2,rt9,rt2,rt0,rt2,(205786362,1244732),rt4,rt0,(139304119,1913560),rt1,rt0,rt0,rt2,rt2,rt3,rt6,rt2,(81186916,3374430),(44478476,6272814),rt1,(225514596,1133292),(145282202,1823510),(153522390,1723328)] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt687,rt687,rt687,rt195,rt195,rt195,rt687,rt195,rt195,rt195,rt687,rt195,(66971561,4121583),(116918699,2301359),(148347602,1782440),(145282202,1823510),(153522390,1723328)],
quote90 11901 108597575849 4939272524 171638965 1520093 0 0 [rt2,rt3,rt2,rt4,rt0,rt66,rt1,rt52,rt2,rt90,rt58,rt0,rt280,rt1,rt582,rt0,rt281,rt282,rt1,rt283,rt284,rt4,rt1,rt118,rt119] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt36,rt36,rt36,rt7,rt36,rt36,rt36,rt7,rt36,rt285,(114985489,2339361),rt286,rt118,rt119],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt1,rt3,rt1,rt4,rt66,rt4,rt52,rt0,rt90,rt58,rt0,rt280,rt0,rt582,rt0,rt281,rt282,rt1,rt283,rt284,rt1,rt686,rt118,rt119] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt36,rt36,rt36,rt7,rt36,rt36,rt36,rt7,rt36,rt285,rt267,rt286,rt118,rt119]]
private theorem success : checkAll pk2_29_29_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19634236405973980,38214120129298296,36227547235098840,48898787804313512,31900201939103180,44045014133545096,45323839117779232,51560008158111520⟩,⟨19634225975644988,32638600119484624,31702088396826700,41698783232415552,28711040470160600,38382443401850560,39073042163100768,45736765786539960⟩,⟨19634225032817628,28931889206916752,26422397644732344,34510471075652816,24785930556731896,32731106380571164,31029495605069496,37765080685730096⟩,⟨16987058198974384,26769638170226748,26422394090390976,32629520211795060,24785927002390528,30883387518360200,31029492050728128,36198661996351376⟩,⟨15602899050806368,26070879024349856,25374020002144552,31506676004146968,24228861511359080,30135210321691504,29981349226902280,34965421364052964⟩,⟨7468024629451854,25859842329490124,24152629559786436,30827201058231492,19826171173657568,29008719976021604,28607203531424676,33908510865177788⟩,⟨6324734390811640,17463620649371696,19385597333280456,29407953460752148,16122984268992542,27682267205862600,24518867235010156,31779011916729688⟩,⟨5329657751265780,14789246100870216,17646138508795402,27001650249085404,15775007805694464,24906958256741236,24518863979356428,30035897000896216⟩,⟨7646154372,12675970794420370,15182840159080394,24559167221233284,9390631627554264,21834211106328040,21311003933465996,28154157086044048⟩,⟨7027255940,11120637273894208,15182839540181962,23408697024156584,9390631008655832,20307390919481908,21311003314567564,27314505773577752⟩,⟨6869727772,11120637116366040,15182839382653794,23408696866628416,9390630851127664,20307390761953740,21311003157039396,27314505616049584⟩,⟨4902493096,9134633304421774,7967818677923713,22229463581761016,9390628883892988,18742398737572668,17358442659323604,26453861687907856⟩,⟨4796407656,9134633198336334,7967818571838273,17102446973766954,8943456207264696,18284885991813376,16911269982695312,26252699767243992⟩]
private theorem credit : claim92 pk2_29_29_4_0 mn introIndices startCap (flat92 53582853274775488) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_4_0 lg 53582853274775488 ≤ 92771389682012410 := by decide +kernel
theorem cert : Cert pk2_29_29_4_0 vx1 92771389682012410 := approve _ lg mn tickets _ success 53582853274775488 qs92 credit amount
theorem total : totalFee pk2_29_29_4_0 92771389682012410 ≤ 96177378983183089 := by decide +kernel
end pk2_29_29_4_0_v
namespace pk2_29_29_5_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,8901812036,0,123101742],
vx0,
![0,173985904932,0,2019098046],
![414596831171,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![40522347974,223827709521,146776743956,718302525],
![10952939774555,338682741328,0,0],
![5439417172878,116297831642,41211680495,0],
![29980329154017,395013817828,0,0],
![26577749408261,177476656361,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1285410483144,108736243143,21185678527,553960274]
  | some i => match i.val with
    | 1 => ![720380390364,55813587534,13372967272,223247960]
    | 3 => ![1387723429489,71147886143,21622314752,148836942]
    | 4 => ![1049135779370,69641499644,17402803792,152972630]
    | 5 => vx35
    | 7 => vx35
    | 9 => ![1328604353085,108586667845,24158996267,556381394]
    | 10 => vx35
    | 12 => ![2614125223144,131113411015,37744241126,374080418]
    | 13 => vx35
    | 15 => ![2404722269985,121350196596,35134642747,436141990]
    | 16 => ![4066650523144,197488346310,55845743342,206168050]
    | 17 => ![1734128677395,109077802451,25446161467,548430590]
    | 18 => ![1309698330555,109278271189,21488356282,546595370]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt2,rt0,rt1,rt1,rt480,rt4,rt300,rt1,rt2,rt317,rt1,(135450224,1971613),rt2,(187512237,1388585),rt0,(144435095,1836271),(123104652,2182553),rt2,(58565421,4729703),(32052405,8754754),rt4,(216958280,1181624),rt723,rt724] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt191,rt191,rt191,rt19,rt191,rt191,rt191,rt19,rt191,(48261537,5769884),rt6,(143400488,1851855),rt723,rt724],
quote90 11901 71147024438 6380139238 250671290 991188 177247445 1473628 [rt2,rt2,rt0,rt0,rt2,rt0,rt0,(205734294,1245026),rt1,rt2,rt3,rt2,rt2,rt6,rt3,rt6,rt0,rt2,rt3,(81166374,3375268),(44272118,6302033),rt2,rt2,rt725,rt726] [rt140,rt140,rt140,rt140,rt140,rt140,rt140,rt140,rt727,rt13,rt3,rt192,rt192,rt192,rt727,rt192,rt192,rt192,rt6,rt192,(66660848,4140929),(120176920,2238783),(149050726,1774408),rt725,rt726],
quote90 11901 69640713468 6438093379 202924386 1260898 172304923 1514576 [rt0,rt0,rt0,rt2,rt4,rt0,rt4,(176432134,1480382),rt3,(186034598,1400827),(114614117,2348218),rt3,rt2,rt2,(222861681,1148277),rt0,rt0,(146773136,1801052),rt0,(69606070,3957554),(38072240,7350611),rt4,(221134276,1158035),rt728,rt729] [rt91,rt91,rt91,rt91,rt91,rt91,rt91,rt91,rt91,rt91,rt91,rt193,rt193,rt193,rt91,rt193,rt193,rt193,rt91,rt193,(57325646,4837368),(117933471,2281870),(146160650,1810278),rt728,rt729],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt1,rt2,rt3,rt2,rt1,rt3,rt0,rt52,rt6,rt3,rt58,rt6,rt280,rt3,rt2,rt1,rt281,rt282,rt0,rt283,rt284,rt0,rt0,rt118,rt119] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt36,rt36,rt36,rt7,rt36,rt36,rt36,rt7,rt36,rt285,rt267,rt286,rt118,rt119],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt0,rt2,rt0,rt4,rt2,rt66,rt0,rt52,rt0,rt90,rt58,rt1,rt280,rt2,rt2,rt0,rt281,rt282,rt0,rt283,rt284,rt4,rt1,rt118,rt119] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt36,rt36,rt36,rt7,rt36,rt36,rt36,rt7,rt36,rt285,rt267,rt286,rt118,rt119],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt2,rt2,rt1,rt0,rt1,rt722,rt3,rt481,rt0,rt482,rt483,rt0,(138086271,1931905),rt2,rt2,rt3,(163236424,1612365),(125500438,2136541),(239197920,1055998),(66188974,4170308),(32661748,8590684),rt4,(219841800,1165336),rt730,rt731] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt115,rt115,rt115,rt194,rt194,rt194,rt732,rt194,rt194,rt194,rt732,rt194,(49179030,5660932),rt267,(145306376,1823146),rt730,rt731],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt0,rt0,rt0,rt1,rt66,rt3,rt52,rt0,rt90,rt58,rt2,rt280,rt0,rt582,rt1,rt281,rt282,rt1,rt283,rt284,rt4,rt686,rt118,rt119] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt36,rt36,rt36,rt7,rt36,rt36,rt36,rt7,rt36,rt285,rt267,rt286,rt118,rt119],
quote90 11901 131112591028 3342587602 250671290 991188 0 0 [rt0,rt0,rt2,rt2,rt2,rt2,rt0,(245495911,1020422),rt0,rt9,rt0,rt6,rt3,rt9,rt9,rt1,rt2,rt2,rt13,(103408824,2618185),(56200912,4936622),rt0,rt3,(147188027,1795686),(154826231,1708435)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt6,rt3,rt9,rt496,rt496,rt496,rt3,rt496,rt496,rt496,rt9,rt496,(84622118,3234285),(122363587,2196786),(154611338,1710889),(147188027,1795686),(154826231,1708435)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt4,rt2,rt4,rt2,rt66,rt4,rt52,rt2,rt90,rt58,(226905142,1125437),rt280,rt2,rt582,rt1,rt281,rt282,rt0,rt283,rt284,rt4,rt686,rt118,rt119] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt36,rt36,rt36,rt7,rt36,rt36,rt36,rt7,rt36,rt285,rt267,rt286,rt118,rt119],
quote90 11901 121349343159 3278238632 250671290 991188 0 0 [rt0,rt0,rt2,rt0,rt0,rt2,rt0,(223976337,1141981),rt2,rt9,(169705160,1538472),rt1,rt1,rt6,rt1,rt6,rt2,rt1,rt2,(96259239,2825501),(52366536,5306236),rt1,(231215527,1101088),(146564637,1804193),(154399748,1713306)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt3,rt497,rt497,rt497,rt9,rt497,rt497,rt497,rt2,rt497,(78848671,3480170),(119177816,2257971),(152823942,1731307),(146564637,1804193),(154399748,1713306)],
quote90 0 197487554302 0 327800896 720094 0 0 [rt4,rt1,rt14,rt2,rt4,rt4,rt2,rt1,rt3,rt1,rt0,rt1,rt0,rt1,rt4,rt3,rt3,rt2,rt2,(153001980,1729273),(82798096,3308699),rt4,rt4,(151512177,1746291),(157784531,1674642)] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt1,rt498,rt498,rt498,rt1,rt498,rt498,rt498,rt1,rt498,(124669689,2152496),(138782449,1921418),(167009627,1569263),(151512177,1746291),(157784531,1674642)],
quote90 11901 109076960133 4648041693 232768934 1092314 0 0 [rt9,rt13,rt9,rt9,rt1,rt1,rt2,rt0,rt1,rt2,rt9,rt2,rt6,rt3,rt9,rt2,rt13,rt6,rt9,(69715454,3950743),(40087301,6974644),rt3,(221175650,1157801),(144568288,1834264),(153033977,1728908)] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt688,rt688,rt688,rt499,rt499,rt499,rt688,rt499,rt499,rt499,rt688,rt499,(60359738,4587804),rt6,(146187996,1809866),(144568288,1834264),(153033977,1728908)],
quote90 11901 109277472253 4913114124 175798417 1485633 0 0 [rt0,rt0,rt2,rt4,rt1,rt1,rt1,(149224638,1772422),rt0,(150022704,1763305),(92427537,2949434),rt1,(136588644,1954465),rt0,(188494316,1380449),rt0,(145191561,1824876),(124139311,2162682),rt1,(58872153,4705446),(32315560,8683897),rt4,(217074297,1180969),(143304764,1853297),(152169557,1738782)] [rt211,rt211,rt211,rt211,rt211,rt211,rt211,rt211,rt211,rt211,rt211,rt500,rt500,rt500,rt211,rt500,rt500,rt500,rt211,rt500,(48657771,5722831),(115238737,2333624),(143477170,1850700),(143304764,1853297),(152169557,1738782)],
quote90 11901 108735383403 4933970503 172538294 1512642 0 0 [rt3,rt1,rt0,rt0,rt4,(200908142,1277602),(298389780,823468),(147122705,1796432),rt0,(147240583,1795086),(90713499,3008819),(227802949,1120365),(134664695,1983446),rt0,(185839244,1402446),rt3,(143146438,1855682),(122390721,2196265),rt2,(58042897,4774074),(31870824,8806482),rt4,(216760641,1182741),(143232459,1854386),(152120091,1739347)] [rt212,rt212,rt212,rt212,rt212,rt212,rt212,rt212,rt212,rt212,rt212,rt501,rt501,rt501,rt212,rt501,rt501,rt501,rt212,rt501,(47988129,5802351),(115039481,2338073),(143269857,1853823),(143232459,1854386),(152120091,1739347)]]
private theorem success : checkAll pk2_29_29_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨16788435167838168,35368318891162484,33381745996963024,46052986566177696,29054400700967368,41199212895409288,42478037879643424,48714206919975696⟩,⟨16788424555161392,29792798699001020,28856286976343104,38852981811931952,25865239049677000,35536641981366968,36227240742617176,42890964366056368⟩,⟨16788423612338244,26086087786437360,23576596224252960,31664669655173420,21940129136252512,29885304960091756,28183694184590112,34919279265250712⟩,⟨14141256776889772,23923836748142128,23576592668306356,29783718789710432,21940125580305908,28037586096275560,28183690628643508,33352860574266760⟩,⟨12757097627199856,23225077600743336,22528218578538028,28660874580540444,21383060087752556,27289408898084964,27135547803295756,32119619940446448⟩,⟨6012443210283968,23014040905888232,19106567125337680,27981399634629788,18245118218573940,26162918552419944,25761402107822960,31062709441576064⟩,⟨2515991713385658,14467459814400976,15365383906123926,26562149325790936,14738242506804320,24836463070901428,21673063100048988,28933207781768520⟩,⟨25367825556,11597990197015202,13394070701115078,23873878720477132,13843164738321544,22411945659349164,21673060182906984,27190093204446768⟩,⟨19949548736,11597984778738382,7863186868904517,17794183392106744,9617170744602936,19591289763703492,18300956548879864,25308350069526872⟩,⟨15103606316,10174916763570238,7863182022962097,16575651365403316,9617165898660516,18185135794075336,18300951702937444,24448542337615492⟩,⟨14347673344,10174916007637266,7863181267029125,16575650609470344,9617165142727544,18185135038142364,18300950947004472,24448541581682520⟩,⟨10026562492,8716271938070048,7863176945918273,15326655928079458,8935803897985007,16956855312444072,16798970817340790,23567239302453488⟩,⟨7347160700,8716269258668256,6610391337170112,15326653248677666,7640562345994102,16564443900929230,14250946336003516,23174827890938644⟩]
private theorem credit : claim92 pk2_29_29_5_0 mn introIndices startCap (flat92 50737052041735112) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_5_0 lg 50737052041735112 ≤ 89925588448788607 := by decide +kernel
theorem cert : Cert pk2_29_29_5_0 vx1 89925588448788607 := approve _ lg mn tickets _ success 50737052041735112 qs92 credit amount
theorem total : totalFee pk2_29_29_5_0 89925588448788607 ≤ 93331577749959286 := by decide +kernel
end pk2_29_29_5_0_v
namespace pk2_29_29_8_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,11343595068,4823686766,28802582],
![0,84936737967,0,55742322],
![0,0,0,1432833909],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,742638534895,175105400645,341679852],
![13404866313843,0,0,448303308],
![31415165392160,0,0,0],
![0,402480302836,0,0],
![26707074473190,192787302881,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx10
  | some i => match i.val with
    | 1 => ![720380425973,55813535393,13372966690,223248205]
    | 3 => ![1192435681973,67656730633,25407561635,192341465]
    | 4 => ![965260791755,67742778465,18726410010,207215945]
    | 5 => vx10
    | 7 => vx10
    | 9 => ![1971971328849,124746916924,26752709504,486550310]
    | 10 => vx10
    | 12 => ![2710434968913,139062562730,37847343309,438202410]
    | 13 => vx10
    | 15 => ![2341167965197,130485217244,34485697247,462378550]
    | 16 => ![3489969408807,172557854183,53774634894,387165190]
    | 17 => ![2840430150000,127718967662,28968595227,456771442]
    | 18 => vx10
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt3,rt0,rt1,rt0,rt4,rt4,rt1,rt188,rt4,rt0,rt299,rt1,(154744287,1709371),rt1,rt1,rt2,rt0,(140640164,1893435),rt2,(78606947,3491639),(35770377,7832702),rt4,(211188469,1214216),rt583,rt733] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt111,rt111,rt111,rt17,rt111,rt111,rt111,rt17,rt111,(72566563,3793959),rt583,(139586880,1909301),rt583,rt733],
quote90 11901 67655934624 6514456200 239966834 1051654 165495009 1586565 [rt1,rt2,rt0,rt0,rt1,rt2,rt0,rt1,rt2,rt6,rt2,rt13,rt2,rt2,rt6,rt2,rt3,(174625415,1495351),rt3,(111578440,2420620),(44414176,6281918),rt0,rt0,rt734,rt735] [rt141,rt141,rt141,rt141,rt141,rt141,rt141,rt141,rt6,rt9,rt9,rt98,rt98,rt98,rt6,rt98,rt98,rt98,rt6,rt98,rt98,(143524028,1849994),(147829753,1788356),rt734,rt735],
quote90 11901 67741991528 6511145227 235774487 1075336 165795388 1583134 [rt2,rt0,rt1,rt0,rt4,rt1,rt4,(202925723,1260891),rt1,rt0,(155142714,1704819),rt0,rt2,rt0,rt2,rt2,rt2,(158270141,1669095),rt1,(93273915,2920111),(40254380,6944631),rt4,(216736079,1182879),rt736,rt737] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt196,rt196,rt196,rt3,rt196,rt196,rt196,rt3,rt196,(81663159,3355001),(141464383,1881020),(143253622,1854068),rt736,rt737],
quote90 11901 123366550277 4211176221 211850218 1210478 0 0 [rt2,rt0,rt3,rt1,rt0,rt0,rt1,rt40,rt2,rt6,rt42,rt6,rt189,rt2,rt0,rt0,rt0,rt132,rt2,rt79,rt123,rt0,rt0,rt30,rt22] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt12,rt5,rt12,rt12,rt12,rt5,rt12,rt124,rt224,rt225,rt30,rt22],
quote90 11901 123366550277 4061973469 211850218 1210478 0 0 [rt2,rt1,rt2,rt4,rt0,rt4,rt2,rt40,rt1,rt2,rt42,rt0,rt189,rt0,rt2,rt3,rt2,rt132,rt1,rt79,rt123,rt1,rt78,rt30,rt22] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt12,rt5,rt12,rt12,rt12,rt5,rt12,rt124,rt224,rt225,rt30,rt22],
quote90 11901 124746126335 4120632867 245437632 1020751 0 0 [rt2,rt0,rt0,rt0,rt0,rt4,rt2,rt709,rt1,rt0,(139165230,1915653),rt2,(156208120,1692649),rt1,rt1,rt0,rt1,(141970577,1873395),rt4,rt710,(36108754,7757520),rt4,(214177941,1197330),rt738,rt739] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt181,rt181,rt181,rt85,rt85,rt85,rt181,rt85,rt85,rt85,rt181,rt85,(73253020,3756475),(139411753,1911939),(141562798,1879537),rt738,rt739],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt1,rt0,rt1,rt2,rt4,rt2,rt40,rt14,rt0,rt42,rt0,rt2,rt1,rt683,rt1,rt311,rt132,rt1,rt79,rt123,rt4,rt78,rt30,rt22] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt12,rt5,rt12,rt12,rt12,rt5,rt12,rt124,rt224,rt225,rt30,rt22],
quote90 11901 139061779088 2993980372 250671290 991188 0 0 [rt1,rt0,rt0,rt0,rt0,rt1,rt2,rt0,rt2,rt3,rt2,rt3,rt3,rt6,rt3,rt1,rt0,rt3,rt6,(116906876,2301586),(49630757,5607290),rt0,rt0,(141497622,1880519),(151196620,1749896)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt3,rt3,rt3,rt502,rt502,rt502,rt13,rt502,rt502,rt502,rt13,rt502,(100684804,2697173),(146106921,1811087),(149161862,1773139),(141497622,1880519),(151196620,1749896)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt1,rt0,rt1,rt0,rt578,rt1,rt40,rt14,rt0,rt42,rt4,rt189,rt1,rt2,rt1,rt2,rt132,rt1,rt79,rt123,rt14,rt1,rt30,rt22] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt12,rt5,rt12,rt12,rt12,rt5,rt12,rt124,rt224,rt225,rt30,rt22],
quote90 11901 130484423601 2841916693 314250723 767720 0 0 [rt0,rt0,rt1,rt1,rt0,rt0,rt0,(239483950,1054382),rt13,rt3,(165220034,1589706),rt0,rt0,rt6,rt2,rt3,rt0,rt3,rt1,(107696886,2513196),(42869110,6513636),rt0,rt1,(140398319,1897078),(150444549,1758487)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt689,rt689,rt689,rt44,rt44,rt44,rt689,rt44,rt44,rt44,rt689,rt44,rt44,(142759017,1861518),(146859365,1799753),(140398319,1897078),(150444549,1758487)],
quote90 0 172556997747 0 250671290 991188 0 0 [rt4,rt1,rt4,rt2,rt0,rt1,rt1,rt4,rt0,rt2,rt0,rt1,rt1,rt4,rt0,rt0,rt3,rt4,rt2,(160543291,1643128),(63904804,4326032),rt1,(242179936,1039153),(143818286,1845562),(152784267,1731760)] [rt320,rt320,rt320,rt320,rt320,rt320,rt320,rt320,rt0,rt0,rt0,rt321,rt321,rt321,rt2,rt321,rt321,rt321,rt1,rt321,rt321,(153174450,1727303),(160070966,1648524),(143818286,1845562),(152784267,1731760)],
quote90 11901 127718184020 3886123632 250671290 991188 0 0 [rt9,rt2,rt13,rt6,rt3,rt3,rt0,(201170739,1275427),rt3,rt2,rt13,rt1,rt13,rt3,rt9,rt1,rt3,rt6,rt6,(92581538,2944099),(52011098,5344652),rt3,(216474195,1184359),(141884616,1874689),(151461376,1746871)] [rt322,rt322,rt322,rt322,rt322,rt322,rt322,rt322,rt2,rt3,(162462809,1621202),rt109,rt109,rt109,(162462809,1621202),rt109,rt109,rt109,(162462809,1621202),rt109,(105513749,2565264),(143080528,1856675),(143080528,1856675),(141884616,1874689),(151461376,1746871)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt0,rt3,rt4,rt0,rt4,rt1,rt40,rt4,rt1,rt42,rt1,rt189,rt1,rt683,rt1,rt0,rt132,rt1,rt79,rt123,rt14,rt1,rt30,rt22] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt12,rt5,rt12,rt12,rt12,rt5,rt12,rt124,rt224,rt225,rt30,rt22],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt1,rt1,rt0,rt4,rt1,rt4,rt40,rt1,rt2,rt42,rt4,rt189,rt14,rt3,rt2,rt0,rt132,rt0,rt79,rt123,rt1,rt78,rt30,rt22] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt12,rt5,rt12,rt12,rt12,rt5,rt12,rt124,rt224,rt225,rt30,rt22]]
private theorem success : checkAll pk2_29_29_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25980912326004592,44560796049328912,42574223155129448,55245463724344120,38246877859133792,50391690053575704,51670515037809848,57906684078142128⟩,⟨25980907676541344,38985281820380976,38048770097723056,48045464933311904,35057722171056952,44729125102746920,45419723863997128,52083447487436328⟩,⟨24398825897675272,33676172501547100,32769080100300444,40857153531220920,31132613012299992,39077788836139232,37376178060637608,44111763141298192⟩,⟨18803022447724116,31518629136812092,32769059201582140,38976185322986224,30279664405160212,37230052629551336,37376157161919304,42545327107542544⟩,⟨17326978014494700,30610351316652260,31217257140531664,37652527010247288,28723862789207156,36296202927466552,36156840769036488,41291441293872448⟩,⟨10222243760511162,30351070927858664,29480972103701368,36772254902472240,23710690301408848,33859745865796992,34490956032946148,40167705396928880⟩,⟨8325325671739233,20612408345614848,23978472589865452,34937625208229644,19230597934513016,32109836812194012,29662073980321336,37558884288280720⟩,⟨7651197363111870,17662361098020712,21668273667751600,32306404990280444,19230596177383188,29017616862986928,29662072223191508,35662911757911220⟩,⟨28982515884,13106451270940824,18864854363841748,29377592168846592,11811387665269834,25233981254875900,25900596315815980,33380722473041028⟩,⟨27698936664,11498300013321734,18864853080262528,28087684406125684,11811386381690614,23587035972572008,25900595032236760,32462914299004744⟩,⟨27460951222,11498299775336292,18864852842277088,28087684168140240,11811386143705172,23587035734586568,25900594794251320,32462914061019304⟩,⟨27168212032,9849945759206236,9970525321698482,26765529734280808,11811385850965982,21898917843154592,21781884004452436,31522161705561628⟩,⟨27061990916,9849945652985120,9970525215477366,19820443806471568,11248940093185154,21325157161507360,21219438246671604,31295655314993804⟩]
private theorem credit : claim92 pk2_29_29_8_0 mn introIndices startCap (flat92 59929520431503056) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_8_0 lg 59929520431503056 ≤ 99680192473585570 := by decide +kernel
theorem cert : Cert pk2_29_29_8_0 vx1 99680192473585570 := approve _ lg mn tickets _ success 59929520431503056 qs92 credit amount
theorem total : totalFee pk2_29_29_8_0 99680192473585570 ≤ 103086181774756249 := by decide +kernel
end pk2_29_29_8_0_v
namespace pk2_29_29_9_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,8577355487,2247540240,100726529],
![0,87702977548,0,1416652284],
vx0,
![0,0,2576146526,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,742658083144,175105400645,789983160],
![13404866313843,0,0,0],
![31415165392160,0,0,0],
![0,595248057467,0,0],
![26707074473190,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx11
  | some i => match i.val with
    | 1 => ![720380425973,55813535393,13372966690,223248205]
    | 3 => ![1192435681973,67656730633,25407561635,192341465]
    | 4 => ![965260791755,67742778465,18726410010,207215945]
    | 5 => vx11
    | 7 => vx11
    | 9 => ![1971971328849,124746916924,26752709504,486550310]
    | 10 => vx11
    | 12 => ![2672702854807,139062562730,37979862034,440672730]
    | 13 => vx11
    | 15 => ![2501595997560,130485217244,33674494107,451875310]
    | 16 => ![3492605659572,172657181088,53818901917,386992910]
    | 17 => ![2360839862527,127274629092,26597324547,461090830]
    | 18 => vx11
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt1,rt2,rt2,rt4,rt1,rt188,rt4,rt0,rt299,rt1,(154744287,1709371),rt4,rt1,rt3,rt0,(140640164,1893435),rt1,(78606947,3491639),(35770377,7832702),rt1,(211188469,1214216),rt583,rt733] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt111,rt111,rt111,rt17,rt111,rt111,rt111,rt17,rt111,(72566563,3793959),rt583,(139586880,1909301),rt583,rt733],
quote90 11901 67655934624 6514456200 239966834 1051654 165495009 1586565 [rt1,rt0,rt0,rt2,rt1,rt3,rt1,(249322609,998806),rt1,rt3,(171174807,1523938),rt2,rt3,rt2,rt6,rt1,rt0,rt2,rt2,(111578440,2420620),(44414176,6281918),rt0,rt0,rt734,rt735] [rt141,rt141,rt141,rt141,rt141,rt141,rt141,rt141,rt3,rt278,rt278,rt98,rt98,rt98,rt3,rt98,rt98,rt98,rt6,rt98,rt98,(143524028,1849994),(147829753,1788356),rt734,rt735],
quote90 11901 67741991528 6511145227 235774487 1075336 165795388 1583134 [rt0,rt2,rt1,rt0,rt1,rt1,rt4,(202925723,1260891),rt0,rt4,rt2,rt0,rt2,rt0,rt0,rt1,rt3,(158270141,1669095),rt14,(93273915,2920111),(40254380,6944631),rt14,(216736079,1182879),rt736,rt737] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt196,rt196,rt196,rt3,rt196,rt196,rt196,rt3,rt196,(81663159,3355001),(141464383,1881020),(143253622,1854068),rt736,rt737],
quote90 11901 123366550277 4211176221 211850218 1210478 0 0 [rt1,rt0,rt3,rt2,rt2,rt2,rt2,rt40,rt6,rt6,rt42,rt6,rt3,rt6,rt0,rt3,rt0,rt132,rt3,rt79,rt123,rt4,rt78,rt30,rt22] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt12,rt9,rt12,rt12,rt12,rt5,rt12,rt124,rt224,rt225,rt30,rt22],
quote90 11901 123366550277 4061973469 211850218 1210478 0 0 [rt3,rt1,rt1,rt1,rt1,rt4,rt1,rt40,rt2,rt3,rt42,rt1,rt189,rt0,rt0,rt0,rt311,rt132,rt0,rt79,rt123,rt1,rt78,rt30,rt22] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt12,rt5,rt12,rt12,rt12,rt5,rt12,rt124,rt224,rt225,rt30,rt22],
quote90 11901 124746126335 4120632867 245437632 1020751 0 0 [rt1,rt0,rt2,rt3,rt3,rt4,rt1,rt709,rt2,rt0,(139165230,1915653),rt2,rt2,rt0,rt1,rt0,rt1,(141970577,1873395),rt4,rt710,(36108754,7757520),rt1,(214177941,1197330),rt738,rt739] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt181,rt181,rt181,rt85,rt85,rt85,rt181,rt85,rt85,rt85,rt181,rt85,(73253020,3756475),(139411753,1911939),(141562798,1879537),rt738,rt739],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt0,rt0,rt1,rt2,rt4,rt2,rt40,rt1,rt1,rt42,rt1,rt189,rt1,rt1,rt0,rt0,rt3,rt0,rt79,rt123,rt1,rt0,rt30,rt22] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt12,rt5,rt12,rt12,rt12,rt5,rt12,rt124,rt224,rt225,rt30,rt22],
quote90 11901 139061779088 2993980372 250671290 991188 0 0 [rt0,rt0,rt1,rt0,rt0,rt2,rt1,rt4,rt0,rt3,rt0,rt2,rt6,rt13,rt3,rt0,rt1,rt0,rt9,(117269941,2294614),(48939844,5689335),rt2,rt1,(141385294,1882211),(151119773,1750774)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt9,rt6,rt6,rt13,rt13,rt13,rt6,rt13,rt13,rt13,rt13,rt13,(99283164,2737817),(145764828,1816240),(149252628,1772102),(141385294,1882211),(151119773,1750774)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt4,rt1,rt4,rt3,rt578,rt4,rt40,rt4,rt2,rt42,rt1,rt2,rt4,rt0,rt0,rt2,rt132,rt2,rt79,rt123,rt1,rt78,rt30,rt22] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt12,rt5,rt12,rt12,rt12,rt5,rt12,rt124,rt224,rt225,rt30,rt22],
quote90 11901 130484423601 2841916693 202924386 1260898 0 0 [rt0,rt2,rt2,rt1,rt0,rt0,rt2,(233850593,1086204),rt6,rt9,rt0,rt2,rt2,rt6,rt0,rt9,rt0,rt0,rt1,(105474411,2566203),(45806708,6084742),rt1,(221350775,1156812),(140875911,1889884),rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt2,rt2,rt503,rt503,rt503,rt2,rt503,rt503,rt503,rt2,rt503,(92927042,2932129),(144213514,1839608),(146303746,1808123),(140875911,1889884),rt22],
quote90 0 172656395211 0 250671290 991188 0 0 [rt1,rt1,rt14,rt0,rt14,rt1,rt3,rt4,rt4,rt2,rt0,rt4,rt2,rt4,rt0,rt1,rt2,rt1,rt1,(160664570,1641743),(63953080,4322632),rt4,(242225809,1038894),(143826135,1845444),(152789636,1731699)] [rt303,rt303,rt303,rt303,rt303,rt303,rt303,rt303,rt0,rt1,rt1,rt323,rt323,rt323,rt0,rt323,rt323,rt323,rt303,rt323,rt323,(153198352,1727030),(160101286,1648177),(143826135,1845444),(152789636,1731699)],
quote90 11901 127273833087 3904285476 244012080 1028804 0 0 [rt9,rt2,rt2,rt2,rt0,rt0,rt1,(184703583,1411855),rt1,rt1,rt9,rt0,rt3,rt2,rt9,rt3,rt2,rt3,rt13,(86084906,3174609),(43229323,6458245),rt0,rt1,(140456882,1896196),(150484614,1758029)] [rt324,rt324,rt324,rt324,rt324,rt324,rt324,rt324,rt690,rt690,rt690,rt504,rt504,rt504,rt690,rt504,rt504,rt504,rt690,rt504,(87698358,3113280),(141456370,1881140),(141456370,1881140),(140456882,1896196),(150484614,1758029)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt1,rt2,rt4,rt3,rt1,rt1,rt40,rt1,rt2,rt42,rt4,rt189,rt1,rt0,rt1,rt2,rt132,rt2,rt79,rt123,rt1,rt1,rt30,rt22] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt12,rt5,rt12,rt12,rt12,rt5,rt12,rt124,rt224,rt225,rt30,rt22],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt3,rt0,rt0,rt0,rt1,rt4,rt4,rt40,rt4,rt2,rt42,rt4,rt2,rt4,rt1,rt0,rt0,rt132,rt1,rt79,rt123,rt1,rt78,rt30,rt22] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt12,rt5,rt12,rt12,rt12,rt5,rt12,rt124,rt224,rt225,rt30,rt22]]
private theorem success : checkAll pk2_29_29_9_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22559334141422460,41139217864746784,39152644970547320,51823885539761992,34825299674551664,46970111868993584,48248936853227712,54485105893560000⟩,⟨22559329491959212,35563703635798844,34627191913140928,44623886748729776,31636143986474820,41307546918164784,41998145679414992,48661869302854184⟩,⟨20977247713093152,30254594316964976,29347501915718308,37435575346638792,27711034827717860,35656210651557104,33954599876055436,40690184956716064⟩,⟨15381464281171596,28097070970259584,29347501035029620,35554627156433708,26858106238607652,33808494462998828,33954598995366748,39123768940990024⟩,⟨13905439188406742,27188812490564304,27795718314443700,34230988184159328,25302323963119156,32874664101378592,32735301942948492,37869902467784544⟩,⟨6782498596460579,26929532101770572,26059433277613420,33350716076384292,20294753425463096,30438207039709116,31069417206858148,36746166570840976⟩,⟨4341883912534880,17330490738331124,20551737370926148,31516091800136768,15784714980104562,28706590410313064,26240540572228436,34137350880187916⟩,⟨4341882077105964,14212012205799614,18244252654894420,28883622584268008,15784713144675646,25604133634764156,26240538736799520,32241378271519312⟩,⟨5471955704,12583236257518808,15463778043515368,25949300012752968,13112169515838202,22235269316460052,22479066376584536,29959192533809664⟩,⟨3933157004,11039280021105004,15463776504716668,24662731361164380,13112167977039502,21115869029118792,22479064837785836,29041384104553896⟩,⟨3803794824,11039279891742824,15463776375354488,24662731231802200,13112167847677322,21115868899756612,22479064708423656,29041383975191716⟩,⟨1646745916,9456724169638434,9439761211531000,23343997784143608,10585470670996916,19968483025451584,20025230235782000,28100629755424308⟩,⟨1009921688,9456723532814206,8406201401062620,17862923923955138,9784901442891928,19467922443112444,18191101834032860,27874122834253380⟩]
private theorem credit : claim92 pk2_29_29_9_0 mn introIndices startCap (flat92 56507942246920920) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_9_0 lg 56507942246920920 ≤ 96258614288998594 := by decide +kernel
theorem cert : Cert pk2_29_29_9_0 vx1 96258614288998594 := approve _ lg mn tickets _ success 56507942246920920 qs92 credit amount
theorem total : totalFee pk2_29_29_9_0 96258614288998594 ≤ 99664603590169273 := by decide +kernel
end pk2_29_29_9_0_v
namespace pk2_29_4_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,8577355487,1122564932,189085999],
![0,182233311740,0,55722764],
vx0,
![467385109169,0,0,1592905144],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,593906757606,4707928400,0],
![12979176637467,0,138454804018,1083458592],
![4761201630938,649469048814,51987513321,0],
![30372556054641,0,0,0],
vx42] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx12
  | some i => match i.val with
    | 1 => ![720380425970,55813535393,13372966667,223247959]
    | 3 => ![1438918724791,71808405740,20630001787,147023124]
    | 4 => ![1078943557486,68273422483,16932412198,157760030]
    | 5 => vx12
    | 7 => vx12
    | 9 => ![2105524898479,124746958607,25305879296,485656194]
    | 10 => vx12
    | 12 => ![3031699608859,144042268424,34819354400,352312594]
    | 13 => vx12
    | 15 => ![2690282618804,139062562730,31312388761,374080418]
    | 16 => ![3962057070804,177912093642,44375793103,250024018]
    | 17 => ![3075475622945,130485303763,30561083188,429887234]
    | 18 => vx12
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt3,rt1,rt1,rt0,rt1,rt4,rt1,rt188,rt4,rt1,rt299,(268714305,927770),rt2,rt4,rt0,rt0,rt2,rt0,rt2,(68466887,4028481),(44328663,6294027),rt4,(228124970,1118546),rt740,rt741] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt142,rt142,rt142,rt742,rt142,rt142,rt142,rt742,rt142,rt142,rt6,(150781195,1754641),rt740,rt741],
quote90 11901 71807620292 6354723327 250671290 991188 179414999 1455670 [rt2,rt0,rt2,rt2,rt0,rt2,rt0,(216145109,1186218),rt2,rt6,rt0,rt9,rt0,rt44,rt44,rt1,rt2,rt0,rt6,(88349174,3090732),(57485812,4823234),rt0,(235645213,1076066),rt743,rt744] [rt143,rt143,rt143,rt143,rt143,rt143,rt143,rt143,rt2,rt3,rt9,rt144,rt144,rt144,rt2,rt144,rt144,rt144,rt3,rt144,rt144,(120143881,2239417),(155751767,1697862),rt743,rt744],
quote90 11901 68272637278 6490729045 222794841 1148655 167647586 1561976 [rt2,rt1,rt0,rt1,rt0,(315256416,764185),rt4,(190467405,1364102),rt0,rt2,(163165495,1613175),rt2,rt3,rt2,rt0,rt1,(192904558,1343911),rt0,rt1,(78218792,3510057),(50894311,5465353),rt1,rt1,rt745,rt746] [rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt584,rt584,rt584,rt146,rt146,rt146,rt747,rt146,rt146,rt146,rt747,rt146,rt146,(117611285,2288058),(153219171,1726792),rt745,rt746],
quote90 11901 123366550277 4211176221 211850218 1210478 0 0 [rt0,rt2,rt2,rt1,rt0,rt0,rt2,rt40,rt2,rt2,rt42,rt9,rt0,rt3,rt0,rt3,rt287,rt325,rt2,rt226,rt227,rt0,rt3,rt46,rt43] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt27,rt27,rt27,rt110,rt27,rt27,rt27,rt6,rt27,rt27,rt125,rt100,rt46,rt43],
quote90 11901 123366550277 4061973469 211850218 1210478 0 0 [rt1,rt2,rt2,rt4,rt0,rt4,rt2,rt40,rt0,rt1,rt42,rt0,rt748,rt1,rt0,rt1,rt287,rt325,rt2,rt226,rt227,rt4,rt213,rt46,rt43] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt27,rt110,rt27,rt27,rt27,rt110,rt27,rt27,rt125,rt100,rt46,rt43],
quote90 11901 124746126335 4120632867 232163960 1095731 0 0 [rt0,rt0,rt0,rt2,rt1,rt4,rt2,rt0,rt2,rt2,(148590323,1779668),rt0,rt3,rt1,rt2,rt1,(178570534,1462666),rt2,rt4,(72406640,3802691),(47112538,5914913),rt4,(229615136,1110129),(150891143,1753385),(156917089,1684551)] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,(123679797,2171507),(123679797,2171507),(123679797,2171507),rt326,rt326,rt326,(127059745,2106593),rt326,rt326,rt326,(127059745,2106593),rt326,rt326,(115295503,2332534),(151766133,1743390),(150891143,1753385),(156917089,1684551)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt1,rt0,rt0,rt2,rt4,rt1,rt40,rt4,rt1,rt42,rt4,rt3,rt1,(212405633,1207341),rt2,rt287,rt325,rt0,rt226,rt227,rt1,rt213,rt46,rt43] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt27,rt110,rt27,rt27,rt27,rt110,rt27,rt27,rt125,rt100,rt46,rt43],
quote90 11901 144041444139 2775599925 319443549 749468 0 0 [rt0,rt0,rt1,rt1,rt1,rt0,rt0,rt0,rt3,rt9,rt2,rt9,rt9,rt3,rt3,rt0,rt2,rt1,rt6,(98470956,2761368),(64071718,4314278),rt2,rt1,rt749,rt750] [rt147,rt147,rt147,rt147,rt147,rt147,rt147,rt147,rt9,rt6,rt13,rt148,rt148,rt148,rt3,rt148,rt148,rt148,rt3,rt148,rt148,(122674326,2190818),(158282212,1668957),rt749,rt750],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt14,rt1,rt4,rt1,rt4,(325234899,729113),rt40,rt4,rt0,rt42,rt1,rt0,rt4,rt0,rt1,rt287,rt2,rt1,rt226,rt227,rt4,rt1,rt46,rt43] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt27,rt110,rt27,rt27,rt27,rt110,rt27,rt27,rt125,rt100,rt46,rt43],
quote90 11901 139061779088 2432233559 202924386 1260898 0 0 [rt2,rt0,rt1,rt0,rt0,rt2,rt0,rt1,rt13,rt3,rt2,rt3,rt1,rt9,rt1,rt6,rt2,rt0,rt1,(88862830,3072936),(57820031,4793741),rt0,(235839498,1074969),rt751,rt752] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt304,rt3,rt304,rt149,rt149,rt149,rt304,rt149,rt149,rt149,rt304,rt149,rt149,(120272295,2236951),(155880181,1696395),rt751,rt752],
quote90 0 177911308789 0 250671290 991188 0 0 [rt0,rt0,rt14,rt0,rt1,rt14,rt0,rt0,rt1,rt2,rt0,rt14,rt1,rt14,rt2,rt0,rt2,rt0,rt2,(124652980,2152817),(81107485,3377670),rt1,rt1,rt753,rt754] [rt150,rt150,rt150,rt150,rt150,rt150,rt150,rt150,rt1,rt1,rt3,rt151,rt151,rt151,rt1,rt151,rt151,rt151,rt0,rt151,rt151,(129219832,2065463),(164827718,1594187),rt753,rt754],
quote90 11901 130484423601 3773059817 250671290 991188 0 0 [rt6,rt3,rt3,rt3,rt2,rt2,rt0,(212229685,1208335),rt0,rt0,rt6,rt1,rt3,rt1,rt3,rt3,rt3,rt6,rt9,(86804459,3145253),(64873298,4257829),(284766017,871352),rt1,(153778675,1720401),(158892549,1661985)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,(152325148,1737005),rt2,rt505,rt505,rt505,(152325148,1737005),rt505,rt505,rt505,rt3,rt505,(80512239,3401954),(117489915,2290389),(155365588,1702274),(153778675,1720401),(158892549,1661985)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt4,rt0,rt4,rt1,rt4,rt0,rt40,rt1,rt0,rt42,(260368200,957105),rt0,rt1,rt1,rt1,rt287,rt325,rt0,rt226,rt227,rt4,rt1,rt46,rt43] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt27,rt110,rt27,rt27,rt27,rt110,rt27,rt27,rt125,rt100,rt46,rt43],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt2,rt0,rt0,rt4,rt578,rt4,rt40,rt4,rt0,rt42,rt4,rt3,(318608449,752403),(212405633,1207341),rt1,rt287,rt2,rt0,rt226,rt227,rt4,rt213,rt46,rt43] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt27,rt110,rt27,rt27,rt27,rt110,rt27,rt27,rt125,rt100,rt46,rt43]]
private theorem success : checkAll pk2_29_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28806590611815628,47386474335139944,45399901440940488,58071142010155152,41072556144944832,53217368339386744,54496193323620880,60732362363953168⟩,⟨28806588577791740,41810962721631368,40874450998973448,50871145834562304,37883403072307344,47554806003997312,48245404765247520,54909128388686712⟩,⟨27224506877334536,36501853481206368,35594761079959696,43682834510880168,33958293991959244,41903469815798496,40201859040296848,46937444120957456⟩,⟨21628713756043744,34344320445131724,35594750509901760,41801876631305848,33105355713479828,40055743937870968,40201848470238912,45371018415862176⟩,⟨20152679334868560,33436052637026116,34042958460905508,40478228330621128,31549564109580992,39121904247840400,38982542089410320,44117142614246304⟩,⟨13047944887854276,32917488497635160,32306673231044524,39597956029815384,26536391428751936,36765226549314544,37316657160289288,42993406524272056⟩,⟨11108162167174880,23054683159216068,26804176202105884,37689247804022464,22520878934478360,34953827430646316,32487777592561756,40384587900521184⟩,⟨9848786225068668,20186401243680244,25049387216198364,35075812711756648,21676886392022888,31968757559574228,32487774609847008,38488614144566752⟩,⟨22607657232,13538531758698036,22009265200940452,32097928601109396,16979344034587052,25646728073114092,28726300928421412,36206427085646496⟩,⟨22201303156,11877364585345088,22009264794586376,30860055384918644,16979343628232976,24583244962646268,28726300522067336,35288619788835352⟩,⟨21994051348,11877364378093280,22009264587334568,30860055177666836,16979343420981168,24583244755394460,28726300314815528,35288619581583544⟩,⟨17006861504,10174663454729594,11262417854928574,29591230560394388,13080910147425536,23493169996488028,24343310995492604,34347862531675208⟩,⟨16902181996,10174663350050086,11262417750249066,21437064198117156,12458010369385834,22858955294581928,23720411217452904,34121356142648992⟩]
private theorem credit : claim92 pk2_29_4_0_0 mn introIndices startCap (flat92 62755197396145584) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_4_0_0 lg 62755197396145584 ≤ 107391841707357919 := by decide +kernel
theorem cert : Cert pk2_29_4_0_0 vx1 107391841707357919 := approve _ lg mn tickets _ success 62755197396145584 qs92 credit amount
theorem total : totalFee pk2_29_4_0_0 107391841707357919 ≤ 110835770668590298 := by decide +kernel
end pk2_29_4_0_0_v
namespace pk2_29_4_4_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,21795919348,740418132,167318016],
vx0,
vx0,
![847749515809,200748171255,0,1880924689],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,100959362162,0,875475222],
![13014233543602,472979584723,143385832343,0],
![5179535814905,129580228839,54136059656,0],
![30150054172559,508123207321,0,0],
vx42] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx29
  | some i => match i.val with
    | 1 => ![720380430190,55813538277,13372967326,223247426]
    | 3 => ![1438240618985,71799658511,20643142857,147047162]
    | 4 => ![1078171988489,68307964154,16944590659,157620852]
    | 5 => vx29
    | 7 => vx29
    | 9 => ![1328604353085,108586757678,24158996321,556382676]
    | 10 => vx29
    | 12 => ![2425231309775,131113373950,32879008904,374080514]
    | 13 => vx29
    | 15 => ![2128479695771,129179628264,29830837901,385133746]
    | 16 => ![3354121162575,166330460872,42420373016,261069650]
    | 17 => ![2302004043395,114426858579,31613244207,485656194]
    | 18 => ![1278710313107,108667525164,21102182517,556381394]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt1,rt2,rt0,rt480,rt4,rt300,rt1,(148376495,1782110),rt317,(237815200,1063809),rt2,rt0,(194007133,1334776),rt0,(149437920,1769986),rt2,rt0,(60593964,4569281),(39241856,7126511),(269548214,924839),(227604793,1121485),rt755,rt756] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt152,rt152,rt152,rt757,rt152,rt152,rt152,rt757,rt152,rt152,(113357887,2378179),(150437380,1758569),rt755,rt756],
quote90 11901 71798871882 6355059915 250671290 991188 179386294 1455908 [rt2,rt2,rt1,rt4,rt2,rt3,rt1,(198934493,1293954),rt2,rt2,(142073891,1871838),rt2,rt3,rt6,rt44,rt1,rt0,rt1,rt6,(80512255,3401954),(52386591,5304068),rt1,rt1,rt758,rt759] [rt153,rt153,rt153,rt153,rt153,rt153,rt153,rt153,rt9,(141283561,1883743),rt3,rt154,rt154,rt154,rt3,rt154,rt154,rt154,rt9,rt154,rt154,(118337459,2274111),(155416952,1701687),rt758,rt759],
quote90 11901 68307182622 6489399940 222955085 1147750 167768165 1560598 [rt2,rt2,rt0,rt1,rt4,(258380470,964092),rt4,(173250103,1506745),rt0,(189360624,1373272),(116663249,2306266),rt1,rt0,rt0,rt1,rt1,(173570515,1504090),rt2,(254340944,978290),(70379235,3913397),(45793374,6086630),rt4,rt1,rt760,rt761] [rt155,rt155,rt155,rt155,rt155,rt155,rt155,rt155,rt288,rt288,rt288,rt156,rt156,rt156,rt288,rt156,rt156,rt156,rt288,rt156,rt156,(115804204,2322764),(152883697,1730624),rt760,rt761],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt0,rt1,rt0,rt0,rt0,rt66,rt1,rt52,rt6,rt6,rt58,rt2,rt2,rt9,rt0,rt0,rt3,rt228,rt2,rt229,rt230,rt6,rt2,rt46,rt43] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt28,rt101,rt28,rt28,rt28,rt101,rt28,rt28,rt231,rt100,rt46,rt43],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt2,rt3,rt0,rt4,rt0,rt66,rt2,rt52,rt0,rt90,rt58,rt0,rt305,rt0,rt0,rt0,rt2,rt228,rt2,rt229,rt230,rt4,rt213,rt46,rt43] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt28,rt101,rt28,rt28,rt28,rt101,rt28,rt28,rt231,rt100,rt46,rt43],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt0,rt1,rt0,rt0,rt0,rt722,rt1,rt481,rt0,rt482,rt483,rt2,rt3,rt0,rt0,rt2,(168239250,1555217),(156684937,1687203),rt1,(68217517,4044008),(39851200,7017055),rt4,(230488313,1105196),rt762,rt763] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt115,rt115,rt115,rt157,rt157,rt157,rt764,rt157,rt157,rt157,rt764,rt157,rt157,rt231,(152343268,1736798),rt762,rt763],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt0,rt2,rt0,rt3,rt66,rt0,rt52,rt2,rt90,rt58,rt1,rt3,rt2,rt327,rt1,rt691,rt228,rt1,rt229,rt230,rt4,rt213,rt46,rt43] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt28,rt101,rt28,rt28,rt28,rt101,rt28,rt28,rt231,rt100,rt46,rt43],
quote90 11901 131112591028 3342587602 202924386 1260898 0 0 [rt2,rt1,rt1,rt1,rt0,rt2,rt0,(228326392,1117409),rt2,rt3,(171152525,1524123),rt6,rt2,rt9,rt3,rt1,rt0,rt2,rt3,(92107963,2960506),(59931531,4621668),rt1,(239524596,1054153),rt765,rt766] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt9,rt6,rt2,rt158,rt158,rt158,rt6,rt158,rt158,rt158,rt3,rt158,rt158,(121236386,2218435),(158315879,1668572),rt765,rt766],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt4,rt0,rt1,rt3,rt66,rt721,rt52,rt1,rt90,rt58,rt1,rt305,rt2,rt327,rt2,rt2,rt228,rt2,rt229,rt230,rt4,rt1,rt46,rt43] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt28,rt101,rt28,rt28,rt28,rt101,rt28,rt28,rt231,rt100,rt46,rt43],
quote90 11901 129178843089 2904275577 273677340 910326 0 0 [rt0,rt3,rt2,rt3,rt2,rt0,rt1,(207158536,1236981),rt3,rt3,(150210280,1761163),rt0,rt1,rt6,rt0,rt2,rt0,rt0,rt2,(83756809,3269587),(54497714,5095093),rt0,(236365869,1071995),rt767,rt43] [rt159,rt159,rt159,rt159,rt159,rt159,rt159,rt159,rt3,rt3,rt3,rt160,rt160,rt160,rt13,rt160,rt160,rt160,rt2,rt160,rt160,(119148598,2258532),(156228091,1692421),rt767,rt43],
quote90 0 166329679254 0 170456489 1529890 0 0 [rt4,rt0,rt1,rt0,rt14,rt14,rt0,(294585865,836837),rt0,rt2,rt0,rt1,rt0,rt1,rt4,rt3,rt2,rt3,rt0,(118248687,2275816),(76940426,3570715),rt1,(249412020,998301),rt768,rt769] [rt161,rt161,rt161,rt161,rt161,rt161,rt161,rt161,rt1,rt692,rt1,rt162,rt162,rt162,rt692,rt162,rt162,rt162,rt2,rt162,rt162,(127771567,2092922),(164851060,1593921),rt768,rt769],
quote90 11901 114425954791 4429413578 170456489 1529890 0 0 [rt9,rt3,rt9,rt13,rt2,rt0,rt0,(208716213,1228182),rt1,rt0,rt6,rt2,rt2,rt3,rt3,rt1,rt3,rt3,rt2,(88640115,3080652),(57675117,4806529),(286220600,866240),(238212923,1061562),(153295754,1725917),rt43] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt693,rt693,rt693,rt328,rt328,rt328,rt693,rt328,rt328,rt328,rt693,rt328,rt328,(115848262,2321918),(157448917,1678476),(153295754,1725917),rt43],
quote90 11901 108666657346 4936614676 171638965 1520093 0 0 [rt0,rt3,rt2,rt1,rt1,rt66,rt0,rt52,rt2,rt90,rt58,rt0,rt305,rt1,rt327,rt2,rt2,rt228,rt0,rt229,rt230,rt4,rt213,rt46,rt43] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt28,rt101,rt28,rt28,rt28,rt101,rt28,rt28,(113170067,2382659),rt100,rt46,rt43],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt3,rt0,rt4,rt0,rt4,rt66,rt4,rt52,rt0,rt90,rt58,(234866627,1080464),rt305,rt0,rt327,rt1,rt3,rt228,rt2,rt229,rt230,rt4,rt213,rt46,rt43] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt28,rt101,rt28,rt28,rt28,rt101,rt28,rt28,rt231,rt100,rt46,rt43]]
private theorem success : checkAll pk2_29_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22233166646627616,40813050369951936,38826477475752472,51497718044967144,34499132179756816,46643944374198736,47922769358432864,54158938398765152⟩,⟨22233165611069076,35237539754908712,34301028032250788,44297722867839632,31309980105584680,40981383037274656,41671981798524848,48335705421964048⟩,⟨22233164810075288,31530828984174412,29021337421989996,37109410852910472,27384870333989548,35330046157828812,33628435382327152,40364020462987752⟩,⟨19585990191015180,29368570162267544,29021326082431764,35228452203835848,27384858994431316,33482319510400984,33628424042768920,38797593988392168⟩,⟨18201823552624108,28669803526167592,27972944503962280,34105600505964704,26827786013176808,32734134823509224,32580273728720008,37564345865870704⟩,⟨15722575803395090,28458766420443080,24551292639892244,33426125149184336,22377410785880336,31607644066974416,31206127622377532,36507434956130648⟩,⟨8964383197535232,20049669661143316,21984515293490128,32006871420961832,18721902229201828,30281185166072268,27117785195219820,34377929876939352⟩,⟨7525916536540465,17388166827078004,20345724720236048,29600570975292900,18373928531902012,27505878982948628,27117784705563908,32634817727103684⟩,⟨24289425832,13078599508130524,17781754674308278,27158081736461272,10550804027323926,23469237084328752,23909918448693916,30753071601271952⟩,⟨23938488188,11473866001523594,17781754323370634,26007611807345344,10550803676386282,21884152922715668,23909918097756272,29913420556766452⟩,⟨23781331830,11473865844367236,17781754166214276,26007611650188984,10550803519229924,21884152765559312,23909917940599912,29913420399610096⟩,⟨18292650872,9491515181286936,9104951209046552,24828374843875244,10550798030548966,20259436370936028,19655730946944644,29052772950022084⟩,⟨18187047740,9491515075683804,9104951103443420,18596447992079484,10048379842188780,19746678113444844,19153312758584460,28851611029840528⟩]
private theorem credit : claim92 pk2_29_4_4_0 mn introIndices startCap (flat92 56181771807114120) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_4_4_0 lg 56181771807114120 ≤ 97814345476208760 := by decide +kernel
theorem cert : Cert pk2_29_4_4_0 vx1 97814345476208760 := approve _ lg mn tickets _ success 56181771807114120 qs92 credit amount
theorem total : totalFee pk2_29_4_4_0 97814345476208760 ≤ 101258274437441139 := by decide +kernel
end pk2_29_4_4_0_v
namespace pk2_29_5_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,13386470715,1122564933,182783701],
vx0,
![0,177424196512,0,1654930206],
![467385109169,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,593906757606,0,1083458592],
![12979176637467,0,143162732418,0],
![35133757685578,114776548215,51987513321,0],
![0,347323290615,0,0],
![26360447061981,187369209984,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx13
  | some i => match i.val with
    | 1 => ![720380425971,55813535393,13372966666,223247959]
    | 3 => ![1438918724792,71734030255,20630001786,149825168]
    | 4 => ![1078943557486,68273422483,16932412412,157760030]
    | 5 => vx13
    | 7 => vx13
    | 9 => ![2108552977476,124427449169,25336982520,490431042]
    | 10 => vx13
    | 12 => ![3031699608859,144042315315,34819354358,352312594]
    | 13 => vx13
    | 15 => ![2690282618805,139062562730,31312388760,374080418]
    | 16 => ![3962057070805,177912093642,44375793296,250024018]
    | 17 => ![2687365096805,130485303763,31282420027,429887234]
    | 18 => vx13
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt3,rt0,rt3,(274343249,907986),rt4,rt188,rt1,rt0,rt299,rt4,rt0,rt4,rt1,rt2,rt2,rt0,rt1,(68466887,4028481),(44328663,6294027),rt0,(228124970,1118546),rt740,rt741] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt142,rt142,rt142,rt742,rt142,rt142,rt142,rt742,rt142,rt142,rt6,(150781195,1754641),rt740,rt741],
quote90 11901 71733239370 6357585075 202924386 1260898 179170940 1457692 [rt0,rt0,rt1,rt2,rt0,rt1,rt2,(216145109,1186218),rt0,rt2,(188569521,1379826),rt6,rt0,rt3,rt9,rt1,rt0,rt2,rt3,(88349174,3090732),(57485812,4823234),rt1,(235645213,1076066),rt743,rt744] [rt143,rt143,rt143,rt143,rt143,rt143,rt143,rt143,rt13,rt9,rt6,rt144,rt144,rt144,rt2,rt144,rt144,rt144,rt3,rt144,rt144,(120143881,2239417),(155751767,1697862),rt743,rt744],
quote90 11901 68272637278 6490729045 222794841 1148655 167647586 1561976 [rt3,rt0,rt2,rt0,rt0,rt1,rt1,(190467405,1364102),rt2,rt1,(163165495,1613175),rt0,rt0,rt1,rt3,rt0,(192904558,1343911),(200103684,1284267),(282672016,878712),(78218792,3510057),(50894311,5465353),rt4,(231813515,1097711),rt745,rt746] [rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt584,rt584,rt584,rt146,rt146,rt146,rt747,rt146,rt146,rt146,rt747,rt146,rt146,(117611285,2288058),(153219171,1726792),rt745,rt746],
quote90 11901 123366550277 4211176221 202924386 1260898 0 0 [rt1,rt0,rt0,rt2,rt2,rt1,rt2,rt40,rt13,rt6,rt42,rt6,rt2,rt6,rt1,rt0,rt287,rt325,rt0,rt226,rt227,rt0,rt3,rt46,rt43] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt5,rt5,rt27,rt27,rt27,rt110,rt27,rt27,rt27,rt6,rt27,rt27,rt125,rt100,rt46,rt43],
quote90 11901 123366550277 4061973469 170456489 1529890 0 0 [rt0,rt1,rt1,rt4,rt1,rt4,rt3,rt40,rt2,rt1,rt42,rt0,rt748,rt2,rt3,rt0,rt287,rt325,rt0,rt226,rt227,rt4,rt1,rt46,rt43] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt27,rt110,rt27,rt27,rt27,rt110,rt27,rt27,rt125,rt100,rt46,rt43],
quote90 11901 124426593733 4133413913 232449309 1094119 0 0 [rt3,rt1,rt2,rt2,rt0,rt4,rt0,(175951208,1484367),rt0,rt0,rt2,rt1,rt2,rt0,rt0,rt1,(178780690,1460925),rt3,rt1,(72491854,3798038),(47167984,5907709),rt1,(229647367,1109947),(150900158,1753282),(156923256,1684480)] [rt329,rt329,rt329,rt329,rt329,rt329,rt329,rt329,(123857664,2168091),(123857664,2168091),(123857664,2168091),rt330,rt330,rt330,(127209279,2103721),rt330,rt330,rt330,(127209279,2103721),rt330,rt330,rt6,(151787437,1743147),(150900158,1753282),(156923256,1684480)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt0,rt0,rt1,rt0,rt4,rt3,rt40,rt1,rt1,rt3,rt1,rt748,rt1,(212405633,1207341),rt2,rt2,rt2,rt0,rt226,rt227,rt4,rt1,rt46,rt43] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt27,rt110,rt27,rt27,rt27,rt110,rt27,rt27,rt125,rt100,rt46,rt43],
quote90 11901 144041444139 2775599925 250671290 991188 0 0 [rt2,rt2,rt0,rt2,rt1,rt1,rt1,(241801014,1041294),rt0,rt3,(213951981,1198606),rt6,rt13,rt6,rt2,rt0,rt0,rt0,rt3,(98470956,2761368),(64071718,4314278),rt0,rt1,rt749,rt750] [rt147,rt147,rt147,rt147,rt147,rt147,rt147,rt147,rt3,rt2,rt6,rt148,rt148,rt148,rt3,rt148,rt148,rt148,rt6,rt148,rt148,(122674326,2190818),(158282212,1668957),rt749,rt750],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt3,rt1,rt2,rt4,rt2,rt1,rt4,rt40,rt4,rt2,rt42,rt1,rt0,rt1,rt3,rt1,rt2,rt2,rt1,rt226,rt227,(272600867,914110),rt213,rt46,rt43] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt27,rt110,rt27,rt27,rt27,rt110,rt27,rt27,rt125,rt100,rt46,rt43],
quote90 11901 139061779088 2432233559 250671290 991188 0 0 [rt2,rt3,rt1,rt2,rt0,rt2,rt1,(217447085,1178863),rt44,rt0,rt0,rt1,rt2,rt9,rt3,rt2,rt1,rt0,rt0,(88862830,3072936),(57820031,4793741),rt0,(235839498,1074969),rt751,rt752] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt304,rt304,rt304,rt149,rt149,rt149,rt304,rt149,rt149,rt149,rt304,rt149,rt149,(120272295,2236951),(155880181,1696395),rt751,rt752],
quote90 0 177911308789 0 327800896 720094 0 0 [rt4,rt0,rt1,rt1,rt4,rt14,rt1,(308165171,789109),rt4,rt2,rt0,rt1,rt0,rt1,rt0,rt1,rt0,rt0,rt0,(124652980,2152817),(81107485,3377670),(307265544,792271),(249376705,998500),rt753,rt754] [rt150,rt150,rt150,rt150,rt150,rt150,rt150,rt150,rt2,rt0,rt3,rt151,rt151,rt151,rt1,rt151,rt151,rt151,rt1,rt151,rt151,(129219832,2065463),(164827718,1594187),rt753,rt754],
quote90 11901 130484423601 3773059817 250671290 991188 0 0 [rt3,rt3,rt3,rt6,rt0,rt2,rt2,(217238969,1180039),rt0,rt2,rt3,rt0,rt9,rt2,rt3,rt0,rt3,rt3,rt2,(88780725,3075781),(57766608,4798455),rt4,rt1,(152623274,1733599),(158102100,1671014)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt694,rt694,rt694,rt331,rt331,rt331,rt694,rt331,rt331,rt331,rt694,rt331,rt331,(117489915,2290389),(154573653,1711320),(152623274,1733599),(158102100,1671014)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt0,rt0,rt1,rt0,rt578,rt0,rt40,rt4,rt1,rt42,rt4,rt748,rt4,rt1,rt2,rt287,rt325,rt0,rt226,rt227,rt4,rt213,rt46,rt43] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt27,rt110,rt27,rt27,rt27,rt110,rt27,rt27,rt125,rt100,rt46,rt43],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt1,rt0,rt1,rt0,rt4,rt4,rt40,rt4,rt1,rt42,rt4,rt2,rt1,rt1,rt2,rt287,rt325,rt1,rt226,rt227,rt4,rt0,rt46,rt43] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt27,rt110,rt27,rt27,rt27,rt110,rt27,rt27,rt125,rt100,rt46,rt43]]
private theorem success : checkAll pk2_29_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25980918872231496,44560802595555808,42574229701356344,55245470270571016,38246884405360688,50391696599802600,51670521584036744,57906690624369024⟩,⟨25980915986026720,38985290129866344,38048778407208424,48045473242797280,35057730480542324,44729133412232288,45419732173482496,52083455796921680⟩,⟨24398834260834536,33676180864706364,32769088463459700,40857161894380176,31132621375459252,39077797199298496,37376186423796848,44111771504457456⟩,⟨18803031317829268,31518638006917244,32769068071687284,38976194193091368,30279673275265344,37230061499656488,37376166032024432,42545335977647688⟩,⟨17326987407198826,30610360709356384,31217266533235784,37652536402951408,28723872181911260,36296212320170672,36156850161740592,41291450686576576⟩,⟨10222252834202324,30083106430501996,29480981177392628,36772263976163496,23710699375100024,33942208345964588,34490965106637380,40167714470620200⟩,⟨7023093418159149,20636818859022532,23978480412481704,34861069153403660,19695183144854096,32128131641022192,29662081802937576,37558892110897040⟩,⟨7023087734338589,17368249724365310,22223688725468360,32248227478172932,18851187901292876,29143059068844256,29662076119117016,35662915653836792⟩,⟨33223756244,13693274917626778,19183564829575312,29272228229744316,11811391906510194,25233985496116260,25900600557056296,33380726714281408⟩,⟨32817650172,12013122156444566,19183564423469240,28034355013801556,11811391500404122,23587041091285516,25900600150950224,32462919417718268⟩,⟨32604164096,12013121942958490,19183564209983164,28034354800315480,11811391286918046,23587040877799440,25900599937464148,32462919204232192⟩,⟨27554424296,9849946145418500,9970525707910746,26765530120493080,11811386237178246,21898918229366856,21781884390664700,31522162091773896⟩,⟨27449753532,9849946040747736,9970525603239982,19820444194234184,11248940480947770,21325157549269976,21219438634434220,31295655702756424⟩]
private theorem credit : claim92 pk2_29_5_0_0 mn introIndices startCap (flat92 59929525655698208) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_5_0_0 lg 59929525655698208 ≤ 104566169966945561 := by decide +kernel
theorem cert : Cert pk2_29_5_0_0 vx1 104566169966945561 := approve _ lg mn tickets _ success 59929525655698208 qs92 credit amount
theorem total : totalFee pk2_29_5_0_0 104566169966945561 ≤ 107972159268116240 := by decide +kernel
end pk2_29_5_0_0_v
namespace pk2_29_5_4_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,222544090603,740418133,111575694],
![0,0,0,55742322],
![0,0,0,44669465],
![847749515809,0,0,1836255224],
vx0,
vx0,
vx0,
![0,0,0,875475222],
vx0,
vx0,
vx0,
vx0,
![0,100959362162,143385832343,0],
![13014233543602,472979584723,0,0],
![5179535814905,637703436159,54136059656,0],
![30150054172559,0,0,0],
vx42] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx30
  | some i => match i.val with
    | 1 => ![720380430190,55813538277,13372967325,223247426]
    | 3 => ![1438240618985,71799658511,20643143071,147047246]
    | 4 => ![1078171988489,68307964154,16944590659,157620852]
    | 5 => vx30
    | 7 => vx30
    | 9 => ![1328604353085,108586757678,24158996320,556382676]
    | 10 => vx30
    | 12 => ![2425231309775,131113373950,32879008903,374080514]
    | 13 => vx30
    | 15 => ![2128479695771,129179628264,29830837900,385133833]
    | 16 => ![3354121162575,166330460872,42420373015,261069650]
    | 17 => ![2049546569243,114426809257,28892834620,485656194]
    | 18 => ![1278710313107,108667525164,21102182516,556381394]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt3,rt0,rt2,rt0,rt480,(301075995,814026),rt300,rt1,rt2,rt317,(237815200,1063809),(169762065,1537822),rt0,(194007133,1334776),rt0,(149437920,1769986),rt2,rt0,(60593964,4569281),(39241856,7126511),rt4,rt1,rt755,rt756] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt152,rt152,rt152,rt757,rt152,rt152,rt152,rt757,rt152,rt152,(113357887,2378179),(150437380,1758569),rt755,rt756],
quote90 11901 71798871882 6355059915 250671290 991188 179386294 1455908 [rt0,rt0,rt2,rt0,rt1,rt0,rt2,(198934493,1293954),rt2,rt6,(142073891,1871838),rt6,rt0,rt2,rt6,rt2,rt2,rt1,rt6,(80512255,3401954),(52386591,5304068),rt4,(235138655,1078928),rt758,rt759] [rt153,rt153,rt153,rt153,rt153,rt153,rt153,rt153,(96905810,2806753),rt3,rt6,rt154,rt154,rt154,rt6,rt154,rt154,rt154,rt6,rt154,rt154,(118337459,2274111),(155416952,1701687),rt758,rt759],
quote90 11901 68307182622 6489399940 222955085 1147750 167768165 1560598 [rt0,rt2,rt2,rt3,rt1,rt1,rt14,(173250103,1506745),rt0,(189360624,1373272),(116663249,2306266),rt0,rt2,rt2,rt0,rt2,(173570515,1504090),rt0,(254340944,978290),(70379235,3913397),(45793374,6086630),rt4,(231305958,1100578),rt760,rt761] [rt155,rt155,rt155,rt155,rt155,rt155,rt155,rt155,rt288,rt288,rt288,rt156,rt156,rt156,rt288,rt156,rt156,rt156,rt288,rt156,rt156,(115804204,2322764),(152883697,1730624),rt760,rt761],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt0,rt1,rt1,rt2,rt2,rt3,rt0,rt52,rt13,rt13,rt58,rt6,rt305,rt3,rt0,rt1,rt2,rt228,rt0,rt229,rt230,rt1,rt0,rt46,rt43] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt28,rt101,rt28,rt28,rt28,rt101,rt28,rt28,rt231,rt100,rt46,rt43],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt0,rt1,rt2,rt4,rt0,rt66,rt1,rt52,rt1,rt90,rt58,rt2,rt305,rt3,rt2,rt2,rt3,rt228,rt2,rt229,rt230,rt4,rt213,rt46,rt43] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt28,rt101,rt28,rt28,rt28,rt101,rt28,rt28,rt231,rt100,rt46,rt43],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt1,rt1,rt0,rt2,rt1,rt1,rt0,rt481,rt0,rt482,rt483,rt0,rt2,rt1,rt0,rt0,(168239250,1555217),(156684937,1687203),rt1,(68217517,4044008),(39851200,7017055),rt4,(230488313,1105196),rt762,rt763] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt115,rt115,rt115,rt157,rt157,rt157,rt764,rt157,rt157,rt157,rt764,rt157,rt157,rt231,(152343268,1736798),rt762,rt763],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt0,rt3,rt0,rt2,rt66,rt0,rt52,rt1,rt90,rt58,rt0,rt305,rt0,rt327,rt0,rt691,rt228,rt0,rt229,rt230,rt1,rt213,rt46,rt43] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt28,rt101,rt28,rt28,rt28,rt101,rt28,rt28,rt231,rt100,rt46,rt43],
quote90 11901 131112591028 3342587602 301642213 812036 0 0 [rt2,rt0,rt3,rt2,rt0,rt0,rt1,(228326392,1117409),rt0,rt6,rt2,rt6,rt9,rt6,rt9,rt0,rt1,rt2,rt9,(92107963,2960506),(59931531,4621668),rt0,(239524596,1054153),rt765,rt766] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt6,rt9,rt3,rt158,rt158,rt158,rt9,rt158,rt158,rt158,rt6,rt158,rt158,(121236386,2218435),(158315879,1668572),rt765,rt766],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt2,rt1,rt2,rt14,rt2,rt66,rt4,rt52,rt3,rt3,rt58,rt1,rt305,rt2,rt327,rt1,rt691,rt228,rt3,rt229,rt230,rt4,rt213,rt46,rt43] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt28,rt101,rt28,rt28,rt28,rt101,rt28,rt28,rt231,rt100,rt46,rt43],
quote90 11901 129178843089 2904275577 250671290 991188 0 0 [rt0,rt2,rt1,rt1,rt0,rt2,rt2,rt1,rt6,rt13,rt2,rt0,rt0,rt3,rt0,rt6,rt0,rt1,rt0,(83756809,3269587),(54497714,5095093),rt4,rt1,rt767,(158208756,1669796)] [rt159,rt159,rt159,rt159,rt159,rt159,rt159,rt159,rt6,rt6,rt13,rt160,rt160,rt160,rt6,rt160,rt160,rt160,rt2,rt160,rt160,(119148598,2258532),(156228091,1692421),rt767,(158208756,1669796)],
quote90 0 166329679254 0 202924386 1260898 0 0 [rt4,rt4,rt1,rt2,rt0,rt4,rt3,rt4,rt1,rt0,(236705792,1070075),rt4,rt2,rt0,rt4,rt0,rt1,rt2,rt0,(118248687,2275816),(76940426,3570715),rt1,(249412020,998301),rt768,rt769] [rt161,rt161,rt161,rt161,rt161,rt161,rt161,rt161,rt1,rt692,rt692,rt162,rt162,rt162,rt692,rt162,rt162,rt162,rt2,rt162,rt162,(127771567,2092922),(164851060,1593921),rt768,rt769],
quote90 11901 114425954791 4429413578 202924386 1260898 0 0 [rt6,rt6,rt0,rt6,rt1,rt1,rt3,(200644623,1279786),rt1,rt3,(144639841,1833187),rt2,rt3,rt0,rt6,rt0,rt9,rt9,rt9,(81186937,3374429),(53052370,5236609),rt4,rt1,(152544191,1734502),(158047996,1671632)] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt695,rt695,rt695,rt195,rt195,rt195,rt695,rt195,rt195,rt195,rt695,rt195,(65841651,4191933),(115848262,2321918),(155585623,1699760),(152544191,1734502),(158047996,1671632)],
quote90 11901 108666657346 4936614676 171638965 1520093 0 0 [rt1,rt2,rt4,rt4,rt0,rt66,rt0,rt52,rt0,rt90,rt58,rt0,rt3,rt0,rt327,rt1,rt691,rt228,rt0,rt229,rt230,rt1,rt1,rt46,rt43] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt28,rt101,rt28,rt28,rt28,rt101,rt28,rt28,(113170067,2382659),rt100,rt46,rt43],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt3,rt1,rt3,rt0,rt66,rt1,rt52,rt0,rt3,rt58,(234866627,1080464),rt305,rt1,rt327,rt1,rt691,rt228,rt2,rt229,rt230,rt4,rt213,rt46,rt43] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt28,rt101,rt28,rt28,rt28,rt101,rt28,rt28,rt231,rt100,rt46,rt43]]
private theorem success : checkAll pk2_29_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19634264998327660,38214148721651976,36227575827452520,48898816396667192,31900230531456860,44045042725898776,45323867710132912,51560036750465200⟩,⟨19634263596058348,32638637739897984,31702126017240060,41698820852828912,28711078090573960,38382481022263920,39073079783514128,45736803406953320⟩,⟨19634262795064564,28931926969163688,26422435406979280,34510508837899752,24785968318978832,32731144142818100,31029533367316432,37765118447977032⟩,⟨16987088176304062,26769668147556420,26422424067720648,32629550189124732,24785956979720200,30883417495689872,31029522028057800,36198691973681048⟩,⟨15602921538204046,26070901511747524,25374042489542220,31506698491544636,24228883998756748,30135232809089172,29981371714299948,34965443851450632⟩,⟨12968699233125088,25859864406045736,21952390625494988,30827223134787088,19826193250213140,29008742052577208,28607225607980272,33908532941733388⟩,⟨6365481183568475,17450767647176548,19385613279524392,29407969406996076,16123000215237308,27682283152106532,24518883181254080,31779027862973624⟩,⟨4927014522846113,14789264813382582,17746822706541682,27001668961598492,15775026518207546,24906976969254528,24518882691869512,30035915713409304⟩,⟨20148150084,12495045674425898,15182852661076106,24559179723228852,9390644129549976,21834223608323752,21311016435461708,28154169588039764⟩,⟨19683729972,10961913243591576,15182852196655994,23408709680630488,9390643665129864,20307403575955940,21311015971041596,27314518430051792⟩,⟨19526606108,10961913086467712,15182852039532130,23408709523506624,9390643508006000,20307403418832076,21311015813917732,27314518272927928⟩,⟨15976462360,9134644378391038,7967829751892977,22229474655730172,9390639957862252,18742409811541932,17358453733292868,26453872761877124⟩,⟨15870867976,9134644272796654,7967829646298593,17102458048227274,8943467281725016,18284897066273696,16911281057155632,26252710841704312⟩]
private theorem credit : claim92 pk2_29_5_4_0 mn introIndices startCap (flat92 53582870157936672) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_5_4_0 lg 53582870157936672 ≤ 95215443827054891 := by decide +kernel
theorem cert : Cert pk2_29_5_4_0 vx1 95215443827054891 := approve _ lg mn tickets _ success 53582870157936672 qs92 credit amount
theorem total : totalFee pk2_29_5_4_0 95215443827054891 ≤ 98621433128225570 := by decide +kernel
end pk2_29_5_4_0_v
namespace pk2_29_8_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,121904049751,0,1369429773],
vx0,
![0,0,5903164803,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,127963902655,188225807418,0],
![17514560659586,627840214795,0,753231787],
![396966861249,556478306446,0,0],
![29985031231928,0,0,0],
![26371851282981,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx14
  | some i => match i.val with
    | 1 => ![720380400233,55813552680,13372967048,223247426]
    | 3 => ![1376691435533,69905671819,21836147568,190663146]
    | 4 => ![1036696670572,70233826244,17599101647,207543666]
    | 5 => vx14
    | 7 => vx14
    | 9 => ![2580960868200,136565344559,29628438631,447631283]
    | 10 => vx14
    | 12 => ![3486778607256,146399858667,37549417872,402657443]
    | 13 => vx14
    | 15 => ![3121196755637,145626967738,32993504111,420808163]
    | 16 => ![4358865054960,180742101671,48417439971,359359683]
    | 17 => ![3116352967090,142368665115,31353479967,421049063]
    | 18 => vx14
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt1,rt0,rt1,rt0,rt4,rt4,rt306,rt1,rt2,rt506,rt0,rt2,rt1,rt0,rt1,rt2,rt0,rt0,(87201231,3130503),rt585,rt1,(228035434,1119052),rt307,rt586] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt116,rt116,rt116,rt20,rt116,rt116,rt116,rt20,rt116,(71045592,3877011),rt307,(150722015,1755317),rt307,rt586],
quote90 11901 69904761109 6427934352 249302945 998917 173171319 1507398 [rt0,rt4,rt1,rt0,rt0,rt0,rt2,(238808870,1058196),rt2,rt13,rt0,rt13,rt2,rt6,rt13,rt3,rt0,rt2,rt3,(110388028,2449011),(59201907,4679368),rt2,rt0,rt587,rt588] [rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt3,rt9,rt3,rt102,rt102,rt102,rt2,rt102,rt102,rt102,rt3,rt102,rt102,(154113556,1716576),(156518714,1689101),rt587,rt588],
quote90 11901 70233040058 6415304075 202924386 1260898 174248471 1498474 [rt1,rt4,rt0,rt0,rt0,rt4,rt4,rt1,rt1,rt0,rt2,rt1,rt1,rt1,rt1,rt2,rt0,rt0,rt1,(98779683,2752416),(52976264,5244061),rt4,rt1,rt589,rt590] [rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt103,rt103,rt103,rt60,rt103,rt103,rt103,rt60,rt103,rt103,(152624299,1733587),(153616628,1722252),rt589,rt590],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt0,rt0,rt0,rt3,rt2,rt1,rt1,rt57,rt2,rt13,rt2,rt13,rt0,rt13,rt0,rt1,rt3,rt269,rt0,rt126,rt70,rt0,rt1,rt64,rt53] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt6,rt6,rt13,rt18,rt18,rt18,rt8,rt18,rt18,rt18,rt9,rt18,rt18,rt127,rt128,rt64,rt53],
quote90 11901 134544546632 3604922226 202924386 1260898 0 0 [rt2,rt2,rt2,rt1,rt0,rt1,rt3,rt57,rt1,rt0,rt129,rt0,rt185,rt0,rt0,rt1,rt0,rt269,rt2,rt126,rt70,rt4,rt1,rt64,rt53] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt127,rt128,rt64,rt53],
quote90 11901 136564509477 3647907074 250671290 991188 0 0 [rt0,rt2,rt1,rt1,rt1,rt4,rt1,(205752987,1244920),rt4,rt0,(182142614,1433072),rt1,rt0,rt14,rt0,rt1,(240078367,1051024),rt2,rt14,(97346803,2793965),(47259957,5895760),rt4,rt0,rt591,rt592] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt104,rt104,rt104,rt39,rt104,rt104,rt104,rt39,rt104,rt104,(150277311,1760397),(153258408,1726344),rt591,rt592],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt3,rt1,rt0,rt1,rt1,rt0,rt57,rt14,rt0,rt129,rt3,rt185,rt4,rt4,rt0,rt2,rt0,rt2,rt126,rt70,rt4,rt270,rt64,rt53] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt127,rt128,rt64,rt53],
quote90 11901 146399033592 2672209148 250671290 991188 0 0 [rt2,rt0,rt2,rt1,rt0,rt3,rt0,rt4,rt2,rt9,rt1,rt3,rt6,rt9,rt3,rt1,rt1,rt2,rt9,(119048116,2260462),(63846378,4330146),rt0,rt1,(152967571,1729666),(158360872,1668058)] [rt332,rt332,rt332,rt332,rt332,rt332,rt332,rt332,rt2,rt3,rt3,rt333,rt333,rt333,rt6,rt333,rt333,rt333,rt3,rt333,rt333,(152967571,1729666),(158683736,1664370),(152967571,1729666),(158360872,1668058)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt1,rt4,rt1,rt4,rt4,rt57,rt1,rt2,rt0,rt4,rt185,rt1,rt1,rt4,rt1,rt2,rt0,rt126,rt70,rt4,rt270,rt64,rt53] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt127,rt128,rt64,rt53],
quote90 11901 145626153843 2118697106 302692628 808344 0 0 [rt2,rt1,rt0,rt0,rt0,rt1,rt1,(229121498,1112917),rt3,rt3,rt2,rt1,rt0,rt9,rt3,rt9,rt2,rt0,rt0,(106566160,2540164),(57152211,4852673),rt2,(235359992,1077677),rt770,rt53] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt507,rt507,rt163,rt163,rt163,rt507,rt163,rt163,rt163,rt507,rt163,rt163,(152756148,1732081),(155563247,1700016),rt770,rt53],
quote90 0 180741298782 0 202924386 1260898 0 0 [rt4,rt0,rt1,rt0,rt4,rt14,rt1,rt1,rt1,rt0,rt0,rt2,rt1,rt1,rt4,rt4,rt1,rt2,rt4,(148823517,1777004),(79815150,3434311),rt4,rt1,rt593,rt594] [rt105,rt105,rt105,rt105,rt105,rt105,rt105,rt105,rt3,rt1,rt0,rt106,rt106,rt106,rt0,rt106,rt106,rt106,rt1,rt106,rt106,(162361991,1622353),(166127587,1579339),rt593,rt594],
quote90 11901 142367809640 3287353165 250671290 991188 0 0 [rt2,rt6,rt9,rt6,rt0,rt0,rt1,(217732441,1177251),rt0,rt1,rt3,rt1,rt6,rt0,rt44,rt3,rt9,rt6,rt9,(102072943,2656922),(57063519,4860500),rt1,(233660485,1087278),(151864819,1742263),rt53] [rt334,rt334,rt334,rt334,rt334,rt334,rt334,rt334,rt771,rt771,rt2,rt508,rt508,rt508,rt771,rt508,rt508,rt508,rt771,rt508,(85920952,3181297),(151864819,1742263),(154439943,1712847),(151864819,1742263),rt53],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt0,rt0,rt1,rt0,rt1,rt2,rt57,rt14,rt1,rt0,rt14,rt185,rt14,(268752232,927637),rt4,rt0,rt269,rt0,rt126,rt70,rt4,rt270,rt64,rt53] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt127,rt128,rt64,rt53],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt0,rt0,rt2,rt1,rt4,rt4,rt57,rt0,rt1,rt129,rt0,rt2,rt0,rt3,rt1,rt0,rt2,rt3,rt126,rt70,rt14,rt270,rt64,rt53] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt6,rt18,rt18,rt18,rt8,rt18,rt18,rt127,rt128,rt64,rt53]]
private theorem success : checkAll pk2_29_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨34587893224862612,53167776948186944,51181204053987472,63852444623202144,46853858757991824,58998670952433736,60277495936667872,66513664977000160⟩,⟨34587873358059012,47592247501898648,46655735779240728,56652430614829576,43664687852574624,53336090784264592,54026689545514800,60690413168954000⟩,⟨30431020135621696,40466529672238008,41376045548684896,49464118979605392,39739578460684448,47684754284523832,45983143509022024,52718728589682656⟩,⟨23409196671053168,38132688303106936,41376043606673896,47583169728077992,37066790625357776,45837037034643208,45983141567011024,51152311512634304⟩,⟨21841169739320848,37081008448752056,39379725399857056,46022158001783440,35524703088494772,44629904658117304,44585058649774416,49868077240803160⟩,⟨15536617014501898,36610985752744992,37187405278310632,44904513643675120,30210946865107612,41278608047549648,42649294532644760,48660895855229984⟩,⟨13624180999338982,26150895979203492,31001465110690712,42534933582591944,25662958220584408,39005150858947992,37191006099324888,45606555628104440⟩,⟨12282908644214590,23143312348438888,28964895428260416,39765821724135536,24764942774524652,35801776554930696,37191002055800480,43586035031050208⟩,⟨9079157432,14267712629174024,25628497631565428,36441319409110384,15369697045942514,29976066654405624,32960156658102936,40954593763857776⟩,⟨7632609000,12517072710230920,25628496185016996,35114591364090180,15369695599394082,28183872617861720,32960155211554508,39973679788995864⟩,⟨7499781564,12517072577403484,25628496052189560,35114591231262744,15369695466566646,28183872485034284,32960155078727088,39973679656168432⟩,⟨3095369696,10722663738787074,13117118000693222,33754692063417316,15369691062154778,26346870675877056,28486805967478308,38968239910235248⟩,⟨2993401592,10722663636818970,13117117898725118,23839778542142496,14637801057006430,25602860719761808,27754915962329960,38719975625085336⟩]
private theorem credit : claim92 pk2_29_8_0_0 mn introIndices startCap (flat92 68536500493666656) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_8_0_0 lg 68536500493666656 ≤ 114287739565281765 := by decide +kernel
theorem cert : Cert pk2_29_8_0_0 vx1 114287739565281765 := approve _ lg mn tickets _ success 68536500493666656 qs92 credit amount
theorem total : totalFee pk2_29_8_0_0 114287739565281765 ≤ 117731668526514144 := by decide +kernel
end pk2_29_8_0_0_v
namespace pk2_29_8_8_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,85102336680,3180774316,127846544],
vx0,
vx0,
![0,0,0,1425100250],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,766003461355,174428883322,790750108],
![16063620860114,0,0,0],
![1291903684199,20599334158,676517324,0],
![26895997203240,358516042218,0,0],
![26707074473190,203965299236,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2458473872530,134545636162,24734594131,470704114]
  | some i => match i.val with
    | 1 => ![720380400233,55813541633,13372966712,223247324]
    | 3 => ![941537924573,67401771187,29217548732,208768504]
    | 4 => ![813267120573,60417106212,21124982666,217166424]
    | 5 => vx43
    | 7 => vx43
    | 9 => ![2458473872530,134545636162,31359373750,470704114]
    | 10 => ![2458473872530,134545636162,24734594131,470704114]
    | 12 => ![3100465699257,147144529490,39068651748,413553321]
    | 13 => vx43
    | 15 => ![2669710417257,138421036385,35637434320,441754681]
    | 16 => ![4069625067257,177794473990,55187689711,350100261]
    | 17 => ![3037946227790,138029009235,32263710890,429887234]
    | 18 => ![2458473872520,134545636162,24734593862,470704114]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt1,rt0,rt0,rt4,rt1,rt306,rt0,rt2,rt506,rt2,rt2,rt1,rt1,rt0,rt0,rt0,rt0,(79742627,3437752),rt585,rt1,(211618027,1211790),rt308,rt595] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt197,rt197,rt197,rt20,rt197,rt197,rt197,rt20,rt197,(95721532,2841093),rt308,(139870784,1905025),rt308,rt595],
quote90 11901 67400978613 6524265434 229979921 1108068 161720680 1629679 [rt3,rt0,rt2,rt0,rt0,rt0,rt0,rt4,rt2,rt9,rt0,rt3,rt0,rt3,rt6,rt1,rt0,(201438523,1273208),rt3,(123152440,2181636),(51233814,5428660),rt0,rt2,rt772,rt773] [rt133,rt133,rt133,rt133,rt133,rt133,rt133,rt133,rt3,rt133,rt6,rt198,rt198,rt198,rt9,rt198,rt198,rt198,rt6,rt198,rt9,(141061399,1887090),(150723237,1755303),rt772,rt773],
quote90 11901 60416321221 6792994687 198648513 1296323 139688597 1907769 [rt1,rt2,rt1,rt2,rt1,rt4,rt1,(233870222,1086093),rt0,rt0,(188405808,1381182),rt0,rt0,rt0,rt3,rt2,rt0,rt2,rt4,(100981025,2688584),(48885048,5695842),rt1,(219651204,1166413),rt596,rt597] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt509,rt509,rt509,rt3,rt509,rt509,rt509,rt3,rt509,(99172002,2741040),(140102093,1901540),(145180384,1825044),rt596,rt597],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt1,rt2,rt2,rt0,rt0,rt2,rt2,rt57,rt3,rt2,rt2,rt2,rt185,rt6,rt1,rt2,rt0,rt0,rt3,rt79,rt70,rt2,rt78,rt30,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt12,rt12,rt12,rt8,rt12,rt12,rt12,rt8,rt12,rt199,rt200,rt232,rt30,rt22],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt0,rt0,rt1,rt4,rt1,rt1,rt2,rt57,rt1,rt2,rt0,rt2,rt185,rt0,rt1,rt0,rt2,rt269,rt2,rt79,rt70,rt4,rt78,rt30,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt12,rt12,rt12,rt8,rt12,rt12,rt12,rt8,rt12,rt199,rt200,rt232,rt30,rt22],
quote90 11901 134544546632 3728703959 287700604 861038 0 0 [rt4,rt3,rt2,rt3,rt0,rt4,rt1,rt1,rt1,rt2,rt129,rt2,rt185,rt4,rt0,rt2,(233379342,1088866),rt0,rt4,(94630486,2873112),rt70,rt4,(217249186,1179981),rt30,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt201,rt201,rt201,rt8,rt201,rt201,rt201,rt8,rt201,rt199,rt200,(143592749,1848959),rt30,rt22],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt3,rt1,rt2,rt4,rt1,rt57,rt1,rt0,rt129,rt0,rt185,rt4,rt1,rt0,rt311,rt2,rt1,rt79,rt70,rt14,rt78,rt30,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt12,rt12,rt12,rt8,rt12,rt12,rt12,rt8,rt12,rt199,rt200,rt232,rt30,rt22],
quote90 11901 147143746622 2639550171 202924386 1260898 0 0 [rt2,rt2,rt2,rt0,rt2,rt2,rt2,rt4,rt1,rt6,rt0,rt3,rt2,rt2,rt9,rt0,rt0,rt0,rt2,(115751796,2323771),(56772604,4886172),rt0,rt0,rt774,rt775] [rt164,rt164,rt164,rt164,rt164,rt164,rt164,rt164,rt9,rt6,rt6,rt510,rt510,rt510,rt6,rt510,rt510,rt510,rt6,rt510,rt6,(143323608,1853013),(148873076,1776438),rt774,rt775],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt14,rt0,rt4,rt2,rt4,rt4,rt57,rt1,rt0,rt0,rt4,rt185,rt1,rt3,rt4,rt0,rt0,rt0,rt79,rt70,rt4,rt78,rt30,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt12,rt12,rt12,rt8,rt12,rt12,rt12,rt8,rt12,rt199,rt200,rt232,rt30,rt22],
quote90 11901 138420244279 2462875403 250671290 991188 0 0 [rt1,rt0,rt2,rt0,rt0,rt2,rt0,(247482123,1009202),rt3,rt6,rt0,rt0,rt0,rt2,rt3,rt6,rt2,(192203765,1349717),rt2,(106351200,2545291),(48885048,5695842),rt0,rt1,rt596,rt597] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt202,rt202,rt202,rt3,rt202,rt202,rt202,rt3,rt202,(99172002,2741040),(140102093,1901540),(146522927,1804821),rt596,rt597],
quote90 0 177793672922 0 327800896 720094 0 0 [rt1,rt0,rt1,rt0,rt0,rt1,rt2,rt4,rt0,rt2,rt0,rt3,rt1,rt0,rt0,rt1,rt2,rt3,rt1,(159913543,1650322),(74518876,3687353),rt4,(241941742,1040499),(143851467,1845062),(152806967,1731501)] [rt233,rt233,rt233,rt233,rt233,rt233,rt233,rt233,rt233,rt233,rt233,rt3,rt3,rt3,rt0,rt3,rt3,rt3,rt233,rt3,(151174773,1750145),(150571719,1757034),(159913513,1650322),(143851467,1845062),(152806967,1731501)],
quote90 11901 138028098627 3464729083 250671290 991188 0 0 [rt9,rt6,rt6,rt2,rt0,rt0,rt1,rt1,rt1,rt1,rt2,rt0,rt9,rt0,rt6,rt2,rt3,rt2,rt6,(97108121,2800886),(55627813,4987196),rt0,(218186323,1174687),(140780172,1891326),(150705788,1755503)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt2,rt2,rt511,rt511,rt511,rt2,rt511,rt511,rt511,rt2,rt511,(112850897,2390271),(142856041,1860057),(144212158,1839629),(140780172,1891326),(150705788,1755503)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt4,rt0,rt0,rt1,rt1,rt0,rt0,rt57,rt4,rt0,rt2,rt1,rt0,rt14,rt683,rt4,rt311,rt269,rt2,rt79,rt70,rt4,rt1,rt30,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt12,rt12,rt12,rt8,rt12,rt12,rt12,rt8,rt12,rt199,rt200,rt232,rt30,rt22],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt1,rt0,rt2,rt1,rt4,rt4,rt57,rt3,rt2,rt129,rt2,rt0,rt1,rt1,rt4,rt0,rt269,rt0,rt79,rt70,rt4,rt78,rt30,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt12,rt12,rt12,rt8,rt12,rt12,rt12,rt8,rt12,rt199,rt200,rt232,rt30,rt22]]
private theorem success : checkAll pk2_29_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨34587972391882172,53167856115206488,51181283221007032,63852523790221704,46853937925011376,58998750119453296,60277575103687424,66513744144019712⟩,⟨34587968359706860,47592342503546496,46655830780888576,56652525616477424,43664782854222464,53336185785912440,54026784547162640,60690508170601832⟩,⟨30431115204767604,40466624741383912,41376140617830816,49464214048751288,39739673529830368,47684849353669608,45983238578167960,52718823658828568⟩,⟨23409272814713000,38132764446766760,41376119750333736,47583245871737816,37066866769017600,45837113178302936,45983217710670880,51152387656294128⟩,⟨21841227603008308,37081066312439504,39379783263544528,46022215865470888,35524760952182228,44629962521804672,44585116513461896,49868135104490608⟩,⟨20917568852991736,37061915990762528,35035078389095752,44904552105233000,30210985326665500,41139910577889136,42649332994202656,48660934316787856⟩,⟨12521042061268204,25984170015131396,31001496388961168,42663791082708000,25662989498855068,39005182137218424,37191037377595344,45606586906374864⟩,⟨12521039437471780,22751761379102084,28905403602444156,39863750338967704,24764975472523032,35801809252929164,37191034753798920,43586067729048624⟩,⟨38116939280,14267741666955872,25628526669347288,36441348446892184,15369726083724362,29976095692187472,32960185695884804,40954622801639624⟩,⟨36720983832,12517101798605752,25628525273391840,35114620452464968,15369724687768914,28183901706236552,32960184299929356,39973708877370704⟩,⟨36492757400,12517101570379320,25628525045165408,35114620224238536,15369724459542482,28183901478010120,32960184071702924,39973708649144272⟩,⟨30581789624,10722691225207004,13117145487113150,33754719549837132,15369718548574706,26346898162296984,28486833453898236,38968267396655184⟩,⟨30481305488,10722691124722868,13117145386629014,23839806030046396,14637828544910326,25602888207665704,27754943450233856,38720003112989232⟩]
private theorem credit : claim92 pk2_29_8_8_0 mn introIndices startCap (flat92 68536576694892592) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_8_8_0 lg 68536576694892592 ≤ 110684696355602695 := by decide +kernel
theorem cert : Cert pk2_29_8_8_0 vx1 110684696355602695 := approve _ lg mn tickets _ success 68536576694892592 qs92 credit amount
theorem total : totalFee pk2_29_8_8_0 110684696355602695 ≤ 114128625316835074 := by decide +kernel
end pk2_29_8_8_0_v
namespace pk2_29_9_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,7598055217,255406304,80749875],
![0,0,0,1288679899],
vx0,
![0,114305994534,5647758499,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,755804117450,1646802599,0],
![17514560659586,0,186579004819,753231787],
![30381998093177,13765523331,0,0],
![0,542712783115,0,0],
![26371851282981,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx15
  | some i => match i.val with
    | 1 => ![720380400233,55813552680,13372967048,223247425]
    | 3 => ![1376691435533,69905671819,21836147568,190663145]
    | 4 => ![1036696670572,70233826244,17599101647,207543665]
    | 5 => vx15
    | 7 => vx15
    | 9 => ![2580960868200,136565344559,29628438692,447631282]
    | 10 => vx15
    | 12 => ![3441475519697,155422257819,36984847922,404907302]
    | 13 => vx15
    | 15 => ![3121196755637,145626967738,32993504111,420808162]
    | 16 => ![4358865054960,180742174440,48417439971,359359682]
    | 17 => ![3037946184000,138028986927,30309227268,440848122]
    | 18 => vx15
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt1,rt1,rt3,rt4,rt4,rt306,rt2,rt0,rt506,rt0,rt0,rt0,rt2,rt4,rt3,(185516462,1405120),rt2,(87201231,3130503),rt585,rt4,(228035434,1119052),rt307,rt586] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt116,rt116,rt116,rt20,rt116,rt116,rt116,rt20,rt116,(71045592,3877011),rt307,(150722015,1755317),rt307,rt586],
quote90 11901 69904761109 6427934352 249302945 998917 173171319 1507398 [rt3,rt3,rt1,rt1,rt0,rt1,rt0,(238808870,1058196),rt2,rt6,rt1,rt6,rt0,rt2,rt6,rt3,rt0,rt1,rt2,(110388028,2449011),(59201907,4679368),rt1,rt1,rt587,rt588] [rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt6,rt2,rt102,rt102,rt102,rt92,rt102,rt102,rt102,rt2,rt102,rt102,(154113556,1716576),(156518714,1689101),rt587,rt588],
quote90 11901 70233040058 6415304075 231567070 1099103 174248471 1498474 [rt0,rt0,rt0,rt0,rt14,rt14,rt4,rt1,rt1,rt1,rt2,rt2,rt0,rt0,rt1,rt0,rt3,rt1,rt4,(98779683,2752416),(52976264,5244061),rt4,(232414848,1094314),rt589,rt590] [rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt103,rt103,rt103,rt60,rt103,rt103,rt103,rt60,rt103,rt103,(152624299,1733587),(153616628,1722252),rt589,rt590],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt0,rt2,rt1,rt1,rt2,rt2,rt0,rt0,rt3,rt3,rt129,rt13,rt0,rt6,rt0,rt0,rt3,rt2,rt1,rt126,rt70,rt0,rt1,rt64,rt53] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt13,rt18,rt18,rt18,rt6,rt18,rt18,rt127,rt128,rt64,rt53],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt0,rt1,rt1,rt14,rt2,rt4,rt2,rt57,rt3,rt0,rt3,rt1,rt185,rt1,rt2,rt0,rt0,rt269,rt0,rt126,rt70,rt1,rt1,rt64,rt53] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt127,rt128,rt64,rt53],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt0,rt1,rt0,rt0,rt0,rt4,rt1,(205752987,1244920),rt4,rt2,(182142614,1433072),rt2,rt2,rt1,rt0,rt3,rt1,rt2,rt4,(97346803,2793965),(47259957,5895760),rt14,(231872878,1097375),rt591,rt592] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt104,rt104,rt104,rt39,rt104,rt104,rt104,rt39,rt104,rt104,(150277311,1760397),(153258408,1726344),rt591,rt592],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt0,rt0,rt1,rt0,rt1,rt0,rt57,rt4,rt2,rt0,rt3,rt2,rt1,rt1,rt2,rt1,rt0,rt0,rt126,rt70,rt1,rt270,rt64,rt53] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt127,rt128,rt64,rt53],
quote90 11901 155421412317 2276537737 250671290 991188 0 0 [rt2,rt1,rt2,rt0,rt1,rt0,rt2,rt4,rt0,rt6,rt2,rt6,rt3,rt9,rt9,rt2,rt0,rt0,rt6,(117501348,2290169),(63016835,4388564),rt1,(239496100,1054314),rt776,rt777] [rt165,rt165,rt165,rt165,rt165,rt165,rt165,rt165,rt6,rt6,rt13,rt166,rt166,rt166,rt13,rt166,rt166,rt166,rt6,rt166,rt166,(155435667,1701473),(158297044,1668787),rt776,rt777],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt4,rt2,rt1,rt1,(284305601,872970),rt1,rt57,rt4,rt1,rt129,rt4,rt185,rt1,rt0,rt1,rt1,rt2,rt0,rt126,rt70,rt1,rt270,rt64,rt53] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt127,rt128,rt64,rt53],
quote90 11901 145626153843 2118697106 302692628 808344 0 0 [rt2,rt1,rt1,rt2,rt3,rt2,rt1,rt0,rt2,rt9,rt2,rt0,rt0,rt6,rt0,rt3,rt0,rt2,rt1,(106566160,2540164),(57152211,4852673),rt0,(235359992,1077677),rt770,(157616306,1676563)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt3,rt507,rt2,rt163,rt163,rt163,rt507,rt163,rt163,rt163,rt507,rt163,rt163,(152756148,1732081),(155563247,1700016),rt770,(157616306,1676563)],
quote90 0 180741298782 0 202924386 1260898 0 0 [rt14,rt0,rt4,rt0,rt4,rt1,rt0,rt1,rt0,rt0,rt1,rt0,rt0,rt3,rt0,rt1,rt1,rt3,rt1,(148823517,1777004),(79815150,3434311),rt14,rt1,rt593,rt594] [rt105,rt105,rt105,rt105,rt105,rt105,rt105,rt105,rt0,rt2,rt1,rt106,rt106,rt106,rt0,rt106,rt106,rt106,rt1,rt106,rt106,(162361991,1622353),(166127587,1579339),rt593,rt594],
quote90 11901 138028098627 3464729083 202924386 1260898 0 0 [rt3,rt3,rt6,rt3,rt1,rt2,rt2,rt1,rt2,rt0,rt9,rt1,rt2,rt1,rt6,rt0,rt3,rt0,rt6,(99211977,2739881),(55627813,4987196),rt1,(232578358,1093390),(151631403,1744929),rt53] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt2,rt2,rt512,rt512,rt512,rt2,rt512,rt512,rt512,rt2,rt512,(83759199,3269490),(150677679,1755824),(153724701,1721017),(151631403,1744929),rt53],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt0,rt0,rt4,rt0,rt4,rt1,rt57,rt1,rt2,rt0,rt1,rt2,rt4,rt4,rt4,rt2,rt269,rt2,rt126,rt70,rt0,rt270,rt64,rt53] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt127,rt128,rt64,rt53],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt3,rt1,rt0,rt0,rt4,rt1,rt4,rt57,rt3,rt1,rt129,rt0,rt2,rt1,rt4,rt0,(207011848,1237809),rt0,rt1,rt126,rt70,rt1,rt270,rt64,rt53] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt127,rt128,rt64,rt53]]
private theorem success : checkAll pk2_29_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨31581920227620636,50161803950944960,48175231056745496,60846471625960168,43847885760749840,55992697955191752,57271522939425888,63507691979758176⟩,⟨31581900363858212,44586274507697848,43649762785039928,53646457620628776,40658714858373816,50330117790063792,51020716551313992,57684440174753184⟩,⟨27425047141420892,37460556678037200,38370072554484088,46458145985404560,36733605466483640,44678781290322880,42977170514821208,49712755595481840⟩,⟨20403223749891712,35126715381945480,38370070685512440,44577196806916528,34060817704196316,42831064113481640,42977168645849560,48146338591472832⟩,⟨18835196888727892,34075035598159108,36373752549264112,43016185151190496,32518730237901812,41623931807524272,41579085799181456,46862104390210192⟩,⟨12530644161225628,33605012899468516,34181432425034448,41898540790398928,27204974011831396,38272635194273432,39643321679368544,45654923001953752⟩,⟨10421045471184934,23207216891052836,27995492285196496,39528960757097664,22656985395090240,35999178033453756,34185033273830668,42600582802610200⟩,⟨9087243071499022,20137337622363844,26006343413845392,36759846998060352,21758968048449480,32795801828855560,34185027329725344,40580060304975072⟩,⟨10570136176,13865983390368778,22622522919477680,33435344697022620,14009840038435078,28214478917114200,29954181946015188,37948619051770016⟩,⟨9124895000,12164635586816854,22622521474236504,32108616653309680,14009838593193902,26471576995961476,29954180500774012,36967705078215360⟩,⟨8992067558,12164635453989412,22622521341409064,32108616520482240,14009838460366460,26471576863134032,29954180367946568,36967704945387920⟩,⟨2645810604,10420749090463940,11708158878723268,30748715410791716,14009832114109506,24685097529067744,25717988347022168,35962263257609652⟩,⟨2543842496,10420748988495832,11708158776755160,22128905221408496,13342697275555736,24005842739547072,25050853508468400,35713998972459736⟩]
private theorem credit : claim92 pk2_29_9_0_0 mn introIndices startCap (flat92 65530527491136296) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_9_0_0 lg 65530527491136296 ≤ 111281766563107589 := by decide +kernel
theorem cert : Cert pk2_29_9_0_0 vx1 111281766563107589 := approve _ lg mn tickets _ success 65530527491136296 qs92 credit amount
theorem total : totalFee pk2_29_9_0_0 111281766563107589 ≤ 114687755864278268 := by decide +kernel
end pk2_29_9_0_0_v
namespace pk2_29_9_1_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,121904049751,2631461327,181871022],
vx0,
![0,0,3271703476,1187558752],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,127963902655,4048723122,753231787],
![17514560659586,627840214795,183500566973,0],
![30381998093177,13765523331,676517324,0],
![0,343703802811,0,0],
![26371851282981,199008980304,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx16
  | some i => match i.val with
    | 1 => ![720380400233,55813552680,13372967047,223247425]
    | 3 => ![1376691435533,69905671819,21836147568,190663145]
    | 4 => ![1036696670572,70233826244,17599101646,207543665]
    | 5 => vx16
    | 7 => vx16
    | 9 => ![2580960868200,136565344559,29628438691,447631282]
    | 10 => vx16
    | 12 => ![3441475519697,155422257819,36984847921,404907302]
    | 13 => vx16
    | 15 => ![3113096674256,147451198900,32892560630,421211122]
    | 16 => ![4358865054960,180742174440,48417439970,359359682]
    | 17 => ![3048718462667,138028986927,28041550311,440848122]
    | 18 => vx16
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt2,rt0,rt0,rt1,rt4,rt306,rt2,rt2,rt506,rt0,rt0,rt0,rt2,rt4,rt3,(185516462,1405120),rt0,(87201231,3130503),rt585,rt0,(228035434,1119052),rt307,rt586] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt116,rt116,rt116,rt20,rt116,rt116,rt116,rt20,rt116,(71045592,3877011),rt307,(150722015,1755317),rt307,rt586],
quote90 11901 69904761109 6427934352 249302945 998917 173171319 1507398 [rt1,rt0,rt0,rt2,rt0,rt1,rt0,(238808870,1058196),rt2,rt3,rt0,rt6,rt3,rt2,rt6,rt0,rt2,rt1,rt6,(110388028,2449011),(59201907,4679368),rt1,rt1,rt587,rt588] [rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt6,rt13,rt9,rt102,rt102,rt102,rt3,rt102,rt102,rt102,rt3,rt102,rt102,(154113556,1716576),(156518714,1689101),rt587,rt588],
quote90 11901 70233040058 6415304075 202924386 1260898 174248471 1498474 [rt0,rt0,rt1,rt2,rt1,rt4,rt4,(209384940,1224404),rt2,rt0,rt0,rt3,rt0,rt2,rt2,rt1,rt3,rt0,rt4,(98779683,2752416),(52976264,5244061),rt4,(232414848,1094314),rt589,rt590] [rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt103,rt103,rt103,rt60,rt103,rt103,rt103,rt60,rt103,rt103,(152624299,1733587),(153616628,1722252),rt589,rt590],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt1,rt0,rt0,rt0,rt2,rt0,rt0,rt57,rt6,rt13,rt129,rt2,rt185,rt3,rt1,rt4,rt1,rt2,rt2,rt126,rt70,rt0,rt1,rt64,rt53] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt9,rt13,rt6,rt18,rt18,rt18,rt44,rt18,rt18,rt18,rt6,rt18,rt18,rt127,rt128,rt64,rt53],
quote90 11901 134544546632 3604922226 202924386 1260898 0 0 [rt3,rt3,rt3,rt4,rt1,rt4,rt0,rt57,rt0,rt4,rt2,rt2,rt185,rt0,rt0,rt3,rt1,rt269,rt2,rt126,rt70,rt4,rt270,rt64,rt53] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt127,rt128,rt64,rt53],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt3,rt1,rt0,rt1,rt0,rt1,rt0,rt1,rt1,rt0,rt2,rt0,rt0,rt1,rt2,rt0,rt1,rt0,rt0,(97346803,2793965),(47259957,5895760),rt1,(231872878,1097375),rt591,rt592] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt104,rt104,rt104,rt39,rt104,rt104,rt104,rt39,rt104,rt104,(150277311,1760397),(153258408,1726344),rt591,rt592],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt2,rt3,rt0,rt0,rt4,rt0,rt57,rt4,rt0,rt0,rt1,rt0,rt14,(268752232,927637),rt0,rt2,rt269,rt0,rt126,rt70,rt4,rt1,rt64,rt53] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt127,rt128,rt64,rt53],
quote90 11901 155421412317 2276537737 250671290 991188 0 0 [rt2,rt1,rt3,rt2,rt2,rt0,rt0,rt4,rt0,rt3,(242870531,1035252),rt2,rt9,rt6,rt2,rt1,rt2,rt0,rt9,(117501348,2290169),(63016835,4388564),rt2,(239496100,1054314),rt776,rt777] [rt165,rt165,rt165,rt165,rt165,rt165,rt165,rt165,rt2,rt3,rt6,rt166,rt166,rt166,rt2,rt166,rt166,rt166,rt3,rt166,rt166,(155435667,1701473),(158297044,1668787),rt776,rt777],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt3,rt4,rt0,rt1,rt0,rt4,rt14,rt57,rt4,rt3,rt0,rt1,rt185,rt4,rt0,rt1,rt1,rt2,rt2,rt126,rt70,rt1,rt1,rt64,rt53] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt127,rt128,rt64,rt53],
quote90 11901 147450351637 2031567329 250671290 991188 0 0 [rt2,rt3,rt0,rt1,rt1,rt3,rt0,rt1,rt2,rt2,rt0,rt1,rt1,rt6,rt1,rt6,rt2,rt0,rt2,(106289602,2546760),(57003891,4865762),rt2,rt1,(151855125,1742374),(157599809,1676752)] [rt271,rt271,rt271,rt271,rt271,rt271,rt271,rt271,rt2,rt271,rt271,rt335,rt335,rt335,rt2,rt335,rt335,rt335,rt271,rt335,rt335,(153255162,1726381),(155494108,1700805),(151855125,1742374),(157599809,1676752)],
quote90 0 180741298782 0 250671290 991188 0 0 [rt4,rt2,rt4,rt0,rt4,rt4,rt1,rt1,rt1,rt0,rt3,rt0,rt1,rt0,rt0,rt1,rt1,rt1,rt2,(148823517,1777004),(79815150,3434311),rt4,rt4,rt593,rt594] [rt105,rt105,rt105,rt105,rt105,rt105,rt105,rt105,rt0,rt2,rt1,rt106,rt106,rt106,rt1,rt106,rt106,rt106,rt3,rt106,rt106,(162361991,1622353),(166127587,1579339),rt593,rt594],
quote90 11901 138028098627 3464729083 250671290 991188 0 0 [rt6,rt9,rt13,rt6,rt0,rt1,rt0,(194732929,1328763),rt0,rt2,rt9,rt0,rt6,rt1,rt9,rt0,rt13,rt3,rt3,(92999163,2929630),(55825062,4969789),rt2,rt1,(151663472,1744563),(157468692,1678250)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt778,rt778,rt778,rt513,rt513,rt513,rt2,rt513,rt513,rt513,rt778,rt513,(84056198,3257373),(150677679,1755824),(152171498,1738760),(151663472,1744563),(157468692,1678250)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt0,rt2,rt1,rt1,rt4,rt0,rt57,rt4,rt1,rt0,rt4,rt2,rt1,rt1,rt4,rt2,rt2,rt1,rt126,rt70,rt1,rt270,rt64,rt53] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt127,rt128,rt64,rt53],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt2,rt0,rt2,rt14,rt1,rt4,rt57,rt2,rt0,rt129,rt4,rt3,rt6,rt0,rt1,rt0,rt3,rt0,rt126,rt70,rt4,rt270,rt64,rt53] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt18,rt8,rt18,rt18,rt127,rt128,rt64,rt53]]
private theorem success : checkAll pk2_29_9_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨27942192379170680,46522076102495000,44535503208295536,57206743777510208,40208157912299880,52352970106741808,53631795090975936,59867964131308216⟩,⟨27942172515408256,40946546659247896,40010034936589968,50006729772178816,37018987009923944,46690389941613832,47380988702864040,54044712326303224⟩,⟨23785319293086556,33820828829702864,34730344706149752,42818418137070216,33093877618149352,41039053441988568,39337442666486912,46073027747147520⟩,⟨16763484762198030,31486976394251796,34730331697818752,40937457819222832,30421078716502632,39191325125787984,39337429658155912,44506599603779168⟩,⟨15195447138506962,30435285847938160,32734002799043160,39376435400969536,28878980487680884,37984182057303336,37939336048960544,43222354639989264⟩,⟨8890894411049081,29965263149291576,30541682674857732,38258791040222216,23565224261654728,34632885444096808,36003571929191880,42015173251777048⟩,⟨6781291483928769,19567462903796652,24355738297940092,35889206769841148,19017231407833820,32359424046197312,30545279286574264,38960828815353752⟩,⟨5447489084513950,16497583635378952,22366589426860264,33120093011075160,18119214061464392,29156047841870408,30545273342740228,36940306317989920⟩,⟨34649955800,13379572629311682,18982766799251172,29795588576796092,12363282208323002,26081486246125408,26314425825788680,34308862931543476⟩,⟨31450922796,11737908328517220,18982763600218168,28468858779291312,12363279009289998,24398267827730148,26314422626755676,33327947204197004⟩,⟨31318127666,11737908195722090,18982763467423040,28468858646496184,12363278876494868,24398267694935016,26314422493960544,33327947071401872⟩,⟨24978727198,10055199227016130,10838555644159504,27108957543662160,12363272537094400,22672965755688232,23201803202526712,32322505390480096⟩,⟨14374492104,10055188622781036,10002135851277022,20057310099565952,11774535858651344,22072109126278272,21776657335436264,32074230603063192⟩]
private theorem credit : claim92 pk2_29_9_1_0 mn introIndices startCap (flat92 61890799641808848) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_9_1_0 lg 61890799641808848 ≤ 107642038713803284 := by decide +kernel
theorem cert : Cert pk2_29_9_1_0 vx1 107642038713803284 := approve _ lg mn tickets _ success 61890799641808848 qs92 credit amount
theorem total : totalFee pk2_29_9_1_0 107642038713803284 ≤ 111048028014973963 := by decide +kernel
end pk2_29_9_1_0_v
namespace pk2_29_9_8_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,7598055217,173723815,72104222],
![0,0,0,55742322],
![0,7255089317,3007050502,0],
![0,70249192147,0,1425100250],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,164765615726,22455348880,0],
![16063620860114,601470365720,152650051766,790750108],
![1291903684199,20366814067,0,0],
![26895997203240,562481341453,0,0],
![26707074473191,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2458473872530,134545348557,24734594130,470704114]
  | some i => match i.val with
    | 1 => ![720380400233,55813541633,13372966711,223247324]
    | 3 => ![941537924572,67401771186,29217548731,208768504]
    | 4 => ![720380400233,57183323576,22590801154,223247324]
    | 5 => vx44
    | 7 => ![2458473872520,134545348557,24734594130,470704114]
    | 9 => ![2458473872530,134545348557,31359373749,470704114]
    | 10 => vx44
    | 12 => ![3100465699256,147144529490,39219688193,413553321]
    | 13 => vx44
    | 15 => ![2669710417256,138421036384,35637434330,441754681]
    | 16 => ![4026831471256,177794473989,55187689710,352902001]
    | 17 => ![3336829646760,138028911479,30390909785,429887234]
    | 18 => ![2458473872530,134545348557,24734594130,470704114]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt1,rt0,rt1,rt1,rt4,rt306,rt0,rt2,rt506,rt1,rt0,rt2,rt0,rt0,rt2,rt0,rt0,(79742627,3437752),rt585,rt4,(211618027,1211790),rt308,rt595] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt197,rt197,rt197,rt20,rt197,rt197,rt197,rt20,rt197,(95721532,2841093),rt308,(139870784,1905025),rt308,rt595],
quote90 11901 67400978613 6524265434 229979921 1108068 161720680 1629679 [rt2,rt1,rt1,rt0,rt0,rt0,rt1,rt4,rt0,rt13,rt2,rt3,rt0,rt9,rt3,rt0,rt2,rt2,rt3,(123152440,2181636),(51233814,5428660),rt0,rt1,rt772,rt773] [rt133,rt133,rt133,rt133,rt133,rt133,rt133,rt133,rt3,rt3,rt6,rt198,rt198,rt198,rt6,rt198,rt198,rt198,rt3,rt198,rt9,(141061399,1887090),(150723237,1755303),rt772,rt773],
quote90 11901 57182532157 6917412203 175960032 1484294 123734175 2170463 [rt0,rt2,rt0,rt0,rt1,rt4,rt4,rt1,rt3,rt2,rt3,rt0,rt3,rt1,rt0,rt2,rt1,rt0,rt4,(104996968,2577590),rt585,rt0,(221170187,1157832),rt308,rt595] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt514,rt514,rt514,rt20,rt514,rt514,rt514,rt20,rt514,(95721532,2841093),rt308,(146184369,1809921),rt308,rt595],
quote90 11901 134544546632 3767153075 202924386 1260898 0 0 [rt1,rt1,rt1,rt3,rt4,rt0,rt0,rt57,rt13,rt6,rt0,rt9,rt3,rt9,rt0,rt1,rt2,rt0,rt2,rt79,rt70,rt3,rt1,rt30,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt6,rt6,rt13,rt12,rt12,rt12,rt8,rt12,rt12,rt12,rt6,rt12,rt199,rt200,rt232,rt30,rt22],
quote90 11901 134544546632 3604922226 202924386 1260898 0 0 [rt1,rt3,rt0,rt1,rt0,rt4,rt0,rt57,rt0,rt2,rt0,rt1,rt185,rt2,rt1,rt2,rt311,rt269,rt0,rt79,rt70,rt4,rt78,rt30,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt12,rt12,rt12,rt8,rt12,rt12,rt12,rt8,rt12,rt199,rt200,rt232,rt30,rt22],
quote90 11901 134544546632 3728703959 287700604 861038 0 0 [rt4,rt0,rt0,rt2,rt1,rt1,rt1,(217773368,1177020),rt4,rt3,rt129,rt1,rt2,rt14,rt1,rt2,(233379342,1088866),rt0,rt14,(94630486,2873112),rt70,rt4,(217249186,1179981),rt30,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt201,rt201,rt201,rt8,rt201,rt201,rt201,rt8,rt201,rt199,rt200,(143592749,1848959),rt30,rt22],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt0,rt3,rt4,rt1,rt4,rt0,rt57,rt1,rt2,rt3,rt2,rt2,rt14,rt683,rt0,rt311,rt0,rt0,rt79,rt70,rt4,rt1,rt30,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt12,rt12,rt12,rt8,rt12,rt12,rt12,rt8,rt12,rt199,rt200,rt232,rt30,rt22],
quote90 11901 147143746622 2639550171 250671290 991188 0 0 [rt0,rt2,rt1,rt0,rt1,rt0,rt1,rt4,rt1,rt2,rt2,rt6,rt13,rt6,rt9,rt3,rt2,rt0,rt6,(116165595,2315823),(56772604,4886172),rt0,rt1,rt774,rt775] [rt164,rt164,rt164,rt164,rt164,rt164,rt164,rt164,rt6,rt6,rt9,rt515,rt515,rt515,rt6,rt515,rt515,rt515,rt2,rt515,rt6,(143323608,1853013),(148976526,1775256),rt774,rt775],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt4,rt0,rt4,rt2,rt4,rt4,rt57,rt14,rt2,rt0,rt4,rt0,rt14,rt2,rt4,rt2,rt0,rt2,rt79,rt70,rt1,rt1,rt30,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt12,rt12,rt12,rt8,rt12,rt12,rt12,rt8,rt12,rt199,rt200,rt232,rt30,rt22],
quote90 11901 138420244279 2462875403 202924386 1260898 0 0 [rt0,rt1,rt2,rt2,rt0,rt2,rt0,(247482123,1009202),rt2,rt6,rt2,rt1,rt2,rt6,rt2,rt6,rt3,(192203765,1349717),rt0,(106351200,2545291),(48885048,5695842),rt0,(221682410,1154939),rt596,rt597] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt202,rt202,rt202,rt3,rt202,rt202,rt202,rt3,rt202,(99172002,2741040),(140102093,1901540),(146522927,1804821),rt596,rt597],
quote90 0 177793672922 0 327800896 720094 0 0 [rt4,rt0,rt4,rt0,rt4,rt4,rt2,rt14,rt0,rt3,rt0,rt2,rt2,rt0,rt0,rt4,rt1,rt0,rt0,(159913543,1650322),(73735282,3730141),rt1,(241941742,1040499),(143724071,1846981),(152719811,1732496)] [rt309,rt309,rt309,rt309,rt309,rt309,rt309,rt309,rt0,rt0,rt0,rt3,rt3,rt3,rt0,rt3,rt3,rt3,rt309,rt3,(149585112,1768304),(150251675,1760690),(159913513,1650322),(143724071,1846981),(152719811,1732496)],
quote90 11901 138028098627 3464729083 250671290 991188 0 0 [rt13,rt3,rt44,rt6,rt1,rt2,rt1,rt1,rt0,rt3,rt13,rt0,rt3,rt1,rt3,rt0,rt6,rt6,rt6,(91977160,2965038),(61100666,4529210),rt2,(216245597,1185650),(141669944,1877923),rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt2,(161402226,1633317),rt516,rt516,rt516,(161402226,1633317),rt516,rt516,rt516,(161402226,1633317),rt516,(123953552,2166250),(142929417,1858951),(142929417,1858951),(141669944,1877923),rt22],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt0,rt2,rt4,rt0,rt4,rt1,rt57,rt1,rt2,rt129,rt1,rt0,rt4,rt1,rt0,rt3,rt0,rt2,rt79,rt70,rt14,rt78,rt30,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt12,rt12,rt12,rt8,rt12,rt12,rt12,rt8,rt12,rt199,rt200,rt232,rt30,rt22],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt0,rt0,rt0,rt4,rt4,rt4,rt57,rt0,rt1,rt129,rt0,rt2,rt2,rt2,rt4,rt3,rt2,rt0,rt79,rt70,rt4,rt78,rt30,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt12,rt12,rt12,rt8,rt12,rt12,rt12,rt8,rt12,rt199,rt200,rt232,rt30,rt22]]
private theorem success : checkAll pk2_29_9_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨31581895892570844,50161779615895160,48175206721695696,60846447290910368,43847861425700040,55992673620141952,57271498604376088,63507667644708376⟩,⟨31581891860979220,44586266004818848,43649754282160928,53646449117749776,40658706355494816,50330109287184792,51020708048434992,57684431671874184⟩,⟨27425038919823100,37460548456439416,38370064332886336,46458137763806808,36733597244885888,44678773068725128,42977162293223480,49712747373884072⟩,⟨20403215569282504,35126707201336268,38370062504903264,44577188626307352,34060809523587112,42831055932872464,42977160465240408,48146330410863648⟩,⟨18835188675431348,34075027384862528,36373744335967560,43016176937893944,32518722024605264,41623923594227712,41579077585884944,46862096176913648⟩,⟨12530636300376922,34055896815079648,34181424564185640,41898532929550128,27204966150982616,38133891402206200,39643313818519768,45654915141104944⟩,⟨9678980185374104,23168997915937876,27995484432417188,39657779126164024,22474128139159784,35999170180674416,34185025421051364,42600574949830864⟩,⟨9678977566479240,19930133231196700,25858404130639272,36857738387325280,21758963520880644,32751896395635012,34185022802156500,40580055777406184⟩,⟨6087381120,13865978907613722,22622518436722644,33472216975014944,14009835555680022,28214474434359144,29954177463260156,37948614569014944⟩,⟨4688954096,12164631150875950,22622517038295620,32140964222196228,14009834157252998,26471572560020572,29954176064833132,36967700642274448⟩,⟨4414509202,12164630876431056,22622516763850728,32140963947751336,14009833882808104,26471572285575680,29954175790388240,36967700367829552⟩,⟨2720005068,10420749164658404,11708158952917732,30776429614995712,14009832188303970,24685097603262208,25717988421216632,35962263331804116⟩,⟨2617177136,10420749061830472,11708158850089800,22128905294743136,13342697348890376,24005842812881712,25050853581803040,35713999045794376⟩]
private theorem credit : claim92 pk2_29_9_8_0 mn introIndices startCap (flat92 65530500194703768) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_9_8_0 lg 65530500194703768 ≤ 107678619855460858 := by decide +kernel
theorem cert : Cert pk2_29_9_8_0 vx1 107678619855460858 := approve _ lg mn tickets _ success 65530500194703768 qs92 credit amount
theorem total : totalFee pk2_29_9_8_0 107678619855460858 ≤ 111084609156631537 := by decide +kernel
end pk2_29_9_8_0_v
namespace pk2_4_0_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,9444125287,5876796066,40429569],
![0,4159064794,0,1437312907],
![0,196331707760,13009303034,0],
![1134809615812,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,108699709],
![0,0,228408456579,0],
vx0,
![32114802618122,889501643111,0,0],
![1211844630829,334749932695,5271271323,0],
![26879981264130,0,0,0],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2458473872530,134545352768,24734594086,470704117]
  | some i => match i.val with
    | 1 => ![720380400233,55813666004,13372966622,223248221]
    | 3 => ![1583343724244,70932431072,17830622178,183921661]
    | 4 => ![1304500022032,58484921298,13372966857,223247297]
    | 5 => vx36
    | 7 => vx36
    | 9 => ![2580960855438,136565477265,29628438560,447607258]
    | 10 => vx36
    | 12 => ![4171880236256,149206878121,32048361608,405075998]
    | 13 => vx36
    | 15 => ![3986402122112,142363891651,28973497104,428098738]
    | 16 => ![4624133675387,175826002858,42208293170,333651338]
    | 17 => ![3491385699317,145626939847,30564633302,832650138]
    | 18 => ![2458473872530,134545352768,24734594086,470704117]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt2,rt2,rt3,rt2,rt1,rt2,rt306,rt3,rt1,rt506,rt1,rt0,rt0,rt0,rt4,rt1,rt2,rt3,(185860454,1402270),(67963694,4059811),rt4,rt1,rt779,rt780] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt167,rt167,rt167,rt2,rt167,rt167,rt167,(179531453,1454705),rt167,rt167,(186938740,1393337),rt781,rt779,rt780],
quote90 11901 70931649322 6388425628 234613394 1081895 176540755 1479482 [rt1,rt2,rt2,rt3,rt0,rt0,rt1,(210992722,1215322),rt4,rt6,rt3,rt2,rt0,rt6,rt2,rt1,rt0,rt3,rt3,(229073441,1113189),(83765410,3269236),rt4,rt4,rt782,rt783] [rt168,rt168,rt168,rt168,rt168,rt168,rt168,rt168,rt2,rt13,rt2,rt169,rt169,rt169,rt3,rt169,rt169,rt169,rt6,rt169,rt169,(190189947,1366401),(193800407,1336489),rt782,rt783],
quote90 11901 58484120499 6867334605 170456489 1529890 132405551 2017476 [rt0,rt0,rt0,rt0,rt4,rt0,rt4,rt306,rt2,rt0,rt0,rt0,rt1,rt0,rt0,rt1,rt2,rt2,rt4,rt1,(78659504,3489146),rt14,(288591760,857905),rt784,rt785] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt598,rt598,rt598,rt170,rt170,rt170,(207785281,1233440),rt170,rt170,rt170,rt1,rt170,rt170,(187136758,1391696),rt781,rt784,rt785],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt2,rt3,rt2,rt0,rt0,rt0,rt0,rt57,rt9,rt3,rt0,rt3,rt2,rt0,rt3,rt0,rt0,rt0,rt0,rt130,rt122,rt4,rt0,rt33,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt6,rt6,rt16,rt16,rt16,rt2,rt16,rt16,rt16,rt13,rt16,rt16,rt120,rt134,rt33,rt26],
quote90 11901 134544546632 3604922226 202924386 1260898 0 0 [rt2,rt2,rt0,rt4,rt0,rt0,rt1,rt57,rt0,rt2,rt0,rt0,rt4,rt1,rt0,rt2,rt3,rt1,rt1,rt130,rt122,rt14,rt4,rt33,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt16,rt0,rt16,rt16,rt16,rt234,rt16,rt16,rt120,rt134,rt33,rt26],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt1,rt0,rt1,rt0,rt3,rt1,rt1,rt1,rt4,rt1,rt0,rt1,rt0,rt1,rt0,rt0,rt14,rt0,rt4,(186067624,1400554),(68039449,4055094),rt4,(292429204,844418),rt786,rt787] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt171,rt171,rt171,rt788,rt171,rt171,rt171,rt788,rt171,rt171,(186957718,1393180),(193283611,1340771),rt786,rt787],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt0,rt0,rt1,rt4,rt1,rt57,rt1,rt2,rt2,rt0,rt0,rt14,rt4,rt0,rt0,rt0,rt1,rt130,rt122,rt1,rt4,rt33,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt16,rt234,rt16,rt16,rt16,rt0,rt16,rt16,rt120,rt134,rt33,rt26],
quote90 11901 149205932713 2549114145 202924386 1260898 0 0 [rt2,rt0,rt0,rt0,rt0,rt3,rt2,(222558004,1149993),rt2,rt2,rt0,rt3,rt2,rt3,rt3,rt0,rt1,rt1,rt9,rt4,(97170762,2799070),rt4,rt1,(194940994,1327039),rt789] [rt336,rt336,rt336,rt336,rt336,rt336,rt336,rt336,rt3,rt6,rt3,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt3,rt13,rt13,(190473886,1364049),(194941092,1327039),(194940994,1327039),rt789],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt14,rt1,rt4,rt2,rt4,rt1,rt57,rt4,rt2,rt0,rt4,rt3,rt4,rt1,rt4,rt2,rt1,rt0,rt0,rt122,rt1,rt1,rt33,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt16,rt0,rt16,rt16,rt16,rt2,rt16,rt16,rt120,rt134,rt33,rt26],
quote90 11901 142362944417 2274558882 202924386 1260898 0 0 [rt0,rt0,rt0,rt0,rt2,rt3,rt0,(201204783,1275145),rt9,rt13,rt2,rt2,rt1,rt44,rt2,rt3,rt2,rt2,rt2,rt1,(93774476,2902769),rt14,rt1,rt33,rt26] [rt172,rt172,rt172,rt172,rt172,rt172,rt172,rt172,rt2,(167549386,1563098),rt0,rt173,rt173,rt173,rt0,rt173,rt173,rt173,rt2,rt173,rt173,(188570532,1379818),(192835021,1344487),rt33,rt26],
quote90 0 175825216210 0 202924386 1260898 0 0 [rt14,rt1,rt4,rt1,rt4,rt4,rt0,(293113089,842014),rt2,rt1,rt2,rt2,rt1,rt0,rt2,rt4,rt1,rt2,rt0,rt4,(105451972,2566738),rt1,rt1,rt790,rt791] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt2,rt0,rt2,rt174,rt174,rt174,rt1,rt174,rt174,rt174,rt2,rt174,rt174,(197621398,1304833),(201899950,1269386),rt790,rt791],
quote90 11901 145626153843 3154175681 202924386 1260898 0 0 [rt9,rt6,rt13,rt6,rt1,rt1,rt2,(212254340,1208196),rt1,rt0,rt6,rt0,rt3,rt0,rt2,rt2,rt13,rt6,rt6,rt0,(84710231,3230691),rt3,rt1,(193006530,1343066),(183207400,1424250)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,(165764245,1583489),(168878087,1547920),(168878087,1547920),rt337,rt337,rt337,rt0,rt337,rt337,rt337,rt2,rt337,rt337,rt120,(159337025,1656908),(193006530,1343066),(183207400,1424250)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt0,rt0,rt4,rt0,rt4,rt2,rt57,rt4,rt1,rt129,rt4,rt0,rt1,rt0,rt14,rt1,rt0,rt0,rt130,rt122,rt14,(287357862,862242),rt33,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt16,rt0,rt16,rt16,rt16,rt2,rt16,rt16,rt120,rt134,rt33,rt26],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt2,rt1,rt0,rt4,(284305601,872970),rt14,rt57,rt0,rt2,rt129,rt0,rt2,rt1,rt1,rt4,rt1,rt1,rt0,rt130,rt122,rt4,rt4,rt33,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt16,rt0,rt16,rt16,rt16,rt3,rt16,rt16,rt120,rt134,rt33,rt26]]
private theorem success : checkAll pk2_4_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨39421781813553776,58001665536878088,56015092642678632,68686333211893304,51687747346682976,63832559541124904,65111384525359032,71347553565691312⟩,⟨39421781711288976,52426155855128608,51489644132470688,61486338968059536,48498596205804584,58169999137494552,58860597898744760,65524321522183944⟩,⟨35264928739355968,45300438275972280,46209954152419176,54298027583339640,44573487064418728,52518662888258152,50817052112756328,57552637193416928⟩,⟨28243105050367140,42966596682420912,46209951985987880,52417078107391960,41900699004671752,50670945413957224,50817049946325032,55986219891948288⟩,⟨26675077908140988,41914916617572176,44213633568677192,50856066170603560,40358611257314904,49463812826937464,49418966818594576,54701985409623296⟩,⟨15925249378625410,41444892780162960,42021312305728992,49738420671093464,36412630712001344,46112515074968056,47483201560063128,53494802882648320⟩,⟨15925248643924698,33390185699122528,34565293591855832,47368840538984040,30496865176976576,43839057815340184,42024913055717112,50440462584496632⟩,⟨14050865954856672,29196967338956144,34565288557296384,44294790433202664,29598848739881848,40635682520287840,42024908021157664,48419940996407368⟩,⟨11305623472,14913737152198734,30462403530647992,41275225308192912,17556484711150654,32808876616172444,37794062557185504,45788499662940304⟩,⟨6354193096,13083827188918634,30462398579217632,39948493758290768,17556479759720278,30937412535291544,37794057605755128,44807582183196456⟩,⟨6167701550,13083827002427088,30462398392726088,39948493571799224,17556479573228732,30937412348800000,37794057419263584,44807581996704912⟩,⟨4125595424,11208172323174994,15382862350571258,38588596766259536,17556477531122606,29019164699007080,32939335756098444,43802144613077472⟩,⟨4023152272,11208172220731842,15382862248128106,26591030445707676,16720454885559110,28171022102476684,32103313110534948,43553880327452512⟩]
private theorem credit : claim92 pk2_4_0_0_0 mn introIndices startCap (flat92 73370414778907136) qs92 = true := by decide +kernel
private theorem amount : price pk2_4_0_0_0 lg 73370414778907136 ≤ 140652970089963106 := by decide +kernel
theorem cert : Cert pk2_4_0_0_0 vx1 140652970089963106 := approve _ lg mn tickets _ success 73370414778907136 qs92 credit amount
theorem total : totalFee pk2_4_0_0_0 140652970089963106 ≤ 144276500525257601 := by decide +kernel
end pk2_4_0_0_0_v
namespace pk2_4_4_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,232782124132,15346171645,1594994775],
vx0,
vx0,
![1449242105464,0,0,0],
![0,0,9497533701,0],
![0,841601274981,0,0],
vx0,
vx0,
vx0,
vx0,
![0,0,221678484506,0],
vx0,
vx0,
![30451844691016,0,0,75977036],
![1944654464876,359803074533,0,0],
![26295721294387,0,0,0],
vx45] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx17
  | some i => match i.val with
    | 1 => ![720380444958,55813535393,13372966602,223247727]
    | 3 => ![1583343858972,71955421729,17830622178,168782427]
    | 4 => ![1304500048972,66724390564,13372966947,223247253]
    | 5 => vx17
    | 7 => vx17
    | 9 => ![2137137239806,124746946985,24963414776,487127992]
    | 10 => vx17
    | 12 => ![3789975809806,138576047596,30354486676,440600712]
    | 13 => vx17
    | 15 => ![3633152547688,130490649551,26862118496,467804892]
    | 16 => ![4054657706806,171223725158,42208289520,355145452]
    | 17 => ![3138962447806,139062562730,30564629702,605177752]
    | 18 => vx17
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt3,rt2,rt1,rt4,rt0,rt188,rt4,rt0,rt3,rt1,rt0,rt14,rt0,rt2,rt0,rt1,rt1,rt792,rt793,rt1,rt0,rt338,rt339] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt71,rt71,rt71,rt0,rt71,rt71,rt71,rt794,rt71,rt71,rt795,rt340,rt338,rt339],
quote90 11901 71954476405 6349073152 234613394 1081895 176540755 1479482 [rt2,rt1,rt0,rt0,rt0,rt0,rt0,(196704974,1312425),rt2,rt2,(198761837,1295384),rt3,rt2,rt6,rt9,rt0,rt0,rt1,rt9,rt796,rt797,rt4,rt1,rt341,rt342] [rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt6,rt3,rt2,rt73,rt73,rt73,rt9,rt73,rt73,rt73,rt0,rt73,rt73,(181152644,1441274),rt798,rt341,rt342],
quote90 11901 66723498585 6550330950 175960032 1484294 132405551 2017476 [rt3,rt3,rt0,rt2,rt4,rt1,rt4,rt188,rt0,rt0,rt0,rt0,rt3,rt0,rt0,rt0,rt0,rt0,rt0,rt799,rt800,rt1,rt801,rt343,rt344] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt235,rt235,rt235,rt74,rt74,rt74,rt696,rt74,rt74,rt74,rt1,rt74,rt74,rt802,rt340,rt343,rt344],
quote90 11901 123366550277 4211176221 211850218 1210478 0 0 [rt0,rt2,rt0,rt0,rt2,rt1,rt2,rt40,rt6,rt3,rt42,rt6,rt4,rt2,rt1,rt1,rt3,rt3,rt0,rt86,rt81,rt4,rt1,rt37,rt35] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt11,rt11,rt11,rt3,rt11,rt11,rt11,rt3,rt11,rt11,rt65,rt82,rt37,rt35],
quote90 11901 123366550277 4061973469 211850218 1210478 0 0 [rt0,rt0,rt0,rt4,rt2,rt4,rt0,rt40,rt0,rt0,rt3,rt0,rt4,rt2,rt2,rt0,rt1,rt1,rt2,rt86,rt81,rt14,rt599,rt37,rt35] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt2,rt11,rt11,rt65,rt82,rt37,rt35],
quote90 11901 124746126335 4120632867 229022078 1113479 0 0 [rt2,rt0,rt1,rt4,rt2,rt4,rt3,(173356984,1505859),rt1,rt1,(150821244,1754184),rt1,rt0,rt1,rt1,rt0,rt4,rt0,rt4,(179588339,1454234),(65670166,4202610),rt4,(281332145,883421),(185402635,1406063),(178361718,1464396)] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,(125536715,2135844),(125536715,2135844),(125536715,2135844),rt345,rt345,rt345,(210666068,1217167),rt345,rt345,rt345,(210666068,1217167),rt345,rt345,(176702029,1478146),(185948912,1401537),(185402635,1406063),(178361718,1464396)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt0,rt0,rt1,rt0,rt1,rt0,rt40,rt4,rt1,rt42,rt0,rt2,rt1,rt4,rt1,rt0,rt1,rt3,rt86,rt81,rt4,rt1,rt37,rt35] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt61,rt11,rt11,rt11,rt61,rt11,rt11,rt65,rt82,rt37,rt35],
quote90 11901 138575254473 3015316639 202924386 1260898 0 0 [rt1,rt4,rt1,rt2,rt2,rt2,rt3,(210794984,1216439),rt3,rt6,rt0,rt9,rt6,rt6,rt3,rt2,rt1,rt3,rt2,rt1,(95935282,2834895),rt4,rt1,(189641328,1370946),(181727988,1436507)] [rt346,rt346,rt346,rt346,rt346,rt346,rt346,rt346,rt2,rt3,rt0,rt347,rt347,rt347,rt13,rt347,rt347,rt347,rt3,rt347,rt347,(180548554,1446278),(189641427,1370945),(189641328,1370946),(181727988,1436507)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt4,rt0,rt4,rt1,rt4,rt4,rt40,rt4,rt0,rt42,rt4,rt2,rt14,rt0,rt0,rt3,rt2,rt0,rt86,rt81,rt4,rt1,rt37,rt35] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt61,rt11,rt11,rt11,rt61,rt11,rt11,rt65,rt82,rt37,rt35],
quote90 11901 130489723739 2841663540 202924386 1260898 0 0 [rt1,rt0,rt0,rt2,rt2,rt0,rt0,rt803,rt6,rt9,rt2,rt2,rt2,rt6,rt0,rt3,rt2,rt0,rt0,rt0,rt804,rt1,rt4,rt805,rt806] [rt75,rt75,rt75,rt75,rt75,rt75,rt75,rt75,rt0,rt1,rt2,rt76,rt76,rt76,rt1,rt76,rt76,rt76,rt2,rt76,rt76,rt807,rt808,rt805,rt806],
quote90 0 171222939503 0 202924386 1260898 0 0 [rt4,rt1,rt4,rt2,rt4,rt4,rt0,rt4,rt4,rt0,rt0,rt14,rt0,rt1,rt0,rt0,rt4,rt0,rt4,rt4,rt809,rt1,rt1,rt348,rt349] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt0,rt1,rt0,rt77,rt77,rt77,rt1,rt77,rt77,rt77,rt4,rt77,rt77,rt810,rt811,rt348,rt349],
quote90 11901 139061779088 3422479721 250671290 991188 0 0 [rt3,rt3,rt6,rt13,rt3,rt2,rt3,(212254315,1208196),rt1,rt3,rt9,rt1,rt6,rt0,rt3,rt2,rt6,rt3,rt6,rt2,(84014584,3259071),rt14,rt4,(188385057,1381354),rt35] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt0,(184384541,1414498),rt2,rt350,rt350,rt350,rt3,rt350,rt350,rt350,rt0,rt350,rt350,rt65,(167907914,1559002),(188385057,1381354),rt35],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt1,rt0,rt4,rt2,rt1,rt0,rt40,rt4,rt1,rt42,rt1,rt3,rt4,rt1,rt3,rt0,rt2,rt3,rt86,rt81,rt1,rt1,rt37,rt35] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt61,rt11,rt11,rt11,rt61,rt11,rt11,rt65,rt82,rt37,rt35],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt0,rt1,rt2,rt4,rt4,rt4,rt40,rt4,rt0,rt42,rt0,rt3,rt4,rt0,rt1,rt0,rt0,rt0,rt86,rt81,rt14,rt4,rt37,rt35] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt61,rt11,rt11,rt11,rt61,rt11,rt11,rt65,rt82,rt37,rt35]]
private theorem success : checkAll pk2_4_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33350579015698128,51930462739022440,49943889844822984,62615130414037656,45616544548827328,57761356743269256,59040181727503384,65276350767835664⟩,⟨33350578253266128,46354952397105760,45418440674447840,55415135510036688,42427392747781848,52098795679471704,52789394440721920,59453118064161112⟩,⟨31768496432230120,41045843036101944,40138750634855264,48226824065775736,38502283546854872,46447459370694072,44745848595192440,51481433675853024⟩,⟨26172711503235700,38888318192323696,40138748257093720,46345874378497800,37649353460671800,44599741685062944,44745846217430896,49915016163054128⟩,⟨24696684971080976,37980058273238536,38586964097117920,45022233966833544,36093569745793424,43665909884052832,43526547725622752,48661148250458736⟩,⟨18960890271741904,37400121395376128,34428260724334088,44141961412148656,32522582879102076,41328115773060792,41860662542622568,47537411906605328⟩,⟨16810755724064000,28995222598466616,30009008494565312,42215717878328352,27064884004381960,39497832500550008,37031782662465440,44928592970424864⟩,⟨12730339298982666,26069812392072140,30009006418854912,39284967395793728,26220892368930940,36512763536482248,37031780586755040,43032620121474792⟩,⟨10283845152,14233357361399624,26553272455899912,36641935856068856,19231667903144120,28313395950935504,33270308183380876,40750434340605952⟩,⟨5823466640,12486929946719950,26553267995521400,35404058585853668,19231663442765608,27199069030705288,33270303723002364,39832622989770376⟩,⟨5566121050,12486929689374360,26553267738175808,35404058328508080,19231663185420016,27199068773359696,33270303465656776,39832622732424784⟩,⟨4474777856,10696845069872476,13339911183877934,34135237607082288,15122433164379486,26056887160668508,28462339873479568,38891869578363096⟩,⟨4372244792,10696844967339412,13339911081344870,24036751676439488,14402317409960630,25325456482383248,27742224119060708,38665363191483328⟩]
private theorem credit : claim92 pk2_4_4_0_0 mn introIndices startCap (flat92 67299184786626112) qs92 = true := by decide +kernel
private theorem amount : price pk2_4_4_0_0 lg 67299184786626112 ≤ 129323389487340654 := by decide +kernel
theorem cert : Cert pk2_4_4_0_0 vx1 129323389487340654 := approve _ lg mn tickets _ success 67299184786626112 qs92 credit amount
theorem total : totalFee pk2_4_4_0_0 129323389487340654 ≤ 132946919922635149 := by decide +kernel
end pk2_4_4_0_0_v
namespace pk2_5_0_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,11816744769,5876796066,200377241],
![0,3245346536,604677554,1277365236],
![0,194872806536,0,0],
![1134809615812,0,5852549938,0],
vx0,
![0,0,3948964861,0],
vx0,
vx0,
vx0,
vx0,
![0,0,0,108699709],
![0,0,46238555763,0],
![0,889501643111,184773011499,0],
![32114802618122,0,0,0],
![28091825894959,22743022474,5271271323,0],
![0,312006910221,0,0],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2458473872530,134545352768,24734594084,470704116]
  | some i => match i.val with
    | 1 => ![720380400233,55813666004,13372966622,223248220]
    | 3 => ![1583343713036,69078160550,17830622140,183921660]
    | 4 => ![1304500022032,58484905128,13372966855,223247297]
    | 5 => vx37
    | 7 => vx37
    | 9 => ![2580960855438,136565478178,29628438499,447607257]
    | 10 => ![2458473872530,134545352768,24734594084,470704116]
    | 12 => ![4171880239157,151683037772,33074663044,396745237]
    | 13 => vx37
    | 15 => ![3986402122112,142363891651,28973497094,428098737]
    | 16 => ![4624133675387,175826002858,42208293170,333651337]
    | 17 => ![3498552003257,144991111177,30254514094,419259897]
    | 18 => vx37
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt1,rt0,rt0,rt4,rt4,rt306,rt2,rt0,rt506,rt2,rt2,rt3,rt1,rt1,rt2,rt0,rt0,(185860454,1402270),(67963694,4059811),rt4,rt1,rt779,rt780] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt167,rt167,rt167,rt0,rt167,rt167,rt167,(179531453,1454705),rt167,rt167,(186938740,1393337),rt781,rt779,rt780],
quote90 11901 69077374201 6459767419 170456489 1529890 170456489 1529890 [rt0,rt0,rt1,rt0,rt2,rt0,rt3,rt1,rt0,rt2,rt2,rt3,rt1,rt6,rt6,rt1,rt4,rt2,rt9,rt1,(83765410,3269236),rt1,rt4,rt782,rt783] [rt168,rt168,rt168,rt168,rt168,rt168,rt168,rt168,rt6,rt3,rt6,rt169,rt169,rt169,rt6,rt169,rt169,rt169,rt6,rt169,rt169,(190189947,1366401),(193800407,1336489),rt782,rt783],
quote90 11901 58484120499 6867334605 175960032 1484294 132405551 2017476 [rt0,rt2,rt0,rt2,rt4,rt1,rt0,rt306,rt0,rt3,rt2,rt0,rt2,rt1,rt2,rt0,rt1,rt2,rt14,(215110310,1192063),(78659504,3489146),rt14,(288591760,857905),rt784,rt785] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt598,rt598,rt598,rt170,rt170,rt170,rt1,rt170,rt170,rt170,rt1,rt170,rt170,(187136758,1391696),rt781,rt784,rt785],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt0,rt0,rt2,rt3,rt2,rt2,rt3,rt57,rt9,rt6,rt0,rt2,rt3,rt3,rt0,rt0,rt0,rt0,rt2,rt130,rt122,rt14,rt1,rt33,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt6,rt8,rt13,rt16,rt16,rt16,rt13,rt16,rt16,rt16,rt0,rt16,rt16,rt120,rt134,rt33,rt26],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt0,rt0,rt2,rt1,rt1,rt1,rt0,rt57,rt1,rt1,rt0,rt0,rt1,rt0,rt0,rt0,rt0,rt1,rt3,rt130,rt122,rt14,(287357862,862242),rt33,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt16,rt0,rt16,rt16,rt16,rt234,rt16,rt16,rt120,rt134,rt33,rt26],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt2,rt3,rt1,rt0,rt2,rt1,rt0,rt1,rt1,rt1,rt2,rt2,rt0,rt4,rt0,rt3,rt4,rt1,rt1,(186067624,1400554),(68039449,4055094),rt0,(292429204,844418),rt786,rt787] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt171,rt171,rt171,rt788,rt171,rt171,rt171,rt788,rt171,rt171,(186957718,1393180),(193283611,1340771),rt786,rt787],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt2,rt2,rt0,rt1,rt0,rt0,rt57,rt14,rt0,rt129,rt0,rt3,rt4,rt1,rt0,rt2,rt0,rt2,rt130,rt122,rt14,rt4,rt33,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt16,rt0,rt16,rt16,rt16,rt234,rt16,rt16,rt120,rt134,rt33,rt26],
quote90 11901 151682083874 2440523910 303437204 805727 0 0 [rt2,rt3,rt1,rt1,rt1,rt1,rt2,(229685100,1109733),rt2,rt2,rt2,rt9,rt13,rt6,rt13,rt2,rt2,rt0,rt9,rt1,(97170762,2799070),rt14,(296000421,831866),(195032354,1326282),rt789] [rt351,rt351,rt351,rt351,rt351,rt351,rt351,rt351,rt13,rt9,rt3,rt13,rt13,rt13,rt3,rt13,rt13,rt13,rt3,rt13,rt13,(191162619,1358343),(195644039,1321215),(195032354,1326282),rt789],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt2,rt4,rt0,rt4,rt4,rt57,rt4,rt0,rt0,rt4,rt2,rt4,rt0,rt4,rt1,rt4,rt1,rt130,rt122,rt4,rt1,rt33,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt16,rt234,rt16,rt16,rt16,rt234,rt16,rt16,rt120,rt134,rt33,rt26],
quote90 11901 142362944417 2274558882 202924386 1260898 0 0 [rt0,rt0,rt0,rt0,rt1,rt1,rt0,(201204783,1275145),rt3,rt2,rt2,rt2,rt1,rt3,rt2,rt3,rt1,rt0,rt0,rt4,(93774476,2902769),rt1,(291750508,846803),(192834922,1344488),rt26] [rt172,rt172,rt172,rt172,rt172,rt172,rt172,rt172,(163989596,1603761),rt0,rt0,rt173,rt173,rt173,rt0,rt173,rt173,rt173,rt0,rt173,rt173,(188570532,1379818),(192835021,1344487),(192834922,1344488),rt26],
quote90 0 175825216210 0 202924386 1260898 0 0 [rt4,rt0,rt1,rt0,rt4,rt14,rt0,rt4,rt2,rt1,rt1,rt3,rt0,rt1,rt2,rt4,rt2,rt0,rt2,rt4,(105451972,2566738),rt14,rt1,rt790,rt791] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt2,rt0,rt0,rt174,rt174,rt174,rt0,rt174,rt174,rt174,rt0,rt174,rt174,(197621398,1304833),(201899950,1269386),rt790,rt791],
quote90 11901 144990139778 3180171324 250671290 991188 0 0 [rt9,rt6,rt3,rt6,rt2,rt0,rt3,(210100732,1220361),rt2,rt0,rt6,rt2,rt0,rt0,rt3,rt1,rt6,rt3,rt3,rt2,(84841453,3225337),rt0,(293077987,842137),(193027864,1342889),rt26] [rt352,rt352,rt352,rt352,rt352,rt352,rt352,rt352,(169224720,1543960),(169224720,1543960),(169224720,1543960),rt353,rt353,rt353,rt0,rt353,rt353,rt353,rt2,rt353,rt353,(189301278,1373764),(189301278,1373764),(193027864,1342889),rt26],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt0,rt1,rt1,rt1,rt4,rt0,rt57,rt1,rt0,rt0,rt1,rt1,rt4,rt1,rt1,rt1,rt2,rt1,rt130,rt122,rt1,rt4,rt33,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt16,rt0,rt16,rt16,rt16,rt0,rt16,rt16,rt120,rt134,rt33,rt26],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt2,rt2,rt0,rt1,rt1,rt4,rt57,rt1,rt2,rt129,rt1,rt2,rt0,rt1,rt4,rt0,rt0,rt1,rt130,rt122,rt4,rt1,rt33,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt16,rt0,rt16,rt16,rt16,rt2,rt16,rt16,rt120,rt134,rt33,rt26]]
private theorem success : checkAll pk2_5_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨34587893403748072,53167777127072400,51181204232872936,63852444802087608,46853858936877280,58998671131319192,60277496115553336,66513665155885616⟩,⟨34587893303748072,47592267447587712,46655755724929784,56652450560518640,43664707798263680,53336110729953656,54026709491203864,60690433114643048⟩,⟨30431040332046244,40466549868662544,41376065745109448,49464139176029928,39739598657108992,47684774480948160,45983163705446592,52718748786107200⟩,⟨23409216645327764,38132708277381536,41376063580948504,47583189702352592,37066810599632368,45837057008917640,45983161541285648,51152331486908912⟩,⟨21841189505269320,37081028214700512,39379745165805520,46022177767731904,35524722854443244,44629924424065624,44585078415722896,49868097006751616⟩,⟨11089805016881604,36611004371735880,37187423897302392,44904532262666880,31579221058441472,41278626666541560,42649313151636488,48660914474221688⟩,⟨11089804277087580,28557350724636700,29730960620245284,42534952125464000,25662976763456628,39005169401820240,37191024642197160,45606574170976688⟩,⟨10441163791133842,24363498126983600,29425343906299108,39460787544267848,24764952586339456,35801786366745480,37191011867615296,43586044842865000⟩,⟨587567632422416,14073471545278662,25628507377762064,36441329155307008,19324964040115704,28668419922699792,32960166404299580,40954603510054400⟩,⟨587562684791000,12418754461100468,25628502430130648,35114597609203820,19324959092484288,27521978670456832,32960161456668164,39973686034109504⟩,⟨587562498299452,12418754274608920,25628502243639100,35114597422712272,19324958905992740,27521978483965284,32960161270176616,39973685847617952⟩,⟨3469409224,10722664112826604,13117118374732750,33754692437456844,15369691436194306,26346871049916584,28486806341517836,38968240284274776⟩,⟨3367013096,10722664010430476,13117118272336622,23839778915754004,14637801430617934,25602861093373312,27754916335941464,38719975998696840⟩]
private theorem credit : claim92 pk2_5_0_0_0 mn introIndices startCap (flat92 68536526363813048) qs92 = true := by decide +kernel
private theorem amount : price pk2_5_0_0_0 lg 68536526363813048 ≤ 135819081675305778 := by decide +kernel
theorem cert : Cert pk2_5_0_0_0 vx1 135819081675305778 := approve _ lg mn tickets _ success 68536526363813048 qs92 credit amount
theorem total : totalFee pk2_5_0_0_0 135819081675305778 ≤ 139263137661774173 := by decide +kernel
end pk2_5_0_0_0_v
namespace pk2_5_4_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,37249427303,14132305766,53146477],
vx0,
vx0,
![1449242105464,1037133971810,0,1541848299],
![0,0,10711399580,0],
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,35352590035,0],
vx0,
![0,0,186325894472,0],
![30451844691016,0,0,75977036],
![28240375759262,359803074533,0,0],
vx0,
vx45] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx18
  | some i => match i.val with
    | 1 => ![720380444958,55813535393,13372966946,223247726]
    | 3 => ![1583343858973,70020479318,17830622208,279462392]
    | 4 => ![1304500048973,66724390564,13372966602,223247253]
    | 5 => vx18
    | 7 => vx18
    | 9 => ![2166127352807,123367354485,24925269355,506271906]
    | 10 => vx18
    | 12 => ![3600142443807,140981076192,31298746055,432510851]
    | 13 => vx18
    | 15 => ![3633152547688,130490649551,26862118495,467804891]
    | 16 => ![4054657706807,171223725158,42208289520,355145451]
    | 17 => ![3171080647598,135896293725,29196981392,449617671]
    | 18 => vx18
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt2,rt0,rt0,rt4,rt4,rt188,rt4,rt2,rt299,rt4,rt2,rt4,rt0,rt2,rt2,rt2,rt2,rt792,rt793,rt4,rt801,rt338,rt339] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt71,rt71,rt71,rt2,rt71,rt71,rt71,rt794,rt71,rt71,rt795,rt340,rt338,rt339],
quote90 11901 70019652745 6423513986 234613394 1081895 173548303 1504274 [rt2,rt1,rt2,rt2,rt0,rt3,rt2,(196704975,1312425),rt2,rt3,rt2,rt6,rt0,rt2,rt3,rt3,rt0,rt3,rt13,rt796,rt797,rt14,rt4,rt341,rt342] [rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt13,rt13,rt6,rt73,rt73,rt73,rt9,rt73,rt73,rt73,rt9,rt73,rt73,(180614479,1445732),rt798,rt341,rt342],
quote90 11901 66723498585 6550330950 175960032 1484294 132405551 2017476 [rt0,rt2,rt1,rt0,rt4,rt4,rt1,rt188,rt2,rt0,rt0,rt0,rt2,rt0,rt2,rt2,rt1,rt1,rt14,rt799,rt800,rt4,rt4,rt343,rt344] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt235,rt235,rt235,rt74,rt74,rt74,rt696,rt74,rt74,rt74,rt696,rt74,rt74,rt802,rt340,rt343,rt344],
quote90 11901 123366550277 4211176221 211850218 1210478 0 0 [rt0,rt0,rt1,rt1,rt2,rt2,rt0,rt40,rt6,rt6,rt42,rt9,rt3,rt6,rt2,rt1,rt0,rt3,rt2,rt86,rt81,rt4,rt1,rt37,rt35] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt6,rt11,rt11,rt11,rt2,rt11,rt11,rt65,rt82,rt37,rt35],
quote90 11901 123366550277 4061973469 211850218 1210478 0 0 [rt0,rt0,rt0,rt4,rt2,rt1,rt1,rt40,rt0,rt1,rt42,rt0,rt1,rt0,rt1,rt0,rt4,(240403600,1049187),rt1,rt86,rt81,(439110464,510507),rt599,rt37,rt35] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt2,rt11,rt11,rt11,rt61,rt11,rt11,rt65,rt82,rt37,rt35],
quote90 11901 123366550277 4175814796 228672124 1115456 0 0 [rt0,rt3,rt3,rt0,rt1,rt4,rt3,(173092089,1508054),rt0,rt0,rt2,rt0,rt3,rt2,rt0,rt3,rt4,rt0,rt4,(181040025,1442207),(66201005,4169559),rt4,rt1,rt600,rt601] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt310,rt310,rt310,rt107,rt107,rt107,rt1,rt107,rt107,rt107,rt1,rt107,rt107,rt65,(185922785,1401754),rt600,rt601],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt1,rt2,rt2,rt1,rt1,rt0,rt40,rt4,rt2,rt42,rt0,rt0,rt1,rt1,rt0,rt0,rt1,rt3,rt86,rt81,rt4,rt4,rt37,rt35] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt61,rt11,rt11,rt11,rt61,rt11,rt11,rt65,rt82,rt37,rt35],
quote90 11901 140980131062 2909852111 250671290 991188 0 0 [rt2,rt0,rt0,rt0,rt0,rt0,rt2,(217352344,1179398),rt3,rt9,rt0,rt2,rt3,rt3,rt2,rt0,rt1,rt2,rt3,rt4,(92459247,2948336),rt4,(287897256,860346),rt37,(181341362,1439710)] [rt354,rt354,rt354,rt354,rt354,rt354,rt354,rt354,rt3,rt6,rt2,rt355,rt355,rt355,rt2,rt355,rt355,rt355,rt3,rt355,rt355,(181217462,1440737),(190288180,1365587),rt37,(181341362,1439710)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt1,rt2,rt4,rt0,rt4,rt4,rt40,rt1,rt2,rt42,rt4,rt2,rt4,rt0,rt1,rt0,rt0,rt1,rt86,rt81,rt4,rt4,rt37,rt35] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt61,rt11,rt11,rt11,rt61,rt11,rt11,rt65,rt82,rt37,rt35],
quote90 11901 130489723739 2841663540 202924386 1260898 0 0 [rt1,rt1,rt1,rt1,rt3,rt1,rt0,rt803,rt3,rt6,rt1,rt0,rt1,rt3,rt2,rt2,rt0,rt0,rt1,rt2,rt804,rt4,rt1,rt37,rt806] [rt75,rt75,rt75,rt75,rt75,rt75,rt75,rt75,rt0,(197088493,1309248),(197088493,1309248),rt76,rt76,rt76,rt2,rt76,rt76,rt76,rt2,rt76,rt76,rt807,rt808,rt37,rt806],
quote90 0 171222939503 0 202924386 1260898 0 0 [rt4,rt0,rt4,rt0,rt4,rt1,rt3,rt1,rt4,rt2,rt3,rt4,rt1,rt4,rt0,rt3,rt2,rt2,rt3,rt4,rt809,rt4,rt4,rt348,rt349] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt2,rt1,rt0,rt77,rt77,rt77,rt1,rt77,rt77,rt77,rt4,rt77,rt77,rt810,rt811,rt348,rt349],
quote90 11901 135895399432 3551898361 250671290 991188 0 0 [rt3,rt9,rt2,rt6,rt1,rt1,rt2,(202756757,1262287),rt1,rt0,rt6,rt0,rt2,rt0,rt2,rt0,rt6,rt3,rt2,rt1,(84602699,3235078),rt4,rt4,(188480673,1380562),rt35] [rt356,rt356,rt356,rt356,rt356,rt356,rt356,rt356,rt0,(186271178,1398867),rt0,rt357,rt357,rt357,rt0,rt357,rt357,rt357,rt0,rt357,rt357,(179803161,1452454),(188848615,1377514),(188480673,1380562),rt35],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt3,rt0,rt4,rt1,rt1,rt0,rt40,rt4,rt0,rt42,rt4,rt1,rt4,rt4,rt2,rt1,rt0,rt0,rt86,rt81,rt4,rt4,rt37,rt35] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt61,rt11,rt11,rt11,rt61,rt11,rt11,rt65,rt82,rt37,rt35],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt0,rt0,rt2,rt14,rt4,rt1,rt40,rt1,rt0,rt42,rt4,rt0,rt0,rt0,rt1,rt0,rt1,rt2,rt86,rt81,rt4,rt4,rt37,rt35] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt2,rt11,rt11,rt11,rt61,rt11,rt11,rt65,rt82,rt37,rt35]]
private theorem success : checkAll pk2_5_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28806578397083760,47386462120408080,45399889226208616,58071129795423288,41072543930212960,53217356124654872,54496181108889016,60732350149221296⟩,⟨28806571440958072,41810945584797704,40874433862139784,50871128697728632,37883385935473680,47554788867163648,48245387628413856,54909111251853040⟩,⟨27224489659796648,36501836263668472,35594743862421808,43682817293342272,33958276774421360,41903452598260608,40201841822758944,46937426903419568⟩,⟨21628704997178116,34344311686266100,35594741751036136,41801867872440216,33105346954614180,40055735179005344,40201839711373272,45371009656996544⟩,⟨20152678722360628,33436052024518184,34042957848397580,40478227718113192,31549563497073044,39121903635332472,38982541476902376,44117142001738384⟩,⟨12266753161754966,32787695146779988,31924002988402248,39597955320811480,27071118366268432,36805162037803264,37316656451285376,42993405815268144⟩,⟨12266750000745334,23464479853834788,26307642734064824,37652163538649992,22520878281063276,34953826777231344,32487776939146784,40384587247106192⟩,⟨8568069571563736,20775968582645476,25369554254858984,34928408752299696,21676876692250372,31968747859801700,32487764910074508,38488604444794240⟩,⟨14236899224,13538523387940028,22009256830182468,32097920230351384,13080907377463256,26935587829685184,28726292557663416,36206418714888488⟩,⟨9778077140,11877352162119072,22009252371360368,30860042961692620,13080902918641172,25235622579179428,28726288098841332,35288607365609340⟩,⟨9520730808,11877351904772740,22009252114014036,30860042704346288,13080902661294840,25235622321833096,28726287841495000,35288607108263008⟩,⟨3383028220,10174649830896310,11262404231095290,29591216936561112,13080896523592252,23493156372654744,24343297371659320,34347848907841928⟩,⟨3280503900,10174649728371990,11262404128570970,21437050576439060,12457996747707738,22858941672903832,23720397595774808,34121342520970904⟩]
private theorem credit : claim92 pk2_5_4_0_0 mn introIndices startCap (flat92 62755184464580600) qs92 = true := by decide +kernel
private theorem amount : price pk2_5_4_0_0 lg 62755184464580600 ≤ 124779389165607004 := by decide +kernel
theorem cert : Cert pk2_5_4_0_0 vx1 124779389165607004 := approve _ lg mn tickets _ success 62755184464580600 qs92 credit amount
theorem total : totalFee pk2_5_4_0_0 124779389165607004 ≤ 128223445152075399 := by decide +kernel
end pk2_5_4_0_0_v
namespace pk2_5_5_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,15959357177,7136799921,90849267],
![0,0,0,7297096],
![0,0,17706905424,0],
![1449242105464,216822766956,0,1496848413],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,24796715523,0],
vx0,
vx0,
![30451844691016,841601274981,196881768984,75977036],
![28240375759262,34530283242,0,0],
![0,201178485941,0,0],
![25297004233451,124094305351,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx19
  | some i => match i.val with
    | 1 => ![720380444958,55813535393,13372966602,223247726]
    | 3 => ![1583343858973,71955421728,17830622308,178739722]
    | 4 => ![1304500048973,66724390563,13372966947,223247253]
    | 5 => vx19
    | 7 => vx19
    | 9 => ![2166127352807,123367468074,24925269356,506271906]
    | 10 => vx19
    | 12 => ![3857447612702,137787971210,30014095371,443252167]
    | 13 => vx19
    | 15 => ![3633152547688,130490649550,26862118496,467804891]
    | 16 => ![4054657706807,171223725158,42208289520,355145451]
    | 17 => ![3282733907144,125563920681,24369493798,491769331]
    | 18 => vx19
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt0,rt0,rt0,rt4,rt1,rt188,rt14,rt0,rt299,rt4,rt0,rt4,rt1,rt1,rt2,rt0,rt1,rt792,rt793,rt1,rt4,rt338,rt339] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt71,rt71,rt71,rt0,rt71,rt71,rt71,rt794,rt71,rt71,rt795,rt340,rt338,rt339],
quote90 11901 71954476405 6349073152 234613394 1081895 176540755 1479482 [rt2,rt1,rt0,rt2,rt0,rt0,rt1,(196704975,1312425),rt0,rt2,rt0,rt6,rt3,rt9,rt2,rt0,rt1,rt4,rt2,rt796,rt797,rt1,rt4,rt341,rt342] [rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt3,rt3,rt9,rt73,rt73,rt73,rt3,rt73,rt73,rt73,rt3,rt73,rt73,(181152644,1441274),rt798,rt341,rt342],
quote90 11901 66723498585 6550330950 175960032 1484294 132405551 2017476 [rt4,rt0,rt3,rt2,rt4,rt4,rt4,rt188,rt0,rt1,(179083381,1458417),rt0,rt1,rt1,rt0,rt0,rt0,rt2,rt4,rt799,rt800,rt4,rt801,rt343,rt344] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt235,rt235,rt235,rt74,rt74,rt74,rt696,rt74,rt74,rt74,rt1,rt74,rt74,rt802,rt340,rt343,rt344],
quote90 11901 123366550277 4211176221 202924386 1260898 0 0 [rt3,rt6,rt1,rt2,rt0,rt0,rt1,rt40,rt6,rt13,rt42,rt2,rt2,rt3,rt2,rt0,rt0,rt0,rt0,rt86,rt81,rt4,rt4,rt37,rt35] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt5,rt5,rt11,rt11,rt11,rt13,rt11,rt11,rt11,rt9,rt11,rt11,rt65,rt82,rt37,rt35],
quote90 11901 123366550277 4061973469 211850218 1210478 0 0 [rt3,rt0,rt0,rt4,rt0,rt1,rt0,rt40,rt0,rt2,rt42,rt1,rt4,rt0,rt0,rt2,rt1,rt1,rt3,rt86,rt81,rt14,rt4,rt37,rt35] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt61,rt11,rt11,rt11,rt0,rt11,rt11,rt65,rt82,rt37,rt35],
quote90 11901 123366550277 4175814796 228672124 1115456 0 0 [rt1,rt0,rt1,rt3,rt0,rt4,rt0,(173092089,1508054),rt2,rt2,(152867128,1730814),rt0,rt0,rt0,rt1,rt2,rt4,rt0,rt1,(181040025,1442207),(66201005,4169559),rt4,rt1,rt600,rt601] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt310,rt310,rt310,rt107,rt107,rt107,rt812,rt107,rt107,rt107,rt812,rt107,rt107,rt65,(185922785,1401754),rt600,rt601],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt3,rt0,rt0,rt3,rt0,rt4,rt1,rt40,rt14,rt1,rt42,rt1,rt1,rt4,rt4,rt2,rt2,rt1,rt1,rt86,rt81,rt1,rt4,rt37,rt35] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt61,rt11,rt11,rt11,rt61,rt11,rt11,rt65,rt82,rt37,rt35],
quote90 11901 137787181497 3049877142 275358602 904417 0 0 [rt2,rt0,rt0,rt1,rt0,rt1,rt2,(208431159,1229792),rt0,rt0,rt2,rt3,rt13,rt13,rt13,rt2,rt0,rt1,rt6,(218231495,1174432),(97170762,2799070),rt1,(286566012,865026),(189408183,1372878),(181865405,1435369)] [rt358,rt358,rt358,rt358,rt358,rt358,rt358,rt358,rt6,rt9,rt6,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt9,rt13,rt13,(180329354,1448094),(189408282,1372877),(189408183,1372878),(181865405,1435369)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt4,rt3,rt4,rt2,rt4,rt4,rt40,rt4,rt1,rt42,rt4,rt0,rt4,rt2,rt1,rt1,rt2,rt2,rt86,rt81,rt4,rt4,rt37,rt35] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt61,rt11,rt11,rt11,rt61,rt11,rt11,rt65,rt82,rt37,rt35],
quote90 11901 130489723739 2841663540 246441379 1015081 0 0 [rt3,rt1,rt2,rt1,rt0,rt0,rt2,rt803,rt2,rt9,rt0,rt0,rt2,rt2,rt0,rt9,rt1,rt2,rt1,rt1,rt804,rt4,rt4,rt37,rt35] [rt75,rt75,rt75,rt75,rt75,rt75,rt75,rt75,rt2,rt2,rt2,rt76,rt76,rt76,rt2,rt76,rt76,rt76,rt1,rt76,rt76,rt807,rt808,rt37,rt35],
quote90 0 171222939503 0 327800896 720094 0 0 [rt1,rt1,rt4,rt2,rt4,rt4,rt0,rt4,rt4,rt0,rt2,rt4,rt0,rt4,rt2,rt1,rt2,rt1,rt0,rt1,rt809,rt4,rt4,rt348,rt349] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt0,rt1,rt0,rt77,rt77,rt77,rt4,rt77,rt77,rt77,rt1,rt77,rt77,rt810,rt811,rt348,rt349],
quote90 11901 125563125066 3974206815 223573263 1144258 0 0 [rt6,rt6,rt6,rt3,rt2,rt2,rt6,(169232534,1543871),rt1,rt2,rt6,rt0,rt13,rt3,rt3,rt0,rt2,rt6,rt9,rt3,(86647183,3151670),rt1,rt4,(185542018,1404908),rt35] [rt359,rt359,rt359,rt359,rt359,rt359,rt359,rt359,rt2,(151472480,1746745),(151472480,1746745),rt360,rt360,rt360,rt0,rt360,rt360,rt360,rt2,rt360,rt360,rt65,(185542116,1404908),(185542018,1404908),rt35],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt0,rt0,rt0,rt1,rt1,rt2,rt40,rt4,rt2,rt42,rt4,rt2,rt4,rt4,rt3,rt1,rt3,rt3,rt86,rt81,rt4,rt4,rt37,rt35] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt61,rt11,rt11,rt11,rt61,rt11,rt11,rt65,rt82,rt37,rt35],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt1,rt1,rt2,rt1,rt4,rt1,rt40,rt0,rt2,rt42,rt4,rt0,rt14,rt2,rt1,rt2,rt1,rt0,rt86,rt81,rt1,rt4,rt37,rt35] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt61,rt11,rt11,rt65,rt82,rt37,rt35]]
private theorem success : checkAll pk2_5_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25980844021522312,44560727744846624,42574154850647160,55245395419861832,38246809554651504,50391621749093416,51670446733327560,57906615773659840⟩,⟨25980843226221408,38985217370061032,38048705647403112,48045400482991968,35057657720737012,44729060652426976,45419659413677184,52083383037116368⟩,⟨24398761405183496,33676108009055324,32769015607808660,40857089038729136,31132548519808212,39077724343647456,37376113568145808,44111698648806416⟩,⟨18802976477926164,31518583167014148,32769013231784188,38976139353188272,30279618435362248,37230006659753392,37376111192121336,42545281137744592⟩,⟨17326949947420714,30610323249578272,31217229073457672,37652498943173296,28723834722133148,36296174860392560,36156812701962480,41291413226798464⟩,⟨11711817234445606,29685390486224260,27058525531796464,36772226219611008,25115720869567092,34064533108712168,34490927350084908,40167676714067696⟩,⟨5222709297457743,23308981614875448,22673750924817764,34747415202336340,19695151533136992,32128100029304920,29662050191220344,37558860499179784⟩,⟨5222708418407767,18966589013927980,22673750045767788,31848609147098920,18851161094346248,29143032261897612,29662049312170368,35662888846890128⟩,⟨1367892997972700,12654192854874184,19183541181327864,29272204581496812,12712414378282476,24936064967372432,25900576908808824,33380703066033916⟩,⟨1367888538920372,11269366327490386,19183536722275536,28034327312607804,12712409919230148,23436226080210908,25900572449756496,32462891716524516⟩,⟨1367888281574032,11269366070144046,19183536464929196,28034327055261464,12712409661883808,23436225822864568,25900572192410156,32462891459178176⟩,⟨3329807680,9849921920801884,9970501483294130,26765505895876464,11811362012561630,21898894004750240,21781860166048084,31522137867157280⟩,⟨3227274620,9849921818268824,9970501380761070,19820419971755272,11248916258468858,21325133326791064,21219414411955308,31295631480277512⟩]
private theorem credit : claim92 pk2_5_5_0_0 mn introIndices startCap (flat92 59929449787161904) qs92 = true := by decide +kernel
private theorem amount : price pk2_5_5_0_0 lg 59929449787161904 ≤ 121953654488171889 := by decide +kernel
theorem cert : Cert pk2_5_5_0_0 vx1 121953654488171889 := approve _ lg mn tickets _ success 59929449787161904 qs92 credit amount
theorem total : totalFee pk2_5_5_0_0 121953654488171889 ≤ 125359769320375384 := by decide +kernel
end pk2_5_5_0_0_v
namespace pk2_8_8_8_0_v
private def lg : Ledger := ⟨vx1,![3002692850831,98105984448,15840853138,171181102],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,71627181768,0,1052528817],
vx0,
![0,0,10570639032,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,865902001805,165089576686,0],
![26461190231873,0,0,1324405191],
![0,496657290073,0,0],
![43468991216684,0,0,2174],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx20
  | some i => match i.val with
    | 1 => ![720380539612,55813550442,13372967252,223248219]
    | 3 => ![1026248498612,78412658704,25828698832,190913940]
    | 4 => ![2048122817629,78655859556,25875724422,128222681]
    | 5 => vx20
    | 7 => vx20
    | 9 => ![3906825883380,162442588095,34863585032,373040626]
    | 10 => vx20
    | 12 => ![3895224864443,176286040512,41572917872,374080418]
    | 13 => vx20
    | 15 => ![3486888656964,165385505767,36467366110,422344738]
    | 16 => ![4732041172735,230218155227,61974169255,304333442]
    | 17 => ![3964426895443,162906325547,35117930732,367877650]
    | 18 => vx20
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt1,rt3,rt1,rt4,rt3,(202873690,1261318),rt1,rt0,rt4,rt0,rt4,rt3,rt0,rt0,rt2,rt1,rt0,(108998461,2482153),(68173170,4046769),rt1,(212304613,1207912),(140324451,1898191),(150006628,1763489)] [rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt517,rt517,rt517,rt93,rt517,rt517,rt517,rt93,rt517,(138301382,1928665),(140324550,1898189),(140324550,1898189),(140324451,1898191),(150006628,1763489)],
quote90 11901 78411863246 6100630223 250671290 991188 176270742 1481719 [rt2,rt2,rt1,rt1,rt2,rt0,rt0,rt1,rt1,rt6,rt1,rt2,rt2,rt9,rt6,rt2,rt1,rt2,rt3,(143123755,1856024),(73773915,3728032),rt0,rt0,(148855774,1776635),(150629577,1756373)] [rt289,rt289,rt289,rt289,rt289,rt289,rt289,rt289,rt289,rt2,rt289,rt518,rt518,rt518,rt2,rt518,rt518,rt518,rt2,rt518,rt2,(148855873,1776634),(148855873,1776634),(148855774,1776635),(150629577,1756373)],
quote90 11901 78655057985 6091273494 250671290 991188 201882877 1269527 [rt0,rt1,rt1,rt0,rt4,rt4,rt4,rt4,rt2,rt2,rt0,rt0,rt0,rt1,rt2,rt3,rt1,rt2,rt0,(143252591,1854083),(92485454,2947428),rt14,(225260839,1134725),(148887983,1776267),(152710787,1732599)] [rt94,rt94,rt94,rt94,rt94,rt94,rt94,rt94,rt94,rt94,rt94,rt519,rt519,rt519,rt94,rt519,rt519,rt519,rt94,rt519,(187623166,1387666),(148888082,1776266),(148888082,1776266),(148887983,1776267),(152710787,1732599)],
quote90 11901 150900926971 3117429168 170456489 1529890 0 0 [rt1,rt0,rt0,rt1,rt3,rt0,rt0,rt272,rt6,rt6,rt0,rt9,rt0,rt13,rt2,rt3,rt0,rt0,rt2,rt236,rt214,rt0,rt78,rt30,rt22] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt32,rt32,rt32,rt15,rt32,rt32,rt32,rt15,rt32,rt520,rt63,rt63,rt30,rt22],
quote90 11901 150900926971 2936134752 170456489 1529890 0 0 [rt1,rt0,rt2,rt4,rt3,(314489041,766882),rt2,rt272,rt1,rt1,rt1,rt3,rt4,rt0,rt2,rt3,rt0,rt4,rt2,rt236,rt214,rt4,rt78,rt30,rt22] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt32,rt32,rt32,rt15,rt32,rt32,rt32,rt15,rt32,rt520,rt63,rt63,rt30,rt22],
quote90 11901 162441639521 2612842746 319849328 748042 0 0 [rt0,rt1,rt2,rt0,rt0,rt1,rt2,rt1,rt4,rt4,rt1,rt3,rt1,rt1,rt0,rt1,rt4,rt0,rt4,(124477269,2156191),(71537864,3850130),rt0,rt1,(144194153,1839900),(150380869,1759214)] [rt215,rt215,rt215,rt215,rt215,rt215,rt215,rt215,rt215,rt215,rt215,rt521,rt521,rt521,rt215,rt521,rt521,rt521,rt215,rt521,(145127260,1825844),(144194251,1839899),(144194251,1839899),(144194153,1839900),(150380869,1759214)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt0,rt0,rt2,rt0,rt2,rt4,rt0,rt272,rt14,rt2,rt361,rt3,rt1,rt4,rt4,rt0,rt0,rt0,rt2,rt236,rt214,rt4,rt78,rt30,rt22] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt32,rt32,rt32,rt15,rt32,rt32,rt32,rt15,rt32,rt520,rt63,rt63,rt30,rt22],
quote90 11901 176285245724 1361565903 202924386 1260898 0 0 [rt1,rt0,rt3,rt1,rt2,rt0,rt2,rt4,rt0,rt2,rt1,rt3,rt9,rt6,rt6,rt0,rt0,rt0,rt9,(142859004,1860012),(71325436,3861730),rt0,rt0,(148789586,1777391),(150357242,1759484)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt522,rt522,rt522,rt2,rt522,rt522,rt522,rt2,rt522,(144696313,1832336),(148789685,1777390),(148789685,1777390),(148789586,1777391),(150357242,1759484)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt0,rt4,rt1,rt4,rt2,rt4,rt4,rt272,rt2,rt1,rt361,rt4,rt1,rt3,rt1,rt4,rt0,rt1,rt0,rt236,rt214,rt14,rt78,rt30,rt22] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt32,rt32,rt32,rt15,rt32,rt32,rt32,rt15,rt32,rt520,rt63,rt63,rt30,rt22],
quote90 11901 165384707887 1174962601 250671290 991188 0 0 [rt2,rt2,rt1,rt1,rt2,rt0,rt1,rt4,rt9,rt6,rt1,rt1,rt1,rt6,rt1,rt13,rt2,rt0,rt2,(128871191,2071803),rt214,rt1,rt1,(145292633,1823353),rt22] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt3,rt15,rt15,rt523,rt523,rt523,rt15,rt523,rt523,rt523,rt15,rt523,rt520,(145292732,1823352),(145292732,1823352),(145292633,1823353),rt22],
quote90 0 230217354181 0 327800896 720094 0 0 [rt1,rt0,rt1,rt2,rt4,rt1,rt2,rt1,rt0,rt3,rt4,rt1,rt4,rt0,rt1,rt2,rt1,rt1,rt0,(198752843,1295459),(86648376,3151621),rt4,(246253162,1016145),(162763046,1617772),(152061552,1740016)] [rt237,rt237,rt237,rt237,rt237,rt237,rt237,rt237,rt237,rt237,rt237,rt524,rt524,rt524,rt237,rt524,rt524,rt524,rt0,rt524,(175781616,1485772),(162763145,1617771),(162763145,1617771),(162763046,1617772),(152061552,1740016)],
quote90 11901 162905541592 2447919607 202924386 1260898 0 0 [rt6,rt9,rt6,rt6,rt2,rt1,rt1,rt1,rt0,rt2,rt6,rt2,rt6,rt3,rt3,rt2,rt13,rt2,rt3,(125174108,2142808),(72592594,3792537),rt2,(218422863,1173351),(144368362,1837276),(150498183,1757874)] [rt216,rt216,rt216,rt216,rt216,rt216,rt216,rt216,rt216,rt216,rt216,rt525,rt525,rt525,rt216,rt525,rt525,rt525,rt216,rt525,(147266968,1794784),(144368461,1837274),(144368461,1837274),(144368362,1837276),(150498183,1757874)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt1,rt1,rt0,rt1,rt0,rt1,rt1,rt272,rt2,rt3,rt361,rt0,rt4,rt1,rt1,rt1,rt0,rt1,rt0,rt236,rt214,rt4,rt78,rt30,rt22] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt32,rt32,rt32,rt15,rt32,rt32,rt32,rt15,rt32,rt520,rt63,rt63,rt30,rt22],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt2,rt1,rt1,rt1,rt4,rt4,rt4,rt0,rt1,rt0,rt361,rt0,rt4,rt2,rt0,rt2,rt3,rt1,rt0,rt236,rt214,rt4,rt78,rt30,rt22] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt32,rt32,rt32,rt15,rt32,rt32,rt32,rt15,rt32,rt520,rt63,rt63,rt30,rt22]]
private theorem success : checkAll pk2_8_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨50080642724956864,68660526448281184,66673953554081712,79345194123296384,62346608258086064,74491420452527968,75770245436762112,82006414477094400⟩,⟨50080638762370496,63085012906210136,62148501183552200,72145196019141056,59157453256886104,68828856188576064,69519454949826280,76183178573265456⟩,⟨39651229814940008,50836759236931760,56868810669709800,64956884100630272,49295604789468984,62154297924605304,61475908630046944,68211493710707536⟩,⟨31996320573146788,48235470012977920,55986376493367720,63075933479251144,49295601477606248,59163900860385280,61475905318184208,66645075263807456⟩,⟨30251661441481484,47075527596711896,53320811553890480,60847977182856208,47512870956440504,57645912622068096,59636697661341968,65081642803871432⟩,⟨26523241707573016,45853087236613888,50437166072139744,59126419266888560,41934465389219640,54804891086447048,57136082793556608,63507847179272336⟩,⟨22270598637487728,39527719038537544,43604609832866624,55334032265984592,36533413038557296,51035310768641264,50630840106941480,59683105496241800⟩,⟨21937545476687752,35384399765298104,41102831782359824,52517875908122728,35526901141714232,47553501833652368,50630838785469248,57509716447268560⟩,⟨9569230976,15981118293858272,37269774150673384,49091180309005776,21821599083045332,38177328500060608,45621536129340680,54282455299188008⟩,⟨8964158872,14020245452635580,37269773545601280,47640700420702712,21821598477973228,36170489929710552,45621535524268576,53219765225422976⟩,⟨8437951628,14020244926428336,37269773019394032,47640699894495472,21821597951765984,36170489403503312,45621534998061328,53219764699215728⟩,⟨8139339704,12010350585762058,18784968036437372,46153958330571800,21821597653154060,34113480190481488,40606557550251736,52130507695193560⟩,⟨8036326312,12010350482748666,18784967933423980,30795310379846336,20782474239959032,33060950106290984,39567434137056704,51845910003388656⟩]
private theorem credit : claim92 pk2_8_8_8_0 mn introIndices startCap (flat92 84029255920506384) qs92 = true := by decide +kernel
private theorem amount : price pk2_8_8_8_0 lg 84029255920506384 ≤ 133045090101184049 := by decide +kernel
theorem cert : Cert pk2_8_8_8_0 vx1 133045090101184049 := approve _ lg mn tickets _ success 84029255920506384 qs92 credit amount
theorem total : totalFee pk2_8_8_8_0 133045090101184049 ≤ 136668620536478544 := by decide +kernel
end pk2_8_8_8_0_v
namespace p_1_1_1_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx31,
vx0,
vx46,
![0,0,26500493668,0],
![0,167105198654,0,0],
![3233678110850,0,0,599282357],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,13615618,231204716534,849655131],
![30693495357378,936528010739,0,0],
![27250169206318,15490898353,0,0],
![0,283684005460,0,0],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx3
  | some i => match i.val with
    | 1 => ![720380439628,55813707684,13372966749,223247218]
    | 3 => ![1491322125628,71148912277,19614270568,195486761]
    | 4 => ![1105964931341,67063856316,16505996633,209362601]
    | 5 => ![2144254632318,114491107650,16953919168,429532490]
    | 7 => vx3
    | 9 => ![2382449228955,115502323911,23655357672,398528768]
    | 10 => vx3
    | 12 => ![2900080883316,128670045873,23050378933,379888948]
    | 13 => vx3
    | 15 => ![2678491412820,118024712464,22652766368,387867848]
    | 16 => ![3407458295537,128806776000,27142862847,361618508]
    | 17 => ![2541486383649,116811638700,20094696693,392801188]
    | 18 => vx3
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt2,rt0,rt2,rt0,rt2,rt697,rt1,rt2,rt698,rt3,rt0,rt2,rt2,rt1,rt1,rt1,rt0,(132531691,2015576),(109868739,2461397),rt1,rt4,rt813,rt814] [rt38,rt38,rt38,rt38,rt38,rt38,rt135,rt135,rt290,rt290,rt135,rt203,rt203,rt203,rt815,rt203,rt203,rt203,rt815,rt203,(107072907,2528078),(190864731,1360811),(191492199,1355612),rt813,rt814],
quote90 11901 71148024149 6380100775 254331650 978322 177250726 1473600 [rt0,rt2,rt2,rt4,rt0,rt1,rt0,(194150045,1333592),rt1,rt2,rt0,rt9,rt0,rt2,rt9,rt0,rt2,rt3,rt6,(149631154,1767778),(123985447,2165637),rt4,rt4,rt816,rt817] [rt238,rt238,rt238,rt238,rt238,rt238,rt602,rt602,rt2,(170543590,1529168),rt602,rt175,rt175,rt175,rt0,rt175,rt175,rt175,rt4,rt175,rt175,(195130186,1325472),(195767065,1320195),rt816,rt817],
quote90 11901 67063073185 6537266082 217184110 1180349 163425649 1610203 [rt3,rt0,rt3,rt1,rt2,rt0,rt2,(172564810,1512422),rt2,rt1,rt1,rt2,rt0,rt1,rt0,rt0,rt0,rt2,rt4,(141115335,1886277),(116929174,2301158),rt14,(292965544,842533),rt818,rt819] [rt239,rt239,rt239,rt239,rt239,rt239,rt603,rt603,rt820,rt820,rt603,rt176,rt176,rt176,rt821,rt176,rt176,rt176,rt821,rt176,rt176,(193475702,1339179),(193638110,1337834),rt818,rt819],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt2,rt0,rt2,rt0,rt0,rt0,rt3,rt3,rt9,rt3,rt2,rt6,rt3,rt3,rt1,rt1,rt1,rt0,rt3,rt240,rt241,rt4,rt1,rt33,rt26] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt29,rt29,rt29,rt2,rt29,rt29,rt29,rt2,rt29,rt29,rt54,rt54,rt33,rt26],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt2,rt0,rt1,rt1,(249322298,998808),rt62,rt4,rt87,rt2,rt0,rt97,rt3,rt14,rt1,rt1,rt2,rt0,rt1,rt1,rt240,rt241,(453486899,483437),rt604,rt33,rt26] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt29,rt29,rt29,rt291,rt29,rt29,rt29,rt1,rt29,rt29,rt54,rt54,rt33,rt26],
quote90 11901 115501439450 4490412885 217021560 1181267 0 0 [rt0,rt0,rt0,rt3,rt0,rt4,rt0,(189444023,1372581),rt1,rt2,(201888771,1269478),rt2,rt4,rt4,rt1,rt2,rt14,rt1,rt4,(147774531,1788986),(111595290,2420218),rt4,(295484308,833680),rt822,rt823] [rt242,rt242,rt242,rt242,rt242,rt242,rt605,rt605,rt824,rt824,rt605,rt177,rt177,rt177,(229909536,1108466),rt177,rt177,rt177,rt1,rt177,rt177,(190994169,1359738),(195302909,1324041),rt822,rt823],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt0,rt2,rt2,rt0,rt62,rt0,rt87,rt14,rt2,rt97,rt0,rt4,rt14,rt0,rt1,rt0,rt1,rt1,rt240,rt241,rt1,rt4,rt33,rt26] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt29,rt29,rt29,rt1,rt29,rt29,rt29,rt291,rt29,rt29,rt54,rt54,rt33,rt26],
quote90 11901 128669096756 3449745687 202924386 1260898 0 0 [rt2,rt0,rt2,rt0,rt2,rt2,rt1,rt0,rt2,rt3,rt1,rt3,rt3,rt3,rt9,rt1,rt3,rt1,rt6,(146117055,1810935),(121073638,2221561),rt4,rt4,(192181649,1349900),(182643071,1428926)] [rt606,rt606,rt606,rt606,rt606,rt606,(127448145,2099133),(127448145,2099133),rt2,(162877034,1616470),(127448145,2099133),rt362,rt362,rt362,rt3,rt362,rt362,rt362,rt0,rt362,rt362,(194656708,1329395),(194888540,1327474),(192181649,1349900),(182643071,1428926)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,(297437123,826816),rt1,rt4,rt1,rt62,rt4,rt87,rt2,rt2,rt97,rt14,rt4,rt0,rt2,rt14,rt0,rt4,rt2,rt240,rt241,rt4,rt4,rt33,rt26] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt29,rt29,rt29,rt1,rt29,rt29,rt29,rt291,rt29,rt29,rt54,rt54,rt33,rt26],
quote90 11901 118023779622 3437078649 207823474 1233224 0 0 [rt0,rt2,rt3,rt2,rt2,rt1,rt2,(182481583,1430264),rt9,rt3,rt0,rt3,rt2,rt6,rt1,rt9,rt0,rt0,rt1,(145027706,1827344),(117016116,2299488),rt4,rt4,(191521980,1355365),rt26] [rt3,rt3,rt3,rt3,rt3,rt3,(119088806,2259681),(119088806,2259681),rt2,rt3,(119088806,2259681),rt363,rt363,rt363,rt1,rt363,rt363,rt363,rt0,rt363,rt363,(191695749,1353926),(194616203,1329730),(191521980,1355365),rt26],
quote90 0 128805950359 0 249017018 1000532 0 0 [rt4,rt1,rt4,rt0,rt0,rt2,rt0,(213662807,1200240),rt3,rt4,(274225326,908400),rt0,rt4,rt2,rt1,rt0,rt1,rt4,rt1,(157329339,1679842),(130364223,2048225),rt4,(299098303,820977),rt825,rt826] [rt243,rt243,rt243,rt243,rt243,rt243,rt607,rt607,(187338389,1390026),(187338389,1390026),rt607,rt178,rt178,rt178,rt4,rt178,rt178,rt178,rt1,rt178,rt178,(194694773,1329079),(197691611,1304251),rt825,rt826],
quote90 11901 116810840456 4331936745 184354945 1414743 0 0 [rt3,rt6,rt6,rt2,rt1,rt0,rt2,(164717210,1595450),rt0,rt0,rt9,rt2,rt3,rt0,rt9,rt2,rt3,rt3,rt3,(138019295,1932914),(114507418,2350763),rt1,rt4,rt827,rt26] [rt608,rt608,rt608,rt608,rt608,rt608,(113920365,2364764),(113920365,2364764),(145588711,1818893),(145588711,1818893),(113920365,2364764),rt526,rt526,rt526,(235909127,1074575),rt526,rt526,rt526,rt0,rt526,(111593546,2420259),rt827,rt827,rt827,rt26],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt3,rt2,rt4,rt2,rt62,rt4,rt87,rt0,rt3,rt97,rt1,rt4,rt4,rt4,rt14,rt1,rt1,rt0,rt240,rt241,rt1,rt4,rt33,rt26] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt29,rt29,rt29,rt0,rt29,rt29,rt29,rt291,rt29,rt29,rt54,rt54,rt33,rt26],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt2,rt1,rt0,rt1,rt62,rt0,rt87,rt2,rt1,rt97,rt2,rt1,rt3,rt1,rt0,rt0,rt4,rt1,rt240,rt241,rt14,rt604,rt33,rt26] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt29,rt29,rt29,rt291,rt29,rt29,rt29,rt1,rt29,rt29,rt54,rt54,rt33,rt26]]
private theorem success : checkAll p_1_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20463820831405584,39043704554729904,37057131660530448,49728372229745120,32729786364534788,44874598558976704,46153423543210840,52389592583543128⟩,⟨20463805627766896,33468179771606528,32531668048948608,42528362884537464,29540620122282504,39212023053972472,39902621815222680,46566345438661872⟩,⟨19607346937381132,27397884919429948,27251977960688292,35340051391608776,25615510872687848,33560686696527088,31859075921025452,38594661001686048⟩,⟨14571810753993132,25586120020023436,27251966080362900,33459092201766988,24444225726327840,31712959508332108,31859064040700060,37028233986323312⟩,⟨12959782289920360,24799372134181996,25843048423292068,32102787606501740,22924694750640960,30737011257470344,30607410328304616,35769678280401816⟩,⟨10170242043912988,23790044617643256,24232639023874200,31189859539715364,18278974340247736,28348000125522288,28952911963161032,34634089381318004⟩,⟨6615939209773284,19489052193122408,20214794752978168,29075610142501936,13907275777854976,26416470402527400,24564750893804624,31952767982073584⟩,⟨1969771852141016,16398304418865734,19547948354453116,26948187897765108,13907275409856952,23362251557174140,24564750525806600,30178954653488844⟩,⟨24273934524,10574397201833890,16032310724484036,24838208872478572,9968396143072072,20698316516725248,21202302702220400,28050726544672960⟩,⟨24155006848,9276928011998316,16032310605556360,23757730453183472,9968396024144396,19381761750723560,21202302583292724,27210429021763376⟩,⟨23967928378,9276927824919846,16032310418477890,23757730266105000,9968395837065926,19381761563645088,21202302396214256,27210428834684904⟩,⟨22951341690,7947021010652564,9294479537522880,22650238991641704,9910838146978248,18032292033807544,19205294733159440,26349122979016760⟩,⟨13150989416,7947011210300290,8620957764569104,16567955823879978,9438884765881378,17552031232352652,18059829379461064,26172975845932340⟩]
private theorem credit : claim92 p_1_1_1_0_0 mn introIndices startCap (flat92 54412457207486592) qs92 = true := by decide +kernel
private theorem amount : price p_1_1_1_0_0 lg 54412457207486592 ≤ 125087364553364862 := by decide +kernel
theorem cert : Cert p_1_1_1_0_0 vx1 125087364553364862 := approve _ lg mn tickets _ success 54412457207486592 qs92 credit amount
theorem total : totalFee p_1_1_1_0_0 125087364553364862 ≤ 128485822901218438 := by decide +kernel
end p_1_1_1_0_0_v
namespace p_8_8_8_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx31,
vx0,
![0,0,17352682872,0],
![0,0,0,903306918],
![0,76886018778,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,142995916052,11251184817,1334875213],
![25460589366416,726683479330,153838391870,0],
vx0,
![21839046404412,456256314663,0,2174],
![23494864995570,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx47
  | some i => match i.val with
    | 1 => ![720380439627,55813533913,13372966689,223247898]
    | 3 => ![1376983446627,71009224203,21830489455,149217349]
    | 4 => ![1109525541121,66904467106,16449806637,176900944]
    | 5 => vx48
    | 7 => vx47
    | 9 => ![2266483736033,121020914618,23807943860,406010626]
    | 10 => vx47
    | 12 => ![3047812031333,130713888939,26976965397,294963110]
    | 13 => vx48
    | 15 => ![2564371480086,125538742424,24303378731,356279102]
    | 16 => ![3073697565969,148782528259,34955206915,292621518]
    | 17 => ![2479222415441,126225176354,24679732755,369209190]
    | 18 => vx48
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt2,rt2,rt2,rt2,rt0,rt697,rt1,rt1,rt698,rt3,(219143971,1169278),rt0,rt2,rt1,rt0,(199170158,1292001),rt1,(107038284,2528904),(50656879,5491015),rt4,(211563199,1212100),(139834406,1905572),(149818684,1765636)] [rt38,rt38,rt38,rt38,rt38,rt38,rt135,rt135,rt290,rt290,rt135,rt527,rt527,rt527,rt135,rt527,rt527,rt527,rt135,rt527,(102766474,2636811),(139834505,1905571),(139834505,1905571),(139834406,1905572),(149818684,1765636)],
quote90 11901 71008439656 6385471179 202924386 1260898 176792720 1477395 [rt3,rt0,rt0,rt3,rt0,rt3,rt2,rt0,rt0,rt9,rt1,rt2,rt3,rt3,rt3,rt1,rt0,rt0,rt9,(130209578,2050555),(62679930,4412289),rt2,rt1,(145627230,1818313),(151155961,1750360)] [rt609,rt609,rt609,rt609,rt609,rt609,rt3,rt3,rt2,(165031162,1591863),rt3,rt528,rt528,rt528,rt3,rt528,rt528,rt528,rt3,rt528,(127157368,2104718),(145627329,1818312),(145627329,1818312),(145627230,1818313),(151155961,1750360)],
quote90 11901 66903684524 6543398436 202924386 1260898 162869309 1616558 [rt0,rt1,rt2,rt1,rt1,rt0,rt1,(172174599,1515655),rt3,rt1,rt1,rt1,rt1,rt2,rt0,rt2,rt3,rt2,rt14,(115467981,2329222),(57782513,4797052),rt1,rt0,(141941831,1873828),(150611240,1756583)] [rt244,rt244,rt244,rt244,rt244,rt244,rt364,rt364,rt828,rt828,rt364,rt529,rt529,rt529,rt364,rt529,rt529,rt529,rt364,rt529,(117222089,2295533),(141941929,1873826),(141941929,1873826),(141941831,1873828),(150611240,1756583)],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt0,rt2,rt0,rt3,rt3,rt62,rt2,rt87,rt2,rt2,rt2,rt9,rt0,rt6,rt2,rt0,rt0,rt2,rt0,rt236,rt610,rt0,rt1,rt30,rt22] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt32,rt32,rt32,rt25,rt32,rt32,rt32,rt25,rt32,rt611,rt63,rt63,rt30,rt22],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt2,rt3,rt3,rt4,rt1,rt62,rt1,rt87,rt0,rt0,rt97,rt0,(207744717,1233669),rt2,rt0,rt0,rt0,rt0,rt2,rt236,rt610,rt4,rt78,rt30,rt22] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt32,rt32,rt32,rt25,rt32,rt32,rt32,rt25,rt32,rt611,rt63,rt63,rt30,rt22],
quote90 11901 121019972268 4269676024 218421433 1173359 0 0 [rt0,rt0,rt2,rt4,rt1,rt4,rt0,(190503649,1363802),rt4,rt0,(193704898,1337280),rt2,(217426996,1178977),rt4,rt2,rt2,rt0,rt2,rt1,(122699168,2190341),(50259986,5533911),rt1,(217486746,1178639),(143749627,1846596),(149774539,1766140)] [rt612,rt612,rt612,rt612,rt612,rt612,rt699,rt699,(132330460,2018607),(132330460,2018607),rt699,rt13,rt13,rt13,rt699,rt13,rt13,rt13,rt699,rt13,(101961307,2660159),(143749726,1846595),(143749726,1846595),(143749627,1846596),(149774539,1766140)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt0,rt2,rt2,rt62,rt1,rt87,rt4,rt1,rt97,rt1,(207744717,1233669),rt4,rt4,rt0,rt0,rt0,rt2,rt236,rt610,rt4,rt78,rt30,rt22] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt32,rt32,rt32,rt25,rt32,rt32,rt32,rt25,rt32,rt611,rt63,rt63,rt30,rt22],
quote90 11901 130713088459 3360107565 247495026 1009130 0 0 [rt1,rt0,rt0,rt1,rt1,rt0,rt3,rt1,rt1,rt9,rt0,rt2,rt3,rt13,rt6,rt0,rt0,rt0,rt6,(131381419,2032903),(64566884,4279407),rt1,rt2,(145920190,1813900),(151365839,1747963)] [rt613,rt613,rt613,rt613,rt613,rt613,rt700,rt700,(169999358,1535111),(169999358,1535111),rt700,rt530,rt530,rt530,rt700,rt530,rt530,rt530,rt700,rt530,(130985389,2038868),(145920289,1813899),(145920289,1813899),(145920190,1813900),(151365839,1747963)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt1,rt0,rt4,rt0,rt62,rt4,rt87,rt2,rt0,rt97,rt4,rt1,rt2,rt2,rt1,rt2,rt0,rt0,rt236,rt610,rt14,rt1,rt30,rt22] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt32,rt32,rt32,rt25,rt32,rt32,rt32,rt25,rt32,rt611,rt63,rt63,rt30,rt22],
quote90 11901 125537958449 3078176382 222966708 1147684 0 0 [rt2,rt1,rt2,rt1,rt1,rt1,rt2,(193944170,1335298),rt13,rt9,rt1,rt2,rt1,rt6,rt2,rt9,rt0,rt1,rt0,(124056524,2164272),(55714607,4979536),rt0,(218000150,1175739),(144088966,1841485),rt22] [rt614,rt614,rt614,rt614,rt614,rt614,rt701,rt701,(146692033,1802274),(146692033,1802274),rt701,rt531,rt531,rt531,rt701,rt531,rt531,rt531,rt701,rt531,(113026974,2386072),(144089065,1841483),(144089065,1841483),(144088966,1841485),rt22],
quote90 0 148781741366 0 250671290 991188 0 0 [rt4,rt2,rt4,rt0,rt4,rt1,rt1,rt1,rt1,rt3,rt4,rt0,(281369786,883289),rt1,rt1,rt1,rt1,rt0,rt3,(153239614,1726559),(65040873,4246029),rt1,(229038313,1113387),(151384739,1747747),(151418559,1747361)] [rt615,rt615,rt615,rt615,rt615,rt615,rt702,rt702,(171247333,1523338),(171247333,1523338),rt702,rt532,rt532,rt532,rt702,rt532,rt532,rt532,rt702,rt532,(131946960,2024384),(151384838,1747746),(151384838,1747746),(151384739,1747747),(151418559,1747361)],
quote90 11901 126224390139 3947179094 226419497 1128180 0 0 [rt6,rt3,rt3,rt2,rt0,rt0,rt1,rt0,rt0,rt0,rt9,rt0,rt6,rt3,rt6,rt1,rt3,rt6,rt3,(125087631,2144469),(54155443,5128605),rt3,rt1,(144346743,1837602),(150207815,1761191)] [rt616,rt616,rt616,rt616,rt616,rt616,rt703,rt703,(142586880,1864111),(142586880,1864111),rt703,rt533,rt533,rt533,rt703,rt533,rt533,rt533,rt703,rt533,(109863932,2461511),(144346842,1837600),(144346842,1837600),(144346743,1837602),(150207815,1761191)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt1,rt0,rt4,rt1,rt62,rt4,rt87,rt0,rt0,rt97,rt1,rt1,rt4,rt1,rt4,rt0,rt0,rt0,rt236,rt610,rt4,rt1,rt30,rt22] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt32,rt32,rt32,rt25,rt32,rt32,rt32,rt25,rt32,rt611,rt63,rt63,rt30,rt22],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt0,rt1,(249322298,998808),rt62,rt0,rt87,rt1,rt0,rt97,rt2,rt1,rt0,rt0,rt1,rt1,rt0,rt2,rt236,rt610,rt1,rt78,rt30,rt22] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt32,rt32,rt32,rt25,rt32,rt32,rt32,rt25,rt32,rt611,rt63,rt63,rt30,rt22]]
private theorem success : checkAll p_8_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨29484732061557352,48064615784881680,46078042890682216,58749283459896888,41750697594686560,53895509789128472,55174334773362616,61410503813694896⟩,⟨29484729429677704,42489103573517344,41552591850859416,51549286686448272,38561543924193312,48232946855883280,48923545617133496,55587269240572680⟩,⟨28628270851550880,36418808833599696,36272901874858048,44360975305778520,34636434786857600,42581610610696848,40879999835195200,47615584915855808⟩,⟨23592743068180032,34607052334210328,36272898394549800,42480024515953888,33465158040514736,40733891822519008,40879996354886952,46049166300510208⟩,⟨21980722734409716,33820312578671352,34863988867781424,41123728050991096,31945635195130308,39757951701959704,39628350772793968,44790618724891168⟩,⟨19191182780079620,33230234156544104,33253579760040928,40210800275882096,27299915076414448,37239941230078536,37973852699327736,43655030117484728⟩,⟨15636891538171914,28030863032682108,29235747081376776,38216347843110320,22928228106253596,35428894887845340,33585703222203232,40973720310472224⟩,⟨13040588199730718,25055153737363640,28056434486078664,36060165786663632,22928227584675340,32383203731992524,33585702700624976,39199906828307240⟩,⟨7196639008,11974375479085220,25053264459024156,33859162607018716,13470433338253452,25676934680989480,30223256436760532,37071680279213096⟩,⟨6828561344,10505127468989616,25053264090946492,32778683938573620,13470432970175788,24179204086809232,30223256068682868,36231382507153528⟩,⟨6664328016,10505127304756288,25053263926713164,32778683774340292,13470432805942460,24179203922575904,30223255904449540,36231382342920200⟩,⟨6258166876,8999148065526759,13199672272697126,31671193110302532,13470432399781320,22644030034659624,26670098414311580,35370077097677596⟩,⟨6155598456,8999147962958339,13199672170128706,22198813977488592,12828983433326496,21994273647846780,26028649447856752,35193939662377032⟩]
private theorem credit : claim92 p_8_8_8_0_0 mn introIndices startCap (flat92 63433338451616432) qs92 = true := by decide +kernel
private theorem amount : price p_8_8_8_0_0 lg 63433338451616432 ≤ 108183115852602959 := by decide +kernel
theorem cert : Cert p_8_8_8_0_0 vx1 108183115852602959 := approve _ lg mn tickets _ success 63433338451616432 qs92 credit amount
theorem total : totalFee p_8_8_8_0_0 108183115852602959 ≤ 111798989803547535 := by decide +kernel
end p_8_8_8_0_0_v
namespace p_7_1_1_0_0_v
private def lg : Ledger := ⟨vx1,vx49,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,30116033668,0,303547141],
vx0,
![0,0,4357064420,0],
![0,0,0,1167536162],
vx0,
![2078054323896,212773196392,12414607589,0],
![0,0,8357962856,0],
vx0,
![0,0,0,111007681],
vx0,
vx0,
vx0,
vx0,
![0,0,35740639316,0],
![0,890192506843,195817608180,0],
![32114802618122,0,0,0],
![28091825894959,31320556931,5271271323,0],
![0,269784179812,0,0],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1515229163370,101591020549,15341267404,477363290]
  | some i => match i.val with
    | 1 => ![720380497283,55813588356,13372966948,223247614]
    | 3 => ![1560585796671,72263493027,18271737458,181163114]
    | 4 => ![1244397792283,60976260628,14321424503,213890474]
    | 5 => vx38
    | 7 => ![1515229162174,101591020549,15854077804,477363290]
    | 9 => ![1515229165268,101591051002,23178658364,477363290]
    | 10 => vx38
    | 12 => ![2602266841353,114888738120,24196163606,411690199]
    | 13 => vx38
    | 15 => ![2369150964492,106187399223,19697216824,440966119]
    | 16 => ![2785723220930,124465614599,28027032204,379469459]
    | 17 => ![2071036835700,102432362880,16724055304,453598039]
    | 18 => vx38
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt4,rt0,rt2,rt2,rt2,rt0,(111612310,2419812),rt0,rt3,(112026836,2409925),rt0,rt1,rt0,rt1,rt4,rt0,rt2,rt2,(183549053,1421420),(67118482,4112436),rt4,rt4,(190146476,1366761),(181250739,1440461)] [rt108,rt108,rt108,rt108,rt108,rt108,(76783412,3578165),(76783412,3578165),rt108,rt108,(76783412,3578165),rt365,rt365,rt365,rt0,rt365,rt365,rt365,rt0,rt365,rt365,(186697889,1395332),(190432289,1364393),(190146476,1366761),(181250739,1440461)],
quote90 11901 72262706524 6337214238 240417542 1049109 180908232 1443299 [rt3,rt0,rt2,rt0,rt0,rt2,rt0,(145631552,1818248),rt0,rt3,(171321501,1522723),rt3,rt0,rt6,rt9,rt0,rt2,rt1,rt6,rt1,(82503478,3320719),rt14,rt4,(192647757,1346038),(182961951,1426284)] [rt617,rt617,rt617,rt617,rt617,rt617,(100821783,2693201),(100821783,2693201),rt3,(149871939,1765028),rt6,rt292,rt292,rt292,rt3,rt292,rt292,rt292,rt6,rt292,rt292,(190177151,1366507),(193787611,1336595),(192647757,1346038),(182961951,1426284)],
quote90 11901 60975476534 6771481622 188439738 1380901 141796221 1876021 [rt0,rt2,rt1,rt2,rt2,(195639451,1321253),rt0,(118198822,2276774),rt2,rt2,(149007595,1774901),rt1,rt2,rt1,rt1,rt0,rt1,rt2,rt4,(209789281,1222120),(76713761,3581470),rt14,(289098144,856126),(191081818,1359012),(182317984,1431619)] [rt618,rt618,rt618,rt618,rt618,rt618,(81829893,3348199),(81829893,3348199),(130351748,2048413),(130351748,2048413),(102130097,2655264),rt109,rt109,rt109,(202645446,1263209),rt109,rt109,rt109,(202645446,1263209),rt109,rt109,(187471457,1388923),(191081917,1359011),(191081818,1359012),(182317984,1431619)],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt3,rt0,rt0,rt1,rt6,rt0,rt293,rt9,rt9,rt204,rt9,rt0,rt9,rt0,rt0,rt1,rt0,rt2,rt130,rt122,rt1,rt4,rt33,rt26] [rt21,rt21,rt21,rt21,rt21,rt21,rt117,rt117,rt21,rt21,rt117,rt16,rt16,rt16,rt13,rt16,rt16,rt16,rt13,rt16,rt16,rt120,rt134,rt33,rt26],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt2,rt0,rt4,rt0,rt2,rt3,(223296816,1145819),(110097702,2455936),rt1,rt0,rt204,rt2,(284639058,871798),rt2,rt1,rt0,rt0,rt1,rt1,rt130,rt122,rt14,(287889272,860375),rt33,rt26] [rt21,rt21,rt21,rt21,rt21,rt21,rt117,rt117,rt21,rt21,rt117,rt16,rt16,rt16,rt0,rt16,rt16,rt16,rt2,rt16,rt16,rt120,(190282903,1365631),rt33,rt26],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt1,rt0,rt1,rt3,(236828565,1069382),rt2,(160962844,1638336),rt4,rt2,rt204,rt0,rt1,rt4,rt1,rt0,rt1,rt0,rt14,rt130,rt122,rt4,(295479511,833697),rt33,rt26] [rt21,rt21,rt21,rt21,rt21,rt21,rt117,rt117,rt21,rt21,rt117,rt16,rt16,rt16,rt234,rt16,rt16,rt16,rt234,rt16,rt16,rt120,(195299739,1324067),rt33,rt26],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt2,rt2,rt2,rt0,rt2,rt293,rt1,rt0,rt204,rt0,rt0,rt4,rt14,rt1,rt2,rt0,rt0,rt130,rt122,rt1,rt1,rt33,rt26] [rt21,rt21,rt21,rt21,rt21,rt21,rt117,rt117,rt21,rt21,rt117,rt16,rt16,rt16,rt234,rt16,rt16,rt16,rt234,rt16,rt16,rt120,rt134,rt33,rt26],
quote90 11901 114887890328 4054112846 221983083 1153240 0 0 [rt2,rt0,rt2,rt1,rt0,rt6,rt2,(168028856,1557621),rt1,rt13,rt3,rt3,rt3,rt6,rt3,rt2,rt3,rt0,rt6,rt1,(85701330,3190257),rt14,rt4,(193167662,1341731),(183317636,1423337)] [(147537483,1791694),(147537483,1791694),rt2,rt2,(147537483,1791694),rt6,(116327609,2312712),(116327609,2312712),(160653582,1641869),(160653582,1641869),rt13,rt366,rt366,rt366,rt2,rt366,rt366,rt366,rt2,rt366,rt366,(190286736,1365599),(195996660,1318293),(193167662,1341731),(183317636,1423337)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt4,rt1,rt4,rt1,rt0,(216074136,1186619),rt293,rt4,rt0,rt204,rt4,rt0,rt4,rt0,rt14,rt3,rt0,rt2,rt130,rt122,rt1,rt4,rt33,rt26] [rt21,rt21,rt21,rt21,rt21,rt21,rt117,rt117,rt21,rt21,rt117,rt16,rt16,rt16,rt234,rt16,rt16,rt16,rt0,rt16,rt16,rt120,rt134,rt33,rt26],
quote90 11901 106186465682 4002468282 180708339 1444955 0 0 [rt2,rt1,rt2,rt0,rt2,rt3,rt44,rt3,rt9,rt3,(167194844,1567147),rt2,rt0,rt13,rt1,rt3,rt0,rt2,rt2,rt0,(81432748,3364401),rt1,rt1,rt33,rt26] [rt619,rt619,rt619,rt619,rt619,rt619,rt13,rt13,rt3,rt9,(114595673,2348658),rt367,rt367,rt367,rt1,rt367,rt367,rt367,rt1,rt367,rt367,(187866465,1385651),(192915190,1343823),rt33,rt26],
quote90 0 124464773335 0 250671290 991188 0 0 [rt4,rt2,rt1,rt0,rt1,rt1,rt0,(194632108,1329598),rt1,rt2,(196593028,1313353),rt1,rt1,rt0,rt2,rt4,rt0,rt2,rt0,(243554207,1031390),(89060600,3066084),rt4,rt1,(193713809,1337206),(183691274,1420242)] [rt620,rt620,rt620,rt620,rt620,rt620,(134745245,1982232),(134745245,1982232),(171979454,1517272),(171979454,1517272),(134745245,1982232),rt368,rt368,rt368,rt0,rt368,rt368,rt368,rt0,rt368,rt368,(192950513,1343530),(198620543,1296555),(193713809,1337206),(183691274,1420242)],
quote90 11901 102431575875 4919656814 153431629 1724365 0 0 [rt3,rt3,rt0,rt0,rt0,rt2,rt1,rt13,rt0,rt0,rt3,rt0,rt9,rt3,rt6,rt1,rt3,rt3,rt2,rt1,(75973982,3616572),rt0,rt1,(190878679,1360695),rt26] [rt621,rt621,rt621,rt621,rt621,rt621,rt292,rt292,(127857563,2091270),(127857563,2091270),(100175912,2711930),rt369,rt369,rt369,rt2,rt369,rt369,rt369,(200691261,1279399),rt369,rt369,(186822055,1394303),(190878778,1360694),(190878679,1360695),rt26],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt3,rt2,(269144973,926257),rt0,rt2,rt1,rt293,rt4,rt0,rt204,rt1,rt3,rt1,rt4,rt14,rt1,rt0,rt0,rt130,rt122,rt4,rt4,rt33,rt26] [rt21,rt21,rt21,rt21,rt21,rt21,rt117,rt117,rt21,rt21,rt117,rt16,rt16,rt16,rt2,rt16,rt16,rt16,rt0,rt16,rt16,rt120,rt134,rt33,rt26],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt0,rt1,rt2,rt2,rt0,rt293,rt2,rt829,rt204,rt2,rt0,rt1,rt1,rt4,rt4,rt0,rt2,rt130,rt122,rt4,rt4,rt33,rt26] [rt21,rt21,rt21,rt21,rt21,rt21,rt117,rt117,rt21,rt21,rt117,rt16,rt16,rt16,rt2,rt16,rt16,rt16,rt234,rt16,rt16,rt120,rt134,rt33,rt26]]
private theorem success : checkAll p_7_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨14595638606998928,33175522330323248,31188949436123784,43860190005338464,26861604140128132,39006416334570048,40285241318804184,46521410359136464⟩,⟨14595638407057832,27600012550897464,26663500828239544,36660195663828400,23672452901573436,33343855833263408,34034454594513620,40698178217952800⟩,⟨14595638001165878,23611427439135472,21383810613080588,29471884044001064,19747343525080140,27692519348919384,25990908573417740,32726493654078340⟩,⟨13089781920813260,21514730054706652,21383808446784232,27590934568188320,19747341358783784,25844801874753436,25990906407121384,31160076352744636⟩,⟨11431588884419556,20890853510007676,20462247834753508,26454830710679216,18998629806744308,25086523060067484,24938903972451032,29925889832491420⟩,⟨7804423709405901,20403023064248964,19333415100838916,25759333195472424,14766069914130856,23783176365279352,23572913665361516,28864348694489528⟩,⟨2335319165310900,16908813922483272,16039416825769942,24228958137606180,11039350964248532,22442411475866420,19876141262886064,26663495896117960⟩,⟨2335314034160296,13409811215601308,15019254786813640,22262699498019372,11039345833097928,19638584100300512,19876136131735460,25033892799412844⟩,⟨4693062852,9737994366089352,12482466130770848,20492121336023636,8159097227729095,17413866158547252,17026794598087180,23288924935221596⟩,⟨4556878888,8543148871251831,12482465994586884,19509341420054048,8159097091545131,16278311552324250,17026794461903216,22520565248468992⟩,⟨4444145958,8543148758518901,12482465881853954,19509341307321120,8159096978812201,16278311439591320,17026794349170286,22520565135736064⟩,⟨3959263576,7318431781016622,7717233165913564,18501991548158480,7638078162398183,15114367622918926,15355307369048170,21732996111520824⟩,⟨2470357092,7318430292110138,6836008638889463,14154436460642510,7274358854294812,14743131093921858,14110365022827186,21579137262454228⟩]
private theorem credit : claim92 p_7_1_1_0_0 mn introIndices startCap (flat92 48544255048794672) qs92 = true := by decide +kernel
private theorem amount : price p_7_1_1_0_0 lg 48544255048794672 ≤ 111322436089288922 := by decide +kernel
theorem cert : Cert p_7_1_1_0_0 vx1 111322436089288922 := approve _ lg mn tickets _ success 48544255048794672 qs92 credit amount
theorem total : totalFee p_7_1_1_0_0 111322436089288922 ≤ 114720894437142498 := by decide +kernel
end p_7_1_1_0_0_v
namespace pk2_13_13_1_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,152574416561,465697160,183679985],
vx0,
vx0,
![18202020611,0,222393109,1696573332],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,197828056990,195333511342,196641072],
![28090957176586,897047181548,0,0],
![46780339531997,0,0,0],
vx0,
![0,186736818547,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx21
  | some i => match i.val with
    | 1 => ![720380425972,55813535393,13372966795,223247489]
    | 3 => ![1385128167495,71114331201,21672617158,148928884]
    | 4 => ![1046209498972,69780839626,17448981063,176688089]
    | 5 => vx21
    | 7 => vx21
    | 9 => ![2085257297479,124746942317,25525445085,485656194]
    | 10 => vx21
    | 12 => ![2913254307337,139062562730,35844018311,374080418]
    | 13 => vx21
    | 15 => ![2597331447859,135704532546,31906959173,395928946]
    | 16 => ![3835527516319,185585957362,47337469869,235976322]
    | 17 => ![2336905008806,129489174154,28086730587,439568254]
    | 18 => vx21
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt2,rt1,rt0,rt0,rt4,rt1,rt188,rt4,rt1,rt299,rt4,(156186146,1692900),rt4,rt0,rt2,(165918610,1581726),rt3,rt2,(67276545,4102594),(36103674,7758649),rt1,(227864650,1120017),(150608995,1756608),(156503035,1689280)] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt534,rt534,rt534,(115818486,2322490),rt534,rt534,rt534,(115818486,2322490),rt534,(54361563,5108424),(150609094,1756607),(150609094,1756607),(150608995,1756608),(156503035,1689280)],
quote90 11901 71113537241 6381427632 254193488 978808 177137567 1474538 [rt0,rt2,rt0,rt1,rt2,rt0,rt0,(223385494,1145318),rt0,rt6,rt0,rt9,rt0,rt6,rt9,rt0,rt2,rt2,rt2,(90015313,3033008),(48275867,5768182),rt0,(236465324,1071434),(156293687,1691672),(157856900,1673815)] [rt370,rt370,rt370,rt370,rt370,rt370,rt370,rt370,rt3,rt13,rt6,rt371,rt371,rt371,rt2,rt371,rt371,rt371,rt9,rt371,rt371,(156293786,1691671),(156293786,1691671),(156293687,1691672),(157856900,1673815)],
quote90 11901 69780054000 6432732361 229591800 1110261 172762129 1510788 [rt2,rt2,rt1,rt3,rt4,rt1,rt4,(194054688,1334382),rt0,rt0,(160855393,1639563),rt0,rt0,rt2,rt2,rt0,(193459248,1339315),(165408419,1587554),rt4,(78443708,3499385),(42069928,6638077),rt4,(232088499,1096157),(153400786,1724718),(157166638,1681700)] [rt273,rt273,rt273,rt273,rt273,rt273,rt273,rt273,rt273,rt273,rt273,rt372,rt372,rt372,(134957879,1979029),rt372,rt372,rt372,(134957879,1979029),rt372,rt372,(153400885,1724716),(153400885,1724716),(153400786,1724718),(157166638,1681700)],
quote90 11901 123366550277 4211176221 202924386 1260898 0 0 [rt0,rt0,rt1,rt3,rt2,rt2,rt0,rt40,rt2,rt3,rt42,rt3,rt373,rt2,rt1,rt0,rt374,rt245,rt0,rt274,rt217,rt0,rt3,rt50,rt45] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt9,rt5,rt24,rt24,rt24,rt95,rt24,rt24,rt24,rt95,rt24,rt24,rt51,rt51,rt50,rt45],
quote90 11901 123366550277 4061973469 211850218 1210478 0 0 [rt2,rt3,rt2,rt14,rt2,rt4,rt0,rt40,rt2,rt1,rt42,rt0,rt373,rt0,rt1,rt0,rt374,rt245,rt0,rt274,rt217,rt0,rt275,rt50,rt45] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt24,rt24,rt24,rt95,rt24,rt24,rt24,rt95,rt24,rt24,rt51,rt51,rt50,rt45],
quote90 11901 124746126335 4120632867 234178324 1084352 0 0 [rt2,rt1,rt2,rt0,rt0,rt4,rt0,(177259976,1473524),rt1,rt0,(147160005,1796006),rt2,(166623835,1573670),rt0,rt1,rt1,(177118447,1474696),rt2,rt1,(71817849,3834842),(38516429,7264744),rt1,rt1,(151744321,1743639),(156771396,1686215)] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,(122489266,2194372),(122489266,2194372),(122489266,2194372),rt375,rt375,rt375,(123558464,2173838),rt375,rt375,rt375,(123558464,2173838),rt375,rt375,(151744420,1743638),(151744420,1743638),(151744321,1743639),(156771396,1686215)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt0,rt0,rt0,rt2,rt4,rt3,rt40,rt14,rt1,rt42,rt0,rt373,rt1,(208594452,1228869),rt1,rt2,rt3,rt0,rt274,rt217,rt14,rt1,rt50,rt45] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt24,rt24,rt24,rt95,rt24,rt24,rt24,rt95,rt24,rt24,rt51,rt51,rt50,rt45],
quote90 11901 139061779088 2993980372 202924386 1260898 0 0 [rt0,rt1,rt1,rt0,rt0,rt0,rt2,(248916735,1001099),rt0,rt9,rt3,rt6,rt13,rt6,rt3,rt1,rt1,rt0,rt6,(100087913,2714481),(53677878,5175364),rt2,(240275167,1049913),(158811837,1662907),(158457744,1666952)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt6,rt3,rt376,rt376,rt376,rt6,rt376,rt376,rt376,rt3,rt376,rt376,(158811936,1662906),(158811936,1662906),(158811837,1662907),(158457744,1666952)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt4,rt1,rt14,rt1,rt1,(325234899,729113),rt40,rt1,rt0,rt42,(255696430,973525),rt373,rt1,rt2,rt0,rt374,rt245,rt1,rt274,rt217,rt14,rt275,rt50,rt45] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt24,rt24,rt24,rt95,rt24,rt24,rt24,rt95,rt24,rt24,rt51,rt51,rt50,rt45],
quote90 11901 135703736238 2592624896 250671290 991188 0 0 [rt2,rt2,rt0,rt0,rt3,rt0,rt2,rt1,rt2,rt44,rt2,rt0,rt1,rt3,rt3,rt3,rt0,rt2,rt1,(89301449,3057740),(47893016,5813646),rt2,(236195313,1072959),(156115221,1693710),(157814317,1674302)] [rt377,rt377,rt377,rt377,rt377,rt377,rt377,rt377,(152568810,1734221),(152568810,1734221),(152568810,1734221),rt378,rt378,rt378,(153638007,1722008),rt378,rt378,rt378,rt2,rt378,rt378,(156115320,1693709),(156115320,1693709),(156115221,1693710),(157814317,1674302)],
quote90 0 185585169990 0 250671290 991188 0 0 [rt14,rt0,rt4,rt0,rt1,rt4,rt2,rt1,rt4,rt0,rt1,rt14,rt1,rt1,rt2,rt0,rt0,rt0,rt1,(131576821,2029959),(70565617,3903220),rt4,rt4,(166684064,1572982),(160336101,1645495)] [rt379,rt379,rt379,rt379,rt379,rt379,rt379,rt379,rt0,rt0,rt2,rt380,rt380,rt380,rt0,rt380,rt380,rt380,(226370390,1128457),rt380,rt380,(166684163,1572981),(166684163,1572981),(166684064,1572982),(160336101,1645495)],
quote90 11901 129488378924 3813770901 250671290 991188 0 0 [rt13,rt3,rt6,rt9,rt0,rt1,rt3,(195046679,1326164),rt3,rt0,rt2,rt2,rt3,rt2,rt2,rt1,rt3,rt2,rt2,(78835069,3480815),(43124349,6474387),rt0,(232236527,1095321),rt830,(157283917,1680360)] [rt381,rt381,rt381,rt381,rt381,rt381,rt381,rt381,(137271202,1944183),rt3,rt3,rt535,rt535,rt535,(138340400,1928077),rt535,rt535,rt535,(138340400,1928077),rt535,(64932643,4253650),rt830,rt830,rt830,(157283917,1680360)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt3,rt2,rt0,rt4,rt1,rt4,rt1,rt40,rt14,rt0,rt42,rt1,rt2,rt1,rt1,rt0,rt374,rt245,rt0,rt274,rt217,rt1,rt275,rt50,rt45] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt24,rt24,rt24,rt95,rt24,rt24,rt24,rt95,rt24,rt24,rt51,rt51,rt50,rt45],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt2,rt0,rt1,rt4,rt1,rt4,rt40,rt4,rt1,rt42,rt1,rt3,rt4,rt0,rt4,rt2,rt245,rt2,rt274,rt217,rt4,rt275,rt50,rt45] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt24,rt24,rt24,rt95,rt24,rt24,rt24,rt95,rt24,rt24,rt51,rt51,rt50,rt45]]
private theorem success : checkAll pk2_13_13_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22559335943151184,41139219666475504,39152646772276040,51823887341490712,34825301476280384,46970113670722304,48248938654956432,54485107695288720⟩,⟨22559333713077604,35563707856917232,34627196134259316,44623890969848160,31636148207593208,41307551139283184,41998149900533392,48661873523972576⟩,⟨20977251839657776,30254598443529604,29347506042282948,37435579473203416,27711038954282488,35656214778121732,33954604002620092,40690189083280696⟩,⟨15381467426043540,28097074115131524,29347504179901572,35554630301305652,26858109383479632,33808497607870764,33954602140238716,39123772085861968⟩,⟨13905441391305440,27188814693462992,27795720517342396,34230990387058020,25302326166017876,32874666304277276,32735304145847204,37869904670683192⟩,⟨12794286854948008,26709596174827244,23662000086055640,33350715773992972,20289151172929508,30505879237179948,31069416904466868,36746166268449624⟩,⟨4839070568194090,16769381227615078,20556938559256520,31453252427748676,16273641291629010,28706589787796940,26240539949712392,34137350257671816⟩,⟨4055114279762465,13904993917673654,18688761416853996,28837120757587368,15429651363486150,25721522531037488,26240539581310272,32241379116030016⟩,⟨6376792948,12975165807151994,15762031553940860,25850694954109796,10585475401044244,23070626533910060,22479067281421820,29959193438646896⟩,⟨5693379276,11383121021853776,15762030870527188,24612821460859448,10585474717630572,21538705466095676,22479066598008148,29041385864776160⟩,⟨5593129860,11383120921604360,15762030770277772,24612821360610032,10585474617381156,21538705365846260,22479066497758732,29041385764526744⟩,⟨3399170560,9456725922063078,9439762963955842,23343999536568136,10585472423421856,19968484777876228,20025231988207140,28100631507848952⟩,⟨2138716324,9456724661608842,8406202529857256,17862925052749774,9784902571686564,19467923571907080,18191102962827496,27874123963048012⟩]
private theorem credit : claim92 pk2_13_13_1_0 mn introIndices startCap (flat92 56507940354286248) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_13_1_0 lg 56507940354286248 ≤ 101261649926443332 := by decide +kernel
theorem cert : Cert pk2_13_13_1_0 vx1 101261649926443332 := approve _ lg mn tickets _ success 56507940354286248 qs92 credit amount
theorem total : totalFee pk2_13_13_1_0 101261649926443332 ≤ 104667764758646827 := by decide +kernel
end pk2_13_13_1_0_v
namespace p_15_13_1_0_0_v
private def lg : Ledger := ⟨vx1,vx49,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,16323588823,0,298271726],
vx0,
![0,158027163603,8438504499,0],
vx0,
![0,0,0,1610890398],
![392936770245,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,855794664682,1300762890,200907462],
![27882660084172,0,194032748453,0],
vx0,
![46988636624410,245441433295,0,1648],
![0,158599623244,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx32
  | some i => match i.val with
    | 1 => ![720380497284,55813530657,13372966950,223247352]
    | 3 => ![1380316412284,71052232586,21765885328,149099280]
    | 4 => ![1040784020284,70039192470,17534601772,175709752]
    | 5 => vx32
    | 7 => ![1515229173735,101591014274,15854077806,477363321]
    | 9 => ![1515229228911,101591037260,23178658366,477363321]
    | 10 => vx32
    | 12 => ![2379443211951,112682183733,26111180786,340424417]
    | 13 => vx32
    | 15 => ![2112360776173,109064180824,22782774986,378445737]
    | 16 => ![2697980895173,122441067984,30080823221,295079737]
    | 17 => ![1888836200727,104622178538,18696429166,425123397]
    | 18 => vx32
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt3,rt0,rt2,rt0,rt0,(226368697,1128467),(111612310,2419812),rt1,rt0,(112026836,2409925),rt4,(156872389,1685061),rt1,rt0,rt0,(165612706,1585220),(142574301,1864300),rt3,(67152507,4110317),(36262305,7723403),rt4,(227817734,1120282),(150577986,1756962),(156520679,1689079)] [rt108,rt108,rt108,rt108,rt108,rt108,(77270018,3555076),(77270018,3555076),rt108,rt108,(93246021,2921078),rt536,rt536,rt536,(116327363,2312716),rt536,rt536,rt536,(116327363,2312716),rt536,(54600414,5085037),(150578085,1756961),(150578085,1756961),(150577986,1756962),(156520679,1689079)],
quote90 11901 71051447201 6383816498 250671290 991188 176933837 1476226 [rt0,rt1,rt1,rt1,rt2,rt9,rt1,(169896468,1536287),rt1,rt6,(158599588,1665331),rt9,rt0,rt2,rt9,rt1,rt0,rt0,rt6,(90146805,3028452),(48346387,5759808),rt2,(236515059,1071153),(156326560,1691296),(157864744,1673726)] [rt622,rt622,rt622,rt3,rt622,rt622,(117620589,2287879),(117620589,2287879),rt3,rt622,rt3,rt382,rt382,rt382,rt2,rt382,rt382,rt382,rt9,rt382,rt382,(156326659,1691295),(156326659,1691295),(156326560,1691296),(157864744,1673726)],
quote90 11901 70038411223 6422792268 230718381 1103897 173609853 1503764 [rt0,rt0,rt1,rt1,rt0,(232572517,1093423),rt1,(140512550,1895357),rt0,rt0,(134638227,1983844),rt1,rt0,rt2,rt2,rt1,rt0,rt2,rt4,(78554246,3494140),(42129210,6628210),rt4,(232130309,1095921),(153428421,1724402),(157173232,1681625)] [rt383,rt383,rt383,rt383,rt383,rt383,(97277876,2795964),(97277876,2795964),rt383,rt383,(112066711,2408974),rt384,rt384,rt384,(135148053,1976165),rt384,rt384,rt384,(135148053,1976165),rt384,rt384,(153428519,1724401),(153428519,1724401),(153428421,1724402),(157173232,1681625)],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt1,rt2,rt1,rt1,rt0,rt6,rt6,rt293,rt3,rt9,rt204,rt2,rt373,rt3,rt0,rt0,rt374,rt245,rt0,rt274,rt217,rt3,rt1,rt50,rt45] [rt21,rt21,rt21,rt21,rt21,rt21,rt294,rt294,rt21,rt21,rt537,rt24,rt24,rt24,rt95,rt24,rt24,rt24,rt95,rt24,rt24,rt51,rt51,rt50,rt45],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt2,rt1,rt0,rt4,rt0,rt2,(223296816,1145819),(110097702,2455936),rt1,rt2,rt204,rt4,rt373,rt1,rt1,rt4,(164139033,1602054),rt245,rt1,(66554963,4147521),rt217,rt4,(227591720,1121558),(150428600,1758669),rt45] [rt21,rt21,rt21,rt21,rt21,rt21,(76221443,3604831),(76221443,3604831),rt21,rt21,rt537,rt24,rt24,rt24,rt95,rt24,rt24,rt24,rt95,rt24,rt24,(150428699,1758668),(150428699,1758668),(150428600,1758669),rt45],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt2,rt0,rt0,rt1,rt1,rt1,(160962844,1638336),rt0,rt2,rt204,rt1,rt373,rt1,rt0,rt2,(213629441,1200428),rt245,rt4,(86622307,3152685),rt217,rt1,(235181959,1078683),(155445436,1701361),rt45] [rt21,rt21,rt21,rt21,rt21,rt21,(88998853,3068224),(88998853,3068224),rt21,rt21,rt537,rt24,rt24,rt24,rt95,rt24,rt24,rt24,rt95,rt24,rt24,(155445535,1701360),(155445535,1701360),(155445436,1701361),rt45],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt0,rt2,rt0,rt0,(176336329,1481176),rt0,rt293,rt4,rt829,rt204,rt2,rt3,rt4,(208594452,1228869),rt0,rt374,rt245,rt2,rt274,rt217,rt4,rt1,rt50,rt45] [rt21,rt21,rt21,rt21,rt21,rt21,rt294,rt294,rt21,rt21,rt537,rt24,rt24,rt24,rt95,rt24,rt24,rt24,rt95,rt24,rt24,rt51,rt51,rt50,rt45],
quote90 11901 112681386297 4150877855 239552041 1053998 0 0 [rt4,rt1,rt1,rt2,rt0,rt9,rt1,rt0,rt1,rt13,(167921184,1558850),rt3,rt2,rt3,rt6,rt0,rt0,rt0,rt9,(94656614,2872207),(50765032,5479326),rt0,(238220842,1061517),(157454013,1678417),(158133760,1670653)] [rt623,rt623,rt623,rt623,rt623,rt623,(125534437,2135888),(125534437,2135888),(146897344,1799181),(146897344,1799181),rt6,rt385,rt385,rt385,rt6,rt385,rt385,rt385,rt9,rt385,rt385,(157454112,1678416),(157454112,1678416),(157454013,1678417),(158133760,1670653)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt4,rt0,rt4,rt1,(176336329,1481176),(216074136,1186619),rt293,rt4,rt2,rt204,(255696430,973525),rt2,rt0,rt0,rt1,rt2,rt245,rt0,rt274,rt217,rt4,rt1,rt50,rt45] [rt21,rt21,rt21,rt21,rt21,rt21,rt294,rt294,rt21,rt21,rt537,rt24,rt24,rt24,rt95,rt24,rt24,rt24,rt95,rt24,rt24,rt51,rt51,rt50,rt45],
quote90 11901 109063385288 3865056997 202924386 1260898 0 0 [rt1,rt0,rt3,rt0,rt0,rt44,rt6,rt2,rt3,rt9,rt2,rt2,rt2,rt9,rt2,rt6,rt1,rt0,rt0,(85537695,3196933),(45874486,6075762),rt1,(234771717,1081000),(155174283,1704459),(157589804,1676866)] [rt624,rt624,rt624,rt624,rt624,rt624,(109532486,2469416),(109532486,2469416),rt3,rt13,(124081339,2163795),rt386,rt386,rt386,(147162681,1795976),rt386,rt386,rt386,rt2,rt386,rt386,(155174382,1704458),(155174382,1704458),(155174283,1704459),(157589804,1676866)],
quote90 0 122440276154 0 202924386 1260898 0 0 [rt4,rt3,rt1,rt2,rt4,rt0,rt1,(208894547,1227174),rt4,rt0,rt2,rt14,rt3,rt4,rt2,rt2,rt0,rt1,rt0,(105532349,2564821),(56597770,4901601),rt4,(242334461,1038280),(160172946,1647359),(158782513,1663242)] [rt387,rt387,rt387,rt387,rt387,rt387,(144619259,1833497),(144619259,1833497),rt387,rt387,(158481008,1666686),rt388,rt388,rt388,rt0,rt388,rt388,rt388,(181562350,1437879),rt388,rt388,(160173045,1647358),(160173045,1647358),(160172946,1647359),(158782513,1663242)],
quote90 11901 104621385637 4830153270 171526798 1521022 0 0 [rt6,rt6,rt6,rt0,rt3,rt3,rt0,rt9,rt2,rt0,rt6,rt2,rt9,rt1,rt3,rt0,rt3,rt6,rt13,(74342226,3696999),(41781530,6686081),rt1,rt1,(152375416,1736430),(157134560,1682066)] [rt625,rt625,rt625,rt625,rt625,rt625,(89886593,3037467),(89886593,3037467),(116609221,2307303),(116609221,2307303),(110951372,2435575),rt538,rt538,rt538,(130456326,2046838),rt538,rt538,rt538,(130456326,2046838),rt538,(62910750,4396034),(152375515,1736429),(152375515,1736429),(152375416,1736430),(157134560,1682066)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt1,rt1,(269144973,926257),rt0,rt0,rt1,rt293,rt14,rt829,rt204,rt4,rt2,rt4,(208594452,1228869),rt0,rt374,rt245,rt0,rt274,rt217,rt4,rt1,rt50,rt45] [rt21,rt21,rt21,rt21,rt21,rt21,rt294,rt294,rt21,rt21,rt537,rt24,rt24,rt24,rt95,rt24,rt24,rt24,rt95,rt24,rt24,rt51,rt51,rt50,rt45],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt0,rt2,rt0,rt0,rt0,rt2,rt293,rt4,rt829,rt204,rt4,rt373,rt4,rt2,rt2,rt374,rt245,rt2,rt274,rt217,rt4,rt1,rt50,rt45] [rt21,rt21,rt21,rt21,rt21,rt21,rt294,rt294,rt21,rt21,rt537,rt24,rt24,rt24,rt95,rt24,rt24,rt24,rt95,rt24,rt24,rt51,rt51,rt50,rt45]]
private theorem success : checkAll p_15_13_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨14595645084999082,33175528808323400,31188955914123936,43860196483338616,26861610618128284,39006422812570200,40285247796804336,46521416837136616⟩,⟨14595643043368622,27600017187208252,26663505464550332,36660200300139184,23672457537884232,33343860469574196,34034459230824408,40698182854263584⟩,⟨14595641801891986,23611431239861584,21383814413806696,29471887844727172,19747347325806252,27692523149645496,25990912374143848,32726497454804452⟩,⟨13089786025208680,21514734159102072,21383812551179648,27590938672583736,19747345463179204,25844805979148860,25990910511516800,31160080457140052⟩,⟨11431593278559492,20890857904146600,20462252228892428,26454835104818128,18998634200883264,25086527454206408,24938908366589952,29925894226630344⟩,⟨9393265836080382,20403024210337252,18697879854692700,25759334341560676,14766071060219114,23783177511367604,23572914811449784,28864349840577800⟩,⟨5087619022680024,16039220994965818,16039415872246272,24228957184082500,11141271641191062,22323323288920856,19876140309362384,26663494942594288⟩,⟨2950558567786189,13409813513951204,14865446526344578,22262701796369296,11039348131447860,19638586398650456,19876138430085384,25033895097762772⟩,⟨7061763616,9737996734790116,12482468499471616,20492123704724396,7795942903665920,17533932576692418,17026796966787946,23288927303922368⟩,⟨4923503168,8543149237876111,12482466361211168,19509341786678328,7795940765405472,16339085079778414,17026794828527498,22520565615093272⟩,⟨4666775466,8543148981148409,12482466104483466,19509341529950624,7795940508677770,16339084823050712,17026794571799796,22520565358365568⟩,⟨3295190212,7318431116943258,7717232501840200,18501990884085116,7638077498324819,15114366958845562,15355306704974806,21732995447447460⟩,⟨2139107280,7318429960860326,6836008307639651,14154436129392698,7274358523045000,14743130762672046,14110364691577374,21579136931204416⟩]
private theorem credit : claim92 p_15_13_1_0_0 mn introIndices startCap (flat92 48544249009868952) qs92 = true := by decide +kernel
private theorem amount : price p_15_13_1_0_0 lg 48544249009868952 ≤ 90821697327216092 := by decide +kernel
theorem cert : Cert p_15_13_1_0_0 vx1 90821697327216092 := approve _ lg mn tickets _ success 48544249009868952 qs92 credit amount
theorem total : totalFee p_15_13_1_0_0 90821697327216092 ≤ 94220155675069668 := by decide +kernel
end p_15_13_1_0_0_v
namespace pk1_12_12_12_0_v
private def lg : Ledger := ⟨vx1,![1567778436688,59223334966,4718754320,181618299],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,247878948],
vx0,
vx0,
![0,0,8294039569,0],
![0,106383734692,0,1491871599],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,886946825374,176635008280,0],
![71128911279210,0,0,659999734],
vx0,
![0,256840395946,0,2174],
![0,184015517636,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx22
  | some i => match i.val with
    | 1 => ![720380379152,55813551367,13372966924,223247555]
    | 3 => ![969421958102,63363076951,29588069979,178786715]
    | 4 => ![720380379152,63311967100,22590801324,220304955]
    | 5 => vx22
    | 7 => vx22
    | 9 => ![2415368564790,115695083322,26669796439,378905690]
    | 10 => vx22
    | 12 => ![2811907529790,119758409418,32405679459,323059590]
    | 13 => vx22
    | 15 => ![2388924796020,115461259451,28358105606,382921230]
    | 16 => ![3084423939216,169775417924,43494978059,291652770]
    | 17 => ![2614879540790,117461398058,30682814941,348609150]
    | 18 => vx22
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt1,rt0,rt1,rt3,rt0,(125636893,2133920),rt3,rt2,rt2,rt1,rt2,rt0,(231454003,1099741),rt0,(178282131,1465055),(164734255,1595255),rt0,(72289699,3809077),(41898461,6666618),rt4,rt78,rt30,rt22] [rt38,rt38,rt38,rt38,rt38,rt38,rt831,rt831,rt38,rt38,(126854556,2110534),rt205,rt205,rt205,(126854556,2110534),rt205,rt205,rt205,(126854556,2110534),rt205,(84998469,3218932),rt63,rt63,rt30,rt22],
quote90 11901 63362177187 6679655173 202924386 1260898 150507815 1757764 [rt0,rt3,rt0,rt0,rt0,rt0,rt0,rt2,rt0,rt6,rt2,rt6,(200982275,1276988),rt6,rt44,rt0,rt0,rt2,rt6,(116714638,2305279),(46458657,5999866),rt1,rt0,(150161325,1761722),(150032813,1763190)] [rt539,rt539,rt539,rt539,rt539,rt539,(131388909,2032790),(131388909,2032790),rt539,rt9,rt9,rt389,rt389,rt389,rt3,rt389,rt389,rt389,rt2,rt389,rt389,(150161424,1761721),(150161424,1761721),(150161325,1761722),(150032813,1763190)],
quote90 11901 63311183373 6681617120 175960032 1484294 123734175 2170463 [rt2,rt1,rt0,rt0,rt3,rt1,rt0,(189649633,1370877),rt0,rt4,rt3,rt0,rt2,rt0,rt0,rt0,rt0,(164734255,1595255),rt14,(97544040,2788246),(41898461,6666618),rt1,(219936290,1164802),(145368675,1822208),rt22] [rt38,rt38,rt38,rt38,rt38,rt38,(131295878,2034191),(131295878,2034191),rt38,rt38,rt0,rt540,rt540,rt540,rt0,rt540,rt540,rt540,rt0,rt540,(84998469,3218932),(145368774,1822206),(145368774,1822206),(145368675,1822208),rt22],
quote90 11901 115181155827 4536324350 168479435 1552474 0 0 [rt3,rt1,rt0,rt2,rt2,rt2,rt3,rt626,rt2,rt6,rt3,rt9,rt0,rt3,rt1,rt2,rt2,rt2,rt2,rt627,rt628,rt0,(210666560,1217165),rt246,rt247] [rt49,rt49,rt49,rt49,rt49,rt49,rt248,rt248,rt9,rt49,rt136,rt55,rt55,rt55,rt6,rt55,rt55,rt55,rt136,rt55,rt629,rt249,rt249,rt246,rt247],
quote90 11901 115181155827 4396661778 168479435 1552474 0 0 [rt0,rt0,rt2,rt4,rt1,rt832,rt4,rt626,rt0,rt2,rt3,rt0,(183985195,1417806),rt0,rt0,rt0,(180123652,1449799),rt833,rt0,rt627,rt628,rt1,rt1,rt246,rt247] [rt49,rt49,rt49,rt49,rt49,rt49,rt248,rt248,rt49,rt49,rt136,rt55,rt55,rt55,rt136,rt55,rt55,rt55,rt136,rt55,rt629,rt249,rt249,rt246,rt247],
quote90 11901 115694287710 4482699110 244676960 1025048 0 0 [rt2,rt2,rt0,rt2,rt0,rt4,rt0,(185206860,1407685),rt1,rt4,rt0,rt0,(191331468,1356944),rt0,rt2,rt0,rt1,(173892617,1501422),rt1,(95791275,2839071),(44227796,6308309),rt4,rt1,(144930484,1828808),(149784683,1766024)] [rt390,rt390,rt390,rt390,rt390,rt390,(117730790,2285763),(117730790,2285763),rt390,rt390,(168095303,1556862),rt541,rt541,rt541,rt2,rt541,rt541,rt541,rt2,rt541,(89723939,3043102),(144930583,1828807),(144930583,1828807),(144930484,1828808),(149784683,1766024)],
quote90 11901 115181155827 4798987772 168479435 1552474 0 0 [rt2,rt0,rt1,rt3,rt0,rt1,rt2,rt626,rt0,rt0,rt2,rt2,rt0,rt1,rt834,rt2,rt0,rt833,rt1,rt627,rt628,rt4,(210666560,1217165),rt246,rt247] [rt49,rt49,rt49,rt49,rt49,rt49,rt248,rt248,rt49,rt49,rt136,rt55,rt55,rt55,rt136,rt55,rt55,rt55,rt136,rt55,rt629,rt249,rt249,rt246,rt247],
quote90 11901 119757610072 3840553989 250671290 991188 0 0 [rt2,rt1,rt0,rt1,rt0,rt1,rt3,rt0,rt2,rt9,rt3,rt6,rt6,rt3,rt3,rt1,rt1,rt0,rt2,(111506023,2422347),(51488820,5401099),rt0,rt3,(148859171,1776597),(150592298,1756799)] [rt630,rt630,rt630,rt630,rt630,rt630,(125924120,2128403),(125924120,2128403),rt6,rt6,rt3,rt542,rt542,rt542,rt13,rt542,rt542,rt542,rt2,rt542,(104454214,2590535),(148859270,1776595),(148859270,1776595),(148859171,1776597),(150592298,1756799)],
quote90 11901 115181155827 4798987772 168479435 1552474 0 0 [rt0,rt4,rt0,rt1,rt1,rt832,(258651584,963139),rt626,rt0,rt0,rt2,rt1,rt0,rt1,rt834,rt2,rt2,rt2,rt0,rt627,rt628,rt1,rt1,rt246,rt247] [rt49,rt49,rt49,rt49,rt49,rt49,rt248,rt248,rt49,rt49,rt136,rt55,rt55,rt55,rt136,rt55,rt55,rt55,rt136,rt55,rt629,rt249,rt249,rt246,rt247],
quote90 11901 115460175432 3559524944 260166037 957816 0 0 [rt1,rt2,rt2,rt1,rt0,rt1,rt6,(196931231,1310551),rt9,rt3,(168590316,1551207),rt2,(189236754,1374298),rt3,rt0,rt6,rt0,rt0,rt2,(100416780,2704945),(43743586,6379166),rt0,(221022870,1158664),(146086860,1811390),(149730826,1766640)] [rt6,rt6,rt6,rt6,rt6,rt6,(117258723,2294829),(117258723,2294829),rt6,rt6,rt2,rt543,rt543,rt543,rt3,rt543,rt543,rt543,rt6,rt543,(88741633,3077135),(146086959,1811388),(146086959,1811388),(146086860,1811390),(149730826,1766640)],
quote90 0 169774629287 0 250671290 991188 0 0 [rt4,rt0,rt4,rt2,rt4,rt0,rt0,(302048397,810608),rt0,rt2,rt0,rt4,rt1,rt1,rt1,rt0,rt2,rt2,rt1,(141887662,1874644),(56478867,4912093),rt4,(236708748,1070059),(156454581,1689834),(151147321,1750459)] [rt391,rt391,rt391,rt391,rt391,rt391,(209110407,1225955),(209110407,1225955),rt391,rt391,rt1,rt392,rt392,rt392,rt1,rt392,rt392,rt392,rt1,rt392,rt392,(156454680,1689833),(156454680,1689833),(156454581,1689834),(151147321,1750459)],
quote90 11901 117460607735 4305378971 250671290 991188 0 0 [rt3,rt3,rt6,rt3,rt1,rt3,rt3,rt0,rt0,rt1,rt2,rt2,rt2,rt0,rt2,rt0,rt6,rt9,rt13,(106785847,2534924),rt23,rt1,rt1,(147679127,1790076),(150191019,1761383)] [rt393,rt393,rt393,rt393,rt393,rt393,(121292418,2217359),(121292418,2217359),rt393,rt393,rt0,rt544,rt544,rt544,(187388661,1389609),rt544,rt544,rt544,rt3,rt544,(97135196,2800101),rt2,rt2,(147679127,1790076),(150191019,1761383)],
quote90 11901 115181155827 4798987772 168479435 1552474 0 0 [rt1,rt2,rt0,rt4,rt0,rt832,rt1,rt626,rt2,rt0,(163911722,1604651),rt1,rt0,rt0,rt834,rt2,rt2,rt833,(263943560,944539),rt627,rt628,rt4,(210666560,1217165),rt246,rt247] [rt49,rt49,rt49,rt49,rt49,rt49,rt248,rt248,rt49,rt49,rt136,rt55,rt55,rt55,rt136,rt55,rt55,rt55,rt136,rt55,rt629,rt249,rt249,rt246,rt247],
quote90 11901 115181155827 4798987772 168479435 1552474 0 0 [rt1,rt0,rt0,rt1,rt0,rt832,rt0,rt626,rt0,rt1,rt3,rt4,rt0,rt0,rt834,rt0,(180123652,1449799),rt833,rt2,rt627,rt628,rt14,rt1,rt246,rt247] [rt49,rt49,rt49,rt49,rt49,rt49,rt248,rt248,rt49,rt49,rt136,rt55,rt55,rt55,rt136,rt55,rt55,rt55,rt136,rt55,rt629,rt249,rt249,rt246,rt247]]
private theorem success : checkAll pk1_12_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨35137231434797740,53717115158122056,51730542263922600,64401782833137264,47403196967926944,59548009162368864,60826834146602992,67063003186935280⟩,⟨35137223285865092,48141597429704720,47205085707046800,57201780542635656,44214037780380696,53885440712070664,54576039473320872,61239763096760064⟩,⟨33520743036888264,41597590572116896,41925395776574680,50013469207495160,40288928688574232,48234104512413472,46532493736911832,53268078817572432⟩,⟨27945844025073536,39719251308467928,41925393149025392,48132519270429480,38721521362507840,46386386576994592,46532491109362544,51701661054985800⟩,⟨26304356923933988,38878291129406144,40372107397068560,46710166216990400,37127745925437880,45341707791486000,45234416369353008,50435476617422864⟩,⟨23135833243762968,38184745382442984,38613637940131880,45731181183247512,32480101747314444,42613599473027656,43502178842230704,49277271060855328⟩,⟨18933979796274000,32714591277183388,34191407727253868,43575056369102184,28757918138319792,40331910605334976,38903224027495568,46479645011116544⟩,⟨18933978103178352,29405957923170104,32457539173381560,41322104069688640,27940159396710000,37553071560018896,38903222334399920,44660595855752928⟩,⟨13684492560,13367155676459890,29752826788989700,38938874670033704,16047067253520596,29665652775039628,35372574425064356,42412126180827744⟩,⟨7732524344,11727009602777890,29752820837021484,37811746278673584,16047061301552380,27994654734541468,35372568473096140,41548371547170760⟩,⟨7601624640,11727009471878186,29752820706121780,37811746147773880,16047061170652676,27994654603641764,35372568342196436,41548371416271056⟩,⟨7398630752,10045865644127672,14963502917350072,36656445444403288,16047060967658788,26281887509904688,31010556486378108,40663028814546192⟩,⟨7294296136,10045865539793056,14963502813015456,25009361058512372,15282915455275216,25508743507199736,30246410973994540,40472239025919056⟩]
private theorem credit : claim92 pk1_12_12_12_0 mn introIndices startCap (flat92 69085838723286768) qs92 = true := by decide +kernel
private theorem amount : price pk1_12_12_12_0 lg 69085838723286768 ≤ 109738410238157747 := by decide +kernel
theorem cert : Cert pk1_12_12_12_0 vx1 109738410238157747 := approve _ lg mn tickets _ success 69085838723286768 qs92 credit amount
theorem total : totalFee pk1_12_12_12_0 109738410238157747 ≤ 113467106606788771 := by decide +kernel
end pk1_12_12_12_0_v
namespace pk1_14_12_12_0_v
private def lg : Ledger := ⟨vx1,vx49,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,284356559],
vx0,
![0,32396333603,0,0],
vx0,
![0,0,10313579473,1405159523],
![0,87038310308,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![32837645206,877559729947,2986845602,620844068],
![26491379854250,0,173648162678,41748774],
![45305432312555,265786176222,0,2174],
vx0,
![0,171405923567,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx23
  | some i => match i.val with
    | 1 => ![720380379527,55813834746,13372966924,223247554]
    | 3 => ![1298610944100,69997957401,23349573199,151993940]
    | 4 => ![998537379785,69399555887,18201280734,153636907]
    | 5 => vx23
    | 7 => vx23
    | 9 => ![1706058732446,102652633496,23368794383,426871918]
    | 10 => vx23
    | 12 => ![2386001945990,114795300306,28695356439,294279230]
    | 13 => vx23
    | 15 => ![2224440241989,111402941676,24600404557,318707125]
    | 16 => ![2772480328120,145079623180,36237752117,249944126]
    | 17 => ![2285797715810,112683291056,27177603267,309348534]
    | 18 => vx23
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt2,rt0,rt0,rt3,rt0,rt1,(111612310,2419812),rt0,rt0,(112026836,2409925),rt1,(125746219,2131820),rt2,rt1,rt2,rt0,(114285116,2356065),rt2,(72289699,3809077),rt138,rt14,rt78,rt30,rt22] [rt108,rt108,rt108,rt108,rt108,rt108,(77270039,3555075),(77270039,3555075),rt108,rt108,(125945753,2127988),rt205,rt205,rt205,(125945753,2127988),rt205,rt205,rt205,(125945753,2127988),rt205,rt139,rt63,rt63,rt30,rt22],
quote90 11901 69997165431 6424379168 202924386 1260898 173474517 1504886 [rt2,rt2,rt2,rt1,rt2,rt13,rt1,rt2,rt1,rt9,(152833509,1731198),rt3,(171550287,1520828),rt3,rt3,rt1,rt2,rt2,rt2,(99622866,2727966),(40256508,6944249),rt3,rt2,(145888382,1814379),(150703259,1755531)] [rt394,rt394,rt394,rt394,rt394,rt394,(118689197,2267356),(118689197,2267356),rt394,rt394,rt3,rt545,rt545,rt545,rt3,rt545,rt545,rt545,rt3,rt545,(81667476,3354825),(145888481,1814378),(145888481,1814378),(145888382,1814379),(150703259,1755531)],
quote90 11901 69398769912 6447401969 239490478 1054345 171511056 1521153 [rt1,rt3,rt0,rt0,rt0,rt0,rt2,(145142268,1825618),rt2,(213697282,1200045),(131656829,2028754),rt2,rt3,rt1,rt0,rt1,rt0,(134310818,1988776),(309050183,785999),(85517956,3197738),(34761863,8063711),rt4,(215387564,1190497),(142362154,1867496),(150092111,1762513)] [rt6,rt6,rt6,rt6,rt6,rt6,(100483087,2703023),(100483087,2703023),rt6,rt6,(148014699,1786243),rt546,rt546,rt546,(148014699,1786243),rt546,rt546,rt546,(148014699,1786243),rt546,(70520613,3905677),(142362253,1867495),(142362253,1867495),(142362154,1867496),(150092111,1762513)],
quote90 11901 102374920065 5045025991 152672610 1733036 0 0 [rt1,rt1,rt0,rt0,rt0,rt9,rt2,rt631,rt6,rt9,rt632,rt13,rt633,rt3,rt0,rt2,rt2,rt634,rt0,rt635,rt636,rt2,rt637,rt250,rt251] [rt47,rt47,rt47,rt47,rt47,rt47,rt252,rt252,rt47,rt47,rt186,rt56,rt56,rt56,rt6,rt56,rt56,rt56,rt3,rt56,rt638,rt253,rt253,rt250,rt251],
quote90 11901 102374920065 4920289250 152672610 1733036 0 0 [rt0,rt1,rt0,rt4,rt1,rt3,(234384768,1083186),rt631,rt2,rt0,rt632,rt2,rt633,rt2,rt1,rt0,rt2,rt634,rt0,rt635,rt636,rt4,rt637,rt250,rt251] [rt47,rt47,rt47,rt47,rt47,rt47,rt252,rt252,rt47,rt47,rt186,rt56,rt56,rt56,rt186,rt56,rt56,rt56,rt3,rt56,rt638,rt253,rt253,rt250,rt251],
quote90 11901 102651815961 5004387460 214392539 1196117 0 0 [rt0,rt1,rt1,rt1,rt2,rt1,rt3,(162283236,1623253),rt0,(195424824,1323031),(120399344,2234511),rt1,(135144068,1976225),rt0,rt2,rt2,(227583573,1121605),(122826401,2187897),rt1,(85431082,3201282),(31840920,8815033),rt4,rt0,(144052770,1842030),(149767226,1766224)] [rt9,rt9,rt9,rt9,rt9,rt9,(82104455,3336997),(82104455,3336997),(105325269,2569760),(105325269,2569760),(135358514,1972994),rt547,rt547,rt547,(135358514,1972994),rt547,rt547,rt547,(135358514,1972994),rt547,(64594961,4277430),(144052869,1842028),(144052869,1842028),(144052770,1842030),(149767226,1766224)],
quote90 11901 102374920065 5279618403 152672610 1733036 0 0 [rt0,rt0,rt0,rt1,rt0,rt0,rt2,rt631,rt0,rt2,rt632,rt0,rt633,rt2,(236446468,1071540),rt1,(182127679,1433196),rt634,rt0,rt635,rt636,rt1,rt637,rt250,rt251] [rt47,rt47,rt47,rt47,rt47,rt47,rt252,rt252,rt47,rt47,rt186,rt56,rt56,rt56,rt186,rt56,rt56,rt56,rt186,rt56,rt638,rt253,rt253,rt250,rt251],
quote90 11901 114794511773 4058207911 250671290 991188 0 0 [rt1,rt2,rt3,rt2,rt2,rt6,rt0,(199273250,1291147),rt2,rt3,(168384046,1553563),rt9,rt6,rt6,rt2,rt0,rt2,rt0,rt0,(106873741,2532828),(44291356,6299309),rt1,rt2,(147701100,1789825),(151152039,1750405)] [rt395,rt395,rt395,rt395,rt395,rt395,(115916472,2320608),(115916472,2320608),rt395,rt395,rt6,rt548,rt548,rt548,rt3,rt548,rt548,rt548,rt9,rt548,(89852881,3038635),(147701199,1789824),(147701199,1789824),(147701100,1789825),(151152039,1750405)],
quote90 11901 102374920065 5279618403 152672610 1733036 0 0 [rt0,rt1,rt2,rt1,rt1,rt3,(234384768,1083186),rt631,rt2,rt2,rt632,rt4,rt633,rt1,(236446468,1071540),rt1,rt0,rt634,rt1,rt635,rt636,rt4,rt637,rt250,rt251] [rt47,rt47,rt47,rt47,rt47,rt47,rt252,rt252,rt47,rt47,rt186,rt56,rt56,rt56,rt186,rt56,rt56,rt56,rt186,rt56,rt638,rt253,rt253,rt250,rt251],
quote90 11901 111402149894 3753349791 202924386 1260898 0 0 [rt0,rt2,rt0,rt3,rt1,rt3,rt6,rt0,rt9,rt6,(156982372,1683805),rt2,(176207241,1482246),rt3,rt0,rt2,rt1,(160146883,1647657),rt0,(95654694,2843031),(41333000,6760739),rt3,(219221667,1168839),(144896339,1829323),(150822993,1754164)] [rt549,rt549,rt549,rt549,rt549,rt549,(108260031,2499765),(108260031,2499765),rt6,rt549,rt9,rt550,rt550,rt550,rt9,rt550,rt550,rt550,rt9,rt550,(83851331,3265731),(144896437,1829321),(144896437,1829321),(144896339,1829323),(150822993,1754164)],
quote90 0 145078830755 0 250671290 991188 0 0 [rt14,rt1,rt1,rt4,rt1,rt0,rt1,rt4,rt0,rt0,rt0,rt4,rt0,rt2,rt0,rt0,rt1,(199602614,1288419),rt0,(127537837,2097411),(51368159,5414140),rt4,(231281094,1100718),(152867125,1730814),(151939164,1741414)] [rt396,rt396,rt396,rt396,rt396,rt396,rt0,rt0,rt396,rt396,rt1,rt551,rt551,rt551,(219968289,1164621),rt551,rt551,rt551,rt0,rt551,(104209433,2596373),(152867223,1730812),(152867223,1730812),(152867125,1730814),(151939164,1741414)],
quote90 11901 112682497152 4500673484 249335739 998732 0 0 [rt3,rt13,rt2,rt0,rt0,rt0,rt1,rt13,rt0,rt0,rt3,rt1,rt6,rt1,rt6,rt1,rt3,rt6,rt44,(102715513,2638289),(42456517,6577081),rt0,(221892339,1153753),(146661543,1802733),rt22] [rt397,rt397,rt397,rt397,rt397,rt397,(111187269,2429949),(111187269,2429949),rt397,rt397,rt0,rt552,rt552,rt552,rt3,rt552,rt552,rt552,rt2,rt552,(86130584,3172745),(146661642,1802731),(146661642,1802731),(146661543,1802733),rt22],
quote90 11901 102374920065 5279618403 152672610 1733036 0 0 [rt0,rt0,rt1,rt4,rt0,rt0,(234384768,1083186),rt631,rt0,(188274153,1382273),rt632,rt0,rt633,rt0,(236446468,1071540),rt2,rt3,rt634,rt4,rt635,rt636,rt4,rt637,rt250,rt251] [rt47,rt47,rt47,rt47,rt47,rt47,rt252,rt252,rt47,rt47,rt186,rt56,rt56,rt56,rt186,rt56,rt56,rt56,rt186,rt56,rt638,rt253,rt253,rt250,rt251],
quote90 11901 102374920065 5279618403 152672610 1733036 0 0 [rt3,rt2,rt0,rt0,rt1,rt0,rt0,rt631,rt2,rt0,rt632,rt1,rt633,rt1,rt1,rt0,(182127679,1433196),rt634,rt1,rt635,rt636,rt1,rt637,rt250,rt251] [rt47,rt47,rt47,rt47,rt47,rt47,rt252,rt252,rt47,rt47,rt186,rt56,rt56,rt56,rt186,rt56,rt56,rt56,rt186,rt56,rt638,rt253,rt253,rt250,rt251]]
private theorem success : checkAll pk1_14_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23696203709122688,42276087432447008,40289514538247544,52960755107462216,35962169242251892,48106981436693808,49385806420927944,55621975461260224⟩,⟨23696201729098560,36700575872938192,35764064150280272,45760758985869120,32773016223614168,42444419155304128,43135017916554344,49798741539993536⟩,⟨23696201530851648,32233855972040940,30484374142766360,38572447573686832,28847907054765912,36793082878605160,35091472103103508,41827057183764104⟩,⟨21174452170005764,30248351903206060,30484371106766200,36691497228170280,28847904018765752,34945364534735408,35091469067103348,40260639012726592⟩,⟨19646161152482188,29600213298250360,29449932759621268,35509470959284984,27754055570746524,34159141914384740,34005056884040048,39023171576834608⟩,⟨15354980682385024,29005851653806068,28224461039039368,34770813481966140,23507745435540616,32678808475788772,32582755756451724,37947942712496200⟩,⟨13162757512414870,23899778279747248,24547460586624744,33123675466264164,19617550424017612,31163531550585260,28709318067413392,35661576956650752⟩,⟨11169772542852926,21321891552019124,23192388893173744,31064583625324788,19617549801266724,28391418909101348,28709317444662504,33992385971215836⟩,⟨8735032184,11904961552571484,20787865256877768,29116044844431840,14803165239580648,22348967309583344,25717290801121972,32149856164074724⟩,⟨7028199768,10444229438679032,20787863550045352,28094180611519172,14803163532748232,21423100318088020,25717289094289556,31360582633567120⟩,⟨6904314132,10444229314793396,20787863426159716,28094180487633536,14803163408862596,21423100194202384,25717288970403920,31360582509681484⟩,⟨6725126840,8946980468369565,10459511630397074,27046771219213988,11355875151345340,20474088098235612,21815380056615572,30551578711227128⟩,⟨6619725984,8946980362968709,10459511524996218,19406485268238944,10815119406600746,19925178105698276,21274624311870976,30384683010968504⟩]
private theorem credit : claim92 pk1_14_12_12_0 mn introIndices startCap (flat92 57644865676211136) qs92 = true := by decide +kernel
private theorem amount : price pk1_14_12_12_0 lg 57644865676211136 ≤ 95682881927130939 := by decide +kernel
theorem cert : Cert pk1_14_12_12_0 vx1 95682881927130939 := approve _ lg mn tickets _ success 57644865676211136 qs92 credit amount
theorem total : totalFee pk1_14_12_12_0 95682881927130939 ≤ 99217865256458923 := by decide +kernel
end pk1_14_12_12_0_v
namespace pk2_13_13_13_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,9588550622,540076208,167234079],
vx0,
![0,115215503270,0,1904797072],
![10247365586,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![331300261463,314147112087,181378510663,137047673],
![51952656867971,556035567196,0,37639426],
![0,0,0,2174],
![0,439199740472,0,0],
![19844155298834,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1282308836146,108692987090,21161566392,554659362]
  | some i => match i.val with
    | 1 => ![720380386672,55813538277,13372966862,223248023]
    | 3 => ![1305883058491,70091786353,23208622051,151736289]
    | 4 => ![1005908746935,69785424526,18084955089,152577417]
    | 5 => vx39
    | 7 => vx39
    | 9 => ![1310020577434,108586635130,24360319637,556381394]
    | 10 => vx39
    | 12 => ![2431400319947,131113375556,40456412342,374080418]
    | 13 => vx39
    | 15 => ![2256640554647,121350155317,37522110182,429887235]
    | 16 => ![3675752895330,197488346310,61349701139,206168050]
    | 17 => ![1768545750035,109512036850,25376258899,541398530]
    | 18 => ![1317824404911,109078289440,21376703102,548426273]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt1,rt2,rt1,rt0,rt1,rt300,rt2,rt3,rt317,rt1,(103420006,2617861),rt1,(192249747,1349336),rt3,(148084259,1785448),(93993820,2895170),rt2,(60045082,4612688),(29972797,9373126),rt0,rt1,(139242910,1914482),(149559442,1768597)] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt112,rt112,rt112,rt579,rt112,rt112,rt112,rt579,rt112,(60805141,4552581),(139243009,1914481),(139243009,1914481),(139242910,1914482),(149559442,1768597)],
quote90 11901 70090998062 6420769030 202924386 1260898 173782402 1502335 [rt0,rt2,rt0,rt0,rt3,rt1,rt2,(216750321,1182799),rt1,rt0,(132733186,2012541),rt13,rt2,rt6,rt6,rt2,rt2,(136146624,1961123),rt6,(86992083,3137750),(40693929,6867112),rt0,rt0,(145979660,1813004),(150751912,1754976)] [rt99,rt99,rt99,rt99,rt99,rt99,rt99,rt99,rt6,rt9,rt3,rt113,rt113,rt113,rt2,rt113,rt113,rt113,rt3,rt113,(82554861,3318622),(145979759,1813003),(145979759,1813003),(145979660,1813004),(150751912,1754976)],
quote90 11901 69784640740 6432555890 237959878 1062991 172777179 1510663 [rt2,rt1,rt0,rt0,rt4,rt1,rt14,(181169299,1441136),rt1,(181083066,1441850),(111563526,2420975),rt0,(126037906,2126218),rt4,rt0,rt0,(179922017,1451469),(114550218,2349742),rt4,(72954639,3772768),(35201105,7959446),rt4,rt1,(142470299,1865867),(150140966,1761955)] [rt67,rt67,rt67,rt67,rt67,rt67,rt67,rt67,rt67,rt67,rt67,rt114,rt114,rt114,rt580,rt114,rt114,rt114,rt580,rt114,(71411693,3857020),(142470398,1865866),(142470398,1865866),(142470299,1865867),(150140966,1761955)],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt2,rt0,rt0,rt1,rt0,rt0,rt1,rt52,rt3,rt6,rt58,rt2,rt182,rt3,rt0,rt1,rt3,rt183,rt2,rt184,rt138,rt0,rt78,rt30,rt22] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt139,rt63,rt63,rt30,rt22],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt1,rt2,rt0,rt1,rt1,rt66,rt0,rt52,rt2,rt90,rt58,rt2,rt182,rt0,rt0,rt2,rt210,rt183,rt2,rt184,rt138,rt4,rt78,rt30,rt22] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt139,rt63,rt63,rt30,rt22],
quote90 11901 108585844240 4767031115 175841686 1485274 0 0 [rt2,rt1,rt3,rt1,rt3,(204754699,1250559),rt0,(159797580,1651647),rt1,(150059629,1762884),(92450286,2948646),rt1,(104583961,2587440),rt2,rt0,rt0,(168245881,1555141),(95051686,2860517),(226772231,1126188),(66112565,4175066),(30241854,9287137),rt4,(213760438,1199688),(141286691,1883696),(149589368,1768256)] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt9,rt9,rt9,rt553,rt553,rt553,(104749915,2583482),rt553,rt553,rt553,(104749915,2583482),rt553,(61350972,4509415),(141286790,1883695),(141286790,1883695),(141286691,1883696),(149589368,1768256)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt0,rt0,rt0,rt2,rt66,rt0,rt52,rt0,rt90,rt58,rt0,rt182,rt3,rt301,rt2,rt210,rt183,rt0,rt184,rt138,rt14,rt78,rt30,rt22] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt139,rt63,rt63,rt30,rt22],
quote90 11901 131112591028 3342587602 202924386 1260898 0 0 [rt1,rt0,rt2,rt0,rt0,rt1,rt0,(245495911,1020422),rt0,rt6,rt0,rt13,rt9,rt6,rt2,rt2,rt2,rt0,rt6,(112319091,2402955),(50775432,5478202),rt3,rt2,(152311412,1737161),(151873237,1742167)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt3,rt3,rt6,rt554,rt554,rt554,rt6,rt554,rt554,rt554,rt6,rt554,(103006980,2629837),(152311511,1737160),(152311511,1737160),(152311412,1737161),(151873237,1742167)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt4,rt1,rt4,rt2,rt66,rt1,rt52,rt0,rt90,rt58,rt684,rt182,rt1,rt301,rt0,rt3,rt183,rt2,rt184,rt138,rt4,rt78,rt30,rt22] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt139,rt63,rt63,rt30,rt22],
quote90 11901 121349343159 3278238632 301001803 814287 0 0 [rt0,rt0,rt0,rt2,rt2,rt1,rt3,(223976337,1141981),rt3,rt6,rt2,rt2,(179569700,1454388),rt9,rt1,rt6,rt3,rt2,rt0,(104279907,2594692),(47575407,5854776),rt2,rt1,rt2,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt3,rt555,rt555,rt555,rt9,rt555,rt555,rt555,rt2,rt555,(96515161,2818080),(150301715,1760118),(150301715,1760118),rt2,rt22],
quote90 0 197487554302 0 202924386 1260898 0 0 [rt4,rt0,rt4,rt2,rt4,rt4,rt0,rt4,rt2,rt0,rt1,rt4,rt1,rt2,rt4,rt2,rt3,rt0,rt1,(169560977,1540119),(73560762,3739671),rt4,(252091403,986196),(166621884,1573692),(154407560,1713217)] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,(291633828,847213),rt556,rt556,rt556,(292446853,844356),rt556,rt556,rt556,rt2,rt556,rt2,(166621982,1573691),(166621982,1573691),(166621884,1573692),(154407560,1713217)],
quote90 11901 109511247610 4630291170 232809640 1092084 0 0 [rt9,rt6,rt2,rt3,rt2,rt0,rt2,(176223958,1482107),rt0,rt2,(124809155,2149817),rt0,rt3,rt0,rt2,rt0,rt3,rt6,rt2,(71003601,3879304),(38637906,7241261),rt0,rt1,(141982540,1873214),rt22] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt704,rt704,rt704,rt557,rt557,rt557,rt704,rt557,rt557,rt557,rt704,rt557,(78383854,3502225),(141982638,1873213),(141982638,1873213),(141982540,1873214),rt22],
quote90 11901 109077504301 4920807711 176889179 1476596 0 0 [rt2,rt2,rt0,rt4,rt0,rt1,rt2,(148449268,1781279),rt1,rt3,(93001015,2929566),rt2,(105202134,2572696),rt0,(192252413,1349314),rt0,rt2,(95613517,2844225),(216997755,1181401),(60045915,4612622),(30384750,9243818),rt1,(210668607,1217153),(139243118,1914479),(149605262,1768074)] [rt558,rt558,rt558,rt558,rt558,rt558,rt558,(102772201,2636645),(104556044,2588106),(104556044,2588106),(104556044,2588106),rt559,rt559,rt559,(105369069,2568715),rt559,rt559,rt559,(105369069,2568715),rt559,(61640862,4486490),(139243217,1914478),(139243217,1914478),(139243118,1914479),(149605262,1768074)],
quote90 11901 108692200128 4935631941 172121981 1516091 0 0 [rt3,rt2,rt1,rt0,rt4,(200423375,1281619),rt1,(146955263,1798345),rt0,(146885310,1799362),(90494619,3016402),(233350955,1089026),(102388792,2647763),rt0,(190365249,1364949),rt2,rt3,(93056596,2927640),rt0,(59456499,4659235),(29734423,9449609),rt4,(210445668,1218412),(139095764,1916699),(149532929,1768900)] [rt276,rt276,rt276,rt276,rt276,rt276,rt276,rt276,rt276,rt276,rt276,rt560,rt560,rt560,(102551263,2643052),rt560,rt560,rt560,(102551263,2643052),rt560,(60321559,4590824),(139095863,1916697),(139095863,1916697),(139095764,1916699),(149532929,1768900)]]
private theorem success : checkAll pk2_13_13_13_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨16788416473049582,35368300196373908,33381727302174444,46052967871389120,29054382006178788,41199194200620704,42478019184854840,48714188225187120⟩,⟨16788413412514394,29792787556354024,28856275833696108,38852970669284960,25865227907030000,35536630838719976,36227229599970176,42890953223409376⟩,⟨16788413236629538,26086077410728656,23576585848544248,31664659279464720,21940118760543800,29885294584383084,28183683808881400,34919268889542000⟩,⟨14141245881260376,23923825852512740,23576581772676964,29783707894081048,21940114684676516,28037575200646200,28183679733014116,33352849678637364⟩,⟨12757086236129336,23225066209672824,22528207187467512,28660863189469936,21383048696682040,27289397507014472,27135536412225240,32119608549375932⟩,⟨3245966021443211,23050108446849964,20175166181681044,27981388412489428,18274319387353984,26151806172402020,25761390885682640,31062698219435720⟩,⟨2143767501956578,14578097000804542,15338245804937330,26572445234202396,14738230197186616,24836450761283732,21673050790431312,28933195472150816⟩,⟨15555740136,11592698123429452,12838577525468712,23875189473766792,13710896982531160,22411935847263740,21673050370821584,27190083392361348⟩,⟨9130070156,11592691697759472,8516274964822360,17562234510675238,9500957622807850,19823470891928076,18194122005639576,25308339250048292⟩,⟨7116616900,10170274645325934,8516272951369104,16452298810614268,9500955609354594,18360220829803808,18194119992186320,24435427145256544⟩,⟨6164584168,10170273693293202,8516271999336372,16452297858581536,8919784937107322,18280262432017332,18194119040153588,24435426193223812⟩,⟨5329121804,8712297442876045,7863178637153945,15314614994346264,8919784101644958,16938374962669266,16782957409677100,23540692514139492⟩,⟨1147298900,8712293261053141,6602318698769123,15314610812523360,7626977340361088,16546652803713352,14229294891831312,23148970355183580⟩]
private theorem credit : claim92 pk2_13_13_13_0 mn introIndices startCap (flat92 50737023763502968) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_13_13_0 lg 50737023763502968 ≤ 89142802807452039 := by decide +kernel
theorem cert : Cert pk2_13_13_13_0 vx1 89142802807452039 := approve _ lg mn tickets _ success 50737023763502968 qs92 credit amount
theorem total : totalFee pk2_13_13_13_0 89142802807452039 ≤ 92548917639655534 := by decide +kernel
end pk2_13_13_13_0_v
namespace pk2_5_5_1_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,21351216799,8592849083,74742612],
![0,0,0,1596229199],
![0,211430907333,6753322562,0],
![1449242105464,0,0,0],
![0,0,9497533701,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,24796715523,0],
![0,0,196881768984,0],
![30451844691016,841601274981,0,0],
![1944654464876,235708769182,0,0],
![26295721294387,0,0,0],
![25297004233451,124094305351,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx24
  | some i => match i.val with
    | 1 => ![720380444958,55813535393,13372966614,223247727]
    | 3 => ![1583343858972,71955421729,17830622307,202143473]
    | 4 => ![1304500048972,66724390564,13372966946,223247253]
    | 5 => vx24
    | 7 => vx24
    | 9 => ![2166127352806,123367454405,24925269355,506271906]
    | 10 => vx24
    | 12 => ![3803356765808,138419917148,30286979195,441127772]
    | 13 => vx24
    | 15 => ![3633152547688,130490649551,26862118495,467804892]
    | 16 => ![4054657706806,171223725158,42208289520,355145452]
    | 17 => ![2665062356984,124468632970,23781709712,489815852]
    | 18 => vx24
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt1,rt2,rt0,rt2,(274343249,907986),rt4,rt188,rt4,rt1,rt299,rt1,rt0,rt1,rt0,rt0,rt1,rt2,rt0,rt792,rt793,rt4,rt4,rt338,rt339] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt71,rt71,rt71,rt2,rt71,rt71,rt71,rt794,rt71,rt71,rt795,rt340,rt338,rt339],
quote90 11901 71954476405 6349073152 202924386 1260898 176540755 1479482 [rt0,rt1,rt1,rt0,rt1,rt0,rt1,(196704975,1312425),rt3,rt6,(198761837,1295384),rt3,rt1,rt9,rt3,rt3,rt0,rt2,rt9,rt796,rt797,rt1,rt1,rt341,rt342] [rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt9,rt6,rt3,rt73,rt73,rt73,rt3,rt73,rt73,rt73,rt3,rt73,rt73,(181152644,1441274),rt798,rt341,rt342],
quote90 11901 66723498585 6550330950 175960032 1484294 132405551 2017476 [rt2,rt0,rt1,rt0,rt4,rt4,rt4,rt188,rt0,rt2,(179083381,1458417),rt2,rt2,rt0,rt2,rt0,rt1,rt0,rt1,rt799,rt800,rt0,rt801,rt343,rt344] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt235,rt235,rt235,rt74,rt74,rt74,rt696,rt74,rt74,rt74,rt1,rt74,rt74,rt802,rt340,rt343,rt344],
quote90 11901 123366550277 4211176221 211850218 1210478 0 0 [rt4,rt3,rt1,rt0,rt1,rt0,rt0,rt40,rt2,rt3,rt3,rt9,rt2,rt6,rt0,rt1,rt0,rt1,rt1,rt86,rt81,rt4,rt4,rt37,rt35] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt13,rt11,rt11,rt11,rt3,rt11,rt11,rt11,rt6,rt11,rt11,rt65,rt82,rt37,rt35],
quote90 11901 123366550277 4061973469 211850218 1210478 0 0 [rt0,rt2,rt1,rt4,rt1,rt4,rt1,rt40,rt1,rt1,rt3,rt1,rt4,rt2,rt2,rt0,rt1,(240403600,1049187),rt2,rt86,rt81,rt14,rt599,rt37,rt35] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt61,rt11,rt11,rt11,rt0,rt11,rt11,rt65,rt82,rt37,rt35],
quote90 11901 123366550277 4175814796 228672124 1115456 0 0 [rt0,rt2,rt1,rt2,rt1,rt4,rt0,(173092089,1508054),rt0,rt2,(152867128,1730814),rt0,rt0,rt2,rt1,rt3,rt4,rt2,rt4,(181040025,1442207),(66201005,4169559),rt14,rt1,rt600,rt601] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt310,rt310,rt310,rt107,rt107,rt107,rt812,rt107,rt107,rt107,rt812,rt107,rt107,rt65,(185922785,1401754),rt600,rt601],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt0,rt1,rt1,rt0,rt1,rt0,rt40,rt1,rt1,rt42,rt0,rt0,rt4,rt4,rt2,rt0,rt0,rt2,rt86,rt81,rt4,rt1,rt37,rt35] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt61,rt11,rt11,rt11,rt61,rt11,rt11,rt65,rt82,rt37,rt35],
quote90 11901 138418962454 3022170739 250671290 991188 0 0 [rt0,rt1,rt0,rt1,rt0,rt0,rt0,(210326186,1219087),rt2,rt2,rt0,rt6,rt3,rt2,rt6,rt1,rt2,rt1,rt2,rt1,(96180305,2827790),rt1,rt4,(189595090,1371329),(181755240,1436281)] [rt398,rt398,rt398,rt398,rt398,rt398,rt398,rt398,rt6,rt2,rt3,rt399,rt399,rt399,rt2,rt399,rt399,rt399,rt6,rt399,rt399,(180505082,1446639),(189595189,1371329),(189595090,1371329),(181755240,1436281)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt3,rt14,rt2,rt4,rt2,rt1,(325234899,729113),rt40,rt4,rt0,rt42,rt4,rt2,rt4,rt1,rt2,rt0,rt0,rt0,rt86,rt81,rt1,rt4,rt37,rt35] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt61,rt11,rt11,rt11,rt61,rt11,rt11,rt65,rt82,rt37,rt35],
quote90 11901 130489723739 2841663540 246441379 1015081 0 0 [rt3,rt0,rt1,rt0,rt2,rt1,rt0,rt803,rt2,rt2,rt3,rt0,rt0,rt13,rt1,rt9,rt2,rt2,rt3,rt0,rt804,rt1,rt4,rt805,rt35] [rt75,rt75,rt75,rt75,rt75,rt75,rt75,rt75,rt0,rt0,rt1,rt76,rt76,rt76,rt0,rt76,rt76,rt76,rt0,rt76,rt76,rt807,rt808,rt805,rt35],
quote90 0 171222939503 0 250671290 991188 0 0 [rt1,rt1,rt4,rt0,rt4,rt14,rt2,rt1,rt14,rt0,rt2,rt4,rt3,rt4,rt2,rt1,rt2,rt0,rt1,rt4,rt809,rt4,rt1,rt348,rt349] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt3,rt1,rt1,rt77,rt77,rt77,rt3,rt77,rt77,rt77,rt4,rt77,rt77,rt810,rt811,rt348,rt349],
quote90 11901 124467850501 4018973697 202924386 1260898 0 0 [rt3,rt2,rt3,rt3,rt1,rt1,rt3,(165150703,1590498),rt1,rt0,rt9,rt1,rt3,rt0,rt3,rt2,rt9,rt3,rt2,rt2,(75337003,3646797),rt4,rt4,(185139426,1408244),rt35] [rt400,rt400,rt400,rt400,rt400,rt400,rt400,rt400,rt2,(155646834,1699061),(156547363,1688774),rt401,rt401,rt401,rt2,rt401,rt401,rt401,rt0,rt401,rt401,(176479901,1479987),(176479901,1479987),(185139426,1408244),rt35],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt0,rt1,rt1,rt0,rt4,rt0,rt40,rt4,rt0,rt42,rt1,rt1,rt4,rt4,rt0,rt1,rt1,rt2,rt86,rt81,rt4,rt1,rt37,rt35] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt61,rt11,rt11,rt11,rt61,rt11,rt11,rt65,rt82,rt37,rt35],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt3,rt0,rt2,rt2,rt1,rt4,rt4,rt40,rt4,rt1,rt42,rt4,rt2,rt1,rt2,rt2,rt3,rt2,rt0,rt86,rt81,rt4,rt1,rt37,rt35] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt61,rt11,rt11,rt65,rt82,rt37,rt35]]
private theorem success : checkAll pk2_5_5_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22559351496736744,41139235220061064,39152662325861600,51823902895076272,34825317029865948,46970129224307864,48248954208542000,54485123248874280⟩,⟨22559350701693548,35563724845533180,34627213122875260,44623907958464112,31636165196209148,41307568127899120,41998166889149344,48661890512588528⟩,⟨20977268880773032,30254615484644860,29347523083398196,37435596514318656,27711055995397756,35656231819236988,33954621043735328,40690206124395952⟩,⟨15381484299677838,28097090988765820,29347521053535860,35554647174939932,26858126257113900,33808514481505064,33954619013872992,39123788959496264⟩,⟨13905458097615642,27188831399773200,27795737223652600,34231007093368216,25302342872328060,32874683010587488,32735320852157392,37869921376993408⟩,⟨6019532273103112,26540474258127984,24506658124138812,33350734432159612,21723992843471608,30557941149151480,31069435562633508,36746184926616288⟩,⟨6019529523501844,18273550082008468,19224619417098772,31404943061406448,16273657803819362,28706606299987848,26240556461903276,34137366769862708⟩,⟨1911754397949684,15331430298148760,19224607133300096,28480517408461640,15429655960280486,25721527127831704,26240544178104600,32241383712824352⟩,⟨10870429784,12583241655992888,15762036047577696,25850699447746744,12830058967333782,22328545701486208,22479071775058656,29959197932283744⟩,⟨6410300452,11039282498248452,15762031587448364,24612822177780720,12830054507204450,21163082746368848,22479067314929324,29041386581697344⟩,⟨6152954780,11039282240902780,15762031330102692,24612821920435048,12830054249858778,21163082489023176,22479067057583652,29041386324351672⟩,⟨3945314408,9456726468206926,9439763510099730,23344000082711992,10585472969565828,19968485324020076,20025232534351148,28100632053992808⟩,⟨2229208860,9456724752101378,8406202620349792,17862925143242310,9784902662179100,19467923662399616,18191103053320032,27874124053540552⟩]
private theorem credit : claim92 pk2_5_5_1_0 mn introIndices startCap (flat92 56507957278194624) qs92 = true := by decide +kernel
private theorem amount : price pk2_5_5_1_0 lg 56507957278194624 ≤ 118532161978944470 := by decide +kernel
theorem cert : Cert pk2_5_5_1_0 vx1 118532161978944470 := approve _ lg mn tickets _ success 56507957278194624 qs92 credit amount
theorem total : totalFee pk2_5_5_1_0 118532161978944470 ≤ 121938276811147965 := by decide +kernel
end pk2_5_5_1_0_v
namespace pk2_5_5_5_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,21601343418,12460149265,92176158],
![0,10036749538,0,0],
![0,232949885373,0,0],
![1772533305563,0,213748609246,1656558232],
vx0,
vx0,
vx0,
![0,0,0,141225009],
vx0,
vx0,
vx0,
vx0,
vx0,
![27247001799242,1169598495317,0,0],
![2408685197267,0,0,0],
![24193141426532,0,0,0],
![25772843975250,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1300051680457,108586635130,21102182177,556381394]
  | some i => match i.val with
    | 1 => ![720380383398,55813538277,13372967077,223248574]
    | 3 => ![1583343865581,70932431072,17830622802,149428136]
    | 4 => ![1304500045980,58484905128,13372966862,223247340]
    | 5 => ![1278710302177,108586638138,21102182177,556381394]
    | 7 => ![1278710302177,108586638138,21102182297,556381394]
    | 9 => ![1328604353086,108586635130,23337287417,556381394]
    | 10 => ![1278710297148,108586638138,21102182297,556381394]
    | 12 => ![3075904831146,131495682510,30698489452,393480036]
    | 13 => ![1278710297148,108586638138,21102182177,556381394]
    | 15 => ![3184365311311,114426742904,23956061697,485656194]
    | 16 => ![5300376894146,170325343676,43666520607,254030514]
    | 17 => ![2065057756283,109512036850,21618886397,541398530]
    | 18 => ![1373295101179,108586635130,21102182297,556381394]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt1,rt0,rt3,rt480,rt1,rt300,rt2,rt2,rt317,rt14,rt1,rt2,rt4,rt4,rt1,rt1,rt1,(153623440,1722174),(56175567,4938858),rt4,(256564844,970473),(169440291,1541498),(168410452,1553262)] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt402,rt402,rt402,(243403689,1032241),rt402,rt402,rt402,rt2,rt402,rt402,(158179901,1670126),(169578743,1539916),(169440291,1541498),(168410452,1553262)],
quote90 11901 70931649322 6388425628 202924386 1260898 176540755 1479482 [rt0,rt3,rt0,rt1,rt1,rt0,rt2,(179403099,1455768),rt0,rt6,(152314054,1737131),rt3,rt0,rt3,rt13,rt0,rt0,rt0,rt6,rt2,(71977284,3826136),rt4,rt1,(172009323,1517025),(170168015,1533185)] [rt403,rt403,rt403,rt403,rt403,rt403,rt403,rt403,rt3,rt9,rt9,rt404,rt404,rt404,rt13,rt404,rt404,rt404,rt3,rt404,rt404,(162682757,1618689),(172631932,1511866),(172009323,1517025),(170168015,1533185)],
quote90 11901 58484120499 6867334605 175960032 1484294 132405551 2017476 [rt2,rt2,rt0,rt0,rt4,(245705662,1019237),rt1,rt300,rt3,(215285959,1191071),(132635597,2014011),rt0,rt1,rt3,rt0,rt2,rt0,rt1,rt4,(182873296,1427018),(66871378,4127821),rt4,rt4,(169578644,1539917),(169600105,1539672)] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,(149115076,1773673),(149115076,1773673),rt2,rt405,rt405,rt405,rt1,rt405,rt405,rt405,rt0,rt405,rt405,(161227779,1635309),(169578743,1539916),(169578644,1539917),(169600105,1539672)],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt3,rt0,rt3,rt2,rt2,rt3,rt3,rt52,rt9,rt3,rt58,rt3,rt2,rt44,rt2,rt2,rt1,(219671965,1166295),rt2,rt406,rt295,rt4,rt4,rt96,rt121] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt34,rt34,rt34,rt6,rt34,rt34,rt34,rt3,rt34,rt34,rt296,rt254,rt96,rt121],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt0,rt2,rt0,rt4,rt3,rt66,rt2,rt52,rt1,rt3,rt58,rt1,rt1,rt2,rt0,rt0,rt0,(219671965,1166295),rt0,rt3,rt295,(402786473,578902),rt835,rt96,rt121] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt34,rt34,rt34,rt2,rt34,rt34,rt34,rt0,rt34,rt34,rt296,rt254,rt96,rt121],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt2,rt0,rt3,rt1,rt1,rt722,rt0,rt481,rt4,rt482,rt483,rt2,rt2,rt2,rt0,rt1,rt1,rt2,rt1,(155289812,1703139),(56784910,4885086),rt1,rt1,(169539358,1540366),(168478227,1552487)] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt115,rt115,rt115,rt407,rt407,rt407,rt0,rt407,rt407,rt407,rt3,rt407,rt407,(158353540,1668142),(170921817,1526034),(169539358,1540366),(168478227,1552487)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt0,rt4,rt2,rt2,rt66,rt0,rt52,rt3,rt90,rt58,rt2,rt2,rt0,rt4,rt1,rt0,rt2,rt1,rt406,rt295,rt4,rt835,rt96,rt121] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt34,rt34,rt34,rt705,rt34,rt34,rt34,rt1,rt34,rt34,rt296,rt254,rt96,rt121],
quote90 11901 131494891354 3325822033 250671290 991188 0 0 [rt2,rt2,rt0,rt2,rt0,rt0,rt2,rt1,rt0,rt9,rt0,rt44,rt44,rt3,rt13,rt0,rt0,rt3,rt2,rt0,(88779719,3075816),rt1,rt4,(174741050,1494393),(172036884,1516796)] [rt408,rt408,rt408,rt408,rt408,rt408,rt408,rt408,rt6,rt2,rt6,rt409,rt409,rt409,rt2,rt409,rt409,rt409,rt6,rt409,rt409,(167470778,1563995),(175963736,1484263),(174741050,1494393),(172036884,1516796)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt4,rt0,rt4,rt1,rt66,rt721,rt52,rt0,rt90,rt58,rt4,rt2,rt1,rt4,rt2,rt2,rt0,rt2,rt406,rt295,rt0,rt4,rt96,rt121] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt34,rt34,rt34,rt705,rt34,rt34,rt34,rt1,rt34,rt34,rt296,rt254,rt96,rt121],
quote90 11901 114425954791 3608922774 202924386 1260898 0 0 [rt1,rt0,rt1,rt4,rt1,rt2,rt0,(166361478,1576667),rt2,rt9,rt0,rt2,rt1,rt3,rt2,rt3,rt0,rt0,rt1,rt1,(90765739,3007009),rt4,rt4,(171345536,1522524),(172257781,1514966)] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt9,rt3,rt410,rt410,rt410,rt3,rt410,rt410,rt410,rt3,rt410,rt410,(168036714,1557531),(171345635,1522523),(171345536,1522524),(172257781,1514966)],
quote90 0 170324559313 0 202924386 1260898 0 0 [rt4,rt0,rt1,rt0,rt1,rt14,rt0,rt4,rt2,rt1,rt2,rt1,rt1,rt0,rt1,rt2,rt2,rt1,rt0,rt4,(129512013,2061062),rt14,(279663415,889287),(181363276,1439529),(176567377,1479262)] [rt411,rt411,rt411,rt411,rt411,rt411,rt411,rt411,rt1,rt4,rt1,rt412,rt412,rt412,rt4,rt412,rt412,rt412,rt3,rt412,rt412,(179077850,1458463),(184845949,1410675),(181363276,1439529),(176567377,1479262)],
quote90 11901 109511247610 4630291170 198338333 1298893 0 0 [rt6,rt2,rt2,rt6,rt1,rt1,rt0,(150131094,1762067),rt0,rt2,rt6,rt2,rt6,rt2,rt9,rt2,rt6,rt3,rt13,rt0,(70270104,3919356),rt14,(256816125,969590),(169744731,1538020),(169978132,1535354)] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt2,(163841454,1605453),rt3,rt413,rt413,rt413,rt0,rt413,rt413,rt413,rt2,rt413,rt413,(162196280,1624246),(169744830,1538019),(169744731,1538020),(169978132,1535354)],
quote90 11901 108585844240 4939723887 184334905 1414909 0 0 [rt3,rt1,rt0,rt0,rt0,(214644427,1194695),rt0,rt52,rt2,(157307565,1680090),(96915669,2806467),rt3,rt0,rt2,rt4,rt0,rt1,rt0,rt2,(157527708,1677576),(57603243,4812872),rt4,rt835,rt96,(168569247,1551448)] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,(108957080,2483140),(108957080,2483140),(108957080,2483140),rt414,rt414,rt414,rt0,rt414,rt414,rt414,rt2,rt414,rt414,(158586732,1665478),rt254,rt96,(168569247,1551448)],
quote90 11901 108585844240 4939723887 174503578 1496360 0 0 [rt1,rt0,rt2,rt2,rt4,(203196570,1259361),rt721,rt52,rt0,rt3,(91746764,2973020),rt4,rt2,rt0,rt1,rt2,rt1,rt0,rt0,(153860037,1719471),(56262084,4931224),rt1,rt1,rt96,(168420075,1553152)] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,(103145958,2625807),(103145958,2625807),(103145958,2625807),rt415,rt415,rt415,rt1,rt415,rt415,rt415,rt0,rt415,rt415,(158204555,1669844),rt254,rt96,(168420075,1553152)]]
private theorem success : checkAll pk2_5_5_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨16788396582407586,35368280305731912,33381707411532448,46052947980747120,29054362115536792,41199174309978704,42477999294212848,48714168334545120⟩,⟨16788395629844290,29792769773683920,28856258051026004,38852952886614864,25865210124359896,35536613056049872,36227211817300080,42890935440739264⟩,⟨16788395263805998,26086059437905116,23576567875720708,31664641306641180,21940100787720260,29885276611559528,28183665836057860,34919250916718460⟩,⟨14141230666244952,23923810637497312,23576566557661536,29783692679065620,21940099469661088,28037559985630760,28183664517998688,33352834463621936⟩,⟨12757073642192516,23225053615736000,22528194593530692,28660850595533116,21383036102745220,27289384913077640,27135523818288420,32119595955439108⟩,⟨3439284664153324,23050165539267028,21198497673281904,27981375668031084,17427632188336728,26151771939674324,25761378141224296,31062685474977376⟩,⟨3439284232848568,14151647843481022,16124436382226126,26572458057079456,14002304592732426,24836443630767816,21673043659915400,28933188341634904⟩,⟨7722342384,11579680632655788,14813745942132382,24063957558107952,13507784717550562,22235238963013672,21673042537423832,27190075558963596⟩,⟨5648149932,11579678558463336,7911746180259739,17793573434786250,10369881190427578,19856967104214924,18465182615550036,25308335768128068⟩,⟨4890286328,10158859038598088,7911745422396135,16581078535262954,10369880432563974,18692906725027720,18465181857686432,24468684316696608⟩,⟨4384306176,10158858532617936,7911744916415983,16581078029282802,8952701836101993,18314343082718008,18465181351706280,24468683810716456⟩,⟨3120887568,8702518038147643,7911743652997375,15338270270663008,8952700572683385,16972288353875426,16864441104793190,23608040586390796⟩,⟨1361171588,8702516278431663,6635753593686954,15338268510947028,7669171707816146,16578488007696220,14304923940331514,23214240240211584⟩]
private theorem credit : claim92 pk2_5_5_5_0 mn introIndices startCap (flat92 50737006928775592) qs92 = true := by decide +kernel
private theorem amount : price pk2_5_5_5_0 lg 50737006928775592 ≤ 103843298471948549 := by decide +kernel
theorem cert : Cert pk2_5_5_5_0 vx1 103843298471948549 := approve _ lg mn tickets _ success 50737006928775592 qs92 credit amount
theorem total : totalFee pk2_5_5_5_0 103843298471948549 ≤ 107249413304152044 := by decide +kernel
end pk2_5_5_5_0_v
namespace pk1_14_14_14_0_v
private def lg : Ledger := ⟨vx1,![77414909839,24675086942,0,332436242],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,21289353248,0,353035080],
vx0,
![0,131612712725,8269291506,0],
vx0,
![0,0,0,1719693919],
![491162377794,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![331300261463,859862509779,5742476809,137047673],
![26520848137186,0,175636033855,60815867],
![45275964029619,0,0,1648],
![0,421421897895,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984862779,81563293294,14241182462,515609296]
  | some i => match i.val with
    | 1 => ![720380377541,55813550055,13372966923,223247552]
    | 3 => ![1306015224099,70093494324,23206059638,151731643]
    | 4 => ![1008402013460,69915940320,18045609346,152219069]
    | 5 => ![1070774186119,87761579966,17956416418,459644764]
    | 7 => ![957996309938,84148071030,15921308046,490300384]
    | 9 => ![1232237976938,93878027664,20667468566,418808376]
    | 10 => ![856901864938,81563293294,14241182462,515609296]
    | 12 => ![1559527783060,97382284020,25983046460,342707524]
    | 13 => ![860211695938,81563293294,14241182462,515609296]
    | 15 => ![1364243418900,95550616768,22883909118,385421096]
    | 16 => ![2036530346938,130544534698,34171932698,249165324]
    | 17 => ![1275640205106,87742487700,21216434358,410538936]
    | 18 => ![856901864938,81563293294,14241182462,515609296]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt2,(272917633,912997),rt2,rt2,(124694479,2152020),rt0,(92867766,2934182),rt0,(91385484,2985537),(56301713,4927727),rt684,rt182,rt0,rt301,rt2,rt210,rt183,rt0,rt184,rt138,rt4,rt78,rt30,rt22] [rt206,rt206,rt206,rt206,rt206,rt206,(63296991,4368835),(63296991,4368835),rt206,rt206,(63296991,4368835),rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt139,rt63,rt63,rt30,rt22],
quote90 11901 70092703896 6420703400 250083199 994510 173787999 1502289 [rt0,rt0,rt0,rt0,rt0,rt13,rt2,(161153134,1636162),rt3,rt3,(97630905,2785727),rt6,rt2,rt6,rt3,rt4,rt0,(134959849,1979000),rt0,(86233783,3168535),(40392085,6919895),rt2,rt2,(145790085,1815860),(150718339,1755359)] [rt639,rt639,rt639,rt639,rt639,rt639,(109761181,2463962),(109761181,2463962),(140193548,1900163),(140193548,1900163),(109761181,2463962),rt561,rt561,rt561,rt6,rt561,rt561,rt561,rt2,rt561,(81942517,3343604),(145790184,1815859),(145790184,1815859),(145790085,1815860),(150718339,1755359)],
quote90 11901 69915156494 6427534398 237442172 1065916 173205429 1507115 [rt0,rt1,rt0,rt2,rt2,(169711928,1538395),rt2,(125316673,2140070),rt0,(124377653,2158104),(76627869,3585546),rt0,(124919145,2147705),rt2,rt0,rt0,(177803350,1469022),(113533426,2373993),rt1,(72095563,3819678),(34942494,8020834),rt4,(215226246,1191408),(142255530,1869102),(150112202,1762283)] [rt416,rt416,rt416,rt416,rt416,rt416,(86148596,3172010),(86148596,3172010),rt416,rt416,(86148596,3172010),rt562,rt562,rt562,(125117366,2143898),rt562,rt562,rt562,(125117366,2143898),rt562,(70887055,3885668),(142255629,1869101),(142255629,1869101),(142255530,1869102),(150112202,1762283)],
quote90 11901 87760792737 5625542445 143728077 1846921 0 0 [rt0,rt3,rt1,rt2,rt1,rt6,rt3,(124697276,2151966),rt2,rt44,(75566278,3635918),rt3,(123727546,2170590),rt6,rt1,rt0,rt0,(112450435,2399822),rt2,(71851198,3833021),(34667047,8086217),rt0,(215133818,1191930),(142194439,1870022),(150081565,1762633)] [rt417,rt417,rt417,rt417,rt417,rt417,(84955107,3220701),(84955107,3220701),rt417,rt417,(84955107,3220701),rt563,rt563,rt563,(123923877,2166820),rt563,rt563,rt563,(123923877,2166820),rt563,(70328261,3916180),(142194538,1870021),(142194538,1870021),(142194439,1870022),(150081565,1762633)],
quote90 11901 84147287561 5665589375 128590086 2077201 0 0 [rt1,rt0,rt2,rt4,rt0,rt2,(224243724,1140470),(110564580,2444800),rt2,(109736099,2464560),(67607349,4081998),rt0,(114793926,2343929),rt0,rt2,rt2,rt2,(104331067,2593472),rt0,(66275559,4164917),(32601969,8606780),rt4,(213024898,1203843),(140800529,1891019),(149851875,1765257)] [rt418,rt418,rt418,rt418,rt418,rt418,(76007310,3614991),(76007310,3614991),rt418,rt418,(76007310,3614991),rt564,rt564,rt564,(114976080,2339585),rt564,rt564,rt564,(114976080,2339585),rt564,(66138884,4173427),(140800628,1891018),(140800628,1891018),(140800529,1891019),(149851875,1765257)],
quote90 11901 93877236894 5355363544 165401039 1587638 0 0 [rt1,rt1,rt2,rt0,rt2,rt0,rt3,(143524029,1849994),rt0,(141149798,1885758),(86961025,3138866),rt1,(136517753,1955532),rt1,rt0,rt0,(195518615,1322254),(124074882,2163919),rt4,(79278739,3459763),(37623605,7438587),rt4,(217943199,1176061),(144051324,1842052),(150410412,1758877)] [rt419,rt419,rt419,rt419,rt419,rt419,(97765609,2781821),(97765609,2781821),rt419,rt419,(97765609,2781821),rt565,rt565,rt565,(136734379,1952269),rt565,rt565,rt565,(136734379,1952269),rt565,(76326165,3599862),(144051423,1842050),(144051423,1842050),(144051324,1842052),(150410412,1758877)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt2,rt1,rt0,rt1,rt3,(133932753,1994471),(200579982,1280321),rt836,(187917052,1385232),(98155986,2770501),(60472953,4578851),rt2,(106785815,2534925),rt0,rt837,rt0,rt838,(97052853,2802489),rt3,rt839,(30750830,9132841),rt4,(211283835,1213678),rt420,rt840] [rt88,rt88,rt88,rt88,rt88,rt88,rt640,rt640,rt88,rt88,rt640,rt89,rt89,rt89,rt841,rt89,rt89,rt89,rt841,rt89,(62383521,4433162),rt421,rt421,rt420,rt840],
quote90 11901 97381497002 4821846008 209332587 1224700 0 0 [rt1,rt1,rt2,rt0,rt0,rt9,rt2,rt0,rt0,rt2,(110058417,2456873),rt3,rt6,rt2,rt3,rt2,rt0,(147637879,1790547),rt6,(93841964,2900431),(43616611,6398691),rt2,rt2,(147692131,1789928),(151076990,1751262)] [rt641,rt641,rt641,rt641,rt641,rt641,(123732765,2170490),(123732765,2170490),rt2,(158038890,1671736),(123732765,2170490),rt566,rt566,rt566,rt6,rt566,rt566,rt566,rt9,rt566,(88484041,3086060),(147692229,1789927),(147692229,1789927),(147692131,1789928),(151076990,1751262)],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt0,rt1,rt1,(238153788,1061896),(209429109,1224155),(134450059,1986679),(200579982,1280321),rt836,rt0,(98535106,2759508),(60706526,4560379),rt1,(107047992,2528672),rt2,rt837,rt0,rt838,(97291134,2795579),rt0,rt839,(30811435,9114469),rt4,rt1,rt420,(149652721,1767532)] [rt88,rt88,rt88,rt88,rt88,rt88,(68249085,4042042),(68249085,4042042),(87171816,3131523),(87171816,3131523),(68249085,4042042),rt89,rt89,rt89,(107217856,2524621),rt89,rt89,rt89,(107217856,2524621),rt89,(62506467,4424504),rt421,rt421,rt420,(149652721,1767532)],
quote90 11901 95549828326 4510509592 183119921 1424975 0 0 [rt2,rt2,rt0,rt1,rt0,rt0,rt3,rt2,rt3,rt3,(96276881,2824990),rt0,rt3,rt6,rt2,rt6,rt0,(133578530,1999807),rt1,(85351177,3204542),(40040760,6983004),rt2,rt1,(145569434,1819184),(150679262,1755806)] [rt3,rt3,rt3,rt3,rt3,rt3,(108238924,2500268),(108238924,2500268),(138249230,1929451),(138249230,1929451),rt9,rt567,rt567,rt567,rt6,rt567,rt567,rt567,rt3,rt567,(81229793,3372681),(145569533,1819182),(145569533,1819182),(145569434,1819184),(150679262,1755806)],
quote90 0 130543750966 0 202924386 1260898 0 0 [rt14,rt1,rt4,rt0,rt1,rt2,rt1,rt3,rt1,rt3,(143721251,1847024),rt4,rt0,rt0,rt4,rt2,rt3,rt0,rt2,(116277270,2313679),(52350999,5307915),rt4,rt1,(153300957,1725858),(152048482,1740165)] [rt1,rt1,rt1,rt1,rt1,rt1,(161578081,1631308),(161578081,1631308),rt0,rt0,(161578081,1631308),rt568,rt568,rt568,(200546851,1280596),rt568,rt568,rt568,rt0,rt568,(106203297,2548818),(153301056,1725857),(153301056,1725857),(153300957,1725858),(152048482,1740165)],
quote90 11901 87741650804 5520074430 171226871 1523507 0 0 [rt2,rt2,rt3,rt1,rt2,rt3,rt0,(147336290,1793992),rt2,(146121442,1810869),(90024007,3032706),rt1,rt6,rt2,rt9,rt0,rt6,(127199609,2103907),rt6,(80782754,3390918),(38418347,7283704),rt3,rt1,(144427328,1836388),rt22] [rt642,rt642,rt642,rt642,rt642,rt642,(101209155,2681969),(101209155,2681969),(129270388,2064702),(129270388,2064702),(101209155,2681969),rt569,rt569,rt569,(140177925,1900398),rt569,rt569,rt569,(140177925,1900398),rt569,(77938440,3523360),(144427427,1836386),(144427427,1836386),(144427328,1836388),rt22],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt1,rt2,rt1,rt1,rt0,rt3,(200579982,1280321),rt836,(187917052,1385232),(98155986,2770501),(60472953,4578851),rt0,(106785815,2534925),rt0,rt837,rt2,rt838,(97052853,2802489),(222875919,1148197),rt839,(30750830,9132841),rt4,rt1,rt420,rt840] [rt88,rt88,rt88,rt88,rt88,rt88,rt640,rt640,rt88,rt88,rt640,rt89,rt89,rt89,rt841,rt89,rt89,rt89,rt841,rt89,(62383521,4433162),rt421,rt421,rt420,rt840],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt1,rt3,rt1,rt3,rt0,(133945738,1994276),rt0,rt836,rt2,(98165502,2770225),(60478816,4578387),rt1,(106792396,2534768),rt0,rt837,rt0,rt838,(97058834,2802315),rt0,rt839,(30752352,9132380),rt1,rt1,rt420,(149646149,1767607)] [rt88,rt88,rt88,rt88,rt88,rt88,(67993084,4057981),(67993084,4057981),(86844835,3143606),(86844835,3143606),(67993084,4057981),rt89,rt89,rt89,(106961854,2530727),rt89,rt89,rt89,(106961854,2530727),rt89,(62386607,4432945),rt421,rt421,rt420,(149646149,1767607)]]
private theorem success : checkAll pk1_14_14_14_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163303112806100,28743186836130420,26756613941930960,39427854511145632,22429268645935300,34574080840377220,35852905824611356,42089074864943632⟩,⟨10163299988943504,23167674132783136,22231162410125216,32227857245714068,19240114483459088,28911517415149080,29602116176399292,36265839799838480⟩,⟨10163299859811160,19460964033910280,16951472471725874,25039545902646344,15315005383725410,23260181207564668,21558570432063032,28294155512723624⟩,⟨10163299705162090,17298716396912578,16951472317076804,23158598438480888,15315005229076340,21412465745046000,21558570277413960,26727740223037208⟩,⟨10163299105858600,16789043176769766,16197230316449458,22056766297550892,14947025663778974,20677797317817896,20531439520306200,25496003084535404⟩,⟨6672935871861575,16789042512426338,15442988250782172,21398300243109824,12816596613489788,20179238430263168,19270515473497532,24445595102398128⟩,⟨5490543660695542,15114217410953014,12937254294587666,20081364757840208,11039196311276176,19298128633309184,16370232855586260,22486568621012464⟩,⟨2992561109271706,12803635720860074,11779272309782762,18366109451340528,9885613975821758,17315212134608132,16370230177792898,21018075071799760⟩,⟨575337805753636,9360364842079480,10021929767041704,17253614402605590,6149653155833955,15590473233653780,14101888006352492,19695985301123164⟩,⟨575336012513004,8282445621068807,10021927973801072,16366289341197610,6149651362593323,14432088608778814,14101886213111860,19009591201775704⟩,⟨575335732769344,8282445341325147,10021927694057412,16366289061453950,6149651082849663,14432088329035154,14101885933368206,19009590922032044⟩,⟨3905859346,7177575788580540,5703901623262445,15456778522302104,5920628089194214,13244741737329648,11624525806597312,18306034618992224⟩,⟨3196612620,7177575079333814,5214529880754199,12392101763475392,5638692895026780,12955828363856774,10853219579168358,18170355047998352⟩]
private theorem credit : claim92 pk1_14_14_14_0 mn introIndices startCap (flat92 44111910108445920) qs92 = true := by decide +kernel
private theorem amount : price pk1_14_14_14_0 lg 44111910108445920 ≤ 79360340027079643 := by decide +kernel
theorem cert : Cert pk1_14_14_14_0 vx1 79360340027079643 := approve _ lg mn tickets _ success 44111910108445920 qs92 credit amount
theorem total : totalFee pk1_14_14_14_0 79360340027079643 ≤ 82796932138381347 := by decide +kernel
end pk1_14_14_14_0_v
namespace p_4_4_4_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,269615404],
vx0,
![0,0,3422530085,0],
![0,68574702759,0,0],
![0,0,226934491228,1605967885],
![906988970393,190108967738,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,149805817],
vx0,
vx0,
vx0,
![27247001799242,1022802815766,0,0],
![2805109853217,0,0,0],
![23796716770582,0,0,0],
![25772843975250,152699987383,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx40
  | some i => match i.val with
    | 1 => ![720380462573,55813665919,13372966620,223248410]
    | 3 => ![1583343872628,69078160550,17830622355,154519344]
    | 4 => ![1254013011341,60663517712,14169689875,204245163]
    | 5 => vx40
    | 7 => ![2144254637347,114490952910,16953919495,429532490]
    | 9 => ![2383772086461,115439282868,23653617275,393603937]
    | 10 => vx40
    | 12 => ![3097159535293,123644613996,26859824284,331523277]
    | 13 => vx40
    | 15 => ![2832615152125,117179856552,20423545708,354544557]
    | 16 => ![3413884253836,128913649854,26992451595,303961397]
    | 17 => ![2578333493316,117137851224,20386033355,376672317]
    | 18 => ![2144254632318,114490952910,16953919375,429532490]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt0,rt0,rt2,rt2,rt1,(125636893,2133920),rt1,rt0,(161479097,1632439),rt4,rt0,rt0,rt1,rt0,rt6,rt0,rt2,(159997384,1649364),(58506331,4734376),rt1,rt1,(169819225,1537169),(168669694,1550300)] [rt38,rt38,rt38,rt38,rt38,rt38,rt831,rt831,rt38,rt38,(181542272,1438046),rt422,rt422,rt422,(253502679,981236),rt422,rt422,rt422,rt1,rt422,rt422,(158844076,1662539),(170170239,1533159),(169819225,1537169),(168669694,1550300)],
quote90 11901 69077374201 6459767419 234613394 1081895 170456489 1529890 [rt2,rt2,rt0,rt1,rt2,rt0,rt2,(156592834,1688255),rt2,rt6,rt1,rt2,rt2,rt44,rt9,rt1,rt3,rt1,rt9,rt2,(74308047,3698866),rt4,rt4,(172388256,1513885),(170427257,1530224)] [rt255,rt255,rt255,rt255,rt255,rt255,(108410402,2496178),(108410402,2496178),rt2,rt6,rt3,rt423,rt423,rt423,rt6,rt423,rt423,rt423,rt6,rt423,rt423,(163346932,1611102),(173223428,1506966),(172388256,1513885),(170427257,1530224)],
quote90 11901 60662723066 6783514568 186443225 1397442 140293895 1898651 [rt0,rt2,rt1,rt2,rt0,rt0,rt1,(131169689,2036092),rt3,rt1,(199138417,1292264),rt2,rt2,rt0,rt2,rt0,rt0,rt0,rt1,(186719095,1395156),(68277673,4040262),rt1,rt1,(170715841,1527741),(169756522,1537885)] [rt6,rt6,rt6,rt6,rt6,rt6,(90809763,3005483),(90809763,3005483),rt842,rt842,rt0,rt424,rt424,rt424,rt0,rt424,rt424,rt424,rt1,rt424,rt424,(161628517,1630732),(170715940,1527740),(170715841,1527741),(169756522,1537885)],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt1,rt3,rt1,rt1,rt3,rt62,rt13,rt643,rt9,rt6,rt297,rt3,rt1,rt9,rt3,rt0,rt0,rt0,rt0,rt406,rt295,rt1,rt4,rt96,rt121] [rt10,rt10,rt10,rt10,rt10,rt10,rt256,rt256,rt10,rt10,rt6,rt34,rt34,rt34,rt9,rt34,rt34,rt34,rt9,rt34,rt34,rt296,rt254,rt96,rt121],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt0,rt1,rt0,rt1,rt2,rt62,(238787544,1058316),rt643,rt0,rt0,rt297,rt0,(241701805,1041854),rt2,rt3,rt1,rt2,(219671965,1166295),rt2,rt2,rt295,rt14,rt835,rt96,rt121] [rt10,rt10,rt10,rt10,rt10,rt10,rt256,rt256,rt10,rt10,rt706,rt34,rt34,rt34,rt1,rt34,rt34,rt34,rt0,rt34,rt34,rt296,rt254,rt96,rt121],
quote90 11901 115438488931 4492930855 217005591 1181357 0 0 [rt2,rt1,rt2,rt0,rt3,rt0,rt1,(164261171,1600659),rt2,(273055215,912513),(168226678,1555361),rt1,rt1,rt0,rt0,rt1,rt1,rt2,rt1,(164785227,1594673),(60257104,4595921),rt4,(263223373,947070),(170103864,1533918),(168864425,1548076)] [rt179,rt179,rt179,rt179,rt179,rt179,(113719251,2369561),(113719251,2369561),rt179,rt179,rt0,rt425,rt425,rt425,rt1,rt425,rt425,rt425,rt2,rt425,rt425,(159342976,1656840),(173979757,1500700),(170103864,1533918),(168864425,1548076)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt4,rt0,rt1,rt2,rt2,rt62,rt1,rt643,rt0,rt0,rt297,rt1,rt0,rt1,rt4,rt1,rt2,rt0,rt0,rt406,rt295,rt4,rt4,rt96,rt121] [rt10,rt10,rt10,rt10,rt10,rt10,rt256,rt256,rt10,rt10,rt706,rt34,rt34,rt34,rt705,rt34,rt34,rt34,rt1,rt34,rt34,rt296,rt254,rt96,rt121],
quote90 11901 123643829085 3670126012 202924386 1260898 0 0 [rt2,rt0,rt2,rt0,rt2,rt0,rt1,rt0,rt0,rt6,rt0,rt0,rt2,rt3,rt9,rt0,rt2,rt0,rt13,(200508183,1280916),(73319937,3752821),rt4,rt1,(172227610,1515216),(170317353,1531479)] [rt644,rt644,rt644,rt644,rt644,rt644,rt3,rt3,rt3,rt13,rt6,rt426,rt426,rt426,rt3,rt426,rt426,rt426,rt6,rt426,rt426,(163065360,1614319),(176175789,1482506),(172227610,1515216),(170317353,1531479)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt4,rt0,rt1,rt2,rt62,(238787544,1058316),rt643,rt0,rt1,rt297,rt1,rt0,rt2,rt4,rt0,rt2,rt0,rt0,rt406,rt295,rt1,rt1,rt96,rt121] [rt10,rt10,rt10,rt10,rt10,rt10,rt256,rt256,rt10,rt10,rt706,rt34,rt34,rt34,rt705,rt34,rt34,rt34,rt3,rt34,rt34,rt296,rt254,rt96,rt121],
quote90 11901 117179059228 3477425315 187371909 1389748 0 0 [rt1,rt0,rt0,rt1,rt0,rt2,rt9,(141830120,1875510),rt2,rt6,rt0,rt2,rt1,rt2,rt1,rt13,rt4,rt0,rt0,(187261095,1390666),(68475867,4027922),rt4,rt4,rt96,(169778566,1537634)] [rt257,rt257,rt257,rt257,rt257,rt257,(98190062,2769513),(98190062,2769513),rt44,rt3,rt2,rt427,rt427,rt427,rt9,rt427,rt427,rt427,rt2,rt427,rt427,(161684994,1630087),(171767379,1519029),rt96,(169778566,1537634)],
quote90 0 128912851544 0 202924386 1260898 0 0 [rt4,rt0,rt4,rt2,rt1,rt1,rt2,(187447520,1389122),rt1,rt1,rt1,rt14,rt1,rt3,rt4,rt3,rt0,rt0,rt0,rt1,(79119480,3467320),rt1,rt4,(173170496,1507404),(170962413,1525698)] [rt207,rt207,rt207,rt207,rt207,rt207,(129771338,2057156),(129771338,2057156),rt3,rt2,rt4,rt428,rt428,rt428,rt4,rt428,rt428,rt428,rt1,rt428,rt428,(164717997,1595441),(176266630,1481753),(173170496,1507404),(170962413,1525698)],
quote90 11901 117137055314 4318603447 187027754 1392599 0 0 [rt9,rt9,rt3,rt4,rt2,rt1,rt0,(141569614,1879434),rt2,rt1,rt6,rt2,rt0,rt0,rt6,rt2,rt3,rt6,rt3,rt0,(63819714,4332024),rt0,rt4,(170683071,1528012),(169260681,1543549)] [rt429,rt429,rt429,rt429,rt429,rt429,(98009711,2774743),(98009711,2774743),rt429,rt429,rt2,rt430,rt430,rt430,rt0,rt430,rt430,rt430,rt0,rt430,rt430,(160358177,1645243),(171741686,1519242),(170683071,1528012),(169260681,1543549)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt0,rt2,rt4,rt2,rt62,(238787544,1058316),rt643,rt0,rt2,rt2,rt1,rt0,rt0,rt0,rt4,rt1,rt0,rt0,rt406,rt295,rt1,rt0,rt96,rt121] [rt10,rt10,rt10,rt10,rt10,rt10,rt256,rt256,rt10,rt10,rt706,rt34,rt34,rt34,rt2,rt34,rt34,rt34,rt1,rt34,rt34,rt296,rt254,rt96,rt121],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt1,rt2,rt3,rt0,rt62,rt2,rt643,rt2,rt2,rt297,rt4,rt0,rt2,rt14,rt0,rt1,rt0,rt1,rt406,rt295,rt4,rt1,rt96,rt121] [rt10,rt10,rt10,rt10,rt10,rt10,rt256,rt256,rt10,rt10,rt706,rt34,rt34,rt34,rt705,rt34,rt34,rt34,rt0,rt34,rt34,rt296,rt254,rt96,rt121]]
private theorem success : checkAll p_4_4_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨29484723743388892,48064607466713208,46078034572513752,58749275141728416,41750689276518096,53895501470960016,55174326455194144,61410495495526432⟩,⟨29484722869296892,42489097013136520,41552585290478608,51549280126067456,38561537363812496,48232940295502472,48923539056752680,55587262680191864⟩,⟨28628264161307800,36418802143356616,36272895184614960,44360968615535432,34636428096614516,42581603920453760,40879993144952120,47615578225612720⟩,⟨23592738114710044,34607047380740344,36272893441079808,42480019562483896,33465153087044744,40733886869049016,40879991401416968,46049161347040224⟩,⟨21980719416972332,33820309261233968,34863985550344036,41123724733553704,31945631877692920,39757948384522312,39628347455356576,44790615407453776⟩,⟨19799078808382168,32806128928548040,33010412919250356,40210794254832376,27299909055364764,37370427272704608,37973846678278056,43655024096435016⟩,⟨15636887896034806,28515544198483620,29235743439239700,38095172998988544,24932216197329736,35437419088788928,33585699580066156,40973716668335104⟩,⟨13191870128505666,25423465610677604,28018609768056584,35968083582506756,22928224196012672,32383200343329828,33585699311962304,39199903439644536⟩,⟨4137919792,11974372420366004,25053261400304964,33859159548299484,13470430279534236,25676931622270264,30223253378041328,37071677220493872⟩,⟨3976297224,10505124616725496,25053261238682396,32778681086309496,13470430117911668,24179201234545112,30223253216418760,36231379654889400⟩,⟨3747361800,10505124387790072,25053261009746972,32778680857374072,13470429888976244,24179201005609688,30223252987483336,36231379425953976⟩,⟨3307237564,8999145114597447,13199669321767814,31671190159373220,13470429448852008,22644027083730312,26670095463382268,35370074146748284⟩,⟨3204815200,8999145012175083,13199669219345450,22198811026705336,12828980482543240,21994270697063524,26028646497073496,35193936711593776⟩]
private theorem credit : claim92 p_4_4_4_0_0 mn introIndices startCap (flat92 63433358578312000) qs92 = true := by decide +kernel
private theorem amount : price p_4_4_4_0_0 lg 63433358578312000 ≤ 118762572417875102 := by decide +kernel
theorem cert : Cert p_4_4_4_0_0 vx1 118762572417875102 := approve _ lg mn tickets _ success 63433358578312000 qs92 credit amount
theorem total : totalFee p_4_4_4_0_0 118762572417875102 ≤ 122378446368819678 := by decide +kernel
end p_4_4_4_0_0_v
namespace p_2_2_0_0_0_v
private def lg : Ledger := ⟨vx1,![482621246039,37037720009,1425446510,272923400],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![372382353937,76989966246,3473532769,481633385],
![0,0,9400091156,0],
vx0,
![0,0,0,208033497],
![0,143212504403,0,0],
![4209110456290,0,19148785583,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,232094460454,810851004],
![30803803918858,936796120437,0,0],
![517039145221,7021643737,0,0],
![26733130061098,270166238824,0,0],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1164446075197,92504086398,15408134199,512602426]
  | some i => match i.val with
    | 1 => ![720380592706,55813585971,13372966846,223248217]
    | 3 => ![1484190994706,71056680865,19752495262,195743277]
    | 4 => ![1113773838077,66714302583,16382767036,209081837]
    | 5 => ![1200800436057,92831532360,14771336166,497108690]
    | 7 => vx41
    | 9 => ![1314022419916,94142451408,16172214926,492174137]
    | 10 => vx41
    | 12 => ![2095363524046,108774875176,23787358236,464038477]
    | 13 => vx41
    | 15 => ![1966500386206,101945845278,20793466786,468678357]
    | 16 => ![2436657041059,119602170660,27954877886,451748197]
    | 17 => ![1927543592485,108597721471,23711170726,476806177]
    | 18 => vx41
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt1,rt3,rt1,(170096628,1534000),rt2,(192166866,1350023),rt1,rt3,(111177414,2430184),rt0,rt4,rt0,rt1,rt0,rt1,rt1,rt2,(128276171,2083230),(105919841,2555579),rt4,(289031295,856361),(190046343,1367591),(181182235,1441028)] [rt645,rt645,rt645,rt645,rt645,rt645,(59430510,4661290),(59430510,4661290),(118165614,2277411),(118165614,2277411),(59430510,4661290),rt431,rt431,rt431,(218216931,1174514),rt431,rt431,rt431,(218216931,1174514),rt431,rt431,(190809493,1361268),(191037733,1359377),(190046343,1367591),(181182235,1441028)],
quote90 11901 71055895993 6383645334 250671290 991188 176948434 1476105 [rt1,rt0,rt1,rt1,rt2,rt6,rt0,rt0,rt0,rt3,(165080759,1591297),rt3,rt2,rt3,rt2,rt0,rt0,rt2,rt6,(145754331,1816399),(119905969,2243987),rt4,rt4,(192320198,1348752),(182737857,1428140)] [rt3,rt3,rt3,rt3,rt3,rt3,(88244844,3094347),(88244844,3094347),(175457122,1488460),rt2,(88244844,3094347),rt432,rt432,rt432,rt0,rt432,rt432,rt432,rt0,rt432,rt432,(194899548,1327383),(195407273,1323176),(192320198,1348752),(182737857,1428140)],
quote90 11901 66713520699 6550714841 215562662 1189508 162205550 1624140 [rt4,rt2,rt0,rt0,rt0,rt1,rt4,rt0,rt0,rt0,(138939825,1919048),rt0,rt0,rt0,rt1,rt3,rt0,rt0,rt1,(136522198,1955465),(113123265,2383775),(459161298,472753),(292150258,845398),(191217471,1357888),(181983443,1434391)] [rt646,rt646,rt646,rt646,rt646,rt646,(74271062,3700885),(74271062,3700885),(147673066,1790145),(147673066,1790145),(74271062,3700885),rt433,rt433,rt433,rt1,rt433,rt433,rt433,rt1,rt433,rt433,(192966749,1343396),(193099240,1342298),(191217471,1357888),(181983443,1434391)],
quote90 11901 92830635241 5424153274 135516770 1970611 0 0 [rt0,rt0,rt2,rt0,rt0,rt3,rt3,rt0,rt9,rt13,(111022071,2433889),rt3,rt0,rt3,rt0,rt3,rt0,rt0,rt0,(128201985,2084655),(105879535,2556540),rt4,rt4,(190039790,1367645),(181177751,1441066)] [rt647,rt647,rt647,rt647,rt647,rt647,(59347470,4667857),(59347470,4667857),(118000506,2280582),(118000506,2280582),(59347470,4667857),rt434,rt434,rt434,rt0,rt434,rt434,rt434,rt1,rt434,rt434,(190803977,1361314),(191019187,1359531),(190039790,1367645),(181177751,1441066)],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt2,rt0,rt1,rt4,rt1,(164645125,1596273),rt1,rt0,rt0,(176039909,1483632),rt707,rt0,rt4,rt0,rt1,rt4,rt1,rt14,rt1,rt843,rt708,rt14,rt4,rt33,rt26] [rt83,rt83,rt83,rt83,rt83,rt83,rt187,rt187,rt298,rt298,rt187,rt59,rt59,rt59,rt435,rt59,rt59,rt59,rt435,rt59,rt59,rt54,rt54,rt33,rt26],
quote90 11901 94141569991 5344790434 148368874 1782197 0 0 [rt3,rt2,rt2,rt2,rt0,rt0,rt1,rt0,rt4,rt0,(119012329,2261150),rt1,rt0,rt0,rt0,rt0,rt4,rt1,rt4,(132040011,2022982),(107952741,2507094),rt1,(290454923,851357),(190376851,1364853),(181408346,1439155)] [rt648,rt648,rt648,rt648,rt648,rt648,(63618707,4346179),(63618707,4346179),(126493002,2117478),(126493002,2117478),(63618707,4346179),rt436,rt436,rt436,rt1,rt436,rt436,rt436,(222405128,1150856),rt436,rt436,(191168609,1358293),(191978693,1351582),(190376851,1364853),(181408346,1439155)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt2,rt1,rt0,rt0,(164645125,1596273),rt0,rt0,rt4,(176039909,1483632),rt707,rt2,rt4,rt1,rt4,rt2,rt2,rt4,rt2,rt843,rt708,rt4,rt4,rt33,rt26] [rt83,rt83,rt83,rt83,rt83,rt83,rt187,rt187,rt298,rt298,rt187,rt59,rt59,rt59,rt1,rt59,rt59,rt59,rt435,rt59,rt59,rt54,rt54,rt33,rt26],
quote90 11901 108773997864 4322234206 218232575 1174426 0 0 [rt3,rt0,rt2,rt0,rt0,rt44,rt0,rt1,rt0,rt6,(174152838,1499266),rt6,rt44,rt6,rt9,rt2,rt2,rt0,rt3,(152903417,1730399),(122259872,2198778),rt14,rt1,(192702894,1345582),(182999672,1425971)] [rt649,rt649,rt649,rt649,rt649,rt649,(93094375,2926331),(93094375,2926331),rt3,rt3,(93094375,2926331),rt437,rt437,rt437,rt0,rt437,rt437,rt437,rt0,rt437,rt437,(195238569,1324574),(197191615,1308393),(192702894,1345582),(182999672,1425971)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt1,rt3,rt1,rt1,(164645125,1596273),rt0,rt3,rt0,rt2,rt707,rt1,rt1,rt0,rt1,rt1,rt0,rt1,rt2,rt843,rt708,rt1,rt604,rt33,rt26] [rt83,rt83,rt83,rt83,rt83,rt83,rt187,rt187,rt298,rt298,rt187,rt59,rt59,rt59,rt435,rt59,rt59,rt59,rt435,rt59,rt59,rt54,rt54,rt33,rt26],
quote90 11901 101944944399 4205057498 190765678 1361631 0 0 [rt1,rt2,rt1,rt2,rt2,rt1,rt6,rt2,rt6,rt2,rt2,rt0,rt0,rt2,rt2,rt9,rt1,rt2,rt2,(144700974,1832266),(119900262,2244096),rt4,rt4,(192319270,1348760),rt26] [rt650,rt650,rt650,rt650,rt650,rt650,(88233088,3094754),(88233088,3094754),rt3,(175433747,1488654),(88233088,3094754),rt438,rt438,rt438,rt3,rt438,rt438,rt438,rt0,rt438,rt438,(193339091,1340311),(195143934,1325358),(192319270,1348760),rt26],
quote90 3310 119601377538 27356140 250671290 991188 0 0 [rt4,rt1,rt4,rt0,rt4,rt1,rt0,(283531204,875692),rt2,rt3,(198238484,1299720),rt2,rt4,rt0,rt3,rt3,rt2,rt4,rt0,(164321279,1599972),(128509297,2078753),rt4,(302664937,808441),(193718920,1337164),(183694771,1420213)] [rt0,rt0,rt0,rt0,rt0,rt0,(105969493,2554395),(105969493,2554395),(210699019,1216981),(210699019,1216981),(105969493,2554395),rt439,rt439,rt439,rt4,rt439,rt439,rt439,rt4,rt439,rt439,(197351152,1307072),(200049010,1284720),(193718920,1337164),(183694771,1420213)],
quote90 11901 108596918904 4667662297 217533603 1178374 0 0 [rt9,rt3,rt3,rt4,rt0,rt0,rt3,rt13,rt4,rt1,rt3,rt0,rt9,rt2,rt2,rt1,rt6,rt6,rt44,(152694683,1732783),(119186925,2257796),rt1,(298267313,823898),(192203296,1349721),(182657880,1428803)] [rt651,rt651,rt651,rt651,rt651,rt651,(86763464,3146926),(86763464,3146926),rt2,rt3,(86763464,3146926),rt440,rt440,rt440,rt1,rt440,rt440,rt440,rt1,rt440,rt440,(191647321,1354327),(197142361,1308801),(192203296,1349721),(182657880,1428803)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,rt0,rt2,rt4,rt0,rt2,rt4,(187463822,1388987),rt0,(176039909,1483632),rt707,rt4,rt4,rt4,rt4,rt4,rt1,rt1,rt0,rt843,rt708,rt4,rt1,rt33,rt26] [rt83,rt83,rt83,rt83,rt83,rt83,rt187,rt187,rt298,rt298,rt187,rt59,rt59,rt59,rt435,rt59,rt59,rt59,rt435,rt59,rt59,rt54,rt54,rt33,rt26],
quote90 11901 92503130820 5558491761 141358960 1882608 0 0 [rt2,rt0,rt1,rt1,rt1,rt0,rt3,rt0,rt2,rt0,rt707,rt1,rt4,rt0,rt0,rt0,rt0,rt1,rt2,(129946639,2054515),rt708,rt4,(289663130,854140),rt33,rt26] [rt83,rt83,rt83,rt83,rt83,rt83,rt187,rt187,rt298,rt298,rt187,rt59,rt59,rt59,rt1,rt59,rt59,rt59,rt435,rt59,rt59,rt54,(191455350,1355917),rt33,rt26]]
private theorem success : checkAll p_2_2_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19648952147537276,38228835870861600,36242262976662136,48913503545876808,31914917680666480,44059729875108400,45338554859342528,51574723899674816⟩,⟨19648948445832528,32653322589672160,31716810867014244,41713505702603088,28725762940348136,38397165872038112,39087764633288304,45751488256727504⟩,⟨19648947755820984,28946611929920104,26437120367735700,34525193798656176,24800653279735248,32745829103574500,31044218328072856,37779803408733456⟩,⟨19648947508090184,26784364199840668,26437120120004900,32644246241408984,24800653032004448,30898113547974104,31044218080342056,36213388025965296⟩,⟨19263537000867152,26274691440247824,25682878579927516,31542414561028956,24405144615223508,30163445581295956,30017087783784260,34981651348013404⟩,⟨14635332952173964,26274690869867008,24880460312164156,30883948600550500,21097048334463548,29664886787703844,28746987393593708,33931243459838756⟩,⟨12710270898650980,23354473416418972,21953264719599048,29567001473501588,17775076029489178,28424881054516788,25477036654325520,31972205336673812⟩,⟨10069816117403484,20798864178676572,20958768955934388,27738986579997288,17775067862446322,25867926692653788,25477028487282664,30412751075733812⟩,⟨26301746604,11088154438953900,18780976067475804,26350959778980744,9788187872433304,21087284183093308,22945161354238536,28897471551560660⟩,⟨22758743832,9727644376048392,18780972524473032,25422123878738072,9788184329430532,19700888454733480,22945157811235764,28167123199070512⟩,⟨22610073640,9727644227378200,18780972375802840,25422123730067880,9788184180760340,19700888306063288,22945157662565572,28167123050400320⟩,⟨20333654936,8333122768059192,9471954219916282,24470068287478336,9788181904341636,18279834039653600,19260115790602980,27418517344257056⟩,⟨20233226256,8333122667630512,9471954119487602,17805056553891858,9322078871975494,17806181021529950,18794012758236840,27278114907791296⟩]
private theorem credit : claim92 p_2_2_0_0_0 mn introIndices startCap (flat92 53597572588123184) qs92 = true := by decide +kernel
private theorem amount : price p_2_2_0_0_0 lg 53597572588123184 ≤ 119577692498061282 := by decide +kernel
theorem cert : Cert p_2_2_0_0_0 vx1 119577692498061282 := approve _ lg mn tickets _ success 53597572588123184 qs92 credit amount
theorem total : totalFee p_2_2_0_0_0 119577692498061282 ≤ 123193566449005858 := by decide +kernel
end p_2_2_0_0_0_v
namespace p_8_8_0_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx31,
vx0,
vx46,
![0,108873343828,0,0],
![0,0,20183332748,0],
![660915945787,0,0,791311171],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,58285365367,2428267390,0],
![26183321340108,1235663019628,175765890747,1225254657],
vx0,
![23015277470368,0,0,0],
![24297378560136,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx25
  | some i => match i.val with
    | 1 => ![720380439626,55813544323,13372966660,223247881]
    | 3 => ![1365029560626,70854979372,22062187303,149640842]
    | 4 => ![1109525541121,66904467106,16449806636,188101301]
    | 5 => vx25
    | 7 => vx25
    | 9 => ![2355401053906,116789409239,23690947754,389242938]
    | 10 => vx25
    | 12 => ![3002151436314,128567690684,27645106356,300401350]
    | 13 => vx25
    | 15 => ![2642880410746,121238180219,23167838594,344357122]
    | 16 => ![3252639505314,134674342889,30766709864,276459810]
    | 17 => ![2544016521314,119666649494,21935786854,467156748]
    | 18 => vx25
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt2,rt2,rt3,rt0,rt0,rt2,rt697,rt1,rt1,rt698,rt2,(271497896,917987),rt3,rt3,rt1,rt0,(246752299,1013325),rt1,(115224401,2333900),(62758906,4406727),rt4,rt1,(150856676,1753779),(156666734,1687410)] [rt38,rt38,rt38,rt38,rt38,rt38,rt135,rt135,rt290,rt290,rt135,rt570,rt570,rt570,(129296417,2064310),rt570,rt570,rt570,(129296417,2064310),rt570,(94496537,2877753),(150856775,1753778),(150856775,1753778),(150856676,1753779),(156666734,1687410)],
quote90 11901 70854195132 6391405617 250671290 991188 176286611 1481588 [rt3,rt0,rt0,rt1,rt0,rt2,rt1,rt0,rt0,rt9,rt1,rt6,rt0,rt6,rt13,rt1,rt0,rt0,rt3,(139030485,1917682),(74563073,3684940),rt1,(237243753,1067037),(156808197,1685795),(157979665,1672413)] [rt652,rt652,rt652,rt652,rt652,rt652,(128682761,2075422),(128682761,2075422),rt2,(164454856,1598446),(128682761,2075422),rt441,rt441,rt441,(153615458,1722265),rt441,rt441,rt441,rt3,rt441,rt441,(156808296,1685793),(156808296,1685793),(156808197,1685795),(157979665,1672413)],
quote90 11901 66903684524 6543398436 216444763 1184525 162869309 1616558 [rt0,rt1,rt2,rt2,rt2,rt0,rt2,(172174599,1515655),rt4,rt3,rt1,rt2,rt1,rt1,rt0,rt2,rt0,rt1,rt4,(123654098,2172001),(69884541,3940410),rt14,(231427814,1099889),(152964101,1729706),(157459290,1678357)] [rt244,rt244,rt244,rt244,rt244,rt244,rt364,rt364,rt828,rt828,rt364,rt571,rt571,rt571,(143976708,1843176),rt571,rt571,rt571,(143976708,1843176),rt571,(105225657,2572135),(152964199,1729705),(152964199,1729705),(152964101,1729706),(157459290,1678357)],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt1,rt0,rt0,rt3,rt0,rt0,rt6,rt87,rt2,rt6,rt3,rt9,rt0,rt3,rt3,rt0,rt0,rt2,rt2,rt258,rt653,rt1,rt2,rt50,rt45] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt31,rt31,rt31,rt259,rt31,rt31,rt31,rt259,rt31,rt31,rt51,rt51,rt50,rt45],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt2,rt0,rt1,(297437113,826816),rt2,rt62,rt1,rt87,rt2,rt2,rt97,rt1,rt4,rt0,rt2,rt1,rt0,(236392027,1071848),rt1,rt258,rt653,rt4,rt1,rt50,rt45] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt31,rt31,rt31,rt259,rt31,rt31,rt31,rt259,rt31,rt31,rt51,rt51,rt50,rt45],
quote90 11901 116788600077 4438927498 217348071 1179422 0 0 [rt2,rt1,rt0,rt0,rt0,(272309664,915133),rt2,(189691174,1370533),rt1,rt0,(199979938,1285293),rt3,rt0,rt1,rt0,rt3,rt1,rt0,rt1,(130564747,2045205),(63990178,4320020),rt4,(234041687,1085124),(154691763,1709971),(156803683,1685846)] [rt654,rt654,rt654,rt654,rt654,rt654,(106900396,2532192),(106900396,2532192),(136617284,1954033),(136617284,1954033),(106900396,2532192),rt442,rt442,rt442,(131833094,2026099),rt442,rt442,rt442,(131833094,2026099),rt442,rt442,(154691862,1709970),(154691862,1709970),(154691763,1709971),(156803683,1685846)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt1,rt0,rt0,rt0,rt62,rt1,rt87,rt1,rt0,rt97,rt0,rt1,rt1,rt14,rt0,rt1,rt0,rt1,rt258,rt653,rt4,rt275,rt50,rt45] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt31,rt31,rt31,rt259,rt31,rt31,rt31,rt259,rt31,rt31,rt51,rt51,rt50,rt45],
quote90 11901 128566905279 3454227238 202924386 1260898 0 0 [rt0,rt1,rt0,rt0,rt0,rt1,rt2,rt1,rt0,rt6,rt0,rt9,rt13,rt3,rt6,rt0,rt2,rt1,rt2,(141398058,1882019),(75832820,3623271),rt0,(238139260,1061978),(157400091,1679033),(158120894,1670800)] [rt655,rt655,rt655,rt655,rt655,rt655,(131298705,2034149),(131298705,2034149),(167797998,1560258),(167797998,1560258),(131298705,2034149),rt443,rt443,rt443,(156231403,1692383),rt443,rt443,rt443,(156231403,1692383),rt443,rt443,(157400189,1679032),(157400189,1679032),(157400091,1679033),(158120894,1670800)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,(297437123,826816),rt0,rt4,rt1,rt62,rt4,rt87,rt1,rt2,rt97,rt4,(260098642,958053),rt2,rt0,rt4,rt0,(236392027,1071848),rt0,rt258,rt653,rt4,rt275,rt50,rt45] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt31,rt31,rt31,rt259,rt31,rt31,rt31,rt259,rt31,rt31,rt51,rt51,rt50,rt45],
quote90 11901 121237363138 3283587172 202924386 1260898 0 0 [rt1,rt2,rt0,rt2,rt3,rt1,rt6,(186058472,1400630),rt6,rt9,rt2,rt1,rt0,rt9,rt2,rt2,rt2,rt1,rt2,(129131571,2066802),(69254211,3979461),rt2,(233499605,1088186),(154333469,1714063),(157389181,1679158)] [rt656,rt656,rt656,rt656,rt656,rt656,(117745400,2285482),(117745400,2285482),(150477055,1758115),rt2,(117745400,2285482),rt444,rt444,rt444,(142678097,1862737),rt444,rt444,rt444,(142678097,1862737),rt444,rt444,(154333568,1714062),(154333568,1714062),(154333469,1714063),(157389181,1679158)],
quote90 0 134673558691 0 202924386 1260898 0 0 [rt4,rt1,rt4,rt1,rt14,rt0,rt2,(238828412,1058085),rt2,rt2,rt4,rt0,rt4,rt0,rt2,rt0,rt2,(316189346,760906),rt1,(149950397,1764131),(80419504,3405738),rt4,(241374083,1043705),(159538175,1654610),(158631053,1664972)] [rt657,rt657,rt657,rt657,rt657,rt657,(140748229,1891807),(140748229,1891807),(179874364,1451864),(179874364,1451864),(140748229,1891807),rt445,rt445,rt445,(165680927,1584441),rt445,rt445,rt445,(165680927,1584441),rt445,rt445,(159538274,1654609),(159538274,1654609),(159538175,1654610),(158631053,1664972)],
quote90 11901 119665834955 4215245272 201245677 1274806 0 0 [rt3,rt3,rt6,rt0,rt0,rt0,rt0,rt0,rt1,rt2,rt3,rt2,rt13,rt1,rt2,rt0,rt13,rt13,rt6,(125756087,2131631),(67443913,4092174),rt0,(232222867,1095398),(153489598,1723703),(157187829,1681458)] [rt658,rt658,rt658,rt658,rt658,rt658,(114015810,2362488),(114015810,2362488),(145710688,1817056),(145710688,1817056),(114015810,2362488),rt446,rt446,rt446,(138948507,1918917),rt446,rt446,rt446,(138948507,1918917),rt446,rt446,(153489697,1723702),rt2,(153489598,1723703),(157187829,1681458)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt0,(297437113,826816),rt0,rt62,rt4,rt87,rt0,rt1,rt97,rt14,rt4,rt4,rt4,rt1,rt0,rt1,rt1,rt258,rt653,rt4,rt1,rt50,rt45] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt31,rt31,rt31,rt259,rt31,rt31,rt31,rt259,rt31,rt31,rt51,rt51,rt50,rt45],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt2,rt1,rt0,rt1,rt62,rt2,rt87,rt0,rt2,rt97,rt0,rt1,rt0,rt0,rt1,rt3,(236392027,1071848),rt2,rt258,rt653,rt14,rt1,rt50,rt45] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt31,rt31,rt31,rt259,rt31,rt31,rt31,rt259,rt31,rt31,rt51,rt51,rt50,rt45]]
private theorem success : checkAll p_8_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨29484726950398980,48064610673723296,46078037779523840,58749278348738504,41750692483528184,53895504677970104,55174329662204232,61410498702536520⟩,⟨29484725847033804,42489099990873432,41552588268215520,51549283103804368,38561540341549408,48232943273239384,48923542034489592,55587265657928776⟩,⟨28628267269022568,36418805251071384,36272898292329728,44360971723250200,34636431204329284,42581607028168528,40879996252666888,47615581333327488⟩,⟨23592739352892236,34607048618922536,36272894679262000,42480020800666088,33465154325226936,40733888107231208,40879992639599160,46049162585222416⟩,⟨21980718903716100,33820308747977744,34863985037087812,41123724220297480,31945631364436700,39757947871266088,39628346942100352,44790614894197552⟩,⟨19191179349368208,32910159013705324,33253576329329456,40210796845170616,27299911645702992,37338421403098528,37973849268616280,43655026686773264⟩,⟨13478958133398548,29078460621758948,29235747310548940,38124899011674664,23599437676507620,35437422960098184,33585703451375392,40973720539644368⟩,⟨13478957390666224,25333124782753612,27946842198367404,35990673035338728,22928227592693452,32383203740010608,33585702708643068,39199906836325328⟩,⟨7184044696,11974375466490908,25053264446429856,33859162594424388,13470433325659140,25676934668395168,30223256424166216,37071680266618784⟩,⟨7033491688,10505127673919960,25053264295876848,32778684143503956,13470433175106132,24179204291739576,30223256273613208,36231382712083872⟩,⟨6840866744,10505127481295016,25053264103251904,32778683950879012,13470432982481188,24179204099114632,30223256080988264,36231382519458928⟩,⟨6478547988,8999148285907871,13199672493078238,31671193330683644,13470432620162432,22644030255040736,26670098634692692,35370077318058708⟩,⟨6375968020,8999148183327903,13199672390498270,22198814197858156,12828983653696060,21994273868216344,26028649668226316,35193939882746596⟩]
private theorem credit : claim92 p_8_8_0_0_0 mn introIndices startCap (flat92 63433335233724272) qs92 = true := by decide +kernel
private theorem amount : price p_8_8_0_0_0 lg 63433335233724272 ≤ 112257476133019142 := by decide +kernel
theorem cert : Cert p_8_8_0_0_0 vx1 112257476133019142 := approve _ lg mn tickets _ success 63433335233724272 qs92 credit amount
theorem total : totalFee p_8_8_0_0_0 112257476133019142 ≤ 115873350083963718 := by decide +kernel
end p_8_8_0_0_0_v
namespace p_4_4_0_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,3037217616,726725462,239967687],
vx0,
![0,0,29461592244,0],
vx0,
![0,1082376226655,0,0],
![1194951384954,0,0,1431766650],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,222471634407,0],
vx0,
![30451844691016,0,0,80000906],
![2239915561921,348773029375,0,0],
![26000460197342,0,0,0],
vx45] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx33
  | some i => match i.val with
    | 1 => ![720380462574,55813532827,13372966672,223247218]
    | 3 => ![1583343872628,72002406835,17830622355,168781873]
    | 4 => ![1254013011342,65824354466,14169689875,204245163]
    | 5 => ![2144254634368,114490952910,16953919375,429532552]
    | 7 => vx33
    | 9 => ![2383772046642,115439332921,23653617024,400569820]
    | 10 => vx33
    | 12 => ![3097173333950,130213650437,26539212218,350862660]
    | 13 => vx33
    | 15 => ![2832615131598,117429059714,20423545680,393875720]
    | 16 => ![3413884253837,129437737427,26992451595,353474600]
    | 17 => ![2577875443482,117380671214,20382412634,832862680]
    | 18 => vx33
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt1,rt0,rt0,rt2,rt2,(130683598,2043414),rt4,rt0,(161479097,1632439),rt4,rt2,rt1,rt0,rt2,rt3,rt0,rt2,(174417135,1497076),(63779209,4334876),rt4,rt1,(185095205,1408610),(178151394,1466139)] [rt38,rt38,rt38,rt38,rt38,rt38,(90075125,3030935),(90075125,3030935),rt38,rt38,(134407824,1987315),rt447,rt447,rt447,rt2,rt447,rt447,rt447,(204599987,1251433),rt447,rt447,(177069183,1475104),(185446219,1405702),(185095205,1408610),(178151394,1466139)],
quote90 11901 72001533836 6347262654 202924386 1260898 176540755 1479482 [rt0,rt1,rt2,rt1,rt1,rt2,rt2,(161639539,1630606),rt2,rt6,rt6,rt9,rt2,rt3,rt6,rt1,rt2,rt1,rt9,(217630122,1177829),(79580925,3445425),rt4,rt4,(187664236,1387326),(179908957,1451577)] [rt255,rt255,rt255,rt255,rt255,rt255,(111904253,2412849),(111904253,2412849),rt6,rt3,rt3,rt448,rt448,rt448,rt3,rt448,rt448,rt448,rt3,rt448,rt448,(181572039,1437799),(188499408,1380407),(187664236,1387326),(179908957,1451577)],
quote90 11901 65823442432 6584959910 186443225 1397442 140293895 1898651 [rt1,rt0,rt1,rt0,rt0,rt0,rt0,(136216394,1960072),rt0,rt0,rt2,rt1,rt0,rt4,rt0,rt2,rt2,rt2,rt4,(201138845,1275691),(73550551,3740228),rt1,(281397215,883193),(185991821,1401182),(179238222,1457134)] [rt6,rt6,rt6,rt6,rt6,rt6,(94303615,2884436),(94303615,2884436),rt842,rt842,(165753722,1583609),rt449,rt449,rt449,(235945885,1074368),rt449,rt449,rt449,(235945885,1074368),rt449,rt449,(179853624,1452036),(185991920,1401181),(185991821,1401182),(179238222,1457134)],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt0,rt0,rt3,rt0,rt0,rt62,rt13,rt659,rt3,rt6,rt297,rt3,rt1,rt9,rt1,rt1,rt1,rt0,rt0,rt2,rt81,rt1,rt599,rt37,rt35] [rt10,rt10,rt10,rt10,rt10,rt10,rt260,rt260,rt10,rt10,rt660,rt11,rt11,rt11,rt2,rt11,rt11,rt11,rt6,rt11,rt11,rt65,rt82,rt37,rt35],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt0,rt1,rt1,rt4,rt0,rt62,(249023113,1000498),rt659,rt2,rt3,rt297,rt0,rt1,rt3,rt0,rt0,rt0,rt1,rt0,rt86,rt81,rt14,rt599,rt37,rt35] [rt10,rt10,rt10,rt10,rt10,rt10,rt260,rt260,rt10,rt10,rt660,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt0,rt11,rt11,rt65,rt82,rt37,rt35],
quote90 11901 115438488931 4492930855 217005591 1181357 0 0 [rt0,rt1,rt2,rt1,rt0,rt1,rt0,(169307876,1543010),rt2,rt1,(168226678,1555361),rt0,rt1,rt1,rt1,rt2,rt4,rt2,rt4,(179204978,1457410),(65529982,4211585),rt4,rt1,(185379844,1406252),(178346125,1464525)] [rt179,rt179,rt179,rt179,rt179,rt179,(92790585,2936856),(92790585,2936856),rt179,rt179,(140024202,1902714),rt450,rt450,rt450,rt1,rt450,rt450,rt450,rt0,rt450,rt450,(177181111,1474177),(189255737,1374141),(185379844,1406252),(178346125,1464525)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt0,rt0,rt0,rt2,rt62,rt3,rt659,rt1,rt1,rt297,rt0,rt1,rt4,rt4,rt3,rt3,rt1,rt1,rt86,rt81,rt4,rt4,rt37,rt35] [rt10,rt10,rt10,rt10,rt10,rt10,rt260,rt260,rt10,rt10,rt660,rt11,rt11,rt11,rt61,rt11,rt11,rt11,rt61,rt11,rt11,rt65,rt82,rt37,rt35],
quote90 11901 130212812551 3382046888 202924386 1260898 0 0 [rt0,rt1,rt1,rt0,rt0,rt4,rt0,(189346731,1373387),rt2,rt2,rt0,rt6,rt3,rt3,rt9,rt0,rt2,rt0,rt9,(214928624,1193089),(78593067,3492298),rt4,rt4,(187503631,1388657),(179799081,1452488)] [rt661,rt661,rt661,rt661,rt661,rt661,(131086156,2037350),(131086156,2037350),rt2,rt6,rt3,rt451,rt451,rt451,rt3,rt451,rt451,rt451,rt3,rt451,rt451,(181290539,1440131),(191232172,1357766),(187503631,1388657),(179799081,1452488)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt1,rt2,rt4,rt0,rt62,(249023113,1000498),rt659,rt4,rt0,rt297,rt4,rt1,rt4,rt2,rt0,rt0,rt2,rt0,rt86,rt81,rt4,rt599,rt37,rt35] [rt10,rt10,rt10,rt10,rt10,rt10,rt260,rt260,rt10,rt10,rt660,rt11,rt11,rt11,rt61,rt11,rt11,rt11,rt61,rt11,rt11,rt65,rt82,rt37,rt35],
quote90 11901 117428197165 3465525655 187371909 1389748 0 0 [rt1,rt1,rt2,rt0,rt2,rt0,rt3,(146876825,1799490),rt6,rt0,(199902265,1285936),rt4,rt0,rt2,rt2,rt3,rt1,rt1,rt1,rt2,(73748745,3729406),rt14,rt4,rt37,rt35] [rt257,rt257,rt257,rt257,rt257,rt257,(101683913,2668202),(101683913,2668202),rt6,rt6,(166389514,1576347),rt452,rt452,rt452,rt1,rt452,rt452,rt452,rt1,rt452,rt452,(177734542,1469592),(187043359,1392470),rt37,rt35],
quote90 0 129436768538 0 247637098 1008327 0 0 [rt4,rt3,rt14,rt0,rt14,rt2,rt0,(192494224,1347310),rt4,rt0,rt0,rt14,rt2,rt1,rt0,rt1,rt0,rt3,rt3,(230787955,1103504),(84392358,3243659),rt1,rt4,(188446476,1380845),(180444113,1447144)] [rt207,rt207,rt207,rt207,rt207,rt207,(133265190,2004527),(133265190,2004527),rt207,rt207,(200533605,1280705),rt453,rt453,rt453,rt2,rt453,rt453,rt453,rt4,rt453,rt453,(181074685,1441920),(191542610,1355194),(188446476,1380845),(180444113,1447144)],
quote90 11901 117379874516 4308678759 186994541 1392874 0 0 [rt6,rt3,rt6,rt2,rt2,rt0,rt3,(146591178,1803793),rt2,rt0,rt2,rt0,rt2,rt1,rt13,rt0,rt3,rt6,rt3,rt0,(69084208,3990046),rt4,rt4,rt37,rt35] [rt454,rt454,rt454,rt454,rt454,rt454,(101486158,2673937),(101486158,2673937),rt454,rt454,(151425953,1747276),rt455,rt455,rt455,rt2,rt455,rt455,rt455,rt1,rt455,rt455,rt65,(149413178,1770268),rt37,rt35],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt0,rt3,rt1,rt2,rt62,rt1,rt659,rt4,rt0,rt297,rt14,rt3,rt4,rt14,rt1,rt1,rt2,rt0,rt86,rt81,rt4,rt1,rt37,rt35] [rt10,rt10,rt10,rt10,rt10,rt10,rt260,rt260,rt10,rt10,rt660,rt11,rt11,rt11,rt61,rt11,rt11,rt11,rt61,rt11,rt11,rt65,rt82,rt37,rt35],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt2,rt2,rt1,rt2,rt62,rt2,rt659,rt4,rt0,rt2,rt1,rt1,rt4,rt1,rt0,rt0,rt0,rt0,rt86,rt81,rt4,rt0,rt37,rt35] [rt10,rt10,rt10,rt10,rt10,rt10,rt260,rt260,rt10,rt10,rt660,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt61,rt11,rt11,rt65,rt82,rt37,rt35]]
private theorem success : checkAll p_4_4_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨29484722941782632,48064606665106960,46078033770907496,58749274340122168,41750688474911840,53895500669353752,55174325653587896,61410494693920176⟩,⟨29484722067690640,42489096211530280,41552584488872360,51549279324461208,38561536562206256,48232939493896216,48923538255146432,55587261878585616⟩,⟨28628263359699732,36418801341748552,36272894383006904,44360967813927392,34636427295006448,42581603118845696,40879992343344040,47615577424004656⟩,⟨23592737200934912,34607046466965216,36272892527304688,42480018648708784,33465152173269604,40733885955273896,40879990487641824,46049160433265088⟩,⟨21980718418170588,33820308262432228,34863984551542300,41123723734751984,31945630878891172,39757947385720576,39628346456554824,44790614408652032⟩,⟨19191178596984344,32806130766502252,33253575576945628,40210796092786808,27299910893319152,37370429110659088,37973848516232440,43655025934389416⟩,⟨15636889465824446,28515545768273476,29235745009029332,38095174568778152,24932217767119368,35437420658578572,33585701149855784,40973718238124768⟩,⟨13072220971544540,25423465683084980,28048522147805848,35968083654913948,22928224268419780,32383200415737064,33585699384369504,39199903512051760⟩,⟨1456258502567786,11492916983706662,25053261466424404,33859159614418976,17198490724821836,24444389277317828,30223253444160788,37071677286613360⟩,⟨1456258368304982,10261425011267310,25053261332161624,32778681179788736,17198490590559032,23555321836000300,30223253309897984,36231379748368648⟩,⟨1456258139368816,10261424782331144,25053261103225456,32778680950852568,17198490361622866,23555321607064136,30223253080961816,36231379519432480⟩,⟨3644525136,8999145451885019,13199669659055386,31671190496660792,13470429786139580,22644027421017884,26670095800669840,35370074484035856⟩,⟨3541983328,8999145349343211,13199669556513578,22198811363873464,12828980819711368,21994271034231652,26028646834241624,35193937048761904⟩]
private theorem credit : claim92 p_4_4_0_0_0 mn introIndices startCap (flat92 63433325838223496) qs92 = true := by decide +kernel
private theorem amount : price p_4_4_0_0_0 lg 63433325838223496 ≤ 125397246717428019 := by decide +kernel
theorem cert : Cert p_4_4_0_0_0 vx1 125397246717428019 := approve _ lg mn tickets _ success 63433325838223496 qs92 credit amount
theorem total : totalFee p_4_4_0_0_0 125397246717428019 ≤ 129013120668372595 := by decide +kernel
end p_4_4_0_0_0_v
namespace p_8_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx31,
vx0,
![0,0,22812131332,0],
vx0,
![0,133034571072,0,0],
![1601678042976,0,0,709000306],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,382895333,189053135926,0],
![75340474148420,877802344852,0,1155290791],
vx0,
![0,229808192851,0,0],
![0,161793724715,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx26
  | some i => match i.val with
    | 1 => ![720380439629,55813541865,13372966674,223247532]
    | 3 => ![1423272071353,71606508849,20933277116,147577412]
    | 4 => ![1061133623149,69070655199,17213465819,179377452]
    | 5 => vx26
    | 7 => vx26
    | 9 => ![2371143485213,116040414252,23670233604,386274374]
    | 10 => vx26
    | 12 => ![2914773616121,122272496721,27612854958,310808134]
    | 13 => vx26
    | 15 => ![2574699433217,117979409283,24153997281,414920519]
    | 16 => ![3324723215317,129010913148,29079447136,276410319]
    | 17 => ![2560956705701,117805898340,21234196996,366028039]
    | 18 => vx26
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt3,rt0,rt0,rt1,(207950741,1232506),rt2,rt697,rt2,rt3,rt698,rt2,rt4,rt2,rt1,rt1,rt2,(314481752,766908),rt1,(121995677,2203852),(79985195,3426242),rt4,(242053362,1039868),(159987151,1649481),(162339359,1622612)] [rt38,rt38,rt38,rt38,rt38,rt38,rt135,rt135,rt290,rt290,rt135,rt572,rt572,rt572,(164786160,1594662),rt572,rt572,rt572,(164786160,1594662),rt572,(99267146,2738281),(159987250,1649480),(159987250,1649480),(159987151,1649481),(162339359,1622612)],
quote90 11901 71605725690 6362491064 250671290 991188 178752540 1461158 [rt0,rt0,rt2,rt0,rt0,rt2,rt0,rt3,rt2,rt13,rt0,rt6,rt2,rt9,rt2,rt0,rt0,rt0,rt13,(142708856,1862274),(92855841,2934596),rt3,(249887881,995613),(165165446,1590329),(163770910,1606259)] [rt662,rt662,rt662,rt662,rt662,rt662,(130879929,2040457),(130879929,2040457),rt2,rt2,(130879929,2040457),rt456,rt456,rt456,(191302369,1357185),rt456,rt456,rt456,(191302369,1357185),rt456,rt456,(165165545,1590328),(165165545,1590328),(165165446,1590329),(163770910,1606259)],
quote90 11901 69069869986 6460056138 202924386 1260898 170430296 1530189 [rt1,rt0,rt3,rt1,rt2,rt2,rt2,(177477791,1471719),rt0,rt1,rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt4,(132517592,2015788),(86224726,3168904),rt4,(246033154,1017387),(162617630,1619433),(163033357,1614684)] [rt663,rt663,rt663,rt663,rt663,rt663,(117218452,2295602),(117218452,2295602),(149803622,1765808),(149803622,1765808),(117218452,2295602),rt457,rt457,rt457,(177640892,1470368),rt457,rt457,rt457,(177640892,1470368),rt457,rt457,(162617729,1619432),(162617729,1619432),(162617630,1619433),(163033357,1614684)],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt0,rt0,rt0,rt2,rt0,rt0,rt6,rt87,rt2,rt2,rt2,rt3,rt0,rt6,rt2,rt1,rt0,rt1,rt0,rt664,rt665,rt0,rt1,rt208,rt180] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt48,rt48,rt48,rt3,rt48,rt48,rt48,rt277,rt48,rt48,rt261,rt261,rt208,rt180],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt0,rt0,rt3,rt4,rt1,rt62,rt1,rt87,rt0,rt1,rt97,rt1,rt4,rt2,rt2,rt2,rt2,rt4,rt1,rt664,rt665,rt14,rt1,rt208,rt180] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt48,rt48,rt48,rt277,rt48,rt48,rt48,rt277,rt48,rt48,rt261,rt261,rt208,rt180],
quote90 11901 116039453354 4468892763 217158036 1180496 0 0 [rt1,rt1,rt0,rt2,rt1,rt1,rt3,(189547329,1371725),rt4,rt0,(201090907,1276088),rt0,rt4,rt4,rt2,rt1,rt4,rt0,rt4,(137279273,1944061),(81504727,3361464),rt4,rt1,(163808050,1605835),(162508370,1620681)] [rt666,rt666,rt666,rt666,rt666,rt666,(107494271,2518028),(107494271,2518028),(137376249,1942601),(137376249,1942601),(107494271,2518028),rt458,rt458,rt458,(167916711,1558902),rt458,rt458,rt458,(167916711,1558902),rt458,rt458,(163808149,1605834),(163808149,1605834),(163808050,1605835),(162508370,1620681)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt2,rt1,rt0,rt0,rt62,rt2,rt87,rt1,rt3,rt97,rt3,rt14,rt4,rt4,rt2,rt0,rt1,rt2,rt664,rt665,rt4,rt1,rt208,rt180] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt48,rt48,rt48,rt277,rt48,rt48,rt48,rt277,rt48,rt48,rt261,rt261,rt208,rt180],
quote90 11901 122271578055 3730305319 250671290 991188 0 0 [rt2,rt4,rt3,rt1,rt2,rt1,rt1,rt0,rt2,rt6,rt1,rt6,rt3,rt13,rt2,rt0,rt2,rt0,rt9,(148080974,1785486),(91459135,2982985),rt2,rt4,(166508476,1574988),(163615560,1608034)] [rt667,rt667,rt667,rt667,rt667,rt667,(128002425,2088488),(128002425,2088488),rt2,rt2,(128002425,2088488),rt459,rt459,rt459,(188424865,1381024),rt459,rt459,rt459,rt0,rt459,rt459,(166508574,1574987),(166508574,1574987),(166508476,1574988),(163615560,1608034)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,(297437123,826816),rt0,rt0,rt2,rt62,rt4,rt87,rt0,rt0,rt97,rt1,rt0,rt1,rt1,rt1,rt1,rt4,rt0,rt664,rt665,rt4,rt1,rt208,rt180] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt48,rt48,rt48,rt277,rt48,rt48,rt48,rt277,rt48,rt48,rt261,rt261,rt208,rt180],
quote90 11901 117978596655 3439236738 221596234 1155426 0 0 [rt0,rt2,rt2,rt1,rt1,rt1,rt6,(192906798,1343892),rt2,rt6,rt1,rt1,rt0,rt2,rt0,rt6,rt1,rt1,rt1,(138604653,1924097),(85232039,3209403),rt2,(248335514,1004382),rt208,rt180] [rt262,rt262,rt262,rt262,rt262,rt262,rt6,rt6,rt2,rt3,rt6,rt460,rt460,rt460,rt2,rt460,rt460,rt460,(175595749,1487312),rt460,rt460,(164139494,1602049),(164139494,1602049),rt208,rt180],
quote90 0 129010125799 0 266783844 934556 0 0 [rt4,rt2,rt4,rt0,rt1,rt3,rt2,(227111308,1124272),rt3,rt2,rt4,rt2,rt4,rt2,rt1,rt1,rt0,rt1,rt2,(152099035,1739587),(98965716,2747022),rt4,rt4,(167512991,1563513),(164450488,1598496)] [rt668,rt668,rt668,rt668,rt668,rt668,(143467545,1850845),(143467545,1850845),(183349614,1423072),(183349614,1423072),(143467545,1850845),rt461,rt461,rt461,(203889985,1255444),rt461,rt461,rt461,(203889985,1255444),rt461,rt461,(167513090,1563512),(167513090,1563512),(167512991,1563513),(164450488,1598496)],
quote90 11901 117805113076 4291298090 194809073 1328132 0 0 [rt13,rt9,rt6,rt0,rt0,rt3,rt2,(172630405,1511879),rt0,rt1,rt3,rt1,rt3,rt0,rt6,rt0,rt6,rt6,rt9,(130605199,2044595),(84980396,3219669),rt4,(245309814,1021473),(162139532,1624895),rt180] [rt669,rt669,rt669,rt669,rt669,rt669,(114654872,2347246),(114654872,2347246),(146527401,1804754),rt3,(114654872,2347246),rt462,rt462,rt462,(175077312,1491607),rt462,rt462,rt462,(175077312,1491607),rt462,rt462,(162139631,1624893),(162139631,1624893),(162139532,1624895),rt180],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt0,rt0,rt4,rt2,rt62,rt4,rt87,rt0,rt2,rt97,rt14,rt4,rt14,rt4,rt14,rt0,rt1,rt2,rt664,rt665,rt4,(240874293,1046528),rt208,rt180] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt48,rt48,rt48,rt277,rt48,rt48,rt48,rt277,rt48,rt48,rt261,rt261,rt208,rt180],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt1,rt2,rt0,rt1,rt62,rt2,rt87,rt0,rt0,rt97,rt1,rt14,rt3,rt0,rt0,rt3,rt1,rt2,rt664,rt665,rt1,(240874293,1046528),rt208,rt180] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt48,rt48,rt48,rt277,rt48,rt48,rt48,rt277,rt48,rt48,rt261,rt261,rt208,rt180]]
private theorem success : checkAll p_8_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨29484733601763356,48064617325087672,46078044430888216,58749285000102880,41750699134892560,53895511329334480,55174336313568608,61410505353900896⟩,⟨29484733022111428,42489107165951056,41552595443293144,51549290278881992,38561547516627032,48232950448317008,48923549209567216,55587272833006400⟩,⟨28628274510718968,36418812492767784,36272905534026128,44360978964946600,34636438446025684,42581614269864928,40880003494363288,47615588575023888⟩,⟨23592748429444668,34607057695474968,36272903755814432,42480029877218520,33465163401779368,40733897183783640,40880001716151592,46049171661774848⟩,⟨21980729754860868,33820319599122504,34863995888232572,41123735071442240,31945642215581460,39757958722410848,39628357793245112,44790625745342312⟩,⟨19823024701754368,32852436061316464,33000837623681476,40210796441818104,27299911242350480,37356181784064912,37973848865263768,43655026283420752⟩,⟨15636890054555938,28462626418967448,29235745597760820,38108405142019008,22928226622637636,35437421247310064,33585701738587272,40973718826856248⟩,⟨12752232411255210,25383251172614644,28128518923100968,35978136917754296,22928223976598084,32383200123915260,33585699092547720,39199903220229976⟩,⟨1303980476119939,11543261576985886,25053261175661028,33859159323655580,17133861262852544,24465756181932712,30223253153397396,37071676995849968⟩,⟨1303980333164991,10286907924722234,25053261032706080,32778680880333204,17133861119897596,23566137030501672,30223253010442448,36231379448913112⟩,⟨1303980067366719,10286907658923962,25053260766907808,32778680614534932,17133860854099324,23566136764703400,30223252744644176,36231379183114840⟩,⟨3342962088,8999145150321971,13199669357492338,31671190195097744,13470429484576532,22644027119454836,26670095499106792,35370074182472808⟩,⟨3240436924,8999145047796807,13199669254967174,22198811062327060,12828980518164964,21994270732685248,26028646532695220,35193936747215500⟩]
private theorem credit : claim92 p_8_0_0_0_0 mn introIndices startCap (flat92 63433339577492848) qs92 = true := by decide +kernel
private theorem amount : price p_8_0_0_0_0 lg 63433339577492848 ≤ 115912843685193245 := by decide +kernel
theorem cert : Cert p_8_0_0_0_0 vx1 115912843685193245 := approve _ lg mn tickets _ success 63433339577492848 qs92 credit amount
theorem total : totalFee p_8_0_0_0_0 115912843685193245 ≤ 119528717636137821 := by decide +kernel
end p_8_0_0_0_0_v
namespace p_1_1_0_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx31,
vx0,
vx46,
![0,0,2140269307,599282357],
![0,167105198654,0,0],
![3233678110850,0,24360224361,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,13615618,22922848,0],
![30693495357378,936528010739,231181793687,845379208],
![27250169206318,15490898353,0,4275923],
![0,283684005460,0,0],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx3
  | some i => match i.val with
    | 1 => ![720380439628,55813707684,13372966749,223247218]
    | 3 => ![1491322125628,71148912277,19614270568,195486761]
    | 4 => ![1105964931341,67063856316,16505996633,209362601]
    | 5 => ![2144254632318,114491107650,16953919168,429532490]
    | 7 => vx3
    | 9 => ![2382449228955,115502323911,23655357671,398528768]
    | 10 => vx3
    | 12 => ![2879060278333,128275575268,22880828516,380646688]
    | 13 => vx3
    | 15 => ![2740174940601,125670161590,21760585633,407106268]
    | 16 => ![3407458295537,128806776000,27142862521,361618508]
    | 17 => ![2574699447707,117105685146,20580945996,401931611]
    | 18 => vx3
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt1,rt1,rt3,rt3,rt1,rt0,rt697,rt1,rt3,rt698,rt3,rt14,rt1,rt1,rt1,rt2,rt1,rt1,(132531691,2015576),(109868739,2461397),rt1,(289718881,853944),rt813,rt814] [rt38,rt38,rt38,rt38,rt38,rt38,rt135,rt135,rt290,rt290,rt135,rt203,rt203,rt203,rt815,rt203,rt203,rt203,rt815,rt203,(107072907,2528078),(190864731,1360811),(191492199,1355612),rt813,rt814],
quote90 11901 71148024149 6380100775 250671290 991188 177250726 1473600 [rt0,rt1,rt1,rt1,rt2,rt3,rt1,(194150045,1333592),rt3,rt6,rt3,rt13,rt0,rt3,rt6,rt2,rt2,rt0,rt2,(149631154,1767778),(123985447,2165637),rt4,rt1,rt816,rt817] [rt238,rt238,rt238,rt238,rt238,rt238,rt602,rt602,rt2,rt0,rt602,rt175,rt175,rt175,rt0,rt175,rt175,rt175,rt0,rt175,rt175,(195130186,1325472),(195767065,1320195),rt816,rt817],
quote90 11901 67063073185 6537266082 170456489 1529890 163425649 1610203 [rt0,rt1,rt0,rt1,rt0,rt1,rt2,(172564810,1512422),rt2,rt2,rt2,rt0,rt0,rt1,rt2,rt2,rt2,rt0,rt14,(141115335,1886277),(116929174,2301158),rt14,(292965544,842533),rt818,rt819] [rt239,rt239,rt239,rt239,rt239,rt239,rt603,rt603,rt820,rt820,rt603,rt176,rt176,rt176,rt821,rt176,rt176,rt176,rt821,rt176,rt176,(193475702,1339179),(193638110,1337834),rt818,rt819],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt2,rt0,rt1,rt0,rt2,rt62,rt6,rt87,rt2,rt3,rt3,rt3,rt0,rt2,rt2,rt0,rt0,rt2,rt0,rt240,rt241,rt0,rt1,rt33,rt26] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt29,rt29,rt29,rt2,rt29,rt29,rt29,rt1,rt29,rt29,rt54,rt54,rt33,rt26],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt1,rt0,rt3,rt1,rt0,rt62,rt4,rt87,rt0,rt1,rt97,rt1,rt14,rt3,rt0,rt2,rt1,rt1,rt0,rt240,rt241,rt14,rt4,rt33,rt26] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt29,rt29,rt29,rt1,rt29,rt29,rt29,rt1,rt29,rt29,rt54,rt54,rt33,rt26],
quote90 11901 115501439450 4490412885 217021560 1181267 0 0 [rt1,rt2,rt0,rt0,rt0,rt1,rt0,(189444023,1372581),rt4,rt1,(201888771,1269478),rt0,rt4,rt1,rt0,rt2,rt4,rt4,rt4,(147774531,1788986),(111595290,2420218),rt1,(295484308,833680),rt822,rt823] [rt242,rt242,rt242,rt242,rt242,rt242,rt605,rt605,rt824,rt824,rt605,rt177,rt177,rt177,(229909536,1108466),rt177,rt177,rt177,rt1,rt177,rt177,(190994169,1359738),(195302909,1324041),rt822,rt823],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt1,rt0,rt1,rt1,rt62,rt3,rt87,rt4,rt0,rt97,rt1,rt4,rt4,rt4,rt1,rt0,rt1,rt1,rt240,rt241,rt1,rt4,rt33,rt26] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt29,rt29,rt29,rt291,rt29,rt29,rt29,rt1,rt29,rt29,rt54,rt54,rt33,rt26],
quote90 11901 128274760410 3467039089 209915782 1221406 0 0 [rt2,rt0,rt0,rt0,rt2,rt2,rt0,rt3,rt2,rt3,rt0,rt6,rt9,rt9,rt6,rt1,rt2,rt1,rt13,(145652532,1817932),(120688730,2228953),rt4,rt4,(192119071,1350419),(182600259,1429280)] [rt670,rt670,rt670,rt670,rt670,rt670,(126655155,2114363),(126655155,2114363),(161863603,1628046),(161863603,1628046),(126655155,2114363),rt463,rt463,rt463,rt0,rt463,rt463,rt463,rt0,rt463,rt463,(194547025,1330303),(194772410,1328436),(192119071,1350419),(182600259,1429280)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt1,rt2,rt4,rt2,rt62,rt4,rt87,rt0,rt0,rt97,rt1,rt4,rt3,rt3,rt4,rt2,rt4,rt0,rt240,rt241,rt1,rt604,rt33,rt26] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt29,rt29,rt29,rt291,rt29,rt29,rt29,rt291,rt29,rt29,rt54,rt54,rt33,rt26],
quote90 11901 125669338022 3071901255 199638330 1288123 0 0 [rt1,rt1,rt1,rt0,rt1,rt0,rt13,(176285884,1481594),rt13,rt3,rt1,rt2,rt1,rt2,rt1,rt13,rt1,rt3,rt0,(142583375,1864164),(118145603,2277796),rt4,rt1,rt33,rt26] [rt671,rt671,rt671,rt671,rt671,rt671,(121415784,2214989),(121415784,2214989),(155167756,1704533),(155167756,1704533),(121415784,2214989),rt464,rt464,rt464,rt2,rt464,rt464,rt464,rt0,rt464,rt464,(193822335,1336307),(194005120,1334793),rt33,rt26],
quote90 0 128805950359 0 249017018 1000532 0 0 [rt4,rt0,rt1,rt0,rt1,rt4,rt0,rt1,rt0,rt1,rt0,rt0,rt4,rt1,rt0,rt2,rt1,rt1,rt1,(157329339,1679842),(130364223,2048225),rt1,rt4,rt825,rt826] [rt243,rt243,rt243,rt243,rt243,rt243,rt607,rt607,(187338389,1390026),rt0,rt607,rt178,rt178,rt178,rt4,rt178,rt178,rt178,rt1,rt178,rt178,(194694773,1329079),(197691611,1304251),rt825,rt826],
quote90 11901 117104883651 4319918392 188815947 1377784 0 0 [rt6,rt3,rt3,rt3,rt1,rt0,rt2,(168093942,1556877),rt0,rt2,rt6,rt1,rt2,rt3,rt6,rt1,rt3,rt6,rt3,(139351485,1912847),(115115582,2336258),rt1,rt1,(191212993,1357925),rt26] [rt262,rt262,rt262,rt262,rt262,rt262,rt6,rt6,(147189957,1795664),(147189957,1795664),rt6,rt465,rt465,rt465,rt1,rt465,rt465,rt465,rt1,rt465,rt465,rt54,(193197148,1341487),(191212993,1357925),rt26],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt2,rt0,rt4,rt0,rt62,rt1,rt87,rt2,rt1,rt97,rt4,rt4,rt1,rt1,rt4,rt3,rt4,rt1,rt240,rt241,rt4,rt4,rt33,rt26] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt29,rt29,rt29,rt1,rt29,rt29,rt29,rt291,rt29,rt29,rt54,rt54,rt33,rt26],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt4,rt0,rt2,rt0,rt2,rt62,rt0,rt87,rt2,rt0,rt97,rt0,rt4,rt0,rt0,rt0,rt1,rt4,rt2,rt240,rt241,rt4,rt604,rt33,rt26] [rt10,rt10,rt10,rt10,rt10,rt10,rt25,rt25,rt41,rt41,rt25,rt29,rt29,rt29,rt1,rt29,rt29,rt29,rt291,rt29,rt29,rt54,rt54,rt33,rt26]]
private theorem success : checkAll p_1_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23324039751682328,41903923475006656,39917350580807192,52588591150021864,35590005284811536,47734817479253456,49013642463487584,55249811503819872⟩,⟨23324024548043636,36328398691883264,35391886969225348,45388581804814208,32400839042559240,42072241974249216,42762840735499424,49426564358938624⟩,⟨22467565857657868,30258103839706684,30112196880965032,38200270311885512,28475729792964584,36420905616803824,34719294841302184,41454879921962792⟩,⟨17432029674269872,28446338940300172,30112185000639640,36319311122043728,27304444646604572,34573178428608844,34719282960976792,39888452906600048⟩,⟨15820001210197096,27659591054458736,28703267343568804,34963006526778480,25784913670917696,33597230177747084,33467629248581348,38629897200678544⟩,⟨13629727275618796,26650256198121208,26853141143861844,34050071120193932,21139185920726280,31208211706001048,31813123543639584,37494300961796560⟩,⟨9476150790251842,22349263773602960,23075006333456720,31935821722980332,16767487358333528,29209771920293620,27424962474283172,34812979562552152⟩,⟨4683606526725700,19258516046475660,22444754220317448,29808399525373392,16767487037465356,26222463184782352,27424962153415000,33039166281097256⟩,⟨716110885180932,10781526641879148,18892522352092436,27698420500087180,11039453700223192,22289846993264692,24062514329828800,30910938172281368⟩,⟨716110769110348,9546506187563384,18892522236021852,26617942083649144,11039453584152608,20909430522219688,24062514213758216,30070640652228872⟩,⟨716110592560844,9546506011013880,18892522059472348,26617941907099640,11039453407603104,20909430345670184,24062514037208712,30070640475679368⟩,⟨15588983772,8280609935683660,10072705235671410,25510451420594060,11039453178974192,19494503353192500,21112142825661828,29209335407969000⟩,⟨15488290952,8280609834990840,10072705134978590,18353299481678480,10513765573996112,18960508327856400,20586455220683752,29033197974544040⟩]
private theorem credit : claim92 p_1_1_0_0_0 mn introIndices startCap (flat92 57272676127763328) qs92 = true := by decide +kernel
private theorem amount : price p_1_1_0_0_0 lg 57272676127763328 ≤ 127947583473684894 := by decide +kernel
theorem cert : Cert p_1_1_0_0_0 vx1 127947583473684894 := approve _ lg mn tickets _ success 57272676127763328 qs92 credit amount
theorem total : totalFee p_1_1_0_0_0 127947583473684894 ≤ 131346041821538470 := by decide +kernel
end p_1_1_0_0_0_v
namespace pk2_8_8_0_0_v
private def lg : Ledger := ⟨vx1,![3002692850831,98105984448,15840853138,171181102],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,103758993504,13558571782,0],
vx0,
![0,0,0,36477242],
![0,0,0,904055828],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,870404458707,178194158136,1217389148],
![73292573998556,0,0,0],
vx0,
![0,460023021435,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx27
  | some i => match i.val with
    | 1 => ![720380539613,55813550442,13372967252,223247583]
    | 3 => ![1266120656613,69965438538,23798945740,169413604]
    | 4 => ![2048122817629,78655859556,25875723972,128222681]
    | 5 => vx27
    | 7 => vx27
    | 9 => ![3917830013444,160325539911,35167753178,372054290]
    | 10 => vx27
    | 12 => ![4302186905250,168907292271,40055704470,337603250]
    | 13 => vx27
    | 15 => ![3815152093444,158391444968,35597033830,383544834]
    | 16 => ![5193763834536,193350413076,51166616632,274317586]
    | 17 => ![3959979633756,160956942156,35553430930,368277165]
    | 18 => vx27
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt3,rt0,rt2,rt1,rt1,rt0,(202873690,1261318),rt1,rt0,rt1,rt0,rt4,rt1,rt0,rt2,rt1,rt4,rt1,(117184579,2296253),(68173170,4046769),rt4,(228980794,1113712),(151346721,1748181),(156854678,1685264)] [rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt573,rt573,rt573,rt93,rt573,rt573,rt573,rt93,rt573,(102648833,2640223),(151346820,1748180),(151346820,1748180),(151346721,1748181),(156854678,1685264)],
quote90 11901 69964628681 6425630994 249551488 997513 173367757 1505770 [rt0,rt1,rt1,rt2,rt0,rt1,rt2,rt1,rt0,rt13,rt1,rt3,rt0,rt3,rt3,rt1,rt1,rt0,rt44,(145748905,1816480),(78166213,3512552),rt0,(239784917,1052682),(158487802,1666608),(157966165,1672567)] [rt218,rt218,rt218,rt218,rt218,rt218,rt218,rt218,rt218,rt218,rt218,rt466,rt466,rt466,rt218,rt466,rt466,rt466,rt218,rt466,rt466,(158487901,1666607),(158487901,1666607),(158487802,1666608),(157966165,1672567)],
quote90 11901 78655057985 6091273494 250671290 991188 201882877 1269527 [rt0,rt0,rt1,rt1,rt1,rt14,rt1,rt4,rt3,rt1,rt0,rt0,rt0,rt1,rt1,rt2,rt0,rt0,rt1,(151438708,1747130),(92485454,2947428),rt4,rt1,(159910253,1650360),(159558837,1654374)] [rt94,rt94,rt94,rt94,rt94,rt94,rt94,rt94,rt94,rt94,rt94,rt574,rt574,rt574,rt94,rt574,rt574,rt574,rt94,rt574,(139256013,1914285),(159910352,1650359),(159910352,1650359),(159910253,1650360),(159558837,1654374)],
quote90 11901 150900926971 3117429168 202924386 1260898 0 0 [rt2,rt0,rt1,rt2,rt1,rt3,rt0,rt272,rt3,rt6,rt0,rt2,rt2,rt13,rt2,rt0,rt0,rt2,rt3,rt258,rt214,rt1,rt1,rt50,rt45] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt31,rt31,rt31,rt15,rt31,rt31,rt31,rt15,rt31,rt672,rt51,rt51,rt50,rt45],
quote90 11901 150900926971 2936134752 250671290 991188 0 0 [rt3,rt3,rt0,rt1,rt0,rt4,rt0,rt272,rt2,rt2,rt361,rt2,rt1,rt0,rt1,rt2,rt1,rt1,rt2,rt258,rt214,rt4,rt275,rt50,rt45] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt31,rt31,rt31,rt15,rt31,rt31,rt31,rt15,rt31,rt672,rt51,rt51,rt50,rt45],
quote90 11901 160324749959 2697516621 322639867 738234 0 0 [rt1,rt1,rt2,rt1,rt3,rt4,rt0,(244220450,1027627),rt4,rt2,rt4,rt1,rt1,rt1,rt0,rt2,rt14,rt2,rt4,(133496725,2001039),(71739356,3839128),rt0,rt0,(155424757,1701598),(157251331,1680733)] [rt219,rt219,rt219,rt219,rt219,rt219,rt219,rt219,rt219,rt219,rt219,rt575,rt575,rt575,rt219,rt575,rt575,rt575,rt219,rt575,(108018466,2505526),(155424856,1701597),(155424856,1701597),(155424757,1701598),(157251331,1680733)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt1,rt0,rt2,rt1,rt2,rt4,rt2,rt272,rt1,rt6,rt361,rt3,rt4,rt14,rt4,rt0,rt3,rt0,rt1,rt258,rt214,rt4,rt275,rt50,rt45] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt31,rt31,rt31,rt15,rt31,rt31,rt31,rt15,rt31,rt672,rt51,rt51,rt50,rt45],
quote90 11901 168906478884 1685157627 327800896 720094 0 0 [rt3,rt2,rt1,rt0,rt0,rt1,rt1,rt4,rt1,rt9,rt0,rt6,rt6,rt3,rt2,rt1,rt1,rt0,rt6,(146888372,1799316),(78777317,3483555),rt1,rt1,(158772669,1663354),(158034135,1671791)] [rt263,rt263,rt263,rt263,rt263,rt263,rt263,rt263,rt263,rt263,rt2,rt467,rt467,rt467,rt263,rt467,rt467,rt467,rt263,rt467,rt467,(158772768,1663353),(158772768,1663353),(158772669,1663354),(158034135,1671791)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt3,rt1,rt0,rt1,rt0,(314489041,766882),rt4,rt272,rt0,rt1,rt1,rt14,rt1,rt0,rt2,rt4,rt2,rt4,rt2,rt258,rt214,rt1,rt275,rt50,rt45] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt31,rt31,rt31,rt15,rt31,rt31,rt31,rt15,rt31,rt672,rt51,rt51,rt50,rt45],
quote90 11901 158390530872 1509027845 250671290 991188 0 0 [rt0,rt0,rt0,rt1,rt0,rt2,rt0,rt1,rt6,rt6,rt1,rt3,rt2,rt3,rt0,rt3,rt2,rt0,rt0,(134672835,1983323),rt85,rt2,rt1,(155718785,1698239),(157042211,1683121)] [rt220,rt220,rt220,rt220,rt220,rt220,rt220,rt220,rt220,rt220,rt220,rt468,rt468,rt468,rt220,rt468,rt468,rt468,rt220,rt468,rt468,(155718884,1698238),(155718884,1698238),(155718785,1698239),(157042211,1683121)],
quote90 0 193349613136 0 202924386 1260898 0 0 [rt1,rt0,rt4,rt2,rt4,rt1,rt0,rt14,rt0,rt3,rt4,rt0,rt4,rt0,rt3,rt0,rt1,rt14,rt0,(177329226,1472950),(95102977,2859029),rt4,(251729805,987467),(166382883,1576423),(159849974,1651048)] [rt221,rt221,rt221,rt221,rt221,rt221,rt221,rt221,rt221,rt221,rt221,rt576,rt576,rt576,rt221,rt576,rt576,rt576,rt221,rt576,rt3,(166382981,1576421),(166382981,1576421),(166382883,1576423),(159849974,1651048)],
quote90 11901 160956125575 2527597598 202924386 1260898 0 0 [rt13,rt6,rt6,rt6,rt0,rt1,rt1,(246898764,1012498),rt2,rt1,rt0,rt2,rt2,rt0,rt6,rt2,rt6,rt9,rt0,(134553375,1985122),(72511162,3796984),rt0,rt0,(155688920,1698580),(157337175,1679752)] [rt222,rt222,rt222,rt222,rt222,rt222,rt222,rt222,rt222,rt222,rt222,rt577,rt577,rt577,rt222,rt577,rt577,rt577,rt222,rt577,(109180578,2477809),(152914811,1730269),(155689019,1698579),(155688920,1698580),(157337175,1679752)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt0,rt2,rt2,rt1,rt0,rt4,rt2,rt272,rt3,rt4,rt361,rt4,rt4,rt1,rt4,rt1,rt2,rt0,rt1,rt258,rt214,rt4,rt275,rt50,rt45] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt31,rt31,rt31,rt15,rt31,rt31,rt31,rt15,rt31,rt672,rt51,rt51,rt50,rt45],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt0,rt3,rt0,rt1,rt1,rt1,rt4,rt272,rt0,rt1,rt361,rt0,rt4,rt0,rt2,rt1,rt0,rt1,rt2,rt258,rt214,rt4,rt275,rt50,rt45] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt31,rt31,rt31,rt15,rt31,rt31,rt31,rt15,rt31,rt672,rt51,rt51,rt50,rt45]]
private theorem success : checkAll pk2_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨50080636335706616,68660520059030952,66673947164831480,79345187734046160,62346601868835824,74491414063277744,75770239047511872,82006408087844160⟩,⟨50080630348204512,63085004492044152,62148492769386232,72145187604975072,59157444842720136,68828847774410096,69519446535660304,76183170159099488⟩,⟨39651221452786808,50836750874778568,56868802307556624,64956875738477096,49295596427315792,62154289562452104,61475900267893768,68211485348554344⟩,⟨31996314087765032,48235463527596160,55986370007985960,63075926993869400,49295594992224488,59163894375003520,61475898832802464,66645068778425696⟩,⟨30251656735483156,47075522890713560,53320806847892144,60847972476857888,47512866250442168,57645907916069768,59636692955343640,65081638097873096⟩,⟨26523237601538756,45813094652063280,50437161966105488,59126415160854304,41934461283185384,54817191127648576,57136078687522344,63507843073238064⟩,⟨22270598806179176,39573420325533232,43604610001558080,55322607155099960,36533413207248744,51035310937332712,50630840275632936,59683105664933248⟩,⟨21193053632681968,35419127723782588,41288953955548528,52509193130688840,35526900511463908,47553501203402160,50630838155219048,57509715817018352⟩,⟨8936140360,15981117660767656,37269773517582784,49091179675915160,21821598449954716,38177327866969992,45621535496250048,54282454666097392⟩,⟨5942404616,14020242430881324,37269770523847040,47640697398948448,21821595456218972,36170486907956304,45621532502514304,53219762203668720⟩,⟨5804235340,14020242292712048,37269770385677760,47640697260779168,21821595318049696,36170486769787024,45621532364345024,53219762065499440⟩,⟨2757170280,12010345203592634,18784962654267948,46153952948402376,21821592270984636,34113474808312072,40606552168082312,52130502313024136⟩,⟨2654550408,12010345100972762,18784962551648076,30795304998070432,20782468858183128,33060944724515084,39567428755280800,51845904621612752⟩]
private theorem credit : claim92 pk2_8_8_0_0 mn introIndices startCap (flat92 84029246167855616) qs92 = true := by decide +kernel
private theorem amount : price pk2_8_8_0_0 lg 84029246167855616 ≤ 136890483976643176 := by decide +kernel
theorem cert : Cert pk2_8_8_0_0 vx1 136890483976643176 := approve _ lg mn tickets _ success 84029246167855616 qs92 credit amount
theorem total : totalFee pk2_8_8_0_0 136890483976643176 ≤ 140514014411937671 := by decide +kernel
end pk2_8_8_0_0_v
namespace p_2_2_2_0_0_v
private def lg : Ledger := ⟨vx1,![77414909839,24675086942,0,332436242],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![606934013800,97729874899,16834126567,534748284],
vx0,
vx0,
![0,0,12518277856,219506422],
vx0,
![3857774176237,135052331168,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,936374584814,503446285,715465046],
![31287239317857,0,235490382462,0],
![27250169206318,265029682766,0,4432148],
vx0,
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1053124272487,81587001936,15408134738,514732031]
  | some i => match i.val with
    | 1 => ![720380383464,55813530657,13372966973,223247337]
    | 3 => ![1410649779098,70875529826,21177938308,166633321]
    | 4 => ![1118592274619,66498612909,16306728238,177149701]
    | 5 => ![1074685440618,87898972298,17860609448,513955723]
    | 7 => ![1011358801098,84352087035,14817362363,516234783]
    | 9 => ![1267204316688,89769466350,18745551867,507022183]
    | 10 => ![834646798937,80345886603,13094769120,562986998]
    | 12 => ![1483762696170,100969261598,23228584432,499224323]
    | 13 => ![860211695937,80345886603,13094769120,562986998]
    | 15 => ![1597211042937,91637661186,19542820319,495139243]
    | 16 => ![2184017587908,103775805552,24275975083,474008663]
    | 17 => ![1704003877458,98267066414,22205960728,518907631]
    | 18 => ![797795293303,80345886603,13094769120,562986998]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt0,rt0,(196661232,1312787),(124694479,2152020),rt2,(171350243,1522485),rt3,(160908281,1638959),(99134036,2742141),rt0,rt0,rt2,rt2,rt2,rt1,rt1,rt1,(117055755,2298727),(96361668,2822531),rt1,(288828100,857075),rt33,rt26] [rt206,rt206,rt206,rt206,rt206,rt206,rt673,rt673,rt844,rt844,rt673,rt84,rt84,rt84,rt845,rt84,rt84,rt84,rt845,rt84,rt84,rt54,(190903429,1360490),rt33,rt26],
quote90 11901 70874741385 6390615116 250671290 991188 176354028 1481029 [rt0,rt0,rt0,rt2,rt0,rt9,rt1,rt2,rt0,rt9,rt2,rt2,rt0,rt9,rt3,rt0,rt2,rt0,rt3,(138439239,1926588),(109001183,2482088),rt0,rt4,(191986487,1351517),(182509554,1430032)] [rt3,rt3,rt3,rt3,rt3,rt3,(79032686,3471438),(79032686,3471438),rt0,rt3,(79032686,3471438),rt469,rt469,rt469,rt2,rt469,rt469,rt469,rt1,rt469,rt469,(194314638,1332229),(196249300,1316200),(191986487,1351517),(182509554,1430032)],
quote90 11901 66497830514 6559013353 214562153 1195159 161452692 1632740 [rt2,rt2,rt1,rt1,rt1,(186934525,1393372),rt0,(219924506,1164869),rt1,rt1,(127236492,2103198),rt2,rt0,rt0,rt1,rt0,rt2,rt0,rt1,(125093457,2144357),(103653322,2611095),(458718102,473587),(291868267,846389),(191117036,1358720),(181914732,1434960)] [rt674,rt674,rt674,rt674,rt674,rt674,(68014980,4056618),(68014980,4056618),rt0,(182705827,1428406),(68014980,4056618),rt470,rt470,rt470,(213547429,1200891),rt470,rt470,rt470,(213547429,1200891),rt470,rt470,(192790712,1344854),(192912855,1343842),(191117036,1358720),(181914732,1434960)],
quote90 11901 87898185025 5620084816 144253066 1839013 0 0 [rt0,rt0,rt2,rt2,rt2,rt2,rt13,rt3,rt9,rt2,(118674619,2267636),rt3,rt0,rt3,rt0,rt2,rt1,rt2,rt0,(129350667,2063493),(101431800,2675513),rt4,rt4,(190755862,1361713),(181667641,1437007)] [rt675,rt675,rt675,rt675,rt675,rt675,(63438182,4358892),(63438182,4358892),(170411365,1530405),(170411365,1530405),(63438182,4358892),rt471,rt471,rt471,rt2,rt471,rt471,rt471,rt2,rt471,rt471,(192157668,1350099),(193977157,1335025),(190755862,1361713),(181667641,1437007)],
quote90 11901 84351280943 5657248396 135752846 1967054 0 0 [rt0,rt3,rt4,rt4,rt0,(158074196,1671333),rt0,(197400917,1306659),rt2,rt0,(114205555,2357962),rt0,rt4,rt2,rt0,rt1,rt0,rt4,rt2,(121013003,2222725),(100272227,2709137),rt14,rt4,(190567340,1363274),(181538666,1438076)] [rt676,rt676,rt676,rt676,rt676,rt676,(61049219,4533278),(61049219,4533278),(163993992,1603711),(163993992,1603711),(61049219,4533278),rt472,rt472,rt472,rt1,rt472,rt472,rt472,(206581669,1240239),rt472,rt472,(191827235,1352836),(191892741,1352294),(190567340,1363274),(181538666,1438076)],
quote90 11901 89768679345 5519702532 170094527 1534024 0 0 [rt0,rt2,rt0,rt3,rt1,rt2,rt3,rt2,rt1,rt1,(132260990,2019653),rt2,rt0,rt0,rt0,rt0,rt1,rt1,rt4,(131775167,2026972),(104957012,2578543),rt14,(294395545,837506),(191328989,1356964),(182059736,1433759)] [rt677,rt677,rt677,rt677,rt677,rt677,(70700853,3895835),(70700853,3895835),rt0,rt3,(70700853,3895835),rt473,rt473,rt473,rt1,rt473,rt473,rt473,rt1,rt473,rt473,(193162212,1341776),(194583282,1330003),(191328989,1356964),(182059736,1433759)],
quote90 11901 80344931026 6026267517 112033097 2409776 0 0 [rt2,rt1,rt3,rt0,(192570092,1346682),(130454294,2046868),rt2,rt0,rt4,(165129506,1590740),(101734692,2666730),rt0,rt3,rt1,rt4,rt1,rt2,rt1,rt3,(116293570,2313365),(97036452,2802964),rt4,rt1,(190041270,1367633),(181178764,1441057)] [rt131,rt131,rt131,rt131,rt131,rt131,(54382849,5106339),(54382849,5106339),(146086399,1811397),(146086399,1811397),(54382849,5106339),rt84,rt84,rt84,(199915299,1285828),rt84,rt84,rt84,(199915299,1285828),rt84,(94567164,2875306),rt54,rt54,(190041270,1367633),(181178764,1441057)],
quote90 11901 100968471964 4664541212 199162768 1292063 0 0 [rt1,rt4,rt1,rt2,rt2,rt9,rt2,rt0,rt1,rt9,rt2,rt6,rt9,rt3,rt9,rt3,rt1,rt1,rt6,(144057448,1841959),(108922412,2483967),rt1,rt4,(191973680,1351623),(182500792,1430104)] [rt678,rt678,rt678,rt678,rt678,rt678,(78870402,3479139),(78870402,3479139),rt2,rt2,(78870402,3479139),rt474,rt474,rt474,rt1,rt474,rt474,rt474,rt0,rt474,rt474,(194292192,1332415),(197653852,1304564),(191973680,1351623),(182500792,1430104)],
quote90 11901 80344931026 6026267517 115464628 2329286 0 0 [rt0,rt0,rt1,rt1,(192570092,1346682),(134450059,1986679),rt4,(178963832,1459408),rt1,(168057903,1557289),(103538849,2614415),rt4,rt1,rt1,rt0,rt14,rt0,rt0,rt0,(116293570,2313365),(97504571,2789390),rt4,rt604,(190117376,1367002),(181230831,1440626)] [rt131,rt131,rt131,rt131,rt131,rt131,(55347272,5011952),(55347272,5011952),(148677087,1778677),(148677087,1778677),(55347272,5011952),rt84,rt84,rt84,(200879721,1277838),rt84,rt84,rt84,(200879721,1277838),rt84,(95023370,2861338),rt54,rt54,(190117376,1367002),(181230831,1440626)],
quote90 11901 91636736542 4697411920 179291859 1456690 0 0 [rt2,rt0,rt2,rt0,rt3,rt3,rt3,rt2,rt3,rt6,rt3,rt1,rt0,rt3,rt2,rt6,rt2,rt1,rt0,(133959464,1994069),(110999764,2434421),rt14,rt4,(192311415,1348825),(182731848,1428190)] [rt679,rt679,rt679,rt679,rt679,rt679,(83150179,3294335),(83150179,3294335),rt1,rt1,(83150179,3294335),rt475,rt475,rt475,rt0,rt475,rt475,rt475,rt0,rt475,rt475,(193853660,1336048),(195129356,1325479),(192311415,1348825),(182731848,1428190)],
quote90 11901 103774863062 1047189592 222715298 1149104 0 0 [rt14,rt0,rt1,rt1,rt4,rt2,rt1,rt4,rt2,rt2,(196961993,1310296),rt2,rt1,rt0,rt3,rt4,rt0,rt2,rt2,(146927011,1798734),(121744774,2208671),rt4,(300126554,817363),(194058331,1334352),(183926973,1418289)] [rt680,rt680,rt680,rt680,rt680,rt680,(105287137,2570669),(105287137,2570669),rt4,rt1,(105287137,2570669),rt476,rt476,rt476,rt1,rt476,rt476,rt476,rt4,rt476,rt476,(197229838,1308077),(198371243,1298620),(194058331,1334352),(183926973,1418289)],
quote90 11901 98266283071 5089903780 203724341 1256379 0 0 [rt2,rt1,rt9,rt0,rt2,rt2,rt0,rt2,rt1,rt0,rt6,rt1,rt3,rt1,rt3,rt0,rt3,rt6,rt9,(141255739,1884162),(112955246,2387782),rt1,rt1,(192629336,1346191),rt26] [rt681,rt681,rt681,rt681,rt681,rt681,(87178879,3131278),(87178879,3131278),rt0,rt2,(87178879,3131278),rt477,rt477,rt477,rt0,rt477,rt477,rt477,rt0,rt477,rt477,rt54,(196953425,1310367),(192629336,1346191),rt26],
quote90 11901 80344931026 6026267517 107086614 2527751 0 0 [rt0,rt2,rt1,rt1,rt2,(124694479,2152020),rt4,rt2,rt1,rt2,(99134036,2742141),rt4,rt0,rt4,rt14,rt14,rt0,rt0,rt0,(116293570,2313365),(96361668,2822531),rt4,rt1,rt33,rt26] [rt131,rt131,rt131,rt131,rt131,rt131,rt673,rt673,rt844,rt844,rt673,rt84,rt84,rt84,rt845,rt84,rt84,rt84,rt845,rt84,rt84,rt54,rt54,rt33,rt26],
quote90 11901 81586041201 5978516924 141358960 1882608 0 0 [rt1,rt0,rt1,rt0,rt2,(164602103,1596764),rt2,(202495519,1264451),rt2,rt0,(117153018,2296859),rt2,rt0,rt0,rt1,rt1,rt2,rt1,rt0,(122631557,2191640),(101036995,2686961),rt4,(290937082,849662),(190691675,1362244),(181623728,1437371)] [rt44,rt44,rt44,rt44,rt44,rt44,(62624802,4416171),(62624802,4416171),(168226415,1555364),(168226415,1555364),(62624802,4416171),rt478,rt478,rt478,(208157252,1231339),rt478,rt478,rt478,(208157252,1231339),rt478,rt478,(191058094,1359209),(192297380,1348941),(190691675,1362244),(181623728,1437371)]]
private theorem success : checkAll p_2_2_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17381995257286526,35961878980610844,33975306086411384,46646546655626064,29647960790415728,41792772984857648,43071597969091776,49307767009424064⟩,⟨17381993968573126,30386368112412756,29449856389754840,39446551225343680,26458808463088732,36130211394778704,36820810156028912,43484533779468096⟩,⟨17381993371467246,26679657545566364,24170165983381960,32258239414302428,22533698895381576,30478874719220760,28777263943719112,35512849024379712⟩,⟨17381993000215350,24517409691965836,24170165612130064,30377291733534144,22533698524129680,28631159040099284,28777263572467216,33946433518090468⟩,⟨17381992598803174,24007736669714344,23415923809394032,29275459790495464,22165719156723628,27896490810762500,27750133013250776,32714696577479972⟩,⟨15219011479720424,24007735100066404,22661680838422232,28616992830749884,20147862705913464,27397931017903264,26489208061137616,31664287690038184⟩,⟨13227315865333516,23333609653697252,20535186525949140,27300044697710596,17962642499150008,26561945048941332,23702744520550140,29705248560882844⟩,⟨10815365972721048,20907155014599348,19520771978489444,25675846162365724,17254982972952024,24497308819104404,23702742702434672,28264086099051132⟩,⟨31519201680,10571219014241598,17779688326200250,24722105481676936,9439867164239940,20222022832732564,21522130617094476,26974454593801400⟩,⟨27644392540,9274136919182162,17779684451391110,23870271281042432,9439863289430800,18899055072218808,21522126742285336,26305453912034352⟩,⟨27435695280,9274136710484902,17779684242693850,23870271072345172,9439863080733540,18899054863521548,21522126533588076,26305453703337092⟩,⟨27122413328,7944631221446395,8408923092140206,22997144675092216,9439862767451588,17543016567392366,17848758737178466,25619731662923292⟩,⟨27022304612,7944631121337679,8408922992031490,16353527091064556,8990346684245810,17085950498429076,17399242653972686,25494846468155952⟩]
private theorem credit : claim92 p_2_2_2_0_0 mn introIndices startCap (flat92 51330597501305536) qs92 = true := by decide +kernel
private theorem amount : price p_2_2_2_0_0 lg 51330597501305536 ≤ 114714439968252170 := by decide +kernel
theorem cert : Cert p_2_2_2_0_0 vx1 114714439968252170 := approve _ lg mn tickets _ success 51330597501305536 qs92 credit amount
theorem total : totalFee p_2_2_2_0_0 114714439968252170 ≤ 118330313919196746 := by decide +kernel
end p_2_2_2_0_0_v

end
end Band78A1.Early80

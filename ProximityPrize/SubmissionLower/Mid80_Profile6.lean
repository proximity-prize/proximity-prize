import ProximityPrize.SubmissionLower.Mid80_Profile2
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

section Prof_pk1_30_30_16_0
def pk1_30_30_16_0 : Profile := ⟨HS58, ML158, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk1_30_30_16_0_seedTab (i : ℕ) : Mass := ML159.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 0) i k = pk1_30_30_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_16_0_seedLimit_eq : pk1_30_30_16_0.seedLimit = 1434352914 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0.history pk1_30_30_16_0_seedTab pk1_30_30_16_0_seedRun]; decide +kernel
private def pk1_30_30_16_0_pointTab (i : ℕ) : Mass := ML160.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 2) i k = pk1_30_30_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_16_0.cutWeight 2) pk1_30_30_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_16_0_pointLimit_eq : pk1_30_30_16_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_16_0.cutWeight 2) (fun _ => pk1_30_30_16_0.initialMass) pk1_30_30_16_0_pointTab pk1_30_30_16_0_pointRun]; decide +kernel
theorem pk1_30_30_16_0_valid : pk1_30_30_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_16_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_16_0
section Prof_pk1_30_30_24_0
def pk1_30_30_24_0 : Profile := ⟨HS152, ML354, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk1_30_30_24_0_seedTab (i : ℕ) : Mass := ML355.getD i (fun _ => 0)
private theorem pk1_30_30_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_24_0.cutWeight 0) i k = pk1_30_30_24_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_24_0.cutWeight 0) pk1_30_30_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_24_0_seedLimit_eq : pk1_30_30_24_0.seedLimit = 1418443174 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_24_0.cutWeight 0) pk1_30_30_24_0.history pk1_30_30_24_0_seedTab pk1_30_30_24_0_seedRun]; decide +kernel
private def pk1_30_30_24_0_pointTab (i : ℕ) : Mass := ML356.getD i (fun _ => 0)
private theorem pk1_30_30_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_24_0.cutWeight 2) i k = pk1_30_30_24_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_24_0.cutWeight 2) pk1_30_30_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_24_0_pointLimit_eq : pk1_30_30_24_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_24_0.cutWeight 2) (fun _ => pk1_30_30_24_0.initialMass) pk1_30_30_24_0_pointTab pk1_30_30_24_0_pointRun]; decide +kernel
theorem pk1_30_30_24_0_valid : pk1_30_30_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_24_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_24_0
section Prof_pk1_30_30_26_0
def pk1_30_30_26_0 : Profile := ⟨HS246, ML487, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk1_30_30_26_0_seedTab (i : ℕ) : Mass := ML106.getD i (fun _ => 0)
private theorem pk1_30_30_26_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_26_0.cutWeight 0) i k = pk1_30_30_26_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_26_0.cutWeight 0) pk1_30_30_26_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_26_0_seedLimit_eq : pk1_30_30_26_0.seedLimit = 1274847980 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_26_0.cutWeight 0) pk1_30_30_26_0.history pk1_30_30_26_0_seedTab pk1_30_30_26_0_seedRun]; decide +kernel
private def pk1_30_30_26_0_pointTab (i : ℕ) : Mass := ML107.getD i (fun _ => 0)
private theorem pk1_30_30_26_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_26_0.cutWeight 2) i k = pk1_30_30_26_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_26_0.cutWeight 2) pk1_30_30_26_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_26_0_pointLimit_eq : pk1_30_30_26_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_26_0.cutWeight 2) (fun _ => pk1_30_30_26_0.initialMass) pk1_30_30_26_0_pointTab pk1_30_30_26_0_pointRun]; decide +kernel
theorem pk1_30_30_26_0_valid : pk1_30_30_26_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_26_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_26_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_26_0
section Prof_pk1_30_30_28_0
def pk1_30_30_28_0 : Profile := ⟨HS339, ML606, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk1_30_30_28_0_seedTab (i : ℕ) : Mass := ML355.getD i (fun _ => 0)
private theorem pk1_30_30_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_28_0.cutWeight 0) i k = pk1_30_30_28_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_28_0.cutWeight 0) pk1_30_30_28_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_28_0_seedLimit_eq : pk1_30_30_28_0.seedLimit = 1412254866 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_28_0.cutWeight 0) pk1_30_30_28_0.history pk1_30_30_28_0_seedTab pk1_30_30_28_0_seedRun]; decide +kernel
private def pk1_30_30_28_0_pointTab (i : ℕ) : Mass := ML356.getD i (fun _ => 0)
private theorem pk1_30_30_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_28_0.cutWeight 2) i k = pk1_30_30_28_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_28_0.cutWeight 2) pk1_30_30_28_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_28_0_pointLimit_eq : pk1_30_30_28_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_28_0.cutWeight 2) (fun _ => pk1_30_30_28_0.initialMass) pk1_30_30_28_0_pointTab pk1_30_30_28_0_pointRun]; decide +kernel
theorem pk1_30_30_28_0_valid : pk1_30_30_28_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_28_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_28_0
section Prof_pk1_30_30_2_0
def pk1_30_30_2_0 : Profile := ⟨HS59, ML161, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk1_30_30_2_0_seedTab (i : ℕ) : Mass := ML162.getD i (fun _ => 0)
private theorem pk1_30_30_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_2_0.cutWeight 0) i k = pk1_30_30_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_2_0.cutWeight 0) pk1_30_30_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_2_0_seedLimit_eq : pk1_30_30_2_0.seedLimit = 1299603024 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_2_0.cutWeight 0) pk1_30_30_2_0.history pk1_30_30_2_0_seedTab pk1_30_30_2_0_seedRun]; decide +kernel
private def pk1_30_30_2_0_pointTab (i : ℕ) : Mass := ML163.getD i (fun _ => 0)
private theorem pk1_30_30_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_2_0.cutWeight 2) i k = pk1_30_30_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_2_0.cutWeight 2) pk1_30_30_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_2_0_pointLimit_eq : pk1_30_30_2_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_2_0.cutWeight 2) (fun _ => pk1_30_30_2_0.initialMass) pk1_30_30_2_0_pointTab pk1_30_30_2_0_pointRun]; decide +kernel
theorem pk1_30_30_2_0_valid : pk1_30_30_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_2_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_2_0
section Prof_pk1_30_30_30_0
def pk1_30_30_30_0 : Profile := ⟨HS153, ML357, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk1_30_30_30_0_seedTab (i : ℕ) : Mass := ML1.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 0) i k = pk1_30_30_30_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_30_0_seedLimit_eq : pk1_30_30_30_0.seedLimit = 1255986680 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0.history pk1_30_30_30_0_seedTab pk1_30_30_30_0_seedRun]; decide +kernel
private def pk1_30_30_30_0_pointTab (i : ℕ) : Mass := ML2.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 2) i k = pk1_30_30_30_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_30_0.cutWeight 2) pk1_30_30_30_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_30_0_pointLimit_eq : pk1_30_30_30_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_30_0.cutWeight 2) (fun _ => pk1_30_30_30_0.initialMass) pk1_30_30_30_0_pointTab pk1_30_30_30_0_pointRun]; decide +kernel
theorem pk1_30_30_30_0_valid : pk1_30_30_30_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_30_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_30_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_30_0
section Prof_pk1_30_30_4_0
def pk1_30_30_4_0 : Profile := ⟨HS247, ML488, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk1_30_30_4_0_seedTab (i : ℕ) : Mass := ML156.getD i (fun _ => 0)
private theorem pk1_30_30_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_4_0.cutWeight 0) i k = pk1_30_30_4_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_4_0.cutWeight 0) pk1_30_30_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_4_0_seedLimit_eq : pk1_30_30_4_0.seedLimit = 1437346510 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_4_0.cutWeight 0) pk1_30_30_4_0.history pk1_30_30_4_0_seedTab pk1_30_30_4_0_seedRun]; decide +kernel
private def pk1_30_30_4_0_pointTab (i : ℕ) : Mass := ML157.getD i (fun _ => 0)
private theorem pk1_30_30_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_4_0.cutWeight 2) i k = pk1_30_30_4_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_4_0.cutWeight 2) pk1_30_30_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_4_0_pointLimit_eq : pk1_30_30_4_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_4_0.cutWeight 2) (fun _ => pk1_30_30_4_0.initialMass) pk1_30_30_4_0_pointTab pk1_30_30_4_0_pointRun]; decide +kernel
theorem pk1_30_30_4_0_valid : pk1_30_30_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_4_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_4_0
section Prof_pk1_30_30_8_0
def pk1_30_30_8_0 : Profile := ⟨HS340, ML607, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk1_30_30_8_0_seedTab (i : ℕ) : Mass := ML485.getD i (fun _ => 0)
private theorem pk1_30_30_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_8_0.cutWeight 0) i k = pk1_30_30_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_8_0.cutWeight 0) pk1_30_30_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_8_0_seedLimit_eq : pk1_30_30_8_0.seedLimit = 1423243695 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_8_0.cutWeight 0) pk1_30_30_8_0.history pk1_30_30_8_0_seedTab pk1_30_30_8_0_seedRun]; decide +kernel
private def pk1_30_30_8_0_pointTab (i : ℕ) : Mass := ML486.getD i (fun _ => 0)
private theorem pk1_30_30_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_8_0.cutWeight 2) i k = pk1_30_30_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_8_0.cutWeight 2) pk1_30_30_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_8_0_pointLimit_eq : pk1_30_30_8_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_8_0.cutWeight 2) (fun _ => pk1_30_30_8_0.initialMass) pk1_30_30_8_0_pointTab pk1_30_30_8_0_pointRun]; decide +kernel
theorem pk1_30_30_8_0_valid : pk1_30_30_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_8_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_8_0
section Prof_pk2_0_0_0_0
def pk2_0_0_0_0 : Profile := ⟨HS60, ML164, [], [], ![0, 0, 0, 0], 0, 0, 320, 8360⟩
private def pk2_0_0_0_0_seedTab (i : ℕ) : Mass := ML165.getD i (fun _ => 0)
private theorem pk2_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_0_0_0_0.cutWeight 0) i k = pk2_0_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_0_0_0_0.cutWeight 0) pk2_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_0_0_0_0_seedLimit_eq : pk2_0_0_0_0.seedLimit = 6256655547 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_0_0_0_0.cutWeight 0) pk2_0_0_0_0.history pk2_0_0_0_0_seedTab pk2_0_0_0_0_seedRun]; decide +kernel
private def pk2_0_0_0_0_pointTab (i : ℕ) : Mass := ML166.getD i (fun _ => 0)
private theorem pk2_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_0_0_0_0.cutWeight 2) i k = pk2_0_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_0_0_0_0.cutWeight 2) pk2_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_0_0_0_0_pointLimit_eq : pk2_0_0_0_0.pointLimit = 1146264737163 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_0_0_0_0.cutWeight 2) (fun _ => pk2_0_0_0_0.initialMass) pk2_0_0_0_0_pointTab pk2_0_0_0_0_pointRun]; decide +kernel
theorem pk2_0_0_0_0_valid : pk2_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_0_0_0_0 W27 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_0_0_0_0
section Prof_pk2_12_0_0_0
def pk2_12_0_0_0 : Profile := ⟨HS154, ML358, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def pk2_12_0_0_0_seedTab (i : ℕ) : Mass := ML174.getD i (fun _ => 0)
private theorem pk2_12_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_0_0_0.cutWeight 0) i k = pk2_12_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_12_0_0_0.cutWeight 0) pk2_12_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_0_0_0_seedLimit_eq : pk2_12_0_0_0.seedLimit = (16113941174 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_0_0_0.cutWeight 0) pk2_12_0_0_0.history pk2_12_0_0_0_seedTab pk2_12_0_0_0_seedRun]; decide +kernel
private def pk2_12_0_0_0_pointTab (i : ℕ) : Mass := ML175.getD i (fun _ => 0)
private theorem pk2_12_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_0_0_0.cutWeight 2) i k = pk2_12_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_12_0_0_0.cutWeight 2) pk2_12_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_0_0_0_pointLimit_eq : pk2_12_0_0_0.pointLimit = 1146264737163 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_0_0_0.cutWeight 2) (fun _ => pk2_12_0_0_0.initialMass) pk2_12_0_0_0_pointTab pk2_12_0_0_0_pointRun]; decide +kernel
theorem pk2_12_0_0_0_valid : pk2_12_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_12_0_0_0 W30 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_0_0_0
section Prof_pk2_12_12_0_0
def pk2_12_12_0_0 : Profile := ⟨HS248, ML489, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def pk2_12_12_0_0_seedTab (i : ℕ) : Mass := ML171.getD i (fun _ => 0)
private theorem pk2_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_0_0.cutWeight 0) i k = pk2_12_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_12_12_0_0.cutWeight 0) pk2_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_12_0_0_seedLimit_eq : pk2_12_12_0_0.seedLimit = (14237864095 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_0_0.cutWeight 0) pk2_12_12_0_0.history pk2_12_12_0_0_seedTab pk2_12_12_0_0_seedRun]; decide +kernel
private def pk2_12_12_0_0_pointTab (i : ℕ) : Mass := ML172.getD i (fun _ => 0)
private theorem pk2_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_0_0.cutWeight 2) i k = pk2_12_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_12_12_0_0.cutWeight 2) pk2_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_12_0_0_pointLimit_eq : pk2_12_12_0_0.pointLimit = 1146264737163 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_0_0.cutWeight 2) (fun _ => pk2_12_12_0_0.initialMass) pk2_12_12_0_0_pointTab pk2_12_12_0_0_pointRun]; decide +kernel
theorem pk2_12_12_0_0_valid : pk2_12_12_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_12_12_0_0 W70 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_12_0_0
section Prof_pk2_12_12_12_0
def pk2_12_12_12_0 : Profile := ⟨HS341, ML608, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def pk2_12_12_12_0_seedTab (i : ℕ) : Mass := ML361.getD i (fun _ => 0)
private theorem pk2_12_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_12_0.cutWeight 0) i k = pk2_12_12_12_0_seedTab i k := running_eq_table_fast 25 (pk2_12_12_12_0.cutWeight 0) pk2_12_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_12_12_0_seedLimit_eq : pk2_12_12_12_0.seedLimit = (11818997591 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_12_0.cutWeight 0) pk2_12_12_12_0.history pk2_12_12_12_0_seedTab pk2_12_12_12_0_seedRun]; decide +kernel
private def pk2_12_12_12_0_pointTab (i : ℕ) : Mass := ML362.getD i (fun _ => 0)
private theorem pk2_12_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_12_0.cutWeight 2) i k = pk2_12_12_12_0_pointTab i k := running_eq_table_fast 25 (pk2_12_12_12_0.cutWeight 2) pk2_12_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_12_12_0_pointLimit_eq : pk2_12_12_12_0.pointLimit = 1146264737163 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_12_0.cutWeight 2) (fun _ => pk2_12_12_12_0.initialMass) pk2_12_12_12_0_pointTab pk2_12_12_12_0_pointRun]; decide +kernel
theorem pk2_12_12_12_0_valid : pk2_12_12_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_12_12_12_0 W58 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_12_12_0
section Prof_pk2_12_4_4_0
def pk2_12_4_4_0 : Profile := ⟨HS61, ML167, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def pk2_12_4_4_0_seedTab (i : ℕ) : Mass := ML168.getD i (fun _ => 0)
private theorem pk2_12_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_4_4_0.cutWeight 0) i k = pk2_12_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_12_4_4_0.cutWeight 0) pk2_12_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_4_4_0_seedLimit_eq : pk2_12_4_4_0.seedLimit = (11966357204 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_4_4_0.cutWeight 0) pk2_12_4_4_0.history pk2_12_4_4_0_seedTab pk2_12_4_4_0_seedRun]; decide +kernel
private def pk2_12_4_4_0_pointTab (i : ℕ) : Mass := ML169.getD i (fun _ => 0)
private theorem pk2_12_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_4_4_0.cutWeight 2) i k = pk2_12_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_12_4_4_0.cutWeight 2) pk2_12_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_4_4_0_pointLimit_eq : pk2_12_4_4_0.pointLimit = 1146264737163 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_4_4_0.cutWeight 2) (fun _ => pk2_12_4_4_0.initialMass) pk2_12_4_4_0_pointTab pk2_12_4_4_0_pointRun]; decide +kernel
theorem pk2_12_4_4_0_valid : pk2_12_4_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_12_4_4_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_4_4_0
section Prof_pk2_12_8_8_0
def pk2_12_8_8_0 : Profile := ⟨HS155, ML359, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def pk2_12_8_8_0_seedTab (i : ℕ) : Mass := ML177.getD i (fun _ => 0)
private theorem pk2_12_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_8_8_0.cutWeight 0) i k = pk2_12_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_12_8_8_0.cutWeight 0) pk2_12_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_8_8_0_seedLimit_eq : pk2_12_8_8_0.seedLimit = (16003527593 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_8_8_0.cutWeight 0) pk2_12_8_8_0.history pk2_12_8_8_0_seedTab pk2_12_8_8_0_seedRun]; decide +kernel
private def pk2_12_8_8_0_pointTab (i : ℕ) : Mass := ML178.getD i (fun _ => 0)
private theorem pk2_12_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_8_8_0.cutWeight 2) i k = pk2_12_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_12_8_8_0.cutWeight 2) pk2_12_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_8_8_0_pointLimit_eq : pk2_12_8_8_0.pointLimit = 1146264737163 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_8_8_0.cutWeight 2) (fun _ => pk2_12_8_8_0.initialMass) pk2_12_8_8_0_pointTab pk2_12_8_8_0_pointRun]; decide +kernel
theorem pk2_12_8_8_0_valid : pk2_12_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_12_8_8_0 W30 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_8_8_0
section Prof_pk2_13_0_0_0
def pk2_13_0_0_0 : Profile := ⟨HS249, ML490, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def pk2_13_0_0_0_seedTab (i : ℕ) : Mass := ML174.getD i (fun _ => 0)
private theorem pk2_13_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_0_0_0.cutWeight 0) i k = pk2_13_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_0_0_0.cutWeight 0) pk2_13_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_0_0_0_seedLimit_eq : pk2_13_0_0_0.seedLimit = (15844467494 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_0_0_0.cutWeight 0) pk2_13_0_0_0.history pk2_13_0_0_0_seedTab pk2_13_0_0_0_seedRun]; decide +kernel
private def pk2_13_0_0_0_pointTab (i : ℕ) : Mass := ML175.getD i (fun _ => 0)
private theorem pk2_13_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_0_0_0.cutWeight 2) i k = pk2_13_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_0_0_0.cutWeight 2) pk2_13_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_0_0_0_pointLimit_eq : pk2_13_0_0_0.pointLimit = 1077298685313 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_0_0_0.cutWeight 2) (fun _ => pk2_13_0_0_0.initialMass) pk2_13_0_0_0_pointTab pk2_13_0_0_0_pointRun]; decide +kernel
theorem pk2_13_0_0_0_valid : pk2_13_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_0_0_0 W30 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_0_0_0
section Prof_pk2_13_12_8_0
def pk2_13_12_8_0 : Profile := ⟨HS342, ML609, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def pk2_13_12_8_0_seedTab (i : ℕ) : Mass := ML610.getD i (fun _ => 0)
private theorem pk2_13_12_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_12_8_0.cutWeight 0) i k = pk2_13_12_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_12_8_0.cutWeight 0) pk2_13_12_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_12_8_0_seedLimit_eq : pk2_13_12_8_0.seedLimit = (14086985785 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_12_8_0.cutWeight 0) pk2_13_12_8_0.history pk2_13_12_8_0_seedTab pk2_13_12_8_0_seedRun]; decide +kernel
private def pk2_13_12_8_0_pointTab (i : ℕ) : Mass := ML611.getD i (fun _ => 0)
private theorem pk2_13_12_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_12_8_0.cutWeight 2) i k = pk2_13_12_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_12_8_0.cutWeight 2) pk2_13_12_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_12_8_0_pointLimit_eq : pk2_13_12_8_0.pointLimit = 1077298685313 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_12_8_0.cutWeight 2) (fun _ => pk2_13_12_8_0.initialMass) pk2_13_12_8_0_pointTab pk2_13_12_8_0_pointRun]; decide +kernel
theorem pk2_13_12_8_0_valid : pk2_13_12_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_12_8_0 W70 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_12_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_12_8_0
section Prof_pk2_13_13_0_0
def pk2_13_13_0_0 : Profile := ⟨HS62, ML170, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def pk2_13_13_0_0_seedTab (i : ℕ) : Mass := ML171.getD i (fun _ => 0)
private theorem pk2_13_13_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_0_0.cutWeight 0) i k = pk2_13_13_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_0_0.cutWeight 0) pk2_13_13_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_0_0_seedLimit_eq : pk2_13_13_0_0.seedLimit = (14129050495 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_0_0.cutWeight 0) pk2_13_13_0_0.history pk2_13_13_0_0_seedTab pk2_13_13_0_0_seedRun]; decide +kernel
private def pk2_13_13_0_0_pointTab (i : ℕ) : Mass := ML172.getD i (fun _ => 0)
private theorem pk2_13_13_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_0_0.cutWeight 2) i k = pk2_13_13_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_0_0.cutWeight 2) pk2_13_13_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_0_0_pointLimit_eq : pk2_13_13_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_0_0.cutWeight 2) (fun _ => pk2_13_13_0_0.initialMass) pk2_13_13_0_0_pointTab pk2_13_13_0_0_pointRun]; decide +kernel
theorem pk2_13_13_0_0_valid : pk2_13_13_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_0_0 W29 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_0_0
section Prof_pk2_13_13_12_0
def pk2_13_13_12_0 : Profile := ⟨HS156, ML360, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def pk2_13_13_12_0_seedTab (i : ℕ) : Mass := ML361.getD i (fun _ => 0)
private theorem pk2_13_13_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_12_0.cutWeight 0) i k = pk2_13_13_12_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_12_0.cutWeight 0) pk2_13_13_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_12_0_seedLimit_eq : pk2_13_13_12_0.seedLimit = (11710183991 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_12_0.cutWeight 0) pk2_13_13_12_0.history pk2_13_13_12_0_seedTab pk2_13_13_12_0_seedRun]; decide +kernel
private def pk2_13_13_12_0_pointTab (i : ℕ) : Mass := ML362.getD i (fun _ => 0)
private theorem pk2_13_13_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_12_0.cutWeight 2) i k = pk2_13_13_12_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_12_0.cutWeight 2) pk2_13_13_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_12_0_pointLimit_eq : pk2_13_13_12_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_12_0.cutWeight 2) (fun _ => pk2_13_13_12_0.initialMass) pk2_13_13_12_0_pointTab pk2_13_13_12_0_pointRun]; decide +kernel
theorem pk2_13_13_12_0_valid : pk2_13_13_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_12_0 W58 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_12_0
section Prof_pk2_13_13_5_0
def pk2_13_13_5_0 : Profile := ⟨HS250, ML491, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def pk2_13_13_5_0_seedTab (i : ℕ) : Mass := ML492.getD i (fun _ => 0)
private theorem pk2_13_13_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_5_0.cutWeight 0) i k = pk2_13_13_5_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_5_0.cutWeight 0) pk2_13_13_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_5_0_seedLimit_eq : pk2_13_13_5_0.seedLimit = (11789525813 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_5_0.cutWeight 0) pk2_13_13_5_0.history pk2_13_13_5_0_seedTab pk2_13_13_5_0_seedRun]; decide +kernel
private def pk2_13_13_5_0_pointTab (i : ℕ) : Mass := ML493.getD i (fun _ => 0)
private theorem pk2_13_13_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_5_0.cutWeight 2) i k = pk2_13_13_5_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_5_0.cutWeight 2) pk2_13_13_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_5_0_pointLimit_eq : pk2_13_13_5_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_5_0.cutWeight 2) (fun _ => pk2_13_13_5_0.initialMass) pk2_13_13_5_0_pointTab pk2_13_13_5_0_pointRun]; decide +kernel
theorem pk2_13_13_5_0_valid : pk2_13_13_5_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_5_0 W58 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_5_0
section Prof_pk2_13_13_9_0
def pk2_13_13_9_0 : Profile := ⟨HS343, ML612, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def pk2_13_13_9_0_seedTab (i : ℕ) : Mass := ML610.getD i (fun _ => 0)
private theorem pk2_13_13_9_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_9_0.cutWeight 0) i k = pk2_13_13_9_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_9_0.cutWeight 0) pk2_13_13_9_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_9_0_seedLimit_eq : pk2_13_13_9_0.seedLimit = (14067996745 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_9_0.cutWeight 0) pk2_13_13_9_0.history pk2_13_13_9_0_seedTab pk2_13_13_9_0_seedRun]; decide +kernel
private def pk2_13_13_9_0_pointTab (i : ℕ) : Mass := ML611.getD i (fun _ => 0)
private theorem pk2_13_13_9_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_9_0.cutWeight 2) i k = pk2_13_13_9_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_9_0.cutWeight 2) pk2_13_13_9_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_9_0_pointLimit_eq : pk2_13_13_9_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_9_0.cutWeight 2) (fun _ => pk2_13_13_9_0.initialMass) pk2_13_13_9_0_pointTab pk2_13_13_9_0_pointRun]; decide +kernel
theorem pk2_13_13_9_0_valid : pk2_13_13_9_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_9_0 W29 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_9_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_9_0
section Prof_pk2_13_1_0_0
def pk2_13_1_0_0 : Profile := ⟨HS63, ML173, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def pk2_13_1_0_0_seedTab (i : ℕ) : Mass := ML174.getD i (fun _ => 0)
private theorem pk2_13_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_1_0_0.cutWeight 0) i k = pk2_13_1_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_1_0_0.cutWeight 0) pk2_13_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_1_0_0_seedLimit_eq : pk2_13_1_0_0.seedLimit = (15787500374 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_1_0_0.cutWeight 0) pk2_13_1_0_0.history pk2_13_1_0_0_seedTab pk2_13_1_0_0_seedRun]; decide +kernel
private def pk2_13_1_0_0_pointTab (i : ℕ) : Mass := ML175.getD i (fun _ => 0)
private theorem pk2_13_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_1_0_0.cutWeight 2) i k = pk2_13_1_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_1_0_0.cutWeight 2) pk2_13_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_1_0_0_pointLimit_eq : pk2_13_1_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_1_0_0.cutWeight 2) (fun _ => pk2_13_1_0_0.initialMass) pk2_13_1_0_0_pointTab pk2_13_1_0_0_pointRun]; decide +kernel
theorem pk2_13_1_0_0_valid : pk2_13_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_1_0_0 W30 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_1_0_0
section Prof_pk2_13_4_4_0
def pk2_13_4_4_0 : Profile := ⟨HS157, ML363, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def pk2_13_4_4_0_seedTab (i : ℕ) : Mass := ML168.getD i (fun _ => 0)
private theorem pk2_13_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_4_4_0.cutWeight 0) i k = pk2_13_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_13_4_4_0.cutWeight 0) pk2_13_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_4_4_0_seedLimit_eq : pk2_13_4_4_0.seedLimit = (11876532644 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_4_4_0.cutWeight 0) pk2_13_4_4_0.history pk2_13_4_4_0_seedTab pk2_13_4_4_0_seedRun]; decide +kernel
private def pk2_13_4_4_0_pointTab (i : ℕ) : Mass := ML169.getD i (fun _ => 0)
private theorem pk2_13_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_4_4_0.cutWeight 2) i k = pk2_13_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_13_4_4_0.cutWeight 2) pk2_13_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_4_4_0_pointLimit_eq : pk2_13_4_4_0.pointLimit = 1077298685313 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_4_4_0.cutWeight 2) (fun _ => pk2_13_4_4_0.initialMass) pk2_13_4_4_0_pointTab pk2_13_4_4_0_pointRun]; decide +kernel
theorem pk2_13_4_4_0_valid : pk2_13_4_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_4_4_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_4_4_0
section Prof_pk2_13_5_0_0
def pk2_13_5_0_0 : Profile := ⟨HS251, ML494, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def pk2_13_5_0_0_seedTab (i : ℕ) : Mass := ML495.getD i (fun _ => 0)
private theorem pk2_13_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_0_0.cutWeight 0) i k = pk2_13_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_5_0_0.cutWeight 0) pk2_13_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_5_0_0_seedLimit_eq : pk2_13_5_0_0.seedLimit = (14196233014 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_0_0.cutWeight 0) pk2_13_5_0_0.history pk2_13_5_0_0_seedTab pk2_13_5_0_0_seedRun]; decide +kernel
private def pk2_13_5_0_0_pointTab (i : ℕ) : Mass := ML496.getD i (fun _ => 0)
private theorem pk2_13_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_0_0.cutWeight 2) i k = pk2_13_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_5_0_0.cutWeight 2) pk2_13_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_5_0_0_pointLimit_eq : pk2_13_5_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_0_0.cutWeight 2) (fun _ => pk2_13_5_0_0.initialMass) pk2_13_5_0_0_pointTab pk2_13_5_0_0_pointRun]; decide +kernel
theorem pk2_13_5_0_0_valid : pk2_13_5_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_5_0_0 W29 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_5_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_5_0_0
section Prof_pk2_13_5_4_0
def pk2_13_5_4_0 : Profile := ⟨HS344, ML613, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def pk2_13_5_4_0_seedTab (i : ℕ) : Mass := ML168.getD i (fun _ => 0)
private theorem pk2_13_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_4_0.cutWeight 0) i k = pk2_13_5_4_0_seedTab i k := running_eq_table_fast 25 (pk2_13_5_4_0.cutWeight 0) pk2_13_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_5_4_0_seedLimit_eq : pk2_13_5_4_0.seedLimit = (11857543604 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_4_0.cutWeight 0) pk2_13_5_4_0.history pk2_13_5_4_0_seedTab pk2_13_5_4_0_seedRun]; decide +kernel
private def pk2_13_5_4_0_pointTab (i : ℕ) : Mass := ML169.getD i (fun _ => 0)
private theorem pk2_13_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_4_0.cutWeight 2) i k = pk2_13_5_4_0_pointTab i k := running_eq_table_fast 25 (pk2_13_5_4_0.cutWeight 2) pk2_13_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_5_4_0_pointLimit_eq : pk2_13_5_4_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_4_0.cutWeight 2) (fun _ => pk2_13_5_4_0.initialMass) pk2_13_5_4_0_pointTab pk2_13_5_4_0_pointRun]; decide +kernel
theorem pk2_13_5_4_0_valid : pk2_13_5_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_5_4_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_5_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_5_4_0
section Prof_pk2_13_8_0_0
def pk2_13_8_0_0 : Profile := ⟨HS64, ML176, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def pk2_13_8_0_0_seedTab (i : ℕ) : Mass := ML177.getD i (fun _ => 0)
private theorem pk2_13_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_0_0.cutWeight 0) i k = pk2_13_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_8_0_0.cutWeight 0) pk2_13_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_8_0_0_seedLimit_eq : pk2_13_8_0_0.seedLimit = (15789843407 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_0_0.cutWeight 0) pk2_13_8_0_0.history pk2_13_8_0_0_seedTab pk2_13_8_0_0_seedRun]; decide +kernel
private def pk2_13_8_0_0_pointTab (i : ℕ) : Mass := ML178.getD i (fun _ => 0)
private theorem pk2_13_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_0_0.cutWeight 2) i k = pk2_13_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_8_0_0.cutWeight 2) pk2_13_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_8_0_0_pointLimit_eq : pk2_13_8_0_0.pointLimit = 1077298685313 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_0_0.cutWeight 2) (fun _ => pk2_13_8_0_0.initialMass) pk2_13_8_0_0_pointTab pk2_13_8_0_0_pointRun]; decide +kernel
theorem pk2_13_8_0_0_valid : pk2_13_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_8_0_0 W30 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_8_0_0
section Prof_pk2_13_8_8_0
def pk2_13_8_8_0 : Profile := ⟨HS158, ML364, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def pk2_13_8_8_0_seedTab (i : ℕ) : Mass := ML177.getD i (fun _ => 0)
private theorem pk2_13_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_8_0.cutWeight 0) i k = pk2_13_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_8_8_0.cutWeight 0) pk2_13_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_8_8_0_seedLimit_eq : pk2_13_8_8_0.seedLimit = (15734053913 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_8_0.cutWeight 0) pk2_13_8_8_0.history pk2_13_8_8_0_seedTab pk2_13_8_8_0_seedRun]; decide +kernel
private def pk2_13_8_8_0_pointTab (i : ℕ) : Mass := ML178.getD i (fun _ => 0)
private theorem pk2_13_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_8_0.cutWeight 2) i k = pk2_13_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_8_8_0.cutWeight 2) pk2_13_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_8_8_0_pointLimit_eq : pk2_13_8_8_0.pointLimit = 1077298685313 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_8_0.cutWeight 2) (fun _ => pk2_13_8_8_0.initialMass) pk2_13_8_8_0_pointTab pk2_13_8_8_0_pointRun]; decide +kernel
theorem pk2_13_8_8_0_valid : pk2_13_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_8_8_0 W30 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_8_8_0
section Prof_pk2_13_9_0_0
def pk2_13_9_0_0 : Profile := ⟨HS252, ML497, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def pk2_13_9_0_0_seedTab (i : ℕ) : Mass := ML177.getD i (fun _ => 0)
private theorem pk2_13_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_0_0.cutWeight 0) i k = pk2_13_9_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_9_0_0.cutWeight 0) pk2_13_9_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_9_0_0_seedLimit_eq : pk2_13_9_0_0.seedLimit = (15732876287 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_0_0.cutWeight 0) pk2_13_9_0_0.history pk2_13_9_0_0_seedTab pk2_13_9_0_0_seedRun]; decide +kernel
private def pk2_13_9_0_0_pointTab (i : ℕ) : Mass := ML178.getD i (fun _ => 0)
private theorem pk2_13_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_0_0.cutWeight 2) i k = pk2_13_9_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_9_0_0.cutWeight 2) pk2_13_9_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_9_0_0_pointLimit_eq : pk2_13_9_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_0_0.cutWeight 2) (fun _ => pk2_13_9_0_0.initialMass) pk2_13_9_0_0_pointTab pk2_13_9_0_0_pointRun]; decide +kernel
theorem pk2_13_9_0_0_valid : pk2_13_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_9_0_0 W30 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_9_0_0
section Prof_pk2_13_9_8_0
def pk2_13_9_8_0 : Profile := ⟨HS345, ML614, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def pk2_13_9_8_0_seedTab (i : ℕ) : Mass := ML177.getD i (fun _ => 0)
private theorem pk2_13_9_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_8_0.cutWeight 0) i k = pk2_13_9_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_9_8_0.cutWeight 0) pk2_13_9_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_9_8_0_seedLimit_eq : pk2_13_9_8_0.seedLimit = (15677086793 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_8_0.cutWeight 0) pk2_13_9_8_0.history pk2_13_9_8_0_seedTab pk2_13_9_8_0_seedRun]; decide +kernel
private def pk2_13_9_8_0_pointTab (i : ℕ) : Mass := ML178.getD i (fun _ => 0)
private theorem pk2_13_9_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_8_0.cutWeight 2) i k = pk2_13_9_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_9_8_0.cutWeight 2) pk2_13_9_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_9_8_0_pointLimit_eq : pk2_13_9_8_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_8_0.cutWeight 2) (fun _ => pk2_13_9_8_0.initialMass) pk2_13_9_8_0_pointTab pk2_13_9_8_0_pointRun]; decide +kernel
theorem pk2_13_9_8_0_valid : pk2_13_9_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_9_8_0 W30 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_9_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_9_8_0
section Prof_pk2_16_16_16_0
def pk2_16_16_16_0 : Profile := ⟨HS65, ML179, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_16_16_16_0_seedTab (i : ℕ) : Mass := ML180.getD i (fun _ => 0)
private theorem pk2_16_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_16_16_16_0.cutWeight 0) i k = pk2_16_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_16_16_16_0.cutWeight 0) pk2_16_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_16_16_16_0_seedLimit_eq : pk2_16_16_16_0.seedLimit = 6143130648 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_16_16_16_0.cutWeight 0) pk2_16_16_16_0.history pk2_16_16_16_0_seedTab pk2_16_16_16_0_seedRun]; decide +kernel
private def pk2_16_16_16_0_pointTab (i : ℕ) : Mass := ML181.getD i (fun _ => 0)
private theorem pk2_16_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_16_16_16_0.cutWeight 2) i k = pk2_16_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_16_16_16_0.cutWeight 2) pk2_16_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_16_16_16_0_pointLimit_eq : pk2_16_16_16_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_16_16_16_0.cutWeight 2) (fun _ => pk2_16_16_16_0.initialMass) pk2_16_16_16_0_pointTab pk2_16_16_16_0_pointRun]; decide +kernel
theorem pk2_16_16_16_0_valid : pk2_16_16_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_16_16_16_0 W31 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_16_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_16_16_16_0
section Prof_pk2_20_0_0_0
def pk2_20_0_0_0 : Profile := ⟨HS159, ML365, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_20_0_0_0_seedTab (i : ℕ) : Mass := ML186.getD i (fun _ => 0)
private theorem pk2_20_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_0_0_0.cutWeight 0) i k = pk2_20_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_0_0_0.cutWeight 0) pk2_20_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_0_0_0_seedLimit_eq : pk2_20_0_0_0.seedLimit = (16125207056 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_0_0_0.cutWeight 0) pk2_20_0_0_0.history pk2_20_0_0_0_seedTab pk2_20_0_0_0_seedRun]; decide +kernel
private def pk2_20_0_0_0_pointTab (i : ℕ) : Mass := ML187.getD i (fun _ => 0)
private theorem pk2_20_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_0_0_0.cutWeight 2) i k = pk2_20_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_0_0_0.cutWeight 2) pk2_20_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_0_0_0_pointLimit_eq : pk2_20_0_0_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_0_0_0.cutWeight 2) (fun _ => pk2_20_0_0_0.initialMass) pk2_20_0_0_0_pointTab pk2_20_0_0_0_pointRun]; decide +kernel
theorem pk2_20_0_0_0_valid : pk2_20_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_0_0_0 W33 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_0_0_0
section Prof_pk2_20_16_16_0
def pk2_20_16_16_0 : Profile := ⟨HS253, ML498, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_20_16_16_0_seedTab (i : ℕ) : Mass := ML499.getD i (fun _ => 0)
private theorem pk2_20_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_16_16_0.cutWeight 0) i k = pk2_20_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_20_16_16_0.cutWeight 0) pk2_20_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_16_16_0_seedLimit_eq : pk2_20_16_16_0.seedLimit = (16060589540 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_16_16_0.cutWeight 0) pk2_20_16_16_0.history pk2_20_16_16_0_seedTab pk2_20_16_16_0_seedRun]; decide +kernel
private def pk2_20_16_16_0_pointTab (i : ℕ) : Mass := ML500.getD i (fun _ => 0)
private theorem pk2_20_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_16_16_0.cutWeight 2) i k = pk2_20_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_20_16_16_0.cutWeight 2) pk2_20_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_16_16_0_pointLimit_eq : pk2_20_16_16_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_16_16_0.cutWeight 2) (fun _ => pk2_20_16_16_0.initialMass) pk2_20_16_16_0_pointTab pk2_20_16_16_0_pointRun]; decide +kernel
theorem pk2_20_16_16_0_valid : pk2_20_16_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_16_16_0 W33 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_16_16_0
section Prof_pk2_20_20_0_0
def pk2_20_20_0_0 : Profile := ⟨HS346, ML615, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_20_20_0_0_seedTab (i : ℕ) : Mass := ML373.getD i (fun _ => 0)
private theorem pk2_20_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_0_0.cutWeight 0) i k = pk2_20_20_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_0_0.cutWeight 0) pk2_20_20_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_0_0_seedLimit_eq : pk2_20_20_0_0.seedLimit = (14254772392 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_0_0.cutWeight 0) pk2_20_20_0_0.history pk2_20_20_0_0_seedTab pk2_20_20_0_0_seedRun]; decide +kernel
private def pk2_20_20_0_0_pointTab (i : ℕ) : Mass := ML374.getD i (fun _ => 0)
private theorem pk2_20_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_0_0.cutWeight 2) i k = pk2_20_20_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_0_0.cutWeight 2) pk2_20_20_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_0_0_pointLimit_eq : pk2_20_20_0_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_0_0.cutWeight 2) (fun _ => pk2_20_20_0_0.initialMass) pk2_20_20_0_0_pointTab pk2_20_20_0_0_pointRun]; decide +kernel
theorem pk2_20_20_0_0_valid : pk2_20_20_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_20_0_0 W32 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_20_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_0_0
section Prof_pk2_20_20_16_0
def pk2_20_20_16_0 : Profile := ⟨HS66, ML182, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_20_20_16_0_seedTab (i : ℕ) : Mass := ML183.getD i (fun _ => 0)
private theorem pk2_20_20_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_16_0.cutWeight 0) i k = pk2_20_20_16_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_16_0.cutWeight 0) pk2_20_20_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_16_0_seedLimit_eq : pk2_20_20_16_0.seedLimit = (14229419200 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_16_0.cutWeight 0) pk2_20_20_16_0.history pk2_20_20_16_0_seedTab pk2_20_20_16_0_seedRun]; decide +kernel
private def pk2_20_20_16_0_pointTab (i : ℕ) : Mass := ML184.getD i (fun _ => 0)
private theorem pk2_20_20_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_16_0.cutWeight 2) i k = pk2_20_20_16_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_16_0.cutWeight 2) pk2_20_20_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_16_0_pointLimit_eq : pk2_20_20_16_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_16_0.cutWeight 2) (fun _ => pk2_20_20_16_0.initialMass) pk2_20_20_16_0_pointTab pk2_20_20_16_0_pointRun]; decide +kernel
theorem pk2_20_20_16_0_valid : pk2_20_20_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_20_16_0 W32 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_20_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_16_0
section Prof_pk2_20_20_4_0
def pk2_20_20_4_0 : Profile := ⟨HS160, ML366, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_20_20_4_0_seedTab (i : ℕ) : Mass := ML367.getD i (fun _ => 0)
private theorem pk2_20_20_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_4_0.cutWeight 0) i k = pk2_20_20_4_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_4_0.cutWeight 0) pk2_20_20_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_4_0_seedLimit_eq : pk2_20_20_4_0.seedLimit = (11875748504 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_4_0.cutWeight 0) pk2_20_20_4_0.history pk2_20_20_4_0_seedTab pk2_20_20_4_0_seedRun]; decide +kernel
private def pk2_20_20_4_0_pointTab (i : ℕ) : Mass := ML368.getD i (fun _ => 0)
private theorem pk2_20_20_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_4_0.cutWeight 2) i k = pk2_20_20_4_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_4_0.cutWeight 2) pk2_20_20_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_4_0_pointLimit_eq : pk2_20_20_4_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_4_0.cutWeight 2) (fun _ => pk2_20_20_4_0.initialMass) pk2_20_20_4_0_pointTab pk2_20_20_4_0_pointRun]; decide +kernel
theorem pk2_20_20_4_0_valid : pk2_20_20_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_20_4_0 W59 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_20_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_4_0
section Prof_pk2_20_4_0_0
def pk2_20_4_0_0 : Profile := ⟨HS254, ML501, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_20_4_0_0_seedTab (i : ℕ) : Mass := ML502.getD i (fun _ => 0)
private theorem pk2_20_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_0_0.cutWeight 0) i k = pk2_20_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_4_0_0.cutWeight 0) pk2_20_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_4_0_0_seedLimit_eq : pk2_20_4_0_0.seedLimit = (14294036716 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_0_0.cutWeight 0) pk2_20_4_0_0.history pk2_20_4_0_0_seedTab pk2_20_4_0_0_seedRun]; decide +kernel
private def pk2_20_4_0_0_pointTab (i : ℕ) : Mass := ML503.getD i (fun _ => 0)
private theorem pk2_20_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_0_0.cutWeight 2) i k = pk2_20_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_4_0_0.cutWeight 2) pk2_20_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_4_0_0_pointLimit_eq : pk2_20_4_0_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_0_0.cutWeight 2) (fun _ => pk2_20_4_0_0.initialMass) pk2_20_4_0_0_pointTab pk2_20_4_0_0_pointRun]; decide +kernel
theorem pk2_20_4_0_0_valid : pk2_20_4_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_4_0_0 W32 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_4_0_0
section Prof_pk2_20_4_4_0
def pk2_20_4_4_0 : Profile := ⟨HS347, ML616, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_20_4_4_0_seedTab (i : ℕ) : Mass := ML191.getD i (fun _ => 0)
private theorem pk2_20_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_4_0.cutWeight 0) i k = pk2_20_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_20_4_4_0.cutWeight 0) pk2_20_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_4_4_0_seedLimit_eq : pk2_20_4_4_0.seedLimit = (11915012828 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_4_0.cutWeight 0) pk2_20_4_4_0.history pk2_20_4_4_0_seedTab pk2_20_4_4_0_seedRun]; decide +kernel
private def pk2_20_4_4_0_pointTab (i : ℕ) : Mass := ML192.getD i (fun _ => 0)
private theorem pk2_20_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_4_0.cutWeight 2) i k = pk2_20_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_20_4_4_0.cutWeight 2) pk2_20_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_4_4_0_pointLimit_eq : pk2_20_4_4_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_4_0.cutWeight 2) (fun _ => pk2_20_4_4_0.initialMass) pk2_20_4_4_0_pointTab pk2_20_4_4_0_pointRun]; decide +kernel
theorem pk2_20_4_4_0_valid : pk2_20_4_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_4_4_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_4_4_0
section Prof_pk2_21_0_0_0
def pk2_21_0_0_0 : Profile := ⟨HS67, ML185, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_21_0_0_0_seedTab (i : ℕ) : Mass := ML186.getD i (fun _ => 0)
private theorem pk2_21_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_0_0_0.cutWeight 0) i k = pk2_21_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_0_0_0.cutWeight 0) pk2_21_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_0_0_0_seedLimit_eq : pk2_21_0_0_0.seedLimit = (15855733376 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_0_0_0.cutWeight 0) pk2_21_0_0_0.history pk2_21_0_0_0_seedTab pk2_21_0_0_0_seedRun]; decide +kernel
private def pk2_21_0_0_0_pointTab (i : ℕ) : Mass := ML187.getD i (fun _ => 0)
private theorem pk2_21_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_0_0_0.cutWeight 2) i k = pk2_21_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_0_0_0.cutWeight 2) pk2_21_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_0_0_0_pointLimit_eq : pk2_21_0_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_0_0_0.cutWeight 2) (fun _ => pk2_21_0_0_0.initialMass) pk2_21_0_0_0_pointTab pk2_21_0_0_0_pointRun]; decide +kernel
theorem pk2_21_0_0_0_valid : pk2_21_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_0_0_0 W33 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_0_0_0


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
private def vx3:Vec:=![1233111520834,68792617745,10494902534,264512445]
private def vx4:Vec:=![574946430655,53264214917,8003432515,325182630]
private def vx5:Vec:=![1264476174328,93416174495,15554623769,470108219]
private def vx6:Vec:=![1264476174328,93416174496,15554623824,470108219]
private def vx7:Vec:=![2458473881262,134545368401,24734594087,470704328]
private def vx8:Vec:=![1889963923369,123367350139,23091681636,506272128]
private def vx9:Vec:=![1278710323600,108586655875,21102182177,556381547]
private def vx10:Vec:=![2458473881262,134545368402,24734594087,470704329]
private def vx11:Vec:=![1889963923369,123367350139,23091681637,506272128]
private def vx12:Vec:=![2458473881262,134545368401,24734594087,470704329]
private def vx13:Vec:=![1278710323600,108586655875,21102182177,556381548]
private def vx14:Vec:=![1889963934079,123367342613,23091681638,506272011]
private def vx15:Vec:=![1278710323600,108586655875,21102182176,556381548]
private def vx16:Vec:=![2458473886440,134545348558,24734594087,470704114]
private def vx17:Vec:=![2458473886440,134545347450,24734594086,470704114]
private def vx18:Vec:=![482621246039,37037720009,1425446510,272923400]
private def vx19:Vec:=![1889963920996,123367401669,23091681626,506272114]
private def vx20:Vec:=![1278710297148,108586638138,21102181910,556381394]
private def vx21:Vec:=![1264476174328,93416190272,15554623719,470108220]
private def vx22:Vec:=![1264476174328,93416142330,15554624104,470108334]
private def vx23:Vec:=![1278710298670,108586673748,21102182222,556381642]
private def vx24:Vec:=![1278710298670,108586649079,21102182177,556381641]
private def vx25:Vec:=![1278710306535,108586650223,21102182177,556381550]
private def vx26:Vec:=![1889963928216,123367352253,23091681682,506271992]
private def vx27:Vec:=![2458473872520,134545348558,24734594131,470704114]
private def vx28:Vec:=![2458473870258,134545598479,24734593862,470704117]
private def vx29:Vec:=![2458473872530,134545434783,24734593862,470704116]
private def vx30:Vec:=![1889963920996,123367358495,23091681369,506272114]
private def vx31:Vec:=![0,25655534385,0,314570786]
private def vx32:Vec:=![1264476174329,93416144208,15554623729,470107658]
private def vx33:Vec:=![77414909839,24675086942,0,332436242]
private def vx34:Vec:=![26838815956500,0,0,0]
private def vx35:Vec:=![3486888644720,150901882548,27360553123,422344915]
private def vx36:Vec:=![3486888642444,150901882548,27360553123,422344915]
private def vx37:Vec:=![110282368806,0,0,0]
private def vx38:Vec:=![1433907814573,71743744632,20727126363,147200581]
private def vx39:Vec:=![4482456885257,184455799738,45524527379,245945762]
private def vx40:Vec:=![1889963928216,123367639807,23091681681,506271992]
private def vx41:Vec:=![2458473872520,134545347450,24734594131,470704114]
private def vx42:Vec:=![1278710314109,108586729021,21102182587,556381394]
private def vx43:Vec:=![1889963920996,123367367146,23091681519,506272114]
private def vx44:Vec:=![1889963920996,123367367146,23091681360,506272114]
private def vx45:Vec:=![2458473872530,134545598478,24734593862,470704117]
private def vx46:Vec:=![2458473870258,134545598478,24734593862,470704117]
private def rt0:Nat×Nat:=(170456489,1529890)
private def rt1:Nat×Nat:=(202924386,1260898)
private def rt2:Nat×Nat:=(146945252,1798459)
private def rt3:Nat×Nat:=(129133709,2066761)
private def rt4:Nat×Nat:=(250671290,991188)
private def rt5:Nat×Nat:=(118916216,2262996)
private def rt6:Nat×Nat:=(115173309,2334881)
private def rt7:Nat×Nat:=(101452736,2674906)
private def rt8:Nat×Nat:=(111017616,2433995)
private def rt9:Nat×Nat:=(103936890,2602873)
private def rt10:Nat×Nat:=(94845184,2866505)
private def rt11:Nat×Nat:=(61759603,4477099)
private def rt12:Nat×Nat:=(124640788,2153051)
private def rt13:Nat×Nat:=(131540992,2030499)
private def rt14:Nat×Nat:=(94698056,2870771)
private def rt15:Nat×Nat:=(58375516,4744722)
private def rt16:Nat×Nat:=(51800658,5367396)
private def rt17:Nat×Nat:=(64122264,4310718)
private def rt18:Nat×Nat:=(59588243,4648816)
private def rt19:Nat×Nat:=(327800896,720094)
private def rt20:Nat×Nat:=(114749288,2344994)
private def rt21:Nat×Nat:=(52610033,5279919)
private def rt22:Nat×Nat:=(104504932,2589325)
private def rt23:Nat×Nat:=(149525600,1768984)
private def rt24:Nat×Nat:=(102771088,2636678)
private def rt25:Nat×Nat:=(47881041,5815068)
private def rt26:Nat×Nat:=(67782571,4071088)
private def rt27:Nat×Nat:=(54449544,5099809)
private def rt28:Nat×Nat:=(124840903,2149207)
private def rt29:Nat×Nat:=(139055090,1917312)
private def rt30:Nat×Nat:=(162046275,1625960)
private def rt31:Nat×Nat:=(57016054,4864689)
private def rt32:Nat×Nat:=(159207835,1658383)
private def rt33:Nat×Nat:=(159207934,1658382)
private def rt34:Nat×Nat:=(139055189,1917310)
private def rt35:Nat×Nat:=(86836416,3143950)
private def rt36:Nat×Nat:=(171767955,1519024)
private def rt37:Nat×Nat:=(156373650,1690758)
private def rt38:Nat×Nat:=(150077360,1762681)
private def rt39:Nat×Nat:=(150077459,1762680)
private def rt40:Nat×Nat:=(74276080,3700611)
private def rt41:Nat×Nat:=(156478065,1689566)
private def rt42:Nat×Nat:=(146856485,1799796)
private def rt43:Nat×Nat:=(134761449,1981988)
private def rt44:Nat×Nat:=(160358840,1645235)
private def rt45:Nat×Nat:=(53571243,5185805)
private def rt46:Nat×Nat:=(150249421,1760716)
private def rt47:Nat×Nat:=(146542872,1804521)
private def rt48:Nat×Nat:=(90240669,3025200)
private def rt49:Nat×Nat:=(133377833,2002830)
private def rt50:Nat×Nat:=(54283065,5116110)
private def rt51:Nat×Nat:=(49554074,5616396)
private def rt52:Nat×Nat:=(46060664,6051573)
private def rt53:Nat×Nat:=(90234144,3025426)
private def rt54:Nat×Nat:=(199860939,1286278)
private def rt55:Nat×Nat:=(134944458,1979231)
private def rt56:Nat×Nat:=(146981687,1798043)
private def rt57:Nat×Nat:=(152106445,1739503)
private def rt58:Nat×Nat:=(146473114,1805571)
private def rt59:Nat×Nat:=(112566967,2397043)
private def rt60:Nat×Nat:=(141708579,1877341)
private def rt61:Nat×Nat:=(124250567,2160545)
private def rt62:Nat×Nat:=(45017099,6196547)
private def rt63:Nat×Nat:=(48813937,5704287)
private def rt64:Nat×Nat:=(108018162,2505533)
private def rt65:Nat×Nat:=(89236132,3060003)
private def rt66:Nat×Nat:=(76480405,3592543)
private def rt67:Nat×Nat:=(57263853,4842821)
private def rt68:Nat×Nat:=(102265761,2651330)
private def rt69:Nat×Nat:=(143212513,1854687)
private def rt70:Nat×Nat:=(49801873,5586970)
private def rt71:Nat×Nat:=(135338158,1973301)
private def rt72:Nat×Nat:=(112086814,2408495)
private def rt73:Nat×Nat:=(55343022,5012327)
private def rt74:Nat×Nat:=(173498508,1504687)
private def rt75:Nat×Nat:=(139940978,1903967)
private def rt76:Nat×Nat:=(132194199,2020660)
private def rt77:Nat×Nat:=(216816129,1182427)
private def rt78:Nat×Nat:=(210384130,1218760)
private def rt79:Nat×Nat:=(134161136,1991031)
private def rt80:Nat×Nat:=(91124797,2994569)
private def rt81:Nat×Nat:=(74781783,3673142)
private def rt82:Nat×Nat:=(159154060,1658998)
private def rt83:Nat×Nat:=(77280097,3554598)
private def rt84:Nat×Nat:=(69083845,3990068)
private def rt85:Nat×Nat:=(240874293,1046528)
private def rt86:Nat×Nat:=(61159058,4524592)
private def rt87:Nat×Nat:=(104370944,2592521)
private def rt88:Nat×Nat:=(105411318,2567707)
private def rt89:Nat×Nat:=(52178272,5326583)
private def rt90:Nat×Nat:=(135908863,1964704)
private def rt91:Nat×Nat:=(68491794,4026931)
private def rt92:Nat×Nat:=(119942357,2243288)
private def rt93:Nat×Nat:=(60309156,4591804)
private def rt94:Nat×Nat:=(52934509,5248149)
private def rt95:Nat×Nat:=(66234220,4167491)
private def rt96:Nat×Nat:=(146071824,1811616)
private def rt97:Nat×Nat:=(81633830,3356197)
private def rt98:Nat×Nat:=(76657855,3584123)
private def rt99:Nat×Nat:=(163842035,1605447)
private def rt100:Nat×Nat:=(66308048,4162895)
private def rt101:Nat×Nat:=(60721902,4559163)
private def rt102:Nat×Nat:=(136180324,1960615)
private def rt103:Nat×Nat:=(76121512,3609572)
private def rt104:Nat×Nat:=(71145536,3871553)
private def rt105:Nat×Nat:=(64516387,4282963)
private def rt106:Nat×Nat:=(98217273,2768724)
private def rt107:Nat×Nat:=(144842611,1830132)
private def rt108:Nat×Nat:=(196146969,1317048)
private def rt109:Nat×Nat:=(86967603,3138598)
private def rt110:Nat×Nat:=(182289290,1431857)
private def rt111:Nat×Nat:=(140450928,1896286)
private def rt112:Nat×Nat:=(148490964,1780803)
private def rt113:Nat×Nat:=(133888681,1995135)
private def rt114:Nat×Nat:=(125424878,2137992)
private def rt115:Nat×Nat:=(77097652,3563255)
private def rt116:Nat×Nat:=(69859223,3941792)
private def rt117:Nat×Nat:=(61009832,4536393)
private def rt118:Nat×Nat:=(64393920,4291588)
private def rt119:Nat×Nat:=(99693985,2725904)
private def rt120:Nat×Nat:=(84787359,3227544)
private def rt121:Nat×Nat:=(91325180,2987626)
private def rt122:Nat×Nat:=(76416195,3595590)
private def rt123:Nat×Nat:=(80846704,3388309)
private def rt124:Nat×Nat:=(183304327,1423447)
private def rt125:Nat×Nat:=(169494616,1540877)
private def rt126:Nat×Nat:=(238074299,1062345)
private def rt127:Nat×Nat:=(135279575,1974183)
private def rt128:Nat×Nat:=(30794189,9119697)
private def rt129:Nat×Nat:=(62471482,4426968)
private def rt130:Nat×Nat:=(100093481,2714320)
private def rt131:Nat×Nat:=(139238099,1914555)
private def rt132:Nat×Nat:=(207964367,1232429)
private def rt133:Nat×Nat:=(72289746,3809074)
private def rt134:Nat×Nat:=(47036479,5924794)
private def rt135:Nat×Nat:=(64147730,4308925)
private def rt136:Nat×Nat:=(41738742,6693203)
private def rt137:Nat×Nat:=(142478090,1865750)
private def rt138:Nat×Nat:=(179934074,1451369)
private def rt139:Nat×Nat:=(65796591,4194739)
private def rt140:Nat×Nat:=(61144180,4525769)
private def rt141:Nat×Nat:=(29668532,9470750)
private def rt142:Nat×Nat:=(60187886,4601395)
private def rt143:Nat×Nat:=(220923774,1159224)
private def rt144:Nat×Nat:=(149969309,1763915)
private def rt145:Nat×Nat:=(167211117,1566962)
private def rt146:Nat×Nat:=(140131731,1901094)
private def rt147:Nat×Nat:=(70951214,3882164)
private def rt148:Nat×Nat:=(114714940,2345813)
private def rt149:Nat×Nat:=(61608599,4489041)
private def rt150:Nat×Nat:=(54239657,5120360)
private def rt151:Nat×Nat:=(122458368,2194966)
private def rt152:Nat×Nat:=(112522882,2398094)
private def rt153:Nat×Nat:=(140655951,1893197)
private def rt154:Nat×Nat:=(166628882,1573612)
private def rt155:Nat×Nat:=(84352499,3245285)
private def rt156:Nat×Nat:=(75979429,3616314)
private def rt157:Nat×Nat:=(148498744,1780714)
private def rt158:Nat×Nat:=(72689321,3787256)
private def rt159:Nat×Nat:=(63344993,4365454)
private def rt160:Nat×Nat:=(227060310,1124560)
private def rt161:Nat×Nat:=(57994466,4778348)
private def rt162:Nat×Nat:=(132793110,2011638)
private def rt163:Nat×Nat:=(140207148,1899958)
private def rt164:Nat×Nat:=(188617318,1379430)
private def rt165:Nat×Nat:=(90102043,3030003)
private def rt166:Nat×Nat:=(134180553,1990738)
private def rt167:Nat×Nat:=(78428987,3500084)
private def rt168:Nat×Nat:=(98964798,2747048)
private def rt169:Nat×Nat:=(156386504,1690612)
private def rt170:Nat×Nat:=(89140738,3063308)
private def rt171:Nat×Nat:=(79766743,3436608)
private def rt172:Nat×Nat:=(71159659,3870782)
private def rt173:Nat×Nat:=(167529301,1563327)
private def rt174:Nat×Nat:=(95492163,2847744)
private def rt175:Nat×Nat:=(150424042,1758721)
private def rt176:Nat×Nat:=(86302459,3165733)
private def rt177:Nat×Nat:=(210838010,1216196)
private def rt178:Nat×Nat:=(120178247,2238757)
private def rt179:Nat×Nat:=(152688994,1732848)
private def rt180:Nat×Nat:=(140773910,1891420)
private def rt181:Nat×Nat:=(102768534,2636752)
private def rt182:Nat×Nat:=(54746066,5070776)
private def rt183:Nat×Nat:=(124202124,2161476)
private def rt184:Nat×Nat:=(70145676,3926150)
private def rt185:Nat×Nat:=(65169701,4236956)
private def rt186:Nat×Nat:=(55339904,5012633)
private def rt187:Nat×Nat:=(91647011,2976476)
private def rt188:Nat×Nat:=(131056588,2037796)
private def rt189:Nat×Nat:=(65150004,4238343)
private def rt190:Nat×Nat:=(34940414,8021327)
private def rt191:Nat×Nat:=(62887311,4397685)
private def rt192:Nat×Nat:=(100932888,2689980)
private def rt193:Nat×Nat:=(110034142,2457452)
private def rt194:Nat×Nat:=(108509746,2493809)
private def rt195:Nat×Nat:=(124872085,2148609)
private def rt196:Nat×Nat:=(102103743,2656029)
private def rt197:Nat×Nat:=(92797527,2936616)
private def rt198:Nat×Nat:=(59293802,4672101)
private def rt199:Nat×Nat:=(69635672,3955711)
private def rt200:Nat×Nat:=(74761624,3674098)
private def rt201:Nat×Nat:=(108605080,2491535)
private def rt202:Nat×Nat:=(107233710,2524243)
private def rt203:Nat×Nat:=(189931564,1368542)
private def rt204:Nat×Nat:=(181103710,1441679)
private def rt205:Nat×Nat:=(190712883,1362069)
private def rt206:Nat×Nat:=(180036781,1450518)
private def rt207:Nat×Nat:=(54327263,5111782)
private def rt208:Nat×Nat:=(48487717,5743025)
private def rt209:Nat×Nat:=(70248016,3920562)
private def rt210:Nat×Nat:=(58912470,4702258)
private def rt211:Nat×Nat:=(49734458,5594976)
private def rt212:Nat×Nat:=(70994105,3879822)
private def rt213:Nat×Nat:=(111847542,2414201)
private def rt214:Nat×Nat:=(63476833,4356170)
private def rt215:Nat×Nat:=(203944039,1255138)
private def rt216:Nat×Nat:=(70416887,3911341)
private def rt217:Nat×Nat:=(96546254,2817179)
private def rt218:Nat×Nat:=(87507096,3119907)
private def rt219:Nat×Nat:=(146231440,1809212)
private def rt220:Nat×Nat:=(164106277,1602428)
private def rt221:Nat×Nat:=(130074399,2052591)
private def rt222:Nat×Nat:=(137315366,1943518)
private def rt223:Nat×Nat:=(148223003,1783864)
private def rt224:Nat×Nat:=(144754505,1831459)
private def rt225:Nat×Nat:=(153839137,1719710)
private def rt226:Nat×Nat:=(137376956,1942590)
private def rt227:Nat×Nat:=(115697856,2324807)
private def rt228:Nat×Nat:=(219079157,1169644)
private def rt229:Nat×Nat:=(122885658,2186759)
private def rt230:Nat×Nat:=(111685280,2418071)
private def rt231:Nat×Nat:=(70606201,3901004)
private def rt232:Nat×Nat:=(127141142,2105030)
private def rt233:Nat×Nat:=(98897041,2749013)
private def rt234:Nat×Nat:=(58814972,4709968)
private def rt235:Nat×Nat:=(143395522,1851930)
private def rt236:Nat×Nat:=(152231647,1738073)
private def rt237:Nat×Nat:=(149650802,1767554)
private def rt238:Nat×Nat:=(190003783,1367943)
private def rt239:Nat×Nat:=(129414426,2062532)
private def rt240:Nat×Nat:=(158202276,1669870)
private def rt241:Nat×Nat:=(149766638,1766231)
private def rt242:Nat×Nat:=(34607117,8100443)
private def rt243:Nat×Nat:=(70206682,3922819)
private def rt244:Nat×Nat:=(116414563,2311042)
private def rt245:Nat×Nat:=(83939009,3262154)
private def rt246:Nat×Nat:=(143831323,1845366)
private def rt247:Nat×Nat:=(55871302,4965709)
private def rt248:Nat×Nat:=(134761623,1981986)
private def rt249:Nat×Nat:=(204671689,1251028)
private def rt250:Nat×Nat:=(107143132,2526403)
private def rt251:Nat×Nat:=(152263416,1737710)
private def rt252:Nat×Nat:=(181850646,1435491)
private def rt253:Nat×Nat:=(165749033,1583663)
private def rt254:Nat×Nat:=(194746028,1328655)
private def rt255:Nat×Nat:=(176995958,1475711)
private def rt256:Nat×Nat:=(136066515,1962330)
private def rt257:Nat×Nat:=(190539295,1363507)
private def rt258:Nat×Nat:=(149122461,1773589)
private def rt259:Nat×Nat:=(152791366,1731679)
private def rt260:Nat×Nat:=(65560194,4209457)
private def rt261:Nat×Nat:=(189844333,1369264)
private def rt262:Nat×Nat:=(154093977,1716799)
private def rt263:Nat×Nat:=(148447158,1781303)
private def rt264:Nat×Nat:=(149711969,1766855)
private def rt265:Nat×Nat:=(205157755,1248282)
private def rt266:Nat×Nat:=(70665038,3897791)
private def rt267:Nat×Nat:=(200579982,1280321)
private def rt268:Nat×Nat:=(151153828,1750385)
private def rt269:Nat×Nat:=(184935653,1409932)
private def rt270:Nat×Nat:=(284305601,872970)
private def rt271:Nat×Nat:=(196847484,1311244)
private def rt272:Nat×Nat:=(222770472,1148793)
private def rt273:Nat×Nat:=(204537610,1251786)
private def rt274:Nat×Nat:=(151407091,1747492)
private def rt275:Nat×Nat:=(152894615,1730500)
private def rt276:Nat×Nat:=(149060826,1774293)
private def rt277:Nat×Nat:=(127239615,2103138)
private def rt278:Nat×Nat:=(160674098,1641634)
private def rt279:Nat×Nat:=(203888051,1255455)
private def rt280:Nat×Nat:=(57979320,4779684)
private def rt281:Nat×Nat:=(78537462,3494937)
private def rt282:Nat×Nat:=(71911914,3829706)
private def rt283:Nat×Nat:=(193397776,1339825)
private def rt284:Nat×Nat:=(90530561,3015157)
private def rt285:Nat×Nat:=(75421997,3642764)
private def rt286:Nat×Nat:=(136504876,1955726)
private def rt287:Nat×Nat:=(148049224,1785849)
private def rt288:Nat×Nat:=(113087395,2384631)
private def rt289:Nat×Nat:=(134937408,1979338)
private def rt290:Nat×Nat:=(146976865,1798098)
private def rt291:Nat×Nat:=(101465959,2674522)
private def rt292:Nat×Nat:=(135356291,1973028)
private def rt293:Nat×Nat:=(111591065,2420319)
private def rt294:Nat×Nat:=(143212668,1854685)
private def rt295:Nat×Nat:=(61017794,4535763)
private def rt296:Nat×Nat:=(57485955,4823222)
private def rt297:Nat×Nat:=(65139274,4239099)
private def rt298:Nat×Nat:=(77521668,3543135)
private def rt299:Nat×Nat:=(54330910,5111425)
private def rt300:Nat×Nat:=(71789806,3836373)
private def rt301:Nat×Nat:=(91018325,2998258)
private def rt302:Nat×Nat:=(67153623,4110248)
private def rt303:Nat×Nat:=(54241948,5120135)
private def rt304:Nat×Nat:=(97081084,2801670)
private def rt305:Nat×Nat:=(102966235,2631019)
private def rt306:Nat×Nat:=(112096879,2408255)
private def rt307:Nat×Nat:=(179876183,1451849)
private def rt308:Nat×Nat:=(134194705,1990525)
private def rt309:Nat×Nat:=(114307388,2355533)
private def rt310:Nat×Nat:=(137861107,1935297)
private def rt311:Nat×Nat:=(81051805,3379942)
private def rt312:Nat×Nat:=(71964818,3826817)
private def rt313:Nat×Nat:=(224950924,1136476)
private def rt314:Nat×Nat:=(106086753,2551598)
private def rt315:Nat×Nat:=(202458081,1264761)
private def rt316:Nat×Nat:=(91413323,2984573)
private def rt317:Nat×Nat:=(162064438,1625752)
private def rt318:Nat×Nat:=(152188346,1738567)
private def rt319:Nat×Nat:=(93761768,2903209)
private def rt320:Nat×Nat:=(127778745,2092784)
private def rt321:Nat×Nat:=(79299622,3458772)
private def rt322:Nat×Nat:=(72272104,3810038)
private def rt323:Nat×Nat:=(203000372,1260469)
private def rt324:Nat×Nat:=(98530544,2759640)
private def rt325:Nat×Nat:=(47184202,5905602)
private def rt326:Nat×Nat:=(85239421,3209102)
private def rt327:Nat×Nat:=(148318931,1782768)
private def rt328:Nat×Nat:=(75926680,3618817)
private def rt329:Nat×Nat:=(75032853,3661229)
private def rt330:Nat×Nat:=(86837176,3143919)
private def rt331:Nat×Nat:=(129740179,2057625)
private def rt332:Nat×Nat:=(82475093,3321877)
private def rt333:Nat×Nat:=(73677394,3733302)
private def rt334:Nat×Nat:=(105063317,2576007)
private def rt335:Nat×Nat:=(138213690,1929986)
private def rt336:Nat×Nat:=(49272071,5649884)
private def rt337:Nat×Nat:=(134719667,1982618)
private def rt338:Nat×Nat:=(67671382,4078011)
private def rt339:Nat×Nat:=(122145302,2200978)
private def rt340:Nat×Nat:=(58336180,4748193)
private def rt341:Nat×Nat:=(50189564,5541522)
private def rt342:Nat×Nat:=(85632653,3193059)
private def rt343:Nat×Nat:=(79891103,3430707)
private def rt344:Nat×Nat:=(125680223,2133088)
private def rt345:Nat×Nat:=(60211853,4599499)
private def rt346:Nat×Nat:=(103004410,2629912)
private def rt347:Nat×Nat:=(49693166,5599879)
private def rt348:Nat×Nat:=(101854159,2663266)
private def rt349:Nat×Nat:=(48998663,5682351)
private def rt350:Nat×Nat:=(97001196,2803987)
private def rt351:Nat×Nat:=(129348004,2063533)
private def rt352:Nat×Nat:=(118843818,2264386)
private def rt353:Nat×Nat:=(142375963,1867288)
private def rt354:Nat×Nat:=(70632586,3899563)
private def rt355:Nat×Nat:=(55014930,5044451)
private def rt356:Nat×Nat:=(149638879,1767690)
private def rt357:Nat×Nat:=(71343859,3860724)
private def rt358:Nat×Nat:=(131862007,2025663)
private def rt359:Nat×Nat:=(63163352,4378246)
private def rt360:Nat×Nat:=(58469911,4737257)
private def rt361:Nat×Nat:=(79978973,3426537)
private def rt362:Nat×Nat:=(138236811,1929638)
private def rt363:Nat×Nat:=(72021101,3823743)
private def rt364:Nat×Nat:=(213345076,1202034)
private def rt365:Nat×Nat:=(100659985,2697893)
private def rt366:Nat×Nat:=(71692346,3841695)
private def rt367:Nat×Nat:=(71493224,3852568)
private def rt368:Nat×Nat:=(135980872,1963620)
private def rt369:Nat×Nat:=(132413262,2017360)
private def rt370:Nat×Nat:=(122913369,2186227)
private def rt371:Nat×Nat:=(112821602,2390970)
private def rt372:Nat×Nat:=(247885412,1006924)
private def rt373:Nat×Nat:=(157833736,1674080)
private def rt374:Nat×Nat:=(95871686,2836739)
private def rt375:Nat×Nat:=(138834450,1920635)
private def rt376:Nat×Nat:=(91388372,2985437)
private def rt377:Nat×Nat:=(82555483,3318597)
private def rt378:Nat×Nat:=(158019479,1671958)
private def rt379:Nat×Nat:=(95868696,2836826)
private def rt380:Nat×Nat:=(138975233,1918514)
private def rt381:Nat×Nat:=(91388318,2985439)
private def rt382:Nat×Nat:=(147671584,1790162)
private def rt383:Nat×Nat:=(82491715,3321198)
private def rt384:Nat×Nat:=(146214333,1809469)
private def rt385:Nat×Nat:=(93723467,2904536)
private def rt386:Nat×Nat:=(129530021,2060791)
private def rt387:Nat×Nat:=(90695355,3009447)
private def rt388:Nat×Nat:=(151314303,1748552)
private def rt389:Nat×Nat:=(81486998,3362187)
private def rt390:Nat×Nat:=(146355174,1807348)
private def rt391:Nat×Nat:=(93721289,2904612)
private def rt392:Nat×Nat:=(90695507,3009442)
private def rt393:Nat×Nat:=(151712470,1744003)
private def rt394:Nat×Nat:=(81451487,3363636)
private def rt395:Nat×Nat:=(137509785,1940589)
private def rt396:Nat×Nat:=(88451497,3087187)
private def rt397:Nat×Nat:=(120257889,2237228)
private def rt398:Nat×Nat:=(88809115,3074797)
private def rt399:Nat×Nat:=(145133465,1825751)
private def rt400:Nat×Nat:=(80433055,3405185)
private def rt401:Nat×Nat:=(135826921,1965939)
private def rt402:Nat×Nat:=(90193001,3026852)
private def rt403:Nat×Nat:=(129299916,2064257)
private def rt404:Nat×Nat:=(90695443,3009444)
private def rt405:Nat×Nat:=(149289521,1771681)
private def rt406:Nat×Nat:=(81667731,3354814)
private def rt407:Nat×Nat:=(137172442,1945671)
private def rt408:Nat×Nat:=(88451538,3087186)
private def rt409:Nat×Nat:=(119883433,2244419)
private def rt410:Nat×Nat:=(88809258,3074792)
private def rt411:Nat×Nat:=(144788352,1830949)
private def rt412:Nat×Nat:=(80463890,3403927)
private def rt413:Nat×Nat:=(154462847,1712586)
private def rt414:Nat×Nat:=(139455813,1911275)
private def rt415:Nat×Nat:=(91388133,2985445)
private def rt416:Nat×Nat:=(217432896,1178943)
private def rt417:Nat×Nat:=(100467848,2703464)
private def rt418:Nat×Nat:=(147494130,1792189)
private def rt419:Nat×Nat:=(82507280,3320563)
private def rt420:Nat×Nat:=(178788703,1460859)
private def rt421:Nat×Nat:=(65099147,4241925)
private def rt422:Nat×Nat:=(207978396,1232349)
private def rt423:Nat×Nat:=(147067988,1797057)
private def rt424:Nat×Nat:=(83367738,3285460)
private def rt425:Nat×Nat:=(142081488,1871724)
private def rt426:Nat×Nat:=(74154890,3707229)
private def rt427:Nat×Nat:=(77233882,3556791)
private def rt428:Nat×Nat:=(65680727,4201953)
private def rt429:Nat×Nat:=(65483397,4214866)
private def rt430:Nat×Nat:=(60352247,4588397)
private def rt431:Nat×Nat:=(71481300,3853219)
private def rt432:Nat×Nat:=(81914418,3344750)
private def rt433:Nat×Nat:=(73734021,3730210)
private def rt434:Nat×Nat:=(101358432,2677640)
private def rt435:Nat×Nat:=(58333651,4748416)
private def rt436:Nat×Nat:=(54667260,5078492)
private def rt437:Nat×Nat:=(75932481,3618542)
private def rt438:Nat×Nat:=(67661860,4078604)
private def rt439:Nat×Nat:=(93470908,2913286)
private def rt440:Nat×Nat:=(68444817,4029856)
private def rt441:Nat×Nat:=(58218746,4758556)
private def rt442:Nat×Nat:=(58021416,4775970)
private def rt443:Nat×Nat:=(53518965,5190924)
private def rt444:Nat×Nat:=(64019320,4317967)
private def rt445:Nat×Nat:=(68671015,4015772)
private def rt446:Nat×Nat:=(93631654,2907717)
private def rt447:Nat×Nat:=(64371600,4293160)
private def rt448:Nat×Nat:=(44387632,6285677)
private def rt449:Nat×Nat:=(62728813,4408846)
private def rt450:Nat×Nat:=(53386198,5203923)
private def rt451:Nat×Nat:=(49067650,5674159)
private def rt452:Nat×Nat:=(70175306,3924532)
private def rt453:Nat×Nat:=(63432234,4359311)
private def rt454:Nat×Nat:=(82112652,3336663)
private def rt455:Nat×Nat:=(65356446,4223806)
private def rt456:Nat×Nat:=(83489708,3280484)
private def rt457:Nat×Nat:=(74076899,3711487)
private def rt458:Nat×Nat:=(77769159,3531392)
private def rt459:Nat×Nat:=(246075415,1017149)
private def rt460:Nat×Nat:=(78835027,3480817)
private def rt461:Nat×Nat:=(76301667,3601024)
private def rt462:Nat×Nat:=(79015466,3472255)
private def rt463:Nat×Nat:=(72099157,3819481)
private def rt464:Nat×Nat:=(75773640,3626079)
private def rt465:Nat×Nat:=(94091967,2891769)
private def rt466:Nat×Nat:=(86007875,3177751)
private def rt467:Nat×Nat:=(82219115,3332320)
private def rt468:Nat×Nat:=(70129119,3927054)
private def rt469:Nat×Nat:=(80220759,3415065)
private def rt470:Nat×Nat:=(66614738,4143800)
private def rt471:Nat×Nat:=(79472267,3450580)
private def rt472:Nat×Nat:=(64586394,4278033)
private def rt473:Nat×Nat:=(106076556,2551841)
private def rt474:Nat×Nat:=(75320734,3647569)
private def rt475:Nat×Nat:=(85363112,3204055)
private def rt476:Nat×Nat:=(74382418,3694805)
private def rt477:Nat×Nat:=(70423576,3910976)
private def rt478:Nat×Nat:=(67620754,4081163)
private def rt479:Nat×Nat:=(83340166,3286585)
private def rt480:Nat×Nat:=(78416941,3500655)
private def rt481:Nat×Nat:=(80296543,3411469)
private def rt482:Nat×Nat:=(74273576,3700748)
private def rt483:Nat×Nat:=(133828425,1996043)
private def rt484:Nat×Nat:=(126529398,2116779)
private def rt485:Nat×Nat:=(135614030,1969145)
private def rt486:Nat×Nat:=(67221813,4106002)
private def rt487:Nat×Nat:=(36066071,7767003)
private def rt488:Nat×Nat:=(161584632,1631233)
private def rt489:Nat×Nat:=(54304943,5113967)
private def rt490:Nat×Nat:=(152600874,1733855)
private def rt491:Nat×Nat:=(142745337,1861724)
private def rt492:Nat×Nat:=(129467610,2061731)
private def rt493:Nat×Nat:=(87513754,3119676)
private def rt494:Nat×Nat:=(105065570,2575954)
private def rt495:Nat×Nat:=(82594801,3316993)
private def rt496:Nat×Nat:=(95348332,2851915)
private def rt497:Nat×Nat:=(154775779,1709011)
private def rt498:Nat×Nat:=(204787756,1250373)
private def rt499:Nat×Nat:=(59009387,4694593)
private def rt500:Nat×Nat:=(58819852,4709582)
private def rt501:Nat×Nat:=(106973387,2530452)
private def rt502:Nat×Nat:=(151340970,1748247)
private def rt503:Nat×Nat:=(97223329,2797546)
private def rt504:Nat×Nat:=(61365612,4508257)
private def rt505:Nat×Nat:=(96916005,2806457)
private def rt506:Nat×Nat:=(136505384,1955719)
private def rt507:Nat×Nat:=(138559020,1924784)
private def rt508:Nat×Nat:=(129699245,2058242)
private def rt509:Nat×Nat:=(106343343,2545478)
private def rt510:Nat×Nat:=(104715028,2584314)
private def rt511:Nat×Nat:=(94980934,2862568)
private def rt512:Nat×Nat:=(119320401,2255233)
private def rt513:Nat×Nat:=(147173612,1795851)
private def rt514:Nat×Nat:=(134403744,1987376)
private def rt515:Nat×Nat:=(187399417,1389520)
private def rt516:Nat×Nat:=(121625972,2210953)
private def rt517:Nat×Nat:=(67986492,4058392)
private def rt518:Nat×Nat:=(155627927,1699277)
private def rt519:Nat×Nat:=(138841614,1920527)
private def rt520:Nat×Nat:=(116509617,2309216)
private def rt521:Nat×Nat:=(132399701,2017564)
private def rt522:Nat×Nat:=(120332168,2235801)
private def rt523:Nat×Nat:=(57039552,4862615)
private def rt524:Nat×Nat:=(32873797,8533588)
private def rt525:Nat×Nat:=(49498313,5623018)
private def rt526:Nat×Nat:=(143730620,1846882)
private def rt527:Nat×Nat:=(152607571,1733778)
private def rt528:Nat×Nat:=(142045404,1872267)
private def rt529:Nat×Nat:=(192865892,1344231)
private def rt530:Nat×Nat:=(139573197,1909507)
private def rt531:Nat×Nat:=(132370280,2018007)
private def rt532:Nat×Nat:=(123621997,2172617)
private def rt533:Nat×Nat:=(160023390,1649067)
private def rt534:Nat×Nat:=(162287313,1623206)
private def rt535:Nat×Nat:=(129975139,2054086)
private def rt536:Nat×Nat:=(160023489,1649066)
private def rt537:Nat×Nat:=(165060486,1591528)
private def rt538:Nat×Nat:=(163740526,1606606)
private def rt539:Nat×Nat:=(165060585,1591527)
private def rt540:Nat×Nat:=(162523016,1620514)
private def rt541:Nat×Nat:=(163005968,1614997)
private def rt542:Nat×Nat:=(147042930,1797344)
private def rt543:Nat×Nat:=(162523115,1620513)
private def rt544:Nat×Nat:=(162559783,1620094)
private def rt545:Nat×Nat:=(162295739,1623110)
private def rt546:Nat×Nat:=(130175254,2051072)
private def rt547:Nat×Nat:=(162559882,1620093)
private def rt548:Nat×Nat:=(231454153,1099741)
private def rt549:Nat×Nat:=(173447515,1505109)
private def rt550:Nat×Nat:=(166168440,1578872)
private def rt551:Nat×Nat:=(173447614,1505109)
private def rt552:Nat×Nat:=(122489266,2194372)
private def rt553:Nat×Nat:=(159395655,1656238)
private def rt554:Nat×Nat:=(162080117,1625573)
private def rt555:Nat×Nat:=(113885319,2365600)
private def rt556:Nat×Nat:=(159395754,1656237)
private def rt557:Nat×Nat:=(164375228,1599356)
private def rt558:Nat×Nat:=(163542154,1608872)
private def rt559:Nat×Nat:=(164375327,1599355)
private def rt560:Nat×Nat:=(161841973,1628294)
private def rt561:Nat×Nat:=(162808817,1617249)
private def rt562:Nat×Nat:=(161842072,1628292)
private def rt563:Nat×Nat:=(161301543,1634467)
private def rt564:Nat×Nat:=(162147892,1624799)
private def rt565:Nat×Nat:=(127263188,2102686)
private def rt566:Nat×Nat:=(161301642,1634466)
private def rt567:Nat×Nat:=(205385420,1246996)
private def rt568:Nat×Nat:=(139870645,1905027)
private def rt569:Nat×Nat:=(95721532,2841093)
private def rt570:Nat×Nat:=(139870744,1905025)
private def rt571:Nat×Nat:=(150799159,1754436)
private def rt572:Nat×Nat:=(150217061,1761085)
private def rt573:Nat×Nat:=(150799258,1754435)
private def rt574:Nat×Nat:=(146184231,1809923)
private def rt575:Nat×Nat:=(146184330,1809921)
private def rt576:Nat×Nat:=(143592610,1848961)
private def rt577:Nat×Nat:=(143592709,1848960)
private def rt578:Nat×Nat:=(244871614,1023949)
private def rt579:Nat×Nat:=(66340345,4160884)
private def rt580:Nat×Nat:=(43165403,6468074)
private def rt581:Nat×Nat:=(164657590,1596131)
private def rt582:Nat×Nat:=(179731568,1453047)
private def rt583:Nat×Nat:=(149115076,1773673)
private def rt584:Nat×Nat:=(150249559,1760714)
private def rt585:Nat×Nat:=(102766700,2636805)
private def rt586:Nat×Nat:=(137800872,1936204)
private def rt587:Nat×Nat:=(84897785,3223039)
private def rt588:Nat×Nat:=(165783629,1583268)
private def rt589:Nat×Nat:=(89248416,3059577)
private def rt590:Nat×Nat:=(228744424,1115047)
private def rt591:Nat×Nat:=(40392085,6919895)
private def rt592:Nat×Nat:=(81942517,3343604)
private def rt593:Nat×Nat:=(142756157,1861561)
private def rt594:Nat×Nat:=(132229806,2020123)
private def rt595:Nat×Nat:=(133932753,1994471)
private def rt596:Nat×Nat:=(232712413,1092633)
private def rt597:Nat×Nat:=(100323389,2707653)
private def rt598:Nat×Nat:=(216674117,1183229)
private def rt599:Nat×Nat:=(140671972,1892956)
private def rt600:Nat×Nat:=(137700959,1937709)
private def rt601:Nat×Nat:=(205752987,1244920)
private def rt602:Nat×Nat:=(156385626,1690622)
private def rt603:Nat×Nat:=(180563704,1446153)
private def rt604:Nat×Nat:=(144759043,1831391)
private def rt605:Nat×Nat:=(148376495,1782110)
private def rt606:Nat×Nat:=(126769122,2112174)
private def rt607:Nat×Nat:=(130845104,2040981)
private def rt608:Nat×Nat:=(115834781,2322177)
private def rt609:Nat×Nat:=(145714716,1816995)
private def rt610:Nat×Nat:=(215058270,1192357)
private def rt611:Nat×Nat:=(153035999,1728885)
private def rt612:Nat×Nat:=(169715551,1538353)
private def rt613:Nat×Nat:=(156507523,1689229)
private def rt614:Nat×Nat:=(207785281,1233440)
private def rt615:Nat×Nat:=(173806881,1502132)
private def rt616:Nat×Nat:=(131258452,2034755)
private def rt617:Nat×Nat:=(141802758,1875923)
private def rt618:Nat×Nat:=(141496618,1880534)
private def rt619:Nat×Nat:=(174130261,1499453)
private def rt620:Nat×Nat:=(105467588,2566365)
private def rt621:Nat×Nat:=(99443517,2733167)
private def rt622:Nat×Nat:=(138415044,1926953)
private def rt623:Nat×Nat:=(149356035,1770921)
private def rt624:Nat×Nat:=(95476247,2848206)
private def rt625:Nat×Nat:=(135618886,1969072)
private def rt626:Nat×Nat:=(147443087,1792773)
private def rt627:Nat×Nat:=(135574104,1969747)
private def rt628:Nat×Nat:=(147412450,1793123)
private def rt629:Nat×Nat:=(136054779,1962506)
private def rt630:Nat×Nat:=(147741297,1789366)
private def rt631:Nat×Nat:=(114692564,2346347)
private def rt632:Nat×Nat:=(70660980,3898012)
private def rt633:Nat×Nat:=(70913064,3884247)
private def rt634:Nat×Nat:=(30750830,9132841)
private def rt635:Nat×Nat:=(90985704,2999388)
private def rt636:Nat×Nat:=(62383521,4433162)
private def rt637:Nat×Nat:=(115172298,2334905)
private def rt638:Nat×Nat:=(134947261,1979189)
private def rt639:Nat×Nat:=(146983606,1798021)
private def rt640:Nat×Nat:=(101801359,2664797)
private def rt641:Nat×Nat:=(203376319,1258345)
private def rt642:Nat×Nat:=(134937656,1979334)
private def rt643:Nat×Nat:=(146977034,1798096)
private def rt644:Nat×Nat:=(101474378,2674278)
private def rt645:Nat×Nat:=(71146155,3871520)
private def rt646:Nat×Nat:=(196477759,1314308)
private def rt647:Nat×Nat:=(145192908,1824856)
private def rt648:Nat×Nat:=(153461302,1724026)
private def rt649:Nat×Nat:=(144184136,1840051)
private def rt650:Nat×Nat:=(152771166,1731910)
private def rt651:Nat×Nat:=(67528677,4086896)
private def rt652:Nat×Nat:=(143388472,1852036)
private def rt653:Nat×Nat:=(152226825,1738128)
private def rt654:Nat×Nat:=(115558764,2327478)
private def rt655:Nat×Nat:=(143807336,1845727)
private def rt656:Nat×Nat:=(61672475,4483990)
private def rt657:Nat×Nat:=(106955262,2530884)
private def rt658:Nat×Nat:=(182626779,1429061)
private def rt659:Nat×Nat:=(211167768,1214333)
private def rt660:Nat×Nat:=(288539812,858088)
private def rt661:Nat×Nat:=(167250024,1566517)
private def rt662:Nat×Nat:=(164374363,1599366)
private def rt663:Nat×Nat:=(167250123,1566516)
private def rt664:Nat×Nat:=(163623958,1607938)
private def rt665:Nat×Nat:=(164657912,1596127)
private def rt666:Nat×Nat:=(150608995,1756608)
private def rt667:Nat×Nat:=(156503035,1689280)
private def rt668:Nat×Nat:=(115818486,2322490)
private def rt669:Nat×Nat:=(150609094,1756607)
private def rt670:Nat×Nat:=(156293687,1691672)
private def rt671:Nat×Nat:=(157856900,1673815)
private def rt672:Nat×Nat:=(156293786,1691671)
private def rt673:Nat×Nat:=(153400786,1724718)
private def rt674:Nat×Nat:=(157166638,1681700)
private def rt675:Nat×Nat:=(134957879,1979029)
private def rt676:Nat×Nat:=(153400885,1724716)
private def rt677:Nat×Nat:=(151744321,1743639)
private def rt678:Nat×Nat:=(156771396,1686215)
private def rt679:Nat×Nat:=(123558464,2173838)
private def rt680:Nat×Nat:=(151744420,1743638)
private def rt681:Nat×Nat:=(139242910,1914482)
private def rt682:Nat×Nat:=(149559442,1768597)
private def rt683:Nat×Nat:=(103584113,2613102)
private def rt684:Nat×Nat:=(139243009,1914481)
private def rt685:Nat×Nat:=(145979660,1813004)
private def rt686:Nat×Nat:=(150751912,1754976)
private def rt687:Nat×Nat:=(145979759,1813003)
private def rt688:Nat×Nat:=(142470299,1865867)
private def rt689:Nat×Nat:=(150140966,1761955)
private def rt690:Nat×Nat:=(126237903,2122377)
private def rt691:Nat×Nat:=(142470398,1865866)
private def rt692:Nat×Nat:=(141148798,1885773)
private def rt693:Nat×Nat:=(149627217,1767823)
private def rt694:Nat×Nat:=(106224343,2548316)
private def rt695:Nat×Nat:=(141148897,1885772)
private def rt696:Nat×Nat:=(146210641,1809525)
private def rt697:Nat×Nat:=(150792817,1754508)
private def rt698:Nat×Nat:=(146210740,1809524)
private def rt699:Nat×Nat:=(158858417,1662375)
private def rt700:Nat×Nat:=(153032684,1728922)
private def rt701:Nat×Nat:=(158858516,1662374)
private def rt702:Nat×Nat:=(164662100,1596079)
private def rt703:Nat×Nat:=(51233814,5428660)
private def rt704:Nat×Nat:=(139586725,1909303)
private def rt705:Nat×Nat:=(149654985,1767506)
private def rt706:Nat×Nat:=(139586824,1909302)
private def rt707:Nat×Nat:=(147829599,1788357)
private def rt708:Nat×Nat:=(150616401,1756524)
private def rt709:Nat×Nat:=(147829698,1788356)
private def rt710:Nat×Nat:=(164355092,1599586)
private def rt711:Nat×Nat:=(140351273,1897787)
private def rt712:Nat×Nat:=(140247270,1899353)
private def rt713:Nat×Nat:=(149080617,1774067)
private def rt714:Nat×Nat:=(127464473,2098820)
private def rt715:Nat×Nat:=(60449085,4580738)
private def rt716:Nat×Nat:=(32419276,8655971)
private def rt717:Nat×Nat:=(141562643,1879539)
private def rt718:Nat×Nat:=(141562742,1879538)
private def rt719:Nat×Nat:=(167451674,1564214)
private def rt720:Nat×Nat:=(164432737,1598699)
private def rt721:Nat×Nat:=(167451773,1564213)
private def rt722:Nat×Nat:=(173809336,1502112)
private def rt723:Nat×Nat:=(166273181,1577676)
private def rt724:Nat×Nat:=(173809435,1502111)
private def rt725:Nat×Nat:=(163609738,1608100)
private def rt726:Nat×Nat:=(155793114,1697390)
private def rt727:Nat×Nat:=(150892915,1753365)
private def rt728:Nat×Nat:=(156614688,1688005)
private def rt729:Nat×Nat:=(150893014,1753364)
private def rt730:Nat×Nat:=(156689615,1687149)
private def rt731:Nat×Nat:=(157951370,1672736)
private def rt732:Nat×Nat:=(156689713,1687148)
private def rt733:Nat×Nat:=(153787528,1720300)
private def rt734:Nat×Nat:=(157258917,1680646)
private def rt735:Nat×Nat:=(153787627,1720299)
private def rt736:Nat×Nat:=(153429308,1724392)
private def rt737:Nat×Nat:=(156623114,1687909)
private def rt738:Nat×Nat:=(153429407,1724391)
private def rt739:Nat×Nat:=(158655946,1664688)
private def rt740:Nat×Nat:=(158420548,1667377)
private def rt741:Nat×Nat:=(158656045,1664687)
private def rt742:Nat×Nat:=(155810914,1697187)
private def rt743:Nat×Nat:=(155811013,1697185)
private def rt744:Nat×Nat:=(166298487,1577387)
private def rt745:Nat×Nat:=(160244100,1646546)
private def rt746:Nat×Nat:=(166298586,1577385)
private def rt747:Nat×Nat:=(149824656,1765568)
private def rt748:Nat×Nat:=(150947633,1752740)
private def rt749:Nat×Nat:=(149824754,1765567)
private def rt750:Nat×Nat:=(147026231,1797534)
private def rt751:Nat×Nat:=(150084682,1762598)
private def rt752:Nat×Nat:=(147026330,1797533)
private def rt753:Nat×Nat:=(163517053,1609159)
private def rt754:Nat×Nat:=(152236720,1738015)
private def rt755:Nat×Nat:=(163517152,1609158)
private def rt756:Nat×Nat:=(224254492,1140410)
private def rt757:Nat×Nat:=(150601747,1756691)
private def rt758:Nat×Nat:=(156719103,1686812)
private def rt759:Nat×Nat:=(153170778,1727345)
private def rt760:Nat×Nat:=(158476666,1666736)
private def rt761:Nat×Nat:=(167710779,1561254)
private def rt762:Nat×Nat:=(152340664,1736827)
private def rt763:Nat×Nat:=(157908756,1673223)
private def rt764:Nat×Nat:=(150614063,1756550)
private def rt765:Nat×Nat:=(156727529,1686716)
private def rt766:Nat×Nat:=(199878641,1286132)
private def rt767:Nat×Nat:=(234190179,1084285)
private def rt768:Nat×Nat:=(219006845,1170052)
private def rt769:Nat×Nat:=(241665550,1042059)
private def rt770:Nat×Nat:=(212368968,1207548)

namespace pk1_30_30_16_0_v
private def lg : Ledger := ⟨vx1,vx18,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx31,
vx0,
![0,0,8981358517,0],
vx0,
vx0,
![705164311279,157434967228,0,1575783884],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,197828056990,9888755,2106526735],
![5380198281524,239547378126,105760833895,0],
![37979354455558,168905291698,67201558632,0],
![0,482015602627,0,0],
![26838815956501,162799642594,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx32
  | some i => match i.val with
    | 1 => ![720380386662,55813633367,13372966869,223248178]
    | 3 => ![1385615162099,70235145495,21663180941,151342692]
    | 4 => ![1046758386099,69754696789,17440318443,152661752]
    | 5 => ![1264476174329,93422468376,15554623686,470107566]
    | 7 => vx32
    | 9 => ![1397745779549,93416167677,22761837379,470107658]
    | 10 => vx32
    | 12 => ![2143389474688,111929536930,26517611459,284352966]
    | 13 => ![1264476174329,93416144208,15554623686,470107658]
    | 15 => ![1903080856081,107898291084,23522863839,305323482]
    | 16 => ![2578379185061,130420053114,31938492179,219732046]
    | 17 => ![2030391619439,102837151105,25109421019,338124630]
    | 18 => ![1264476174329,93422468376,15554623729,470107566]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt3,rt0,rt3,rt1,rt2,rt0,rt585,rt4,rt586,rt587,rt1,rt2,rt4,rt3,rt0,rt278,rt226,rt1,rt189,rt190,(160233130,1646671),rt279,rt43,rt42] [rt53,rt53,rt53,rt53,rt53,rt53,rt266,rt266,rt53,rt53,rt266,rt21,rt21,rt21,rt72,rt21,rt21,rt21,rt72,rt21,rt21,(88733158,3077429),rt248,rt43,rt42],
quote90 11901 70234359828 6415253298 250671290 991188 174252802 1498438 [rt0,rt1,rt2,rt0,rt1,rt6,rt0,(160337629,1645478),rt1,rt3,rt3,rt6,rt1,rt9,rt9,rt0,rt1,(185270018,1407162),rt6,(87862918,3107579),(47121521,5913746),rt2,(212478946,1206927),(136741844,1952157),(148211342,1783997)] [rt146,rt146,rt146,rt146,rt146,rt146,(109741320,2464435),(109741320,2464435),rt146,rt146,(109741320,2464435),rt147,rt147,rt147,rt9,rt147,rt147,rt147,rt3,rt147,rt147,(94411387,2880703),(140439851,1896452),(136741844,1952157),(148211342,1783997)],
quote90 11901 69753914440 6433738060 229477817 1110904 172676360 1511498 [rt3,rt0,rt0,rt0,rt3,(216847796,1182248),rt0,(131012197,2038464),rt1,rt2,(107930810,2507617),rt2,rt0,rt0,rt2,rt0,rt2,rt2,rt4,(76293433,3601415),(40916719,6830029),(167408480,1564707),rt1,(135733072,1967352),(147521206,1791880)] [rt148,rt148,rt148,rt148,rt148,rt148,(89836676,3039197),(89836676,3039197),rt148,rt148,(89836676,3039197),rt149,rt149,rt149,rt616,rt149,rt149,rt149,rt616,rt149,rt149,(91519015,2980911),(137547480,1940021),(135733072,1967352),(147521206,1791880)],
quote90 11901 93421645907 5400676578 142702900 1862363 0 0 [rt1,rt1,rt0,rt1,rt0,rt6,rt9,rt64,rt2,rt3,rt65,rt3,(156023472,1694758),rt6,rt0,rt1,rt2,rt617,rt0,rt486,rt487,rt488,rt1,rt55,rt56] [rt10,rt10,rt10,rt10,rt10,rt10,rt40,rt40,rt10,rt10,rt40,rt50,rt50,rt50,rt227,rt50,rt50,rt50,rt227,rt50,rt489,(89251110,3059484),rt127,rt55,rt56],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt2,rt1,rt0,(272888070,913101),rt2,rt2,rt228,rt64,rt0,rt107,rt65,rt3,(156023472,1694758),rt0,rt1,rt0,rt588,rt617,rt2,rt486,rt487,rt488,rt249,rt55,rt56] [rt10,rt10,rt10,rt10,rt10,rt10,rt40,rt40,rt10,rt10,rt40,rt50,rt50,rt50,rt227,rt50,rt50,rt50,rt227,rt50,rt489,rt589,rt127,rt55,rt56],
quote90 11901 93415347954 5373838729 187616868 1387719 0 0 [rt1,rt1,rt0,rt2,rt1,rt0,rt0,(158068254,1671401),rt0,rt2,(98641190,2756432),rt2,(166580321,1574167),rt1,rt0,rt2,rt1,rt3,rt1,rt109,(38506371,7266688),(164514537,1597765),(212140304,1208840),(135341200,1973255),(147253112,1794943)] [rt10,rt10,rt10,rt10,rt10,rt10,(82104420,3336999),(82104420,3336999),(104841408,2581300),(104841408,2581300),(82104420,3336999),rt280,rt280,rt280,(123526196,2174457),rt280,rt280,rt280,(123526196,2174457),rt280,rt280,rt589,(140216023,1899824),(135341200,1973255),(147253112,1794943)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt0,rt0,rt0,rt0,rt420,rt3,rt64,rt1,rt107,rt65,rt2,(156023472,1694758),rt4,rt1,rt2,rt588,rt3,rt2,rt486,rt487,rt488,rt249,rt55,rt56] [rt10,rt10,rt10,rt10,rt10,rt10,rt40,rt40,rt10,rt10,rt40,rt50,rt50,rt50,rt227,rt50,rt50,rt50,rt227,rt50,rt489,rt589,rt127,rt55,rt56],
quote90 11901 111928675770 4183887558 243280765 1032935 0 0 [rt2,rt3,rt0,rt0,rt0,rt6,rt1,rt2,rt1,rt6,rt2,rt9,rt2,rt2,rt9,rt0,rt0,rt3,rt6,(97257395,2796558),(52159850,5328575),(180907356,1443306),rt0,(137560972,1939818),(148771735,1777595)] [rt490,rt490,rt490,rt490,rt490,rt490,(125903986,2128790),(125903986,2128790),rt2,(160770286,1640535),rt9,rt281,rt281,rt281,rt2,rt281,rt281,rt281,rt2,rt281,rt281,(96760006,2810981),(142788471,1861074),(137560972,1939818),(148771735,1777595)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt3,rt1,rt1,rt4,rt590,rt420,rt228,rt64,rt4,rt107,rt65,rt1,rt3,rt0,rt1,rt0,rt588,rt617,rt2,rt486,rt487,rt488,rt1,rt55,rt56] [rt10,rt10,rt10,rt10,rt10,rt10,rt40,rt40,rt10,rt10,rt40,rt50,rt50,rt50,rt227,rt50,rt50,rt50,rt227,rt50,rt489,rt589,rt127,rt55,rt56],
quote90 11901 107897504975 3920743333 215806017 1188133 0 0 [rt0,rt1,rt0,rt0,rt0,rt1,rt6,rt2,rt9,rt3,(134303517,1988886),rt0,rt0,rt6,rt0,rt3,rt3,rt0,rt0,(89052607,3066361),(47759560,5830851),rt2,(212928932,1204385),(136845576,1950594),(148282308,1783186)] [rt491,rt491,rt491,rt491,rt491,rt491,(111788113,2415619),(111788113,2415619),rt3,rt6,(111788113,2415619),rt282,rt282,rt282,(153209889,1726898),rt282,rt282,rt282,(153209889,1726898),rt282,rt282,(94708809,2870459),(140737274,1891972),(136845576,1950594),(148282308,1783186)],
quote90 0 130419261221 0 250671290 991188 0 0 [rt4,rt2,rt19,rt0,rt19,rt1,rt1,(221795024,1154303),rt4,rt1,(181960420,1434581),rt1,rt0,rt4,rt2,rt0,rt3,rt0,rt3,(112109123,2407963),(60124944,4606372),(190470512,1364077),(221649791,1155123),(138855931,1920312),(149657661,1767475)] [rt283,rt283,rt283,rt283,rt283,rt283,(151455542,1746938),(151455542,1746938),rt283,rt283,(151455542,1746938),rt284,rt284,rt284,rt2,rt284,rt284,rt284,(192877318,1344137),rt284,rt284,(100472938,2703317),(146501403,1805145),(138855931,1920312),(149657661,1767475)],
quote90 11901 102836360784 4903112142 230361589 1105912 0 0 [rt3,rt9,rt3,rt2,rt1,rt2,rt2,rt9,rt2,rt2,rt14,rt0,rt2,rt3,rt6,rt3,rt3,rt2,rt6,(93399340,2915766),(50090746,5552667),rt2,rt1,(137224579,1944885),(148541597,1780224)] [rt492,rt492,rt492,rt492,rt492,rt492,(119266420,2256270),(119266420,2256270),rt2,(152294595,1737354),(119266420,2256270),rt285,rt285,rt285,(160688196,1641473),rt285,rt285,rt285,(160688196,1641473),rt285,rt285,(93279189,2919928),(141823957,1875603),(137224579,1944885),(148541597,1780224)],
quote90 11901 93421645907 5615643593 142702900 1862363 0 0 [rt0,rt1,rt1,rt4,rt590,rt0,rt1,rt64,(277297369,897603),rt3,rt65,rt1,rt3,rt1,(215227878,1191399),rt2,rt588,rt3,rt3,rt486,rt487,rt488,rt249,rt55,rt56] [rt10,rt10,rt10,rt10,rt10,rt10,rt40,rt40,rt10,rt10,rt40,rt50,rt50,rt50,rt227,rt50,rt50,rt50,rt227,rt50,rt489,(89251110,3059484),rt127,rt55,rt56],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt3,rt2,rt0,rt2,rt2,rt0,rt2,rt64,rt4,rt107,rt65,rt4,rt2,rt1,rt1,rt1,rt588,rt617,rt2,rt486,rt487,rt488,rt249,rt55,rt56] [rt10,rt10,rt10,rt10,rt10,rt10,rt40,rt40,rt10,rt10,rt40,rt50,rt50,rt50,rt227,rt50,rt50,rt50,rt227,rt50,rt489,rt589,rt127,rt55,rt56]]
private theorem success : checkAll pk1_30_30_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164899724035400,35744783447359720,33758210553160256,46429451122374928,29430865257164604,41575677451606528,42854502435840656,49090671476172928⟩,⟨17164898720994704,30169272864834336,29232761142176412,39229455977765264,26241713215510312,35913116147200280,36603714908450480,43267438531889680⟩,⟨17164898406952144,26462562581051264,23953071018866852,32041144449787328,22316603930866408,30261779754705652,28560168979204016,35295754059864620⟩,⟨16891715192184674,24300314517522244,23953070437686464,30160196559090552,22316603349686020,28414063865655676,28560168398023628,33729338343646880⟩,⟨15925341568291902,23771126494088688,23168473053070472,29056194543986448,21887117197653632,27677999891446176,27530867766741760,32497444581671988⟩,⟨13106707846598468,23296908500415052,21337704155861056,28395557408138944,18363246838183200,27116318343705008,26240482838029748,31446362550700824⟩,⟨6697191683871935,20647054231426940,18985990410150404,26938800062867916,14892878598139258,25744967029769792,22812466276723244,29439699140112128⟩,⟨6697186657126767,17297781506783948,17863199925266994,25029379198757008,14892873571394090,23139448929696080,22812461249978076,27848540302343508⟩,⟨4801203028,10888423960965140,15629996857009030,23483059245732476,8896330339730393,19784749499492504,20151899752973220,26248325004058792⟩,⟨4411342268,9552421220213324,15629996467148270,22519492918605036,8896329949869633,18448746758740692,20151899363112460,25500296976028024⟩,⟨4284461796,9552421093332852,15629996340267798,22519492791724564,8896329822989161,18448746631860220,20151899236231988,25500296849147552⟩,⟨3438668380,8183017837876103,7925398913853377,21531836860232804,8736271899610864,17079343376403468,16661667374795860,24733567674229880⟩,⟨3335987096,8183017735194819,7925398811172093,16108413210379820,8320259013075176,16655708724268502,16245654488260174,24581104199453496⟩]
private theorem credit : claim92 pk1_30_30_16_0 mn introIndices startCap (flat92 51113526187994576) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_30_16_0 lg 51113526187994576 ≤ 87435157822562958 := by decide +kernel
theorem cert : Cert pk1_30_30_16_0 vx1 87435157822562958 := approve _ lg mn tickets _ success 51113526187994576 qs92 credit amount
theorem total : totalFee pk1_30_30_16_0 87435157822562958 ≤ 90871622901493406 := by decide +kernel
end pk1_30_30_16_0_v
namespace pk1_30_30_24_0_v
private def lg : Ledger := ⟨vx1,vx18,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx31,
vx0,
![0,105250608867,10216660011,0],
![0,0,0,1454832458],
vx0,
![286832546512,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![130423756545,564403403561,142381831229,499886270],
![7778373037041,0,0,669535170],
![35869087708264,97042071358,29355148559,0],
![0,479035212883,0,0],
![26838815956500,162799642594,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx5
  | some i => match i.val with
    | 1 => ![720380386609,55813633367,13372966869,223247400]
    | 3 => ![1306015224099,70093520430,23206059859,151731643]
    | 4 => ![1025060114099,70787933057,17782735734,149824864]
    | 5 => vx5
    | 7 => vx5
    | 9 => ![1406093951138,93416174495,22302980669,470108219]
    | 10 => vx5
    | 12 => ![1960710449038,109551952678,27465585104,344616839]
    | 13 => vx5
    | 15 => ![1894230500938,107645297271,23301377641,359446059]
    | 16 => ![2430280841264,125181902322,35405032984,234825294]
    | 17 => ![2044187107228,102709924643,24693082096,397829459]
    | 18 => vx5
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt1,rt1,rt0,(170096628,1534000),rt0,rt585,rt4,rt586,rt587,rt4,(118016014,2280285),rt0,rt2,rt0,rt2,(107259478,2523628),rt3,(68534391,4024278),rt141,rt1,rt279,rt43,rt42] [rt53,rt53,rt53,rt53,rt53,rt53,rt266,rt266,rt53,rt53,rt266,rt73,rt73,rt73,rt493,rt73,rt73,rt73,rt493,rt73,rt142,(114424881,2352731),rt248,rt43,rt42],
quote90 11901 70092703896 6420703400 250083199 994510 173787999 1502289 [rt0,rt0,rt2,rt0,rt0,rt2,rt0,rt0,rt3,rt3,(126226977,2122587),rt3,rt2,rt6,rt6,rt3,rt0,(149421801,1770170),rt2,(95474372,2848260),rt591,rt2,(214077785,1197895),rt286,rt287] [rt79,rt79,rt79,rt79,rt79,rt79,rt494,rt494,rt79,rt79,rt494,rt115,rt115,rt115,(121914286,2205415),rt115,rt115,rt115,rt9,rt115,rt592,(118977265,2261823),rt618,rt286,rt287],
quote90 11901 70787151885 6393985054 170456489 1529890 176066628 1483410 [rt0,rt0,rt2,rt2,rt0,rt0,rt0,(133390094,2002645),rt2,rt2,(106399516,2544139),rt1,(142150958,1870677),rt0,rt1,rt4,rt0,rt3,rt1,(80615949,3397723),(35247517,7948873),(213325209,1202147),(208457760,1229642),(135668476,1968325),(147477014,1792385)] [rt288,rt288,rt288,rt288,rt288,rt288,(88562097,3083355),(88562097,3083355),rt288,rt288,(88562097,3083355),rt421,rt421,rt421,(105410814,2567719),rt421,rt421,rt421,(105410814,2567719),rt421,(71505848,3851879),(117675746,2286820),(137782012,1936488),(135668476,1968325),(147477014,1792385)],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt1,rt0,rt1,rt1,rt2,rt9,rt9,rt64,rt9,rt9,rt65,rt3,rt229,rt3,rt0,rt2,rt619,rt230,rt4,rt231,rt128,rt0,rt1,rt55,rt56] [rt10,rt10,rt10,rt10,rt10,rt10,rt40,rt40,rt10,rt10,rt40,rt31,rt31,rt31,rt80,rt31,rt31,rt31,rt80,rt31,rt129,rt6,rt127,rt55,rt56],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt1,rt0,rt1,rt4,rt2,rt0,rt228,rt64,rt3,rt107,rt65,rt2,rt229,rt1,rt1,rt2,rt3,rt230,rt0,rt231,rt128,rt1,rt249,rt55,rt56] [rt10,rt10,rt10,rt10,rt10,rt10,rt40,rt40,rt10,rt10,rt40,rt31,rt31,rt31,rt80,rt31,rt31,rt31,rt80,rt31,rt129,rt6,rt127,rt55,rt56],
quote90 11901 93415347954 5373838729 188737436 1378435 0 0 [rt0,rt0,rt0,rt2,rt0,rt2,rt0,(154881749,1707800),rt1,(161064593,1637174),(99230338,2739348),rt0,(134103805,1991895),rt2,rt0,rt0,rt1,(121880953,2206056),rt1,(84773482,3228110),(33387354,8401028),(211091835,1214762),(211664805,1211526),(135366052,1972881),(147270115,1794748)] [rt10,rt10,rt10,rt10,rt10,rt10,rt495,rt495,rt620,rt620,rt495,rt191,rt191,rt191,rt621,rt191,rt191,rt191,rt621,rt191,(67732176,4074226),rt6,(139901737,1904558),(135366052,1972881),(147270115,1794748)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt0,rt0,rt1,rt0,rt2,rt0,rt64,(277297369,897603),rt107,rt65,rt3,rt229,rt1,rt0,rt1,rt0,rt230,rt0,rt231,rt128,rt422,rt249,rt55,rt56] [rt10,rt10,rt10,rt10,rt10,rt10,rt40,rt40,rt10,rt10,rt40,rt31,rt31,rt31,rt80,rt31,rt31,rt31,rt80,rt31,rt129,rt6,rt127,rt55,rt56],
quote90 11901 109551150096 4288152627 250671290 991188 0 0 [rt2,rt2,rt0,rt0,rt0,rt6,rt0,rt0,rt2,rt3,(138370531,1927623),rt6,rt6,rt3,rt6,rt0,rt0,(161810149,1628657),rt3,(103238972,2623110),(43542933,6410021),rt0,rt0,(137017139,1948010),(148399680,1781845)] [rt423,rt423,rt2,rt423,rt423,rt423,rt6,rt6,rt3,rt423,rt6,rt424,rt424,rt424,rt3,rt424,rt424,rt424,rt6,rt424,(88334573,3091238),(119648668,2248928),(143437768,1851294),(137017139,1948010),(148399680,1781845)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt4,rt0,rt4,rt1,rt3,rt228,rt64,rt4,rt107,rt65,rt1,rt229,rt1,rt3,rt0,rt0,rt230,rt1,rt231,rt128,rt422,rt1,rt55,rt56] [rt10,rt10,rt10,rt10,rt10,rt10,rt40,rt40,rt10,rt10,rt40,rt31,rt31,rt31,rt80,rt31,rt31,rt31,rt80,rt31,rt129,rt6,rt127,rt55,rt56],
quote90 11901 107644461789 3932829520 213774036 1199611 0 0 [rt2,rt1,rt1,rt0,rt1,rt2,rt9,(161815064,1628601),rt6,rt9,(133678927,1998295),rt2,(172771146,1510713),rt3,rt1,rt9,rt2,rt2,rt2,(91830184,2970130),(42325618,6597209),rt1,rt1,(136819229,1950991),(148264283,1783392)] [rt425,rt425,rt425,rt425,rt425,rt425,(111268233,2428018),(111268233,2428018),rt6,rt425,(111268233,2428018),rt426,rt426,rt426,(128116949,2086288),rt426,rt426,rt426,(128116949,2086288),rt426,(85865033,3183579),(119119837,2259085),(140585571,1894257),(136819229,1950991),(148264283,1783392)],
quote90 0 125181093413 0 250671290 991188 0 0 [rt1,rt1,rt1,rt0,rt4,rt2,rt0,(245868226,1018319),rt1,rt1,rt0,rt4,rt0,rt1,rt2,rt2,rt3,rt2,rt3,(124990884,2146327),(52141234,5330587),(233608366,1087572),(225242061,1134831),rt622,rt623] [rt110,rt110,rt110,rt110,rt110,rt110,rt593,rt593,rt110,rt110,rt593,rt192,rt192,rt192,(159604873,1653848),rt192,rt192,rt192,(159604873,1653848),rt192,(105777753,2558968),(123983724,2165670),(148875746,1776407),rt622,rt623],
quote90 11901 102709085939 4908314215 202924386 1260898 0 0 [rt9,rt9,rt109,rt0,rt0,rt1,rt0,rt2,rt2,rt0,rt6,rt2,rt9,rt0,rt3,rt1,rt6,rt2,rt9,(95643073,2843368),(45071472,6188848),rt1,rt1,(137265648,1944267),rt2] [rt3,rt3,rt3,rt3,rt3,rt3,(118716658,2266828),(118716658,2266828),(153329356,1725533),rt2,(120076773,2240706),rt427,rt427,rt427,(136925489,1949390),rt427,rt427,rt427,(136925489,1949390),rt427,(91435485,2983805),(117750981,2285375),(141538793,1879899),(137265648,1944267),rt2],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt3,rt1,rt2,rt4,rt0,rt0,rt228,rt64,rt4,rt107,rt65,rt4,rt229,rt1,rt1,rt0,rt619,rt230,rt0,rt231,rt128,rt422,rt1,rt55,rt56] [rt10,rt10,rt10,rt10,rt10,rt10,rt40,rt40,rt10,rt10,rt40,rt31,rt31,rt31,rt80,rt31,rt31,rt31,rt80,rt31,rt129,rt6,rt127,rt55,rt56],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt0,rt0,rt1,rt0,rt420,rt2,rt64,rt4,rt107,rt65,rt4,rt229,rt1,rt0,rt0,rt0,rt230,rt2,rt231,rt128,rt422,rt249,rt55,rt56] [rt10,rt10,rt10,rt10,rt10,rt10,rt40,rt40,rt10,rt10,rt40,rt31,rt31,rt31,rt80,rt31,rt31,rt31,rt80,rt31,rt129,rt6,rt127,rt55,rt56]]
private theorem success : checkAll pk1_30_30_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164920430041246,35744804153365572,33758231259166108,46429471828380784,29430885963170456,41575698157612376,42854523141846504,49090692182178784⟩,⟨17164914200506594,30169288344346224,29232776621688308,39229471457277168,26241728695022200,35913131626712172,36603730387962384,43267454011401584⟩,⟨17164913164883226,26462577338982344,23953085776797936,32041159207718412,22316618688797488,30261794512636736,28560183737135104,35295768817795712⟩,⟨16891729940441472,24300329265779044,23953085185943264,30160211307347348,22316618097942816,28414078613912472,28560183146280432,33729353091903688⟩,⟨15925353486419860,23771138412216632,23168484971198420,29056206462114396,21887129115781580,27678011809574124,27530879684869704,32497456499799944⟩,⟨10793288496792136,23296923730613276,22263093218061084,28395572638337164,18363262068381408,27116333573903236,26240498068227960,31446377780899072⟩,⟨9364605557243390,19804292558115716,18985998157138168,26938807809855692,14892886345127042,25744974776757608,22812474023711008,29439706887099924⟩,⟨7220492294300304,17297792285258448,17732386989066592,25029389977231396,14892884349868490,23139459708170504,22812472028452456,27848551080817928⟩,⟨15170092456,10888434329854568,15630007225898442,23483069614621916,8896340708619820,19784759868381932,20151910121862628,26248335372948236⟩,⟨12669813952,9552429478685008,15630004725619938,22519501177076724,8896338208341316,18448755017212376,20151907621584124,25500305234499712⟩,⟨12555924124,9552429364795180,15630004611730110,22519501063186896,8896338094451488,18448754903322548,20151907507694296,25500305120609884⟩,⟨8162968812,8183022562176535,7925403638153809,21531841584533236,8736276623911296,17079348100703900,16661672099096292,24733572398530312⟩,⟨8059937744,8183022459145467,7925403535122741,16108417934330468,8320263737025824,16655713448219150,16245659212210822,24581108923404144⟩]
private theorem credit : claim92 pk1_30_30_24_0 mn introIndices startCap (flat92 51113542778879408) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_30_24_0 lg 51113542778879408 ≤ 86112400905251422 := by decide +kernel
theorem cert : Cert pk1_30_30_24_0 vx1 86112400905251422 := approve _ lg mn tickets _ success 51113542778879408 qs92 credit amount
theorem total : totalFee pk1_30_30_24_0 86112400905251422 ≤ 89548865984181870 := by decide +kernel
end pk1_30_30_24_0_v
namespace pk1_30_30_26_0_v
private def lg : Ledger := ⟨vx1,vx33,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![144364331335,45684389393,0,486881543],
vx0,
![0,0,4775113614,0],
![0,97584386925,0,0],
vx0,
![547674551378,0,6866992908,1223008859],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![130423756545,563893614747,6956291264,1183433279],
![7780657868361,0,135313534871,0],
![7568455469226,85909274160,29467153653,0],
![28298347407719,490677798894,0,0],
![26838815956500,150437009527,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984978306,81563330243,14241182406,515609222]
  | some i => match i.val with
    | 1 => ![720380386608,55813633369,13372966868,223247218]
    | 3 => ![1306015224097,70093556134,23206059638,151731643]
    | 4 => ![1008402037767,69915940320,18045609454,152219069]
    | 5 => ![1070774225986,90738081392,17956416408,444254642]
    | 7 => ![971732525936,85010667488,15637136718,488799242]
    | 9 => ![1232237976936,96021937659,20667468533,403161482]
    | 10 => ![856901864936,81563293294,14241182406,515644262]
    | 12 => ![1537700369936,106944052183,25383237873,318218682]
    | 13 => ![860211695936,81563330243,14241182406,515609222]
    | 15 => ![1576756802626,96892379104,21685698788,396392922]
    | 16 => ![2036530346936,130782389544,34171932688,206788018]
    | 17 => ![1342417958329,90071484109,19934290088,449439102]
    | 18 => ![856901864936,81563293294,14241182406,515644262]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt4,rt3,rt3,(124694479,2152020),(188351593,1381632),(92867766,2934182),rt1,(107922063,2507825),(66489739,4151582),rt0,(118016014,2280285),rt4,rt0,rt0,(169020730,1546290),(107259478,2523628),rt2,(68534391,4024278),rt141,rt1,rt279,rt43,rt42] [rt123,rt123,rt123,rt123,rt123,rt123,rt73,rt73,rt624,rt624,rt73,rt73,rt73,rt73,rt493,rt73,rt73,rt73,rt493,rt73,rt142,(114452698,2352068),rt248,rt43,rt42],
quote90 11901 70092703896 6420703400 202924386 1260898 173787999 1502289 [rt2,rt2,rt0,rt2,rt0,rt3,rt1,(161153134,1636162),rt2,rt9,(107818931,2510285),rt3,(164406592,1598998),rt6,rt2,rt3,rt0,rt2,rt3,(95474372,2848260),rt591,rt0,rt0,rt286,rt287] [rt232,rt232,rt232,rt232,rt232,rt232,(89743554,3042423),(89743554,3042423),(154823091,1708470),(154823091,1708470),(89743554,3042423),rt115,rt115,rt115,rt109,rt115,rt115,rt115,rt6,rt115,rt592,(118835872,2264539),rt618,rt286,rt287],
quote90 11901 69915156494 6427534398 237442172 1065916 173205429 1507115 [rt0,rt0,rt0,rt0,rt3,(169711928,1538395),rt3,(125316673,2140070),rt0,(140914232,1889307),(86815895,3144787),rt2,(140831416,1890554),rt2,rt1,rt0,rt2,(127995377,2088623),rt1,(81336152,3368341),(34942494,8020834),(213009220,1203931),(208730168,1228103),rt625,rt626] [rt193,rt193,rt193,rt193,rt193,rt193,(72261586,3810612),(72261586,3810612),(124663685,2152611),(124663685,2152611),(72261586,3810612),rt428,rt428,rt428,(104432318,2591057),rt428,rt428,rt428,(104432318,2591057),rt428,(70887055,3885668),(117779081,2284835),(137962063,1933776),rt625,rt626],
quote90 11901 90737291083 5507307108 143728077 1846921 0 0 [rt0,rt0,rt3,rt0,rt0,rt2,rt6,(124697276,2151966),rt9,(139191123,1915262),(85754305,3188096),rt2,(139639817,1908504),rt3,rt0,rt2,rt0,(126912387,2109423),rt2,(81091787,3378311),(34667047,8086217),rt0,rt1,rt627,rt628] [rt194,rt194,rt194,rt194,rt194,rt194,(71377966,3858862),(71377966,3858862),(123139289,2181888),(123139289,2181888),(71377966,3858862),rt429,rt429,rt429,(103548699,2614129),rt429,rt429,rt429,(103548699,2614129),rt429,(70328261,3916180),(117717990,2286008),(137900972,1934696),rt627,rt628],
quote90 11901 85009819397 5630321762 130433882 2047176 0 0 [rt2,rt0,rt1,rt4,rt2,(151880654,1742082),rt1,(108591168,2491867),rt0,(127846135,2091490),(78764767,3484151),rt1,(131794305,2026683),rt0,rt1,rt0,(184319176,1415039),(119781951,2246368),rt0,(74737597,3675410),(32853494,8539055),rt1,(206234341,1242201),(135279258,1974188),(147210736,1795427)] [rt496,rt496,rt496,rt496,rt496,rt496,rt260,rt260,(113102630,2384267),(113102630,2384267),rt260,rt430,rt430,rt430,(97730927,2782827),rt430,rt430,rt430,(97730927,2782827),rt430,(66649147,4141657),(116129442,2316518),(136312424,1958625),(135279258,1974188),(147210736,1795427)],
quote90 11901 96021136688 5269609282 165401039 1587638 0 0 [rt3,rt1,rt0,rt0,rt1,rt2,rt3,(143524029,1849994),rt0,(157686377,1675763),(97149052,2799699),rt3,(152430023,1735807),rt0,rt2,rt1,(218307905,1174000),(138536833,1925118),rt1,(88519328,3084837),(37623605,7438587),(216228251,1185748),rt1,rt629,rt630] [rt195,rt195,rt195,rt195,rt195,rt195,(80862433,3387668),(80862433,3387668),(139501628,1910585),(139501628,1910585),(80862433,3387668),rt431,rt431,rt431,(113033166,2385924),rt431,rt431,rt431,(113033166,2385924),rt431,(76326165,3599862),(119183495,2257862),(139757857,1906726),rt629,rt630],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt0,rt2,rt0,rt0,rt1,rt3,rt267,rt233,(219575897,1166838),rt631,rt632,rt2,(122698086,2190362),rt1,rt1,rt2,(174887052,1493183),(111514804,2422137),rt1,rt633,rt634,(207976569,1232360),rt1,rt289,rt290] [rt35,rt35,rt35,rt35,rt35,rt35,rt234,rt234,rt291,rt291,rt234,rt67,rt67,rt67,rt635,rt67,rt67,rt67,rt635,rt67,rt636,rt637,rt292,rt289,rt290],
quote90 11901 106943237595 4402521182 206402726 1241250 0 0 [rt1,rt2,rt0,rt2,rt2,rt3,rt2,(176272426,1481705),rt1,rt14,(118706043,2267032),rt14,rt3,rt6,rt2,rt1,rt0,(160528379,1643299),rt14,(101439244,2675297),(43216928,6460151),rt2,rt0,(136964137,1948808),(148363420,1782260)] [rt497,rt497,rt497,rt497,rt497,rt497,(98805488,2751668),(98805488,2751668),rt0,rt0,(98805488,2751668),rt432,rt432,rt432,rt6,rt432,rt432,rt432,rt9,rt432,(87673214,3114151),(122212803,2199682),(142987836,1858071),(136964137,1948808),(148363420,1782260)],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt1,(249845249,995854),rt3,(238153788,1061896),(209429109,1224155),(134450059,1986679),rt267,rt233,rt1,(115071685,2337305),(70894552,3885258),rt1,(122960263,2185327),rt19,rt1,rt1,rt0,(111753085,2416454),rt0,rt633,(30811435,9114469),(208049333,1231949),rt498,rt638,rt639] [rt35,rt35,rt35,rt35,rt35,rt35,rt499,rt499,rt640,rt640,rt499,rt67,rt67,rt67,(91180119,2992652),rt67,rt67,rt67,(91180119,2992652),rt67,(62506467,4424504),rt6,rt292,rt638,rt639],
quote90 11901 96891537448 4446425085 198951291 1293815 0 0 [rt2,rt1,rt0,rt2,rt0,rt0,rt3,(150595069,1756767),rt3,rt2,(121462316,2214096),rt1,rt0,rt14,rt2,rt9,rt0,(163340214,1611179),rt3,(91308999,2988187),(43932090,6350179),rt0,(212502281,1206795),(137080408,1947057),(148442964,1781351)] [rt594,rt594,rt594,rt594,rt594,rt3,(101099684,2685143),(101099684,2685143),(161346353,1633955),(161346353,1633955),(101099684,2685143),rt433,rt433,rt433,(133270416,2004448),rt433,rt433,rt433,(133270416,2004448),rt433,(89124046,3063886),(119424906,2253226),(140455275,1896220),(137080408,1947057),(148442964,1781351)],
quote90 0 130781584339 0 250671290 991188 0 0 [rt4,rt1,rt4,rt0,rt4,rt0,rt4,rt0,rt1,rt0,(153909278,1718909),rt4,rt2,rt4,rt0,rt1,rt0,rt0,rt1,(125517859,2136206),(52350999,5307915),(233910447,1085866),rt1,(138449148,1926439),(149379367,1770654)] [rt641,rt641,rt641,rt641,rt1,rt1,(128107052,2086479),(128107052,2086479),(221006736,1158755),rt1,(128107052,2086479),rt434,rt434,rt434,(160277785,1646161),rt434,rt434,rt434,(160277785,1646161),rt434,(106203297,2548818),(128824508,2072699),(149007490,1774902),(138449148,1926439),(149379367,1770654)],
quote90 11901 90070685530 5424880379 180190328 1449246 0 0 [rt6,rt1,rt3,rt2,rt2,rt9,rt2,(138432509,1926690),rt0,(170307248,1531594),rt14,rt0,rt2,rt2,rt6,rt0,rt3,(146469173,1805631),rt9,(86510619,3157241),(39641114,7054793),rt0,rt0,(136382784,1957565),(147965696,1786803)] [rt6,rt6,rt6,rt6,rt6,rt6,(87334485,3125887),(87334485,3125887),(150667032,1755945),(150667032,1755945),(87334485,3125887),rt116,rt116,rt116,(119505217,2251683),rt116,rt116,rt116,(119505217,2251683),rt116,(80419040,3405756),(117533103,2289559),(139255680,1914290),(136382784,1957565),(147965696,1786803)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt0,rt3,rt1,rt1,rt1,rt595,rt267,rt233,(219575897,1166838),rt631,rt632,rt4,(122698086,2190362),rt4,(227046357,1124639),rt0,rt0,(111514804,2422137),rt2,rt633,rt634,(207976569,1232360),rt498,rt289,rt290] [rt35,rt35,rt35,rt35,rt35,rt35,rt234,rt234,rt291,rt291,rt234,rt67,rt67,rt67,rt635,rt67,rt67,rt67,rt635,rt67,rt636,rt637,rt292,rt289,rt290],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt1,rt0,rt1,rt0,rt0,(133945738,1994276),rt0,rt233,rt1,(114702080,2346120),(70666842,3897692),rt4,(122704666,2190235),rt4,rt2,rt2,rt2,(111520785,2421995),rt0,rt633,(30752352,9132380),rt422,rt498,rt642,rt643] [rt35,rt35,rt35,rt35,rt35,rt35,rt500,rt500,rt644,rt644,rt500,rt67,rt67,rt67,(90990584,2999219),rt67,rt67,rt67,(90990584,2999219),rt67,(62386607,4432945),rt6,rt292,rt642,rt643]]
private theorem success : checkAll pk1_30_30_26_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163312045059960,28743195768384280,26756622874184816,39427863443399496,22429277578189164,34574089772631084,35852914756865220,42089083797197496⟩,⟨10163301840075752,23167675983915384,22231164261257468,32227859096846316,19240116334591360,28911519266281332,29602118027531540,36265841650970728⟩,⟨10163301579549404,19460965753648524,16951474191464120,25039547622384592,15315007103463668,23260182927302916,21558572151801280,28294157232461876⟩,⟨10163301312206116,17298718003956606,16951473924120832,23158600045524916,15315006836120380,21412467352090036,21558571884457992,26727741830081240⟩,⟨10163300908699836,16789044979611006,16197232119290694,22056768100392128,14947027466620226,20677799120659144,20531441323147444,25496004887376640⟩,⟨6672937676159505,16789044316724162,15442990055079994,21398302047407644,12816598417787654,20179240234561000,19270517277795372,24445596906695952⟩,⟨5490414535552728,15114261861550110,12937257070823074,20081367534075584,11039199087511460,19298131409544572,16370235631821658,22486571397247824⟩,⟨2727853668395222,12803637890427438,11845451881961212,18366111620907976,9885616145389190,17315214304175556,16370232347360360,21018077241367184⟩,⟨624251563294933,9344195625793420,10021931473700504,17253616109264356,6225159753881599,15565512098669702,14101889713011288,19695987007781928⟩,⟨624248672254927,8274260947943783,10021928582660498,16366289950057004,6225156862841593,14419453705201706,14101886821971282,19009591810635096⟩,⟨624248393256175,8274260668945031,10021928303661746,16366289671058252,6225156583842841,14419453426202954,14101886542972530,19009591531636344⟩,⟨7302972046,7177579185693240,5703905020375145,15456781919414804,5920631486306914,13244745134442348,11624529203710012,18306038016104928⟩,⟨6593728056,7177578476449250,5214533277869635,12392105160590828,5638696292142216,12955831760972210,10853222976283794,18170358445113788⟩]
private theorem credit : claim92 pk1_30_30_26_0 mn introIndices startCap (flat92 44111933430905672) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_30_26_0 lg 44111933430905672 ≤ 77714558734850292 := by decide +kernel
theorem cert : Cert pk1_30_30_26_0 vx1 77714558734850292 := approve _ lg mn tickets _ success 44111933430905672 qs92 credit amount
theorem total : totalFee pk1_30_30_26_0 77714558734850292 ≤ 81151023813780740 := by decide +kernel
end pk1_30_30_26_0_v
namespace pk1_30_30_28_0_v
private def lg : Ledger := ⟨vx1,vx18,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,8451243265,0,309106369],
vx0,
![0,0,6843844996,0],
![0,132088189641,0,0],
![0,0,0,1823135472],
![85956041594,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![331300261463,554770113906,145754646245,137047673],
![7778373037041,0,0,669535170],
![35869087708264,93813954518,29355148559,0],
![0,645062972316,0,0],
vx34] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx6
  | some i => match i.val with
    | 1 => ![720380381581,55813550055,13372966868,223247552]
    | 3 => ![1306015224099,70093520431,23206059858,151731643]
    | 4 => ![1005110854326,69743654905,18097546269,152692052]
    | 5 => vx6
    | 7 => vx6
    | 9 => ![1385686632890,93820842754,22819907418,466960459]
    | 10 => vx6
    | 12 => ![1959074354138,109499216533,27477663788,345027099]
    | 13 => vx6
    | 15 => ![1819889922928,105519817829,23739343096,375976179]
    | 16 => ![2430280841264,136485796757,35405032958,234825294]
    | 17 => ![1874667573492,106302599048,24093239660,369887979]
    | 18 => vx6
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt3,rt2,rt1,rt1,rt2,rt0,rt585,rt0,rt586,rt587,rt596,rt196,rt2,rt261,rt0,rt219,rt197,rt1,rt198,rt141,rt1,rt279,rt43,rt42] [rt53,rt53,rt53,rt53,rt53,rt53,rt645,rt645,rt53,rt53,(95446018,2849082),rt25,rt25,rt25,rt68,rt25,rt25,rt25,rt68,rt25,rt142,(114424881,2352731),rt248,rt43,rt42],
quote90 11901 70092703896 6420703400 250083199 994510 173787999 1502289 [rt1,rt0,rt0,rt2,rt0,rt6,rt0,rt3,rt2,rt3,(126226977,2122587),rt3,(148494321,1780764),rt6,rt9,rt0,rt3,(134959849,1979000),rt2,(86233783,3168535),rt591,rt0,(214077785,1197895),rt286,rt287] [rt79,rt79,rt79,rt79,rt79,rt79,(117503701,2290124),(117503701,2290124),rt79,rt79,rt3,rt199,rt199,rt199,rt3,rt199,rt199,rt199,rt14,rt199,rt592,(118977265,2261823),rt618,rt286,rt287],
quote90 11901 69742873398 6434162856 202924386 1260898 172640132 1511798 [rt0,rt1,rt1,rt2,rt1,(224402140,1139576),rt3,(135576280,1969714),rt0,(170416047,1530352),(104991678,2577716),rt1,(124658438,2152712),rt2,rt1,rt0,rt3,(113296481,2379644),rt1,(72237856,3811908),(34882230,8035139),rt1,(208783988,1227799),(135609088,1969220),(147436384,1792849)] [rt293,rt293,rt293,rt293,rt293,rt293,(93860480,2899789),(93860480,2899789),rt293,rt293,(118036503,2279891),rt435,rt435,rt435,(124856246,2148913),rt435,rt435,rt435,(124856246,2148913),rt435,(70764798,3892343),(117891370,2282678),(137997636,1933240),(135609088,1969220),(147436384,1792849)],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt1,rt3,rt0,rt2,rt0,rt3,rt6,rt64,rt9,rt6,rt65,rt3,rt501,rt9,rt0,rt2,rt502,rt503,rt2,rt504,rt128,rt0,rt249,rt55,rt56] [rt10,rt10,rt10,rt10,rt10,rt10,rt81,rt81,rt10,rt10,rt14,rt51,rt51,rt51,rt14,rt51,rt51,rt51,rt250,rt51,rt129,rt6,rt127,rt55,rt56],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt3,rt1,rt3,rt1,rt0,rt420,rt228,rt64,rt2,rt107,rt65,rt0,rt501,rt0,rt2,rt2,rt502,rt503,rt0,rt504,rt128,rt1,rt249,rt55,rt56] [rt10,rt10,rt10,rt10,rt10,rt10,rt81,rt81,rt10,rt10,rt597,rt51,rt51,rt51,rt250,rt51,rt51,rt51,rt250,rt51,rt129,rt6,rt127,rt55,rt56],
quote90 11901 93820012839 5357652460 185998204 1401129 0 0 [rt0,rt1,rt0,rt1,rt2,rt1,rt0,(158471519,1666794),rt1,(158726990,1663876),(97790163,2781109),rt2,(116574989,2307961),rt1,rt2,rt1,(200430723,1281558),(105949795,2554864),rt1,(73692671,3732468),(33013676,8495925),(210643185,1217297),(212200480,1208500),(135305300,1973796),(147228552,1795223)] [rt505,rt505,rt505,rt505,rt505,rt505,(80404011,3406370),(80404011,3406370),rt9,rt9,(109940226,2459692),rt436,rt436,rt436,(116759970,2304408),rt436,rt436,rt436,(116759970,2304408),rt436,(66974105,4121425),(115285545,2332725),(140255797,1899225),(135305300,1973796),(147228552,1795223)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt1,rt2,rt1,rt0,rt0,rt0,rt64,rt1,rt107,rt65,rt0,rt501,rt1,rt646,rt0,rt502,rt503,rt1,rt504,rt128,rt422,rt1,rt55,rt56] [rt10,rt10,rt10,rt10,rt10,rt10,rt81,rt81,rt10,rt10,rt597,rt51,rt51,rt51,rt250,rt51,rt51,rt51,rt250,rt51,rt129,rt6,rt127,rt55,rt56],
quote90 11901 109498409536 4290465535 250671290 991188 0 0 [rt1,rt2,rt3,rt1,rt0,rt3,rt1,rt3,rt1,rt6,(138255053,1929363),rt3,rt3,rt9,rt9,rt1,rt2,(147230392,1795202),rt14,(94031475,2893865),(43512971,6414628),rt3,rt2,(137012268,1948083),(148396348,1781883)] [rt2,rt2,rt2,rt3,rt2,rt2,(122278534,2198420),(122278534,2198420),rt2,rt2,rt14,rt437,rt437,rt437,rt6,rt437,rt437,rt437,rt6,rt437,(88273789,3093344),(119634040,2249209),(143446041,1851169),(137012268,1948083),(148396348,1781883)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt1,rt1,rt1,rt590,rt2,rt1,rt64,rt0,rt107,rt65,rt1,rt501,rt2,rt646,rt0,rt502,rt503,rt2,rt504,rt128,rt0,rt249,rt55,rt56] [rt10,rt10,rt10,rt10,rt10,rt10,rt81,rt81,rt10,rt10,rt597,rt51,rt51,rt51,rt250,rt51,rt51,rt51,rt250,rt51,rt129,rt6,rt127,rt55,rt56],
quote90 11901 105518987717 4034349258 217792068 1176914 0 0 [rt2,rt1,rt2,rt1,rt1,rt2,rt2,rt2,rt3,rt6,(128432588,2080226),rt1,(150970043,1752484),rt6,rt3,rt6,rt0,(137209922,1945106),rt0,(83789500,3268253),(40964368,6822098),rt1,(213153263,1203118),(136597918,1954325),(148112876,1785122)] [rt506,rt506,rt506,rt506,rt506,rt506,(114131395,2359731),(114131395,2359731),rt9,rt14,rt6,rt438,rt438,rt438,rt9,rt438,rt438,rt438,rt6,rt438,(83103494,3296240),(118530324,2270407),(140885547,1889739),(136597918,1954325),(148112876,1785122)],
quote90 0 136484993862 0 250671290 991188 0 0 [rt4,rt2,rt1,rt1,rt1,rt0,rt0,rt1,rt0,rt1,(171508879,1521171),rt4,rt0,rt3,rt4,rt3,rt1,rt0,rt0,(115750294,2323800),(52141234,5330587),(233608366,1087572),rt1,rt622,rt623] [rt110,rt110,rt110,rt110,rt110,rt110,(170216442,1532632),(170216442,1532632),rt2,rt2,(192818218,1344626),rt439,rt439,rt439,(199637961,1288126),rt439,rt439,rt439,rt2,rt439,(105777753,2558968),(127118926,2105456),(148875746,1776407),rt622,rt623],
quote90 11901 106301783404 4761470794 221038825 1158574 0 0 [rt6,rt6,rt3,rt0,rt0,rt1,rt0,rt3,rt0,rt3,rt9,rt2,rt6,rt0,rt14,rt1,rt3,rt6,rt6,(84759080,3228698),(41967403,6655143),rt0,rt0,(136760990,1951868),(148224440,1783847)] [rt507,rt507,rt507,rt507,rt507,rt507,(115832821,2322215),(115832821,2322215),rt3,(140614128,1893827),(148735922,1778004),rt440,rt440,rt440,(148735922,1778004),rt440,rt440,rt440,(148735922,1778004),rt440,(85138330,3213226),(118747437,2266237),(141127942,1886087),(136760990,1951868),(148224440,1783847)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt0,rt1,rt0,rt2,rt0,rt228,rt64,rt2,rt107,rt65,rt1,rt501,rt0,rt646,rt4,rt502,rt503,rt1,rt504,rt128,rt1,rt1,rt55,rt56] [rt10,rt10,rt10,rt10,rt10,rt10,rt81,rt81,rt10,rt10,rt597,rt51,rt51,rt51,rt250,rt51,rt51,rt51,rt250,rt51,rt129,rt6,rt127,rt55,rt56],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt2,rt2,rt0,rt0,rt420,rt3,rt64,rt1,rt107,rt65,(240843710,1046701),rt501,rt1,rt646,rt0,rt502,rt503,rt0,rt504,rt128,rt422,rt249,rt55,rt56] [rt10,rt10,rt10,rt10,rt10,rt10,rt81,rt81,rt10,rt10,rt597,rt51,rt51,rt51,rt250,rt51,rt51,rt51,rt250,rt51,rt129,rt6,rt127,rt55,rt56]]
private theorem success : checkAll pk1_30_30_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164922217955740,35744805941280064,33758233047080600,46429473616295280,29430887751084948,41575699945526864,42854524929761000,49090693970093280⟩,⟨17164915988826396,30169290132666032,29232778410008100,39229473245596960,26241730483342004,35913133415031976,36603732176282184,43267455799721376⟩,⟨17164915852646464,26462580026745584,23953088464561172,32041161895481644,22316621376560728,30261797200399976,28560186424898316,35295771505558932⟩,⟨16891732621792154,24300331947129728,23953087867293944,30160213988698028,22316620779293500,28414081295263156,28560185827631088,33729355773254352⟩,⟨15925356151698534,23771141077495328,23168487636477112,29056209127393088,21887131781060272,27678014474852816,27530882350148380,32497459165078620⟩,⟨13120169070517628,23323527158943356,21332339986859860,28395571922829288,18363261352873524,27108146967983688,26240497352720084,31446377065391168⟩,⟨9364604817910848,19773887082968232,18985997417805652,26946408254476880,14892885605794528,25744974037425064,22812473284378488,29439706147767388⟩,⟨7226222674605683,17274685501394218,17730951869508684,25035164148715864,14892882330283244,23139457688585236,22812470008867204,27848549061232660⟩,⟨13132442248,10888432292204360,15630005188248244,23483067576971696,11819582795275188,18818297528410292,20151908084212432,26248333335298020⟩,⟨10756237512,9552427565108568,15630002812043508,22519499263500280,11819580419070452,17959557148139898,20151905708007696,25500303320923272⟩,⟨10643187436,9552427452058492,15630002698993432,22519499150450204,11819580306020376,17959557035089822,20151905594957620,25500303207873196⟩,⟨8188800092,8183022588007815,7925403663985089,21531841610364516,8736276649742576,17079348126535180,16661672124927572,24733572424361592⟩,⟨8085288048,8183022484495771,7925403560473045,16108417959680772,8320263762376128,16655713473569454,16245659237561126,24581108948754448⟩]
private theorem credit : claim92 pk1_30_30_28_0 mn introIndices startCap (flat92 51113529222895424) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_30_28_0 lg 51113529222895424 ≤ 85509470248612123 := by decide +kernel
theorem cert : Cert pk1_30_30_28_0 vx1 85509470248612123 := approve _ lg mn tickets _ success 51113529222895424 qs92 credit amount
theorem total : totalFee pk1_30_30_28_0 85509470248612123 ≤ 88945935327542571 := by decide +kernel
end pk1_30_30_28_0_v
namespace pk1_30_30_2_0_v
private def lg : Ledger := ⟨vx1,vx33,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![144364331335,45684389393,0,486881543],
vx0,
![0,0,3641994494,0],
vx0,
![0,0,0,1343960285],
![966006316145,149768745286,6764810533,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,577459489569,0,1062481853],
![10736030273077,0,143505155789,0],
![5364311936778,99307483038,41805678933,0],
![30098007435468,561966366360,0,0],
![26577749408261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984978307,81563346020,14241182569,515609222]
  | some i => match i.val with
    | 1 => ![720380386661,55813545079,13372967289,223247375]
    | 3 => ![1385615162097,71120643642,21663180423,148911521]
    | 4 => ![1046758386097,69754696789,17440318509,152661752]
    | 5 => ![1102744796147,87717972651,17173275262,459295562]
    | 7 => ![974645137936,84367039974,15576883522,489955562]
    | 9 => ![1252231005936,92545265920,19568556129,415127642]
    | 10 => ![856901864936,81563293294,14241182569,515635502]
    | 12 => ![1701340358936,103376543405,24633026029,316025762]
    | 13 => ![860211695936,81563346020,14241182569,515609222]
    | 15 => ![1493445748067,97834497073,22042224118,366734482]
    | 16 => ![2190864105527,122778244636,30733514849,227882026]
    | 17 => ![1325291309950,92604039549,19946669849,414590362]
    | 18 => ![856901864936,81563293294,14241182569,515635502]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt1,rt2,rt0,(124694479,2152020),(188351593,1381632),(92867766,2934182),rt1,(107922063,2507825),(66489739,4151582),(255696430,973525),rt268,rt4,rt0,rt3,rt278,rt3,rt0,rt189,rt190,(272450947,914637),rt598,rt69,rt57] [rt123,rt123,rt123,rt123,rt123,rt123,rt73,rt73,rt624,rt624,rt73,rt21,rt21,rt21,rt72,rt21,rt21,rt21,rt72,rt21,rt21,(114578641,2349064),rt294,rt69,rt57],
quote90 11901 71119819265 6381185936 250671290 991188 177158180 1474367 [rt2,rt1,rt1,rt3,rt0,rt14,rt3,rt2,rt0,rt6,(113436431,2376306),rt14,rt3,rt3,rt14,rt0,rt0,(185270018,1407162),rt6,(87862918,3107579),(47121521,5913746),rt0,rt0,rt647,rt648] [rt508,rt508,rt508,rt508,rt508,rt508,(94419304,2880428),(94419304,2880428),rt2,rt3,(94419304,2880428),rt147,rt147,rt147,rt3,rt147,rt147,rt147,rt109,rt147,rt147,(119817375,2245688),(148890896,1776234),rt647,rt648],
quote90 11901 69753914440 6433738060 229477817 1110904 172676360 1511498 [rt0,rt3,rt0,rt0,rt0,(175706979,1486390),rt0,(121113263,2220800),rt3,(145307856,1823124),(89522765,3050072),rt1,(177007596,1475615),rt2,rt2,rt0,rt0,rt3,rt4,(76293433,3601415),(40916719,6830029),rt1,(220888989,1159421),rt649,rt650] [rt509,rt509,rt509,rt509,rt509,rt509,(74514660,3687584),(74514660,3687584),(128550626,2077959),(128550626,2077959),(74514660,3687584),rt149,rt149,rt149,rt616,rt149,rt149,rt149,rt616,rt149,rt149,(117364498,2292797),(145998525,1812720),rt649,rt650],
quote90 11901 87717171373 5627275214 148019432 1786189 0 0 [rt0,rt2,rt1,rt2,rt1,rt9,rt2,(119258794,2256416),rt2,rt9,(88010522,3102465),rt9,rt0,rt9,rt2,rt2,rt2,rt3,rt1,(75561806,3636130),(40524342,6896138),rt1,rt2,(144120344,1841012),(152727523,1732408)] [rt510,rt510,rt510,rt510,rt510,rt510,(73255938,3756316),(73255938,3756316),(126379114,2119665),(126379114,2119665),(73255938,3756316),rt295,rt295,rt295,rt6,rt295,rt295,rt295,rt9,rt295,rt295,(117181592,2296310),(145815618,1815475),(144120344,1841012),(152727523,1732408)],
quote90 11901 84366233679 5656637002 130824826 2041287 0 0 [rt2,rt0,rt2,rt4,rt0,rt2,(219392671,1167873),(108172742,2501847),rt2,(128179758,2085082),(78970309,3474398),rt0,(165162832,1590359),rt1,rt0,rt2,rt0,(150109114,1762318),rt1,(71188131,3869227),(38178707,7330030),rt4,rt1,(143738992,1846756),(152466628,1735388)] [rt511,rt511,rt511,rt511,rt511,rt511,(65731278,4198805),(65731278,4198805),(113397779,2377228),(113397779,2377228),(65731278,4198805),rt296,rt296,rt296,(122475070,2194645),rt296,rt296,rt296,(122475070,2194645),rt296,rt296,(116088173,2317310),(144722199,1831946),(143738992,1846756),(152466628,1735388)],
quote90 11901 92544459572 5408673562 168084679 1556983 0 0 [rt2,rt1,rt0,rt0,rt0,rt2,rt1,(135892690,1964948),rt2,(159976539,1649602),(98559999,2758786),rt2,rt0,rt0,rt2,rt1,(202536187,1264114),(170093701,1534034),rt4,(82124220,3336191),(43261581,6453285),rt1,(223094416,1146963),(144565362,1834308),(153031976,1728930)] [rt512,rt512,rt512,rt512,rt512,rt512,(82036841,3339756),(82036841,3339756),(141527684,1880066),rt3,(82036841,3339756),rt297,rt297,rt297,(138780633,1921446),rt297,rt297,rt297,(138780633,1921446),rt297,rt297,(118756747,2266058),(147456222,1792623),(144565362,1834308),(153031976,1728930)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt1,rt0,rt1,rt2,rt2,rt595,rt267,rt233,(219575897,1166838),rt631,rt632,rt1,(155835900,1696901),rt4,(216210379,1185849),rt2,(166540420,1574623),(141632282,1878490),rt2,rt651,(36022712,7776637),rt4,(217573822,1178147),rt652,rt653] [rt35,rt35,rt35,rt35,rt35,rt35,rt234,rt234,rt291,rt291,rt234,rt150,rt150,rt150,rt654,rt150,rt150,rt150,rt654,rt150,rt150,(115172556,2334899),rt655,rt652,rt653],
quote90 11901 103375711925 4558973040 225990989 1130601 0 0 [rt2,rt0,rt3,rt2,rt1,rt6,rt0,rt3,rt3,rt2,(130254382,2049880),rt6,rt6,rt6,rt6,rt1,rt2,(202426991,1265019),rt6,(95999480,2833033),(51485221,5401488),rt0,rt0,(145902355,1814169),(153946659,1718482)] [rt513,rt513,rt513,rt513,rt513,rt513,(108417797,2496002),(108417797,2496002),(172408597,1513717),rt0,rt14,rt298,rt298,rt298,rt6,rt298,rt298,rt298,rt3,rt298,rt298,(122291010,2198180),(150925037,1752998),(145902355,1814169),(153946659,1718482)],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt1,(249845249,995854),rt2,(238153788,1061896),(209429109,1224155),rt3,rt267,rt233,(220301713,1162738),(115071685,2337305),(70894552,3885258),rt0,(156098077,1693906),rt0,rt2,rt2,(166540420,1574623),(141870563,1874901),rt1,rt651,(36083316,7763172),rt4,rt1,(143398325,1851888),(152233566,1738051)] [rt35,rt35,rt35,rt35,rt35,rt35,rt499,rt499,rt640,rt640,rt499,rt299,rt299,rt299,(115753179,2323744),rt299,rt299,rt299,(115753179,2323744),rt299,rt299,rt6,rt655,(143398325,1851888),(152233566,1738051)],
quote90 11901 97833623961 4401427888 200462503 1281295 0 0 [rt1,rt0,rt1,rt1,rt1,rt2,rt6,(153070942,1728485),rt3,rt3,(115582920,2327014),rt2,rt0,rt14,rt2,rt3,rt2,rt2,rt2,(88901394,3071600),(47678463,5841387),rt0,(225657803,1132483),(145283456,1823492),rt57] [rt514,rt514,rt514,rt514,rt514,rt514,(96205943,2827047),(96205943,2827047),(156611027,1688047),(156611027,1688047),(96205943,2827047),rt300,rt300,rt300,(152949735,1729870),rt300,rt300,rt300,(152949735,1729870),rt300,rt300,(120482614,2232912),(149150515,1773269),(145283456,1823492),rt57],
quote90 0 122777460037 0 202924386 1260898 0 0 [rt1,rt1,rt4,rt1,rt4,rt3,rt4,(213427126,1201571),rt4,rt1,(164800871,1594494),rt4,rt1,rt19,rt1,rt0,rt2,rt0,rt2,(112713148,2393557),(60448887,4580754),rt4,(234664322,1081607),(147359662,1793726),(154943652,1707093)] [rt515,rt515,rt515,rt515,rt515,rt515,(137172717,1945666),(137172717,1945666),rt1,rt1,(137172717,1945666),rt301,rt301,rt301,(193916510,1335527),rt301,rt301,rt301,rt0,rt301,rt301,(126469427,2117930),(155103454,1705268),(147359662,1793726),(154943652,1707093)],
quote90 11901 92603210646 5321369116 177891450 1468292 0 0 [rt6,rt0,rt14,rt1,rt1,rt2,rt0,(138518480,1925395),rt0,(168345433,1554004),rt14,rt0,rt9,rt1,rt2,rt0,rt9,rt9,rt9,(83160148,3293929),(44599390,6255693),rt0,(223486244,1144749),(144782862,1831032),rt57] [rt516,rt516,rt516,rt516,rt516,rt516,(86328455,3164673),(86328455,3164673),(143833256,1845336),rt3,(86328455,3164673),rt302,rt302,rt302,(143072247,1856800),rt302,rt302,rt302,(143072247,1856800),rt302,rt302,(118775918,2265690),(147715204,1789664),(144782862,1831032),rt57],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt2,rt3,rt0,rt1,rt1,rt595,rt267,rt233,rt1,rt631,rt632,rt4,rt2,rt4,rt1,rt0,(166540420,1574623),(141632282,1878490),rt3,rt651,(36022712,7776637),rt4,(217573822,1178147),rt652,rt653] [rt35,rt35,rt35,rt35,rt35,rt35,rt234,rt234,rt291,rt291,rt234,rt150,rt150,rt150,rt654,rt150,rt150,rt150,rt654,rt150,rt150,(115172556,2334899),rt655,rt652,rt653],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt0,rt0,rt1,rt2,rt3,(133945738,1994276),rt267,rt233,rt1,(114702080,2346120),(70666842,3897692),rt4,(155842480,1696826),rt0,rt1,rt1,rt2,(141638263,1878400),rt0,rt651,(36024233,7776299),(273864979,909667),(217573822,1178147),(143388720,1852033),(152226994,1738126)] [rt35,rt35,rt35,rt35,rt35,rt35,rt500,rt500,rt644,rt644,rt500,rt303,rt303,rt303,(115563644,2327384),rt303,rt303,rt303,(115563644,2327384),rt303,rt303,rt6,rt655,(143388720,1852033),(152226994,1738126)]]
private theorem success : checkAll pk1_30_30_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163314563836408,28743198287160728,26756625392961264,39427865962175944,22429280096965612,34574092291407532,35852917275641668,42089086315973944⟩,⟨10163308028334832,23167682172174464,22231170449516548,32227865285105396,19240122522850440,28911525454540412,29602124215790620,36265847839229808⟩,⟨10163307696659700,19460971870758820,16951480308574416,25039553739494888,15315013220573964,23260189044413212,21558578268911576,28294163349572172⟩,⟨10163307473431028,17298724165181518,16951480085345744,23158606206749828,15315012997345292,21412473513314948,21558578045682904,26727747991306152⟩,⟨10163306797624972,16789050868536142,16197238008215830,22056773989317264,14947033355545362,20677805009584280,20531447212072580,25496010776301784⟩,⟨6672943775439428,16789050416004066,15442996154359898,21398308146687548,12816604517067562,20179246333840904,19270523377075284,24445603005975856⟩,⟨5490453372183091,15041170711941206,12937262231930676,20081372695183180,11094280366776070,19298136570652168,16370240792929260,22486576558355416⟩,⟨2482052711278475,12748103485178116,11948903534407192,18366115511030996,9845623320737916,17328441597958654,16370236237483388,21018081131490208⟩,⟨603757663350872,9350975859216214,10055532245684892,17242511981763866,6173208605298875,15582692483683240,14101893244585268,19695990539355904⟩,⟨603754131695088,8277694021319285,10055528714029108,16360670445681212,6173205073643091,14428151052839190,14101889712929484,19009594701593296⟩,⟨603753961235760,8277693850859957,10055528543569780,16360670275221884,6173204903183763,14428150882379862,14101889542470156,19009594531133968⟩,⟨8627071234,7177580509792428,5703906344474333,15456783243513992,5920632810406102,13244746458541536,11624530527809200,18306039340204112⟩,⟨7917827244,7177579800548438,5214534601968823,12392106484690016,5638697616241404,12955833085071398,10853224300382982,18170359769212976⟩]
private theorem credit : claim92 pk1_30_30_2_0 mn introIndices startCap (flat92 44111920114406232) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_30_2_0 lg 44111920114406232 ≤ 80928134044179433 := by decide +kernel
theorem cert : Cert pk1_30_30_2_0 vx1 80928134044179433 := approve _ lg mn tickets _ success 44111920114406232 qs92 credit amount
theorem total : totalFee pk1_30_30_2_0 80928134044179433 ≤ 84364599123109881 := by decide +kernel
end pk1_30_30_2_0_v
namespace pk1_30_30_30_0_v
private def lg : Ledger := ⟨vx1,vx33,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,21289353248,0,353035080],
vx0,
![0,0,160987022,0],
![0,131612712725,0,0],
![0,0,0,1719693919],
![491162377794,0,8108304484,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![331300261463,554260325093,5965707998,137047673],
![7780657868361,0,139676933153,683547010],
![7646666851129,85909274160,29467153653,0],
![28220136025815,490677798894,0,0],
![26838815956500,150437009527,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984978308,81563330242,14241182462,515609221]
  | some i => match i.val with
    | 1 => ![720380377541,55813633368,13372966868,223247552]
    | 3 => ![1306015224099,70093556133,23206059638,151731643]
    | 4 => ![1008402037769,69915940320,18045609453,152219069]
    | 5 => ![1070774225988,90738081391,17956416433,444254641]
    | 7 => ![957996309938,85712444397,15921308046,483341761]
    | 9 => ![1232237976938,96021937658,20667468566,403161481]
    | 10 => ![856901864938,81563293294,14241182462,515644261]
    | 12 => ![1545423308938,107343960321,25522990508,315108881]
    | 13 => ![860211695938,81563330242,14241182462,515609221]
    | 15 => ![1379775819528,99757616177,22770034948,374108941]
    | 16 => ![2029402008938,130544534698,34052243474,206788018]
    | 17 => ![1262017194468,90596017769,20826699254,445361321]
    | 18 => ![856901864938,81563293294,14241182462,515644261]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt1,rt2,(196661232,1312787),(124694479,2152020),(188351593,1381632),(92867766,2934182),rt2,(91385484,2985537),(56301713,4927727),rt596,rt196,rt2,rt261,rt0,rt219,rt197,rt0,rt198,rt141,rt1,rt279,rt43,rt42] [rt123,rt123,rt123,rt123,rt123,rt123,(63296991,4368835),(63296991,4368835),rt123,rt123,(63296991,4368835),rt25,rt25,rt25,rt68,rt25,rt25,rt25,rt68,rt25,rt142,(114452698,2352068),rt248,rt43,rt42],
quote90 11901 70092703896 6420703400 250083199 994510 173787999 1502289 [rt0,rt0,rt2,rt0,rt1,rt14,rt2,(161153134,1636162),rt2,rt3,(97630905,2785727),rt14,(148494321,1780764),rt9,rt6,rt0,rt2,(134959849,1979000),rt14,(86233783,3168535),rt591,rt1,rt1,rt286,rt287] [rt232,rt232,rt232,rt232,rt232,rt232,(109761181,2463962),(109761181,2463962),(140193548,1900163),(140193548,1900163),rt9,rt199,rt199,rt199,rt2,rt199,rt199,rt199,rt2,rt199,rt592,(118835872,2264539),rt618,rt286,rt287],
quote90 11901 69915156494 6427534398 237442172 1065916 173205429 1507115 [rt1,rt1,rt0,rt3,rt2,(169711928,1538395),rt0,(125316673,2140070),rt0,(124377653,2158104),(76627869,3585546),rt3,(124919145,2147705),rt0,rt1,rt1,(177803350,1469022),(113533426,2373993),rt4,(72095563,3819678),(34942494,8020834),rt1,(208730168,1228103),rt625,rt626] [rt193,rt193,rt193,rt193,rt193,rt193,(86148596,3172010),(86148596,3172010),rt193,rt193,(86148596,3172010),rt441,rt441,rt441,(125117366,2143898),rt441,rt441,rt441,(125117366,2143898),rt441,(70887055,3885668),(117779081,2284835),(137962063,1933776),rt625,rt626],
quote90 11901 90737291083 5507307108 143728077 1846921 0 0 [rt0,rt0,rt1,rt1,rt0,rt6,rt2,(124697276,2151966),rt9,rt6,(75566278,3635918),rt6,(123727546,2170590),rt3,rt2,rt2,rt0,(112450435,2399822),rt2,(71851198,3833021),(34667047,8086217),rt2,(208637740,1228625),rt627,rt628] [rt194,rt194,rt194,rt194,rt194,rt194,(84955107,3220701),(84955107,3220701),rt194,rt194,(84955107,3220701),rt442,rt442,rt442,rt6,rt442,rt442,rt442,rt9,rt442,(70328261,3916180),(117717990,2286008),(137900972,1934696),rt627,rt628],
quote90 11901 85711581785 5601627767 128590086 2077201 0 0 [rt0,rt0,rt1,rt1,rt2,(149733689,1766607),rt1,(110564580,2444800),rt0,(109736099,2464560),(67607349,4081998),rt0,(114793926,2343929),rt2,rt0,rt2,(163449962,1609925),(104331067,2593472),rt0,(66275559,4164917),(32601969,8606780),(210199108,1219805),(206528819,1240538),(135238365,1974804),(147182760,1795746)] [rt304,rt304,rt304,rt304,rt304,rt304,(76007310,3614991),(76007310,3614991),rt304,rt304,(76007310,3614991),rt443,rt443,rt443,(114976080,2339585),rt443,rt443,rt443,(114976080,2339585),rt443,(66138884,4173427),(116324080,2312780),(136507062,1955693),(135238365,1974804),(147182760,1795746)],
quote90 11901 96021136688 5269609282 165401039 1587638 0 0 [rt2,rt1,rt1,rt1,rt0,rt3,rt2,(143524029,1849994),rt2,(141149798,1885758),(86961025,3138866),rt1,(136517753,1955532),rt2,rt2,rt3,(195518615,1322254),(124074882,2163919),rt4,(79278739,3459763),(37623605,7438587),rt1,(211447120,1212755),rt629,rt630] [rt195,rt195,rt195,rt195,rt195,rt195,(97765609,2781821),(97765609,2781821),rt195,rt195,(97765609,2781821),rt444,rt444,rt444,rt3,rt444,rt444,rt444,(136734379,1952269),rt444,(76326165,3599862),(119183495,2257862),(139757857,1906726),rt629,rt630],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt3,rt1,rt3,rt0,rt1,rt595,rt0,rt233,rt2,(98155986,2770501),(60472953,4578851),rt2,(106785815,2534925),rt1,(197460260,1306168),rt3,(152097762,1739602),(97052853,2802489),rt2,rt656,rt634,(207976569,1232360),rt498,rt289,rt290] [rt35,rt35,rt35,rt35,rt35,rt35,rt517,rt517,rt35,rt35,rt517,rt70,rt70,rt70,rt657,rt70,rt70,rt70,rt657,rt70,rt636,rt637,rt292,rt289,rt290],
quote90 11901 107343131704 4384984048 202924386 1260898 0 0 [rt0,rt2,rt0,rt0,rt1,rt6,rt2,rt2,rt0,rt6,(109063027,2480613),rt6,rt3,rt6,rt109,rt2,rt0,rt3,rt2,(92581538,2944099),(43358340,6438406),rt1,rt2,(136987128,1948462),(148379149,1782080)] [rt518,rt518,rt518,rt518,rt518,rt518,(122613701,2191983),(122613701,2191983),(156609555,1688064),(156609555,1688064),rt14,rt200,rt200,rt200,rt6,rt200,rt200,rt200,rt9,rt200,(87960093,3104212),(122323716,2197552),(143083557,1856629),(136987128,1948462),(148379149,1782080)],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt0,(249845249,995854),rt2,(238153788,1061896),(209429109,1224155),(134450059,1986679),rt267,rt233,rt2,(98535106,2759508),(60706526,4560379),(242048065,1039898),(107047992,2528672),rt0,(197460260,1306168),rt3,(152097762,1739602),(97291134,2795579),rt1,rt656,(30811435,9114469),rt1,rt498,rt638,rt639] [rt35,rt35,rt35,rt35,rt35,rt35,(68249085,4042042),(68249085,4042042),(87171816,3131523),(87171816,3131523),(68249085,4042042),rt70,rt70,rt70,(107217856,2524621),rt70,rt70,rt70,(107217856,2524621),rt70,(62506467,4424504),rt6,rt292,rt638,rt639],
quote90 11901 99756796780 4309570734 185204800 1407702 0 0 [rt2,rt2,rt0,rt1,rt2,rt0,rt6,rt2,rt3,(158049915,1671610),(97373024,2793205),rt0,(148204858,1784071),rt3,rt2,rt9,rt2,(134696770,1982962),rt0,(85039194,3217270),(40325173,6931915),rt1,rt1,(136493998,1955890),(148041781,1785934)] [rt519,rt519,rt519,rt519,rt519,rt519,(109471259,2470877),(109471259,2470877),(139823242,1905741),(139823242,1905741),(109471259,2470877),rt445,rt445,rt445,rt3,rt445,rt445,rt445,rt6,rt445,(81806775,3349142),(120219602,2237963),(141197971,1885033),(136493998,1955890),(148041781,1785934)],
quote90 0 130543750966 0 250671290 991188 0 0 [rt19,rt0,rt1,rt1,rt4,rt2,rt4,rt2,rt2,rt3,(143218190,1854601),rt4,rt0,rt0,rt4,rt3,rt0,rt2,rt1,(115949355,2319976),(52220471,5322023),(233753732,1086751),rt1,(138427927,1926759),(149364849,1770820)] [rt1,rt1,rt1,rt1,rt1,rt1,(161012517,1637768),(161012517,1637768),rt0,rt0,(161012517,1637768),rt446,rt446,rt446,(199981287,1285281),rt446,rt446,rt446,rt0,rt446,(105938499,2555134),(128742529,2074274),(148925511,1775839),(138427927,1926759),(149364849,1770820)],
quote90 11901 90595156295 5403443817 169398268 1541978 0 0 [rt3,rt0,rt14,rt2,rt2,rt6,rt0,(144629798,1833338),rt2,(144560950,1834375),(89062603,3066015),rt0,rt9,rt0,rt9,rt0,rt9,rt9,rt9,(79714987,3439063),(38168895,7331927),rt0,rt1,(136143432,1961171),rt2] [rt520,rt520,rt520,rt520,rt520,rt520,(100128300,2713310),(100128300,2713310),(127889856,2090650),(127889856,2090650),(100128300,2713310),rt447,rt447,rt447,(139097070,1916679),rt447,rt447,rt447,(139097070,1916679),rt447,(77432382,3547372),(117678568,2286766),(139866919,1905083),(136143432,1961171),rt2],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt0,rt2,rt0,(237237475,1067072),rt0,rt595,rt267,rt233,rt0,(98155986,2770501),(60472953,4578851),rt0,(106785815,2534925),rt0,rt0,rt0,rt3,(97052853,2802489),rt1,rt656,rt634,rt1,rt498,rt289,rt290] [rt35,rt35,rt35,rt35,rt35,rt35,rt517,rt517,rt35,rt35,rt517,rt70,rt70,rt70,rt657,rt70,rt70,rt70,rt657,rt70,rt636,rt637,rt292,rt289,rt290],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt1,rt1,rt1,rt2,rt0,(133945738,1994276),rt0,rt233,rt2,(98165502,2770225),(60478816,4578387),rt1,(106792396,2534768),rt2,(197460260,1306168),rt1,rt3,(97058834,2802315),rt0,rt656,(30752352,9132380),rt1,rt1,rt642,rt643] [rt35,rt35,rt35,rt35,rt35,rt35,(67993084,4057981),(67993084,4057981),(86844835,3143606),(86844835,3143606),(67993084,4057981),rt70,rt70,rt70,(106961854,2530727),rt70,rt70,rt70,(106961854,2530727),rt70,(62386607,4432945),rt6,rt292,rt642,rt643]]
private theorem success : checkAll pk1_30_30_30_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163317516660832,28743201239985152,26756628345785688,39427868915000368,22429283049790036,34574095244231956,35852920228466092,42089089268798368⟩,⟨10163307311773776,23167681455613408,22231169732955492,32227864568544340,19240121806289384,28911524737979356,29602123499229564,36265847122668752⟩,⟨10163307051506280,19460971225605400,16951479663420996,25039553094341468,15315012575420544,23260188399259792,21558577623758156,28294162704418752⟩,⟨10163306781242480,17298723472992970,16951479393157196,23158605514561280,15315012305156744,21412472821126400,21558577353494356,26727747299117604⟩,⟨10163306181939004,16789050252850174,16197237392529862,22056773373631296,14947032739859394,20677804393898312,20531446596386612,25496010160615808⟩,⟨6672942947942120,16789049588506758,15442995326862590,21398307319190240,12816603689570254,20179245506343596,19270522549577976,24445602178478548⟩,⟨5490419786906916,15234570019458246,12937262322177268,20081372785429772,10948546115248924,19298136660898760,16370240883175852,22486576648602008⟩,⟨2640481499685448,12895060259716452,11798170587131380,18366114998270216,9951456245332468,17293451254888560,16370235724722606,21018080618729424⟩,⟨15248622080,9550580284406198,9966632000571800,17271903281489068,6067181197371188,15617746233155310,14101893086850648,19695990381621284⟩,⟨13392746716,8378729957882476,9966630144696436,16375549121206678,6067179341495824,14445895906631586,14101891230975284,19009596219639096⟩,⟨13112698756,8378729677834516,9966629864648476,16375548841158718,6067179061447864,14445895626583626,14101890950927324,19009595939591136⟩,⟨7322264538,7177579204985732,5703905039667637,15456781938707296,5920631505599406,13244745153734840,11624529223002504,18306038035397416⟩,⟨6613017812,7177578495739006,5214533297159391,12392105179880584,5638696311431972,12955831780261966,10853222995573550,18170358464403544⟩]
private theorem credit : claim92 pk1_30_30_30_0 mn introIndices startCap (flat92 44111940539448568) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_30_30_0 lg 44111940539448568 ≤ 77030036510319496 := by decide +kernel
theorem cert : Cert pk1_30_30_30_0 vx1 77030036510319496 := approve _ lg mn tickets _ success 44111940539448568 qs92 credit amount
theorem total : totalFee pk1_30_30_30_0 77030036510319496 ≤ 80466501589249944 := by decide +kernel
end pk1_30_30_30_0_v
namespace pk1_30_30_4_0_v
private def lg : Ledger := ⟨vx1,vx18,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,8451243265,0,309106369],
vx0,
![0,197921139997,0,0],
![0,0,5264833274,0],
![0,0,0,2035850824],
![406937827771,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![123890027382,216078422241,147333686126,593867490],
![10908081897883,338608974493,0,0],
![35464604203566,110572945734,41693673839,0],
![0,400794190303,0,0],
![26577749408260,161759557615,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1264476174328,93416190272,15554623806,470108220]
  | some i => match i.val with
    | 1 => ![720380381581,55813734190,13372967289,223247468]
    | 3 => ![1385615162099,71120624035,21663180436,148911521]
    | 4 => ![1046758386099,69754696789,17440318509,152661752]
    | 5 => vx21
    | 7 => vx21
    | 9 => ![1372746013708,95003179186,22723640371,455588520]
    | 10 => vx21
    | 12 => ![2138320778138,111932389873,26454442059,300691280]
    | 13 => ![1264476174328,93416190272,15554623979,470108220]
    | 15 => ![1893749477818,107631554059,23406573799,340042660]
    | 16 => ![2571288096539,130169237418,32104473374,220454630]
    | 17 => ![1963540511615,105975566738,24276317139,355194540]
    | 18 => vx21
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt1,rt2,rt0,(170096628,1534000),rt2,rt585,rt1,rt586,rt587,(215733793,1188541),(127530057,2097560),rt1,(175993353,1484018),rt0,(135562441,1969923),(115906367,2320802),rt0,(54967743,5049072),(31748140,8841564),rt4,rt598,rt69,rt57] [rt53,rt53,rt53,rt53,rt53,rt53,rt645,rt645,rt53,rt53,(95446018,2849082),rt448,rt448,rt448,(96457854,2819742),rt448,rt448,rt448,(96457854,2819742),rt448,(47803403,5825154),(114615961,2348174),rt294,rt69,rt57],
quote90 11901 71119819265 6381185936 250671290 991188 177158180 1474367 [rt1,rt3,rt0,rt1,rt2,rt3,rt3,(160337629,1645478),rt3,rt2,(131844477,2025928),rt3,rt0,rt9,rt0,rt1,rt2,(163799429,1605933),rt6,(77680657,3535592),(43929247,6350617),rt0,rt2,rt647,rt648] [rt146,rt146,rt146,rt146,rt146,rt146,(111002952,2434345),(111002952,2434345),rt146,rt146,rt9,rt449,rt449,rt449,rt3,rt449,rt449,rt449,(136314651,1958592),rt449,(66144584,4173072),(119983721,2242493),(148890896,1776234),rt647,rt648],
quote90 11901 69753914440 6433738060 229477817 1110904 172676360 1511498 [rt0,rt1,rt0,rt2,rt0,(216847796,1182248),rt4,(131012197,2038464),rt0,(175186665,1490701),(107930810,2507617),rt4,rt3,rt0,rt0,rt1,(163044547,1614556),(139403701,1912060),(238916753,1057586),(66111172,4175152),(37724445,7417844),rt4,(220888989,1159421),rt649,rt650] [rt148,rt148,rt148,rt148,rt148,rt148,(90700730,3009261),(90700730,3009261),rt148,rt148,(116012429,2318765),rt450,rt450,rt450,(116012429,2318765),rt450,rt450,rt450,(116012429,2318765),rt450,(56801969,4883581),(117441214,2291324),(145998525,1812720),rt649,rt650],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt0,rt0,rt1,rt2,rt2,rt14,rt6,rt64,rt2,rt3,rt65,rt9,rt521,rt14,rt3,rt2,rt599,rt522,rt2,rt523,rt524,rt1,rt0,rt235,rt236] [rt10,rt10,rt10,rt10,rt10,rt10,rt81,rt81,rt10,rt14,rt130,rt52,rt52,rt52,rt130,rt52,rt52,rt52,rt130,rt52,rt525,rt6,rt526,rt235,rt236],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt0,rt2,rt0,rt4,rt3,rt0,rt228,rt64,rt1,rt107,rt65,rt0,rt521,rt3,rt0,rt0,rt599,rt522,rt0,rt523,rt524,rt1,rt1,rt235,rt236] [rt10,rt10,rt10,rt10,rt10,rt10,rt81,rt81,rt10,rt10,rt130,rt52,rt52,rt52,rt130,rt52,rt52,rt52,rt130,rt52,rt525,rt6,rt526,rt235,rt236],
quote90 11901 95002305360 5310361713 184261188 1415520 0 0 [rt1,rt2,rt1,rt3,rt1,rt2,rt0,rt2,rt0,(157244656,1680809),(96876912,2807591),rt2,(140976210,1888373),rt3,rt1,rt0,(189111273,1375338),(128126974,2086096),rt1,(76680694,3583039),(34856326,8041288),rt1,rt1,(143717840,1847075),(152452156,1735554)] [rt305,rt305,rt305,rt305,rt305,rt305,(85686815,3190849),(85686815,3190849),rt305,rt305,(108913507,2484179),rt451,rt451,rt451,(134559907,1985024),rt451,rt451,rt451,(134559907,1985024),rt451,(52483421,5293603),(115691137,2324936),(148640905,1779090),(143717840,1847075),(152452156,1735554)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt2,rt0,rt2,rt2,rt2,rt0,rt64,rt1,rt107,rt65,rt2,rt521,rt3,rt658,rt0,rt599,rt522,rt2,rt523,rt524,rt4,rt1,rt235,rt236] [rt10,rt10,rt10,rt10,rt10,rt10,rt81,rt81,rt10,rt10,rt130,rt52,rt52,rt52,rt130,rt52,rt52,rt52,rt130,rt52,rt525,rt6,rt526,rt235,rt236],
quote90 11901 111931553542 4183761355 202924386 1260898 0 0 [rt0,rt2,rt1,rt0,rt2,rt3,rt1,rt2,rt0,rt3,rt2,rt3,rt3,rt2,rt6,rt0,rt0,rt2,rt6,(86902067,3141271),(48874759,5697064),rt0,rt1,(145996946,1812744),(154011372,1717743)] [rt527,rt527,rt527,rt527,rt527,rt527,(127184754,2104192),(127184754,2104192),(160390078,1644879),rt2,rt6,rt452,rt452,rt452,rt2,rt452,rt452,rt452,rt6,rt452,(73591077,3738016),(121215190,2218842),(151196249,1749900),(145996946,1812744),(154011372,1717743)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt4,rt1,rt1,rt590,rt0,rt1,rt64,rt0,rt107,rt65,rt1,rt521,rt0,rt658,rt0,rt599,rt522,rt0,rt523,rt524,rt4,(217457755,1178803),rt235,rt236] [rt10,rt10,rt10,rt10,rt10,rt10,rt81,rt81,rt10,rt10,rt130,rt52,rt52,rt52,rt130,rt52,rt52,rt52,rt130,rt52,rt525,rt6,rt526,rt235,rt236],
quote90 11901 107630707558 3933486468 214739135 1194160 0 0 [rt1,rt0,rt0,rt3,rt3,rt1,rt6,(162545590,1620256),rt6,rt6,(133644977,1998806),rt1,rt2,rt2,rt2,rt9,rt0,(165636224,1584952),rt0,(78551743,3494259),(44396417,6284433),rt0,rt1,(145268861,1823711),(153513263,1723433)] [rt528,rt528,rt528,rt528,rt528,rt528,(112531541,2397888),(112531541,2397888),rt6,rt3,rt6,rt453,rt453,rt453,rt3,rt453,rt453,rt453,rt9,rt453,(66848006,4129276),(119811814,2245795),(149108668,1773747),(145268861,1823711),(153513263,1723433)],
quote90 0 130168452870 0 250671290 991188 0 0 [rt4,rt3,rt4,rt1,rt4,rt0,rt1,rt0,rt0,rt3,rt2,rt1,rt0,rt2,rt19,rt0,rt0,rt0,rt2,(102381605,2647971),(56802825,4883505),rt1,(234607858,1081926),(147285885,1794568),(154893179,1707670)] [rt529,rt529,rt529,rt529,rt529,rt529,(154348366,1713893),(154348366,1713893),rt2,rt2,(179660064,1453639),rt454,rt454,rt454,(179660064,1453639),rt454,rt454,rt454,rt0,rt454,(85528423,3197311),(126508822,2117174),(155066133,1705694),(147285885,1794568),(154893179,1707670)],
quote90 11901 105974711527 4774839120 222718435 1149086 0 0 [rt2,rt9,rt6,rt1,rt0,rt1,rt0,rt14,rt0,rt2,rt9,rt1,rt9,rt2,rt9,rt1,rt3,rt3,rt2,(80934602,3384723),(45674363,6103482),rt1,(226495779,1127749),(145476628,1820582),(153655404,1721809)] [rt600,rt600,rt600,rt3,rt600,rt600,rt6,rt6,(147280264,1794632),rt2,(142024699,1872579),rt455,rt455,rt455,(142024699,1872579),rt455,rt455,rt455,(142024699,1872579),rt455,(68772217,4009471),(119271459,2256173),(149704382,1766942),(145476628,1820582),(153655404,1721809)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt3,rt0,rt4,rt1,rt420,rt228,rt64,rt1,rt107,rt65,rt0,rt521,rt0,rt658,rt1,rt599,rt522,(206133178,1242773),rt523,rt524,rt4,rt1,rt235,rt236] [rt10,rt10,rt10,rt10,rt10,rt10,rt81,rt81,rt10,rt10,rt130,rt52,rt52,rt52,rt130,rt52,rt52,rt52,rt130,rt52,rt525,rt6,rt526,rt235,rt236],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt1,rt0,rt1,rt0,rt0,rt3,rt64,rt2,rt107,rt65,(223865089,1142609),rt521,rt2,rt658,rt2,rt6,rt522,rt0,rt523,rt524,(273864979,909667),rt1,rt235,rt236] [rt10,rt10,rt10,rt10,rt10,rt10,rt81,rt81,rt10,rt10,rt130,rt52,rt52,rt52,rt130,rt52,rt52,rt52,rt130,rt52,rt525,rt6,rt526,rt235,rt236]]
private theorem success : checkAll pk1_30_30_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164926323364162,35744810046688480,33758237152489020,46429477721703696,29430891856493364,41575704050935280,42854529035169416,49090698075501696⟩,⟨17164922027323658,30169296171163288,29232784448505372,39229479284094216,26241736521839264,35913139453529232,36603738214779448,43267461838218640⟩,⟨17164921695640090,26462585869739208,23953094307554804,32041167738475272,22316627219554352,30261803043393596,28560192267891960,35295777348552548⟩,⟨16891738477027938,24300337802365508,23953093722529736,30160219843933816,22316626634529284,28414087150498940,28560191682866892,33729361628490132⟩,⟨15925361031136592,23771145956933388,23168492515915176,29056214006831148,21887136660498332,27678019354290880,27530887229586460,32497464044516684⟩,⟨10793295795217812,23359060924415260,22263100516486744,28395579936762812,18363269366807068,27097223981443888,26240505366653624,31446385079324720⟩,⟨9364611442352728,19733292848509236,18986004042247520,26956565093643988,14892892230236390,25744980661866936,22812479908820360,29439712772209264⟩,⟨6709431759884045,17243836991723526,17860155045021714,25042881722966168,14892886687749330,23139462046051332,22812474366333300,27848553418698760⟩,⟨17239877404,10888436399639516,15630009295683396,23483071684406856,10650599192980780,19204783286817264,20151912191647580,26248337442733176⟩,⟨14463884056,9552431272755112,15630006519690048,22519502971146828,10650596416987432,18155187370475880,20151909415654232,25500307028569816⟩,⟨14339290108,9552431148161164,15630006395096100,22519502846552880,10650596292393484,18155187245881932,20151909291060284,25500306903975868⟩,⟨9661989780,8183024061197503,7925405137174777,21531843083554204,8736278122932264,17079349599724868,16661673598117260,24733573897551280⟩,⟨9559395960,8183023958603683,7925405034580957,16108419433788684,8320265236484040,16655714947677366,16245660711669038,24581110422862360⟩]
private theorem credit : claim92 pk1_30_30_4_0 mn introIndices startCap (flat92 51113568782719904) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_30_4_0 lg 51113568782719904 ≤ 88619971867137907 := by decide +kernel
theorem cert : Cert pk1_30_30_4_0 vx1 88619971867137907 := approve _ lg mn tickets _ success 51113568782719904 qs92 credit amount
theorem total : totalFee pk1_30_30_4_0 88619971867137907 ≤ 92056436946068355 := by decide +kernel
end pk1_30_30_4_0_v
namespace pk1_30_30_8_0_v
private def lg : Ledger := ⟨vx1,vx18,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx31,
vx0,
vx0,
vx0,
![0,105250608867,10216660011,1454832458],
![286832546512,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![130423756545,323780401742,6042571919,555745365],
![13675951589190,404585750048,171963123729,0],
![31413786104425,0,0,0],
![0,412642960777,0,0],
![26707074473191,162271217829,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1264476174328,93416142330,15554623769,470108334]
  | some i => match i.val with
    | 1 => ![720380386609,55813834745,13372967289,223247288]
    | 3 => ![1306015224098,69797899864,23206059989,162867634]
    | 4 => ![1011854520749,70096660186,17991128824,182126494]
    | 5 => vx22
    | 7 => vx22
    | 9 => ![1406093951137,93416142330,22302980261,470107566]
    | 10 => vx22
    | 12 => ![1960710457847,103943630895,27520715434,424524214]
    | 13 => vx22
    | 15 => ![1904241626668,102709876872,23266126314,428222394]
    | 16 => ![2430280834623,125181884886,35405033379,393780994]
    | 17 => ![2036170109568,100913332680,24935027359,419583574]
    | 18 => ![1264476174328,93416142330,15554623769,470108334]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt2,rt0,rt0,rt0,rt2,rt0,rt585,rt1,rt586,rt587,rt4,(118016014,2280285),rt4,rt1,rt1,rt2,(107259478,2523628),rt0,(68534391,4024278),rt141,rt4,rt1,rt29,rt23] [rt53,rt53,rt53,rt53,rt53,rt53,rt266,rt266,rt53,rt53,rt266,rt73,rt73,rt73,rt493,rt73,rt73,rt73,rt493,rt73,rt142,(138680750,1922950),(139055245,1917309),rt29,rt23],
quote90 11901 69797115542 6432075931 248856049 1001441 172818111 1510324 [rt2,rt0,rt1,rt1,rt1,rt9,rt1,rt2,rt1,rt9,(126226977,2122587),rt9,rt2,rt9,rt14,rt0,rt1,rt3,rt6,(95474372,2848260),rt591,rt1,rt0,(140798517,1891050),(150718339,1755359)] [rt79,rt79,rt79,rt79,rt79,rt79,rt494,rt494,rt79,rt79,rt494,rt115,rt115,rt115,rt6,rt115,rt115,rt115,rt6,rt115,rt592,(143990318,1842971),(145790240,1815858),(140798517,1891050),(150718339,1755359)],
quote90 11901 70095877648 6420581292 236725322 1069965 173798413 1502202 [rt2,rt1,rt3,rt0,rt1,(223178950,1146485),rt1,(134837269,1980846),rt2,rt0,(105467579,2566365),rt1,rt3,rt0,rt0,rt0,(200224528,1283266),(128243927,2083850),rt1,(81186890,3374431),(35005710,8005828),rt4,(215169790,1191727),(139922805,1904241),(150119233,1762203)] [rt306,rt306,rt306,rt306,rt306,rt306,(87786395,3110230),(87786395,3110230),rt306,rt306,(87786395,3110230),rt260,rt260,rt260,(104635112,2586220),rt260,rt260,rt260,(104635112,2586220),rt260,(71015300,3878665),(141323355,1883144),(142218369,1869662),(139922805,1904241),(150119233,1762203)],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt0,rt0,rt1,rt0,rt0,rt9,rt6,rt64,rt2,rt6,rt65,rt14,rt229,rt6,rt0,rt2,rt0,rt230,rt3,rt231,rt128,rt1,rt659,rt131,rt237] [rt10,rt10,rt10,rt10,rt10,rt10,rt40,rt40,rt10,rt10,rt40,rt31,rt31,rt31,rt80,rt31,rt31,rt31,rt80,rt31,rt129,rt131,rt530,rt131,rt237],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt3,rt1,rt0,rt4,rt0,rt2,rt228,rt64,rt1,rt107,rt65,rt2,rt229,rt2,rt1,rt2,rt619,rt230,rt1,rt231,rt128,rt1,rt659,rt131,rt237] [rt10,rt10,rt10,rt10,rt10,rt10,rt40,rt40,rt10,rt10,rt40,rt31,rt31,rt31,rt80,rt31,rt31,rt31,rt80,rt31,rt129,rt131,rt530,rt131,rt237],
quote90 11901 93415347954 5373838729 188737436 1378435 0 0 [rt0,rt0,rt1,rt0,rt2,rt0,rt0,(154881749,1707800),rt1,(161064593,1637174),(99230338,2739348),rt0,(134103805,1991895),rt1,rt0,rt2,(219727265,1165983),(121880953,2206056),rt1,(84773482,3228110),(33387354,8401028),rt4,(218160883,1174831),(139659693,1908204),(149939230,1764259)] [rt10,rt10,rt10,rt10,rt10,rt10,rt495,rt495,rt620,rt620,rt495,rt191,rt191,rt191,rt621,rt191,rt191,rt191,rt621,rt191,(67732176,4074226),(140522056,1895214),(144195359,1839882),(139659693,1908204),(149939230,1764259)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt2,rt3,rt0,rt1,rt420,rt3,rt64,(250880952,990451),rt107,rt65,rt1,rt229,rt4,(226063856,1130189),rt2,rt619,rt230,rt2,rt231,rt128,rt1,rt659,rt131,rt237] [rt10,rt10,rt10,rt10,rt10,rt10,rt40,rt40,rt10,rt10,rt40,rt31,rt31,rt31,rt80,rt31,rt31,rt31,rt80,rt31,rt129,rt131,rt530,rt131,rt237],
quote90 11901 103942787426 4534104259 202924386 1260898 0 0 [rt0,rt0,rt0,rt0,rt1,rt9,rt2,rt2,rt0,rt6,(138370531,1927623),rt3,rt2,rt9,rt9,rt0,rt1,(161810149,1628657),rt6,(103390014,2618731),(43542933,6410021),rt1,rt0,(141310780,1883333),(151068795,1751356)] [rt531,rt531,rt531,rt531,rt531,rt531,rt6,rt6,rt2,rt423,rt6,rt456,rt456,rt456,rt6,rt456,rt456,rt456,rt3,rt456,(88334573,3091238),(145550402,1819470),(147769150,1789048),(141310780,1883333),(151068795,1751356)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,(272888081,913100),rt0,rt4,rt590,rt3,rt228,rt64,rt4,rt107,rt65,rt4,rt229,rt1,rt1,rt0,rt0,rt230,rt3,rt231,rt128,rt4,rt659,rt131,rt237] [rt10,rt10,rt10,rt10,rt10,rt10,rt40,rt40,rt10,rt10,rt40,rt31,rt31,rt31,rt80,rt31,rt31,rt31,rt80,rt31,rt129,rt131,rt530,rt131,rt237],
quote90 11901 102709085939 4168559547 213450626 1201438 0 0 [rt0,rt1,rt0,rt1,rt0,rt0,rt9,(161570260,1631397),rt9,rt6,(134385428,1987652),rt0,rt2,rt6,rt0,rt109,rt0,(157744712,1675097),rt0,(91733604,2973476),(42508932,6569021),rt3,(219158962,1169193),(141142673,1885866),rt23] [rt3,rt3,rt3,rt3,rt3,rt3,(111856291,2413993),(111856291,2413993),rt6,rt6,(111856291,2413993),rt457,rt457,rt457,(128705008,2074994),rt457,rt457,rt457,(128705008,2074994),rt457,(86236917,3168407),(144855048,1829945),(144855048,1829945),(141142673,1885866),rt23],
quote90 0 125181093413 0 202924386 1260898 0 0 [rt4,rt0,rt0,rt0,rt19,rt1,rt0,(245868226,1018319),rt4,rt0,(171508879,1521171),rt4,rt1,rt4,rt1,rt2,rt0,(195616513,1321443),rt0,(124990884,2146327),(52141234,5330587),rt1,(231738140,1098136),(142708685,1862276),(152025150,1740431)] [rt110,rt110,rt110,rt110,rt110,rt110,rt593,rt593,rt110,rt110,rt3,rt192,rt192,rt192,rt2,rt192,rt192,rt192,(159604873,1653848),rt192,(105777753,2558968),(149807690,1765762),(153169368,1727361),(142708685,1862276),(152025150,1740431)],
quote90 11901 100912550513 4981743556 202924386 1260898 0 0 [rt6,rt9,rt3,rt0,rt0,rt2,rt0,rt14,rt0,rt2,rt9,rt1,rt6,rt1,rt3,rt3,rt6,rt3,rt2,(96305937,2824147),(44924675,6209634),rt0,(220888393,1159424),(141535422,1879949),rt23] [rt532,rt532,rt532,rt532,rt532,rt532,(119605856,2249750),(119605856,2249750),rt2,rt2,(119605856,2249750),rt458,rt458,rt458,(136454572,1956484),rt458,rt458,rt458,(136454572,1956484),rt458,(91137681,2994122),(145998131,1812726),(145998131,1812726),(141535422,1879949),rt23],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt2,rt4,rt4,rt3,rt3,rt228,rt64,rt1,rt3,rt65,rt4,rt229,rt19,(226063856,1130189),rt1,rt0,rt230,rt0,rt231,rt128,rt4,rt1,rt131,rt237] [rt10,rt10,rt10,rt10,rt10,rt10,rt40,rt40,rt10,rt10,rt40,rt31,rt31,rt31,rt80,rt31,rt31,rt31,rt80,rt31,rt129,rt131,rt530,rt131,rt237],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt1,rt1,rt2,rt1,rt2,rt0,rt64,rt4,rt107,rt65,rt0,rt229,rt1,rt1,rt0,rt0,rt230,rt2,rt231,rt128,rt4,rt1,rt131,rt237] [rt10,rt10,rt10,rt10,rt10,rt10,rt40,rt40,rt10,rt10,rt40,rt31,rt31,rt31,rt80,rt31,rt31,rt31,rt80,rt31,rt129,rt131,rt530,rt131,rt237]]
private theorem success : checkAll pk1_30_30_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164910290505166,35744794013829492,33758221119630028,46429461688844704,29430875823634376,41575688018076296,42854513002310424,49090682042642704⟩,⟨17164904574645954,30169278718485584,29232766995827668,39229461831416528,26241719069161560,35913122000851532,36603720762101744,43267444385540944⟩,⟨17164903759532966,26462567933632084,23953076371447676,32041149802368152,22316609283447228,30261785107286476,28560174331784832,35295759412445432⟩,⟨16891720496032892,24300319821370464,23953075741534684,30160201862938768,22316608653534236,28414069169503892,28560173701871840,33729343647495092⟩,⟨15925345810752856,23771130736549644,23168477295531432,29056198786447408,21887121440114592,27678004133907136,27530872009202712,32497448824132948⟩,⟨10793280918594796,23296916152415956,22263085639863764,28395565060139844,18363254490184088,27116325995705916,26240490490030632,31446370202701740⟩,⟨9364600321509620,19804287322381956,18985992921404404,26938802574121932,14892881109393268,25744969541023836,22812468787977244,29439701651366156⟩,⟨7406884472650085,17297784921899692,17685779740280694,25029382613872640,14892876986509720,23139452344811740,22812464665093696,27848543717459164⟩,⟨8102829620,10888427262591732,15630000158635600,23483062547359080,8896333641356996,19784752801119096,20151903054599788,26248328305685392⟩,⟨5860767448,9552422669638504,15629997916573428,22519494368030220,8896331399294824,18448748208165868,20151900812537624,25500298425453208⟩,⟨5739140508,9552422548011564,15629997794946480,22519494246403280,8896331277667884,18448748086538928,20151900690910692,25500298303826268⟩,⟨5529935540,8183019929143263,7925401005120537,21531838951499964,8736273990878024,17079345467670628,16661669466063020,24733569765497040⟩,⟨5426904472,8183019826112195,7925400902089469,16108415301297196,8320261103992552,16655710815185878,16245656579177550,24581106290370872⟩]
private theorem credit : claim92 pk1_30_30_8_0 mn introIndices startCap (flat92 51113571271878368) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_30_8_0 lg 51113571271878368 ≤ 86964510329796237 := by decide +kernel
theorem cert : Cert pk1_30_30_8_0 vx1 86964510329796237 := approve _ lg mn tickets _ success 51113571271878368 qs92 credit amount
theorem total : totalFee pk1_30_30_8_0 86964510329796237 ≤ 90400975408726685 := by decide +kernel
end pk1_30_30_8_0_v
namespace pk2_0_0_0_0_v
private def lg : Ledger := ⟨vx1,![3002692850831,98105984448,15840853138,171181102],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,7479828713,19875732702,0],
![0,154449441156,0,748032042],
vx0,
![2369358793010,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,231204716534,0],
![30693495357378,936671525067,0,836012599],
![642157666853,14814792806,0,0],
![26608011539466,320770885905,0,11099070],
![25122010101851,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx35
  | some i => match i.val with
    | 1 => ![720380539611,55813550442,13372966974,223247340]
    | 3 => ![1490270503611,70939488385,19634653005,202899316]
    | 4 => ![2147951303412,73128309031,25792810294,171842050]
    | 5 => vx36
    | 7 => vx36
    | 9 => ![3936198532455,156791858094,35675498332,386754532]
    | 10 => vx36
    | 12 => ![4084723368442,159230297415,32182660032,381406552]
    | 13 => vx35
    | 15 => ![3486888642444,150901882548,37566469963,422344915]
    | 16 => ![5512719527783,186147088209,43700814032,329985352]
    | 17 => ![4036198820442,158433618426,31791263232,404582742]
    | 18 => vx35
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt0,rt4,rt0,rt4,rt0,(202873690,1261318),rt2,rt0,rt4,rt1,rt1,rt2,rt0,rt0,rt2,rt4,rt3,(134491869,1986049),(111558485,2421096),rt19,(290460296,851338),(190634683,1362716),(181584738,1437694)] [rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt201,rt201,rt201,rt1,rt201,rt201,rt201,(229833710,1108894),rt201,(108719654,2488803),(191552274,1355114),(191982244,1351552),(190634683,1362716),(181584738,1437694)],
quote90 11901 70938654368 6388156114 250671290 991188 170456489 1529890 [rt0,rt2,rt2,rt1,rt1,rt0,rt0,rt1,rt0,rt3,rt0,rt6,rt1,rt9,rt6,rt1,rt1,rt2,rt6,(151647174,1744749),(125655937,2133554),rt4,rt1,(192926636,1343728),(183152742,1424703)] [rt125,rt125,rt125,rt125,rt125,rt125,rt125,rt125,rt2,rt2,rt125,rt151,rt151,rt151,rt3,rt151,rt151,rt151,rt1,rt151,rt151,(195759494,1320258),(196271070,1316020),(192926636,1343728),(183152742,1424703)],
quote90 11901 73127456281 6303943665 250671290 991188 183745657 1419791 [rt1,rt2,rt2,rt1,rt1,rt1,rt4,rt4,rt2,rt0,rt3,rt0,rt0,rt2,rt1,rt2,rt1,rt1,rt4,(168518837,1552023),(137698727,1937743),(473490122,445773),(303330600,806102),(194884544,1327507),(184492214,1413606)] [rt307,rt307,rt307,rt307,rt307,rt307,rt307,rt307,(194305270,1332306),(194305270,1332306),(194305270,1332306),rt308,rt308,rt308,(283688053,875141),rt308,rt308,rt308,(283688053,875141),rt308,rt308,(196368302,1315214),(200488986,1281075),(194884544,1327507),(184492214,1413606)],
quote90 11901 150900926971 3117429168 250671290 991188 0 0 [rt0,rt0,rt0,rt1,rt2,rt2,rt1,rt238,rt6,rt6,rt1,rt3,rt1,rt14,rt0,rt1,rt1,rt6,rt0,rt239,rt202,rt4,rt660,rt203,rt204] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt22,rt22,rt22,rt143,rt22,rt22,rt22,rt143,rt22,rt22,rt205,rt205,rt203,rt204],
quote90 11901 150900926971 2936134752 202924386 1260898 0 0 [rt2,rt3,rt3,rt19,rt3,rt4,rt2,rt238,rt1,rt0,rt1,rt0,rt1,rt0,rt1,rt2,rt0,rt4,rt0,rt239,rt202,rt19,rt660,rt203,rt204] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt22,rt22,rt22,rt1,rt22,rt22,rt22,rt143,rt22,rt22,rt205,rt205,rt203,rt204],
quote90 11901 156791053432 2838861632 327298078 721861 0 0 [rt0,rt3,rt0,rt0,rt0,rt1,rt0,(247746456,1007709),rt1,rt2,rt0,rt2,rt0,rt4,rt0,rt2,rt4,rt19,rt1,(152195097,1738490),(115461020,2329355),rt4,(297156335,827803),(191269154,1357460),(182018801,1434098)] [rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt152,rt152,rt152,(237873746,1063478),rt152,rt152,rt152,rt1,rt152,rt152,(192351201,1348495),(196408051,1314885),(191269154,1357460),(182018801,1434098)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt2,rt0,rt0,rt3,rt0,rt4,rt1,rt238,rt4,rt3,rt1,rt1,rt19,rt4,rt1,rt1,rt0,rt19,rt1,rt239,rt202,rt4,rt660,rt203,rt204] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt22,rt22,rt22,rt143,rt22,rt22,rt22,rt143,rt22,rt22,rt205,rt205,rt203,rt204],
quote90 11901 159229474035 2109537304 202924386 1260898 0 0 [rt2,rt2,rt0,rt2,rt1,rt2,rt0,(223490633,1144725),rt6,rt6,rt0,rt2,rt3,rt6,rt2,rt0,rt0,rt0,rt3,(142625676,1863527),(118180654,2277123),rt4,rt1,(191711310,1353797),(182321296,1431592)] [rt262,rt262,rt262,rt262,rt262,rt262,rt262,rt262,rt262,rt262,rt2,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt0,rt6,rt6,(193029440,1342876),(194015696,1334705),(191711310,1353797),(182321296,1431592)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt0,rt4,rt0,rt19,rt0,rt1,rt4,rt238,rt0,rt0,rt459,rt4,rt4,rt2,rt1,rt1,rt1,rt1,rt2,rt239,rt202,rt4,rt660,rt203,rt204] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt22,rt22,rt22,rt143,rt22,rt22,rt22,rt143,rt22,rt22,rt205,rt205,rt203,rt204],
quote90 11901 150900926971 1866756331 250671290 991188 0 0 [rt2,rt0,rt3,rt1,rt0,rt1,rt0,rt4,rt2,rt2,rt2,rt0,rt0,rt14,rt0,rt9,rt2,rt1,rt0,(157375842,1679310),rt202,rt0,rt4,rt203,rt204] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt3,rt22,rt22,rt22,rt0,rt22,rt22,rt22,rt1,rt22,rt22,rt205,(194063597,1334308),rt203,rt204],
quote90 0 186146126791 0 250671290 991188 0 0 [rt4,rt1,rt4,rt3,rt4,rt4,rt1,rt1,rt1,rt0,rt4,rt0,rt4,rt2,rt1,rt0,rt3,rt19,rt2,(174182264,1499022),(144328686,1837874),rt4,(305472725,798573),(195962438,1318577),(185229638,1407496)] [rt132,rt132,rt132,rt132,rt132,rt132,rt132,rt132,rt132,rt1,rt1,rt153,rt153,rt153,rt1,rt153,rt153,rt153,rt1,rt153,rt153,(200516214,1280850),(201904842,1269345),(195962438,1318577),(185229638,1407496)],
quote90 11901 158432817507 2630732135 250671290 991188 0 0 [rt6,rt9,rt9,rt3,rt0,rt1,rt0,(220772602,1160078),rt6,rt3,rt9,rt0,rt3,rt2,rt3,rt0,rt6,rt2,rt6,(141553357,1879679),(117292123,2294187),rt0,rt1,(191566853,1354994),(182222468,1432410)] [rt251,rt251,rt251,rt251,rt251,rt251,rt251,rt251,rt251,rt251,rt251,rt309,rt309,rt309,(241646198,1042168),rt309,rt309,rt309,(241646198,1042168),rt309,rt309,rt205,(193747616,1336926),(191566853,1354994),(182222468,1432410)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt3,rt1,rt1,rt1,rt3,rt4,rt1,rt238,rt1,rt2,rt459,rt19,rt1,rt4,rt0,rt19,rt0,rt0,rt0,rt239,rt202,rt19,rt1,rt203,rt204] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt22,rt22,rt22,rt143,rt22,rt22,rt22,rt1,rt22,rt22,rt205,rt205,rt203,rt204],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt3,rt0,rt1,rt2,rt1,rt4,rt4,rt238,rt1,rt3,rt459,rt0,rt1,rt0,rt0,rt0,rt2,rt1,rt0,rt239,rt202,rt4,rt4,rt203,rt204] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt22,rt22,rt22,rt143,rt22,rt22,rt22,rt143,rt22,rt22,rt205,rt205,rt203,rt204]]
private theorem success : checkAll pk2_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨50080685706047416,68660569429371720,66673996535172264,79345237104386928,62346651239176608,74491463433618528,75770288417852656,82006457458184944⟩,⟨50080679073369352,63085053217208976,62148541494551056,72145236330139904,59157493567884952,68828896499574928,69519495260825128,76183218884264320⟩,⟨39515622733745032,50877892650763224,56868841642837408,64956915073757888,49295635762596624,62154328897732952,61475939603174560,68211524683835184⟩,⟨31996342781857024,48235492221688152,55986398702077960,63075955687961352,49295623686316480,59163923069095512,61475927526894416,66645097472517680⟩,⟨30251675157428796,47075541312659208,53320825269837800,60847990898803480,47512884672387808,57645926338015416,59636711377289264,65081656519818736⟩,⟨26523256668438096,45746361465939064,50437181033004920,59126434227753704,41934480350084808,54837749349324520,57136097754421760,63507862140137496⟩,⟨14098520107268734,42231706416419936,43604626732028680,55303551813278096,36533429937719512,51035327667803344,50630857006103544,59683122395403872⟩,⟨11984079010097238,35477118206025564,43591220730695968,52494718629629376,35526919007064892,47553519699003232,50630856650820064,57509734312619384⟩,⟨1140099630055479,15604211727995102,37269790059539360,49091196217871752,21821614991911308,38177344408926584,45621552038206632,54282471208053992⟩,⟨1140095848471975,13829470265682812,37269786277955856,47640713153057280,21821611210327804,36170502662065128,45621548256623128,53219777957777568⟩,⟨1140095698582775,13829470115793612,37269786128066656,47640713003168080,21821611060438604,36170502512175928,45621548106733928,53219777807888368⟩,⟨21155739336,12010363602161692,18784981052837004,46153971346971432,21821610669553692,34113493206881120,40606570566651368,52130520711593192⟩,⟨21055088856,12010363501511212,18784980952186524,30795323398608880,20782487258721576,33060963125053528,39567447155819248,51845923022151200⟩]
private theorem credit : claim92 pk2_0_0_0_0 mn introIndices startCap (flat92 84029294009146848) qs92 = true := by decide +kernel
private theorem amount : price pk2_0_0_0_0 lg 84029294009146848 ≤ 158775771175307443 := by decide +kernel
theorem cert : Cert pk2_0_0_0_0 vx1 158775771175307443 := approve _ lg mn tickets _ success 84029294009146848 qs92 credit amount
theorem total : totalFee pk2_0_0_0_0 158775771175307443 ≤ 162399301610601938 := by decide +kernel
end pk2_0_0_0_0_v
namespace pk2_12_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,158343838],
![0,9435878168,1651183765,0],
![0,158498205104,0,1515568235],
vx37,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,69156709910,206057998896,0],
![76995965276937,1197095680464,0,285895011],
vx0,
![0,0,0,1648],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx7
  | some i => match i.val with
    | 1 => ![720380378870,55813541633,13372966706,223247662]
    | 3 => vx38
    | 4 => ![1073239900602,68528737533,17022420518,181560282]
    | 5 => vx7
    | 7 => vx7
    | 9 => ![2580960863430,136565292670,29628438757,447036002]
    | 10 => vx7
    | 12 => ![3601565078257,155504970142,36476190239,327312919]
    | 13 => vx7
    | 15 => ![3233116480266,145626938080,32691562987,374080911]
    | 16 => vx39
    | 17 => ![3426670387257,145626945386,33982292990,374080418]
    | 18 => vx7
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt0,rt3,rt2,rt4,rt0,rt206,rt0,rt2,rt252,rt2,rt2,rt3,rt1,rt1,(186327591,1398400),rt0,rt0,(75551968,3636597),(49203581,5658017),rt19,rt1,rt533,rt534] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt117,rt117,rt117,rt535,rt117,rt117,rt117,rt535,rt117,(61065039,4532027),rt536,rt536,rt533,rt534],
quote90 11901 71742963012 6357210965 250671290 991188 179202845 1457427 [rt2,rt1,rt0,rt2,rt1,rt2,rt1,(231107334,1101700),rt1,rt3,rt1,rt6,rt1,rt6,rt14,rt0,rt0,rt0,rt6,(95700350,2841707),(62268977,4441229),rt0,(249729081,996510),rt537,rt538] [rt82,rt82,rt82,rt82,rt82,rt82,rt82,rt82,rt3,rt2,rt9,rt83,rt83,rt83,rt3,rt83,rt83,rt83,rt6,rt83,rt83,rt539,rt539,rt537,rt538],
quote90 11901 68527953159 6480905966 202924386 1260898 168538756 1551796 [rt0,rt0,rt4,rt0,rt19,rt4,rt1,rt1,rt3,rt0,rt0,rt2,rt0,rt2,rt0,rt0,rt2,rt2,rt0,(85550471,3196412),(55664790,4983933),rt1,(245890008,1018196),rt540,rt541] [rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt84,rt84,rt84,rt542,rt84,rt84,rt84,rt542,rt84,rt84,rt543,rt543,rt540,rt541],
quote90 11901 134544546632 3767153075 202924386 1260898 0 0 [rt1,rt2,rt0,rt0,rt0,rt2,rt2,rt36,rt3,rt9,rt74,rt9,rt1,rt6,rt0,rt3,(178282247,1465054),rt3,rt2,rt133,rt134,rt2,rt85,rt32,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt5,rt6,rt15,rt15,rt15,rt9,rt15,rt15,rt15,rt61,rt15,rt15,rt33,rt33,rt32,rt30],
quote90 11901 134544546632 3604922226 202924386 1260898 0 0 [rt2,rt3,rt0,rt1,rt3,rt4,rt0,rt36,rt2,rt2,rt0,rt1,rt1,rt1,rt1,rt2,rt2,rt269,rt2,rt133,rt134,rt1,rt1,rt32,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt15,rt15,rt15,rt61,rt15,rt15,rt15,rt61,rt15,rt15,rt33,rt33,rt32,rt30],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt0,rt1,rt0,rt0,rt0,rt4,rt2,rt601,rt4,rt2,rt0,rt1,rt0,rt4,rt4,rt1,rt1,(193754011,1336873),(309699172,783718),(85697540,3190412),(49279337,5649021),rt4,(245945635,1017882),rt544,rt545] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt86,rt86,rt86,rt546,rt86,rt86,rt86,rt546,rt86,rt86,rt547,rt547,rt544,rt545],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt3,rt2,rt2,rt0,rt270,rt0,rt36,rt4,rt2,rt0,rt1,rt0,rt19,rt548,rt2,rt0,rt269,rt0,rt133,rt134,rt4,rt1,rt32,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt15,rt15,rt15,rt61,rt15,rt15,rt15,rt61,rt15,rt15,rt33,rt33,rt32,rt30],
quote90 11901 155504188959 2272907613 250671290 991188 0 0 [rt1,rt1,rt1,rt0,rt0,rt2,rt1,rt4,rt1,rt6,rt3,rt109,rt3,rt2,rt2,rt3,rt0,rt0,rt3,(104458503,2590432),(67967614,4059567),rt0,rt4,rt661,rt662] [rt154,rt154,rt154,rt154,rt154,rt154,rt154,rt154,rt6,rt6,rt3,rt155,rt155,rt155,rt6,rt155,rt155,rt155,rt9,rt155,rt155,rt663,rt663,rt661,rt662],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt4,rt0,rt1,rt0,rt1,rt1,rt36,rt4,rt0,rt74,(283717999,875036),rt0,rt4,rt1,rt1,rt0,rt3,rt1,rt133,rt134,rt0,rt85,rt32,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt15,rt15,rt15,rt61,rt15,rt15,rt15,rt61,rt15,rt15,rt33,rt33,rt32,rt30],
quote90 11901 145626153843 2118697106 299922523 818080 0 0 [rt1,rt2,rt0,rt2,rt0,rt0,rt0,(227024682,1124762),rt14,rt3,rt1,rt1,rt0,rt6,rt0,rt2,rt0,rt1,rt3,(94089660,2891849),(61220955,4519697),rt0,(249119857,999951),(164445781,1598550),rt664] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt602,rt602,rt156,rt156,rt156,rt2,rt156,rt156,rt156,rt2,rt156,rt156,rt665,rt665,(164445781,1598550),rt664],
quote90 0 184455011816 0 202924386 1260898 0 0 [rt4,rt3,rt1,rt1,rt4,rt4,rt1,rt4,rt1,rt2,rt2,rt1,rt0,rt0,rt1,rt4,rt3,rt0,rt1,(129248467,2065032),(84097616,3255683),rt4,(262418265,949900),rt549,rt550] [rt77,rt77,rt77,rt77,rt77,rt77,rt77,rt77,rt1,rt77,rt0,rt87,rt87,rt87,rt1,rt87,rt87,rt87,rt2,rt87,rt87,rt551,rt551,rt549,rt550],
quote90 11901 145626153843 3154175681 311764086 776460 0 0 [rt9,rt3,rt9,rt6,rt2,rt0,rt2,(235988087,1074129),rt0,rt0,rt9,rt0,rt6,rt0,rt9,rt2,rt2,rt6,rt2,(97625908,2785872),(64765117,4265448),rt4,(250457401,992396),(165541875,1586029),(164018162,1603435)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt3,(165747811,1583677),(165747811,1583677),rt460,rt460,rt460,rt0,rt460,rt460,rt460,(171082162,1524706),rt460,(80377979,3407605),(165541974,1586028),(165541974,1586028),(165541875,1586029),(164018162,1603435)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt0,rt0,rt1,rt0,rt4,rt1,rt36,rt19,rt0,rt0,(283717999,875036),rt1,rt4,rt548,rt0,rt3,rt0,rt3,rt133,rt134,rt4,rt1,rt32,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt15,rt15,rt15,rt61,rt15,rt15,rt15,rt61,rt15,rt15,rt33,rt33,rt32,rt30],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt1,rt1,rt1,rt4,rt1,rt1,rt36,rt1,rt0,rt74,rt3,rt0,rt1,rt1,rt4,rt0,rt269,rt3,rt133,rt134,rt4,rt85,rt32,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt15,rt15,rt15,rt61,rt15,rt15,rt15,rt61,rt15,rt15,rt33,rt33,rt32,rt30]]
private theorem success : checkAll pk2_12_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨39421778127957480,58001661851281808,56015088957082344,68686329526297008,51687743661086688,63832555855528600,65111380839762736,71347549880095024⟩,⟨39421777404591408,52426151548431040,51489639825773128,61486334661361976,48498591899107016,58169994830796984,58860593592047192,65524317215486384⟩,⟨35264924442193708,45300433978810016,46209949855256904,54298023286177376,44573482767256456,52518658591095696,50817047815594040,57552632896254672⟩,⟨28243099314964936,42966590947018704,46209946250585656,52417072371989736,41900693269269536,50670939678554856,50817044210922792,55986214156546064⟩,⟨26675070784947892,41914909494379096,44213626445484096,50856059047410464,40358604134121816,49463805703744248,49418959695401456,54701978286430192⟩,⟨20370518542647220,41444887280889944,42021306806455952,49738415171820424,35044848393252928,46112509575694992,47483196060790072,53494797383375264⟩,⟨18327327185224660,31026109135901660,35835366150853312,47368834622754440,30496859260747004,43839051899110560,42024907139487488,50440456668267008⟩,⟨16535032399453824,27977215991829368,33944244043688496,44599725367525768,29598846417914924,40635680198320984,42024905699190792,48419938674440496⟩,⟨8778164544,14913734624739806,30462401003189060,41275222780733984,17556482183691726,32808874088713516,37794060029726568,45788497135481376⟩,⟨7797343528,13083828632069066,30462400022368044,39948495201441200,17556481202870710,30937413978441976,37794059048905552,44807583626346888⟩,⟨7531707982,13083828366433520,30462399756732496,39948494935805656,17556480937235164,30937413712806432,37794058783270008,44807583360711344⟩,⟨6923149400,11208175120728970,15382865148125234,38588599563813512,17556480328676582,29019167496561056,32939338553652420,43802147410631448⟩,⟨6820583984,11208175018163554,15382865045559818,26591033243139388,16720457682990822,28171024899908396,32103315907966660,43553883124884224⟩]
private theorem credit : claim92 pk2_12_0_0_0 mn introIndices startCap (flat92 73370383908798064) qs92 = true := by decide +kernel
private theorem amount : price pk2_12_0_0_0 lg 73370383908798064 ≤ 123782928284931826 := by decide +kernel
theorem cert : Cert pk2_12_0_0_0 vx1 123782928284931826 := approve _ lg mn tickets _ success 73370383908798064 qs92 credit amount
theorem total : totalFee pk2_12_0_0_0 123782928284931826 ≤ 127406458720226321 := by decide +kernel
end pk2_12_0_0_0_v
namespace pk2_12_12_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,8577355487,0,127957222],
![0,10253355687,688090269,1752296095],
![0,133743705387,0,0],
![18202020611,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1281612057084,4301293330,0],
![74871296708582,0,191032218013,196641072],
vx0,
vx0,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx8
  | some i => match i.val with
    | 1 => ![720380425973,55813535393,13372966795,223247489]
    | 3 => ![1385128167495,71114331201,21672617157,148928863]
    | 4 => ![1046209498973,69780839626,17448981062,176688089]
    | 5 => vx8
    | 7 => vx8
    | 9 => ![2085257297479,124746916924,25525445085,485656194]
    | 10 => vx8
    | 12 => ![2921547055807,139062562730,35947362696,374080418]
    | 13 => vx8
    | 15 => ![2591961971953,139062562730,31840044231,396693894]
    | 16 => ![3829564648807,185361150074,47263158809,236387954]
    | 17 => ![3094409694199,130485217244,33800299937,429887234]
    | 18 => vx8
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt1,rt0,rt2,rt4,rt3,rt253,rt4,rt0,rt310,rt1,(156186146,1692900),rt1,rt3,rt1,rt2,(141950605,1873695),rt2,(67276545,4102594),(36103674,7758649),rt0,(227864650,1120017),rt666,rt667] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt207,rt207,rt207,rt668,rt207,rt207,rt207,rt668,rt207,(54361563,5108424),rt669,rt669,rt666,rt667],
quote90 11901 71113537241 6381427632 254193488 978808 177137567 1474538 [rt2,rt2,rt3,rt1,rt1,rt0,rt0,(223385494,1145318),rt1,rt6,(184773441,1411276),rt3,(208843606,1227462),rt9,rt6,rt0,rt0,rt2,rt6,(90015313,3033008),(48275867,5768182),rt2,(236465324,1071434),rt670,rt671] [rt157,rt157,rt157,rt157,rt157,rt157,rt157,rt157,rt9,rt9,rt14,rt158,rt158,rt158,rt14,rt158,rt158,rt158,rt3,rt158,rt158,rt672,rt672,rt670,rt671],
quote90 11901 69780054000 6432732361 202924386 1260898 172762129 1510788 [rt0,rt0,rt1,rt0,rt4,rt4,rt1,(194054688,1334382),rt2,rt1,(160855393,1639563),rt0,rt0,rt0,rt1,rt0,rt0,rt2,rt1,(78443708,3499385),(42069928,6638077),rt1,(232088499,1096157),rt673,rt674] [rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt159,rt159,rt159,rt675,rt159,rt159,rt159,rt675,rt159,rt159,rt676,rt676,rt673,rt674],
quote90 11901 123366550277 4211176221 202924386 1260898 0 0 [rt2,rt0,rt0,rt2,rt0,rt1,rt0,rt44,rt6,rt2,rt6,rt3,rt268,rt6,rt0,rt3,rt278,rt226,rt0,rt189,rt190,rt1,rt0,rt38,rt37] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt9,rt8,rt21,rt21,rt21,rt72,rt21,rt21,rt21,rt14,rt21,rt21,rt39,rt39,rt38,rt37],
quote90 11901 123366550277 4061973469 211850218 1210478 0 0 [rt1,rt0,rt0,rt4,rt2,rt0,rt0,rt44,rt3,rt0,rt49,rt2,rt268,rt1,rt0,rt1,rt3,rt226,rt0,rt189,rt190,rt4,rt160,rt38,rt37] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt21,rt21,rt21,rt72,rt21,rt21,rt21,rt72,rt21,rt21,rt39,rt39,rt38,rt37],
quote90 11901 124746126335 4120632867 234178324 1084352 0 0 [rt2,rt0,rt2,rt0,rt1,rt1,rt2,(177259976,1473524),rt3,rt2,rt2,rt0,rt2,rt0,rt1,rt1,(177118447,1474696),(151436954,1747150),rt1,(71817849,3834842),(38516429,7264744),rt1,rt1,rt677,rt678] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt552,rt552,rt552,rt161,rt161,rt161,rt679,rt161,rt161,rt161,rt679,rt161,rt161,rt680,rt680,rt677,rt678],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt1,rt0,rt0,rt2,rt4,rt0,rt44,rt4,rt1,rt49,rt0,rt2,rt1,(208594452,1228869),rt0,rt278,rt226,rt0,rt189,rt190,rt1,rt160,rt38,rt37] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt21,rt21,rt21,rt72,rt21,rt21,rt21,rt72,rt21,rt21,rt39,rt39,rt38,rt37],
quote90 11901 139061779088 2993980372 250671290 991188 0 0 [rt0,rt0,rt1,rt3,rt0,rt0,rt1,rt1,rt2,rt6,(206178333,1242517),rt9,rt6,rt6,rt3,rt1,rt0,rt2,rt9,(100371047,2706271),(53829725,5160497),rt2,(240382259,1049308),(158882621,1662098),(158474634,1666759)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt6,rt3,rt14,rt311,rt311,rt311,rt3,rt311,rt311,rt311,rt14,rt311,rt311,(158882720,1662097),(158882720,1662097),(158882621,1662098),(158474634,1666759)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt4,rt0,rt1,rt2,rt4,rt1,rt44,rt4,rt1,rt49,rt4,rt268,rt4,rt0,rt0,rt2,rt226,rt0,rt189,rt190,rt4,rt160,rt38,rt37] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt21,rt21,rt21,rt72,rt21,rt21,rt21,rt72,rt21,rt21,rt39,rt39,rt38,rt37],
quote90 11901 139061779088 2432233559 250671290 991188 0 0 [rt2,rt0,rt0,rt0,rt0,rt0,rt1,rt1,rt3,rt6,rt3,rt1,rt1,rt6,rt0,rt6,rt1,rt3,rt1,(89118121,3064091),(47794696,5826286),rt1,(236125971,1073351),(156069389,1694234),(157803381,1674427)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,(152253404,1737824),(152253404,1737824),(152253404,1737824),rt312,rt312,rt312,(153322601,1725611),rt312,rt312,rt312,(153322601,1725611),rt312,rt312,(156069488,1694233),(156069488,1694233),(156069389,1694234),(157803381,1674427)],
quote90 0 185360355008 0 202924386 1260898 0 0 [rt1,rt0,rt1,rt0,rt1,rt1,rt2,rt1,rt1,rt2,rt4,rt1,rt0,rt4,rt2,rt2,rt2,rt2,rt2,(131373229,2033026),(70456429,3909182),rt0,rt4,(166633166,1573564),(160323957,1645634)] [rt313,rt313,rt313,rt313,rt313,rt313,rt313,rt313,rt0,rt1,rt2,rt314,rt314,rt314,rt0,rt314,rt314,rt314,rt1,rt314,rt314,(166633265,1573562),(166633265,1573562),(166633166,1573564),(160323957,1645634)],
quote90 11901 130484423601 3773059817 250671290 991188 0 0 [rt14,rt2,rt3,rt6,rt1,rt0,rt0,rt0,rt1,rt2,rt3,rt0,rt3,rt1,rt2,rt0,rt9,rt3,rt3,(94488684,2878025),(56995013,4866546),rt0,rt1,(157412030,1678897),(158826696,1662737)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,(165809485,1582972),(165809485,1582972),rt461,rt461,rt461,rt2,rt461,rt461,rt461,(165809485,1582972),rt461,(85817802,3185506),(157412129,1678896),(157412129,1678896),(157412030,1678897),(158826696,1662737)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt0,rt0,rt19,rt0,rt1,rt0,rt44,rt4,rt0,rt49,rt4,rt2,rt4,(208594452,1228869),rt1,rt278,rt226,rt2,rt189,rt190,rt4,rt1,rt38,rt37] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt21,rt21,rt21,rt72,rt21,rt21,rt21,rt72,rt21,rt21,rt39,rt39,rt38,rt37],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt2,rt0,rt2,rt4,rt1,rt4,rt44,rt1,rt2,rt49,rt4,rt268,(312891677,772497),rt1,rt2,rt278,rt226,rt1,rt189,rt190,rt1,rt160,rt38,rt37] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt21,rt21,rt21,rt72,rt21,rt21,rt21,rt72,rt21,rt21,rt39,rt39,rt38,rt37]]
private theorem success : checkAll pk2_12_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33350570026554012,51930453749878336,49943880855678872,62615121424893544,45616535559683216,57761347754125128,59040172738359264,65276341778691552⟩,⟨33350567860865164,46354942004704792,45418430282046880,55415125117635728,42427382355380768,52098785287070744,52789384048320944,59453107671760144⟩,⟨31768485987559100,41045832591430928,40138740190184264,48226813621104736,38502273102183808,46447448926023056,44745838150521424,51481423231182024⟩,⟨26172701574244468,38888308263332448,40138738328102488,46345864449506576,37649343531680560,44599731756071696,44745836288439648,49915006234062896⟩,⟨24696675539797432,37980048841954984,38586954665834384,45022224535550000,36093560314509864,43665900452769272,43526538294339192,48661138819175184⟩,⟨17591941280315470,37500832823110896,36850669623505656,44141952422276528,31080387821213080,41297115885463472,41860653552750440,47537402916733200⟩,⟨15684564433745064,27633273985712364,31348175207568752,42244489076060912,26997207146678264,39497826436109176,37031776598024624,44928586905984032⟩,⟨14784902654758142,24764468951146224,29443759568530132,39628357131000464,26270030804843340,36496511604436392,37031775954723360,43032615489443096⟩,⟨5832437824,14233352909992296,26511987827419556,36655579136673432,15122434522039454,29671952900775052,33270303731973552,40750429889198624⟩,⟨4655547512,12486928778800822,26511986650529244,35410965529199820,15122433345149142,27886734744898776,33270302555083240,39832621821851248⟩,⟨4470487766,12486928593741076,26511986465469496,35410965344140072,15122433160089396,27886734559839032,33270302370023496,39832621636791504⟩,⟨3612969592,10696844208064212,13339910322069670,34135236745274024,15122432302571222,26056886298860244,28462339011671304,38891868716554832⟩,⟨3510405680,10696844105500300,13339910219505758,24036750814600376,14402316548121518,25325455620544136,27742223257221596,38665362329644216⟩]
private theorem credit : claim92 pk2_12_12_0_0 mn introIndices startCap (flat92 67299174437703328) qs92 = true := by decide +kernel
private theorem amount : price pk2_12_12_0_0 lg 67299174437703328 ≤ 112052884009877349 := by decide +kernel
theorem cert : Cert pk2_12_12_0_0 vx1 112052884009877349 := approve _ lg mn tickets _ success 67299174437703328 qs92 credit amount
theorem total : totalFee pk2_12_12_0_0 112052884009877349 ≤ 115676414445171844 := by decide +kernel
end pk2_12_12_0_0_v
namespace pk2_12_12_12_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,16216157569,540076208,167318016],
vx0,
vx0,
![10247365586,108587896322,0,1904713135],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![331300261463,314147112087,181378510663,137047673],
![27102681009073,545757958597,0,37639426],
![44694131157732,0,0,2174],
![0,449477349071,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx23
  | some i => match i.val with
    | 1 => ![720380386672,55813538277,13372967002,223248023]
    | 3 => ![1305883058491,70091786353,23208621907,151736289]
    | 4 => ![1005908746935,69785424526,18084955089,152577417]
    | 5 => vx23
    | 7 => vx23
    | 9 => ![1328604276631,108586635130,24158996317,556381394]
    | 10 => ![1278710298670,108586673748,21102182177,556381642]
    | 12 => ![2116849261146,131113373950,35174942597,374080514]
    | 13 => vx23
    | 15 => ![1900913987963,127419946594,31549286697,395193433]
    | 16 => ![3000688541146,189088629780,50015040337,220968706]
    | 17 => ![2207724067391,120678214284,32048770202,435300018]
    | 18 => ![1278710298670,108586673748,21102182177,556381642]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt1,rt1,rt0,rt315,rt2,rt263,rt0,rt3,rt316,(235660985,1075977),(103420006,2617861),rt1,(192249747,1349336),rt1,(148084259,1785448),(93993820,2895170),rt1,(60045082,4612688),(29972797,9373126),rt1,(210668293,1217155),rt681,rt682] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt208,rt208,rt208,rt683,rt208,rt208,rt208,rt683,rt208,(60805141,4552581),rt684,rt684,rt681,rt682],
quote90 11901 70090998062 6420769030 250076117 994550 173782402 1502335 [rt1,rt0,rt2,rt1,rt1,rt0,rt0,rt1,rt1,rt9,rt3,rt9,(149800112,1765848),rt3,rt3,rt1,rt3,(136146624,1961123),rt3,(86992083,3137750),(40693929,6867112),rt0,rt1,rt685,rt686] [rt162,rt162,rt162,rt162,rt162,rt162,rt162,rt162,rt6,rt3,rt6,rt209,rt209,rt209,rt2,rt209,rt209,rt209,rt3,rt209,(82554861,3318622),rt687,rt687,rt685,rt686],
quote90 11901 69784640740 6432555890 237959878 1062991 172777179 1510663 [rt0,rt0,rt2,rt2,rt1,(247085834,1011441),rt1,(181169299,1441136),rt0,(181083066,1441850),(111563526,2420975),rt2,(126037906,2126218),rt3,rt0,rt3,rt2,(114550218,2349742),rt4,(72954639,3772768),(35201105,7959446),rt1,(215551182,1189573),rt688,rt689] [rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt210,rt210,rt210,rt690,rt210,rt210,rt210,rt690,rt210,(71411693,3857020),rt691,rt691,rt688,rt689],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt1,rt2,rt1,rt1,rt0,rt0,rt0,rt47,rt9,rt6,rt48,rt6,rt196,rt3,rt0,rt1,rt219,rt197,rt0,rt198,rt141,rt0,rt78,rt29,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt25,rt25,rt25,rt68,rt25,rt25,rt25,rt68,rt25,rt142,rt34,rt34,rt29,rt23],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt0,rt1,rt0,rt4,rt2,rt54,rt2,rt47,rt1,rt58,rt48,rt1,rt196,rt0,rt2,rt0,rt3,rt197,rt0,rt198,rt141,rt4,rt78,rt29,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt25,rt25,rt25,rt68,rt25,rt25,rt25,rt68,rt25,rt142,rt34,rt34,rt29,rt23],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt2,rt1,rt1,rt1,rt1,rt1,rt4,rt317,rt3,rt318,rt319,rt1,(106056054,2552330),rt0,rt2,rt4,(166885588,1570680),(96389606,2821721),(229964210,1108157),(67043145,4117126),(30582140,9183980),rt0,(213551813,1200866),rt692,rt693] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt88,rt88,rt88,rt211,rt211,rt211,rt694,rt211,rt211,rt211,rt694,rt211,(62041303,4457262),rt695,rt695,rt692,rt693],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt1,rt1,rt0,rt3,rt54,rt0,rt47,rt1,rt58,rt48,rt2,rt196,rt0,rt261,rt0,rt219,rt197,rt0,rt198,rt141,rt4,rt1,rt29,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt25,rt25,rt25,rt68,rt25,rt25,rt25,rt68,rt25,rt142,rt34,rt34,rt29,rt23],
quote90 11901 131112591028 3342587602 202924386 1260898 0 0 [rt2,rt2,rt0,rt0,rt1,rt3,rt2,(244270373,1027345),rt0,rt2,(149389485,1770539),rt9,rt6,rt6,rt9,rt0,rt2,(153138688,1727711),rt3,(97849309,2779394),(45015685,6196747),rt0,rt1,(148693967,1778484),(151232604,1749485)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt6,rt9,rt2,rt462,rt462,rt462,rt2,rt462,rt462,rt462,rt2,rt462,(91322311,2987726),(148694066,1778483),(148694066,1778483),(148693967,1778484),(151232604,1749485)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt4,rt2,rt1,rt0,rt54,rt4,rt47,rt1,rt58,rt48,rt0,rt196,rt0,rt261,rt2,rt219,rt197,rt0,rt198,rt141,rt19,rt78,rt29,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt25,rt25,rt25,rt68,rt25,rt25,rt25,rt68,rt25,rt142,rt34,rt34,rt29,rt23],
quote90 11901 127419155824 2988324115 250671290 991188 0 0 [rt2,rt3,rt2,rt1,rt2,rt0,rt0,rt1,rt3,rt6,(134150596,1991190),rt1,(151391106,1747674),rt3,rt2,rt2,rt2,(137592607,1939341),rt0,(87916007,3105740),(41061700,6805897),rt2,(221210145,1157606),rt696,rt697] [rt163,rt163,rt163,rt163,rt163,rt163,rt163,rt163,rt2,rt6,rt6,rt212,rt212,rt212,rt3,rt212,rt212,rt212,rt6,rt212,(83300950,3288184),rt698,rt698,rt696,rt697],
quote90 0 189087842158 0 250671290 991188 0 0 [rt19,rt1,rt4,rt0,rt4,rt4,rt0,rt1,rt0,rt0,rt1,rt1,rt0,rt2,rt1,rt1,rt3,rt0,rt1,(138507112,1925566),(61199664,4521381),rt4,(240345641,1049515),rt699,rt700] [rt126,rt126,rt126,rt126,rt126,rt126,rt126,rt126,rt126,rt1,rt1,rt213,rt213,rt213,rt1,rt213,rt213,rt213,rt1,rt213,(124154386,2162392),rt701,rt701,rt699,rt700],
quote90 11901 120677375565 4173900827 202924386 1260898 0 0 [rt9,rt3,rt6,rt2,rt3,rt1,rt0,(222495226,1150347),rt0,rt1,rt6,rt1,rt6,rt0,rt9,rt2,rt14,rt3,rt3,(89284455,3058329),(46679697,5971148),rt1,(221727744,1154683),(146552753,1804372),(151417685,1747371)] [rt320,rt320,rt320,rt320,rt320,rt320,rt320,rt320,(156677084,1687292),rt2,(156677084,1687292),rt463,rt463,rt463,rt2,rt463,rt463,rt463,(156677084,1687292),rt463,rt14,(146552852,1804370),(146552852,1804370),(146552753,1804372),(151417685,1747371)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt2,rt2,rt0,rt4,rt0,rt54,rt0,rt47,rt0,rt58,rt48,rt0,rt196,rt0,rt261,rt1,rt219,rt197,(214279725,1196755),rt198,rt141,rt1,rt1,rt29,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt25,rt25,rt25,rt68,rt25,rt25,rt25,rt68,rt25,rt142,rt34,rt34,rt29,rt23],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt2,rt0,rt1,rt1,rt54,rt4,rt47,rt0,rt58,rt48,rt596,rt196,rt2,rt261,rt1,rt219,rt197,rt0,rt198,rt141,rt1,rt78,rt29,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt25,rt25,rt25,rt68,rt25,rt25,rt25,rt68,rt25,rt142,rt34,rt34,rt29,rt23]]
private theorem success : checkAll pk2_12_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26412411541199420,44992295264523736,43005722370324272,55676962939538944,38678377074328616,50823189268770528,52102014253004672,58338183293336952⟩,⟨26412408555524928,39416782699364560,38480270976706640,48476965812295488,35489223050040536,45160625981730496,45851224742980704,52514948366419904⟩,⟨26412408379640076,35710072553739196,33200580991554796,41288654422475264,31564113903554340,39509289727393560,37807678951891944,44543264032552544⟩,⟨23765241024204996,33547820995457356,33200576915621588,39407703037025672,31564109827621132,37661570343590768,37807674875958736,42976844821581984⟩,⟨22381081379010264,32849061352553736,32152202330348440,38284858332350856,31007043839562960,36913392649895352,36759531555106160,41743603692256856⟩,⟨19746859651702864,32638024824623108,28730551044072616,37605383553364736,26604353668790736,35786902471154952,35385386026557904,40686693360311056⟩,⟨13049384295959422,24543427225434972,26163779291307388,36186135418778968,22709003442752792,34453374811304496,31297049193037036,38557193874756608⟩,⟨12324284420297460,21783783670534132,24206610481351208,33779833916573720,22709001896560532,31633629090378376,31297047646844776,36814080668384592⟩,⟨12998142076,13393125967719818,21830144537599780,31380623135825120,16453974057112080,24763621371919768,28089189067622736,34932342220200832⟩,⟨10856836560,11749797081680836,21830142396294264,30208783129706680,16453971915806564,23744030603030484,28089186926317220,34092689385327448⟩,⟨10480251632,11749796705095908,21830142019709340,30208782753121752,16453971539221636,23744030226445556,28089186549732292,34092689008742520⟩,⟨7755662988,10065384067155462,10933539443434876,29007646217099864,12416431395340080,22698949158583556,23349963083111968,33232044323246816⟩,⟨7653220840,10065383964713314,10933539340992728,20998915652485200,11825173024341880,22097350718454356,22758704712113768,33030882406226240⟩]
private theorem credit : claim92 pk2_12_12_12_0 mn introIndices startCap (flat92 60361018954501688) qs92 = true := by decide +kernel
private theorem amount : price pk2_12_12_12_0 lg 60361018954501688 ≤ 98766797998442901 := by decide +kernel
theorem cert : Cert pk2_12_12_12_0 vx1 98766797998442901 := approve _ lg mn tickets _ success 60361018954501688 qs92 credit amount
theorem total : totalFee pk2_12_12_12_0 98766797998442901 ≤ 102390328433737396 := by decide +kernel
end pk2_12_12_12_0_v
namespace pk2_12_4_4_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,20287481093,2311760051,55768994],
![0,0,0,55742322],
![0,190452814311,0,111430758],
![1000725909116,0,0,1646741428],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,88859268846,209029834520,0],
![28948727404195,1134586909396,0,0],
vx0,
![48336557905543,0,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx9
  | some i => match i.val with
    | 1 => ![720380385321,55813538277,13372966862,223247991]
    | 3 => ![1438240626333,71799658511,20643143442,147047162]
    | 4 => ![1078171988491,68307964154,16944591142,182449751]
    | 5 => vx9
    | 7 => vx9
    | 9 => ![1328604283696,108586635130,24158995912,556381394]
    | 10 => vx9
    | 12 => ![2488774887146,121350133624,33531714057,429887256]
    | 13 => vx9
    | 15 => ![2179535821320,121350133624,30355275564,445864161]
    | 16 => ![3335012405146,165701226550,42224090293,325033101]
    | 17 => ![2718725568100,121350133624,31937969685,429887381]
    | 18 => vx9
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt0,rt2,rt0,rt315,rt2,rt263,rt2,rt3,rt316,rt1,(181879967,1435248),rt0,rt1,rt1,(160055095,1648705),(165302570,1588763),rt1,(64899010,4256019),(42043006,6642559),rt4,(241158456,1044923),rt553,rt554] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt89,rt89,rt89,rt555,rt89,rt89,rt89,rt555,rt89,rt89,rt556,rt556,rt553,rt554],
quote90 11901 71798871882 6355059915 250671290 991188 179386294 1455908 [rt1,rt2,rt1,rt1,rt0,rt1,rt3,(198934493,1293954),rt0,rt14,(142073891,1871838),rt2,rt0,rt2,rt6,rt3,rt1,rt2,rt3,(84817302,3226323),(55187741,5027531),rt1,(248692317,1002366),rt557,rt558] [rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt6,rt9,rt14,rt91,rt91,rt91,rt9,rt91,rt91,rt91,rt3,rt91,rt91,rt559,rt559,rt557,rt558],
quote90 11901 68307182622 6489399940 170456489 1529890 167768165 1560598 [rt0,rt3,rt0,rt0,rt4,rt1,rt4,(173250103,1506745),rt0,(189360624,1373272),(116663249,2306266),rt2,rt1,rt2,rt1,rt1,rt0,rt0,rt1,(74684282,3678321),(48594523,5730342),rt1,(244859621,1024016),rt560,rt561] [rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt188,rt188,rt188,rt93,rt93,rt93,rt188,rt93,rt93,rt93,rt188,rt93,rt93,rt562,rt562,rt560,rt561],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt0,rt2,rt1,rt0,rt1,rt0,rt0,rt47,rt3,rt3,rt48,rt2,rt603,rt14,rt0,rt0,rt240,rt3,rt0,rt135,rt136,rt2,rt1,rt32,rt30] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt16,rt16,rt16,rt9,rt16,rt16,rt16,rt59,rt16,rt16,rt33,rt33,rt32,rt30],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt3,rt4,rt1,rt4,rt1,rt54,rt2,rt47,rt3,rt58,rt48,rt1,rt603,rt0,rt1,rt0,rt240,rt220,rt2,rt135,rt136,rt4,rt85,rt32,rt30] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt16,rt16,rt16,rt59,rt16,rt16,rt16,rt59,rt16,rt16,rt33,rt33,rt32,rt30],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt1,rt0,rt1,rt0,rt1,(207659310,1234152),rt1,rt317,rt2,rt318,rt319,rt0,rt2,rt3,rt2,rt0,(178856425,1460297),(167698356,1561396),rt4,(72522563,3796361),(42652350,6546967),rt1,(244041976,1028635),rt563,rt564] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt88,rt88,rt88,rt94,rt94,rt94,rt565,rt94,rt94,rt94,rt565,rt94,rt94,rt566,rt566,rt563,rt564],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt0,rt2,rt0,rt0,rt54,rt1,rt47,rt0,rt58,rt48,rt1,rt2,rt1,rt1,rt0,rt2,rt220,rt3,rt135,rt136,rt1,rt1,rt32,rt30] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt16,rt16,rt16,rt59,rt16,rt16,rt16,rt59,rt16,rt16,rt33,rt33,rt32,rt30],
quote90 11901 121349343159 3770749418 301001803 814287 0 0 [rt2,rt2,rt0,rt2,rt0,rt1,rt1,(223976337,1141981),rt2,rt2,rt2,rt6,rt9,rt6,rt14,rt1,rt0,rt2,rt3,(98201242,2769189),(63896224,4326636),rt3,(253754637,980350),(167721213,1561135),(164510765,1597808)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt9,rt109,rt321,rt321,rt321,rt9,rt321,rt321,rt321,rt9,rt321,rt321,(167721312,1561134),(167721312,1561134),(167721213,1561135),(164510765,1597808)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt4,rt0,rt4,rt2,rt54,rt4,rt47,rt0,rt58,rt48,rt4,rt0,rt1,rt567,rt0,rt240,rt220,rt0,rt135,rt136,rt19,rt85,rt32,rt30] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt16,rt16,rt16,rt59,rt16,rt16,rt16,rt59,rt16,rt16,rt33,rt33,rt32,rt30],
quote90 11901 121349343159 3278238632 202924386 1260898 0 0 [rt3,rt2,rt1,rt2,rt1,rt2,rt0,rt1,rt9,rt6,(153813395,1720004),rt1,rt0,rt6,rt0,rt6,rt0,rt2,rt0,(89498672,3050907),(58233752,4757232),rt1,rt1,(165545570,1585987),(163880950,1605002)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt322,rt322,rt322,rt9,rt322,rt322,rt322,rt9,rt322,rt322,(165545669,1585986),(165545669,1585986),(165545570,1585987),(163880950,1605002)],
quote90 0 165700439188 0 327800896 720094 0 0 [rt1,rt0,rt4,rt0,rt19,rt1,rt2,rt1,rt1,rt2,rt0,rt4,rt2,rt3,rt0,rt0,rt2,rt1,rt2,(122015972,2203462),(79391673,3454405),rt4,rt4,(173674895,1503226),(166234263,1578120)] [rt323,rt323,rt323,rt323,rt323,rt323,rt323,rt323,(214114603,1197687),(214114603,1197687),rt1,rt324,rt324,rt324,(214114603,1197687),rt324,rt324,rt324,rt2,rt324,rt324,(173674994,1503225),(173674994,1503225),(173674895,1503226),(166234263,1578120)],
quote90 11901 121349343159 4146435665 202924386 1260898 0 0 [rt6,rt3,rt3,rt6,rt0,rt0,rt0,(221791397,1154323),rt1,rt0,rt6,rt2,rt9,rt0,rt14,rt2,rt3,rt3,rt3,(93834820,2900678),(68106852,4050898),rt4,rt4,(166629607,1573604),(164979096,1592458)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt702,rt702,rt2,rt464,rt464,rt464,rt702,rt464,rt464,rt464,rt702,rt464,(84525303,3238235),(166503539,1575044),(166629706,1573603),(166629607,1573604),(164979096,1592458)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt2,rt2,rt4,rt0,rt54,rt4,rt47,rt2,rt3,rt48,rt3,rt0,rt1,rt567,rt4,rt240,rt2,rt0,rt135,rt136,rt4,rt1,rt32,rt30] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt16,rt16,rt16,rt59,rt16,rt16,rt16,rt59,rt16,rt16,rt33,rt33,rt32,rt30],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt3,rt0,rt1,rt1,(310326163,781514),rt54,rt4,rt47,rt0,rt58,rt48,rt1,rt2,rt1,rt0,rt1,rt240,rt220,rt0,rt135,rt136,rt1,rt1,rt32,rt30] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt16,rt16,rt16,rt59,rt16,rt16,rt16,rt59,rt16,rt16,rt33,rt33,rt32,rt30]]
private theorem success : checkAll pk2_12_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26412401950445848,44992285673770168,43005712779570704,55676953348785376,38678367483575048,50823179678016960,52102004662251104,58338173702583384⟩,⟨26412400546794012,39416774690633648,38480262967975728,48476957803564576,35489215041309616,45160617972999584,45851216734249792,52514940357688992⟩,⟨26412399616691680,35710063790790804,33200572228606396,41288645659526864,31564105140605944,39509280964445240,37807670188943544,44543255269604144⟩,⟨23765233487534804,33547813458787172,33200569378951396,39407695500355472,31564102290950944,37661562806920640,37807667339288544,42976837284911792⟩,⟨22381075014638980,32849054988182464,32152195965977160,38284851967979576,31007037475191688,36913386285524120,36759525190734880,41743597327885584⟩,⟨14246200767702798,32638018467740924,30930805698037340,37605377196482384,26604347311908420,35786896114272544,35385379669675564,40686687003428704⟩,⟨13556590349190528,24368652596868052,26163773651442132,36186129778913768,22701054360511784,34459334858774556,31297043553171800,38557188234891360⟩,⟨11750919145663212,21772747863834912,24358285202540176,33779828147002324,22701052684613340,31636249520123044,31297041877273356,36814074898813152⟩,⟨7447192436,13393120416770178,21836811478245888,31378411577449944,12416431086869528,26098475131022064,28089183516673116,34932336669251180⟩,⟨6606978892,11749792831823168,21836810638032344,30207662258806456,12416430246655984,24419695880483060,28089182676459572,34092685135469776⟩,⟨6337068520,11749792561912796,21836810368121972,30207661988896084,12416429976745612,24419695610572688,28089182406549200,34092684865559404⟩,⟨5399898080,10065381711390554,10933537087669968,29007643861334956,12416429039575172,22698946802818648,23349960727347060,33232041967481908⟩,⟨5297131844,10065381608624318,10933536984903732,20998913296396204,11825170668252884,22097348362365360,22758702356024772,33030880050137244⟩]
private theorem credit : claim92 pk2_12_4_4_0 mn introIndices startCap (flat92 60361009052421776) qs92 = true := by decide +kernel
private theorem amount : price pk2_12_4_4_0 lg 60361009052421776 ≤ 105250058730749034 := by decide +kernel
theorem cert : Cert pk2_12_4_4_0 vx1 105250058730749034 := approve _ lg mn tickets _ success 60361009052421776 qs92 credit amount
theorem total : totalFee pk2_12_4_4_0 105250058730749034 ≤ 108873589166043529 := by decide +kernel
end pk2_12_4_4_0_v
namespace pk2_12_8_8_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,101340709],
![0,8128609547,0,1451606085],
![0,76973727133,0,0],
![0,0,3180774316,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,884436226293,175105400645,780560366],
![70958596220742,0,0,0],
![0,0,0,2174],
![0,261241050783,0,0],
![0,203406859891,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2458473872530,134545347450,24734594132,470704114]
  | some i => match i.val with
    | 1 => ![720380397552,55813541633,13372966712,223248472]
    | 3 => ![941537924574,67604418281,29328596643,185859297]
    | 4 => ![720380397552,57183323577,22590801763,223247297]
    | 5 => ![2458473872520,134545347450,24734594132,470704114]
    | 7 => ![2458473872530,134545347450,24734594087,470704114]
    | 9 => ![2458473872520,134545378567,31359373409,470704114]
    | 10 => ![2458473872530,134545347450,24734594087,470704114]
    | 12 => ![3100465699258,147144529490,39348822402,366895266]
    | 13 => ![2458473872520,134545347450,24734594132,470704114]
    | 15 => ![2669710417258,138485361220,35694812749,429887234]
    | 16 => ![4069625067258,177794473990,55187689909,272739709]
    | 17 => ![3372815543258,145626938080,33982293352,374080418]
    | 18 => ![2458473872520,134545347450,24734594087,470704114]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt0,rt2,rt2,rt4,rt1,rt206,rt2,rt1,rt252,rt0,rt3,rt3,rt1,rt1,rt2,(185516462,1405120),rt0,(79742627,3437752),rt325,rt4,(211618027,1211790),rt568,rt241] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt118,rt118,rt118,rt12,rt118,rt118,rt118,rt12,rt118,rt569,rt570,rt570,rt568,rt241],
quote90 11901 67603517933 6516472891 202924386 1260898 161720680 1629679 [rt2,rt2,rt0,rt2,rt0,rt4,rt1,(282137514,880591),rt0,rt2,rt2,rt2,rt2,rt6,rt6,rt2,rt0,(201438523,1273208),rt3,(123456680,2175792),rt703,rt2,rt1,rt571,rt572] [rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt3,rt71,rt9,rt119,rt119,rt119,rt71,rt119,rt119,rt119,rt71,rt119,rt9,rt573,rt573,rt571,rt572],
quote90 11901 57182532157 6917412203 175960032 1484294 123734175 2170463 [rt3,rt1,rt0,rt1,rt4,rt19,rt4,rt1,rt0,rt2,rt0,rt2,rt0,rt1,rt0,rt0,rt0,rt0,rt19,(104996968,2577590),rt325,rt1,(221170187,1157832),rt574,rt241] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt120,rt120,rt120,rt12,rt120,rt120,rt120,rt12,rt120,rt569,rt575,rt575,rt574,rt241],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt1,rt0,rt0,rt2,rt2,rt0,rt0,rt36,rt3,rt6,rt2,rt9,rt0,rt3,rt0,rt0,rt164,rt0,rt3,rt66,rt62,rt0,rt78,rt29,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt6,rt11,rt11,rt11,rt5,rt11,rt11,rt11,rt6,rt11,rt121,rt34,rt34,rt29,rt23],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt0,rt3,rt0,rt19,rt0,rt270,rt0,rt36,rt0,rt0,rt74,rt0,rt254,rt2,rt1,rt1,rt0,rt255,rt2,rt66,rt62,rt4,rt1,rt29,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt5,rt11,rt11,rt11,rt5,rt11,rt121,rt34,rt34,rt29,rt23],
quote90 11901 134544546632 3728703959 287700604 861038 0 0 [rt0,rt1,rt3,rt0,rt0,rt1,rt0,(217773368,1177020),rt4,rt1,rt2,rt3,rt254,rt1,rt0,rt1,(233379342,1088866),rt255,rt19,(94630486,2873112),rt62,rt4,rt1,rt576,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt122,rt122,rt122,rt5,rt122,rt122,rt122,rt5,rt122,rt121,rt577,rt577,rt576,rt23],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt1,rt2,rt2,rt3,rt270,rt0,rt36,rt1,rt1,rt74,rt2,rt254,rt4,rt1,rt2,rt164,rt0,rt2,rt66,rt62,rt4,rt1,rt29,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt5,rt11,rt11,rt11,rt5,rt11,rt121,rt34,rt34,rt29,rt23],
quote90 11901 147143746622 2639550171 202924386 1260898 0 0 [rt0,rt0,rt0,rt2,rt0,rt1,rt0,rt1,rt0,rt14,rt0,rt9,rt6,rt6,rt2,rt0,rt2,rt2,rt2,(116519386,2309029),(56772604,4886172),rt3,(225528408,1133214),(149064835,1774247),(150833119,1754048)] [rt144,rt144,rt144,rt144,rt144,rt144,rt144,rt144,rt144,rt14,rt3,rt465,rt465,rt465,rt3,rt465,rt465,rt465,rt6,rt465,rt6,(149064934,1774246),(149064934,1774246),(149064835,1774247),(150833119,1754048)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt19,rt0,rt1,rt2,rt4,rt4,rt36,rt4,rt2,rt3,rt4,rt2,rt1,rt0,rt1,rt2,rt0,rt1,rt66,rt62,rt19,rt78,rt29,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt5,rt11,rt11,rt11,rt5,rt11,rt121,rt34,rt34,rt29,rt23],
quote90 11901 138484573834 2459802809 202924386 1260898 0 0 [rt0,rt0,rt2,rt2,rt0,rt2,rt2,(247880585,1006952),rt2,rt6,(188405808,1381182),rt0,rt0,rt2,rt1,rt9,rt0,(192203765,1349717),rt1,(106508402,2541542),(48885048,5695842),rt0,(221741869,1154603),(146562089,1804231),(149955817,1764070)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt466,rt466,rt466,rt3,rt466,rt466,rt466,rt3,rt466,(99172002,2741040),(146562188,1804230),(146562188,1804230),(146562089,1804231),(149955817,1764070)],
quote90 0 177793672922 0 250671290 991188 0 0 [rt4,rt0,rt4,rt3,rt4,rt4,rt2,rt19,rt1,rt1,rt2,rt0,rt0,rt2,rt2,rt4,rt1,rt1,rt0,(159913543,1650322),(74518876,3687353),rt1,rt1,(159913375,1650324),(152806967,1731501)] [rt271,rt271,rt271,rt271,rt271,rt271,rt271,rt271,rt2,rt271,rt2,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt3,(151174773,1750145),(159913473,1650323),(159913473,1650323),(159913375,1650324),(152806967,1731501)],
quote90 11901 145626153843 3154175681 202924386 1260898 0 0 [rt9,rt9,rt9,rt9,rt2,rt0,rt2,rt0,rt1,rt1,rt3,rt2,rt3,rt0,rt6,rt2,rt2,rt6,rt6,(101816567,2664356),rt11,rt1,(219967238,1164627),(145389130,1821900),(151387803,1747712)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,(163142860,1613433),rt3,rt467,rt467,rt467,(163142860,1613433),rt467,rt467,rt467,(163142860,1613433),rt467,(125290323,2140576),(145389229,1821898),(145389229,1821898),(145389130,1821900),(151387803,1747712)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt0,rt2,rt4,rt0,rt4,rt2,rt36,rt1,rt0,rt2,rt4,rt2,rt4,rt1,rt4,rt0,rt0,rt2,rt66,rt62,rt0,rt1,rt29,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt5,rt11,rt11,rt11,rt5,rt11,rt121,rt34,rt34,rt29,rt23],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt0,rt2,rt1,rt4,rt1,rt36,rt0,rt1,rt74,rt2,rt254,rt0,rt0,rt1,rt2,rt0,rt2,rt66,rt62,rt1,rt78,rt29,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt5,rt11,rt11,rt11,rt5,rt11,rt121,rt34,rt34,rt29,rt23]]
private theorem success : checkAll pk2_12_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨39421776866523592,58001660589847912,56015087695648448,68686328264863120,51687742399652792,63832554594094704,65111379578328840,71347548618661128⟩,⟨39421768476574512,52426142620414136,51489630897756224,61486325733345072,48498582971090112,58169985902780088,58860584664030288,65524308287469480⟩,⟨35264915469917920,45300425006534224,46209940882981128,54298014313901600,44573473794980672,52518649618820080,50817038843318256,57552623923978880⟩,⟨28243092111458752,42966583743512512,46209939047079488,52417065168483576,41900686065763360,50670932475048816,50817037007416616,55986206953039880⟩,⟨26675065300575932,41914904010007128,44213620961112152,50856053563038528,40358598649749856,49463800219372416,49418954211029504,54701972802058240⟩,⟨20370512669710028,41895773184412824,42021300933518808,49738409298883280,35044842520315756,45973767771539424,47483190187852920,53494791510438136⟩,⟨17371606323846218,30812758123024372,35835360823036984,47497655516783832,30496853932930764,43839046571294256,42024901811671160,50440451340450704⟩,⟨17371605883031186,27585627996159572,33735095262375808,44697616956024920,29598842089580212,40635675869986360,42024901370856128,48419934346105864⟩,⟨4705752080,14913730552327342,30462396930776556,41275218708321520,17556478111279262,32808870016301052,37794055957314072,45788493063068920⟩,⟨4140940264,13083824975665802,30462396365964740,39948491545037944,17556477546467446,30937410322038712,37794055392502256,44807579969943632⟩,⟨3906318022,13083824741043560,30462396131342496,39948491310415704,17556477311845204,30937410087416472,37794055157880016,44807579735321392⟩,⟨3538883752,11208171736463322,15382861763859586,38588596179547864,17556476944410934,29019164112295408,32939335169386772,43802144026365800⟩,⟨3436431984,11208171634011554,15382861661407818,26591029858987388,16720454298838822,28171021515756396,32103312523814660,43553879740732224⟩]
private theorem credit : claim92 pk2_12_8_8_0 mn introIndices startCap (flat92 73370387202404544) qs92 = true := by decide +kernel
private theorem amount : price pk2_12_8_8_0 lg 73370387202404544 ≤ 117110731302679739 := by decide +kernel
theorem cert : Cert pk2_12_8_8_0 vx1 117110731302679739 := approve _ lg mn tickets _ success 73370387202404544 qs92 credit amount
theorem total : totalFee pk2_12_8_8_0 117110731302679739 ≤ 120734261737974234 := by decide +kernel
end pk2_12_8_8_0_v
namespace pk2_13_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,167934083271,0,1673912072],
![0,0,1651183765,0],
vx0,
vx37,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1266252390374,206057998896,0],
![28648149513221,0,0,285896659],
vx0,
![48347815763716,0,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx10
  | some i => match i.val with
    | 1 => ![720380378870,55813541633,13372966706,223247475]
    | 3 => vx38
    | 4 => ![1073239900602,68528737533,17022420447,181560095]
    | 5 => vx10
    | 7 => vx10
    | 9 => ![2580960863430,136565292670,29628438670,447036002]
    | 10 => vx10
    | 12 => ![3640593195257,145626938080,36877079747,374080418]
    | 13 => vx10
    | 15 => ![3230795324364,146316317448,32667720305,370817812]
    | 16 => vx39
    | 17 => ![3191463361746,138028894894,32263710427,429887952]
    | 18 => vx10
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt1,rt0,rt0,rt4,rt4,rt206,rt0,rt1,rt252,rt2,rt1,rt3,rt0,rt4,rt0,rt2,rt1,(75551968,3636597),(49203581,5658017),rt19,(242108190,1039558),rt533,rt534] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt117,rt117,rt117,rt535,rt117,rt117,rt117,rt535,rt117,(61065039,4532027),rt536,rt536,rt533,rt534],
quote90 11901 71742963012 6357210965 250671290 991188 179202845 1457427 [rt0,rt2,rt1,rt2,rt2,rt2,rt3,(231107334,1101700),rt0,rt9,rt1,rt3,rt0,rt3,rt3,rt0,rt2,rt3,rt9,(95700350,2841707),(62268977,4441229),rt3,(249729081,996510),rt537,rt538] [rt82,rt82,rt82,rt82,rt82,rt82,rt82,rt82,rt9,rt6,rt14,rt83,rt83,rt83,rt6,rt83,rt83,rt83,rt9,rt83,rt83,rt539,rt539,rt537,rt538],
quote90 11901 68527953159 6480905966 223979160 1141965 168538756 1551796 [rt0,rt2,rt3,rt2,rt1,rt4,rt4,(205380209,1247026),rt0,rt0,rt1,rt2,rt0,rt1,rt0,rt0,rt1,rt1,rt1,(85550471,3196412),(55664790,4983933),rt4,rt1,rt540,rt541] [rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt84,rt84,rt84,rt542,rt84,rt84,rt84,rt542,rt84,rt84,rt543,rt543,rt540,rt541],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt1,rt0,rt2,rt0,rt1,rt1,rt0,rt36,rt2,rt14,rt2,rt9,rt0,rt3,rt1,rt2,rt0,rt269,rt0,rt133,rt134,rt0,rt85,rt32,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt15,rt15,rt15,rt61,rt15,rt15,rt15,rt61,rt15,rt15,rt33,rt33,rt32,rt30],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt0,rt2,rt1,rt4,rt0,rt270,rt2,rt36,rt0,rt0,rt2,rt0,rt0,rt0,rt2,rt2,rt2,rt269,rt1,rt133,rt134,rt19,rt85,rt32,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt15,rt15,rt15,rt61,rt15,rt15,rt15,rt61,rt15,rt15,rt33,rt33,rt32,rt30],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt0,rt1,rt0,rt1,rt2,rt4,rt0,rt601,rt4,rt0,rt3,rt0,rt0,rt1,rt0,rt1,(211348765,1213311),rt3,rt4,(85697540,3190412),(49279337,5649021),rt1,rt1,rt544,rt545] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt86,rt86,rt86,rt546,rt86,rt86,rt86,rt546,rt86,rt86,rt547,rt547,rt544,rt545],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt0,rt0,rt2,rt2,rt1,rt1,rt36,rt4,rt2,rt2,rt3,rt0,rt4,rt548,rt0,rt0,rt0,rt2,rt133,rt134,rt4,rt1,rt32,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt15,rt15,rt15,rt61,rt15,rt15,rt15,rt61,rt15,rt15,rt33,rt33,rt32,rt30],
quote90 11901 145626153843 2706103360 202924386 1260898 0 0 [rt3,rt2,rt1,rt2,rt1,rt2,rt0,rt0,rt2,rt2,rt0,rt6,rt9,rt109,rt0,rt0,rt0,rt1,rt3,(105556829,2564237),(68682258,4015072),rt0,(253457179,981396),(167524606,1563381),(164453850,1598458)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt3,rt2,rt6,rt326,rt326,rt326,rt2,rt326,rt326,rt326,rt2,rt326,rt326,(167524705,1563379),(167524705,1563379),(167524606,1563381),(164453850,1598458)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt4,rt2,rt4,rt0,rt270,rt4,rt36,rt4,rt3,rt0,rt4,rt1,rt4,rt2,rt19,rt0,rt0,rt0,rt133,rt134,rt4,rt0,rt32,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt15,rt15,rt15,rt61,rt15,rt15,rt15,rt61,rt15,rt15,rt33,rt33,rt32,rt30],
quote90 11901 146315520969 2085770630 250671290 991188 0 0 [rt1,rt0,rt1,rt0,rt0,rt0,rt2,(226859110,1125697),rt9,rt3,rt0,rt2,rt1,rt3,rt2,rt9,rt0,rt0,rt1,(94024339,2894112),(61178452,4523058),rt0,(249095149,1000091),(164641483,1596315),rt30] [rt327,rt327,rt327,rt327,rt327,rt327,rt327,rt327,rt2,rt2,(156273353,1691904),rt328,rt328,rt328,rt2,rt328,rt328,rt328,(161607704,1630970),rt328,rt328,(164641582,1596313),(164641582,1596313),(164641483,1596315),rt30],
quote90 0 184455011816 0 250671290 991188 0 0 [rt4,rt1,rt4,rt0,rt1,rt4,rt1,rt4,rt0,rt2,rt0,rt0,rt0,rt3,rt1,rt4,rt0,rt2,rt1,(129248467,2065032),(84097616,3255683),rt4,rt4,rt549,rt550] [rt77,rt77,rt77,rt77,rt77,rt77,rt77,rt77,rt3,rt0,rt3,rt87,rt87,rt87,rt3,rt87,rt87,rt87,rt3,rt87,rt87,rt551,rt551,rt549,rt550],
quote90 11901 138028098627 3464729083 250671290 991188 0 0 [rt3,rt0,rt6,rt6,rt3,rt0,rt0,rt1,rt1,rt0,rt9,rt1,rt2,rt1,rt3,rt2,rt6,rt6,rt9,(92917462,2932461),(60458245,4580014),rt4,rt1,(164364764,1599476),(163539125,1608907)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,(154370868,1713636),rt2,(154370868,1713636),rt329,rt329,rt329,rt2,rt329,rt329,rt329,(159705218,1652702),rt329,rt329,(161099581,1636774),(164364863,1599474),(164364764,1599476),(163539125,1608907)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt0,rt0,rt1,rt2,rt4,rt1,rt36,rt19,rt3,rt2,rt1,rt0,rt1,rt548,rt19,rt3,rt269,rt0,rt133,rt134,rt4,rt85,rt32,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt15,rt15,rt15,rt61,rt15,rt15,rt15,rt61,rt15,rt15,rt33,rt33,rt32,rt30],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt2,rt2,rt2,rt4,rt1,rt1,rt36,rt1,rt0,rt74,rt0,rt2,rt0,rt0,rt4,rt0,rt269,rt2,rt133,rt134,rt4,rt1,rt32,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt15,rt15,rt15,rt61,rt15,rt15,rt15,rt61,rt15,rt15,rt33,rt33,rt32,rt30]]
private theorem success : checkAll pk2_13_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨34587874928584152,53167758651908472,51181185757709000,63852426326923672,46853840461713352,58998652656155264,60277477640389400,66513646680721688⟩,⟨34587874205218072,47592248349057696,46655736626399776,56652431461988624,43664688699733672,53336091631423640,54026690392673848,60690414016113048⟩,⟨30431021251026816,40466530787643128,41376046664090032,49464120095010496,39739579576089576,47684755399928952,45983144624427176,52718729705087776⟩,⟨23409196122060972,38132687754114736,41376043057681712,47583169179085792,37066790076365576,45837036485651008,45983141018018856,51152310963642112⟩,⟨21841167590394668,37081006299825864,39379723250930880,46022155852857248,35524700939568588,44629902509191104,44585056500848240,49868075091876976⟩,⟨15536615351921330,36610984090164040,37187403615730008,44904511981094480,30210945202527000,41278606384969080,42649292870064152,48660894192649328⟩,⟨13738608982102600,26114739522678944,31001462960102324,42534931432003432,25662956069995948,39005148708359552,37191003948736496,45606553477516008⟩,⟨11934519990998948,23143313685683360,29051994263119720,39765823061379760,24764944111768940,35801777892174956,37191003393044792,43586036368294488⟩,⟨10144622408,14267713694639000,25628498697030436,36441320474575352,15369698111407490,29976067719870600,32960157723567944,40954594829322744⟩,⟨8051101832,12517073128723752,25628496603509860,35114591782583008,15369696017886914,28183873036354552,32960155630047368,39973680207488696⟩,⟨7785466284,12517072863088204,25628496337874312,35114591516947460,15369695752251366,28183872770719004,32960155364411820,39973679941853152⟩,⟨5794428808,10722666437846188,13117120699752334,33754694762476428,15369693761213890,26346873374936168,28486808666537420,38968242609294360⟩,⟨5691863392,10722666335280772,13117120597186918,23839781240604300,14637803755468230,25602863418223608,27754918660791760,38719978323547136⟩]
private theorem credit : claim92 pk2_13_0_0_0 mn introIndices startCap (flat92 68536479720496176) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_0_0_0 lg 68536479720496176 ≤ 118949024096262466 := by decide +kernel
theorem cert : Cert pk2_13_0_0_0 vx1 118949024096262466 := approve _ lg mn tickets _ success 68536479720496176 qs92 credit amount
theorem total : totalFee pk2_13_0_0_0 118949024096262466 ≤ 122393080082730861 := by decide +kernel
end pk2_13_0_0_0_v
namespace pk2_13_12_8_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,96280333035,2749752507,90849267],
vx0,
![0,0,0,1426529546],
![0,0,2073934259,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,880267649815,10719690964,782448265],
![27190475069915,0,164385709682,0],
![23096490589635,0,0,2174],
![0,264851187916,0,0],
![21240140519644,192787302881,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx40
  | some i => match i.val with
    | 1 => ![720380425972,55813535393,13372966690,223248040]
    | 3 => ![1192435681972,68610768967,25407562242,156401602]
    | 4 => ![981275239972,68530826618,18473692405,162427429]
    | 5 => ![1889963928216,123367639807,23091681636,506272047]
    | 7 => vx40
    | 9 => ![1960710628806,124746916924,26874702465,485656194]
    | 10 => ![1889963928216,123367639807,23091681636,506271992]
    | 12 => ![2736962479806,139062562730,37979862276,374080418]
    | 13 => ![1889963928216,123367639807,23091681636,506271992]
    | 15 => ![2337656807808,134425191278,34426744678,404252690]
    | 16 => ![3492605659572,172657176696,53818901916,259643602]
    | 17 => ![2797981105720,124746916924,31436124478,485656194]
    | 18 => vx40
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt4,rt2,rt1,rt2,rt0,rt4,rt4,rt253,rt1,rt1,rt310,(308511314,787893),rt2,rt4,rt3,rt2,(193861830,1335980),(140640164,1893435),rt2,(78606947,3491639),(35770377,7832702),rt4,(211188469,1214216),rt704,rt705] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt214,rt214,rt214,rt20,rt214,rt214,rt214,rt20,rt214,(72566563,3793959),rt706,rt706,rt704,rt705],
quote90 11901 68609985757 6477749825 202924386 1260898 168825088 1548525 [rt3,rt2,rt0,rt1,rt1,rt0,rt0,(249322609,998806),rt0,rt3,rt0,rt6,(192137755,1350264),rt3,rt6,rt2,rt2,(174625415,1495351),rt3,(111578440,2420620),(44414176,6281918),rt3,rt1,rt707,rt708] [rt137,rt137,rt137,rt137,rt137,rt137,rt137,rt137,rt3,(109910700,2460396),rt6,rt165,rt165,rt165,rt3,rt165,rt165,rt165,rt6,rt165,rt165,rt709,rt709,rt707,rt708],
quote90 11901 68530040697 6480825649 239686141 1053240 168546043 1551713 [rt1,rt1,rt2,rt0,rt1,rt1,rt4,(201170739,1275427),rt2,rt0,rt2,rt0,rt0,rt0,rt0,rt2,rt1,(159423079,1655925),rt19,(92581538,2944099),(40547618,6891957),rt1,(216474195,1184359),(143080373,1856677),(150186339,1761436)] [rt221,rt221,rt221,rt221,rt221,rt221,rt221,rt221,rt221,rt221,rt221,rt200,rt200,rt200,rt221,rt200,rt200,rt200,rt221,rt200,(82258045,3330731),(143080472,1856676),(143080472,1856676),(143080373,1856677),(150186339,1761436)],
quote90 11901 123366550277 4211176221 170456489 1529890 0 0 [rt1,rt2,rt3,rt0,rt0,rt0,rt1,rt44,rt6,rt3,rt49,rt2,rt2,rt3,rt1,rt1,rt164,rt256,rt1,rt66,rt242,rt0,rt0,rt29,rt23] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt14,rt8,rt11,rt11,rt11,rt8,rt11,rt11,rt11,rt8,rt11,rt243,rt34,rt34,rt29,rt23],
quote90 11901 123366550277 4061973469 202924386 1260898 0 0 [rt0,rt0,rt0,rt1,rt0,rt4,rt2,rt44,rt0,rt0,rt49,rt0,rt264,rt0,rt578,rt2,rt0,rt256,rt0,rt66,rt242,rt1,rt78,rt29,rt23] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt11,rt11,rt11,rt8,rt11,rt11,rt11,rt8,rt11,rt243,rt34,rt34,rt29,rt23],
quote90 11901 124746126335 4120632867 246556834 1014429 0 0 [rt0,rt0,rt6,rt0,rt2,rt4,rt0,rt0,rt2,rt2,(138370531,1927623),rt2,(155316098,1702839),rt0,rt0,rt2,(214178271,1197328),rt3,rt4,(86844846,3143606),(35902556,7803334),rt4,rt1,(141646200,1878281),(149669687,1767338)] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt468,rt468,rt468,rt6,rt468,rt468,rt468,rt6,rt468,(72834710,3779317),(141646299,1878279),(141646299,1878279),(141646200,1878281),(149669687,1767338)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt1,rt0,rt0,rt1,rt0,rt1,rt44,rt1,rt1,rt49,rt1,rt264,rt1,rt1,rt2,rt164,rt3,rt0,rt66,rt242,rt4,rt1,rt29,rt23] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt11,rt11,rt11,rt8,rt11,rt11,rt11,rt8,rt11,rt243,rt34,rt34,rt29,rt23],
quote90 11901 139061779088 2993980372 250671290 991188 0 0 [rt2,rt2,rt2,rt2,rt1,rt1,rt0,rt1,rt3,rt14,(193151893,1341862),rt2,rt6,rt9,rt3,rt1,rt2,rt2,rt6,(117269941,2294614),(50116500,5549608),rt0,rt0,(149252474,1772104),(151250648,1749279)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt3,rt3,rt3,rt14,rt14,rt14,rt6,rt14,rt14,rt14,rt14,rt14,(101670219,2668599),(149252573,1772103),(149252573,1772103),(149252474,1772104),(151250648,1749279)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt1,rt0,rt4,rt2,rt1,rt4,rt44,rt19,rt2,rt49,rt1,rt2,rt1,rt1,rt0,rt164,rt256,rt3,rt66,rt242,rt4,rt0,rt29,rt23] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt11,rt11,rt11,rt8,rt11,rt11,rt11,rt8,rt11,rt243,rt34,rt34,rt29,rt23],
quote90 11901 134424395455 2653730483 313779436 769376 0 0 [rt2,rt1,rt1,rt1,rt3,rt0,rt0,(239074554,1056695),rt3,rt6,rt2,rt1,rt0,rt6,rt0,rt3,rt1,(168297825,1554548),rt3,(107535371,2517048),(42804818,6523522),rt1,(222130309,1152409),(146818832,1800364),rt23] [rt222,rt222,rt222,rt222,rt222,rt222,rt222,rt222,rt222,rt222,rt222,rt330,rt330,rt330,rt222,rt330,rt330,rt330,rt222,rt330,rt330,(146818930,1800362),(146818930,1800362),(146818832,1800364),rt23],
quote90 0 172656395211 0 250671290 991188 0 0 [rt4,rt2,rt4,rt0,rt19,rt4,rt0,rt19,rt4,rt3,rt1,rt4,rt0,rt4,rt2,rt2,rt2,rt2,rt0,(160664570,1641743),(63953080,4322632),rt1,(242225809,1038894),(160101131,1648179),(152789636,1731699)] [rt265,rt265,rt265,rt265,rt265,rt265,rt265,rt265,rt0,rt0,rt0,rt331,rt331,rt331,rt265,rt331,rt331,rt331,rt265,rt331,rt331,(160101230,1648178),(160101230,1648178),(160101131,1648179),(152789636,1731699)],
quote90 11901 124746126335 4007599799 250671290 991188 0 0 [rt3,rt3,rt3,rt6,rt0,rt0,rt2,rt1,rt1,rt0,rt3,rt2,rt2,rt0,rt9,rt0,rt9,rt9,rt6,(99341891,2736114),rt703,rt0,(219031220,1169915),(144770462,1831219),(151374922,1747859)] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt710,rt3,rt710,rt469,rt469,rt469,rt710,rt469,rt469,rt469,rt710,rt469,rt9,(144770560,1831217),(144770560,1831217),(144770462,1831219),(151374922,1747859)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt1,rt0,rt4,rt2,rt1,rt1,rt44,rt4,rt1,rt49,rt1,rt264,rt4,rt1,rt0,rt0,rt256,rt0,rt66,rt242,rt1,rt78,rt29,rt23] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt11,rt11,rt11,rt8,rt11,rt11,rt11,rt8,rt11,rt243,rt34,rt34,rt29,rt23],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt2,rt2,rt0,rt1,rt1,(325234899,729113),rt44,rt19,rt0,rt49,rt4,rt264,rt4,rt1,rt2,rt0,rt256,rt2,rt66,rt242,rt19,rt78,rt29,rt23] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt11,rt11,rt11,rt8,rt11,rt11,rt11,rt8,rt11,rt243,rt34,rt34,rt29,rt23]]
private theorem success : checkAll pk2_13_12_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28806626246663784,47386509969988104,45399937075788640,58071177645003312,41072591779792984,53217403974234912,54496228958469040,60732397998801320⟩,⟨28806623524310328,41810997668149960,40874485945492040,50871180781080888,37883438018825936,47554840950515896,48245439711766112,54909163335205296⟩,⟨27224541503552780,36501888107424608,35594795706177940,43682869137098416,33958328618177488,41903504442016736,40201893666515080,46937478747175696⟩,⟨21628738106548828,34344344795636816,35594774860406852,41801900981810936,33105380063984908,40055768288376056,40201872820743992,45371042766367256⟩,⟨20152693800459960,33436067102617524,34042972926496920,40478242796212544,31549578575172392,39121918713431808,38982556555001720,44117157079837720⟩,⟨13047959113749808,33198648402138616,32306687456940076,39597970255710944,26536405654647480,36678734412561496,37316671386184840,42993420750167616⟩,⟨10432851314142990,23595554526394780,26804185766879560,37769584705541264,22031961565212012,34953836995420012,32487787157335432,40384597465294864⟩,⟨10432850312678502,20435277462315060,24530569869840108,35136865543978508,22031960563747524,31851381053835652,32487786155870944,38488625690590696⟩,⟨31953673560,13538541104714364,21711021941368196,32196543910606220,13080925094237592,26935605546459520,28726310274437736,36206436431662816⟩,⟨31199405676,11877373583447608,21711021187100304,30909976043548404,13080924339969708,25235644000507964,28726309520169852,35288628786937864⟩,⟨31070075736,11877373454117668,21711021057770364,30909975914218464,13080924210639768,25235643871178024,28726309390839912,35288628657607924⟩,⟨30280335196,10174676728203286,11262431128402266,29591243833868192,13080923420899228,23493183269961720,24343324268966300,34347875805148892⟩,⟨30177314744,10174676625182834,11262431025381814,21437077473249904,12458023644518584,22858968569714676,23720424492585656,34121369417781740⟩]
private theorem credit : claim92 pk2_13_12_8_0 mn introIndices startCap (flat92 62755233479563976) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_12_8_0 lg 62755233479563976 ≤ 103989526590328568 := by decide +kernel
theorem cert : Cert pk2_13_12_8_0 vx1 103989526590328568 := approve _ lg mn tickets _ success 62755233479563976 qs92 credit amount
theorem total : totalFee pk2_13_12_8_0 103989526590328568 ≤ 107433582576796963 := by decide +kernel
end pk2_13_12_8_0_v
namespace pk2_13_13_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,152574416561,688090269,167318016],
vx0,
![0,0,0,1712935301],
![18202020611,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1098467064531,195333511342,196639424],
![28063563050777,0,0,0],
![46807733657805,0,0,1648],
vx0,
![0,183144992554,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx11
  | some i => match i.val with
    | 1 => ![720380425973,55813535393,13372966795,223247677]
    | 3 => ![1385128167495,71114331201,21672617011,148928792]
    | 4 => ![1046209498973,69780839626,17448981063,176688089]
    | 5 => vx11
    | 7 => vx11
    | 9 => ![2085257297479,124746916924,25525445085,485656194]
    | 10 => vx11
    | 12 => ![2973169813807,139062562730,36590688867,374080514]
    | 13 => vx11
    | 15 => ![2654077260807,139062562730,32614128677,387852134]
    | 16 => ![3792444572068,183961661106,46800566157,238949890]
    | 17 => ![2707459762807,124746989760,29421808087,485657534]
    | 18 => vx11
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt3,rt3,rt1,rt2,rt2,(274343249,907986),rt4,rt253,rt19,rt0,rt310,rt4,rt2,rt1,rt2,rt0,rt2,(141950605,1873695),(243128252,1033796),(67276545,4102594),(36103674,7758649),rt4,(227864650,1120017),rt666,rt667] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt207,rt207,rt207,rt668,rt207,rt207,rt207,rt668,rt207,(54361563,5108424),rt669,rt669,rt666,rt667],
quote90 11901 71113537241 6381427632 254193488 978808 177137567 1474538 [rt2,rt0,rt0,rt2,rt0,rt1,rt0,rt1,rt2,rt14,(184773441,1411276),rt3,rt0,rt14,rt2,rt0,rt1,(189808617,1369560),rt2,(90015313,3033008),(48275867,5768182),rt0,rt1,rt670,rt671] [rt157,rt157,rt157,rt157,rt157,rt157,rt157,rt157,rt3,rt3,(153796973,1720192),rt158,rt158,rt158,rt6,rt158,rt158,rt158,rt6,rt158,rt158,rt672,rt672,rt670,rt671],
quote90 11901 69780054000 6432732361 202924386 1260898 172762129 1510788 [rt0,rt1,rt0,rt0,rt4,rt4,rt19,(194054688,1334382),rt0,rt2,(160855393,1639563),rt2,rt0,rt2,rt1,rt0,(193459248,1339315),rt2,rt1,(78443708,3499385),(42069928,6638077),rt4,(232088499,1096157),rt673,rt674] [rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt159,rt159,rt159,rt675,rt159,rt159,rt159,rt675,rt159,rt159,rt676,rt676,rt673,rt674],
quote90 11901 123366550277 4211176221 211850218 1210478 0 0 [rt0,rt0,rt0,rt0,rt1,rt0,rt3,rt44,rt9,rt6,rt49,rt9,rt268,rt6,rt2,rt3,rt2,rt3,rt0,rt189,rt190,rt0,rt2,rt38,rt37] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt109,rt8,rt8,rt21,rt21,rt21,rt72,rt21,rt21,rt21,rt72,rt21,rt21,rt39,rt39,rt38,rt37],
quote90 11901 123366550277 4061973469 211850218 1210478 0 0 [rt2,rt2,rt1,rt19,rt0,rt4,rt2,rt44,rt1,rt1,rt3,rt4,rt268,rt0,rt0,rt3,rt278,rt226,rt2,rt189,rt190,rt4,rt160,rt38,rt37] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt21,rt21,rt21,rt72,rt21,rt21,rt21,rt72,rt21,rt21,rt39,rt39,rt38,rt37],
quote90 11901 124746126335 4120632867 234178324 1084352 0 0 [rt1,rt2,rt0,rt1,rt1,rt4,rt1,(177259976,1473524),rt3,rt0,rt3,rt0,(166623835,1573670),rt0,rt3,rt0,(177118447,1474696),(151436954,1747150),(259539893,960016),(71817849,3834842),(38516429,7264744),rt4,rt1,rt677,rt678] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt552,rt552,rt552,rt161,rt161,rt161,rt679,rt161,rt161,rt161,rt679,rt161,rt161,rt680,rt680,rt677,rt678],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt0,rt2,rt2,rt1,rt4,rt2,rt44,rt4,rt0,rt49,rt1,rt2,rt4,(208594452,1228869),rt0,rt3,rt226,rt1,rt189,rt190,rt19,rt1,rt38,rt37] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt21,rt21,rt21,rt72,rt21,rt21,rt21,rt72,rt21,rt21,rt39,rt39,rt38,rt37],
quote90 11901 139061779088 2993980372 250671290 991188 0 0 [rt2,rt0,rt1,rt0,rt2,rt2,rt1,rt4,rt0,rt14,(209821428,1221939),rt2,rt6,rt3,rt3,rt2,rt2,rt3,rt6,(102133585,2655163),(54774988,5067944),rt4,(241048919,1045542),(159323255,1657065),(158579772,1665558)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt0,rt9,rt6,rt332,rt332,rt332,rt6,rt332,rt332,rt332,rt3,rt332,rt332,(159323354,1657064),(159323354,1657064),(159323255,1657065),(158579772,1665558)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt1,rt0,rt1,rt2,rt1,rt4,rt44,rt1,rt1,rt49,rt4,rt268,rt4,rt0,rt1,rt278,rt226,rt2,rt189,rt190,rt1,rt0,rt38,rt37] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt21,rt21,rt21,rt72,rt21,rt21,rt21,rt72,rt21,rt21,rt39,rt39,rt38,rt37],
quote90 11901 139061779088 2432233559 250671290 991188 0 0 [rt0,rt1,rt1,rt2,rt0,rt1,rt1,(226486946,1127799),rt3,rt3,rt0,rt2,rt0,rt6,rt0,rt2,rt2,rt0,rt0,(91238900,2990616),(48932086,5690257),rt2,(236928131,1068819),(156599584,1688178),(157929889,1672981)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt3,(155902084,1696145),(155902084,1696145),rt333,rt333,rt333,(156971282,1683932),rt333,rt333,rt333,rt3,rt333,rt333,(156599683,1688176),(156599683,1688176),(156599584,1688178),(157929889,1672981)],
quote90 0 183960863633 0 250671290 991188 0 0 [rt4,rt2,rt1,rt0,rt4,rt4,rt0,rt4,rt4,rt2,rt2,rt4,rt2,rt4,rt1,rt1,rt0,rt2,rt1,(130105851,2052117),(69776725,3946928),rt1,rt4,(166316322,1577183),(160248356,1646497)] [rt272,rt272,rt272,rt272,rt272,rt272,rt272,rt272,rt272,rt2,rt0,rt334,rt334,rt334,rt2,rt334,rt334,rt334,rt1,rt334,rt334,(166316421,1577182),(166316421,1577182),(166316322,1577183),(160248356,1646497)],
quote90 11901 124746126335 4007599799 250671290 991188 0 0 [rt3,rt6,rt6,rt9,rt1,rt0,rt0,(204318053,1253026),rt0,rt1,rt3,rt0,rt6,rt2,rt2,rt0,rt14,rt3,rt9,(82492816,3321154),(49909574,5574181),rt0,(233620027,1087506),(154413063,1713154),(158038611,1671739)] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt604,rt604,rt604,rt470,rt470,rt470,rt604,rt470,rt470,rt470,rt604,rt470,(75149206,3655708),(154413162,1713153),(150735123,1755168),(154413063,1713154),(158038611,1671739)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt1,rt2,rt4,rt0,rt4,rt2,rt44,rt4,rt3,rt49,rt4,rt2,(312891677,772497),rt1,rt0,rt3,rt226,rt0,rt189,rt190,rt4,rt160,rt38,rt37] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt21,rt21,rt21,rt72,rt21,rt21,rt21,rt72,rt21,rt21,rt39,rt39,rt38,rt37],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt0,rt0,rt2,rt1,rt4,rt1,rt44,rt4,rt2,rt49,rt4,rt268,(312891677,772497),rt2,rt3,rt2,rt226,rt2,rt189,rt190,rt1,rt0,rt38,rt37] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt21,rt21,rt21,rt72,rt21,rt21,rt21,rt72,rt21,rt21,rt39,rt39,rt38,rt37]]
private theorem success : checkAll pk2_13_13_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25980844714265660,44560728437589976,42574155543390520,55245396112605184,38246810247394864,50391622441836784,51670447426070912,57906616466403200⟩,⟨25980842840401316,38985216984240944,38048705261583032,48045400097171880,35057657334916920,44729060266606896,45419659027857096,52083382651296288⟩,⟨24398760966979660,33676107570851488,32769015169604824,40857088600525288,31132548081604376,39077723905443616,37376113129941968,44111698210602576⟩,⟨18802976553365420,31518583242453400,32769013307223440,38976139428627520,30279618510801488,37230006735192640,37376111267560584,42545281213183840⟩,⟨17326950518627312,30610323820784868,31217229644664268,37652499514379880,28723835293339740,36296175431599152,36156813273169072,41291413798005072⟩,⟨10222216259145318,30131107801940780,29480944602335544,36772227401106408,23710662800042956,33927390864293336,34490928531580316,40167677895563072⟩,⟨8652594961745675,20715839102342952,23978450186369968,34874764054862144,19206225984702864,32128101414910392,29662051576825840,37558861884785248⟩,⟨7032658376829676,17819534572009110,21848448181767948,32258631594520904,19206224826120816,29025645316208584,29662050418243792,35662889952963524⟩,⟨10862130776,13106433150555716,18885289862360992,29370811831599244,15659517106682400,23961718430386252,25900578195430860,33380704352655928⟩,⟨8646037724,11498280960422794,18885287646267940,28084242502716220,15659514890589348,22943041205249788,25900575979337808,32462895246105816⟩,⟨8507205128,11498280821590198,18885287507435344,28084242363883624,15659514751756752,22943041066417192,25900575840505212,32462895107273220⟩,⟨2676377296,9849921267371500,9970500829863746,26765505242446080,11811361359131246,21898893351319856,21781859512617700,31522137213726896⟩,⟨2573804640,9849921164798844,9970500727291090,19820419318285292,11248915604998878,21325132673321084,21219413758485328,31295630826807532⟩]
private theorem credit : claim92 pk2_13_13_0_0 mn introIndices startCap (flat92 59929450119631920) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_13_0_0 lg 59929450119631920 ≤ 104683159691788708 := by decide +kernel
theorem cert : Cert pk2_13_13_0_0 vx1 104683159691788708 := approve _ lg mn tickets _ success 59929450119631920 qs92 credit amount
theorem total : totalFee pk2_13_13_0_0 104683159691788708 ≤ 108089274523992203 := by decide +kernel
end pk2_13_13_0_0_v
namespace pk2_13_13_12_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,13072201766,540076208,120202301],
![0,0,0,19758194],
vx0,
![10247365586,111731852125,0,1932070657],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![331300261463,860815970737,181378510663,137047673],
![27102681009073,0,0,37639426],
![0,0,0,2174],
![22917214228653,448566449018,0,0],
![21776916929079,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx24
  | some i => match i.val with
    | 1 => ![720380386672,55813538277,13372967002,223248022]
    | 3 => ![1305883058491,70091786353,23208622051,151736383]
    | 4 => ![1005908746935,69785424526,18084955089,152577417]
    | 5 => vx24
    | 7 => ![1278710298670,108586649079,21102182222,556381641]
    | 9 => ![1328604276631,108586635130,24158996317,556381394]
    | 10 => vx24
    | 12 => ![2129146088974,126327311309,35381415848,401438035]
    | 13 => vx24
    | 15 => ![1900913987963,127419946594,31549286697,395193432]
    | 16 => ![3000688541146,189088629780,50015040148,220968706]
    | 17 => ![2072015240771,114426914532,28653001462,485656194]
    | 18 => ![1278710298670,108586649079,21102182222,556381641]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt0,rt3,rt0,rt315,rt4,rt263,rt2,rt605,rt316,rt1,(103420006,2617861),rt0,(192249747,1349336),rt0,(148084259,1785448),(93993820,2895170),rt1,(60045082,4612688),(29972797,9373126),rt4,(210668293,1217155),rt681,rt682] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt208,rt208,rt208,rt683,rt208,rt208,rt208,rt683,rt208,(60805141,4552581),rt684,rt684,rt681,rt682],
quote90 11901 70090998062 6420769030 250076117 994550 173782402 1502335 [rt0,rt1,rt2,rt2,rt1,rt1,rt3,(216750321,1182799),rt1,rt6,(132733186,2012541),rt6,(149800112,1765848),rt2,rt9,rt0,rt1,(136146624,1961123),rt2,(86992083,3137750),(40693929,6867112),rt0,rt1,rt685,rt686] [rt162,rt162,rt162,rt162,rt162,rt162,rt162,rt162,rt14,rt9,rt3,rt209,rt209,rt209,rt109,rt209,rt209,rt209,rt6,rt209,(82554861,3318622),rt687,rt687,rt685,rt686],
quote90 11901 69784640740 6432555890 202924386 1260898 172777179 1510663 [rt2,rt1,rt0,rt0,rt4,(247085834,1011441),rt19,(181169299,1441136),rt1,rt0,(111563526,2420975),rt0,(126037906,2126218),rt0,rt0,rt0,rt0,(114550218,2349742),rt0,(72954639,3772768),(35201105,7959446),rt4,(215551182,1189573),rt688,rt689] [rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt210,rt210,rt210,rt690,rt210,rt210,rt210,rt690,rt210,(71411693,3857020),rt691,rt691,rt688,rt689],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt0,rt1,rt2,rt0,rt3,rt0,rt1,rt47,rt9,rt3,rt48,rt3,rt196,rt9,rt2,rt0,rt219,rt197,rt3,rt198,rt141,rt2,rt1,rt29,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt25,rt25,rt25,rt68,rt25,rt25,rt25,rt68,rt25,rt142,rt34,rt34,rt29,rt23],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt0,rt0,rt1,rt1,rt0,rt54,rt0,rt47,rt0,rt58,rt48,rt2,rt196,rt0,rt0,rt0,rt219,rt197,rt2,rt198,rt141,rt1,rt78,rt29,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt25,rt25,rt25,rt68,rt25,rt25,rt25,rt68,rt25,rt142,rt34,rt34,rt29,rt23],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt1,rt0,rt2,rt1,rt0,(207659310,1234152),rt2,rt317,rt1,rt318,rt319,rt0,(106056054,2552330),rt2,rt1,rt2,(166885588,1570680),(96389606,2821721),(229964210,1108157),(67043145,4117126),(30582140,9183980),rt4,(213551813,1200866),rt692,rt693] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt88,rt88,rt88,rt211,rt211,rt211,rt694,rt211,rt211,rt211,rt694,rt211,(62041303,4457262),rt695,rt695,rt692,rt693],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt2,rt0,rt1,rt0,rt1,rt54,rt1,rt47,rt0,rt58,rt48,rt1,rt196,rt2,rt261,rt1,rt219,rt197,rt2,rt198,rt141,rt1,rt1,rt29,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt25,rt25,rt25,rt68,rt25,rt25,rt25,rt68,rt25,rt142,rt34,rt34,rt29,rt23],
quote90 11901 126326458492 3552480788 202924386 1260898 0 0 [rt1,rt0,rt0,rt2,rt1,rt0,rt2,(234946600,1080013),rt2,rt2,(150257309,1760626),rt9,rt2,rt2,rt6,rt0,rt1,(154024005,1717598),rt14,(98414991,2762991),(45240856,6164864),rt0,rt0,(148835387,1776868),(151257648,1749199)] [rt335,rt335,rt335,rt335,rt335,rt335,rt335,rt335,rt3,rt9,rt6,rt471,rt471,rt471,rt9,rt471,rt471,rt471,rt3,rt471,(91779111,2971900),(148835486,1776867),(148835486,1776867),(148835387,1776868),(151257648,1749199)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt2,rt1,rt0,rt1,rt1,rt54,rt4,rt47,rt2,rt58,rt48,rt596,rt196,rt2,rt261,rt0,rt219,rt197,rt2,rt198,rt141,rt19,rt1,rt29,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt25,rt25,rt25,rt68,rt25,rt25,rt25,rt68,rt25,rt142,rt34,rt34,rt29,rt23],
quote90 11901 127419155824 2988324115 170456489 1529890 0 0 [rt0,rt1,rt3,rt1,rt0,rt1,rt3,(219092210,1169570),rt6,rt6,(134150596,1991190),rt0,rt2,rt2,rt1,rt14,rt1,(137592607,1939341),rt1,(87916007,3105740),(41061700,6805897),rt3,(221210145,1157606),rt696,rt697] [rt163,rt163,rt163,rt163,rt163,rt163,rt163,rt163,rt6,rt2,rt3,rt212,rt212,rt212,rt9,rt212,rt212,rt212,rt6,rt212,(83300950,3288184),rt698,rt698,rt696,rt697],
quote90 0 189087842158 0 250671290 991188 0 0 [rt4,rt0,rt1,rt0,rt4,rt4,rt2,rt4,rt2,rt2,rt1,rt0,rt0,rt2,rt4,rt0,rt2,rt1,rt0,(138507112,1925566),(61199664,4521381),rt1,rt1,rt699,rt700] [rt126,rt126,rt126,rt126,rt126,rt126,rt126,rt126,rt126,rt1,rt126,rt213,rt213,rt213,rt1,rt213,rt213,rt213,rt2,rt213,(124154386,2162392),rt701,rt701,rt699,rt700],
quote90 11901 114425954791 4429413578 250671290 991188 0 0 [rt2,rt6,rt9,rt6,rt2,rt1,rt0,(198979118,1293584),rt2,rt0,rt6,rt1,rt3,rt2,rt3,rt2,rt6,rt3,rt6,(79980979,3426442),(44194734,6312990),rt2,(218208813,1174560),(144226884,1839407),(151141292,1750528)] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt711,rt711,rt711,rt472,rt472,rt472,rt3,rt472,rt472,rt472,rt711,rt472,(89656865,3045426),(144226983,1839406),(144226983,1839406),(144226884,1839407),(151141292,1750528)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt1,rt1,rt4,rt1,rt54,rt0,rt47,rt2,rt58,rt48,rt0,rt196,rt1,rt261,rt2,rt219,rt197,(214279725,1196755),rt198,rt141,rt1,rt78,rt29,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt25,rt25,rt25,rt68,rt25,rt25,rt25,rt68,rt25,rt142,rt34,rt34,rt29,rt23],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt2,rt0,rt1,rt3,rt1,rt54,rt1,rt47,rt0,rt58,rt48,rt596,rt196,rt0,rt261,rt0,rt219,rt197,rt0,rt198,rt141,rt4,rt1,rt29,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt25,rt25,rt25,rt68,rt25,rt25,rt25,rt68,rt25,rt142,rt34,rt34,rt29,rt23]]
private theorem success : checkAll pk2_13_13_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19634232043817936,38214115767142256,36227542872942800,48898783442157472,31900197576947140,44045009771389056,45323834755623192,51560003795955480⟩,⟨19634228697411456,32638602841251088,31702091118593168,41698785954182024,28711043191927064,38382446123617032,39073044884867240,45736768508306432⟩,⟨19634228521526600,28931892695625720,26422401133441312,34510474564361776,24785934045440864,32731109869280116,31029499093778460,37765084174439064⟩,⟨16987062807425154,26769642778677488,26422398698841712,32629524820245792,24785931610841264,30883392126810920,31029496659178860,36198666604802112⟩,⟨15602904734984584,26070884708528068,25374025686322764,31506681688325176,24228867195537288,30135216005869696,29981354911080476,34965427048231172⟩,⟨7468030480559360,25859848180597780,24152635410893980,30827206909339028,19826177024765124,29008725827129076,28607209382532220,33908516716285316⟩,⟨6388344645280259,17728241737642770,19385603176994564,29407959304466296,15930827328439902,27675198696991620,24518873078724276,31779017760443792⟩,⟨5675270778929946,15005604584494818,17396140034144296,27001654830534548,15930822810521178,24855450004339036,24518868560805552,30035901582345328⟩,⟨14008533740,12443593487307516,15051965765822586,24602444364047760,9390637989933632,21834217468707408,21311010295845364,28154163448423408⟩,⟨11868535252,10916771779361326,15051963625824098,23430604359236368,9390635849935144,20307395760761220,21311008155846876,27314510614857064⟩,⟨11521513864,10916771432339938,15051963278802710,23430604012214980,9390635502913756,20307395413739832,21311007808825488,27314510267835676⟩,⟨3584462068,9134631986390746,7967817359892685,22229462263729988,9390627565861960,18742397419541640,17358441341292576,26453860369876828⟩,⟨3481626392,9134631883555070,7967817257057009,17102445658985690,8943454892483432,18284884677032112,16911268667914048,26252698452462728⟩]
private theorem credit : claim92 pk2_13_13_12_0 mn introIndices startCap (flat92 53582839451831816) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_13_12_0 lg 53582839451831816 ≤ 91988618495964603 := by decide +kernel
theorem cert : Cert pk2_13_13_12_0 vx1 91988618495964603 := approve _ lg mn tickets _ success 53582839451831816 qs92 credit amount
theorem total : totalFee pk2_13_13_12_0 91988618495964603 ≤ 95394733328168098 := by decide +kernel
end pk2_13_13_12_0_v
namespace pk2_13_13_5_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,12776182338,961754532,67378979],
vx0,
![0,163878027419,0,1954579252],
![491771248989,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1088535974075,197049346539,0],
![53847701342908,0,0,0],
vx0,
vx0,
![21161279751956,168996289814,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1285410483147,108736174744,21185678347,553960274]
  | some i => match i.val with
    | 1 => ![720380396060,55813538277,13372966862,223248342]
    | 3 => ![1387723429492,71147817339,21622314358,148836921]
    | 4 => ![1049135721492,69641499644,17402803382,177214542]
    | 5 => vx25
    | 7 => vx25
    | 9 => ![1328604274179,108586635130,24158995928,556381394]
    | 10 => vx25
    | 12 => ![2614125223147,131113375556,37744241837,374080418]
    | 13 => vx25
    | 15 => ![2405879104107,121350133624,35149061177,429887234]
    | 16 => ![4066650575213,197488346310,55845743777,206168050]
    | 17 => ![1692112715643,109512189271,26254040377,541399612]
    | 18 => ![1310599918101,109164666166,21499593222,547023532]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt3,rt2,rt1,rt315,rt1,rt263,rt0,rt605,rt316,rt1,(141563533,1879526),rt3,(195948680,1318691),rt0,(150933436,1752902),(128660766,2075844),rt0,(61200365,4521325),(32723541,8574046),rt4,(227344473,1122955),(150265180,1760536),(156407492,1690372)] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt336,rt336,rt336,(107394908,2520398),rt336,rt336,rt336,(107394908,2520398),rt336,rt336,(150265279,1760535),(150265279,1760535),(150265180,1760536),(156407492,1690372)],
quote90 11901 71147024438 6380139238 250671290 991188 177247445 1473628 [rt1,rt0,rt0,rt2,rt2,rt1,rt0,(205734294,1245026),rt1,rt14,(138508806,1925540),rt6,(194426571,1331301),rt2,rt2,rt2,rt0,rt2,rt9,(83801318,3267771),(44943254,6207003),rt2,(235893020,1074666),(155915418,1695993),(157766643,1674846)] [rt337,rt337,rt337,rt337,rt337,rt337,rt337,rt337,rt9,rt3,rt6,rt338,rt338,rt338,rt2,rt338,rt338,rt338,rt9,rt338,rt338,(155915517,1695992),(155915517,1695992),(155915418,1695993),(157766643,1674846)],
quote90 11901 69640713468 6438093379 228984198 1113693 172304923 1514576 [rt0,rt0,rt0,rt2,rt4,rt4,rt19,(176432134,1480382),rt0,(186034598,1400827),(114614117,2348218),rt2,rt3,rt2,rt0,rt0,rt0,(152329250,1736958),rt4,(72241013,3811735),(38743376,7220872),rt4,rt1,(153025342,1729006),(157077055,1682723)] [rt339,rt339,rt339,rt339,rt339,rt339,rt339,rt339,rt606,rt606,rt606,rt340,rt340,rt340,rt606,rt340,rt340,rt340,rt606,rt340,rt340,(153025441,1729005),(153025441,1729005),(153025342,1729006),(157077055,1682723)],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt2,rt0,rt1,rt1,rt1,rt0,rt1,rt47,rt6,rt3,rt48,rt6,rt712,rt2,rt0,rt0,rt713,rt714,rt0,rt715,rt716,rt0,rt1,rt38,rt37] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt63,rt63,rt63,rt473,rt63,rt63,rt63,rt9,rt63,rt63,rt39,rt39,rt38,rt37],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt0,rt0,rt4,rt1,rt0,rt54,rt0,rt47,rt1,rt3,rt48,(237246589,1067020),rt712,rt0,(193543266,1338619),rt0,rt713,rt714,rt2,rt715,rt716,rt4,rt160,rt38,rt37] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt63,rt63,rt63,rt473,rt63,rt63,rt63,rt473,rt63,rt63,rt39,rt39,rt38,rt37],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt317,rt3,rt318,rt319,rt3,(144199581,1839818),rt2,(220357424,1162423),rt0,(169734766,1538134),(131056552,2037796),rt0,(68823918,4006252),(33332884,8414812),rt4,(230227993,1106667),(152171068,1738765),(156475267,1689598)] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt88,rt88,rt88,rt341,rt341,rt341,(120772777,2227339),rt341,rt341,rt341,(120772777,2227339),rt341,rt341,(152171167,1738764),(152171167,1738764),(152171068,1738765),(156475267,1689598)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt2,rt3,rt2,rt1,rt54,rt0,rt47,rt0,rt58,rt48,rt0,rt712,rt0,(193543266,1338619),rt1,rt713,rt714,rt0,rt715,rt716,rt4,rt160,rt38,rt37] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt63,rt63,rt63,rt473,rt63,rt63,rt63,rt473,rt63,rt63,rt39,rt39,rt38,rt37],
quote90 11901 131112591028 3342587602 250671290 991188 0 0 [rt0,rt2,rt0,rt1,rt2,rt2,rt0,(245495911,1020422),rt0,rt6,rt0,rt3,rt2,rt6,rt9,rt0,rt0,rt1,rt6,(106043768,2552623),(56872048,4877397),rt1,rt1,(161476031,1632474),(159093436,1659690)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt3,rt3,rt2,rt342,rt342,rt342,rt6,rt342,rt342,rt342,rt3,rt342,rt342,(161476130,1632473),(161476130,1632473),(161476031,1632474),(159093436,1659690)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt2,rt1,rt1,rt4,rt1,rt54,rt1,rt47,rt0,rt58,rt48,(237246589,1067020),rt712,rt2,(193543266,1338619),rt3,rt713,rt714,rt1,rt715,rt716,rt4,rt160,rt38,rt37] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt63,rt63,rt63,rt473,rt63,rt63,rt63,rt473,rt63,rt63,rt39,rt39,rt38,rt37],
quote90 11901 121349343159 3278238632 301001803 814287 0 0 [rt0,rt0,rt0,rt0,rt1,rt0,rt3,(223976337,1141981),rt3,rt2,(169786809,1537539),rt2,rt0,rt3,rt2,rt2,rt2,rt1,rt1,(98933685,2747950),(53058857,5235974),rt0,(241616661,1042335),(159698510,1652778),(158669309,1664535)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt0,rt343,rt343,rt343,rt3,rt343,rt343,rt343,rt6,rt343,rt343,(159698609,1652777),(159698609,1652777),(159698510,1652778),(158669309,1664535)],
quote90 0 197487554302 0 250671290 991188 0 0 [rt4,rt0,rt1,rt2,rt1,rt1,rt0,rt4,rt0,rt2,rt0,rt1,rt0,rt2,rt1,rt1,rt3,rt2,rt2,(155636924,1699174),(83469232,3281319),rt4,rt1,(173874320,1501573),(162051736,1625897)] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt344,rt344,rt344,rt4,rt344,rt344,rt344,rt2,rt344,rt344,(173874419,1501573),(173874419,1501573),(173874320,1501573),(162051736,1625897)],
quote90 11901 109511247610 4630291170 227129221 1124171 0 0 [rt2,rt6,rt9,rt3,rt2,rt2,rt0,(182319663,1431605),rt2,rt0,rt6,rt1,rt6,rt2,rt2,rt1,rt9,rt3,rt3,(74563764,3684902),(39989085,6992286),rt0,(232399023,1094403),(153606030,1722373),rt37] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt607,rt607,rt607,rt345,rt345,rt345,rt607,rt345,rt345,rt345,rt607,rt345,rt345,(153606129,1722372),(150686785,1755720),(153606030,1722373),rt37],
quote90 11901 109163877803 4917484568 175919449 1484630 0 0 [rt0,rt0,rt2,rt4,rt0,rt1,rt0,(149302672,1771530),rt1,rt2,(92491171,2947230),rt1,(142773379,1861302),rt0,(197029329,1309738),rt0,rt2,(129760341,2057322),rt1,(61537883,4494634),(33003206,8498744),rt4,(227472135,1122234),(150349559,1759572),(156438598,1690016)] [rt346,rt346,rt346,rt346,rt346,rt346,rt346,rt346,(103982854,2601777),(103982854,2601777),(103982854,2601777),rt347,rt347,rt347,(107987186,2506272),rt347,rt347,rt347,(107987186,2506272),rt347,rt347,(150349658,1759571),(150349658,1759571),(150349559,1759572),(156438598,1690016)],
quote90 11901 108735383403 4933970503 172538294 1512642 0 0 [rt0,rt1,rt1,rt2,rt4,(200908142,1277602),rt1,(147122705,1796432),rt3,(147240583,1795086),(90713499,3008819),rt1,(140778005,1891359),rt1,(194275687,1332551),rt3,rt3,(127946835,2089556),rt2,(60677841,4562648),(32541959,8622938),rt4,(227146835,1124072),(150134549,1762028),(156387296,1690603)] [rt348,rt348,rt348,rt348,rt348,rt348,rt348,rt348,(101984313,2659492),(101984313,2659492),(101984313,2659492),rt349,rt349,rt349,(106477979,2542267),rt349,rt349,rt349,(106477979,2542267),rt349,rt349,(150134648,1762027),(150134648,1762027),(150134549,1762028),(156387296,1690603)]]
private theorem success : checkAll pk2_13_13_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨16788413783160310,35368297506484636,33381724612285172,46052965181499848,29054379316289516,41199191510731432,42478016494965568,48714185535297848⟩,⟨16788411321542146,29792785465381776,28856273742723860,38852968578312720,25865225816057752,35536628747747728,36227227508997936,42890951132437120⟩,⟨16788410732436482,26086074906535600,23576583344351192,31664656775271664,21940116256350744,29885292080190012,28183681304688344,34919266385348944⟩,⟨14141245055829684,23923825027082044,23576580947246268,29783707068650352,21940113859245820,28037574375215492,28183678907583420,33352848853206668⟩,⟨12757087026976300,23225067000519788,22528207978314480,28660863980316904,21383049487529008,27289398297861428,27135537203072208,32119609340222896⟩,⟨8634872033461151,23014030482064516,19106556701513500,27981389210805584,17438203411057056,26162908128595596,25761391683998796,31062699017751876⟩,⟨22066747548,15503205286447932,16114646044190026,26562143107571048,13843161437243580,24836456852681416,21673056881828996,28933201563548500⟩,⟨21007842596,11780994736565966,13394066341132132,24053768627854336,13843160378338628,22197039878181832,21673055822924044,27190088844463808⟩,⟨17133096352,11780990861819722,8822506123981014,17477016952006050,9617167928150554,19589472823620184,18300953732427500,25308347253074488⟩,⟨16270524036,10335471750324292,8822505261408698,16415112920350904,9617167065578238,18298304071780464,18300952869855184,24448543504533216⟩,⟨15330121216,10335470809921472,8822504321005878,16415111979948084,8940923633884886,18298303131377644,18300951929452364,24448542564130396⟩,⟨6541631540,8716268453139098,7858095661909876,15326652443148514,8940914845395210,16956851827513132,16799003965673546,23567235817522548⟩,⟨2326280700,8716264237788258,6610386316290118,15326648227797674,7640557325114108,16564438880049242,14250941315123526,23174822870058656⟩]
private theorem credit : claim92 pk2_13_13_5_0 mn introIndices startCap (flat92 50737022894369696) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_13_5_0 lg 50737022894369696 ≤ 92605719878500340 := by decide +kernel
theorem cert : Cert pk2_13_13_5_0 vx1 92605719878500340 := approve _ lg mn tickets _ success 50737022894369696 qs92 credit amount
theorem total : totalFee pk2_13_13_5_0 92605719878500340 ≤ 96011834710703835 := by decide +kernel
end pk2_13_13_5_0_v
namespace pk2_13_13_9_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,12214343651,3555968627,1517378813],
![0,84065989384,0,0],
vx0,
![0,0,1267718139,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,258102182424,175105400645,782448265],
![27177763852631,621885520675,0,0],
![44349342326562,0,0,2174],
![0,457918437512,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx26
  | some i => match i.val with
    | 1 => ![720380425973,55813535393,13372966690,223248040]
    | 3 => ![1192435681973,68610769150,25407562243,156401479]
    | 4 => ![965260783973,67742778465,18726410010,165374789]
    | 5 => ![1889963928216,123367352253,23091681637,506271992]
    | 7 => ![1889963928216,123367352253,23091681637,506271992]
    | 9 => ![1971971328768,124746916924,26752709504,485656194]
    | 10 => vx26
    | 12 => ![2611272371807,139062696633,39020881697,374080418]
    | 13 => vx26
    | 15 => ![2501596228807,139062562730,33760468117,374080418]
    | 16 => ![3482048307433,172259161782,53641638517,260372434]
    | 17 => ![2480647342208,126255645686,26752709533,470993234]
    | 18 => vx26
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt3,rt0,rt1,rt0,rt1,rt4,rt4,rt253,rt4,rt2,rt310,rt1,rt2,rt19,rt2,rt1,rt0,(140640164,1893435),rt2,(78606947,3491639),(35770377,7832702),rt4,rt1,rt704,rt705] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt214,rt214,rt214,rt20,rt214,rt214,rt214,rt20,rt214,(72566563,3793959),rt706,rt706,rt704,rt705],
quote90 11901 68609985757 6477749825 243927623 1029281 168825088 1548525 [rt0,rt2,rt0,rt1,rt0,rt0,rt0,(249322609,998806),rt2,rt6,rt3,rt6,rt0,rt3,rt2,rt2,rt2,rt0,rt6,(111578440,2420620),(44414176,6281918),rt0,rt2,rt707,rt708] [rt137,rt137,rt137,rt137,rt137,rt137,rt137,rt137,rt6,rt6,rt137,rt165,rt165,rt165,rt9,rt165,rt165,rt165,rt137,rt165,rt165,rt709,rt709,rt707,rt708],
quote90 11901 67741991528 6511145227 235774487 1075336 165795388 1583134 [rt1,rt0,rt4,rt0,rt1,rt4,rt1,(202925723,1260891),rt1,rt0,rt3,rt2,rt3,rt0,rt0,rt1,rt3,(158270141,1669095),rt4,(93273915,2920111),(40254380,6944631),rt4,rt1,(143253467,1854070),(150153723,1761809)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt474,rt474,rt474,rt3,rt474,rt474,rt474,rt3,rt474,(81663159,3355001),(143253566,1854068),(143253566,1854068),(143253467,1854070),(150153723,1761809)],
quote90 11901 123366550277 4211176221 202924386 1260898 0 0 [rt0,rt0,rt0,rt1,rt0,rt0,rt2,rt44,rt14,rt3,rt49,rt3,rt264,rt2,rt1,rt3,rt164,rt256,rt1,rt66,rt242,rt1,rt1,rt29,rt23] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt11,rt11,rt11,rt8,rt11,rt11,rt11,rt8,rt11,rt243,rt34,rt34,rt29,rt23],
quote90 11901 123366550277 4061973469 211850218 1210478 0 0 [rt0,rt0,rt1,rt1,rt0,rt4,rt0,rt44,rt1,rt0,rt49,rt2,rt264,rt0,rt2,rt0,rt0,rt256,rt1,rt66,rt242,rt19,rt1,rt29,rt23] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt11,rt11,rt11,rt8,rt11,rt11,rt11,rt8,rt11,rt243,rt34,rt34,rt29,rt23],
quote90 11901 124746126335 4120632867 245437632 1020751 0 0 [rt1,rt0,rt1,rt0,rt2,rt4,rt0,(185782646,1402915),rt0,rt2,(139165230,1915653),rt3,(156208120,1692649),rt2,rt0,rt2,(213353994,1201984),(141970577,1873395),rt1,(86510619,3157241),(36108754,7757520),rt4,(214177941,1197330),rt717,(149692621,1767076)] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt608,rt608,rt608,rt116,rt116,rt116,rt608,rt116,rt116,rt116,rt608,rt116,(73253020,3756475),rt718,rt718,rt717,(149692621,1767076)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt4,rt0,rt0,rt1,rt3,rt4,rt0,rt44,rt4,rt1,rt49,rt2,rt264,rt4,rt578,rt0,rt164,rt256,rt4,rt66,rt242,rt4,rt78,rt29,rt23] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt11,rt11,rt11,rt8,rt11,rt11,rt11,rt8,rt11,rt243,rt34,rt34,rt29,rt23],
quote90 11901 139061779088 2993980372 202924386 1260898 0 0 [rt2,rt1,rt1,rt0,rt0,rt0,rt2,rt4,rt0,rt3,rt0,rt9,rt6,rt6,rt6,rt2,rt0,rt2,rt14,(120122049,2239837),(47814989,5823649),rt1,rt2,(149965501,1763959),(150994660,1752203)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt6,rt350,rt350,rt350,rt9,rt350,rt350,rt350,rt3,rt350,rt350,(149965600,1763958),(149965600,1763958),(149965501,1763959),(150994660,1752203)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt4,rt0,rt4,rt0,rt1,rt1,rt44,rt1,rt2,rt49,rt1,rt264,rt4,rt0,rt0,rt164,rt256,rt2,rt66,rt242,rt4,rt78,rt29,rt23] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt11,rt11,rt11,rt8,rt11,rt11,rt11,rt8,rt11,rt243,rt34,rt34,rt29,rt23],
quote90 11901 139061779088 2432233559 309728989 783613 0 0 [rt2,rt3,rt1,rt1,rt1,rt0,rt0,(234447632,1082831),rt6,rt3,(176541706,1479475),rt0,rt2,rt6,rt0,rt6,rt2,(180100502,1449990),rt0,(105709956,2560585),(45806708,6084742),rt4,rt1,(146362478,1807238),(150771287,1754754)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt475,rt475,rt475,rt2,rt475,rt475,rt475,rt2,rt475,(92927042,2932129),(146362577,1807236),(146362577,1807236),(146362478,1807238),(150771287,1754754)],
quote90 0 172258364178 0 202924386 1260898 0 0 [rt1,rt1,rt1,rt1,rt4,rt1,rt0,rt4,rt4,rt0,rt0,rt4,rt2,rt19,rt2,rt2,rt1,rt1,rt0,(160178917,1647291),(63759764,4336246),rt1,(242042116,1039932),(159979718,1649566),(152768134,1731944)] [rt273,rt273,rt273,rt273,rt273,rt273,rt273,rt273,rt1,rt0,rt0,rt351,rt351,rt351,rt2,rt351,rt351,rt351,rt273,rt351,rt351,(159979817,1649565),(159979817,1649565),(159979718,1649566),(152768134,1731944)],
quote90 11901 126254856140 3945933865 245437632 1020751 0 0 [rt9,rt3,rt14,rt9,rt2,rt2,rt0,(185782646,1402915),rt3,rt0,rt3,rt1,rt3,rt0,rt6,rt0,rt6,rt6,rt6,(86510619,3157241),(45423117,6139057),rt2,(214177941,1197330),rt717,rt23] [rt352,rt352,rt352,rt352,rt352,rt352,rt352,rt352,rt609,rt609,rt609,rt116,rt116,rt116,rt609,rt116,rt116,rt116,rt609,rt116,(92148860,2959089),rt718,rt718,rt717,rt23],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt1,rt2,rt4,rt0,rt4,rt0,rt44,rt4,rt2,rt49,(300165209,817227),rt264,rt4,rt578,rt0,rt3,rt256,rt0,rt66,rt242,rt4,rt78,rt29,rt23] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt11,rt11,rt11,rt8,rt11,rt11,rt11,rt8,rt11,rt243,rt34,rt34,rt29,rt23],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt0,rt2,rt1,rt1,(265421550,939344),rt1,rt44,rt19,rt1,rt49,rt4,rt264,rt4,rt2,rt1,rt164,rt256,rt2,rt66,rt242,rt1,rt78,rt29,rt23] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt11,rt11,rt11,rt8,rt11,rt11,rt11,rt8,rt11,rt243,rt34,rt34,rt29,rt23]]
private theorem success : checkAll pk2_13_13_9_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22559340273921968,41139223997246288,39152651103046824,51823891672261496,34825305807051168,46970118001493088,48248942985727216,54485112026059504⟩,⟨22559337904140544,35563712047980172,34627200325322256,44623895160911104,31636152398656148,41307555330346120,41998154091596328,48661877715035512⟩,⟨20977256139468840,30254602743340668,29347510342094012,37435583773014480,27711043254093556,35656219077932796,33954608302431156,40690193383091760⟩,⟨15381471789638340,28097078478726324,29347508543496372,35554634664900452,26858113747074432,33808501971465564,33954606503833516,39123776449456768⟩,⟨13905445810670368,27188819112827920,27795724936707324,34230994806422948,25302330585382804,32874670723642204,32735308565212132,37869909090048120⟩,⟨6800711556706768,26929538724054356,26059439899897036,33350722698667900,20289158097604436,30438213661992652,31069423829141796,36746173193124544⟩,⟨4409384130218842,17480770644897154,20556945515093240,31516098133457456,15882227574338570,28633367551764756,26240546905549112,34137357213508528⟩,⟨4409375424651426,14342410398509538,18124997073026788,28884870967070660,15882218868771154,25571896334134644,26240538199981696,32241377734701440⟩,⟨5041097792,12583235826660896,15381872353490308,25976378463497028,10791457774571260,23002524461696552,22479065945726664,29959192102951740⟩,⟨4381698356,11039280469646356,15381871694090872,24676438404096776,10791457115171824,21504233411238800,22479065286327228,29041384553095240⟩,⟨4269455408,11039280357403408,15381871581847924,24676438291853828,10791457002928876,21504233298995852,22479065174084280,29041384440852292⟩,⟨3432261952,9456725955154470,9439762997047236,23343999569659528,10585472456513248,19968484810967620,20025232021298532,28100631540940344⟩,⟨2024723792,9456724547616310,8406202415864724,17862924938757242,9784902457694032,19467923457914548,18191102848834964,27874123849055480⟩]
private theorem credit : claim92 pk2_13_13_9_0 mn introIndices startCap (flat92 56507947506836408) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_13_9_0 lg 56507947506836408 ≤ 97742240617576470 := by decide +kernel
theorem cert : Cert pk2_13_13_9_0 vx1 97742240617576470 := approve _ lg mn tickets _ success 56507947506836408 qs92 credit amount
theorem total : totalFee pk2_13_13_9_0 97742240617576470 ≤ 101148355449779965 := by decide +kernel
end pk2_13_13_9_0_v
namespace pk2_13_1_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,7598055217,0,1673912072],
![0,160336028055,0,0],
![0,0,1651183765,0],
vx37,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,851873259505,206057998896,0],
![76995965276937,0,0,285896659],
![0,231075016598,0,0],
vx0,
![0,183304114273,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx12
  | some i => match i.val with
    | 1 => ![720380378870,55813541633,13372966706,223247475]
    | 3 => vx38
    | 4 => ![1073239900602,68528737533,17022420518,181560095]
    | 5 => vx12
    | 7 => vx12
    | 9 => ![2580960863430,136565292670,29628438757,447036002]
    | 10 => vx12
    | 12 => ![3601565078257,155504970142,36476190239,327312732]
    | 13 => vx12
    | 15 => ![3233116480266,145626938080,32691563149,374080418]
    | 16 => vx39
    | 17 => ![3448346564257,138029103436,31969713627,429887234]
    | 18 => vx12
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt2,rt1,rt1,rt2,rt1,rt1,rt206,rt0,rt1,rt252,rt0,rt0,rt2,rt2,rt4,rt0,rt2,rt0,(75551968,3636597),(49203581,5658017),rt1,rt1,rt533,rt534] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt117,rt117,rt117,rt535,rt117,rt117,rt117,rt535,rt117,(61065039,4532027),rt536,rt536,rt533,rt534],
quote90 11901 71742963012 6357210965 250671290 991188 179202845 1457427 [rt1,rt2,rt0,rt0,rt0,rt1,rt2,(231107334,1101700),rt1,rt9,rt0,rt9,rt1,rt3,rt9,rt0,rt1,rt0,rt3,(95700350,2841707),(62268977,4441229),rt2,(249729081,996510),rt537,rt538] [rt82,rt82,rt82,rt82,rt82,rt82,rt82,rt82,rt3,rt6,rt2,rt83,rt83,rt83,rt3,rt83,rt83,rt83,rt3,rt83,rt83,rt539,rt539,rt537,rt538],
quote90 11901 68527953159 6480905966 223979160 1141965 168538756 1551796 [rt2,rt1,rt2,rt1,rt4,rt1,rt4,(205380209,1247026),rt0,rt0,rt0,rt2,rt3,rt3,rt2,rt3,rt1,rt1,rt0,(85550471,3196412),(55664790,4983933),rt4,(245890008,1018196),rt540,rt541] [rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt60,rt84,rt84,rt84,rt542,rt84,rt84,rt84,rt542,rt84,rt84,rt543,rt543,rt540,rt541],
quote90 11901 134544546632 3767153075 202924386 1260898 0 0 [rt0,rt0,rt1,rt0,rt2,rt3,rt2,rt36,rt3,rt6,rt74,rt3,rt0,rt9,rt2,rt0,(178282247,1465054),rt0,rt1,rt133,rt134,rt3,rt85,rt32,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt5,rt15,rt15,rt15,rt61,rt15,rt15,rt15,rt6,rt15,rt15,rt33,rt33,rt32,rt30],
quote90 11901 134544546632 3604922226 202924386 1260898 0 0 [rt1,rt3,rt1,rt1,rt3,rt4,rt0,rt36,rt1,rt1,rt0,rt1,rt1,rt0,rt0,rt1,(178282247,1465054),rt269,rt0,rt133,rt134,rt0,rt85,rt32,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt15,rt15,rt15,rt61,rt15,rt15,rt15,rt6,rt15,rt15,rt33,rt33,rt32,rt30],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt2,rt1,rt2,rt1,rt0,rt4,rt0,rt1,rt4,rt1,rt0,rt1,rt0,rt4,rt0,rt0,(211348765,1213311),rt0,rt4,(85697540,3190412),(49279337,5649021),rt4,(245945635,1017882),rt544,rt545] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt86,rt86,rt86,rt546,rt86,rt86,rt86,rt546,rt86,rt86,rt547,rt547,rt544,rt545],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt0,rt0,rt1,rt1,rt1,rt3,rt36,rt1,rt0,rt0,rt3,rt0,rt4,rt548,rt3,rt0,rt0,rt0,rt133,rt134,rt4,rt1,rt32,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt15,rt15,rt15,rt61,rt15,rt15,rt15,rt61,rt15,rt15,rt33,rt33,rt32,rt30],
quote90 11901 155504188959 2272907613 327800896 720094 0 0 [rt0,rt3,rt0,rt2,rt1,rt2,rt4,rt4,rt2,rt3,rt1,rt2,rt6,rt6,rt6,rt1,rt2,rt2,rt109,(104458503,2590432),(67967614,4059567),rt2,rt1,rt661,rt662] [rt154,rt154,rt154,rt154,rt154,rt154,rt154,rt154,rt14,rt109,rt3,rt155,rt155,rt155,rt3,rt155,rt155,rt155,rt14,rt155,rt155,rt663,rt663,rt661,rt662],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt3,rt19,rt1,rt4,rt2,rt4,rt4,rt36,rt4,rt0,rt74,rt1,rt1,rt4,rt2,rt4,rt0,rt2,rt1,rt133,rt134,rt19,rt85,rt32,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt15,rt15,rt15,rt61,rt15,rt15,rt15,rt61,rt15,rt15,rt33,rt33,rt32,rt30],
quote90 11901 145626153843 2118697106 202924386 1260898 0 0 [rt0,rt1,rt1,rt3,rt0,rt1,rt3,rt1,rt6,rt6,rt0,rt0,rt0,rt9,rt1,rt14,rt1,rt2,rt1,(94089660,2891849),(61220955,4519697),rt1,(249119857,999951),(164657814,1596128),rt664] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt602,rt602,rt602,rt156,rt156,rt156,(161719977,1629687),rt156,rt156,rt156,(161719977,1629687),rt156,rt156,rt665,rt665,(164657814,1596128),rt664],
quote90 0 184455011816 0 170456489 1529890 0 0 [rt1,rt0,rt4,rt0,rt4,rt1,rt3,(316142492,761071),rt4,rt0,rt1,rt1,rt0,rt1,rt4,rt4,rt1,rt2,rt1,(129248467,2065032),(84097616,3255683),rt4,rt4,rt549,rt550] [rt77,rt77,rt77,rt77,rt77,rt77,rt77,rt77,rt2,rt1,rt0,rt87,rt87,rt87,rt3,rt87,rt87,rt87,rt0,rt87,rt87,rt551,rt551,rt549,rt550],
quote90 11901 138028098627 3464729083 250671290 991188 0 0 [rt6,rt3,rt6,rt3,rt1,rt1,rt0,rt1,rt1,rt1,rt9,rt2,rt3,rt0,rt2,rt0,rt14,rt2,rt6,(92111991,2960367),(65162028,4237497),rt4,(248371826,1004177),(164163396,1601776),(164062309,1602931)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,(153700445,1721295),(161638828,1630614),rt476,rt476,rt476,(161638828,1630614),rt476,rt476,rt476,(161638828,1630614),rt476,(80870573,3387336),(164163495,1601775),(164163495,1601775),(164163396,1601776),(164062309,1602931)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt2,rt1,rt4,rt2,rt1,rt0,rt36,rt4,rt1,rt74,rt1,rt0,rt1,rt548,rt4,rt3,rt2,rt4,rt133,rt134,rt4,rt85,rt32,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt15,rt15,rt15,rt61,rt15,rt15,rt15,rt61,rt15,rt15,rt33,rt33,rt32,rt30],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt1,rt1,rt1,rt4,rt1,rt36,rt3,rt0,rt0,rt1,rt0,rt1,rt2,rt4,rt0,rt269,rt0,rt133,rt134,rt1,rt1,rt32,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt15,rt15,rt15,rt61,rt15,rt15,rt15,rt61,rt15,rt15,rt33,rt33,rt32,rt30]]
private theorem success : checkAll pk2_13_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨31581905597510828,50161789320835144,48175216426635688,60846456995850352,43847871130640032,55992683325081952,57271508309316080,63507677349648368⟩,⟨31581904874144748,44586279017984376,43649767295326464,53646462130915312,40658719368660352,50330122300350328,51020721061600528,57684444685039728⟩,⟨27425051911747028,37460561448363360,38370077324810248,46458150755730712,36733610236809792,44678786060649256,42977175285147416,49712760365808000⟩,⟨20403226782847108,35126718414900876,38370073718467840,44577199839871920,34060820737151692,42831067146437200,42977171678805008,48146341624428240⟩,⟨18835198251244488,34075036960675688,36373753911780696,43016186513707072,32518731600418408,41623933170040984,41579087161698080,46862105752726808⟩,⟨17836639974638878,33605014528637100,32059036380504732,41898542419567168,27204975640999668,38272636823441680,39643323308536824,45654924631122048⟩,⟨8695161087497296,23752513115500372,27995493398600064,39528961870501304,22656986508493760,35999179146857344,34185034387234240,42600583916013784⟩,⟨8695159935201168,20137343527576468,26104371579435812,36759852903273176,21758973953662252,32795807734068328,34185033234938112,40580066210187840⟩,⟨16189594880,14204655068274006,22622528538936380,33435350316481332,14009845657893782,28214484536572904,29954187565473888,37948624671228720⟩,⟨15812888176,12461754215655754,22622528162229676,32108623341302856,14009845281187078,26471583683954652,29954187188767184,36967711766208536⟩,⟨15547252624,12461753950020202,22622527896594124,32108623075667304,14009845015551526,26471583418319100,29954186923131632,36967711500572984⟩,⟨5089445196,10420751534098534,11708161322357860,30748717854426308,14009834557744098,24685099972702336,25717990790656760,35962265701244244⟩,⟨4986879784,10420751431533122,11708161219792448,22128907664445788,13342699718593024,24005845182584360,25050855951505688,35714001415497024⟩]
private theorem credit : claim92 pk2_13_1_0_0 mn introIndices startCap (flat92 65530510389422856) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_1_0_0 lg 65530510389422856 ≤ 115943054765214024 := by decide +kernel
theorem cert : Cert pk2_13_1_0_0 vx1 115943054765214024 := approve _ lg mn tickets _ success 65530510389422856 qs92 credit amount
theorem total : totalFee pk2_13_1_0_0 115943054765214024 ≤ 119349169597417519 := by decide +kernel
end pk2_13_1_0_0_v
namespace pk2_13_4_4_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,20304686205,2311760051,87069487],
![0,190435609199,0,0],
![0,0,0,1782614014],
![1000725909116,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,832823854550,209029834520,0],
![28955383699417,0,0,0],
![0,390622323692,0,0],
![48329901610321,0,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx13
  | some i => match i.val with
    | 1 => ![720380385321,55813538277,13372966862,223247992]
    | 3 => ![1438240626333,71799658511,20643143442,147047162]
    | 4 => ![1078171988491,68307964154,16944591142,182449752]
    | 5 => vx13
    | 7 => vx13
    | 9 => ![1328604283696,108586635130,24158995912,556381394]
    | 10 => vx13
    | 12 => ![2450463278836,124116687712,33138187117,414075582]
    | 13 => vx13
    | 15 => ![2107390637146,128608759384,29614213287,454329242]
    | 16 => ![3354121181995,166330460872,42420373637,323406662]
    | 17 => ![2291493577216,114426748335,29519740757,485656462]
    | 18 => vx13
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt4,rt0,rt0,rt315,rt4,rt263,rt0,rt2,rt316,rt1,(181879967,1435248),rt0,rt1,rt2,(160055095,1648705),(165302570,1588763),rt0,(64899010,4256019),(42043006,6642559),rt1,(241158456,1044923),rt553,rt554] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt89,rt89,rt89,rt555,rt89,rt89,rt89,rt555,rt89,rt89,rt556,rt556,rt553,rt554],
quote90 11901 71798871882 6355059915 202924386 1260898 179386294 1455908 [rt0,rt0,rt2,rt2,rt2,rt0,rt1,(198934493,1293954),rt1,rt2,(142073891,1871838),rt2,rt2,rt3,rt6,rt3,rt2,rt1,rt14,(84817302,3226323),(55187741,5027531),rt0,(248692317,1002366),rt557,rt558] [rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt3,rt3,rt6,rt91,rt91,rt91,(148838090,1776837),rt91,rt91,rt91,rt3,rt91,rt91,rt559,rt559,rt557,rt558],
quote90 11901 68307182622 6489399940 222955085 1147750 167768165 1560598 [rt0,rt0,rt2,rt0,rt4,rt4,rt19,(173250103,1506745),rt2,(189360624,1373272),(116663249,2306266),rt0,rt2,rt3,rt0,rt2,rt0,(191061494,1359180),rt4,(74684282,3678321),(48594523,5730342),rt19,rt0,rt560,rt561] [rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt188,rt188,rt188,rt93,rt93,rt93,rt188,rt93,rt93,rt93,rt188,rt93,rt93,rt562,rt562,rt560,rt561],
quote90 11901 108585844240 4798309674 170456489 1529890 0 0 [rt1,rt0,rt0,rt0,rt2,rt54,rt4,rt47,rt14,rt3,rt48,rt14,rt603,rt9,rt1,rt3,rt240,rt3,rt1,rt135,rt136,rt0,rt85,rt32,rt30] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt16,rt16,rt16,rt59,rt16,rt16,rt16,rt59,rt16,rt16,rt33,rt33,rt32,rt30],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt2,rt3,rt0,rt1,rt0,rt54,rt1,rt47,rt0,rt58,rt48,rt3,rt603,rt0,rt0,rt0,rt240,rt220,rt2,rt135,rt136,rt1,rt1,rt32,rt30] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt16,rt16,rt16,rt59,rt16,rt16,rt16,rt59,rt16,rt16,rt33,rt33,rt32,rt30],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt0,rt2,rt1,rt1,rt2,rt1,rt0,rt317,rt0,rt318,rt319,rt0,(184516014,1413409),rt1,rt2,rt0,(178856425,1460297),(167698356,1561396),rt4,(72522563,3796361),(42652350,6546967),rt1,(244041976,1028635),rt563,rt564] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt88,rt88,rt88,rt94,rt94,rt94,rt565,rt94,rt94,rt94,rt565,rt94,rt94,rt566,rt566,rt563,rt564],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt6,rt2,rt0,rt1,rt1,rt54,rt1,rt47,rt2,rt58,rt48,rt2,rt2,rt1,rt1,rt0,rt2,rt220,rt1,rt135,rt136,rt4,rt85,rt32,rt30] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt16,rt16,rt16,rt59,rt16,rt16,rt16,rt59,rt16,rt16,rt33,rt33,rt32,rt30],
quote90 11901 124115728434 3649431128 250671290 991188 0 0 [rt0,rt1,rt1,rt1,rt2,rt2,rt0,(230073840,1107538),rt0,rt2,(172933187,1509371),rt6,rt6,rt3,rt6,rt1,rt1,rt2,rt3,(97123085,2800452),(63194703,4376038),rt2,rt4,rt719,rt720] [rt166,rt166,rt166,rt166,rt166,rt166,rt166,rt166,rt6,rt2,rt14,rt167,rt167,rt167,rt9,rt167,rt167,rt167,rt9,rt167,rt167,rt721,rt721,rt719,rt720],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt19,rt2,rt4,rt2,rt54,rt4,rt47,rt1,rt58,rt48,rt4,rt0,rt1,rt1,rt1,rt2,rt220,rt0,rt135,rt136,rt1,rt85,rt32,rt30] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt16,rt16,rt16,rt59,rt16,rt16,rt16,rt59,rt16,rt16,rt33,rt33,rt32,rt30],
quote90 11901 128607973537 2931542212 271689959 917312 0 0 [rt0,rt0,rt2,rt2,rt2,rt2,rt0,(205654200,1245478),rt3,rt3,(148721977,1778164),rt0,rt2,rt6,rt1,rt9,rt0,rt1,rt0,(87468364,3121248),(56912698,4873810),rt4,(249695051,996702),(165037993,1591785),(163734015,1606681)] [rt353,rt353,rt353,rt353,rt353,rt353,rt353,rt353,rt9,rt6,rt6,rt354,rt354,rt354,rt6,rt354,rt354,rt354,rt2,rt354,rt354,(165038092,1591784),(165038092,1591784),(165037993,1591785),(163734015,1606681)],
quote90 0 166329679254 0 202924386 1260898 0 0 [rt4,rt0,rt1,rt3,rt4,rt4,rt4,rt1,rt1,rt2,rt0,rt4,rt0,rt1,rt1,rt1,rt2,rt1,rt2,(122553733,2193134),(79741576,3437802),rt1,(262965683,947976),rt722,rt723] [rt215,rt215,rt215,rt215,rt215,rt215,rt215,rt1,rt610,rt610,rt610,rt168,rt168,rt168,rt1,rt168,rt168,rt168,rt2,rt168,rt168,rt724,rt724,rt722,rt723],
quote90 11901 114425954791 4429413578 202924386 1260898 0 0 [rt2,rt14,rt6,rt2,rt0,rt2,rt2,(204998141,1249184),rt0,rt2,rt6,rt1,rt3,rt0,rt3,rt0,rt6,rt6,rt14,(87209535,3130216),(60283810,4593809),rt4,(249597152,997255),(164973286,1592524),(164108970,1602398)] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt611,rt611,rt611,rt477,rt477,rt477,rt611,rt477,rt477,rt477,rt611,rt477,(74816367,3671501),(163159600,1613242),(163159600,1613242),(164973286,1592524),(164108970,1602398)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt0,rt1,rt0,rt1,rt54,rt1,rt47,rt1,rt58,rt48,rt2,rt2,rt1,rt1,rt2,rt240,rt2,rt0,rt135,rt136,rt4,rt1,rt32,rt30] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt16,rt16,rt16,rt59,rt16,rt16,rt16,rt59,rt16,rt16,rt33,rt33,rt32,rt30],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt3,rt0,rt0,rt3,(310326163,781514),rt54,rt1,rt47,rt2,rt3,rt48,rt4,rt0,rt1,rt567,rt2,rt240,rt220,rt1,rt135,rt136,rt4,rt85,rt32,rt30] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt16,rt16,rt16,rt59,rt16,rt16,rt16,rt59,rt16,rt16,rt33,rt33,rt32,rt30]]
private theorem success : checkAll pk2_13_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22233131806122880,40813015529447200,38826442635247736,51497683204462408,34499097339252080,46643909533694000,47922734517928128,54158903558260416⟩,⟨22233130402471048,35237504546310676,34300992823652760,44297687659241608,31309944896986656,40981347828676624,41671946589926824,48335670213366024⟩,⟨22233129472368720,31530793646467844,29021302084283428,37109375515203904,27384834996282988,35330010820122228,33628400044620584,40363985125281184⟩,⟨19585963341540688,29368543312793048,29021299232957268,35228425354361356,27384832144956828,33482292660926476,33628397193294424,38797567138917680⟩,⟨18201804867059280,28669784840602756,27972925818397444,34105581820399868,26827767327611980,32734116137944384,32580255043155168,37564327180305872⟩,⟨10066930620122994,28458748320161404,26751535550457612,33426107048902664,22425077164328752,31607625966692744,31206109522095856,36507416855848960⟩,⟨9141385993661944,19993729945319704,21984503500117224,32006859627588948,18721890435829992,30281173372699368,27117773401846932,34377918083566460⟩,⟨7697076388869092,17388143110412568,20302905111323512,29600547258628576,18373904815237628,27505855266284548,27117760988899584,32634794010439368⟩,⟨6904978632,12629508887408656,17781737289861098,27158064352013844,14388539521920880,22200411605177148,23909901064246708,30753054216824752⟩,⟨6000700224,11079875838046812,17781736385582690,26007593869557188,14388538617642472,21241898788842760,23909900159968300,29913402618978488⟩,⟨5808805476,11079875646152064,17781736193687942,26007593677662440,14388538425747724,21241898596948012,23909899968073552,29913402427083740⟩,⟨4542900272,9491501431536334,9104937459295952,24828361094124528,10550784280798364,20259422621185424,19655717197194040,29052759200271484⟩,⟨4440134036,9491501328770098,9104937356529716,18596434245165776,10048366095275074,19746664366531136,19153299011670752,28851597282926820⟩]
private theorem credit : claim92 pk2_13_4_4_0 mn introIndices startCap (flat92 56181738913387192) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_4_4_0 lg 56181738913387192 ≤ 101070788591522876 := by decide +kernel
theorem cert : Cert pk2_13_4_4_0 vx1 101070788591522876 := approve _ lg mn tickets _ success 56181738913387192 qs92 credit amount
theorem total : totalFee pk2_13_4_4_0 101070788591522876 ≤ 104514844577991271 := by decide +kernel
end pk2_13_4_4_0_v
namespace pk2_13_5_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,9391072176,1122564932,1837713906],
![0,181419595051,0,0],
vx0,
![467385109169,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,838499891539,0,86904556],
![53947011410518,0,208229530178,0],
vx0,
![0,404875914881,0,1196],
![23260361084506,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx14
  | some i => match i.val with
    | 1 => ![720380425973,55813535393,13372966844,223248600]
    | 3 => ![1438918663973,71808405740,20630001530,147023124]
    | 4 => ![1078943557486,68273422483,16932412624,182587600]
    | 5 => vx14
    | 7 => vx14
    | 9 => ![2105524898479,124746916924,25305879678,485656194]
    | 10 => vx14
    | 12 => ![3052009702435,139062562730,35027975878,374080418]
    | 13 => vx14
    | 15 => ![2701831463239,134868924568,31431017678,401365650]
    | 16 => ![3962057070807,177912093642,44375793500,268752285]
    | 17 => ![2687365096807,130485313828,31282420338,429887234]
    | 18 => vx14
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt2,rt0,rt0,rt4,rt1,rt253,rt4,rt0,rt310,rt1,(191767823,1353329),rt4,rt1,rt1,(168854250,1548192),rt0,rt1,(68466887,4028481),(44328663,6294027),rt19,(241678633,1041985),(159739470,1652311),(162175660,1624482)] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt355,rt355,rt355,(120146235,2239372),rt355,rt355,rt355,(120146235,2239372),rt355,rt355,(159739569,1652309),(159739569,1652309),(159739470,1652311),(162175660,1624482)],
quote90 11901 71807620292 6354723327 256974152 969034 179414999 1455670 [rt1,rt2,rt2,rt0,rt3,rt1,rt1,(216145109,1186218),rt3,rt6,rt2,rt6,rt0,rt14,rt6,rt1,rt1,(226019814,1130438),rt6,(88349174,3090732),(57485812,4823234),rt1,(249198876,999505),(164710042,1595531),(163639078,1607765)] [rt356,rt356,rt356,rt356,rt356,rt356,rt356,rt356,rt6,rt3,rt109,rt357,rt357,rt357,rt6,rt357,rt357,rt357,rt109,rt357,rt357,(164710141,1595530),(164710141,1595530),(164710042,1595531),(163639078,1607765)],
quote90 11901 68272637278 6490729045 222794841 1148655 167647586 1561976 [rt2,rt2,rt1,rt1,rt4,rt4,rt0,(190467405,1364102),rt1,rt1,(163165495,1613175),rt0,rt1,rt3,rt0,rt0,(192904558,1343911),rt0,(282672016,878712),(78218792,3510057),(50894311,5465353),rt4,(245367177,1021149),(162177447,1624461),(162905931,1616140)] [rt358,rt358,rt358,rt358,rt358,rt358,rt358,rt358,(135811505,1966171),(135811505,1966171),(135811505,1966171),rt359,rt359,rt359,(137258954,1944367),rt359,rt359,rt359,(137258954,1944367),rt359,rt359,(162177546,1624460),(162177546,1624460),(162177447,1624461),(162905931,1616140)],
quote90 11901 123366550277 4211176221 211850218 1210478 0 0 [rt1,rt2,rt2,rt0,rt0,rt1,rt2,rt44,rt2,rt9,rt49,rt3,(186735504,1395021),rt2,rt0,rt0,rt725,rt2,rt1,rt579,rt580,rt1,rt85,rt32,rt30] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt9,rt9,rt8,rt45,rt45,rt45,rt244,rt45,rt45,rt45,rt244,rt45,rt45,rt33,rt33,rt32,rt30],
quote90 11901 123366550277 4061973469 211850218 1210478 0 0 [rt0,rt1,rt0,rt4,rt3,rt4,rt0,rt44,rt2,rt2,rt49,rt2,(186735504,1395021),rt2,rt0,rt1,rt725,rt612,rt2,rt579,rt580,rt1,rt85,rt32,rt30] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt45,rt45,rt45,rt244,rt45,rt45,rt45,rt244,rt45,rt45,rt33,rt33,rt32,rt30],
quote90 11901 124746126335 4120632867 232163960 1095731 0 0 [rt0,rt1,rt1,rt2,rt0,rt1,rt0,(175735214,1486156),rt2,rt1,(148590323,1779668),rt3,rt2,rt0,rt1,rt0,(178570534,1462666),rt2,(261667705,952538),(72406640,3802691),(47112538,5914913),rt4,(243168799,1033567),(160724409,1641060),(162485299,1620945)] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,(123679797,2171507),(123679797,2171507),(123679797,2171507),rt360,rt360,rt360,(127059745,2106593),rt360,rt360,rt360,(127059745,2106593),rt360,rt360,(160724508,1641058),(160724508,1641058),(160724409,1641060),(162485299,1620945)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt3,rt0,rt6,rt0,rt1,rt0,rt44,rt1,rt2,rt49,rt0,rt2,rt1,(212405633,1207341),rt1,rt2,rt612,rt2,rt579,rt580,rt1,rt85,rt32,rt30] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt45,rt45,rt45,rt244,rt45,rt45,rt45,rt244,rt45,rt45,rt33,rt33,rt32,rt30],
quote90 11901 139061779088 2993980372 202924386 1260898 0 0 [rt0,rt3,rt0,rt0,rt0,rt3,rt0,rt1,rt1,rt9,rt1,rt3,rt3,rt3,rt6,rt1,rt0,rt1,rt6,(99042521,2744795),(64443616,4288088),rt1,rt4,(167383379,1564994),(164412967,1598925)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt3,rt6,rt6,rt361,rt361,rt361,rt2,rt361,rt361,rt361,rt2,rt361,rt361,(167383478,1564993),(167383478,1564993),(167383379,1564994),(164412967,1598925)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt4,rt2,rt1,rt0,rt4,rt1,rt44,rt4,rt2,rt3,rt4,rt0,rt1,rt6,rt1,rt725,rt612,rt1,rt579,rt580,rt4,rt85,rt32,rt30] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt45,rt45,rt45,rt244,rt45,rt45,rt45,rt244,rt45,rt45,rt33,rt33,rt32,rt30],
quote90 11901 134868128213 2632536325 250671290 991188 0 0 [rt1,rt2,rt3,rt0,rt0,rt0,rt0,(218270894,1174210),rt9,rt14,rt0,rt1,rt1,rt2,rt0,rt2,rt1,rt3,rt0,(89187840,3061676),(58031504,4775079),rt2,rt1,(164919709,1593136),(163699773,1607072)] [rt362,rt362,rt362,rt362,rt362,rt362,rt362,rt362,rt613,rt613,rt613,rt363,rt363,rt363,rt613,rt363,rt363,rt363,rt613,rt363,rt363,(164919808,1593135),(164919808,1593135),(164919709,1593136),(163699773,1607072)],
quote90 0 177911308789 0 250671290 991188 0 0 [rt4,rt2,rt1,rt1,rt1,rt4,rt2,rt1,rt1,rt0,rt2,rt4,rt2,rt1,rt1,rt0,rt1,rt1,rt0,(124652980,2152817),(81107485,3377670),rt0,rt4,(173785994,1502305),(166266424,1577753)] [rt364,rt364,rt364,rt364,rt364,rt364,rt364,rt364,rt2,rt0,rt1,rt365,rt365,rt365,rt2,rt365,rt365,rt365,(218742022,1171548),rt365,rt365,(173786092,1502304),(173786092,1502304),(173785994,1502305),(166266424,1577753)],
quote90 11901 130484423601 3773059817 250671290 991188 0 0 [rt2,rt6,rt6,rt2,rt2,rt2,rt2,(217238969,1180039),rt2,rt0,rt0,rt1,rt2,rt0,rt2,rt2,rt2,rt6,rt6,(88780725,3075781),(57766608,4798455),rt4,(249362105,998583),(164817930,1594299),(163670310,1607408)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt726,rt726,rt366,rt366,rt366,rt726,rt366,rt366,rt366,rt726,rt366,rt366,(164818029,1594298),(164818029,1594298),(164817930,1594299),(163670310,1607408)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt1,rt0,rt19,rt2,rt4,rt0,rt44,rt1,rt0,rt49,rt4,rt2,rt4,rt0,rt2,rt725,rt612,rt1,rt579,rt580,rt4,rt1,rt32,rt30] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt45,rt45,rt45,rt244,rt45,rt45,rt45,rt244,rt45,rt45,rt33,rt33,rt32,rt30],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt0,rt2,rt0,rt1,rt4,rt1,rt44,rt4,rt1,rt49,rt1,rt0,rt4,rt0,rt0,rt2,rt612,rt0,rt579,rt580,rt4,rt85,rt32,rt30] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt45,rt45,rt45,rt244,rt45,rt45,rt45,rt244,rt45,rt45,rt33,rt33,rt32,rt30]]
private theorem success : checkAll pk2_13_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25980839453205752,44560723176530064,42574150282330600,55245390851545272,38246804986334944,50391617180776856,51670442165011000,57906611205343280⟩,⟨25980838082268928,38985212226108552,38048700503450632,48045395339039488,35057652576784532,44729055508474496,45419654269724704,52083377893163888⟩,⟨24398756332572936,33676102936444764,32769010535198100,40857083966118576,31132543447197652,39077719271036896,37376108495535248,44111693576195856⟩,⟨18802972556962004,31518579246049988,32769009310820028,38976135432224112,30279614514398088,37230002738789232,37376107271157176,42545277216780432⟩,⟨17326947131031560,30610320433189120,31217226257068520,37652496126784144,28723831905743996,36296172044003408,36156809885573328,41291410410409312⟩,⟨10222212865382148,30091756475163044,29480941208572412,36772224007343280,23710659406279820,33939494526842440,34490925137817172,40167674501799968⟩,⟨8405153677708598,20190180178440152,23978446957005528,34863518558922120,19695149689377872,32128098185545984,29662048347461404,37558858655420848⟩,⟨7139169461312129,17360674474822466,22194632946065060,32250085942898704,18851159623164940,29143030790716256,29662047840989056,35662887375708820⟩,⟨8294876436,13693249988746966,19183539900695544,29272203300864532,11811366977630386,25233960567236452,25900575628176504,33380701785401600⟩,⟨7521250096,12013096860044488,19183539127069204,28034329717401504,11811366204004046,23587015794885440,25900574854550164,32462894121318188⟩,⟨7301173688,12013096639968080,19183538906992796,28034329497325096,11811365983927638,23587015574809032,25900574634473756,32462893901241780⟩,⟨1734841860,9849920325836064,9970499888328310,26765504300910644,11811360417595810,21898892409784420,21781858571082264,31522136272191460⟩,⟨1632121232,9849920223115436,9970499785607682,19820418376601884,11248914663315470,21325131731637676,21219412816801920,31295629885124124⟩]
private theorem credit : claim92 pk2_13_5_0_0 mn introIndices startCap (flat92 59929449782751240) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_5_0_0 lg 59929449782751240 ≤ 107780318560011662 := by decide +kernel
theorem cert : Cert pk2_13_5_0_0 vx1 107780318560011662 := approve _ lg mn tickets _ success 59929449782751240 qs92 credit amount
theorem total : totalFee pk2_13_5_0_0 107780318560011662 ≤ 111186433392215157 := by decide +kernel
end pk2_13_5_0_0_v
namespace pk2_13_5_4_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,16686636237,2311760051,71581645],
vx0,
![0,194053659167,0,0],
![1000725909116,0,0,1798101856],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,832823854550,1134170159,0],
![28955383699417,0,207895664362,0],
![25074063596046,390622323692,0,0],
vx0,
![23255838014275,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx15
  | some i => match i.val with
    | 1 => ![720380385321,55813538277,13372966861,223247992]
    | 3 => ![1438240626333,71799658511,20643143441,147047162]
    | 4 => ![1078171988491,68307964154,16944591141,182449752]
    | 5 => vx15
    | 7 => vx15
    | 9 => ![1328604283696,108586635130,24158995911,556381394]
    | 10 => vx15
    | 12 => ![2450463278836,124116687712,33138187116,414075582]
    | 13 => vx15
    | 15 => ![2145261973864,121350133624,30003222278,449886462]
    | 16 => ![3354121187091,166330460872,42420373636,323406662]
    | 17 => ![2085273804748,114426742904,28252865591,485656194]
    | 18 => vx15
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt0,rt0,rt3,rt315,(301075995,814026),rt263,rt1,rt605,rt316,rt4,rt0,rt1,(207790834,1233409),rt2,rt2,(165302570,1588763),rt1,(64899010,4256019),(42043006,6642559),rt1,(241158456,1044923),rt553,rt554] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt89,rt89,rt89,rt555,rt89,rt89,rt89,rt555,rt89,rt89,rt556,rt556,rt553,rt554],
quote90 11901 71798871882 6355059915 250671290 991188 179386294 1455908 [rt3,rt4,rt0,rt0,rt1,rt3,rt0,(198934493,1293954),rt2,rt14,(142073891,1871838),rt6,rt1,rt9,rt6,rt2,rt0,rt1,rt14,(84817302,3226323),(55187741,5027531),rt3,rt1,rt557,rt558] [rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt6,rt2,rt3,rt91,rt91,rt91,rt3,rt91,rt91,rt91,rt2,rt91,rt91,rt559,rt559,rt557,rt558],
quote90 11901 68307182622 6489399940 222955085 1147750 167768165 1560598 [rt2,rt0,rt1,rt1,rt1,rt1,rt1,(173250103,1506745),rt0,(189360624,1373272),(116663249,2306266),rt1,(210222129,1219675),rt2,rt1,rt0,rt2,rt2,rt4,(74684282,3678321),(48594523,5730342),rt19,(244859621,1024016),rt560,rt561] [rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt188,rt188,rt188,rt93,rt93,rt93,rt188,rt93,rt93,rt93,rt188,rt93,rt93,rt562,rt562,rt560,rt561],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt2,rt2,rt0,rt0,rt0,rt2,rt0,rt47,rt6,rt9,rt48,rt14,rt0,rt9,rt0,rt0,rt240,rt220,rt2,rt135,rt136,rt0,rt85,rt32,rt30] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt16,rt16,rt16,rt59,rt16,rt16,rt16,rt59,rt16,rt16,rt33,rt33,rt32,rt30],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt0,rt2,rt0,rt19,rt0,rt54,rt2,rt47,rt0,rt58,rt48,rt2,rt603,rt0,rt2,rt2,rt240,rt220,rt2,rt135,rt136,rt4,rt1,rt32,rt30] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt16,rt16,rt16,rt59,rt16,rt16,rt16,rt59,rt16,rt16,rt33,rt33,rt32,rt30],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt0,rt0,rt0,rt0,rt2,rt1,rt0,rt317,rt2,rt318,rt319,rt2,(184516014,1413409),rt0,rt0,rt1,(178856425,1460297),rt2,rt4,(72522563,3796361),(42652350,6546967),rt4,(244041976,1028635),rt563,rt564] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt88,rt88,rt88,rt94,rt94,rt94,rt565,rt94,rt94,rt94,rt565,rt94,rt94,rt566,rt566,rt563,rt564],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt0,rt0,rt0,rt1,rt54,rt1,rt47,rt2,rt58,rt48,rt1,rt2,rt0,rt567,rt2,rt2,rt220,rt1,rt135,rt136,rt4,rt85,rt32,rt30] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt16,rt16,rt16,rt59,rt16,rt16,rt16,rt59,rt16,rt16,rt33,rt33,rt32,rt30],
quote90 11901 124115728434 3649431128 202924386 1260898 0 0 [rt0,rt0,rt2,rt2,rt2,rt2,rt2,(230073840,1107538),rt2,rt109,(172933187,1509371),rt2,rt3,rt9,rt3,rt0,rt2,rt2,rt2,(97123085,2800452),(63194703,4376038),rt0,rt4,rt719,rt720] [rt166,rt166,rt166,rt166,rt166,rt166,rt166,rt166,rt6,rt6,rt6,rt167,rt167,rt167,rt3,rt167,rt167,rt167,rt3,rt167,rt167,rt721,rt721,rt719,rt720],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt19,rt1,rt4,rt2,rt54,rt4,rt47,rt2,rt58,rt48,rt4,rt2,rt1,rt1,rt1,rt2,rt220,rt0,rt135,rt136,rt1,rt85,rt32,rt30] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt16,rt16,rt16,rt59,rt16,rt16,rt16,rt59,rt16,rt16,rt33,rt33,rt32,rt30],
quote90 11901 121349343159 3278238632 202924386 1260898 0 0 [rt2,rt0,rt0,rt1,rt0,rt2,rt2,(208355648,1230218),rt6,rt6,(151394633,1747634),rt1,rt0,rt9,rt1,rt6,rt0,rt2,rt2,(88534141,3084324),(57606164,4812614),rt0,(250098168,994425),(165304438,1588742),(163811146,1605800)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt3,rt367,rt367,rt367,rt6,rt367,rt367,rt367,rt6,rt367,rt367,(165304536,1588741),(165304536,1588741),(165304438,1588742),(163811146,1605800)],
quote90 0 166329679254 0 250671290 991188 0 0 [rt4,rt1,rt19,rt2,rt4,rt4,rt1,rt4,rt0,rt2,rt0,rt4,rt2,rt0,rt4,rt0,rt0,rt2,rt0,(122553733,2193134),(79741576,3437802),rt4,rt4,rt722,rt723] [rt215,rt215,rt215,rt215,rt215,rt215,rt215,rt1,rt610,rt610,rt1,rt168,rt168,rt168,rt1,rt168,rt168,rt168,rt1,rt168,rt168,rt724,rt724,rt722,rt723],
quote90 11901 114425954791 4429413578 250671290 991188 0 0 [rt3,rt3,rt109,rt3,rt1,rt0,rt0,(196200395,1316605),rt0,rt2,rt14,rt0,rt6,rt0,rt14,rt2,rt6,rt6,rt6,(83738644,3270328),(56507721,4909547),rt4,(248284328,1004671),(164105563,1602436),(163688970,1607195)] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt2,rt2,rt2,rt478,rt478,rt478,rt2,rt478,rt478,rt478,rt2,rt478,(70129980,3927007),(164105662,1602435),(164105662,1602435),(164105563,1602436),(163688970,1607195)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt4,rt2,rt1,rt1,rt3,rt54,rt0,rt47,rt2,rt58,rt48,rt1,rt2,rt0,rt567,rt2,rt2,rt220,rt0,rt135,rt136,rt19,rt1,rt32,rt30] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt16,rt16,rt16,rt59,rt16,rt16,rt16,rt59,rt16,rt16,rt33,rt33,rt32,rt30],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt2,rt0,rt0,rt2,rt1,rt54,rt4,rt47,rt0,rt58,rt48,rt1,rt0,rt0,rt567,rt2,rt240,rt2,rt2,rt135,rt136,rt1,rt1,rt32,rt30] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt16,rt16,rt16,rt59,rt16,rt16,rt16,rt59,rt16,rt16,rt33,rt33,rt32,rt30]]
private theorem success : checkAll pk2_13_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19634233893281176,38214117616605504,36227544722406040,48898785291620712,31900199426410384,44045011620852304,45323836605086432,51560005645418720⟩,⟨19634232490149216,32638606633988848,31702094911330928,41698789746919784,28711046984664824,38382449916354800,39073048677605000,45736772301044200⟩,⟨19634231560314176,28931895734413296,26422404172228888,34510477603149360,24785937084228440,32731112908067652,31029502132566040,37765087213226640⟩,⟨16987065429785742,26769645401038100,26422401321202328,32629527442606412,24785934233201880,30883394749171512,31029499281539480,36198669227162728⟩,⟨15602906955595382,26070886929138860,25374027906933556,31506683908935972,24228869416148084,30135218226480476,29981357131691284,34965429268841968⟩,⟨7468032708681964,25859850408720188,24152637639016532,30827209137461588,19826179252887644,29008728055251720,28607211610654772,33908518944407888⟩,⟨6542488082652505,17394832034310268,19385605589107676,29407961716579348,16122992524820582,27682275461689816,24518875490837364,31779020172556908⟩,⟨5098178478130915,14789245199674520,17704007200585344,27001649347890376,15775006904499436,24906957355546420,24518863078161404,30035896099701196⟩,⟨6866659112,12357753955305340,15182839379585134,24559166441737880,9390630848059004,21834210326832780,21311003153970736,28154156306548792⟩,⟨4824459556,10841463926768824,15182837337385578,23408694821360072,9390628805859448,20307388716685524,21311001111771180,27314503570781380⟩,⟨4628744540,10841463731053808,15182837141670568,23408694625645056,9390628610144432,20307388520970508,21311000916056136,27314503375066364⟩,⟨4006616652,9134632408545330,7967817782047269,22229462685884464,9390627988016544,18742397841696224,17358441763447160,26453860792031416⟩,⟨3903859160,9134632305787838,7967817679289777,17102446081218458,8943455314716200,18284885099264880,16911269090146816,26252698874695496⟩]
private theorem credit : claim92 pk2_13_5_4_0 mn introIndices startCap (flat92 53582840999668000) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_5_4_0 lg 53582840999668000 ≤ 98471890677829939 := by decide +kernel
theorem cert : Cert pk2_13_5_4_0 vx1 98471890677829939 := approve _ lg mn tickets _ success 53582840999668000 qs92 credit amount
theorem total : totalFee pk2_13_5_4_0 98471890677829939 ≤ 101878005510033434 := by decide +kernel
end pk2_13_5_4_0_v
namespace pk2_13_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,121904049751,5903164803,176917454],
vx0,
![0,0,0,95030858],
![0,0,0,1097481462],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,127963902655,188475524358,742653688],
![27511926542926,739267292058,0,0],
vx0,
![46809062227817,445051229182,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx16
  | some i => match i.val with
    | 1 => ![720380397552,55813541633,13372966663,223247824]
    | 3 => ![1376691307686,71005454967,21836147925,149227651]
    | 4 => ![1036696670573,70233826244,17599101643,174972924]
    | 5 => vx16
    | 7 => vx16
    | 9 => ![2580960868200,136565463568,29628438662,447036002]
    | 10 => vx16
    | 12 => ![3463500794904,155956847274,37259329742,325173002]
    | 13 => vx16
    | 15 => ![3130190224200,147372741688,33105583597,365816201]
    | 16 => ![4358865058450,180742088222,48417439563,252969780]
    | 17 => ![3477787021044,140949764154,31766627147,408433906]
    | 18 => vx16
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt1,rt1,rt1,rt2,rt4,rt19,rt206,rt1,rt1,rt252,rt0,rt0,rt1,rt0,rt1,rt0,rt3,rt0,(87201231,3130503),rt325,rt4,rt1,rt727,rt728] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt216,rt216,rt216,rt12,rt216,rt216,rt216,rt12,rt216,(71045592,3877011),rt729,rt729,rt727,rt728],
quote90 11901 71004672770 6385616107 250671290 991188 176780360 1477497 [rt0,rt0,rt0,rt0,rt0,rt3,rt0,(238808870,1058196),rt0,rt6,rt2,rt6,rt0,rt6,rt3,rt1,rt2,rt2,rt6,(110388028,2449011),(59201907,4679368),rt0,rt1,rt730,rt731] [rt169,rt169,rt169,rt169,rt169,rt169,rt169,rt169,rt6,rt3,rt6,rt170,rt170,rt170,rt2,rt170,rt170,rt170,rt9,rt170,rt170,rt732,rt732,rt730,rt731],
quote90 11901 70233040058 6415304075 170456489 1529890 174248471 1498474 [rt4,rt0,rt0,rt1,rt0,rt4,rt1,(209384940,1224404),rt1,rt0,rt0,rt2,rt0,rt1,rt0,rt0,rt2,rt0,rt4,(98779683,2752416),(52976264,5244061),rt4,(232673622,1092852),rt733,rt734] [rt75,rt75,rt75,rt75,rt75,rt75,rt75,rt75,rt75,rt75,rt75,rt171,rt171,rt171,rt75,rt171,rt171,rt171,rt75,rt171,rt171,rt735,rt735,rt733,rt734],
quote90 11901 134544546632 3767153075 202924386 1260898 0 0 [rt0,rt3,rt1,rt2,rt3,rt2,rt2,rt36,rt0,rt6,rt0,rt14,rt0,rt3,rt2,rt1,rt0,rt2,rt0,rt245,rt62,rt1,rt2,rt38,rt37] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt26,rt6,rt26,rt26,rt26,rt5,rt26,rt26,rt39,rt39,rt38,rt37],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt3,rt0,rt1,rt1,rt2,rt4,rt0,rt36,rt0,rt0,rt3,rt2,rt254,rt1,rt2,rt1,rt3,rt255,rt3,rt245,rt62,rt4,rt160,rt38,rt37] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt26,rt5,rt26,rt26,rt26,rt5,rt26,rt26,rt39,rt39,rt38,rt37],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt1,rt2,rt2,rt2,rt2,rt4,rt1,rt1,rt1,rt2,rt2,rt0,rt2,rt1,rt1,rt1,(240078367,1051024),(185814315,1402652),rt4,(97346803,2793965),(47259957,5895760),rt4,(232131652,1095914),rt736,rt737] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt172,rt172,rt172,rt28,rt172,rt172,rt172,rt28,rt172,rt172,rt738,rt738,rt736,rt737],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt2,rt2,rt2,rt0,rt4,rt1,rt36,rt1,rt1,rt74,rt1,rt0,rt19,rt4,rt0,rt0,rt255,rt1,rt245,rt62,rt4,rt160,rt38,rt37] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt26,rt5,rt26,rt26,rt26,rt5,rt26,rt26,rt39,rt39,rt38,rt37],
quote90 11901 155956055317 2253091265 202924386 1260898 0 0 [rt2,rt0,rt3,rt3,rt1,rt2,rt0,rt4,rt3,rt2,rt0,rt3,rt9,rt6,rt9,rt1,rt0,rt1,rt14,(118253354,2275726),(63420141,4360162),rt0,(240039311,1051245),rt739,rt740] [rt173,rt173,rt173,rt173,rt173,rt173,rt173,rt173,rt6,rt6,rt14,rt174,rt174,rt174,rt3,rt174,rt174,rt174,rt3,rt174,rt174,rt741,rt741,rt739,rt740],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt4,rt0,rt1,rt1,rt4,rt1,rt36,rt4,rt2,rt74,rt4,rt3,rt4,rt0,rt1,rt2,rt255,rt0,rt245,rt62,rt4,rt160,rt38,rt37] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt26,rt5,rt26,rt26,rt26,rt5,rt26,rt26,rt39,rt39,rt38,rt37],
quote90 11901 147371950203 2035312043 202924386 1260898 0 0 [rt2,rt0,rt2,rt1,rt0,rt2,rt1,(229899826,1108521),rt6,rt2,rt1,rt1,rt0,rt6,rt1,rt6,rt2,rt0,rt0,(106873227,2532840),(57316893,4838141),rt1,(235734911,1075560),rt742,rt37] [rt175,rt175,rt175,rt175,rt175,rt175,rt175,rt175,rt3,rt274,rt274,rt176,rt176,rt176,rt274,rt176,rt176,rt176,rt274,rt176,rt176,rt743,rt743,rt742,rt37],
quote90 0 180741298782 0 202924386 1260898 0 0 [rt4,rt2,rt1,rt1,rt4,rt1,rt2,rt1,rt1,rt0,rt0,rt0,rt1,rt1,rt0,rt4,rt0,rt2,rt1,(148823517,1777004),(79815150,3434311),rt0,rt1,rt744,rt745] [rt177,rt177,rt177,rt177,rt177,rt177,rt177,rt177,rt2,rt3,rt0,rt178,rt178,rt178,rt0,rt178,rt178,rt178,rt0,rt178,rt178,rt746,rt746,rt744,rt745],
quote90 11901 140948964089 3345345283 250671290 991188 0 0 [rt6,rt6,rt9,rt6,rt2,rt2,rt2,(220601518,1161044),rt0,rt2,rt3,rt0,rt2,rt1,rt6,rt1,rt6,rt3,rt9,(103204853,2624100),(63681736,4341741),rt4,(234347391,1083397),(154893821,1707663),rt37] [rt368,rt368,rt368,rt368,rt368,rt368,rt368,rt368,(168220325,1555433),rt2,(168220325,1555433),rt479,rt479,rt479,(168220325,1555433),rt479,rt479,rt479,rt3,rt479,(95886048,2836323),(154893920,1707661),(154893920,1707661),(154893821,1707663),rt37],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt1,rt3,rt4,rt2,rt4,rt0,rt36,rt4,rt2,rt0,rt4,rt0,rt19,rt4,rt4,rt1,rt255,rt1,rt245,rt62,rt0,rt1,rt38,rt37] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt26,rt5,rt26,rt26,rt26,rt5,rt26,rt26,rt39,rt39,rt38,rt37],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt3,rt1,rt1,rt2,rt4,rt1,rt1,rt36,rt0,rt0,rt74,rt0,rt2,rt2,rt2,rt19,rt1,rt0,rt1,rt245,rt62,rt19,rt160,rt38,rt37] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt26,rt5,rt26,rt26,rt26,rt5,rt26,rt26,rt39,rt39,rt38,rt37]]
private theorem success : checkAll pk2_13_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨34587869440453856,53167753163778176,51181180269578704,63852420838793376,46853834973583056,58998647168024968,60277472152259104,66513641192591392⟩,⟨34587869008735824,47592243152575448,46655731429917528,56652426265506376,43664683503251424,53336086434941392,54026685196191600,60690408819630800⟩,⟨30431015786759000,40466525323375312,41376041199822216,49464114630742680,39739574111821760,47684749935661136,45983139160159360,52718724240819960⟩,⟨23409192299420872,38132683931474640,41376039235041616,47583165356445696,37066786253725480,45837032663010912,45983137195378760,51152307141002016⟩,⟨21841165345568000,37081004054999200,39379721006104208,46022153608030584,35524698694741924,44629900264364440,44585054256021576,49868072847050312⟩,⟨15536611545448480,36610980283691176,37187399809257144,44904508174621616,30210941396054136,41278602578496216,42649289063591288,48660890386176464⟩,⟨13373772818891824,26230005474381060,31001459639459388,42534928111360496,25662952749353012,39005145387716616,37191000628093560,45606550156873072⟩,⟨12021880309895216,23143309931645384,29030149490848184,39765819307341784,24764940357730984,35801774138136980,37190999639006816,43586032614256512⟩,⟨6637418712,14267710187435304,25628495189826740,36441316967371656,15369694604203794,29976064212666904,32960154216364248,40954591322119048⟩,⟨4447349352,12517069524971272,25628492999757380,35114588178830528,15369692414134434,28183869432602072,32960152026294888,39973676603736216⟩,⟨4325061068,12517069402682988,25628492877469096,35114588056542244,15369692291846150,28183869310313788,32960151904006604,39973676481447936⟩,⟨3131775976,10722663775193354,13117118037099502,33754692099823596,15369691098561058,26346870712283336,28486806003884588,38968239946641528⟩,⟨3029143248,10722663672560626,13117117934466774,23839778577884152,14637801092748086,25602860755503464,27754915998071616,38719975660826992⟩]
private theorem credit : claim92 pk2_13_8_0_0 mn introIndices startCap (flat92 68536476306462272) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_8_0_0 lg 68536476306462272 ≤ 115816113263374907 := by decide +kernel
theorem cert : Cert pk2_13_8_0_0 vx1 115816113263374907 := approve _ lg mn tickets _ success 68536476306462272 qs92 credit amount
theorem total : totalFee pk2_13_8_0_0 115816113263374907 ≤ 119260169249843302 := by decide +kernel
end pk2_13_8_0_0_v
namespace pk2_13_8_8_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,9115647996,0,186673710],
![0,0,3180774316,0],
![0,0,0,1366273083],
![0,75986688684,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,884436226293,16613878532,780560366],
![27548101686926,0,158491522114,0],
![43410494533817,0,0,2174],
![0,261241050783,0,0],
![0,203406859891,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2458473872530,134545347450,24734594131,470704114]
  | some i => match i.val with
    | 1 => ![720380397552,55813541633,13372966712,223248473]
    | 3 => ![941537924573,67604418281,29328596642,185859347]
    | 4 => ![720380397552,57183323577,22590801762,223247297]
    | 5 => vx41
    | 7 => ![2458473872520,134545347450,24734594086,470704114]
    | 9 => ![2458473872520,134545378567,31359373409,470704114]
    | 10 => vx41
    | 12 => ![3156692286240,148509377862,40458160168,360433330]
    | 13 => ![2458473872520,134545347450,24734594086,470704114]
    | 15 => ![2732983132257,139334450445,36372460448,420298226]
    | 16 => ![3789633790257,191756816875,60449060376,296077922]
    | 17 => ![3100465514940,138028894894,32263710388,429888204]
    | 18 => vx41
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt0,rt0,rt2,rt1,rt4,rt206,rt2,rt2,rt252,rt1,rt1,rt2,rt1,rt4,rt0,rt0,rt2,(79742627,3437752),rt325,rt4,rt1,rt568,rt241] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt118,rt118,rt118,rt12,rt118,rt118,rt118,rt12,rt118,rt569,rt570,rt570,rt568,rt241],
quote90 11901 67603517933 6516472891 229979921 1108068 161720680 1629679 [rt0,rt0,rt2,rt0,rt3,rt2,rt0,rt1,rt3,rt3,rt2,rt2,rt0,rt9,rt6,rt1,rt2,rt0,rt3,(123456680,2175792),rt703,rt0,rt0,rt571,rt572] [rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt14,rt3,rt6,rt119,rt119,rt119,rt6,rt119,rt119,rt119,rt6,rt119,rt9,rt573,rt573,rt571,rt572],
quote90 11901 57182532157 6917412203 175960032 1484294 123734175 2170463 [rt0,rt2,rt0,rt2,rt1,rt19,rt19,rt0,rt0,rt0,rt0,rt1,rt2,rt2,rt1,rt3,rt1,rt3,rt4,(104996968,2577590),rt325,rt4,(221170187,1157832),rt574,rt241] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt120,rt120,rt120,rt12,rt120,rt120,rt120,rt12,rt120,rt569,rt575,rt575,rt574,rt241],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt1,rt0,rt1,rt0,rt1,rt0,rt0,rt36,rt9,rt3,rt0,rt6,rt0,rt6,rt1,rt3,rt0,rt2,rt0,rt66,rt62,rt0,rt78,rt29,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt9,rt11,rt11,rt11,rt6,rt11,rt121,rt34,rt34,rt29,rt23],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt1,rt0,rt0,rt4,rt0,rt4,rt0,rt36,rt2,rt0,rt2,rt1,rt254,rt3,rt2,rt1,rt2,rt255,rt0,rt66,rt62,rt4,rt1,rt29,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt5,rt11,rt11,rt11,rt5,rt11,rt121,rt34,rt34,rt29,rt23],
quote90 11901 134544546632 3728703959 287700604 861038 0 0 [rt2,rt0,rt1,rt2,rt1,rt19,rt0,(217773368,1177020),rt1,rt0,rt0,rt3,rt2,rt4,rt2,rt0,(233379342,1088866),rt0,rt4,(94630486,2873112),rt62,rt4,(217249186,1179981),rt576,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt122,rt122,rt122,rt5,rt122,rt122,rt122,rt5,rt122,rt121,rt577,rt577,rt576,rt23],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt1,rt2,rt0,rt2,rt4,rt0,rt36,rt4,rt2,rt0,rt2,rt0,rt4,rt578,rt0,rt2,rt0,rt3,rt66,rt62,rt19,rt78,rt29,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt5,rt11,rt11,rt11,rt6,rt11,rt121,rt34,rt34,rt29,rt23],
quote90 11901 148508593875 2579695553 202924386 1260898 0 0 [rt0,rt2,rt2,rt4,rt2,rt1,rt0,rt4,rt2,rt2,rt0,rt3,rt3,rt3,rt3,rt0,rt0,rt0,rt9,(119558667,2250657),(57802172,4795317),rt2,rt3,rt747,rt748] [rt179,rt179,rt179,rt179,rt179,rt179,rt179,rt179,rt2,rt9,rt2,rt217,rt217,rt217,rt3,rt217,rt217,rt217,rt2,rt217,(117261971,2294767),rt749,rt749,rt747,rt748],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt1,rt0,rt4,rt0,rt270,rt4,rt36,rt4,rt1,rt2,rt4,rt0,rt4,rt1,rt19,rt164,rt2,rt1,rt66,rt62,rt4,rt1,rt29,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt5,rt11,rt11,rt11,rt5,rt11,rt121,rt34,rt34,rt29,rt23],
quote90 11901 139333643841 2419248391 250671290 991188 0 0 [rt0,rt1,rt0,rt0,rt1,rt1,rt1,rt1,rt6,rt6,rt0,rt1,rt2,rt9,rt0,rt6,rt3,rt0,rt2,(108364971,2497262),(50043632,5558261),rt6,rt1,rt750,rt751] [rt76,rt76,rt76,rt76,rt76,rt76,rt76,rt76,rt76,rt76,rt76,rt218,rt218,rt218,rt76,rt218,rt218,rt218,rt76,rt218,(101522395,2672886),rt752,rt752,rt750,rt751],
quote90 0 191756032809 0 327800896 720094 0 0 [rt1,rt3,rt4,rt0,rt4,rt4,rt2,rt1,rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt4,rt2,rt0,rt2,(174328258,1497813),(69391958,3970885),rt4,(247393939,1009701),rt753,rt754] [rt124,rt124,rt124,rt124,rt124,rt124,rt124,rt124,rt2,rt124,rt2,rt180,rt180,rt180,rt124,rt180,rt180,rt180,rt0,rt180,rt180,rt755,rt755,rt753,rt754],
quote90 11901 138028098627 3464729083 250671290 991188 0 0 [rt3,rt3,rt6,rt6,rt0,rt0,rt1,rt1,rt0,rt2,rt2,rt2,rt14,rt0,rt6,rt2,rt6,rt2,rt14,(97108121,2800886),(56772604,4886172),rt0,(218186323,1174687),(144212019,1839631),rt23] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt144,rt144,rt144,rt480,rt480,rt480,rt144,rt480,rt480,rt480,rt144,rt480,rt6,(140686856,1892732),(140686757,1892733),(144212019,1839631),rt23],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt0,rt2,rt4,rt3,rt4,rt0,rt36,rt1,rt2,rt3,rt4,rt3,rt1,rt578,rt4,rt164,rt0,rt1,rt66,rt62,rt4,rt78,rt29,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt5,rt11,rt11,rt11,rt5,rt11,rt121,rt34,rt34,rt29,rt23],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt1,rt1,rt1,rt4,rt1,rt4,rt36,rt2,rt0,rt74,rt0,rt254,rt2,rt0,rt4,rt0,rt2,rt0,rt66,rt62,rt4,rt78,rt29,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt5,rt11,rt11,rt11,rt5,rt11,rt121,rt34,rt34,rt29,rt23]]
private theorem success : checkAll pk2_13_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨34587878443965524,53167762167289856,51181189273090384,63852429842305056,46853843977094728,58998656171536640,60277481155770784,66513650196103064⟩,⟨34587869902482012,47592244046321648,46655732323663720,56652427159252576,43664684396997624,53336087328687592,54026686089937800,60690409713376984⟩,⟨30431016895941012,40466526432557320,41376042309004208,49464115739924696,39739575221003768,47684751044843160,45983140269341344,52718725350001968⟩,⟨23409193537781444,38132685169835216,41376040473402176,47583166594806272,37066787492086056,45837033901371504,45983138433739312,51152308379362576⟩,⟨21841166727241740,37081005436672928,39379722387777936,46022154989704320,35524700076415648,44629901646038192,44585055637695296,49868074228724048⟩,⟨20917524327302196,37061871465073112,35035033863406356,44904507579543600,30210940800976064,41139866052199744,42649288468513216,48660889791098448⟩,⟨12766131274872652,26449285193450376,31001459102459084,42663753796205944,25254057776286960,39005144850716368,37191000091093256,45606549619872816⟩,⟨12766130818257684,23164051977829568,28532297349079184,39863715219647096,25061882742743184,35703601343597372,37190999634478288,43586032609728136⟩,⟨6730970344,14267710280986936,25379063676164080,36523782204532784,15369694697755426,29976064306218536,32960154309915768,40954591415670720⟩,⟨5587466768,12517070665088688,25379062532660504,35156330934849112,15369693554251850,28183870572719488,32960153166412192,39973677743853648⟩,⟨5313196272,12517070390818192,25379062258390008,35156330660578616,15369693279981354,28183870298448992,32960152892141696,39973677469583152⟩,⟨2976057040,10722663619474420,13117117881380566,33754691944104660,15369690942842122,26346870556564400,28486805848165652,38968239790922592⟩,⟨2873220496,10722663516637876,13117117778544022,23839778421961404,14637800936825334,25602860599580712,27754915842148864,38719975504904240⟩]
private theorem credit : claim92 pk2_13_8_8_0 mn introIndices startCap (flat92 68536488785134864) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_8_8_0 lg 68536488785134864 ≤ 112276832885073565 := by decide +kernel
theorem cert : Cert pk2_13_8_8_0 vx1 112276832885073565 := approve _ lg mn tickets _ success 68536488785134864 qs92 credit amount
theorem total : totalFee pk2_13_8_8_0 112276832885073565 ≤ 115720888871541960 := by decide +kernel
end pk2_13_8_8_0_v
namespace pk2_13_9_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,121904049751,173723815,160483226],
![0,0,5729440989,1208946548],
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
![0,867331087814,188475524358,742652040],
![51502460094183,0,0,0],
![0,444951336081,0,0],
![0,0,0,1648],
![22818528676560,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx17
  | some i => match i.val with
    | 1 => ![720380397552,55813541633,13372966662,223248012]
    | 3 => ![1376691307686,71005454967,21836147924,149227651]
    | 4 => ![1036696670573,70233826244,17599101642,174973112]
    | 5 => vx17
    | 7 => vx17
    | 9 => ![2580960868200,136565292670,29628438661,447036002]
    | 10 => vx17
    | 12 => ![3463500794904,155956847274,37259329741,325172968]
    | 13 => vx17
    | 15 => ![3130190224200,147372741688,33105583386,365816201]
    | 16 => ![4358865054960,180742088222,48417439562,252969714]
    | 17 => ![3037946184000,138028973602,30390910026,429887234]
    | 18 => vx17
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt3,rt0,rt0,rt1,rt1,rt206,rt3,rt1,rt252,rt0,rt2,rt0,rt0,rt4,rt1,rt0,rt1,(87201231,3130503),rt325,rt4,rt1,rt727,rt728] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt216,rt216,rt216,rt12,rt216,rt216,rt216,rt12,rt216,(71045592,3877011),rt729,rt729,rt727,rt728],
quote90 11901 71004672770 6385616107 250671290 991188 176780360 1477497 [rt2,rt1,rt1,rt0,rt1,rt1,rt1,rt1,rt0,rt9,rt0,rt3,rt0,rt2,rt14,rt1,rt1,rt1,rt3,(110388028,2449011),(59201907,4679368),rt1,(237064343,1068050),rt730,rt731] [rt169,rt169,rt169,rt169,rt169,rt169,rt169,rt169,rt2,rt2,rt14,rt170,rt170,rt170,rt6,rt170,rt170,rt170,rt6,rt170,rt170,rt732,rt732,rt730,rt731],
quote90 11901 70233040058 6415304075 170456489 1529890 174248471 1498474 [rt3,rt1,rt0,rt0,rt1,rt1,rt4,rt1,rt0,rt0,rt0,rt0,rt2,rt3,rt1,rt4,rt0,rt1,rt19,(98779683,2752416),(52976264,5244061),rt19,(232673622,1092852),rt733,rt734] [rt75,rt75,rt75,rt75,rt75,rt75,rt75,rt75,rt75,rt75,rt75,rt171,rt171,rt171,rt75,rt171,rt171,rt171,rt75,rt171,rt171,rt735,rt735,rt733,rt734],
quote90 11901 134544546632 3767153075 202924386 1260898 0 0 [rt1,rt0,rt0,rt1,rt2,rt4,rt0,rt36,rt3,rt3,rt0,rt2,rt254,rt3,rt3,rt1,rt1,rt2,rt2,rt245,rt62,rt1,rt0,rt38,rt37] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt9,rt5,rt26,rt26,rt26,rt5,rt26,rt26,rt26,rt5,rt26,rt26,rt39,rt39,rt38,rt37],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt1,rt0,rt0,rt4,rt1,rt4,rt1,rt36,rt2,rt1,rt74,rt2,rt254,rt0,rt3,rt1,rt1,rt255,rt2,rt245,rt62,rt4,rt160,rt38,rt37] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt26,rt5,rt26,rt26,rt26,rt5,rt26,rt26,rt39,rt39,rt38,rt37],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt0,rt0,rt0,rt2,rt3,rt1,rt1,rt601,rt19,rt1,(182142614,1433072),rt2,rt1,rt1,rt2,rt3,(240078367,1051024),rt3,rt19,(97346803,2793965),(47259957,5895760),rt1,(232131652,1095914),rt736,rt737] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt172,rt172,rt172,rt28,rt172,rt172,rt172,rt28,rt172,rt172,rt738,rt738,rt736,rt737],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt0,rt1,rt0,rt1,rt4,rt2,rt36,rt4,rt0,rt0,rt0,rt0,rt4,rt4,rt0,rt0,rt255,rt2,rt245,rt62,rt4,rt1,rt38,rt37] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt26,rt5,rt26,rt26,rt26,rt5,rt26,rt26,rt39,rt39,rt38,rt37],
quote90 11901 155956055317 2253091265 202924386 1260898 0 0 [rt0,rt0,rt0,rt2,rt1,rt0,rt2,rt4,rt0,rt6,rt1,rt6,rt6,rt6,rt14,rt0,rt2,rt0,rt14,(118253354,2275726),(63420141,4360162),rt3,rt1,rt739,rt740] [rt173,rt173,rt173,rt173,rt173,rt173,rt173,rt173,rt6,rt3,rt6,rt174,rt174,rt174,rt109,rt174,rt174,rt174,rt9,rt174,rt174,rt741,rt741,rt739,rt740],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt4,rt1,rt1,rt2,rt1,rt4,rt36,rt4,rt2,rt0,rt19,rt0,rt1,rt1,rt4,rt0,rt2,rt2,rt245,rt62,rt1,rt1,rt38,rt37] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt26,rt5,rt26,rt26,rt26,rt5,rt26,rt26,rt39,rt39,rt38,rt37],
quote90 11901 147371950203 2035312043 250671290 991188 0 0 [rt1,rt0,rt2,rt2,rt1,rt3,rt0,(229899826,1108521),rt6,rt14,rt2,rt1,rt1,rt9,rt0,rt3,rt1,rt1,rt1,(106873227,2532840),(57316893,4838141),rt0,rt1,rt742,rt37] [rt175,rt175,rt175,rt175,rt175,rt175,rt175,rt175,rt274,rt274,rt274,rt176,rt176,rt176,rt274,rt176,rt176,rt176,rt274,rt176,rt176,rt743,rt743,rt742,rt37],
quote90 0 180741298782 0 202924386 1260898 0 0 [rt4,rt1,rt1,rt0,rt1,rt4,rt2,rt1,rt1,rt1,rt2,rt3,rt2,rt1,rt3,rt19,rt2,rt2,rt0,(148823517,1777004),(79815150,3434311),rt4,rt4,rt744,rt745] [rt177,rt177,rt177,rt177,rt177,rt177,rt177,rt177,rt1,rt2,rt0,rt178,rt178,rt178,rt0,rt178,rt178,rt178,rt1,rt178,rt178,rt746,rt746,rt744,rt745],
quote90 11901 138028098627 3464729083 202924386 1260898 0 0 [rt6,rt2,rt6,rt2,rt2,rt0,rt0,(211047925,1215010),rt0,rt0,rt6,rt0,rt14,rt0,rt9,rt0,rt6,rt3,rt6,(99435764,2733392),(55627813,4987196),rt0,rt1,(153951549,1718426),rt37] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt2,rt2,rt481,rt481,rt481,rt2,rt481,rt481,rt481,rt2,rt481,(83759199,3269490),(153951648,1718425),(153951648,1718425),(153951549,1718426),rt37],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt6,rt1,rt1,rt4,rt1,rt4,rt0,rt36,rt4,rt0,rt0,rt4,rt2,rt1,rt1,rt1,rt0,rt2,rt1,rt245,rt62,rt4,rt160,rt38,rt37] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt26,rt5,rt26,rt26,rt26,rt5,rt26,rt26,rt39,rt39,rt38,rt37],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt1,rt3,rt4,rt4,rt1,rt36,rt0,rt0,rt74,rt0,rt0,rt1,rt3,rt1,rt2,rt0,rt2,rt245,rt62,rt4,rt160,rt38,rt37] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt26,rt5,rt26,rt26,rt26,rt5,rt26,rt26,rt39,rt39,rt38,rt37]]
private theorem success : checkAll pk2_13_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨31581894122469132,50161777845793448,48175204951593984,60846445520808656,43847859655598336,55992671850040256,57271496834274384,63507665874606672⟩,⟨31581893691270964,44586267835110592,43649756112452672,53646450948041520,40658708185786568,50330111117476536,51020709878726744,57684433502165936⟩,⟨27425040469409744,37460550006026048,38370065882472936,46458139313393400,36733598794472488,44678774618311888,42977163842810080,49712748923470688⟩,⟨20403217055410560,35126708687464324,38370063991031280,44577190112435360,34060811009715160,42831057419000608,42977161951368424,48146331896991680⟩,⟨18835190172417248,34075028881848456,36373745832953456,43016178434879824,32518723521591168,41623925091213712,41579079082870824,46862097673899568⟩,⟨12530637914525110,33605006652767980,34181426178333924,41898534543698400,27204967765130876,38272628947572992,39643315432668024,45654916755253264⟩,⟨10367799215779296,23224031871268568,27995486036346772,39528954508247928,22656979146240500,35999171784604064,34185027024980948,42600576553760504⟩,⟨9015906759417758,20137336381168084,26024175940370764,36759845756864400,21758966807253492,32795800587659636,34185026088529404,40580059063779144⟩,⟨9304323464,13865982124556066,22622521653664940,33435343431209916,14009838772622366,28214477651301488,29954180680202456,37948617785957312⟩,⟨7166828200,12164633628750054,22622519516169676,32108614695242880,14009836635127102,26471575037894676,29954178542707192,36967703120148560⟩,⟨7047210642,12164633509132496,22622519396552120,32108614575625320,14009836515509544,26471574918277120,29954178423089632,36967703000531000⟩,⟨2677810856,10420749122464192,11708158910723520,30748715442791968,14009832146109758,24685097561067996,25717988379022420,35962263289609904⟩,⟨2575186872,10420749019840208,11708158808099536,22128905252752872,13342697306900112,24005842770891448,25050853539812776,35713999003804112⟩]
private theorem credit : claim92 pk2_13_9_0_0 mn introIndices startCap (flat92 65530501981817008) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_9_0_0 lg 65530501981817008 ≤ 112810138938769931 := by decide +kernel
theorem cert : Cert pk2_13_9_0_0 vx1 112810138938769931 := approve _ lg mn tickets _ success 65530501981817008 qs92 credit amount
theorem total : totalFee pk2_13_9_0_0 112810138938769931 ≤ 116216253770973426 := by decide +kernel
end pk2_13_9_0_0_v
namespace pk2_13_9_8_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,9115647996,173723815,1552946793],
vx0,
![0,0,3007050502,0],
![0,75986688684,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,164765615726,175105400645,780560366],
![27548101686926,719670610567,0,0],
vx0,
![43410494533817,464647910673,0,2174],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2458473872530,134545348558,24734594131,470704114]
  | some i => match i.val with
    | 1 => ![720380397552,55813541633,13372966711,223248473]
    | 3 => ![941537924573,67604418281,29328596642,185859297]
    | 4 => ![720380397552,57183323577,22590801762,223247297]
    | 5 => vx27
    | 7 => vx27
    | 9 => ![2458473872520,134545348558,31359373408,470704114]
    | 10 => ![2458473872530,134545348558,24734594086,470704114]
    | 12 => ![3156692286240,148509377862,40458160168,360433330]
    | 13 => vx27
    | 15 => ![2732983132257,139334450445,36372460447,420298226]
    | 16 => ![3789633790257,191756816875,60449060375,296077922]
    | 17 => ![3100465514940,138028894894,30390910026,429887234]
    | 18 => vx27
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt2,rt0,rt2,rt4,rt1,rt206,rt1,rt0,rt252,rt1,rt0,rt2,rt1,rt0,(196662662,1312776),rt0,rt0,(79742627,3437752),rt325,rt4,rt1,rt568,rt241] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt118,rt118,rt118,rt12,rt118,rt118,rt118,rt12,rt118,rt569,rt570,rt570,rt568,rt241],
quote90 11901 67603517933 6516472891 229979921 1108068 161720680 1629679 [rt2,rt0,rt2,rt1,rt4,rt6,rt4,rt4,rt1,rt9,rt2,rt14,rt1,rt2,rt6,rt0,rt0,(201438523,1273208),rt6,(123456680,2175792),rt703,rt1,rt2,rt571,rt572] [rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt9,rt71,rt6,rt119,rt119,rt119,rt3,rt119,rt119,rt119,rt9,rt119,rt9,rt573,rt573,rt571,rt572],
quote90 11901 57182532157 6917412203 175960032 1484294 123734175 2170463 [rt0,rt2,rt0,rt1,rt4,rt1,rt4,rt0,rt2,rt0,rt0,rt1,rt0,rt0,rt1,rt3,rt0,rt2,rt4,(104996968,2577590),rt325,rt4,(221170187,1157832),rt574,rt241] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt120,rt120,rt120,rt12,rt120,rt120,rt120,rt12,rt120,rt569,rt575,rt575,rt574,rt241],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt1,rt0,rt1,rt2,rt3,rt0,rt0,rt36,rt6,rt6,rt0,rt3,rt2,rt3,rt1,rt0,rt164,rt2,rt1,rt66,rt62,rt0,rt78,rt29,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt5,rt11,rt11,rt11,rt5,rt11,rt11,rt11,rt9,rt11,rt121,rt34,rt34,rt29,rt23],
quote90 11901 134544546632 3604922226 202924386 1260898 0 0 [rt2,rt3,rt2,rt1,rt0,rt1,rt1,rt36,rt2,rt1,rt0,rt0,rt254,rt2,rt3,rt0,rt164,rt255,rt0,rt66,rt62,rt4,rt78,rt29,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt5,rt11,rt11,rt11,rt5,rt11,rt121,rt34,rt34,rt29,rt23],
quote90 11901 134544546632 3728703959 287700604 861038 0 0 [rt1,rt3,rt0,rt0,rt2,rt1,rt2,(217773368,1177020),rt4,rt2,rt0,rt2,rt0,rt4,rt3,rt2,(233379342,1088866),rt3,rt1,(94630486,2873112),rt62,rt1,(217249186,1179981),rt576,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt122,rt122,rt122,rt5,rt122,rt122,rt122,rt5,rt122,rt121,rt577,rt577,rt576,rt23],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt3,rt0,rt2,rt0,rt1,rt270,rt2,rt36,rt1,rt1,rt74,rt0,rt0,rt1,rt578,rt0,rt2,rt0,rt1,rt66,rt62,rt1,rt1,rt29,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt5,rt11,rt11,rt11,rt5,rt11,rt121,rt34,rt34,rt29,rt23],
quote90 11901 148508593875 2579695553 250671290 991188 0 0 [rt0,rt0,rt3,rt1,rt1,rt2,rt1,(280959384,884732),rt2,rt3,rt0,rt2,rt14,rt3,rt6,rt1,rt2,rt2,rt6,(119558667,2250657),(57802172,4795317),rt0,rt2,rt747,rt748] [rt179,rt179,rt179,rt179,rt179,rt179,rt179,rt179,rt6,rt9,rt6,rt217,rt217,rt217,rt9,rt217,rt217,rt217,rt3,rt217,(117261971,2294767),rt749,rt749,rt747,rt748],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt2,rt1,rt2,rt1,rt19,rt36,rt4,rt1,rt0,rt4,rt2,rt1,rt0,rt1,rt164,rt0,rt1,rt66,rt62,rt4,rt78,rt29,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt5,rt11,rt11,rt11,rt5,rt11,rt121,rt34,rt34,rt29,rt23],
quote90 11901 139333643841 2419248391 250671290 991188 0 0 [rt0,rt1,rt1,rt2,rt2,rt3,rt0,rt1,rt14,rt14,rt0,rt0,rt0,rt3,rt0,rt2,rt2,rt0,rt0,(108364971,2497262),(50043632,5558261),rt1,(222444095,1150636),rt750,rt751] [rt76,rt76,rt76,rt76,rt76,rt76,rt76,rt76,rt76,rt76,rt76,rt218,rt218,rt218,rt76,rt218,rt218,rt218,rt76,rt218,(101522395,2672886),rt752,rt752,rt750,rt751],
quote90 0 191756032809 0 250671290 991188 0 0 [rt4,rt1,rt1,rt0,rt4,rt1,rt1,rt1,rt1,rt2,rt0,rt2,rt0,rt3,rt2,rt1,rt3,rt2,rt2,(174328258,1497813),(69391958,3970885),rt4,(247393939,1009701),rt753,rt754] [rt124,rt124,rt124,rt124,rt124,rt124,rt124,rt124,rt2,rt0,rt0,rt180,rt180,rt180,rt124,rt180,rt180,rt180,rt124,rt180,rt180,rt755,rt755,rt753,rt754],
quote90 11901 138028098627 3464729083 202924386 1260898 0 0 [rt3,rt2,rt6,rt6,rt1,rt2,rt0,rt1,rt0,rt3,rt2,rt0,rt6,rt1,rt6,rt0,rt109,rt2,rt9,(91977160,2965038),(56772604,4886172),rt0,(216245597,1185650),(142929279,1858953),rt23] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt2,rt144,rt482,rt482,rt482,rt144,rt482,rt482,rt482,rt144,rt482,rt6,(142929378,1858952),(142929378,1858952),(142929279,1858953),rt23],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt0,rt3,rt4,rt2,rt1,rt0,rt36,rt4,rt1,rt0,rt4,rt254,rt4,rt1,rt4,rt164,rt255,rt0,rt66,rt62,rt1,rt78,rt29,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt5,rt11,rt11,rt11,rt5,rt11,rt121,rt34,rt34,rt29,rt23],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt0,rt3,rt2,rt4,rt4,rt19,rt36,rt0,rt0,rt74,rt0,rt2,rt0,rt2,rt4,rt164,rt2,rt2,rt66,rt62,rt4,rt78,rt29,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt11,rt11,rt5,rt11,rt11,rt11,rt5,rt11,rt121,rt34,rt34,rt29,rt23]]
private theorem success : checkAll pk2_13_9_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨31581898840448460,50161782563772792,48175209669573320,60846450238787992,43847864373577664,55992676568019576,57271501552253720,63507670592586000⟩,⟨31581890451024148,44586264594863784,43649752872205864,53646447707794712,40658704945539760,50330107877229728,51020706638479936,57684430261919136⟩,⟨27425037444483144,37460546981099456,38370062857546352,46458136288466816,36733595769545904,44678771593385216,42977160817883488,49712745898544112⟩,⟨20403214013284220,35126705645337984,38370060948904952,44577187070309032,34060807967588832,42831054376874208,42977158909242088,48146328854865360⟩,⟨18835187119078300,34075025828509500,36373742779614512,43016175381540888,32518720468252228,41623922037874704,41579076029531872,46862094620560608⟩,⟨17911546612343996,34055893750112936,32029056148445172,41898529864583080,27204963086015732,38133888337239112,39643310753552880,45654912076137920⟩,⟨9760153533397006,23443307451974620,27995481360983616,39657776054730392,22248080034809792,35999167109240704,34185022349617788,42600571878397152⟩,⟨9760153076782018,20158074236353820,25526319607603740,36857737478171536,22055905001267504,32697623602121324,34185021893002800,40580054868252352⟩,⟨5175733368,13865977995965970,22373085917860824,33517804446229424,14009834644032270,28214473522711392,29954176551612488,37948613657367168⟩,⟨4032478664,12164630494400518,22373084774606120,32150353176794536,14009833500777566,26471571903545140,29954175408357784,36967699985799000⟩,⟨3758364330,12164630220286184,22373084500491776,32150352902680200,14009833226663232,26471571629430808,29954175134243448,36967699711684664⟩,⟨2720516768,10420749165170104,11708158953429432,30748715485497880,14009832188815670,24685097603773908,25717988421728332,35962263332315816⟩,⟨2617680220,10420749062333556,11708158850592884,22128905295246220,13342697349393460,24005842813384796,25050853582306124,35713999046297460⟩]
private theorem credit : claim92 pk2_13_9_8_0 mn introIndices startCap (flat92 65530509180740304) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_9_8_0 lg 65530509180740304 ≤ 109270853280695061 := by decide +kernel
theorem cert : Cert pk2_13_9_8_0 vx1 109270853280695061 := approve _ lg mn tickets _ success 65530509180740304 qs92 credit amount
theorem total : totalFee pk2_13_9_8_0 109270853280695061 ≤ 112676968112898556 := by decide +kernel
end pk2_13_9_8_0_v
namespace pk2_16_16_16_0_v
private def lg : Ledger := ⟨vx1,![3002692850831,98105984448,15840853138,171181102],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,19875732702,0],
![0,0,0,748032042],
![0,161929269868,0,0],
![2369358793010,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,51787592,1450129401],
![6318493667098,601931794413,169117594633,0],
![7240580939913,29672196872,0,0],
![25852396627036,640653212493,0,285655645],
vx34] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3486888644720,150901786683,27360553123,422344915]
  | some i => match i.val with
    | 1 => ![720380539612,55813550442,13372966973,223248073]
    | 3 => ![1490270503612,71737425729,19634653060,172841573]
    | 4 => ![2048122882332,78655864824,25875724130,136318213]
    | 5 => ![3486888642444,150901786683,27360553496,422344915]
    | 7 => ![3486888644720,150901786683,27360553123,422344915]
    | 9 => ![3936198524544,156791908718,35675498331,383144180]
    | 10 => ![3486888644720,150901786683,27360553496,422344915]
    | 12 => ![4518460652830,166351213740,35681166576,345584220]
    | 13 => ![3486888644720,150901786683,27360553496,422344915]
    | 15 => ![3486888642444,150901786683,37566469963,422344915]
    | 16 => ![5512719527783,186146953846,43700813993,277258335]
    | 17 => ![3952938238283,157066705116,36325688891,382063780]
    | 18 => ![3486888642444,150901786683,27360553496,422344915]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt3,rt3,rt0,rt1,rt0,rt1,rt4,(202873690,1261318),rt0,rt1,rt0,rt1,rt4,rt0,rt2,rt3,rt3,rt4,rt1,(134491869,1986049),(111558485,2421096),rt4,(226174975,1129561),(135464568,1971397),(147337513,1793979)] [rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt201,rt201,rt201,(229833710,1108894),rt201,rt201,rt201,(229833710,1108894),rt201,(108719654,2488803),(148933955,1775742),(149492364,1769364),(135464568,1971397),(147337513,1793979)],
quote90 11901 71736569718 6357456942 250671290 991188 179181867 1457601 [rt1,rt1,rt2,rt0,rt0,rt2,rt2,(246357624,1015554),rt0,rt3,rt2,rt6,rt6,rt14,rt9,rt0,rt1,rt2,rt3,(151647174,1744749),(125655937,2133554),(289777420,853738),(232663769,1092908),(137756521,1936872),(148905517,1776067)] [rt125,rt125,rt125,rt125,rt125,rt125,rt125,rt125,rt125,rt125,rt2,rt151,rt151,rt151,rt4,rt151,rt151,rt151,rt2,rt151,rt151,(152685385,1732890),(153781190,1720372),(137756521,1936872),(148905517,1776067)],
quote90 11901 78655057985 6091273494 250671290 991188 201882877 1269527 [rt0,rt2,rt0,rt0,rt4,rt4,rt4,rt1,rt0,rt2,rt2,rt2,rt2,rt0,rt0,rt1,rt2,rt0,rt4,(168745999,1549429),(135870768,1965278),(302041684,810632),rt1,(139417241,1911856),(150041672,1763089)] [rt257,rt257,rt257,rt257,rt257,rt257,rt257,rt257,rt257,rt257,rt257,rt369,rt369,rt369,(279922077,888378),rt369,rt369,rt369,(279922077,888378),rt369,rt369,(154315284,1714271),(158055896,1671542),(139417241,1911856),(150041672,1763089)],
quote90 11901 150900926971 3117429168 251014179 989982 0 0 [rt1,rt2,rt0,rt2,rt2,rt0,rt1,rt238,rt3,rt3,rt2,rt9,rt2,rt6,rt0,rt2,rt1,rt0,rt1,rt239,rt202,(267659083,931479),rt756,rt43,rt42] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt22,rt22,rt22,rt0,rt22,rt22,rt22,rt0,rt22,rt22,rt223,rt223,rt43,rt42],
quote90 11901 150900926971 2936134752 202924386 1260898 0 0 [rt0,rt2,rt1,rt4,rt0,(314489041,766882),rt2,rt238,rt2,rt0,rt459,rt0,rt0,rt1,rt3,rt0,rt2,rt1,rt2,rt239,rt202,(267659083,931479),rt1,rt43,rt42] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt22,rt22,rt22,rt143,rt22,rt22,rt22,rt143,rt22,rt22,rt223,rt223,rt43,rt42],
quote90 11901 156791053432 2838861632 327298078 721861 0 0 [rt0,rt2,rt2,rt1,rt1,rt1,rt0,rt1,rt1,rt0,rt4,rt1,rt4,rt0,rt3,rt0,rt19,rt0,rt4,(152195097,1738490),(115461020,2329355),rt1,(232871015,1091737),(136099039,1961840),(147771576,1789020)] [rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt152,rt152,rt152,(237873746,1063478),rt152,rt152,rt152,(237873746,1063478),rt152,rt152,(149610634,1768013),(153918171,1718807),(136099039,1961840),(147771576,1789020)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt1,rt1,rt0,rt3,rt0,rt4,rt1,rt238,rt4,rt1,rt459,rt0,rt4,rt1,rt19,rt0,rt0,rt4,rt0,rt239,rt202,rt1,rt756,rt43,rt42] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt22,rt22,rt22,rt1,rt22,rt22,rt22,rt143,rt22,rt22,rt223,rt223,rt43,rt42],
quote90 11901 166350408679 1797252667 250671290 991188 0 0 [rt0,rt0,rt1,rt1,rt2,rt0,rt1,rt1,rt1,rt2,rt2,rt14,rt9,rt14,rt3,rt1,rt1,rt2,rt14,(152210627,1738313),(126122819,2124587),rt4,rt1,(137832426,1935729),(148957446,1775474)] [rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt370,rt370,rt370,rt1,rt370,rt370,rt370,rt0,rt370,rt370,(151862684,1742287),(153922053,1718763),(137832426,1935729),(148957446,1775474)],
quote90 11901 150900926971 3311689297 250671290 991188 0 0 [rt0,rt1,rt4,rt0,rt1,rt4,rt4,rt238,rt0,rt2,rt459,rt4,rt19,rt1,rt3,rt4,rt0,rt4,rt1,rt239,rt202,rt4,rt756,rt43,rt42] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt22,rt22,rt22,rt143,rt22,rt22,rt22,rt143,rt22,rt22,rt223,rt223,rt43,rt42],
quote90 11901 150900926971 1866756331 327800896 720094 0 0 [rt3,rt3,rt1,rt2,rt0,rt2,rt3,rt4,rt9,rt6,rt0,rt1,rt0,rt14,rt1,rt3,rt1,rt0,rt0,(157375842,1679310),rt202,rt4,(234830571,1080668),rt43,rt42] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt3,rt13,rt22,rt22,rt22,rt1,rt22,rt22,rt22,rt0,rt22,rt22,rt223,(155213357,1704012),rt43,rt42],
quote90 0 186146126791 0 250671290 991188 0 0 [rt1,rt1,rt4,rt3,rt1,rt4,rt0,rt4,rt1,rt3,rt4,rt3,rt19,rt1,rt1,rt1,rt2,rt1,rt1,(174182264,1499022),(144328686,1837874),rt1,(241187404,1044760),(140792323,1891143),(150982413,1752343)] [rt132,rt132,rt132,rt132,rt132,rt132,rt132,rt132,rt1,rt1,rt132,rt153,rt153,rt153,(297347149,827132),rt153,rt153,rt153,rt4,rt153,rt153,(156526278,1689015),(159414962,1656017),(140792323,1891143),(150982413,1752343)],
quote90 11901 157065879798 2686602636 250671290 991188 0 0 [rt9,rt9,rt3,rt3,rt3,rt1,rt3,rt1,rt3,rt2,rt3,rt0,rt2,rt2,rt14,rt0,rt2,rt9,rt6,(153976440,1718142),(115767541,2323468),rt2,rt3,(136148873,1961089),rt42] [rt258,rt258,rt258,rt258,rt258,rt258,rt258,rt258,rt258,rt258,rt258,rt371,rt371,rt371,(238505243,1059911),rt371,rt371,rt371,(238505243,1059911),rt371,rt371,(149675380,1767273),(154363507,1713720),(136148873,1961089),rt42],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt3,rt0,rt1,rt4,rt1,rt4,rt0,rt238,rt2,rt2,rt1,rt1,rt4,rt4,rt19,rt1,rt2,rt1,rt0,rt239,rt202,(267659083,931479),rt756,rt43,rt42] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt22,rt22,rt22,rt1,rt22,rt22,rt22,rt143,rt22,rt22,rt223,rt223,rt43,rt42],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt2,rt2,rt0,rt1,rt4,rt1,rt4,rt238,rt2,rt1,rt459,rt3,rt4,rt0,rt1,rt2,rt0,rt4,rt2,rt239,rt202,rt4,rt0,rt43,rt42] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt22,rt22,rt22,rt143,rt22,rt22,rt22,rt1,rt22,rt22,rt223,rt223,rt43,rt42]]
private theorem success : checkAll pk2_16_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨50080661211790104,68660544935114408,66673972040914952,79345212610129616,62346626744919296,74491438939361216,75770263923595344,82006432963927632⟩,⟨50080651581657736,63085025725497360,62148514002839440,72145208838428288,59157466076173336,68828869007863304,69519467769113520,76183191392552704⟩,⟨39651242437985976,50836771859977728,56868823292755752,64956896723676232,49295617412514952,62154310547651272,61475921253092912,68211506333753504⟩,⟨31996330639445348,48235480079276480,55986386559666280,63075943545549696,49295611543904808,59163910926683840,61475915384482768,66645085330106016⟩,⟨30251669108812408,47075535264042816,53320819221221400,60847984850187112,47512878623771424,57645920289399016,59636705328672896,65081650471202352⟩,⟨26523250195897224,45746354993397992,50437174560463952,59126427755212760,41934473877543848,54837742876783608,57136091281880816,63507855667596544⟩,⟨22270605096361568,39649714904885728,43604616291740464,55303541372989824,36533419497431160,51035317227515104,50630846565815320,59683111955115640⟩,⟨17181703319425874,35477107244217784,42291800951103920,52494707667821432,35526908045256992,47553508737195280,50630845689012152,57509723350811464⟩,⟨15604061248,15981124328688544,37269780185503656,49091186343836048,21821605117875604,38177334534890880,45621542164170928,54282461334018280⟩,⟨13635093160,14020250123569868,37269778216535568,47640705091636992,21821603148907516,36170494600644840,45621540195202840,53219769896357280⟩,⟨13486463584,14020249974940292,37269778067905992,47640704943007416,21821603000277940,36170494452015264,45621540046573264,53219769747727704⟩,⟨10377514416,12010352823936772,18784970274612084,46153960568746512,21821599891328772,34113482428656200,40606559788426448,52130509933368272⟩,⟨10273631632,12010352720053988,18784970170729300,30795312617151656,20782476477264352,33060952343596304,39567436374362024,51845912240693976⟩]
private theorem credit : claim92 pk2_16_16_16_0 mn introIndices startCap (flat92 84029273390414704) qs92 = true := by decide +kernel
private theorem amount : price pk2_16_16_16_0 lg 84029273390414704 ≤ 141960191376222087 := by decide +kernel
theorem cert : Cert pk2_16_16_16_0 vx1 141960191376222087 := approve _ lg mn tickets _ success 84029273390414704 qs92 credit amount
theorem total : totalFee pk2_16_16_16_0 141960191376222087 ≤ 145583587718195766 := by decide +kernel
end pk2_16_16_16_0_v
namespace pk2_20_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,11007965315,16282988417,48633289],
![0,198926932525,0,1429109187],
vx0,
![1134809615812,0,0,0],
vx0,
vx0,
vx0,
![0,0,2603110683,0],
vx0,
vx0,
![0,0,0,409476063],
![0,0,33703879623,0],
![0,719380476152,161884933741,0],
![18314362831562,0,0,0],
![28562637026388,306323893315,0,0],
![0,0,0,229720925],
![26360447061981,198547206339,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2458473872530,134545598479,24734593862,470704117]
  | some i => match i.val with
    | 1 => ![720380400234,55813600598,13372966622,223247927]
    | 3 => ![1583343713036,70932431072,17830622178,212434648]
    | 4 => ![1304500022032,58484905128,13372966622,223247297]
    | 5 => vx28
    | 7 => vx28
    | 9 => ![2580960855438,136565387294,29628438560,447630179]
    | 10 => ![2458473872530,134545598479,24734593862,470704117]
    | 12 => ![4237648213257,151091260617,32829438248,381254344]
    | 13 => vx28
    | 15 => ![3986412034216,144918776258,28877586512,409414824]
    | 16 => ![4624133675388,175826082781,42208293170,346189379]
    | 17 => ![3491434596580,145627015656,30564633688,406183844]
    | 18 => vx28
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt0,rt1,rt0,rt4,rt0,rt206,rt1,rt4,rt252,rt1,rt1,rt1,rt1,rt4,rt2,rt0,rt0,(185860454,1402270),(67963694,4059811),rt4,(249119309,999954),rt757,rt758] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt95,rt95,rt95,rt0,rt95,rt95,rt95,rt3,rt95,rt95,(164375938,1599348),rt581,rt757,rt758],
quote90 11901 70931649322 6388425628 234613394 1081895 176540755 1479482 [rt1,rt1,rt1,rt1,rt0,rt0,rt0,(210992722,1215322),rt2,rt9,rt1,rt9,rt0,rt3,rt6,rt0,rt3,rt2,rt3,rt1,(83765410,3269236),rt4,rt4,rt759,rt760] [rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt6,rt6,rt14,rt97,rt97,rt97,rt14,rt97,rt97,rt97,rt3,rt97,rt97,rt761,rt761,rt759,rt760],
quote90 11901 58484120499 6867334605 175960032 1484294 132405551 2017476 [rt0,rt0,rt1,rt1,rt1,rt4,rt1,rt206,rt2,rt2,rt0,rt2,rt2,rt1,rt0,rt0,rt0,rt1,rt19,(215110310,1192063),(78659504,3489146),rt19,(249119309,999954),rt762,rt763] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt275,rt275,rt275,rt98,rt98,rt98,rt1,rt98,rt98,rt98,rt614,rt98,rt98,rt581,rt581,rt762,rt763],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt1,rt0,rt2,rt1,rt0,rt3,rt0,rt36,rt6,rt9,rt0,rt3,rt2,rt6,rt4,rt2,rt2,rt1,rt0,rt138,rt139,rt4,rt0,rt46,rt41] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt9,rt5,rt17,rt17,rt17,rt9,rt17,rt17,rt17,rt9,rt17,rt17,rt99,rt99,rt46,rt41],
quote90 11901 134544546632 3604922226 202924386 1260898 0 0 [rt3,rt0,rt2,rt1,rt2,rt1,rt0,rt36,rt2,rt0,rt3,rt2,rt4,rt1,rt3,rt2,rt0,rt4,rt0,rt138,rt139,rt19,rt372,rt46,rt41] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt615,rt17,rt17,rt17,rt2,rt17,rt17,rt99,rt99,rt46,rt41],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt2,rt0,rt1,rt2,rt0,rt4,rt1,rt1,rt1,rt1,rt2,rt2,rt1,rt4,rt0,rt0,rt19,rt0,rt0,(186067624,1400554),(68039449,4055094),rt19,rt4,rt764,rt765] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt100,rt100,rt100,rt582,rt100,rt100,rt100,rt582,rt100,rt100,(164394601,1599135),(167193983,1567157),rt764,rt765],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt2,rt3,rt2,rt2,rt4,rt0,rt36,rt1,rt2,rt74,rt0,rt0,rt4,rt4,rt0,rt0,rt0,rt0,rt138,rt139,rt1,rt372,rt46,rt41] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt0,rt17,rt17,rt17,rt0,rt17,rt17,rt99,rt99,rt46,rt41],
quote90 11901 151090431612 2466470492 250671290 991188 0 0 [rt3,rt4,rt1,rt0,rt0,rt2,rt2,(227982150,1119353),rt1,rt6,rt0,rt109,rt9,rt2,rt3,rt1,rt1,rt1,rt14,(234025743,1085214),(98375037,2764150),rt4,rt1,(155546001,1700213),(160101638,1648173)] [rt373,rt373,rt373,rt373,rt373,rt373,rt373,rt373,rt3,rt6,rt3,rt374,rt374,rt374,rt6,rt374,rt374,rt374,rt3,rt374,rt374,(168368206,1553744),(169386449,1542113),(155546001,1700213),(160101638,1648173)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt4,rt1,rt4,rt0,rt4,rt4,rt36,rt4,rt1,rt2,rt4,rt1,rt4,rt0,rt1,rt0,rt0,rt1,rt138,rt139,rt4,rt372,rt46,rt41] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt0,rt17,rt17,rt17,rt0,rt17,rt17,rt99,rt99,rt46,rt41],
quote90 11901 144917927094 2152524380 264931917 941065 0 0 [rt3,rt2,rt0,rt2,rt1,rt0,rt0,(200538737,1280663),rt3,rt3,rt2,rt2,rt1,rt3,rt1,rt9,rt0,rt2,rt0,(223198753,1146373),(93774657,2902763),rt1,rt4,(154798074,1708756),(159589955,1654018)] [rt375,rt375,rt375,rt375,rt375,rt375,rt375,rt375,(167469197,1564014),rt0,(192822483,1344591),rt376,rt376,rt376,rt0,rt376,rt376,rt376,rt1,rt376,rt376,(166679701,1573032),(166679701,1573032),(154798074,1708756),(159589955,1654018)],
quote90 0 175825216210 0 250671290 991188 0 0 [rt1,rt2,rt4,rt0,rt19,rt19,rt0,rt1,rt2,rt0,rt1,rt1,rt0,rt0,rt1,rt19,rt0,rt1,rt1,rt4,(105451972,2566738),rt4,rt1,(156696564,1687070),(160888777,1639182)] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt2,rt0,rt0,rt181,rt181,rt181,rt0,rt181,rt181,rt181,rt0,rt181,rt181,(174652794,1495124),(175810322,1485534),(156696564,1687070),(160888777,1639182)],
quote90 11901 145626153843 3154175681 280409411 886665 0 0 [rt9,rt3,rt0,rt2,rt0,rt3,rt6,(212254340,1208196),rt2,rt0,rt6,rt1,rt2,rt0,rt14,rt2,rt2,rt9,rt3,rt2,(84711128,3230654),rt0,rt4,(153324532,1725589),rt41] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,(168880456,1547893),rt2,(168880456,1547893),rt377,rt377,rt377,rt0,rt377,rt377,rt377,rt1,rt377,rt377,(166873439,1570819),(167835213,1559833),(153324532,1725589),rt41],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt2,rt0,rt4,rt2,rt1,rt0,rt36,rt4,rt0,rt3,rt4,rt0,rt4,rt1,rt4,rt1,rt1,rt0,rt138,rt139,rt4,rt1,rt46,rt41] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt0,rt17,rt17,rt17,rt0,rt17,rt17,rt99,rt99,rt46,rt41],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt0,rt0,rt0,rt1,rt4,rt4,rt36,rt3,rt0,rt74,rt0,rt2,rt2,rt2,rt4,rt0,rt0,rt0,rt138,rt139,rt4,rt372,rt46,rt41] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt615,rt17,rt17,rt17,rt0,rt17,rt17,rt99,rt99,rt46,rt41]]
private theorem success : checkAll pk2_20_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨39421863625010696,58001747348335008,56015174454135552,68686415023350224,51687829158139896,63832641352581824,65111466336815952,71347635377148232⟩,⟨39421863525010688,52426237668850320,51489725946192400,61486420781781248,48498678019526296,58170080951216264,58860679712466472,65524403335905656⟩,⟨35265010580239920,45300520116856232,46210035993303136,54298109424223584,44573568905302680,52518744729142016,50817133953640272,57552719034300880⟩,⟨28243170761092380,42966662393146152,46210017696713128,52417143818117200,41900764715396992,50671011124682400,50817115657050264,55986285602673528⟩,⟨26675128034730080,41914966744161264,44213683695266280,50856116297192648,40358661383903992,49463862953526496,49419016945183648,54702035536212368⟩,⟨18869763693089336,41444943718650344,40464209168856504,49738471609580616,36704503746618440,46112566013455144,47483252498550280,53494853821135472⟩,⟨18869738252404272,32802368583402780,34294342163666536,47368866771486904,30496891409479376,43839084047842984,42024939288219912,50440488816999432⟩,⟨15134803128799796,29457233488324428,34294337427778968,44229757059828944,29598875271056492,40635709051462520,42024934552332328,48419967527582048⟩,⟨4011825619458107,14161916459741150,30462427033489164,41275248811034072,17556508213991814,32808900119013604,37794086060026656,45788523165781472⟩,⟨1000045347510398,12916504150147736,30462424642948888,39948519822022024,17556505823451534,30937438599022800,37794083669486376,44807608246927712⟩,⟨1000045161018104,12916503963655442,30462424456456592,39948519635529728,17556505636959240,30937438412530504,37794083482994080,44807608060435416⟩,⟨31633289984,11208199830869554,15382889858265818,38588624273954096,17556505038817166,29019192206701640,32939363263793000,43802172120772032⟩,⟨31532835248,11208199730414818,15382889757811082,26591057955390652,16720482395242086,28171049612159660,32103340620217916,43553907837135488⟩]
private theorem credit : claim92 pk2_20_0_0_0 mn introIndices startCap (flat92 73370482415373728) qs92 = true := by decide +kernel
private theorem amount : price pk2_20_0_0_0 lg 73370482415373728 ≤ 128830804636607737 := by decide +kernel
theorem cert : Cert pk2_20_0_0_0 vx1 128830804636607737 := approve _ lg mn tickets _ success 73370482415373728 qs92 credit amount
theorem total : totalFee pk2_20_0_0_0 128830804636607737 ≤ 132454200978581416 := by decide +kernel
end pk2_20_0_0_0_v
namespace pk2_20_16_16_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,10556722287,5876796066,60285150],
![0,199378175553,5323401386,1417457327],
vx0,
![1134809615812,0,1200509377,0],
vx0,
vx0,
![0,0,4893347635,0],
vx0,
vx0,
vx0,
vx0,
![0,0,167965166907,0],
vx0,
![8220733804643,552572119698,0,757783234],
![33453701378788,11277079685,0,202599027],
![0,455908652424,0,0],
![26838815956500,204493724001,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx29
  | some i => match i.val with
    | 1 => ![720380400233,55813605036,13372966718,223248575]
    | 3 => ![1583343713036,70932431072,17830622178,166748828]
    | 4 => ![1304500022032,58484905128,13372966682,223247297]
    | 5 => vx29
    | 7 => ![2458473870258,134545434783,24734593862,470704116]
    | 9 => ![2580960855438,136565328477,29628438470,447564605]
    | 10 => vx29
    | 12 => ![4237480464440,151184499910,32868072767,373131552]
    | 13 => vx29
    | 15 => ![3986409004310,145249472063,28906869397,399052392]
    | 16 => ![4624133675387,175826002858,42208293197,313796485]
    | 17 => ![3487861331597,145991445727,30715710354,394916212]
    | 18 => ![2458473870258,134545434783,24734593862,470704116]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt2,rt0,rt3,rt1,rt1,rt206,rt3,rt2,rt252,rt0,rt0,rt2,rt0,rt1,rt1,rt0,rt0,(185860454,1402270),(67963694,4059811),(262330542,950208),(218843982,1170972),(135113775,1976681),(147097523,1796720)] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt95,rt95,rt95,rt2,rt95,rt95,rt95,rt2,rt95,rt95,(144325968,1837915),(144646878,1833081),(135113775,1976681),(147097523,1796720)],
quote90 11901 70931649322 6388425628 202924386 1260898 176540755 1479482 [rt2,rt3,rt0,rt1,rt2,rt0,rt3,(210992722,1215322),rt1,rt2,rt2,rt2,rt1,rt3,rt6,rt0,rt1,rt0,rt2,rt1,(83765410,3269236),rt1,rt1,(137682806,1937983),(148855086,1776643)] [rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt3,rt2,rt3,rt97,rt97,rt97,rt3,rt97,rt97,rt97,rt6,rt97,rt97,(147700067,1789837),(147700067,1789837),(137682806,1937983),(148855086,1776643)],
quote90 11901 58484120499 6867334605 175960032 1484294 132405551 2017476 [rt3,rt3,rt2,rt1,rt4,rt4,rt4,rt206,rt0,rt0,rt0,rt0,rt0,rt2,rt2,rt0,rt2,rt0,rt4,rt1,(78659504,3489146),(275172288,905072),rt1,(136852692,1950487),(148287176,1783130)] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt275,rt275,rt275,rt98,rt98,rt98,rt614,rt98,rt98,rt98,rt614,rt98,rt98,(144646878,1833081),(144646878,1833081),(136852692,1950487),(148287176,1783130)],
quote90 11901 134544546632 3767153075 202924386 1260898 0 0 [rt1,rt1,rt0,rt0,rt3,rt2,rt1,rt36,rt2,rt2,rt74,rt14,rt0,rt9,rt0,rt2,rt1,rt2,rt0,rt138,rt139,rt4,rt1,rt43,rt42] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt17,rt17,rt17,rt3,rt17,rt17,rt17,rt6,rt17,rt17,rt246,rt246,rt43,rt42],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt0,rt0,rt1,rt1,rt0,rt270,rt0,rt36,rt0,rt0,rt0,rt1,rt4,rt2,rt0,rt1,rt2,(258695714,962984),rt2,rt138,rt139,(259728647,959353),rt1,rt43,rt42] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt615,rt17,rt17,rt17,rt2,rt17,rt17,rt246,rt246,rt43,rt42],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt0,rt0,rt0,rt2,rt2,rt19,rt1,rt601,rt1,rt0,rt2,rt0,rt0,rt19,rt2,rt0,rt4,rt0,rt1,(186067624,1400554),(68039449,4055094),rt4,rt1,(135126091,1976495),(147105949,1796624)] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt100,rt100,rt100,rt582,rt100,rt100,rt100,rt582,rt100,rt100,(144343260,1837654),(147183271,1795740),(135126091,1976495),(147105949,1796624)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt3,rt2,rt0,rt1,rt1,rt4,rt0,rt36,rt19,rt0,rt74,rt1,rt0,rt4,rt4,rt2,rt0,rt1,rt2,rt138,rt139,rt4,rt1,rt43,rt42] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt3,rt17,rt17,rt17,rt615,rt17,rt17,rt246,rt246,rt43,rt42],
quote90 11901 151183644987 2462382671 250671290 991188 0 0 [rt1,rt2,rt0,rt0,rt1,rt1,rt0,rt0,rt2,rt2,rt2,rt3,rt9,rt3,rt3,rt0,rt0,rt0,rt6,rt4,(98371970,2764239),rt4,rt0,(140057530,1902211),(150479716,1758085)] [rt378,rt378,rt378,rt378,rt378,rt378,rt378,rt378,rt0,rt2,rt3,rt379,rt379,rt379,rt3,rt379,rt379,rt379,rt9,rt379,rt379,(147970613,1786747),(149402199,1770394),(140057530,1902211),(150479716,1758085)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt4,rt0,rt1,rt0,rt4,rt4,rt36,rt4,rt1,rt74,rt4,rt0,rt1,rt1,rt1,rt2,rt1,rt3,rt138,rt139,rt1,(217610084,1177942),rt43,rt42] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt2,rt17,rt17,rt17,rt0,rt17,rt17,rt246,rt246,rt43,rt42],
quote90 11901 145248660089 2136727468 265200567 940120 0 0 [rt1,rt3,rt0,rt0,rt0,rt2,rt2,(200742090,1278978),rt3,rt6,rt0,rt0,rt1,rt6,rt0,rt6,rt2,rt0,rt2,rt4,(93774602,2902764),rt1,(221933686,1153519),(139310093,1913470),(149968369,1763926)] [rt380,rt380,rt380,rt380,rt380,rt380,rt380,rt380,(167229060,1566757),(192822336,1344592),(192822336,1344592),rt381,rt381,rt381,rt1,rt381,rt381,rt381,rt1,rt381,rt381,(146544160,1804501),(146689046,1802319),(139310093,1913470),(149968369,1763926)],
quote90 0 175825216210 0 250671290 991188 0 0 [rt4,rt3,rt4,rt0,rt19,rt4,rt1,(293113089,842014),rt2,rt1,rt1,rt0,rt0,rt2,rt2,rt19,rt1,rt0,rt1,rt1,(105451972,2566738),(307340213,792009),(235717545,1075658),(141208592,1884873),(151267197,1749090)] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt2,rt2,rt0,rt181,rt181,rt181,rt3,rt181,rt181,rt181,rt2,rt181,rt181,(153775822,1720433),(155799610,1697316),(141208592,1884873),(151267197,1749090)],
quote90 11901 145990656041 3139277474 202924386 1260898 0 0 [rt6,rt2,rt6,rt2,rt2,rt1,rt0,(213303486,1202269),rt2,rt0,rt14,rt3,rt14,rt2,rt3,rt1,rt6,rt6,rt3,rt2,(84645696,3233323),rt1,rt0,(137825923,1935827),(148952997,1775525)] [rt382,rt382,rt382,rt382,rt382,rt382,rt382,rt382,(168707611,1549867),(168707611,1549867),(168707611,1549867),rt383,rt383,rt383,rt1,rt383,rt383,rt383,rt2,rt383,rt383,(146732210,1801668),(147927978,1787234),(137825923,1935827),(148952997,1775525)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt3,rt0,rt2,rt4,rt1,rt1,rt0,rt36,rt1,rt0,rt0,rt4,rt2,rt4,rt19,rt1,rt2,rt2,rt1,rt138,rt139,rt4,(217610084,1177942),rt43,rt42] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt0,rt17,rt17,rt17,rt2,rt17,rt17,rt246,rt246,rt43,rt42],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt1,rt0,rt0,rt1,rt4,rt4,rt36,rt0,rt0,rt74,rt1,rt0,rt2,rt1,rt1,rt1,rt1,rt1,rt138,rt139,rt4,(217610084,1177942),rt43,rt42] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt0,rt17,rt17,rt17,rt0,rt17,rt17,rt246,rt246,rt43,rt42]]
private theorem success : checkAll pk2_20_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨39421807093344664,58001690816668976,56015117922469520,68686358491684192,51687772626473864,63832584820915792,65111409805149920,71347578845482200⟩,⟨39421806993344656,52426181137184288,51489669414526368,61486364250115216,48498621487860264,58170024419550232,58860623180800440,65524346804239624⟩,⟨35264954041638848,45300463578255160,46209979454702064,54298052885622512,44573512366701608,52518688190540944,50817077415039200,57552662495699808⟩,⟨28243125003688212,42966616635741984,46209971939308960,52417098060713032,41900718957992824,50670965367278232,50817069899646096,55986239845269360⟩,⟨26675092704709740,41914931414140928,44213648365245944,50856080967172312,40358626053883656,49463827623506160,49418981615163312,54702000206192032⟩,⟨20370540185111000,41444908923353888,42021328448919688,49738436814284160,35044870035716680,46112531218158688,47483217703253824,53494819025839016⟩,⟨18869718309880840,32801498539482588,34294994874190048,47368846828963472,30496871466955996,43839064105319552,42024919345696480,50440468874476000⟩,⟨15132090815722568,29456565789637080,34294988379936568,44229896858389104,29598853570167156,40635687350573192,42024912851443000,48419945826692704⟩,⟨962467184278399,14595542598802096,30462407397485020,41275229175029944,17556488577987686,32808880483009476,37794066424022528,45788503529777344⟩,⟨962465781415119,12922771206426706,30462405994621740,39948501173694896,17556487175124406,30937419950695672,37794065021159248,44807589598600584⟩,⟨962465594051527,12922771019063114,30462405807258148,39948500986331304,17556486987760814,30937419763332080,37794064833795656,44807589411236992⟩,⟨13218506768,11208181416086338,15382871443482602,38588605859170880,17556486624033950,29019173791918424,32939344849009788,43802153705988816⟩,⟨13118052032,11208181315631602,15382871343027866,26591039540607436,16720463980458870,28171031197376444,32103322205434708,43553889422352272⟩]
private theorem credit : claim92 pk2_20_16_16_0 mn introIndices startCap (flat92 73370430251129072) qs92 = true := by decide +kernel
private theorem amount : price pk2_20_16_16_0 lg 73370430251129072 ≤ 123783463061341339 := by decide +kernel
theorem cert : Cert pk2_20_16_16_0 vx1 123783463061341339 := approve _ lg mn tickets _ success 73370430251129072 qs92 credit amount
theorem total : totalFee pk2_20_16_16_0 123783463061341339 ≤ 127406859403315018 := by decide +kernel
end pk2_20_16_16_0_v
namespace pk2_20_20_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,12934927524,15266027934,70769763],
![0,219847196609,0,0],
![0,0,0,1524225012],
![1449242105464,0,0,0],
vx0,
![0,0,3074392483,0],
vx0,
vx0,
vx0,
vx0,
![0,0,169909587282,0],
vx0,
![0,596119394247,0,0],
![12626926485516,0,0,583445619],
![32140383074952,4422642645,0,37489516],
![0,408687851308,0,0],
![26577749408261,192174461316,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx30
  | some i => match i.val with
    | 1 => ![720380425973,55813545076,13372966935,223247768]
    | 3 => ![1583343858973,70932431072,17830622178,166748688]
    | 4 => ![1304500048973,58484909089,13372966935,223247253]
    | 5 => ![1889963920996,123367358495,23091681360,506272114]
    | 7 => vx30
    | 9 => ![2166127352807,123367574164,24925269184,506271906]
    | 10 => vx30
    | 12 => ![3802833638708,138710620038,30412598779,414886869]
    | 13 => vx30
    | 15 => ![3633144254064,130676068682,26942261999,449852773]
    | 16 => ![4054657706807,173854630947,42208289558,364604833]
    | 17 => ![3117126594807,141437392817,31473392439,411575953]
    | 18 => ![1889963920996,123367358495,23091681360,506272114]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt1,rt2,rt1,rt1,rt4,rt0,rt253,rt1,rt1,rt310,rt4,rt1,rt1,rt0,rt1,rt4,rt1,rt2,(170392288,1530623),(62307441,4438520),rt1,(219811185,1165509),(143401635,1851838),(152235830,1738025)] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt101,rt101,rt101,rt0,rt101,rt101,rt101,rt766,rt101,rt101,(145106286,1826160),(145286140,1823451),(143401635,1851838),(152235830,1738025)],
quote90 11901 70931649322 6388425628 234613394 1081895 176540755 1479482 [rt0,rt2,rt0,rt0,rt0,rt2,rt1,rt0,rt1,rt14,rt2,rt6,rt2,rt9,rt6,rt2,rt1,rt0,rt14,(213605275,1200564),(78109157,3515259),rt4,rt1,(145970666,1813140),(153993393,1717948)] [rt102,rt102,rt102,rt102,rt102,rt102,rt102,rt102,rt3,rt6,rt6,rt103,rt103,rt103,rt2,rt103,rt103,rt103,rt2,rt103,rt103,(148339329,1782535),(148339329,1782535),(145970666,1813140),(153993393,1717948)],
quote90 11901 58484120499 6867334605 175960032 1484294 132405551 2017476 [rt1,rt2,rt0,rt0,rt4,rt1,rt4,rt253,rt2,rt2,rt2,rt1,rt0,rt1,rt1,rt0,rt0,rt2,rt1,(199642144,1288091),(73003252,3770113),rt19,(219811185,1165509),(145140552,1825644),(153425483,1724435)] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt276,rt276,rt276,rt104,rt104,rt104,rt1,rt104,rt104,rt104,rt767,rt104,rt104,(145286140,1823451),(145286140,1823451),(145140552,1825644),(153425483,1724435)],
quote90 11901 123366550277 4211176221 202924386 1260898 0 0 [rt2,rt0,rt0,rt2,rt1,rt0,rt2,rt44,rt9,rt2,rt49,rt2,rt0,rt3,rt0,rt1,rt0,rt2,rt0,rt145,rt140,rt4,rt0,rt69,rt57] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt9,rt18,rt18,rt18,rt6,rt18,rt18,rt18,rt9,rt18,rt18,rt224,rt224,rt69,rt57],
quote90 11901 123366550277 4061973469 211850218 1210478 0 0 [rt0,rt2,rt0,rt4,rt1,rt1,rt1,rt44,rt1,rt0,rt49,rt0,rt4,rt0,rt0,rt0,rt2,rt1,rt3,rt145,rt140,rt19,rt768,rt69,rt57] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt2,rt18,rt18,rt18,rt0,rt18,rt18,rt224,rt224,rt69,rt57],
quote90 11901 123366550277 4175814796 228672124 1115456 0 0 [rt2,rt0,rt0,rt3,rt3,rt4,rt0,(173092089,1508054),rt0,rt2,rt3,rt2,rt2,rt0,rt0,rt1,rt4,rt0,rt1,(181040025,1442207),(66201005,4169559),rt4,(220906936,1159319),(144034648,1842303),(152668896,1733078)] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt277,rt277,rt277,rt105,rt105,rt105,rt1,rt105,rt105,rt105,rt0,rt105,rt105,rt224,(146010387,1812542),(144034648,1842303),(152668896,1733078)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt1,rt0,rt2,rt0,rt4,rt3,rt44,rt1,rt3,rt49,rt0,rt1,rt4,rt19,rt0,rt1,rt2,rt0,rt145,rt140,rt4,rt768,rt69,rt57] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt108,rt18,rt18,rt18,rt108,rt18,rt18,rt224,rt224,rt69,rt57],
quote90 11901 138709796502 3009416373 250671290 991188 0 0 [rt2,rt2,rt0,rt0,rt1,rt2,rt1,rt1,rt1,rt3,rt0,rt3,rt6,rt6,rt2,rt0,rt1,rt0,rt3,rt4,(96170725,2828068),rt19,rt0,(148907103,1776049),(156002310,1695000)] [rt384,rt384,rt384,rt384,rt384,rt384,rt384,rt384,rt6,rt6,rt2,rt385,rt385,rt385,rt2,rt385,rt385,rt385,rt2,rt385,rt385,(148889763,1776247),(149768832,1766205),(148907103,1776049),(156002310,1695000)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt4,rt1,rt1,rt0,rt4,rt4,rt44,rt4,rt1,rt49,rt0,rt0,rt1,rt0,rt0,rt3,rt0,rt0,rt145,rt140,rt4,rt768,rt69,rt57] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt108,rt18,rt18,rt18,rt108,rt18,rt18,rt224,rt224,rt69,rt57],
quote90 11901 130675272458 2832801114 247176643 1010928 0 0 [rt1,rt3,rt2,rt0,rt1,rt0,rt3,(187098981,1392009),rt6,rt3,rt2,rt4,rt0,rt6,rt0,rt2,rt1,rt0,rt0,rt2,(93063544,2927400),rt1,rt1,(145125286,1825874),rt57] [rt386,rt386,rt386,rt386,rt386,rt386,rt386,rt386,rt2,rt1,rt0,rt387,rt387,rt387,rt3,rt387,rt387,rt387,rt3,rt387,rt387,(146829937,1800196),(147391889,1793357),(145125286,1825874),rt57],
quote90 0 173853797537 0 250671290 991188 0 0 [rt4,rt0,rt1,rt2,rt1,rt1,rt1,(293113064,842014),rt4,rt2,rt0,rt4,rt0,rt4,rt0,rt1,rt2,rt1,rt0,rt1,(100781871,2694359),rt4,rt1,(149656780,1767485),(156515190,1689142)] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt2,rt2,rt2,rt106,rt106,rt106,rt1,rt106,rt106,rt106,rt1,rt106,rt106,(157848072,1673916),(157848072,1673916),(149656780,1767485),(156515190,1689142)],
quote90 11901 141436507393 3325418048 288746648 857361 0 0 [rt109,rt6,rt2,rt2,rt2,rt0,rt1,(218565166,1172547),rt3,rt0,rt2,rt3,rt6,rt0,rt6,rt0,rt6,rt6,rt9,rt1,(83614744,3275383),rt19,rt1,(146865761,1799657),(154605758,1710953)] [rt388,rt388,rt388,rt388,rt388,rt388,rt388,rt388,rt0,rt0,(183101876,1425125),rt389,rt389,rt389,rt1,rt389,rt389,rt389,rt1,rt389,rt389,(149584810,1768308),(150495403,1757906),(146865761,1799657),(154605758,1710953)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt0,rt2,rt1,rt1,rt1,rt0,rt44,rt4,rt0,rt49,rt0,rt1,rt19,rt4,rt1,rt1,rt0,rt1,rt145,rt140,rt4,rt1,rt69,rt57] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt108,rt18,rt18,rt18,rt108,rt18,rt18,rt224,rt224,rt69,rt57],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt1,rt2,rt4,rt4,rt4,rt4,rt44,rt4,rt1,rt49,rt4,rt3,rt4,rt1,rt2,rt2,rt0,rt0,rt145,rt140,rt1,rt768,rt69,rt57] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt108,rt18,rt18,rt224,rt224,rt69,rt57]]
private theorem success : checkAll pk2_20_20_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33350579958950608,51930463682274920,49943890788075464,62615131357290136,45616545492079808,57761357686521736,59040182670755864,65276351711088144⟩,⟨33350579196513704,46354953340353336,45418441617695416,55415136453284264,42427393691029328,52098796622719280,52789395383969488,59453119007408688⟩,⟨31768497376862804,41045843980734624,40138751579487960,48226825010408432,38502284491487536,46447460315326752,44745849539825120,51481434620485712⟩,⟨26172712530623904,38888319219711888,40138749284481928,46345875405886008,37649354488060000,44599742712451136,44745847244819088,49915017190442336⟩,⟨24696686076245888,37980059378403448,38586965202282840,45022235071998464,36093570850958336,43665910989217736,43526548830787664,48661149355623624⟩,⟨12936120527064782,37331701694555752,36850679069816520,44141961868587384,32512960405850576,41349168585579256,41860662999061296,47537412363044024⟩,⟨12936119726980326,30286323248782836,30017947257517280,42196172447351032,27064887189764476,39497835685932400,37031785847847880,44928596155807272⟩,⟨12694598512286550,26120652931445296,30017943520006448,39272259165427904,26220893892512928,36512765060064240,37031782110337056,43032621645056768⟩,⟨11895075584,14233358972630056,26553274067130364,36641937467299280,15122440584677214,29671958963412812,33270309794611336,40750435951836376⟩,⟨10682417576,12486934805670886,26553272854472356,35404063444804592,15122439372019206,27886740771768840,33270308581953328,39832627848721304⟩,⟨10423843910,12486934547097220,26553272595898688,35404063186230928,15122439113445540,27886740513195176,33270308323379664,39832627590147640⟩,⟨4324204280,10696844919298900,13339911033304358,34135237456508712,15122433013805910,26056887010094932,28462339722905992,38891869427789520⟩,⟨4224084832,10696844819179452,13339910933184910,24036751528279528,14402317261800670,25325456334223288,27742223970900748,38665363043323368⟩]
private theorem credit : claim92 pk2_20_20_0_0 mn introIndices startCap (flat92 67299187836763264) qs92 = true := by decide +kernel
private theorem amount : price pk2_20_20_0_0 lg 67299187836763264 ≤ 115826456464473301 := by decide +kernel
theorem cert : Cert pk2_20_20_0_0 vx1 115826456464473301 := approve _ lg mn tickets _ success 67299187836763264 qs92 credit amount
theorem total : totalFee pk2_20_20_0_0 115826456464473301 ≤ 119449852806446980 := by decide +kernel
end pk2_20_20_0_0_v
namespace pk2_20_20_16_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,12934927524,7136799921,76889072],
![0,6922688061,12110693487,0],
![0,212924508549,0,1518105703],
![1449242105464,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,41805654291,0],
vx0,
![0,0,111244755041,0],
![7653193237517,501434186089,0,824568984],
![34275319414712,8637511203,1362468812,0],
![0,691332652222,0,0],
vx34] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx19
  | some i => match i.val with
    | 1 => ![720380425973,55813541413,13372966602,223247419]
    | 3 => ![1583343858973,70932431072,17830622252,151313219]
    | 4 => ![1304500048973,58484909089,13372966872,223247253]
    | 5 => ![1889963911808,123367401669,23091681626,506272114]
    | 7 => vx19
    | 9 => ![2166127352807,123367401669,24925269346,506271906]
    | 10 => vx19
    | 12 => ![3802711579640,138778459023,30441893946,408768024]
    | 13 => vx19
    | 15 => ![3633152864807,131984149813,26859829206,446637504]
    | 16 => ![4054657706807,171223736495,42208289811,332420244]
    | 17 => ![3115136571807,141653749676,31556211206,393931504]
    | 18 => vx19
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt0,rt3,rt2,rt4,rt0,rt253,rt4,rt2,rt310,rt1,rt2,rt1,rt1,rt2,rt1,rt0,rt0,(170392288,1530623),(62307441,4438520),(243062199,1034170),rt1,(134950571,1979139),(146985870,1797995)] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt101,rt101,rt101,rt2,rt101,rt101,rt101,rt766,rt101,rt101,(134142388,1991313),(135293258,1973977),(134950571,1979139),(146985870,1797995)],
quote90 11901 70931649322 6388425628 234613394 1081895 176540755 1479482 [rt2,rt1,rt0,rt2,rt1,rt2,rt1,(196704975,1312425),rt1,rt3,(198761837,1295384),rt6,rt1,rt6,rt14,rt0,rt0,rt0,rt6,(213605275,1200564),(78109157,3515259),rt4,(209311723,1224818),(137519602,1940441),(148743433,1777919)] [rt102,rt102,rt102,rt102,rt102,rt102,rt102,rt102,rt3,rt2,rt9,rt103,rt103,rt103,rt3,rt103,rt103,rt103,rt6,rt103,rt103,(137413249,1942043),(138346447,1927986),(137519602,1940441),(148743433,1777919)],
quote90 11901 58484120499 6867334605 175960032 1484294 132405551 2017476 [rt0,rt0,rt4,rt0,rt19,rt4,rt1,rt253,rt3,rt0,rt0,rt2,rt0,rt2,rt0,rt0,rt2,rt2,rt0,(199642144,1288091),(73003252,3770113),(255903944,972796),(204692391,1250911),(135293084,1973980),(148175523,1784406)] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt276,rt276,rt276,rt104,rt104,rt104,rt1,rt104,rt104,rt104,rt767,rt104,rt104,(134360060,1988034),(135293258,1973977),(135293084,1973980),(148175523,1784406)],
quote90 11901 123366550277 4211176221 202924386 1260898 0 0 [rt1,rt2,rt0,rt0,rt0,rt2,rt2,rt44,rt3,rt9,rt49,rt9,rt1,rt6,rt0,rt3,rt1,rt3,rt2,rt2,rt140,rt1,rt279,rt43,rt42] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt9,rt8,rt8,rt18,rt18,rt18,rt9,rt18,rt18,rt18,rt3,rt18,rt18,rt483,rt248,rt43,rt42],
quote90 11901 123366550277 4061973469 202924386 1260898 0 0 [rt2,rt3,rt0,rt1,rt3,rt4,rt0,rt44,rt2,rt2,rt49,rt1,rt1,rt1,rt1,rt2,rt2,(240403600,1049187),rt2,rt145,rt140,rt769,rt1,rt43,rt42] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt0,rt18,rt18,rt483,rt248,rt43,rt42],
quote90 11901 123366550277 4175814796 228672124 1115456 0 0 [rt0,rt1,rt0,rt0,rt0,rt4,rt2,(173092089,1508054),rt0,rt2,(152867128,1730814),rt1,rt0,rt0,rt4,rt1,rt1,rt1,rt19,(181040025,1442207),(66201005,4169559),(247736941,1007763),(205788142,1244722),(135583584,1969604),(147418936,1793048)] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt277,rt277,rt277,rt105,rt105,rt105,rt770,rt105,rt105,rt105,rt770,rt105,rt105,rt483,(136017505,1963068),(135583584,1969604),(147418936,1793048)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt3,rt2,rt2,rt0,(265421550,939344),rt0,rt44,rt4,rt2,rt49,rt1,rt0,rt19,rt4,rt2,rt0,(240403600,1049187),rt0,rt145,rt140,rt769,rt1,rt43,rt42] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt108,rt18,rt18,rt18,rt108,rt18,rt18,rt483,rt248,rt43,rt42],
quote90 11901 138777620192 3006442002 250671290 991188 0 0 [rt1,rt1,rt1,rt0,rt0,rt2,rt1,(211401980,1213010),rt1,rt6,rt3,rt109,rt3,rt2,rt2,rt3,rt0,rt0,rt3,rt4,(96168491,2828133),rt4,rt0,(139795841,1906153),(150752101,1754974)] [rt390,rt390,rt390,rt390,rt390,rt390,rt390,rt390,rt6,rt6,rt3,rt391,rt391,rt391,rt6,rt391,rt391,rt391,rt9,rt391,rt391,(137734187,1937209),(139796015,1906151),(139795841,1906153),(150752101,1754974)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt4,rt0,rt1,rt0,rt1,rt1,rt44,rt4,rt0,rt49,rt19,rt0,rt4,rt1,rt2,rt0,rt3,rt1,rt145,rt140,rt0,rt279,rt43,rt42] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt108,rt18,rt18,rt18,rt108,rt18,rt18,rt483,rt248,rt43,rt42],
quote90 11901 131983324955 2770324160 246420377 1015200 0 0 [rt1,rt2,rt0,rt2,rt0,rt0,rt0,(186526530,1396752),rt14,rt3,rt1,rt1,rt0,rt6,rt0,rt2,rt0,rt1,rt3,rt3,(93063701,2927394),rt4,(207792867,1233397),(137342372,1943111),(150406768,1758918)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt0,rt0,rt392,rt392,rt392,rt2,rt392,rt392,rt392,rt2,rt392,rt392,(136012249,1963147),(137342546,1943108),(137342372,1943111),(150406768,1758918)],
quote90 0 171222939503 0 202924386 1260898 0 0 [rt4,rt3,rt1,rt1,rt4,rt4,rt1,rt4,rt4,rt2,rt2,rt4,rt0,rt4,rt1,rt0,rt3,rt0,rt0,rt4,(100781871,2694359),rt4,(223698008,1143553),(141205716,1884916),(151265230,1749112)] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,(233863175,1086133),rt0,rt106,rt106,rt106,rt1,rt106,rt106,rt106,rt1,rt106,rt106,(145957087,1813344),(147855190,1788065),(141205716,1884916),(151265230,1749112)],
quote90 11901 141652924833 3316572472 289506453 854691 0 0 [rt9,rt3,rt9,rt6,rt2,rt0,rt2,(219140296,1169299),rt0,rt0,rt9,rt0,rt6,rt0,rt9,rt2,rt2,rt6,rt2,rt1,(83578305,3276869),rt4,rt1,(138408773,1927047),(149351745,1770970)] [rt393,rt393,rt393,rt393,rt393,rt393,rt393,rt393,rt3,(182984982,1426093),(182984982,1426093),rt394,rt394,rt394,rt0,rt394,rt394,rt394,rt1,rt394,rt394,(138462900,1926232),(140559246,1894654),(138408773,1927047),(149351745,1770970)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt0,rt0,rt1,rt0,rt4,rt1,rt44,rt19,rt0,rt49,rt19,rt1,rt4,rt4,rt3,rt3,rt0,rt3,rt145,rt140,rt769,rt1,rt43,rt42] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt108,rt18,rt18,rt18,rt108,rt18,rt18,rt483,rt248,rt43,rt42],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt1,rt1,rt1,rt4,rt1,rt1,rt44,rt4,rt0,rt49,rt0,rt0,rt4,rt1,rt0,rt0,rt1,rt3,rt145,rt140,rt769,rt279,rt43,rt42] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt108,rt18,rt18,rt18,rt108,rt18,rt18,rt483,rt248,rt43,rt42]]
private theorem success : checkAll pk2_20_20_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33350595986840992,51930479710165312,49943906815965848,62615147385180512,45616561519970192,57761373714412104,59040198698646240,65276367738978528⟩,⟨33350595205696888,46354969349536520,45418457626878600,55415152462467448,42427409700212496,52098812631902456,52789411393152664,59453135016591856⟩,⟨31768513393327784,41045859997199608,40138767595952944,48226841026873416,38502300507952496,46447476331791744,44745865556290096,51481450636950704⟩,⟨26172725667121452,38888332356209432,40138762420979472,46345888542383552,37649367624557528,44599755848948680,44745860381316624,49915030326939880⟩,⟨24696696388188952,37980069690346512,38586975514225904,45022245383941536,36093581162901392,43665921301160800,43526559142730720,48661159667566720⟩,⟨17591961821452926,37331712789382512,36850690164643176,44141972963414048,31080408362350548,41349179680405872,41860674093887952,47537423457870704⟩,⟨16810763363378634,29061513422109052,30018441079613240,42196176901283288,27064891643696660,39497840139864640,37031790301780080,44928600609739504⟩,⟨12692644056807714,26120185972669228,30018435905346456,39272379676592232,26220896909689168,36512768077240512,37031785127513296,43032624662233032⟩,⟨14282869696,14233361360424168,26553276454924460,36641939855093384,15122442972471326,29671961351206924,33270312182405424,40750438339630496⟩,⟨12026155368,12486936149408678,26553274198210132,35404064788542380,15122440715756998,27886742115506632,33270309925691096,39832629192459104⟩,⟨11759410322,12486935882663632,26553273931465088,35404064521797336,15122440449011952,27886741848761584,33270309658946048,39832628925714056⟩,⟨9324597000,10696849919691620,13339916033697078,34135242456901432,15122438014198630,26056892010487652,28462344723298712,38891874428182240⟩,⟨9222151384,10696849817246004,13339915931251462,24036756526346080,14402322259867222,25325461332289840,27742228968967300,38665368041389920⟩]
private theorem credit : claim92 pk2_20_20_16_0 mn introIndices startCap (flat92 67299201020018224) qs92 = true := by decide +kernel
private theorem amount : price pk2_20_20_16_0 lg 67299201020018224 ≤ 113107246248256535 := by decide +kernel
theorem cert : Cert pk2_20_20_16_0 vx1 113107246248256535 := approve _ lg mn tickets _ success 67299201020018224 qs92 credit amount
theorem total : totalFee pk2_20_20_16_0 113107246248256535 ≤ 116730642590230214 := by decide +kernel
end pk2_20_20_16_0_v
namespace pk2_20_20_4_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,31837782757,9931356009,61725762],
![0,232750195572,0,0],
![0,0,153699494930,1687008628],
![1772533305563,0,0,0],
vx0,
![0,0,0,789114131],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,516103657809,0,0],
![10904696048193,0,0,0],
![3958243060139,62952050951,24357573512,0],
![30192332866700,413066130197,0,0],
![26577749408261,177476656361,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx42
  | some i => match i.val with
    | 1 => ![720380383398,55813538277,13372967272,223247592]
    | 3 => ![1583343865580,70932431072,17830622524,149428136]
    | 4 => ![1304500024458,58484905128,13372967272,223247340]
    | 5 => ![1278710297148,108586729021,21102182587,556381394]
    | 7 => ![1278710302177,108586729021,21102182587,556381394]
    | 9 => ![1328604353085,108586729021,23337287827,556381394]
    | 10 => ![1278710297148,108586729021,21102182587,556381394]
    | 12 => ![3184111902144,125941405824,28602048599,423931642]
    | 13 => vx42
    | 15 => ![3204151936845,116948344532,25013653987,477983762]
    | 16 => ![3363182057144,165650563553,42208285687,262267730]
    | 17 => ![2734774335495,130120263512,30187774267,400044582]
    | 18 => vx42
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt2,rt3,rt2,rt315,rt0,rt263,rt1,rt605,rt316,rt4,rt2,rt2,rt0,rt0,rt3,rt1,rt0,(153623440,1722174),(56175567,4938858),rt4,(216875095,1182094),(143261980,1853942),(152140287,1739116)] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt182,rt182,rt182,(243403689,1032241),rt182,rt182,rt182,rt1,rt182,rt182,(126680049,2113885),(143400488,1851855),(143261980,1853942),(152140287,1739116)],
quote90 11901 70931649322 6388425628 234613394 1081895 176540755 1479482 [rt0,rt1,rt2,rt2,rt0,rt1,rt0,rt0,rt3,rt3,rt2,rt9,rt0,rt3,rt3,rt2,rt0,rt1,rt9,rt0,(71977284,3826136),(308574690,787670),rt1,(145831012,1815244),(153897850,1719040)] [rt183,rt183,rt183,rt183,rt183,rt183,rt183,rt183,rt6,rt6,rt3,rt184,rt184,rt184,rt6,rt184,rt184,rt184,rt9,rt184,rt184,(129770407,2057170),(146453676,1805864),(145831012,1815244),(153897850,1719040)],
quote90 11901 58484120499 6867334605 175960032 1484294 132405551 2017476 [rt0,rt2,rt1,rt0,rt1,(245705662,1019237),rt4,rt263,rt1,(215285959,1191071),(132635597,2014011),rt0,rt3,rt0,rt2,rt0,rt3,rt2,rt1,(182873296,1427018),(66871378,4127821),rt4,(216958280,1181624),(143400333,1851858),(153329940,1725527)] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt583,rt583,rt583,rt185,rt185,rt185,rt0,rt185,rt185,rt185,rt0,rt185,rt185,(126717218,2113171),(143400488,1851855),(143400333,1851858),(153329940,1725527)],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt1,rt2,rt2,rt2,rt0,rt2,rt1,rt47,rt3,rt58,rt48,rt9,rt1,rt6,rt0,rt2,rt2,rt1,rt2,rt2,rt247,rt4,rt0,rt69,rt57] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt27,rt27,rt27,rt6,rt27,rt27,rt27,rt3,rt27,rt27,rt484,rt294,rt69,rt57],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt2,rt2,rt1,rt1,rt0,rt54,rt0,rt47,rt2,rt58,rt48,rt2,(241701805,1041854),rt1,rt1,rt1,rt1,(219671965,1166295),rt3,rt259,rt247,(300868057,814757),rt1,rt69,rt57] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt27,rt27,rt27,rt0,rt27,rt27,rt27,rt2,rt27,rt27,rt484,rt294,rt69,rt57],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt2,rt0,rt2,rt0,rt2,rt1,rt1,rt317,rt2,rt318,rt319,rt1,rt3,rt1,rt2,rt2,rt4,rt0,rt4,(155289812,1703139),(56784910,4885086),rt1,rt1,(143361047,1852449),(152208062,1738342)] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt88,rt88,rt88,rt186,rt186,rt186,rt0,rt186,rt186,rt186,rt1,rt186,rt186,rt484,(144743562,1831624),(143361047,1852449),(152208062,1738342)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt1,rt2,rt0,rt0,rt54,rt0,rt47,rt0,rt58,rt48,rt0,rt2,rt0,rt4,rt1,rt0,rt0,rt3,rt259,rt247,rt4,rt0,rt69,rt57] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt27,rt27,rt27,rt1,rt27,rt27,rt27,rt3,rt27,rt27,rt484,rt294,rt69,rt57],
quote90 11901 125940619226 3569401555 262404043 949950 0 0 [rt1,rt0,rt1,rt1,rt0,rt1,rt0,(198625277,1296516),rt0,rt2,rt2,rt9,rt9,rt9,rt6,rt2,rt1,rt1,rt2,rt0,(90761096,3007169),rt4,(224445999,1139328),(148349408,1782420),(155987100,1695174)] [rt395,rt395,rt395,rt395,rt395,rt395,rt395,rt395,rt3,rt6,rt14,rt396,rt396,rt396,rt3,rt396,rt396,rt396,rt6,rt396,rt396,(131666293,2028612),(148349562,1782418),(148349408,1782420),(155987100,1695174)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt1,rt0,rt4,rt3,rt54,rt1,rt47,rt0,rt58,rt48,rt19,rt3,rt2,rt1,rt0,rt2,rt2,rt0,rt259,rt247,rt1,rt598,rt69,rt57] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt27,rt27,rt27,rt1,rt27,rt27,rt27,rt2,rt27,rt27,rt484,rt294,rt69,rt57],
quote90 11901 116947553040 3488482823 229482992 1110875 0 0 [rt1,rt1,rt0,rt2,rt1,rt3,rt1,(173705870,1502969),rt3,rt6,rt3,rt1,rt2,rt14,rt1,rt6,rt0,rt2,rt1,(249208072,999453),(91128052,2994456),(307238532,792366),(220727455,1160333),(145891603,1814331),rt57] [rt397,rt397,rt397,rt397,rt397,rt397,rt397,rt397,rt2,rt6,rt6,rt398,rt398,rt398,rt9,rt398,rt398,rt398,rt0,rt398,rt398,(129208488,2065634),(145891758,1814328),(145891603,1814331),rt57],
quote90 0 165649771546 0 202924386 1260898 0 0 [rt19,rt2,rt4,rt0,rt1,rt4,rt1,rt4,rt2,rt2,rt2,rt4,rt0,rt0,rt1,rt1,rt0,rt1,rt1,(257171519,968341),(94040050,2893568),rt1,(238545726,1059682),(149417960,1770214),(156351805,1691008)] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt4,rt4,rt4,rt187,rt187,rt187,rt4,rt187,rt187,rt187,rt1,rt187,rt187,(140985633,1888231),(157668903,1675963),(149417960,1770214),(156351805,1691008)],
quote90 11901 130119475052 3787976267 250671290 991188 0 0 [rt3,rt6,rt3,rt3,rt0,rt1,rt3,(209637258,1222979),rt2,rt1,rt2,rt0,rt3,rt0,rt3,rt0,rt3,rt14,rt9,rt0,(82533281,3319503),rt1,(226089238,1130046),(147547198,1791583),(155071952,1705628)] [rt399,rt399,rt399,rt399,rt399,rt399,rt399,rt399,(192880369,1344111),rt0,rt2,rt400,rt400,rt400,rt2,rt400,rt400,rt400,rt2,rt400,rt400,(132752406,2012251),(149435676,1770011),(147547198,1791583),(155071952,1705628)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt2,rt0,rt0,rt1,rt0,rt54,rt0,rt47,rt2,rt58,rt48,rt0,rt0,rt0,rt4,rt3,rt0,rt1,rt0,rt259,rt247,(300868057,814757),rt598,rt69,rt57] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt27,rt27,rt27,rt0,rt27,rt27,rt27,rt3,rt27,rt27,rt484,rt294,rt69,rt57],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt0,rt0,rt1,rt1,rt0,rt4,rt47,rt3,rt58,rt48,rt1,rt1,rt1,rt4,rt1,rt3,rt0,rt0,rt259,rt247,rt4,rt598,rt69,rt57] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt27,rt27,rt27,(242085337,1039688),rt27,rt27,rt27,rt0,rt27,rt27,rt484,rt294,rt69,rt57]]
private theorem success : checkAll pk2_20_20_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26412422772052532,44992306495376856,43005733601177392,55676974170392064,38678388305181736,50823200499623656,52102025483857784,58338194524190072⟩,⟨26412421889772536,39416796033612176,38480284310954256,48476979146543104,35489236384288144,45160639315978112,45851238077228320,52514961700667520⟩,⟨26412421504925964,35710085679025084,33200594116840676,41288667547761160,31564127028840228,39509302852679536,37807692077177832,44543277157838432⟩,⟨23765250818565988,33547830789818352,33200586709982572,39407712831386664,31564119621982124,37661580137951824,37807684670319728,42976854615942976⟩,⟨22381087921767888,32849067895311368,32152208873106056,38284864875108488,31007050382320580,36913399192653024,36759538097863784,41743610235014480⟩,⟨14337546002474668,32674179533007724,30930818163327036,37605389661772096,26576257386588252,35775785933415448,35385392134965276,40686699468718392⟩,⟨14337543284059324,24455120448958040,25653655664390268,36196469763709784,22901172400529104,34460455337398248,31297055366545792,38557200048265336⟩,⟨10031482404014132,22025955381555092,24943417599608740,33665208182914428,22553196008894804,31685146459941792,31297052182556752,36814085204096552⟩,⟨15358351952,13393128327929694,21961027653447040,31337354715599788,16220155153427858,24840927905090548,28089191427832640,34932344580410696⟩,⟨14665790380,11749800890634656,21961026960885468,30186884444859960,16220154460866286,23783163684717604,28089190735271068,34092693194281264⟩,⟨14468892096,11749800693736372,21961026763987184,30186884247961676,16220154263968002,23783163487819320,28089190538372784,34092692997382980⟩,⟨13087825632,10065389399318106,10933544775597520,29007651549262508,12416436727502724,22698954490746200,23349968415274612,33232049655409460⟩,⟨12981597328,10065389293089802,10933544669369216,20998920980861688,11825178352718368,22097356046830844,22758710040490256,33030887734602728⟩]
private theorem credit : claim92 pk2_20_20_4_0 mn introIndices startCap (flat92 60361028096334464) qs92 = true := by decide +kernel
private theorem amount : price pk2_20_20_4_0 lg 60361028096334464 ≤ 103057605808722606 := by decide +kernel
theorem cert : Cert pk2_20_20_4_0 vx1 103057605808722606 := approve _ lg mn tickets _ success 60361028096334464 qs92 credit amount
theorem total : totalFee pk2_20_20_4_0 103057605808722606 ≤ 106681002150696285 := by decide +kernel
end pk2_20_20_4_0_v
namespace pk2_20_4_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,21276477932,7136799921,90849267],
![0,0,1423767344,1504145508],
![0,0,16283138081,0],
![1449242105464,211505646200,0,0],
vx0,
![0,671144624496,0,0],
vx0,
vx0,
vx0,
vx0,
![0,0,176669888488,0],
vx0,
vx0,
![17230932802985,0,0,422376765],
![29900144523764,4591005816,0,0],
![0,525668719202,0,62365592],
![26360447061981,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx43
  | some i => match i.val with
    | 1 => ![720380425972,55813570472,13372966602,223247598]
    | 3 => ![1583343858972,69078160550,17830622465,180402206]
    | 4 => ![1304500048972,58484905128,13372966602,223247253]
    | 5 => vx44
    | 7 => vx43
    | 9 => ![2166127352806,123367367146,24925269158,506271906]
    | 10 => vx43
    | 12 => ![3604993523806,133708413972,28252016918,446233263]
    | 13 => vx44
    | 15 => ![3633149427806,130565285306,26894400278,460573383]
    | 16 => ![4054657706806,171232288491,42208289520,383439891]
    | 17 => ![3127254451806,140336796124,31052237918,429483911]
    | 18 => vx44
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt2,rt0,rt0,rt3,rt4,rt0,rt253,rt1,rt0,rt310,rt1,rt2,rt1,rt0,rt2,rt0,rt0,rt0,(170392288,1530623),(62307441,4438520),rt4,(233555833,1087869),(150438543,1758555),(156607450,1688088)] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt101,rt101,rt101,rt766,rt101,rt101,rt101,rt766,rt101,rt101,(154178018,1715839),(154370772,1713637),(150438543,1758555),(156607450,1688088)],
quote90 11901 69077374201 6459767419 234613394 1081895 170456489 1529890 [rt0,rt0,rt2,rt2,rt2,rt1,rt0,(196704974,1312425),rt0,rt2,rt2,rt3,rt0,rt9,rt3,rt2,rt1,rt2,rt9,(213605275,1200564),(78109157,3515259),rt4,(238175166,1061775),(153007574,1729209),(158365013,1668011)] [rt102,rt102,rt102,rt102,rt102,rt102,rt102,rt102,rt6,rt6,rt6,rt103,rt103,rt103,rt6,rt103,rt103,rt103,rt2,rt103,rt103,(157423961,1678761),(157423961,1678761),(153007574,1729209),(158365013,1668011)],
quote90 11901 58484120499 6867334605 175960032 1484294 132405551 2017476 [rt0,rt0,rt1,rt1,rt4,rt1,rt1,rt253,rt1,rt0,(179083381,1458417),rt3,rt1,rt4,rt0,rt2,rt2,rt0,rt1,(199642144,1288091),(73003252,3770113),rt19,(233555833,1087869),(152177460,1738692),(157797103,1674498)] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt276,rt276,rt276,rt104,rt104,rt104,rt767,rt104,rt104,rt104,rt767,rt104,rt104,(154370772,1713637),(154370772,1713637),(152177460,1738692),(157797103,1674498)],
quote90 11901 123366550277 4211176221 211850218 1210478 0 0 [rt0,rt3,rt0,rt0,rt2,rt0,rt0,rt44,rt14,rt2,rt3,rt2,rt3,rt9,rt0,rt2,rt2,rt0,rt2,rt145,rt140,rt1,rt0,rt46,rt41] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt14,rt9,rt8,rt18,rt18,rt18,rt3,rt18,rt18,rt18,rt3,rt18,rt18,rt225,rt225,rt46,rt41],
quote90 11901 123366550277 4061973469 211850218 1210478 0 0 [rt2,rt0,rt0,rt4,rt0,rt1,rt1,rt44,rt0,rt3,rt49,rt0,rt4,rt1,rt0,rt2,rt1,rt1,rt2,rt145,rt140,rt19,(232751494,1092412),rt46,rt41] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt108,rt18,rt18,rt18,rt0,rt18,rt18,rt225,rt225,rt46,rt41],
quote90 11901 123366550277 4175814796 228672124 1115456 0 0 [rt2,rt0,rt2,rt2,rt2,rt1,rt0,(173092089,1508054),rt1,rt2,(152867128,1730814),rt0,rt0,rt1,rt2,rt0,rt4,rt2,rt4,(181040025,1442207),(66201005,4169559),rt4,rt1,(151071556,1751324),(157040516,1683141)] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt277,rt277,rt277,rt105,rt105,rt105,rt770,rt105,rt105,rt105,rt770,rt105,rt105,rt225,(155095019,1705364),(151071556,1751324),(157040516,1683141)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt0,rt0,rt0,rt1,rt4,rt2,rt44,rt4,(216490711,1184265),rt49,rt4,rt0,rt1,rt1,rt3,rt0,rt0,rt2,rt145,rt140,rt4,(232751494,1092412),rt46,rt41] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt108,rt18,rt18,rt18,rt108,rt18,rt18,rt225,rt225,rt46,rt41],
quote90 11901 133707617770 3228784145 202924386 1260898 0 0 [rt1,rt1,rt3,rt2,rt1,rt0,rt0,(196194504,1316654),rt2,rt6,rt0,rt6,rt14,rt9,rt2,rt1,rt2,rt1,rt9,(253091408,982681),(92548073,2945258),rt4,rt0,(155355043,1702394),(159970997,1649666)] [rt401,rt401,rt401,rt401,rt401,rt401,rt401,rt401,rt3,rt6,rt2,rt402,rt402,rt402,rt14,rt402,rt402,rt402,rt2,rt402,rt402,(156667964,1687396),(157373613,1679336),(155355043,1702394),(159970997,1649666)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt4,rt1,rt4,rt2,rt1,rt4,rt44,rt1,rt0,rt49,rt1,rt0,rt4,rt2,rt2,rt2,rt0,rt1,rt145,rt140,rt19,rt1,rt46,rt41] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt108,rt18,rt18,rt18,rt108,rt18,rt18,rt225,rt225,rt46,rt41],
quote90 11901 130564462606 2838093763 246737543 1013408 0 0 [rt1,rt0,rt0,rt0,rt3,rt3,rt0,(186766607,1394763),rt3,rt6,rt0,rt0,rt0,rt6,rt1,rt6,rt2,rt0,rt1,rt0,(93063635,2927396),rt19,(236692135,1070152),(152068671,1739934),(160028341,1649011)] [rt403,rt403,rt403,rt403,rt403,rt403,rt403,rt403,rt2,rt0,rt2,rt404,rt404,rt404,rt0,rt404,rt404,rt404,rt0,rt404,rt404,(155808145,1697218),(156443739,1689958),(152068671,1739934),(160028341,1649011)],
quote90 0 171231431112 0 327800896 720094 0 0 [rt19,rt0,rt4,rt2,rt4,rt4,rt4,rt4,rt1,rt2,rt2,rt4,rt1,rt4,rt2,rt0,rt2,rt0,rt1,rt4,(100781871,2694359),rt4,rt1,(156693688,1687103),(160886810,1639204)] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt0,rt0,rt106,rt106,rt106,rt3,rt106,rt106,rt106,rt4,rt106,rt106,(166932704,1570142),(166932704,1570142),(156693688,1687103),(160886810,1639204)],
quote90 11901 140335969081 3370400074 284882844 870941 0 0 [rt6,rt3,rt6,rt3,rt0,rt1,rt2,(215640480,1189068),rt1,rt1,rt3,rt0,rt9,rt1,rt6,rt1,rt6,rt14,rt14,rt1,(83800196,3267817),rt19,rt1,(153932819,1718640),(158998005,1660780)] [rt405,rt405,rt405,rt405,rt405,rt405,rt405,rt405,rt0,rt3,rt0,rt406,rt406,rt406,rt4,rt406,rt406,rt406,rt1,rt406,rt406,(158481167,1666684),(159291573,1657427),(153932819,1718640),(158998005,1660780)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt2,rt3,rt4,rt0,rt1,rt3,rt44,rt4,rt0,rt49,rt4,rt2,rt1,rt1,rt0,rt0,rt1,rt1,rt145,rt140,rt4,rt1,rt46,rt41] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt108,rt18,rt18,rt18,rt108,rt18,rt18,rt225,rt225,rt46,rt41],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt2,rt1,rt1,rt4,(265421550,939344),rt4,rt44,rt1,rt0,rt49,rt4,rt0,rt4,rt1,rt3,rt1,rt1,rt1,rt145,rt140,rt4,(232751494,1092412),rt46,rt41] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt18,rt3,rt18,rt18,rt18,rt108,rt18,rt18,rt225,rt225,rt46,rt41]]
private theorem success : checkAll pk2_20_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33350576248332832,51930459971657144,49943887077457688,62615127646672360,45616541781462032,57761353975903960,59040178960138088,65276348000470368⟩,⟨33350575413347232,46354949557186864,45418437834528944,55415132670117792,42427389907862952,52098792839552808,52789391600803024,59453115224242216⟩,⟨31768493632187704,41045840236059528,40138747834812848,48226821265733320,38502280746812456,46447456570651656,44745845795150024,51481430875810608⟩,⟨26172708215674884,38888314904762880,40138744969532904,46345871090936984,37649350173110984,44599738397502128,44745842929870080,49915012875493312⟩,⟨24696681166655680,37980054468813240,38586960292692624,45022230162408248,36093565941368128,43665906079627536,43526543921197456,48661144446033432⟩,⟨15788833174297156,37331697599743896,36850674975004536,44141957773775408,31635197313486492,41349164490767232,41860658904249320,47537408268232072⟩,⟨9434350228578344,30362626601928508,30833004867790108,42196168131325512,27064882873738920,39497831369906872,37031781531822328,44928591839781736⟩,⟨9434349532676920,25337888221982640,30833004171888684,39467948749773400,26220892618096804,36512763785648104,37031780835920912,43032620370640632⟩,⟨601888441547159,14034369379310112,26553272686458004,36641936086626920,19157205773624532,28338014349519252,33270308413938976,40750434571164016⟩,⟨601886508290871,12386210275776160,26553270753201732,35404061343533952,19157203840368244,27211532836398580,33270306480682688,39832625747450664⟩,⟨601886250945287,12386210018430576,26553270495856148,35404061086188368,19157203583022660,27211532579052996,33270306223337104,39832625490105080⟩,⟨5380311736,10696845975406356,13339912089411814,34135238512616168,15122434069913366,26056888066202388,28462340779013448,38891870483896976⟩,⟨5280192296,10696845875286916,13339911989292374,24036752584386992,14402318317908134,25325457390330752,27742225027008212,38665364099430832⟩]
private theorem credit : claim92 pk2_20_4_0_0 mn introIndices startCap (flat92 67299187835109440) qs92 = true := by decide +kernel
private theorem amount : price pk2_20_4_0_0 lg 67299187835109440 ≤ 117896626620028336 := by decide +kernel
theorem cert : Cert pk2_20_4_0_0 vx1 117896626620028336 := approve _ lg mn tickets _ success 67299187835109440 qs92 credit amount
theorem total : totalFee pk2_20_4_0_0 117896626620028336 ≤ 121520022962002015 := by decide +kernel
end pk2_20_4_0_0_v
namespace pk2_20_4_4_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,4442913015,9639549497,46409403],
![0,260145065314,0,0],
![0,0,19612031554,2277386082],
![1772533305563,0,0,0],
vx0,
vx0,
vx0,
![0,0,147642856022,0],
vx0,
vx0,
vx0,
vx0,
vx0,
![15081979710363,593011229714,0,0],
![32337060030948,53582518071,21367873058,0],
![0,523004747533,0,0],
![26360447061981,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx20
  | some i => match i.val with
    | 1 => ![720380390443,55813538277,13372967326,223248568]
    | 3 => ![1583343865581,70932431072,17830622524,154703028]
    | 4 => ![1304500024458,74695173386,13372967326,223247340]
    | 5 => vx20
    | 7 => ![1278710302177,108586638138,21102181910,556381394]
    | 9 => ![1328604353086,108586740775,23337287881,556381394]
    | 10 => vx20
    | 12 => ![3184114072117,125756500218,28531880999,439248018]
    | 13 => vx20
    | 15 => ![3204159952837,116907279815,24935767421,493416938]
    | 16 => ![3363182057145,165650555998,42208285741,262267730]
    | 17 => ![2736502256536,129931085710,30115990501,415385778]
    | 18 => vx20
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt2,rt1,rt0,rt315,rt1,rt263,rt2,rt605,rt316,rt4,rt2,rt0,rt1,rt0,rt0,rt0,rt2,(153623440,1722174),(56175567,4938858),rt4,rt1,(150298888,1760151),(156511907,1689179)] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt182,rt182,rt182,(243403689,1032241),rt182,rt182,rt182,rt1,rt182,rt182,(135738301,1967274),(150437380,1758569),(150298888,1760151),(156511907,1689179)],
quote90 11901 70931649322 6388425628 234613394 1081895 176540755 1479482 [rt0,rt1,rt1,rt0,rt0,rt1,rt1,(179403099,1455768),rt1,rt3,rt2,rt2,rt1,rt9,rt9,rt0,rt3,rt1,rt3,(196836427,1311336),(71977284,3826136),rt4,rt1,(152867920,1730804),(158269470,1669102)] [rt183,rt183,rt183,rt183,rt183,rt183,rt183,rt183,rt3,rt6,rt9,rt184,rt184,rt184,rt6,rt184,rt184,rt184,rt2,rt184,rt184,(138855039,1920325),(153490568,1723692),(152867920,1730804),(158269470,1669102)],
quote90 11901 74694390460 6243657093 175960032 1484294 132405551 2017476 [rt3,rt2,rt4,rt1,(314358769,767340),(245705662,1019237),rt4,rt263,rt1,(215285959,1191071),(132635597,2014011),rt1,rt2,rt2,rt1,rt1,rt0,rt1,rt0,(182873296,1427018),(66871378,4127821),rt4,(227604793,1121485),(150437241,1758570),(157701560,1675590)] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt583,rt583,rt583,rt185,rt185,rt185,rt2,rt185,rt185,rt185,rt3,rt185,rt185,(135801850,1966316),(150437380,1758569),(150437241,1758570),(157701560,1675590)],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt0,rt1,rt0,rt0,rt1,rt2,rt2,rt47,rt2,rt3,rt48,rt14,rt1,rt9,rt2,rt0,rt0,rt1,rt2,rt259,rt247,rt1,rt0,rt46,rt41] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt27,rt27,rt27,rt3,rt27,rt27,rt27,rt3,rt27,rt27,rt485,rt584,rt46,rt41],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt2,rt2,rt0,rt19,rt0,rt54,rt1,rt47,rt0,rt58,rt48,rt0,(241701805,1041854),rt1,rt0,rt1,rt3,(219671965,1166295),rt0,rt259,rt247,rt4,(227320630,1123090),rt46,rt41] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt27,rt27,rt27,rt0,rt27,rt27,rt27,rt0,rt27,rt27,rt485,rt584,rt46,rt41],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt1,rt0,rt0,rt0,rt1,rt1,rt0,rt317,rt1,rt318,rt319,rt0,rt0,rt1,rt1,rt2,rt4,rt2,rt4,(155289812,1703139),(56784910,4885086),rt4,(229636802,1110006),(150397955,1759019),(156579682,1688405)] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt88,rt88,rt88,rt186,rt186,rt186,rt2,rt186,rt186,rt186,rt2,rt186,rt186,rt485,(151780454,1743227),(150397955,1759019),(156579682,1688405)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt0,rt0,rt2,rt2,rt54,rt0,rt47,rt0,rt58,rt48,rt0,rt0,rt3,rt4,rt6,rt0,rt2,rt0,rt259,rt247,rt1,rt1,rt46,rt41] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt27,rt27,rt27,rt1,rt27,rt27,rt27,rt1,rt27,rt27,rt485,rt584,rt46,rt41],
quote90 11901 125755707364 3577510762 202924386 1260898 0 0 [rt1,rt2,rt0,rt0,rt2,rt3,rt0,(198138003,1300553),rt1,rt6,rt1,rt9,rt3,rt14,rt6,rt0,rt0,rt3,rt6,rt2,(90761139,3007168),rt1,(235019800,1079599),(155338256,1702586),(160358724,1645237)] [rt407,rt407,rt407,rt407,rt407,rt407,rt407,rt407,rt6,rt3,rt2,rt408,rt408,rt408,rt2,rt408,rt408,rt408,rt9,rt408,rt408,(140702865,1892491),(155338394,1702584),(155338256,1702586),(160358724,1645237)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt1,rt1,rt1,rt0,rt54,rt4,rt47,rt2,rt58,rt48,rt1,rt2,rt0,rt1,rt2,rt0,rt0,rt2,rt259,rt247,rt1,rt1,rt46,rt41] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt27,rt27,rt27,(242085337,1039688),rt27,rt27,rt27,rt1,rt27,rt27,rt485,rt584,rt46,rt41],
quote90 11901 116906430144 3490446990 228768434 1114912 0 0 [rt1,rt3,rt1,rt1,rt3,rt1,rt3,(173164990,1507450),rt9,rt6,rt1,rt1,rt1,rt9,rt3,rt6,rt0,rt0,rt0,rt0,(91128199,2994451),rt1,(231293257,1100649),(152875164,1730722),(160399551,1644770)] [rt409,rt409,rt409,rt409,rt409,rt409,rt409,rt409,rt3,rt3,rt6,rt410,rt410,rt410,rt9,rt410,rt410,rt410,rt9,rt410,rt410,(138239773,1929593),(152875303,1730720),(152875164,1730722),(160399551,1644770)],
quote90 0 165649771546 0 250671290 991188 0 0 [rt4,rt1,rt4,rt2,rt1,rt19,rt0,rt4,rt0,rt0,rt0,rt4,rt0,rt2,rt1,rt1,rt2,rt0,rt2,rt1,(94040050,2893568),rt1,rt1,(156454868,1689831),(160723425,1641071)] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt4,rt187,rt187,rt187,rt19,rt187,rt187,rt187,rt0,rt187,rt187,(150070265,1762762),(164705795,1595580),(156454868,1689831),(160723425,1641071)],
quote90 11901 129930304313 3795708195 202924386 1260898 0 0 [rt9,rt3,rt9,rt6,rt3,rt3,rt1,rt1,rt2,rt1,rt3,rt1,rt2,rt0,rt6,rt1,rt9,rt6,rt9,rt0,(82564921,3318212),rt4,(236661364,1070326),(154589250,1711142),rt41] [rt411,rt411,rt411,rt411,rt411,rt411,rt411,rt411,rt3,(191132340,1358593),rt0,rt412,rt412,rt412,rt1,rt412,rt412,rt412,rt2,rt412,rt412,(141787871,1876147),(156423401,1690190),(154589250,1711142),rt41],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt4,rt0,rt1,rt1,rt2,rt54,rt1,rt47,rt0,rt58,rt48,rt1,rt0,rt1,rt4,rt1,rt2,rt0,rt0,rt259,rt247,rt4,(227320630,1123090),rt46,rt41] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt27,rt27,rt27,rt1,rt27,rt27,rt27,rt1,rt27,rt27,rt485,rt584,rt46,rt41],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt2,rt0,rt2,rt0,rt1,rt54,rt4,rt47,rt0,rt58,rt48,rt19,rt1,rt0,rt1,rt0,rt2,rt0,rt2,rt259,rt247,rt4,rt1,rt46,rt41] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt27,rt27,rt27,(242085337,1039688),rt27,rt27,rt27,rt0,rt27,rt27,rt485,rt584,rt46,rt41]]
private theorem success : checkAll pk2_20_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26412397722994640,44992281446318952,43005708552119488,55676949121334160,38678363256123840,50823175450565752,52102000434799888,58338169475132176⟩,⟨26412396840709736,39416770984549368,38480259261891448,48476954097480288,35489211335225340,45160614266915304,45851213028165520,52514936651604712⟩,⟨26412396441429608,35710060615528732,33200569053344320,41288642484264792,31564101965343872,39509277789183184,37807667013681472,44543252094342072⟩,⟨23765231948906184,33547811920158544,33200567840322768,39407693961726848,31564100752322320,37661561268292024,37807665800659920,42976835746283176⟩,⟨22381075037493976,32849055011037456,32152195988832148,38284851990834568,31007037498046672,36913386308379120,36759525213589872,41743597350740568⟩,⟨14352592085065286,32674166595135528,30174096107092152,37605376723899720,27153694841159980,35775772995543036,35385379197092916,40686686530846032⟩,⟨14352591664850398,24450325431867036,25653665966298160,36196459124037920,22901161760856940,34460444697726340,31297044726873888,38557189408593424⟩,⟨10037612086889892,22025924808450380,24941872102167816,33665202749468628,22553185547517220,31685135998564152,31297041721179176,36814074742718968⟩,⟨6813657712,13393119783235454,21961019108752800,31337346170905548,16231176600881332,24837272709931144,28089182883138400,34932336035716456⟩,⟨4319733116,11749790544577392,21961016614828204,30186874098802696,16231174106956736,23781307503239700,28089180389213804,34092682848224000⟩,⟨4121089980,11749790345934256,21961016416185068,30186873900159560,16231173908313600,23781307304596564,28089180190570668,34092682649580864⟩,⟨2398979956,10065378710472430,10933534086751844,29007640860416832,12416426038657048,22698943801900524,23349957726428936,33232038966563784⟩,⟨2298892512,10065378610384986,10933533986664400,20998910298156872,11825167670013552,22097345364126028,22758699357785440,33030877051897912⟩]
private theorem credit : claim92 pk2_20_4_4_0 mn introIndices startCap (flat92 60361008356504984) qs92 = true := by decide +kernel
private theorem amount : price pk2_20_4_4_0 lg 60361008356504984 ≤ 104882410185706698 := by decide +kernel
theorem cert : Cert pk2_20_4_4_0 vx1 104882410185706698 := approve _ lg mn tickets _ success 60361008356504984 qs92 credit amount
theorem total : totalFee pk2_20_4_4_0 104882410185706698 ≤ 108505806527680377 := by decide +kernel
end pk2_20_4_4_0_v
namespace pk2_21_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,209934897840,17294054462,40915636],
![0,0,0,1436826840],
vx0,
![1134809615812,0,0,0],
vx0,
vx0,
vx0,
vx0,
![0,0,0,409476063],
vx0,
vx0,
![0,0,197180858001,0],
vx0,
![18314362831562,719380476152,0,0],
![325708745816,10233429097,0,0],
![28236928280573,296090464219,0,229720925],
![26360447061981,198547206339,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx45
  | some i => match i.val with
    | 1 => ![720380400233,55813600598,13372966622,223247927]
    | 3 => ![1583343713036,70932431072,17830622178,180402622]
    | 4 => ![1304500022032,58484905128,13372966684,223247297]
    | 5 => vx46
    | 7 => vx46
    | 9 => ![2580960855438,136565387294,29628438470,447630179]
    | 10 => vx45
    | 12 => ![4171880239157,149399608267,32128293689,388971904]
    | 13 => vx45
    | 15 => ![3986398798997,142432127872,29006830101,420759024]
    | 16 => ![4495207722377,184839044206,45226063286,352590019]
    | 17 => ![3488733397004,145902423491,30678799922,404926784]
    | 18 => vx46
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt3,rt0,rt1,rt1,rt4,rt206,rt3,rt2,rt252,rt2,rt2,rt2,rt2,rt1,rt0,rt0,rt1,(185860454,1402270),(67963694,4059811),rt4,rt1,rt757,rt758] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt95,rt95,rt95,rt0,rt95,rt95,rt95,(179531453,1454705),rt95,rt95,(164375938,1599348),rt581,rt757,rt758],
quote90 11901 70931649322 6388425628 202924386 1260898 176540755 1479482 [rt2,rt0,rt3,rt1,rt0,rt1,rt1,(210992722,1215322),rt2,rt9,rt1,rt6,rt3,rt3,rt2,rt1,rt1,rt2,rt2,rt1,(83765410,3269236),rt1,rt1,rt759,rt760] [rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt3,rt3,rt2,rt97,rt97,rt97,rt6,rt97,rt97,rt97,rt3,rt97,rt97,rt761,rt761,rt759,rt760],
quote90 11901 58484120499 6867334605 175960032 1484294 132405551 2017476 [rt2,rt2,rt2,rt0,rt1,rt1,rt4,rt206,rt1,rt1,rt1,rt0,rt3,rt1,rt0,rt2,rt2,rt0,rt4,rt1,(78659504,3489146),rt19,(249119309,999954),rt762,rt763] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt275,rt275,rt275,rt98,rt98,rt98,rt614,rt98,rt98,rt98,rt614,rt98,rt98,rt581,rt581,rt762,rt763],
quote90 11901 134544546632 3767153075 170456489 1529890 0 0 [rt0,rt0,rt1,rt4,rt1,rt0,rt1,rt36,rt9,rt2,rt2,rt6,rt0,rt14,rt1,rt1,rt3,rt0,rt1,rt138,rt139,rt4,rt2,rt46,rt41] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt6,rt17,rt17,rt17,rt2,rt17,rt17,rt17,rt3,rt17,rt17,rt99,rt99,rt46,rt41],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt2,rt0,rt1,rt4,rt0,rt4,rt2,rt36,rt1,rt1,rt2,rt0,rt1,rt0,rt1,rt2,rt2,rt1,rt1,rt138,rt139,rt19,rt372,rt46,rt41] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt0,rt17,rt17,rt17,rt2,rt17,rt17,rt99,rt99,rt46,rt41],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt2,rt1,rt2,rt0,rt2,rt4,rt1,rt601,rt1,rt0,rt0,rt1,rt1,rt4,rt3,rt3,rt4,rt1,rt0,(186067624,1400554),(68039449,4055094),rt19,rt4,rt764,rt765] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt100,rt100,rt100,rt582,rt100,rt100,rt100,rt582,rt100,rt100,(164394601,1599135),(167193983,1567157),rt764,rt765],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt2,rt1,rt1,rt1,rt0,rt36,rt19,rt2,rt74,rt0,rt2,rt0,rt4,rt2,rt1,rt1,rt0,rt138,rt139,rt4,rt372,rt46,rt41] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt615,rt17,rt17,rt17,rt3,rt17,rt17,rt99,rt99,rt46,rt41],
quote90 11901 149398784567 2540656734 250671290 991188 0 0 [rt3,rt2,rt1,rt2,rt1,rt1,rt0,rt1,rt1,rt6,rt0,rt2,rt14,rt3,rt9,rt3,rt2,rt0,rt9,rt4,(97170762,2799070),rt4,rt4,(155350211,1702449),(159967691,1649704)] [rt413,rt413,rt413,rt413,rt413,rt413,rt413,rt413,rt3,rt3,rt2,rt14,rt14,rt14,rt9,rt14,rt14,rt14,rt2,rt14,rt14,(167905452,1559030),(168906213,1547598),(155350211,1702449),(159967691,1649704)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt4,rt0,rt4,rt1,rt270,rt1,rt36,rt1,rt1,rt74,rt1,rt0,rt19,rt0,rt1,rt0,rt2,rt0,rt138,rt139,rt1,rt372,rt46,rt41] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt2,rt17,rt17,rt17,rt2,rt17,rt17,rt99,rt99,rt46,rt41],
quote90 11901 142431306092 2271293700 266117638 936897 0 0 [rt1,rt1,rt0,rt2,rt1,rt2,rt2,(201436262,1273227),rt14,rt9,rt1,rt2,rt0,rt9,rt2,rt3,rt1,rt1,rt3,rt4,(93774413,2902771),rt1,rt4,(154798035,1708757),(159589928,1654019)] [rt414,rt414,rt414,rt414,rt414,rt414,rt414,rt414,(192821836,1344596),rt0,(192821836,1344596),rt415,rt415,rt415,rt1,rt415,rt415,rt415,rt0,rt415,rt415,(165999479,1580802),(166768224,1572021),(154798035,1708757),(159589928,1654019)],
quote90 0 184838158341 0 327800896 720094 0 0 [rt4,rt2,rt1,rt2,rt4,rt1,rt0,(314069826,768356),rt0,rt0,rt0,rt1,rt0,rt0,rt2,rt4,rt2,rt2,rt0,rt1,(103091212,2627395),rt19,rt4,(156312753,1691454),(160626199,1642181)] [rt416,rt416,rt416,rt416,rt416,rt416,rt416,rt416,rt0,rt2,rt2,rt417,rt417,rt417,rt0,rt417,rt417,rt417,rt2,rt417,rt417,(176864441,1476801),(177877288,1468409),(156312753,1691454),(160626199,1642181)],
quote90 11901 145901602452 3142917339 250671290 991188 0 0 [rt3,rt14,rt14,rt2,rt1,rt4,rt3,(213047163,1203717),rt0,rt1,rt6,rt0,rt6,rt1,rt3,rt3,rt9,rt6,rt6,rt0,(84661667,3232672),rt0,rt4,(153316491,1725680),rt41] [rt418,rt418,rt418,rt418,rt418,rt418,rt418,rt418,rt2,(168749799,1549385),(168749799,1549385),rt419,rt419,rt419,rt2,rt419,rt419,rt419,rt1,rt419,rt419,(166948788,1569958),(167913409,1558939),(153316491,1725680),rt41],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt2,rt0,rt4,rt1,rt4,rt2,rt36,rt4,rt1,rt0,rt4,rt2,rt4,rt19,rt0,rt1,rt0,rt2,rt138,rt139,rt19,rt372,rt46,rt41] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt0,rt17,rt17,rt17,rt0,rt17,rt17,rt99,rt99,rt46,rt41],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt1,rt1,rt1,rt4,rt4,rt1,rt36,rt2,rt1,rt74,rt0,rt0,rt0,rt2,rt4,rt0,rt0,rt2,rt138,rt139,rt4,rt1,rt46,rt41] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt0,rt17,rt17,rt17,rt2,rt17,rt17,rt99,rt99,rt46,rt41]]
private theorem success : checkAll pk2_21_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨34587953257631104,53167836980955424,51181264086755952,63852504655970624,46853918790760304,58998730985202216,60277555969436352,66513725009768640⟩,⟨34587953157631104,47592327301470728,46655815578812808,56652510414401656,43664767652146704,53336170583836672,54026769345086880,60690492968526080⟩,⟨30431100205694120,40466609742310432,41376125618757336,49464199049677800,39739658530756880,47684834354596256,45983223579094480,52718808659755080⟩,⟨23409260386612496,38132752018666264,41376107322233240,47583233443637320,37066854340917104,45837100750202536,45983205282570384,51152375228193640⟩,⟨21841217660313884,37081056369745080,39379773320850088,46022205922776464,35524751009487804,44629952579110320,44585106570767456,49868125161796192⟩,⟨14035853322632586,36611033348193448,36009619049997860,44904561239123872,31578808567240108,41278655642998432,42649342128093552,48660943450678720⟩,⟨14035827882038226,27626039405722276,29731374830156280,42534956401120824,25662981039113496,39005173677476936,37191028917853888,45606578446633384⟩,⟨9217123554197502,24363119694748016,29731373037455816,39460901224249384,24764967843877556,35801801624283620,37191027125153384,43586060100403128⟩,⟨31052301728,14267734602318320,25628519604709724,36441341382254680,19267200557593920,28687533506655736,32960178631247220,40954615737002080⟩,⟨29402951944,12517094480573864,25628517955359952,35114613134433124,19267198908244136,27531662783801436,32960176981897436,39973701559338816⟩,⟨29297729400,12517094375351320,25628517850137408,35114613029210580,19267198803021592,27531662678578892,32960176876674892,39973701454116272⟩,⟨26862764440,10722687506181818,13117141768087966,33754715830812060,15369714829549522,26346894443271800,28486829734873052,38968263677629992⟩,⟨26762309704,10722687405727082,13117141667633230,23839802311050608,14637824825914542,25602884488669920,27754939731238072,38719999393993448⟩]
private theorem credit : claim92 pk2_21_0_0_0 mn introIndices startCap (flat92 68536572047979888) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_0_0_0 lg 68536572047979888 ≤ 123996894269179772 := by decide +kernel
theorem cert : Cert pk2_21_0_0_0 vx1 123996894269179772 := approve _ lg mn tickets _ success 68536572047979888 qs92 credit amount
theorem total : totalFee pk2_21_0_0_0 123996894269179772 ≤ 127440823230412151 := by decide +kernel
end pk2_21_0_0_0_v

end
end Band78A1.Early80

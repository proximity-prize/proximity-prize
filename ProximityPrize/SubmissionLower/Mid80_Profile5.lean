import ProximityPrize.SubmissionLower.Mid80_Profile1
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

section Prof_pk1_26_18_16_0
def pk1_26_18_16_0 : Profile := ⟨HS285, ML555, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk1_26_18_16_0_seedTab (i : ℕ) : Mass := ML556.getD i (fun _ => 0)
private theorem pk1_26_18_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_16_0.cutWeight 0) i k = pk1_26_18_16_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_16_0.cutWeight 0) pk1_26_18_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_16_0_seedLimit_eq : pk1_26_18_16_0.seedLimit = 1649471665 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_16_0.cutWeight 0) pk1_26_18_16_0.history pk1_26_18_16_0_seedTab pk1_26_18_16_0_seedRun]; decide +kernel
private def pk1_26_18_16_0_pointTab (i : ℕ) : Mass := ML557.getD i (fun _ => 0)
private theorem pk1_26_18_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_16_0.cutWeight 2) i k = pk1_26_18_16_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_16_0.cutWeight 2) pk1_26_18_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_16_0_pointLimit_eq : pk1_26_18_16_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_16_0.cutWeight 2) (fun _ => pk1_26_18_16_0.initialMass) pk1_26_18_16_0_pointTab pk1_26_18_16_0_pointRun]; decide +kernel
theorem pk1_26_18_16_0_valid : pk1_26_18_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_16_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_16_0
section Prof_pk1_26_18_18_0
def pk1_26_18_18_0 : Profile := ⟨HS101, ML235, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk1_26_18_18_0_seedTab (i : ℕ) : Mass := ML236.getD i (fun _ => 0)
private theorem pk1_26_18_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_18_0.cutWeight 0) i k = pk1_26_18_18_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_18_0.cutWeight 0) pk1_26_18_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_18_0_seedLimit_eq : pk1_26_18_18_0.seedLimit = 1495724221 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_18_0.cutWeight 0) pk1_26_18_18_0.history pk1_26_18_18_0_seedTab pk1_26_18_18_0_seedRun]; decide +kernel
private def pk1_26_18_18_0_pointTab (i : ℕ) : Mass := ML237.getD i (fun _ => 0)
private theorem pk1_26_18_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_18_0.cutWeight 2) i k = pk1_26_18_18_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_18_0.cutWeight 2) pk1_26_18_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_18_0_pointLimit_eq : pk1_26_18_18_0.pointLimit = 997238783472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_18_0.cutWeight 2) (fun _ => pk1_26_18_18_0.initialMass) pk1_26_18_18_0_pointTab pk1_26_18_18_0_pointRun]; decide +kernel
theorem pk1_26_18_18_0_valid : pk1_26_18_18_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_18_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_18_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_18_0
section Prof_pk1_26_18_2_0
def pk1_26_18_2_0 : Profile := ⟨HS286, ML558, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk1_26_18_2_0_seedTab (i : ℕ) : Mass := ML559.getD i (fun _ => 0)
private theorem pk1_26_18_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_2_0.cutWeight 0) i k = pk1_26_18_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_2_0.cutWeight 0) pk1_26_18_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_2_0_seedLimit_eq : pk1_26_18_2_0.seedLimit = 1500148688 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_2_0.cutWeight 0) pk1_26_18_2_0.history pk1_26_18_2_0_seedTab pk1_26_18_2_0_seedRun]; decide +kernel
private def pk1_26_18_2_0_pointTab (i : ℕ) : Mass := ML560.getD i (fun _ => 0)
private theorem pk1_26_18_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_2_0.cutWeight 2) i k = pk1_26_18_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_2_0.cutWeight 2) pk1_26_18_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_2_0_pointLimit_eq : pk1_26_18_2_0.pointLimit = 997238783472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_2_0.cutWeight 2) (fun _ => pk1_26_18_2_0.initialMass) pk1_26_18_2_0_pointTab pk1_26_18_2_0_pointRun]; decide +kernel
theorem pk1_26_18_2_0_valid : pk1_26_18_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_2_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_2_0
section Prof_pk1_26_26_10_0
def pk1_26_26_10_0 : Profile := ⟨HS102, ML238, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk1_26_26_10_0_seedTab (i : ℕ) : Mass := ML123.getD i (fun _ => 0)
private theorem pk1_26_26_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_10_0.cutWeight 0) i k = pk1_26_26_10_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_10_0.cutWeight 0) pk1_26_26_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_10_0_seedLimit_eq : pk1_26_26_10_0.seedLimit = 1477474626 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_10_0.cutWeight 0) pk1_26_26_10_0.history pk1_26_26_10_0_seedTab pk1_26_26_10_0_seedRun]; decide +kernel
private def pk1_26_26_10_0_pointTab (i : ℕ) : Mass := ML124.getD i (fun _ => 0)
private theorem pk1_26_26_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_10_0.cutWeight 2) i k = pk1_26_26_10_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_10_0.cutWeight 2) pk1_26_26_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_10_0_pointLimit_eq : pk1_26_26_10_0.pointLimit = 997238783472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_10_0.cutWeight 2) (fun _ => pk1_26_26_10_0.initialMass) pk1_26_26_10_0_pointTab pk1_26_26_10_0_pointRun]; decide +kernel
theorem pk1_26_26_10_0_valid : pk1_26_26_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_10_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_10_0
section Prof_pk1_26_26_18_0
def pk1_26_26_18_0 : Profile := ⟨HS287, ML561, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk1_26_26_18_0_seedTab (i : ℕ) : Mass := ML492.getD i (fun _ => 0)
private theorem pk1_26_26_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_18_0.cutWeight 0) i k = pk1_26_26_18_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_18_0.cutWeight 0) pk1_26_26_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_18_0_seedLimit_eq : pk1_26_26_18_0.seedLimit = 1483057901 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_18_0.cutWeight 0) pk1_26_26_18_0.history pk1_26_26_18_0_seedTab pk1_26_26_18_0_seedRun]; decide +kernel
private def pk1_26_26_18_0_pointTab (i : ℕ) : Mass := ML493.getD i (fun _ => 0)
private theorem pk1_26_26_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_18_0.cutWeight 2) i k = pk1_26_26_18_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_18_0.cutWeight 2) pk1_26_26_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_18_0_pointLimit_eq : pk1_26_26_18_0.pointLimit = 997238783472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_18_0.cutWeight 2) (fun _ => pk1_26_26_18_0.initialMass) pk1_26_26_18_0_pointTab pk1_26_26_18_0_pointRun]; decide +kernel
theorem pk1_26_26_18_0_valid : pk1_26_26_18_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_18_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_18_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_18_0
section Prof_pk1_26_26_24_0
def pk1_26_26_24_0 : Profile := ⟨HS103, ML239, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk1_26_26_24_0_seedTab (i : ℕ) : Mass := ML120.getD i (fun _ => 0)
private theorem pk1_26_26_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_24_0.cutWeight 0) i k = pk1_26_26_24_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_24_0.cutWeight 0) pk1_26_26_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_24_0_seedLimit_eq : pk1_26_26_24_0.seedLimit = 1626798191 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_24_0.cutWeight 0) pk1_26_26_24_0.history pk1_26_26_24_0_seedTab pk1_26_26_24_0_seedRun]; decide +kernel
private def pk1_26_26_24_0_pointTab (i : ℕ) : Mass := ML121.getD i (fun _ => 0)
private theorem pk1_26_26_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_24_0.cutWeight 2) i k = pk1_26_26_24_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_24_0.cutWeight 2) pk1_26_26_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_24_0_pointLimit_eq : pk1_26_26_24_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_24_0.cutWeight 2) (fun _ => pk1_26_26_24_0.initialMass) pk1_26_26_24_0_pointTab pk1_26_26_24_0_pointRun]; decide +kernel
theorem pk1_26_26_24_0_valid : pk1_26_26_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_24_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_24_0
section Prof_pk1_26_26_2_0
def pk1_26_26_2_0 : Profile := ⟨HS288, ML562, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk1_26_26_2_0_seedTab (i : ℕ) : Mass := ML123.getD i (fun _ => 0)
private theorem pk1_26_26_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_2_0.cutWeight 0) i k = pk1_26_26_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_2_0.cutWeight 0) pk1_26_26_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_2_0_seedLimit_eq : pk1_26_26_2_0.seedLimit = 1488274236 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_2_0.cutWeight 0) pk1_26_26_2_0.history pk1_26_26_2_0_seedTab pk1_26_26_2_0_seedRun]; decide +kernel
private def pk1_26_26_2_0_pointTab (i : ℕ) : Mass := ML124.getD i (fun _ => 0)
private theorem pk1_26_26_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_2_0.cutWeight 2) i k = pk1_26_26_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_2_0.cutWeight 2) pk1_26_26_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_2_0_pointLimit_eq : pk1_26_26_2_0.pointLimit = 997238783472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_2_0.cutWeight 2) (fun _ => pk1_26_26_2_0.initialMass) pk1_26_26_2_0_pointTab pk1_26_26_2_0_pointRun]; decide +kernel
theorem pk1_26_26_2_0_valid : pk1_26_26_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_2_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_2_0
section Prof_pk1_26_26_8_0
def pk1_26_26_8_0 : Profile := ⟨HS104, ML240, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk1_26_26_8_0_seedTab (i : ℕ) : Mass := ML241.getD i (fun _ => 0)
private theorem pk1_26_26_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_8_0.cutWeight 0) i k = pk1_26_26_8_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_8_0.cutWeight 0) pk1_26_26_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_8_0_seedLimit_eq : pk1_26_26_8_0.seedLimit = 1631222070 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_8_0.cutWeight 0) pk1_26_26_8_0.history pk1_26_26_8_0_seedTab pk1_26_26_8_0_seedRun]; decide +kernel
private def pk1_26_26_8_0_pointTab (i : ℕ) : Mass := ML242.getD i (fun _ => 0)
private theorem pk1_26_26_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_8_0.cutWeight 2) i k = pk1_26_26_8_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_8_0.cutWeight 2) pk1_26_26_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_8_0_pointLimit_eq : pk1_26_26_8_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_8_0.cutWeight 2) (fun _ => pk1_26_26_8_0.initialMass) pk1_26_26_8_0_pointTab pk1_26_26_8_0_pointRun]; decide +kernel
theorem pk1_26_26_8_0_valid : pk1_26_26_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_8_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_8_0
section Prof_pk1_26_2_0_0
def pk1_26_2_0_0 : Profile := ⟨HS289, ML563, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk1_26_2_0_0_seedTab (i : ℕ) : Mass := ML127.getD i (fun _ => 0)
private theorem pk1_26_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_2_0_0.cutWeight 0) i k = pk1_26_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_2_0_0.cutWeight 0) pk1_26_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_2_0_0_seedLimit_eq : pk1_26_2_0_0.seedLimit = 1664363059 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_2_0_0.cutWeight 0) pk1_26_2_0_0.history pk1_26_2_0_0_seedTab pk1_26_2_0_0_seedRun]; decide +kernel
private def pk1_26_2_0_0_pointTab (i : ℕ) : Mass := ML128.getD i (fun _ => 0)
private theorem pk1_26_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_2_0_0.cutWeight 2) i k = pk1_26_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_2_0_0.cutWeight 2) pk1_26_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_2_0_0_pointLimit_eq : pk1_26_2_0_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_2_0_0.cutWeight 2) (fun _ => pk1_26_2_0_0.initialMass) pk1_26_2_0_0_pointTab pk1_26_2_0_0_pointRun]; decide +kernel
theorem pk1_26_2_0_0_valid : pk1_26_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_2_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_2_0_0
section Prof_pk1_2_2_0_0
def pk1_2_2_0_0 : Profile := ⟨HS105, ML243, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk1_2_2_0_0_seedTab (i : ℕ) : Mass := ML20.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 0) i k = pk1_2_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_2_0_0_seedLimit_eq : pk1_2_2_0_0.seedLimit = 1886739754 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0.history pk1_2_2_0_0_seedTab pk1_2_2_0_0_seedRun]; decide +kernel
private def pk1_2_2_0_0_pointTab (i : ℕ) : Mass := ML21.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 2) i k = pk1_2_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_2_2_0_0.cutWeight 2) pk1_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_2_0_0_pointLimit_eq : pk1_2_2_0_0.pointLimit = 1381627082232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_0_0.cutWeight 2) (fun _ => pk1_2_2_0_0.initialMass) pk1_2_2_0_0_pointTab pk1_2_2_0_0_pointRun]; decide +kernel
theorem pk1_2_2_0_0_valid : pk1_2_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_2_2_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_2_0_0
section Prof_pk1_2_2_2_0
def pk1_2_2_2_0 : Profile := ⟨HS290, ML564, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk1_2_2_2_0_seedTab (i : ℕ) : Mass := ML425.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 0) i k = pk1_2_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_2_2_0_seedLimit_eq : pk1_2_2_2_0.seedLimit = 1731049446 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0.history pk1_2_2_2_0_seedTab pk1_2_2_2_0_seedRun]; decide +kernel
private def pk1_2_2_2_0_pointTab (i : ℕ) : Mass := ML426.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 2) i k = pk1_2_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_2_2_2_0.cutWeight 2) pk1_2_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_2_2_0_pointLimit_eq : pk1_2_2_2_0.pointLimit = 1295779703472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_2_0.cutWeight 2) (fun _ => pk1_2_2_2_0.initialMass) pk1_2_2_2_0_pointTab pk1_2_2_2_0_pointRun]; decide +kernel
theorem pk1_2_2_2_0_valid : pk1_2_2_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_2_2_2_0 W63 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_2_2_0
section Prof_pk1_30_10_0_0
def pk1_30_10_0_0 : Profile := ⟨HS106, ML244, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk1_30_10_0_0_seedTab (i : ℕ) : Mass := ML144.getD i (fun _ => 0)
private theorem pk1_30_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_0_0.cutWeight 0) i k = pk1_30_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_0_0.cutWeight 0) pk1_30_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_0_0_seedLimit_eq : pk1_30_10_0_0.seedLimit = 1617903107 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_0_0.cutWeight 0) pk1_30_10_0_0.history pk1_30_10_0_0_seedTab pk1_30_10_0_0_seedRun]; decide +kernel
private def pk1_30_10_0_0_pointTab (i : ℕ) : Mass := ML145.getD i (fun _ => 0)
private theorem pk1_30_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_0_0.cutWeight 2) i k = pk1_30_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_0_0.cutWeight 2) pk1_30_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_0_0_pointLimit_eq : pk1_30_10_0_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_0_0.cutWeight 2) (fun _ => pk1_30_10_0_0.initialMass) pk1_30_10_0_0_pointTab pk1_30_10_0_0_pointRun]; decide +kernel
theorem pk1_30_10_0_0_valid : pk1_30_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_0_0
section Prof_pk1_30_10_10_0
def pk1_30_10_10_0 : Profile := ⟨HS291, ML565, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk1_30_10_10_0_seedTab (i : ℕ) : Mass := ML566.getD i (fun _ => 0)
private theorem pk1_30_10_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_10_0.cutWeight 0) i k = pk1_30_10_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_10_0.cutWeight 0) pk1_30_10_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_10_0_seedLimit_eq : pk1_30_10_10_0.seedLimit = 1446319612 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_10_0.cutWeight 0) pk1_30_10_10_0.history pk1_30_10_10_0_seedTab pk1_30_10_10_0_seedRun]; decide +kernel
private def pk1_30_10_10_0_pointTab (i : ℕ) : Mass := ML567.getD i (fun _ => 0)
private theorem pk1_30_10_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_10_0.cutWeight 2) i k = pk1_30_10_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_10_0.cutWeight 2) pk1_30_10_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_10_0_pointLimit_eq : pk1_30_10_10_0.pointLimit = 997238783472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_10_0.cutWeight 2) (fun _ => pk1_30_10_10_0.initialMass) pk1_30_10_10_0_pointTab pk1_30_10_10_0_pointRun]; decide +kernel
theorem pk1_30_10_10_0_valid : pk1_30_10_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_10_0 W29 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_10_0
section Prof_pk1_30_10_2_0
def pk1_30_10_2_0 : Profile := ⟨HS107, ML245, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk1_30_10_2_0_seedTab (i : ℕ) : Mass := ML246.getD i (fun _ => 0)
private theorem pk1_30_10_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_2_0.cutWeight 0) i k = pk1_30_10_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_2_0.cutWeight 0) pk1_30_10_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_2_0_seedLimit_eq : pk1_30_10_2_0.seedLimit = 1471081775 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_2_0.cutWeight 0) pk1_30_10_2_0.history pk1_30_10_2_0_seedTab pk1_30_10_2_0_seedRun]; decide +kernel
private def pk1_30_10_2_0_pointTab (i : ℕ) : Mass := ML247.getD i (fun _ => 0)
private theorem pk1_30_10_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_2_0.cutWeight 2) i k = pk1_30_10_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_2_0.cutWeight 2) pk1_30_10_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_2_0_pointLimit_eq : pk1_30_10_2_0.pointLimit = 997238783472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_2_0.cutWeight 2) (fun _ => pk1_30_10_2_0.initialMass) pk1_30_10_2_0_pointTab pk1_30_10_2_0_pointRun]; decide +kernel
theorem pk1_30_10_2_0_valid : pk1_30_10_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_2_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_2_0
section Prof_pk1_30_10_8_0
def pk1_30_10_8_0 : Profile := ⟨HS292, ML568, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk1_30_10_8_0_seedTab (i : ℕ) : Mass := ML147.getD i (fun _ => 0)
private theorem pk1_30_10_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_8_0.cutWeight 0) i k = pk1_30_10_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_8_0.cutWeight 0) pk1_30_10_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_8_0_seedLimit_eq : pk1_30_10_8_0.seedLimit = 1593140944 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_8_0.cutWeight 0) pk1_30_10_8_0.history pk1_30_10_8_0_seedTab pk1_30_10_8_0_seedRun]; decide +kernel
private def pk1_30_10_8_0_pointTab (i : ℕ) : Mass := ML148.getD i (fun _ => 0)
private theorem pk1_30_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_8_0.cutWeight 2) i k = pk1_30_10_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_8_0.cutWeight 2) pk1_30_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_8_0_pointLimit_eq : pk1_30_10_8_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_8_0.cutWeight 2) (fun _ => pk1_30_10_8_0.initialMass) pk1_30_10_8_0_pointTab pk1_30_10_8_0_pointRun]; decide +kernel
theorem pk1_30_10_8_0_valid : pk1_30_10_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_8_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_8_0
section Prof_pk1_30_12_12_0
def pk1_30_12_12_0 : Profile := ⟨HS108, ML248, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk1_30_12_12_0_seedTab (i : ℕ) : Mass := ML199.getD i (fun _ => 0)
private theorem pk1_30_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_12_12_0.cutWeight 0) i k = pk1_30_12_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_12_12_0.cutWeight 0) pk1_30_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_12_12_0_seedLimit_eq : pk1_30_12_12_0.seedLimit = 1729420180 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_12_12_0.cutWeight 0) pk1_30_12_12_0.history pk1_30_12_12_0_seedTab pk1_30_12_12_0_seedRun]; decide +kernel
private def pk1_30_12_12_0_pointTab (i : ℕ) : Mass := ML200.getD i (fun _ => 0)
private theorem pk1_30_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_12_12_0.cutWeight 2) i k = pk1_30_12_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_12_12_0.cutWeight 2) pk1_30_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_12_12_0_pointLimit_eq : pk1_30_12_12_0.pointLimit = 1121965817904 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_12_12_0.cutWeight 2) (fun _ => pk1_30_12_12_0.initialMass) pk1_30_12_12_0_pointTab pk1_30_12_12_0_pointRun]; decide +kernel
theorem pk1_30_12_12_0_valid : pk1_30_12_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_12_12_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_12_12_0
section Prof_pk1_30_14_12_0
def pk1_30_14_12_0 : Profile := ⟨HS293, ML569, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk1_30_14_12_0_seedTab (i : ℕ) : Mass := ML570.getD i (fun _ => 0)
private theorem pk1_30_14_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_12_0.cutWeight 0) i k = pk1_30_14_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_12_0.cutWeight 0) pk1_30_14_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_12_0_seedLimit_eq : pk1_30_14_12_0.seedLimit = 1572095160 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_12_0.cutWeight 0) pk1_30_14_12_0.history pk1_30_14_12_0_seedTab pk1_30_14_12_0_seedRun]; decide +kernel
private def pk1_30_14_12_0_pointTab (i : ℕ) : Mass := ML571.getD i (fun _ => 0)
private theorem pk1_30_14_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_12_0.cutWeight 2) i k = pk1_30_14_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_12_0.cutWeight 2) pk1_30_14_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_12_0_pointLimit_eq : pk1_30_14_12_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_12_0.cutWeight 2) (fun _ => pk1_30_14_12_0.initialMass) pk1_30_14_12_0_pointTab pk1_30_14_12_0_pointRun]; decide +kernel
theorem pk1_30_14_12_0_valid : pk1_30_14_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_14_12_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_14_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_14_12_0
section Prof_pk1_30_14_4_0
def pk1_30_14_4_0 : Profile := ⟨HS109, ML249, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk1_30_14_4_0_seedTab (i : ℕ) : Mass := ML250.getD i (fun _ => 0)
private theorem pk1_30_14_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_4_0.cutWeight 0) i k = pk1_30_14_4_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_4_0.cutWeight 0) pk1_30_14_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_4_0_seedLimit_eq : pk1_30_14_4_0.seedLimit = 1601629487 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_4_0.cutWeight 0) pk1_30_14_4_0.history pk1_30_14_4_0_seedTab pk1_30_14_4_0_seedRun]; decide +kernel
private def pk1_30_14_4_0_pointTab (i : ℕ) : Mass := ML251.getD i (fun _ => 0)
private theorem pk1_30_14_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_4_0.cutWeight 2) i k = pk1_30_14_4_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_4_0.cutWeight 2) pk1_30_14_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_4_0_pointLimit_eq : pk1_30_14_4_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_4_0.cutWeight 2) (fun _ => pk1_30_14_4_0.initialMass) pk1_30_14_4_0_pointTab pk1_30_14_4_0_pointRun]; decide +kernel
theorem pk1_30_14_4_0_valid : pk1_30_14_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_14_4_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_14_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_14_4_0
section Prof_pk1_30_14_8_0
def pk1_30_14_8_0 : Profile := ⟨HS294, ML572, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk1_30_14_8_0_seedTab (i : ℕ) : Mass := ML570.getD i (fun _ => 0)
private theorem pk1_30_14_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_8_0.cutWeight 0) i k = pk1_30_14_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_8_0.cutWeight 0) pk1_30_14_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_8_0_seedLimit_eq : pk1_30_14_8_0.seedLimit = 1577959516 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_8_0.cutWeight 0) pk1_30_14_8_0.history pk1_30_14_8_0_seedTab pk1_30_14_8_0_seedRun]; decide +kernel
private def pk1_30_14_8_0_pointTab (i : ℕ) : Mass := ML571.getD i (fun _ => 0)
private theorem pk1_30_14_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_8_0.cutWeight 2) i k = pk1_30_14_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_8_0.cutWeight 2) pk1_30_14_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_8_0_pointLimit_eq : pk1_30_14_8_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_8_0.cutWeight 2) (fun _ => pk1_30_14_8_0.initialMass) pk1_30_14_8_0_pointTab pk1_30_14_8_0_pointRun]; decide +kernel
theorem pk1_30_14_8_0_valid : pk1_30_14_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_14_8_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_14_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_14_8_0
section Prof_pk1_30_18_0_0
def pk1_30_18_0_0 : Profile := ⟨HS110, ML252, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk1_30_18_0_0_seedTab (i : ℕ) : Mass := ML159.getD i (fun _ => 0)
private theorem pk1_30_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_0_0.cutWeight 0) i k = pk1_30_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_0_0.cutWeight 0) pk1_30_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_0_0_seedLimit_eq : pk1_30_18_0_0.seedLimit = 1619932748 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_0_0.cutWeight 0) pk1_30_18_0_0.history pk1_30_18_0_0_seedTab pk1_30_18_0_0_seedRun]; decide +kernel
private def pk1_30_18_0_0_pointTab (i : ℕ) : Mass := ML160.getD i (fun _ => 0)
private theorem pk1_30_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_0_0.cutWeight 2) i k = pk1_30_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_0_0.cutWeight 2) pk1_30_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_0_0_pointLimit_eq : pk1_30_18_0_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_0_0.cutWeight 2) (fun _ => pk1_30_18_0_0.initialMass) pk1_30_18_0_0_pointTab pk1_30_18_0_0_pointRun]; decide +kernel
theorem pk1_30_18_0_0_valid : pk1_30_18_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_18_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_18_0_0
section Prof_pk1_30_18_16_0
def pk1_30_18_16_0 : Profile := ⟨HS295, ML573, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk1_30_18_16_0_seedTab (i : ℕ) : Mass := ML162.getD i (fun _ => 0)
private theorem pk1_30_18_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_16_0.cutWeight 0) i k = pk1_30_18_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_16_0.cutWeight 0) pk1_30_18_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_16_0_seedLimit_eq : pk1_30_18_16_0.seedLimit = 1615508281 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_16_0.cutWeight 0) pk1_30_18_16_0.history pk1_30_18_16_0_seedTab pk1_30_18_16_0_seedRun]; decide +kernel
private def pk1_30_18_16_0_pointTab (i : ℕ) : Mass := ML163.getD i (fun _ => 0)
private theorem pk1_30_18_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_16_0.cutWeight 2) i k = pk1_30_18_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_16_0.cutWeight 2) pk1_30_18_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_16_0_pointLimit_eq : pk1_30_18_16_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_16_0.cutWeight 2) (fun _ => pk1_30_18_16_0.initialMass) pk1_30_18_16_0_pointTab pk1_30_18_16_0_pointRun]; decide +kernel
theorem pk1_30_18_16_0_valid : pk1_30_18_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_18_16_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_18_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_18_16_0
section Prof_pk1_30_18_2_0
def pk1_30_18_2_0 : Profile := ⟨HS111, ML253, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk1_30_18_2_0_seedTab (i : ℕ) : Mass := ML165.getD i (fun _ => 0)
private theorem pk1_30_18_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_2_0.cutWeight 0) i k = pk1_30_18_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_2_0.cutWeight 0) pk1_30_18_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_2_0_seedLimit_eq : pk1_30_18_2_0.seedLimit = 1473111416 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_2_0.cutWeight 0) pk1_30_18_2_0.history pk1_30_18_2_0_seedTab pk1_30_18_2_0_seedRun]; decide +kernel
private def pk1_30_18_2_0_pointTab (i : ℕ) : Mass := ML166.getD i (fun _ => 0)
private theorem pk1_30_18_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_2_0.cutWeight 2) i k = pk1_30_18_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_2_0.cutWeight 2) pk1_30_18_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_2_0_pointLimit_eq : pk1_30_18_2_0.pointLimit = 997238783472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_2_0.cutWeight 2) (fun _ => pk1_30_18_2_0.initialMass) pk1_30_18_2_0_pointTab pk1_30_18_2_0_pointRun]; decide +kernel
theorem pk1_30_18_2_0_valid : pk1_30_18_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_18_2_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_18_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_18_2_0
section Prof_pk1_30_22_16_0
def pk1_30_22_16_0 : Profile := ⟨HS296, ML574, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk1_30_22_16_0_seedTab (i : ℕ) : Mass := ML575.getD i (fun _ => 0)
private theorem pk1_30_22_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_22_16_0.cutWeight 0) i k = pk1_30_22_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_22_16_0.cutWeight 0) pk1_30_22_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_22_16_0_seedLimit_eq : pk1_30_22_16_0.seedLimit = 1603913201 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_22_16_0.cutWeight 0) pk1_30_22_16_0.history pk1_30_22_16_0_seedTab pk1_30_22_16_0_seedRun]; decide +kernel
private def pk1_30_22_16_0_pointTab (i : ℕ) : Mass := ML576.getD i (fun _ => 0)
private theorem pk1_30_22_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_22_16_0.cutWeight 2) i k = pk1_30_22_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_22_16_0.cutWeight 2) pk1_30_22_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_22_16_0_pointLimit_eq : pk1_30_22_16_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_22_16_0.cutWeight 2) (fun _ => pk1_30_22_16_0.initialMass) pk1_30_22_16_0_pointTab pk1_30_22_16_0_pointRun]; decide +kernel
theorem pk1_30_22_16_0_valid : pk1_30_22_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_22_16_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_22_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_22_16_0
section Prof_pk1_30_24_0_0
def pk1_30_24_0_0 : Profile := ⟨HS112, ML254, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk1_30_24_0_0_seedTab (i : ℕ) : Mass := ML255.getD i (fun _ => 0)
private theorem pk1_30_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_24_0_0.cutWeight 0) i k = pk1_30_24_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_24_0_0.cutWeight 0) pk1_30_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_24_0_0_seedLimit_eq : pk1_30_24_0_0.seedLimit = 1753401544 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_24_0_0.cutWeight 0) pk1_30_24_0_0.history pk1_30_24_0_0_seedTab pk1_30_24_0_0_seedRun]; decide +kernel
private def pk1_30_24_0_0_pointTab (i : ℕ) : Mass := ML256.getD i (fun _ => 0)
private theorem pk1_30_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_24_0_0.cutWeight 2) i k = pk1_30_24_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_24_0_0.cutWeight 2) pk1_30_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_24_0_0_pointLimit_eq : pk1_30_24_0_0.pointLimit = 1121965817904 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_24_0_0.cutWeight 2) (fun _ => pk1_30_24_0_0.initialMass) pk1_30_24_0_0_pointTab pk1_30_24_0_0_pointRun]; decide +kernel
theorem pk1_30_24_0_0_valid : pk1_30_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_24_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_24_0_0
section Prof_pk1_30_26_0_0
def pk1_30_26_0_0 : Profile := ⟨HS297, ML577, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk1_30_26_0_0_seedTab (i : ℕ) : Mass := ML578.getD i (fun _ => 0)
private theorem pk1_30_26_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_0_0.cutWeight 0) i k = pk1_30_26_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_0_0.cutWeight 0) pk1_30_26_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_0_0_seedLimit_eq : pk1_30_26_0_0.seedLimit = 1606897576 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_0_0.cutWeight 0) pk1_30_26_0_0.history pk1_30_26_0_0_seedTab pk1_30_26_0_0_seedRun]; decide +kernel
private def pk1_30_26_0_0_pointTab (i : ℕ) : Mass := ML579.getD i (fun _ => 0)
private theorem pk1_30_26_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_0_0.cutWeight 2) i k = pk1_30_26_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_0_0.cutWeight 2) pk1_30_26_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_0_0_pointLimit_eq : pk1_30_26_0_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_0_0.cutWeight 2) (fun _ => pk1_30_26_0_0.initialMass) pk1_30_26_0_0_pointTab pk1_30_26_0_0_pointRun]; decide +kernel
theorem pk1_30_26_0_0_valid : pk1_30_26_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_0_0
section Prof_pk1_30_26_10_0
def pk1_30_26_10_0 : Profile := ⟨HS113, ML257, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk1_30_26_10_0_seedTab (i : ℕ) : Mass := ML258.getD i (fun _ => 0)
private theorem pk1_30_26_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_10_0.cutWeight 0) i k = pk1_30_26_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_10_0.cutWeight 0) pk1_30_26_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_10_0_seedLimit_eq : pk1_30_26_10_0.seedLimit = 1442812254 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_10_0.cutWeight 0) pk1_30_26_10_0.history pk1_30_26_10_0_seedTab pk1_30_26_10_0_seedRun]; decide +kernel
private def pk1_30_26_10_0_pointTab (i : ℕ) : Mass := ML259.getD i (fun _ => 0)
private theorem pk1_30_26_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_10_0.cutWeight 2) i k = pk1_30_26_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_10_0.cutWeight 2) pk1_30_26_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_10_0_pointLimit_eq : pk1_30_26_10_0.pointLimit = 997238783472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_10_0.cutWeight 2) (fun _ => pk1_30_26_10_0.initialMass) pk1_30_26_10_0_pointTab pk1_30_26_10_0_pointRun]; decide +kernel
theorem pk1_30_26_10_0_valid : pk1_30_26_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_10_0 W29 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_10_0
section Prof_pk1_30_26_16_0
def pk1_30_26_16_0 : Profile := ⟨HS298, ML580, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk1_30_26_16_0_seedTab (i : ℕ) : Mass := ML581.getD i (fun _ => 0)
private theorem pk1_30_26_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_16_0.cutWeight 0) i k = pk1_30_26_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_16_0.cutWeight 0) pk1_30_26_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_16_0_seedLimit_eq : pk1_30_26_16_0.seedLimit = 1601681241 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_16_0.cutWeight 0) pk1_30_26_16_0.history pk1_30_26_16_0_seedTab pk1_30_26_16_0_seedRun]; decide +kernel
private def pk1_30_26_16_0_pointTab (i : ℕ) : Mass := ML582.getD i (fun _ => 0)
private theorem pk1_30_26_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_16_0.cutWeight 2) i k = pk1_30_26_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_16_0.cutWeight 2) pk1_30_26_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_16_0_pointLimit_eq : pk1_30_26_16_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_16_0.cutWeight 2) (fun _ => pk1_30_26_16_0.initialMass) pk1_30_26_16_0_pointTab pk1_30_26_16_0_pointRun]; decide +kernel
theorem pk1_30_26_16_0_valid : pk1_30_26_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_16_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_16_0
section Prof_pk1_30_26_24_0
def pk1_30_26_24_0 : Profile := ⟨HS114, ML260, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk1_30_26_24_0_seedTab (i : ℕ) : Mass := ML174.getD i (fun _ => 0)
private theorem pk1_30_26_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_24_0.cutWeight 0) i k = pk1_30_26_24_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_24_0.cutWeight 0) pk1_30_26_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_24_0_seedLimit_eq : pk1_30_26_24_0.seedLimit = 1585209707 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_24_0.cutWeight 0) pk1_30_26_24_0.history pk1_30_26_24_0_seedTab pk1_30_26_24_0_seedRun]; decide +kernel
private def pk1_30_26_24_0_pointTab (i : ℕ) : Mass := ML175.getD i (fun _ => 0)
private theorem pk1_30_26_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_24_0.cutWeight 2) i k = pk1_30_26_24_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_24_0.cutWeight 2) pk1_30_26_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_24_0_pointLimit_eq : pk1_30_26_24_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_24_0.cutWeight 2) (fun _ => pk1_30_26_24_0.initialMass) pk1_30_26_24_0_pointTab pk1_30_26_24_0_pointRun]; decide +kernel
theorem pk1_30_26_24_0_valid : pk1_30_26_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_24_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_24_0
section Prof_pk1_30_26_26_0
def pk1_30_26_26_0 : Profile := ⟨HS299, ML583, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk1_30_26_26_0_seedTab (i : ℕ) : Mass := ML584.getD i (fun _ => 0)
private theorem pk1_30_26_26_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_26_0.cutWeight 0) i k = pk1_30_26_26_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_26_0.cutWeight 0) pk1_30_26_26_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_26_0_seedLimit_eq : pk1_30_26_26_0.seedLimit = 1438388375 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_26_0.cutWeight 0) pk1_30_26_26_0.history pk1_30_26_26_0_seedTab pk1_30_26_26_0_seedRun]; decide +kernel
private def pk1_30_26_26_0_pointTab (i : ℕ) : Mass := ML585.getD i (fun _ => 0)
private theorem pk1_30_26_26_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_26_0.cutWeight 2) i k = pk1_30_26_26_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_26_0.cutWeight 2) pk1_30_26_26_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_26_0_pointLimit_eq : pk1_30_26_26_0.pointLimit = 997238783472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_26_0.cutWeight 2) (fun _ => pk1_30_26_26_0.initialMass) pk1_30_26_26_0_pointTab pk1_30_26_26_0_pointRun]; decide +kernel
theorem pk1_30_26_26_0_valid : pk1_30_26_26_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_26_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_26_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_26_0
section Prof_pk1_30_26_2_0
def pk1_30_26_2_0 : Profile := ⟨HS115, ML261, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk1_30_26_2_0_seedTab (i : ℕ) : Mass := ML262.getD i (fun _ => 0)
private theorem pk1_30_26_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_2_0.cutWeight 0) i k = pk1_30_26_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_2_0.cutWeight 0) pk1_30_26_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_2_0_seedLimit_eq : pk1_30_26_2_0.seedLimit = 1460076244 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_2_0.cutWeight 0) pk1_30_26_2_0.history pk1_30_26_2_0_seedTab pk1_30_26_2_0_seedRun]; decide +kernel
private def pk1_30_26_2_0_pointTab (i : ℕ) : Mass := ML263.getD i (fun _ => 0)
private theorem pk1_30_26_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_2_0.cutWeight 2) i k = pk1_30_26_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_2_0.cutWeight 2) pk1_30_26_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_2_0_pointLimit_eq : pk1_30_26_2_0.pointLimit = 997238783472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_2_0.cutWeight 2) (fun _ => pk1_30_26_2_0.initialMass) pk1_30_26_2_0_pointTab pk1_30_26_2_0_pointRun]; decide +kernel
theorem pk1_30_26_2_0_valid : pk1_30_26_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_2_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_2_0
section Prof_pk1_30_26_8_0
def pk1_30_26_8_0 : Profile := ⟨HS300, ML586, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk1_30_26_8_0_seedTab (i : ℕ) : Mass := ML7.getD i (fun _ => 0)
private theorem pk1_30_26_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_8_0.cutWeight 0) i k = pk1_30_26_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_8_0.cutWeight 0) pk1_30_26_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_8_0_seedLimit_eq : pk1_30_26_8_0.seedLimit = 1589633586 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_8_0.cutWeight 0) pk1_30_26_8_0.history pk1_30_26_8_0_seedTab pk1_30_26_8_0_seedRun]; decide +kernel
private def pk1_30_26_8_0_pointTab (i : ℕ) : Mass := ML8.getD i (fun _ => 0)
private theorem pk1_30_26_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_8_0.cutWeight 2) i k = pk1_30_26_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_8_0.cutWeight 2) pk1_30_26_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_8_0_pointLimit_eq : pk1_30_26_8_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_8_0.cutWeight 2) (fun _ => pk1_30_26_8_0.initialMass) pk1_30_26_8_0_pointTab pk1_30_26_8_0_pointRun]; decide +kernel
theorem pk1_30_26_8_0_valid : pk1_30_26_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_8_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_8_0
section Prof_pk1_30_2_0_0
def pk1_30_2_0_0 : Profile := ⟨HS116, ML264, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk1_30_2_0_0_seedTab (i : ℕ) : Mass := ML192.getD i (fun _ => 0)
private theorem pk1_30_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_0_0.cutWeight 0) i k = pk1_30_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_2_0_0.cutWeight 0) pk1_30_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_2_0_0_seedLimit_eq : pk1_30_2_0_0.seedLimit = 1630399675 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_0_0.cutWeight 0) pk1_30_2_0_0.history pk1_30_2_0_0_seedTab pk1_30_2_0_0_seedRun]; decide +kernel
private def pk1_30_2_0_0_pointTab (i : ℕ) : Mass := ML193.getD i (fun _ => 0)
private theorem pk1_30_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_0_0.cutWeight 2) i k = pk1_30_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_2_0_0.cutWeight 2) pk1_30_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_2_0_0_pointLimit_eq : pk1_30_2_0_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_0_0.cutWeight 2) (fun _ => pk1_30_2_0_0.initialMass) pk1_30_2_0_0_pointTab pk1_30_2_0_0_pointRun]; decide +kernel
theorem pk1_30_2_0_0_valid : pk1_30_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_2_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_2_0_0
section Prof_pk1_30_2_2_0
def pk1_30_2_2_0 : Profile := ⟨HS301, ML587, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk1_30_2_2_0_seedTab (i : ℕ) : Mass := ML527.getD i (fun _ => 0)
private theorem pk1_30_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_2_0.cutWeight 0) i k = pk1_30_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_2_2_0.cutWeight 0) pk1_30_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_2_2_0_seedLimit_eq : pk1_30_2_2_0.seedLimit = 1483578343 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_2_0.cutWeight 0) pk1_30_2_2_0.history pk1_30_2_2_0_seedTab pk1_30_2_2_0_seedRun]; decide +kernel
private def pk1_30_2_2_0_pointTab (i : ℕ) : Mass := ML528.getD i (fun _ => 0)
private theorem pk1_30_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_2_0.cutWeight 2) i k = pk1_30_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_2_2_0.cutWeight 2) pk1_30_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_2_2_0_pointLimit_eq : pk1_30_2_2_0.pointLimit = 997238783472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_2_0.cutWeight 2) (fun _ => pk1_30_2_2_0.initialMass) pk1_30_2_2_0_pointTab pk1_30_2_2_0_pointRun]; decide +kernel
theorem pk1_30_2_2_0_valid : pk1_30_2_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_2_2_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_2_2_0
section Prof_pk1_30_30_0_0
def pk1_30_30_0_0 : Profile := ⟨HS117, ML265, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk1_30_30_0_0_seedTab (i : ℕ) : Mass := ML177.getD i (fun _ => 0)
private theorem pk1_30_30_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_0_0.cutWeight 0) i k = pk1_30_30_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_0_0.cutWeight 0) pk1_30_30_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_0_0_seedLimit_eq : pk1_30_30_0_0.seedLimit = 1595236160 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_0_0.cutWeight 0) pk1_30_30_0_0.history pk1_30_30_0_0_seedTab pk1_30_30_0_0_seedRun]; decide +kernel
private def pk1_30_30_0_0_pointTab (i : ℕ) : Mass := ML178.getD i (fun _ => 0)
private theorem pk1_30_30_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_0_0.cutWeight 2) i k = pk1_30_30_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_0_0.cutWeight 2) pk1_30_30_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_0_0_pointLimit_eq : pk1_30_30_0_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_0_0.cutWeight 2) (fun _ => pk1_30_30_0_0.initialMass) pk1_30_30_0_0_pointTab pk1_30_30_0_0_pointRun]; decide +kernel
theorem pk1_30_30_0_0_valid : pk1_30_30_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_0_0
section Prof_pk1_30_30_10_0
def pk1_30_30_10_0 : Profile := ⟨HS302, ML588, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk1_30_30_10_0_seedTab (i : ℕ) : Mass := ML518.getD i (fun _ => 0)
private theorem pk1_30_30_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_10_0.cutWeight 0) i k = pk1_30_30_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_10_0.cutWeight 0) pk1_30_30_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_10_0_seedLimit_eq : pk1_30_30_10_0.seedLimit = 1424480498 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_10_0.cutWeight 0) pk1_30_30_10_0.history pk1_30_30_10_0_seedTab pk1_30_30_10_0_seedRun]; decide +kernel
private def pk1_30_30_10_0_pointTab (i : ℕ) : Mass := ML519.getD i (fun _ => 0)
private theorem pk1_30_30_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_10_0.cutWeight 2) i k = pk1_30_30_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_10_0.cutWeight 2) pk1_30_30_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_10_0_pointLimit_eq : pk1_30_30_10_0.pointLimit = 997238783472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_10_0.cutWeight 2) (fun _ => pk1_30_30_10_0.initialMass) pk1_30_30_10_0_pointTab pk1_30_30_10_0_pointRun]; decide +kernel
theorem pk1_30_30_10_0_valid : pk1_30_30_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_10_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_10_0
section Prof_pk1_30_30_12_0
def pk1_30_30_12_0 : Profile := ⟨HS118, ML266, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk1_30_30_12_0_seedTab (i : ℕ) : Mass := ML267.getD i (fun _ => 0)
private theorem pk1_30_30_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_12_0.cutWeight 0) i k = pk1_30_30_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_12_0.cutWeight 0) pk1_30_30_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_12_0_seedLimit_eq : pk1_30_30_12_0.seedLimit = 1568587802 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_12_0.cutWeight 0) pk1_30_30_12_0.history pk1_30_30_12_0_seedTab pk1_30_30_12_0_seedRun]; decide +kernel
private def pk1_30_30_12_0_pointTab (i : ℕ) : Mass := ML268.getD i (fun _ => 0)
private theorem pk1_30_30_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_12_0.cutWeight 2) i k = pk1_30_30_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_12_0.cutWeight 2) pk1_30_30_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_12_0_pointLimit_eq : pk1_30_30_12_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_12_0.cutWeight 2) (fun _ => pk1_30_30_12_0.initialMass) pk1_30_30_12_0_pointTab pk1_30_30_12_0_pointRun]; decide +kernel
theorem pk1_30_30_12_0_valid : pk1_30_30_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_12_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_12_0
section Prof_pk1_30_30_14_0
def pk1_30_30_14_0 : Profile := ⟨HS303, ML589, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk1_30_30_14_0_seedTab (i : ℕ) : Mass := ML180.getD i (fun _ => 0)
private theorem pk1_30_30_14_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_14_0.cutWeight 0) i k = pk1_30_30_14_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_14_0.cutWeight 0) pk1_30_30_14_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_14_0_seedLimit_eq : pk1_30_30_14_0.seedLimit = 1410625958 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_14_0.cutWeight 0) pk1_30_30_14_0.history pk1_30_30_14_0_seedTab pk1_30_30_14_0_seedRun]; decide +kernel
private def pk1_30_30_14_0_pointTab (i : ℕ) : Mass := ML181.getD i (fun _ => 0)
private theorem pk1_30_30_14_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_14_0.cutWeight 2) i k = pk1_30_30_14_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_14_0.cutWeight 2) pk1_30_30_14_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_14_0_pointLimit_eq : pk1_30_30_14_0.pointLimit = 997238783472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_14_0.cutWeight 2) (fun _ => pk1_30_30_14_0.initialMass) pk1_30_30_14_0_pointTab pk1_30_30_14_0_pointRun]; decide +kernel
theorem pk1_30_30_14_0_valid : pk1_30_30_14_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_14_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_14_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_14_0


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

private def quote90 (z x y q t a b c d f n : Nat) (v w : List (Nat × Nat)) : Ticket :=
  ⟨z,x,y,q,t,a,b,c,d,f,n,v.map Prod.fst,v.map Prod.snd,w.map Prod.fst,w.map Prod.snd⟩
private def vx0:Vec:=![0,0,0,0]
private def vx1:Vec:=![5000000000000,1490000000000,0,0]
private def vx2:Vec:=![442130108072,67124425878,253948307,441017534]
private def vx3:Vec:=![404182467252,53261469574,2406452918,272057805]
private def vx4:Vec:=![247967995399,46540120715,176260917,450245449]
private def vx5:Vec:=![1415604036873,104247140559,16169001969,534984929]
private def vx6:Vec:=![356018980813,100238645344,168079012,587947141]
private def vx7:Vec:=![23136688578751,0,0,0]
private def vx8:Vec:=![253123918350,46203477226,253944537,441017534]
private def vx9:Vec:=![22909134300221,0,0,0]
private def vx10:Vec:=![480712447738,64517778514,694634682,393372705]
private def vx11:Vec:=![1415604036873,104247294281,16169001969,534984929]
private def vx12:Vec:=![1696653596542,113546458383,16169005062,534984794]
private def vx13:Vec:=![1415604036873,104247132984,16169001969,534984794]
private def vx14:Vec:=![1415604036874,104247153203,16169001968,534984794]
private def vx15:Vec:=![1415604036873,104247194237,16169001792,534984958]
private def vx16:Vec:=![1415604036872,104247194235,16169001833,534985228]
private def vx17:Vec:=![1696653552463,113546359154,16169004998,534984806]
private def vx18:Vec:=![1415604036874,104247266786,16169001969,534984929]
private def vx19:Vec:=![1415604036873,104247144755,16169001969,534985592]
private def vx20:Vec:=![1415604036872,104247250830,16169001792,534984958]
private def vx21:Vec:=![1415604036874,104247132984,16169001968,534985592]
private def vx22:Vec:=![1415603877291,104247135288,16169001762,534985813]
private def vx23:Vec:=![22461283544191,0,0,0]
private def vx24:Vec:=![1415604036873,104247346863,16169001762,534984794]
private def vx25:Vec:=![0,55019331418,0,0]
private def vx26:Vec:=![1073148418900,92916302429,16168998046,534984794]
private def vx27:Vec:=![733228679113,90665681885,10585024499,0]
private def vx28:Vec:=![0,0,7595773474,0]
private def vx29:Vec:=![0,0,0,1012809092]
private def vx30:Vec:=![598187407801,55423529064,11628541546,332517888]
private def vx31:Vec:=![0,11274271547,2695569068,235108990]
private def vx32:Vec:=![1415604036873,104247294280,16169001969,534984794]
private def vx33:Vec:=![271270049761,27482882366,3126718485,190130732]
private def vx34:Vec:=![0,0,0,815102664]
private def vx35:Vec:=![1415604036873,104247151213,16169001792,534984958]
private def vx36:Vec:=![1415604036873,104247144755,16169001969,534985951]
private def vx37:Vec:=![1415604036873,104247266786,16169001968,534984794]
private def rt0:Nat×Nat:=(170456489,1530393)
private def rt1:Nat×Nat:=(202924386,1261313)
private def rt2:Nat×Nat:=(146945252,1799051)
private def rt3:Nat×Nat:=(250671290,991514)
private def rt4:Nat×Nat:=(129133709,2067441)
private def rt5:Nat×Nat:=(90837000,3005528)
private def rt6:Nat×Nat:=(115173309,2335649)
private def rt7:Nat×Nat:=(103936890,2603729)
private def rt8:Nat×Nat:=(94698056,2871715)
private def rt9:Nat×Nat:=(50134267,5549324)
private def rt10:Nat×Nat:=(86967603,3139630)
private def rt11:Nat×Nat:=(327800896,720331)
private def rt12:Nat×Nat:=(109176096,2478732)
private def rt13:Nat×Nat:=(98645368,2757218)
private def rt14:Nat×Nat:=(121068532,2222390)
private def rt15:Nat×Nat:=(83110489,3297039)
private def rt16:Nat×Nat:=(80493919,3403821)
private def rt17:Nat×Nat:=(66755472,4136398)
private def rt18:Nat×Nat:=(74761624,3675307)
private def rt19:Nat×Nat:=(103257412,2623439)
private def rt20:Nat×Nat:=(76959582,3570981)
private def rt21:Nat×Nat:=(101423537,2676633)
private def rt22:Nat×Nat:=(74707765,3678249)
private def rt23:Nat×Nat:=(64830953,4262213)
private def rt24:Nat×Nat:=(80404011,3407490)
private def rt25:Nat×Nat:=(96525742,2818701)
private def rt26:Nat×Nat:=(75789804,3626504)
private def rt27:Nat×Nat:=(136583869,1955180)
private def rt28:Nat×Nat:=(92945342,2932459)
private def rt29:Nat×Nat:=(90896220,3003476)
private def rt30:Nat×Nat:=(102996889,2630995)
private def rt31:Nat×Nat:=(49697842,5601166)
private def rt32:Nat×Nat:=(79697742,3441014)
private def rt33:Nat×Nat:=(67906497,4064709)
private def rt34:Nat×Nat:=(133613694,1999935)
private def rt35:Nat×Nat:=(104586074,2588241)
private def rt36:Nat×Nat:=(91914032,2968201)
private def rt37:Nat×Nat:=(65768133,4197891)
private def rt38:Nat×Nat:=(59981979,4619198)
private def rt39:Nat×Nat:=(138067842,1932819)
private def rt40:Nat×Nat:=(107968153,2507551)
private def rt41:Nat×Nat:=(92856530,2935537)
private def rt42:Nat×Nat:=(92950799,2932270)
private def rt43:Nat×Nat:=(88522918,3085728)
private def rt44:Nat×Nat:=(89778972,3042196)
private def rt45:Nat×Nat:=(163323189,1611904)
private def rt46:Nat×Nat:=(65593669,4208757)
private def rt47:Nat×Nat:=(108498910,2494888)
private def rt48:Nat×Nat:=(70519449,3907026)
private def rt49:Nat×Nat:=(129152311,2067160)
private def rt50:Nat×Nat:=(77674026,3537070)
private def rt51:Nat×Nat:=(135479107,1971826)
private def rt52:Nat×Nat:=(143881801,1845212)
private def rt53:Nat×Nat:=(95548716,2847041)
private def rt54:Nat×Nat:=(96648960,2815126)
private def rt55:Nat×Nat:=(80134167,3420299)
private def rt56:Nat×Nat:=(68342922,4037528)
private def rt57:Nat×Nat:=(121714557,2209978)
private def rt58:Nat×Nat:=(136775965,1952285)
private def rt59:Nat×Nat:=(92607754,2944159)
private def rt60:Nat×Nat:=(93750640,2904550)
private def rt61:Nat×Nat:=(114663249,2347818)
private def rt62:Nat×Nat:=(84911832,3223526)
private def rt63:Nat×Nat:=(80009040,3426238)
private def rt64:Nat×Nat:=(77316344,3554047)
private def rt65:Nat×Nat:=(50105167,5552780)
private def rt66:Nat×Nat:=(80166875,3418746)
private def rt67:Nat×Nat:=(101422728,2676656)
private def rt68:Nat×Nat:=(132277904,2020063)
private def rt69:Nat×Nat:=(142337827,1868477)
private def rt70:Nat×Nat:=(92749576,2939244)
private def rt71:Nat×Nat:=(92815013,2936976)
private def rt72:Nat×Nat:=(116084384,2318146)
private def rt73:Nat×Nat:=(143124202,1856628)
private def rt74:Nat×Nat:=(60440129,4582954)
private def rt75:Nat×Nat:=(141136486,1886579)
private def rt76:Nat×Nat:=(70950341,3883489)
private def rt77:Nat×Nat:=(69234522,3981997)
private def rt78:Nat×Nat:=(138664422,1923829)
private def rt79:Nat×Nat:=(75040872,3662053)
private def rt80:Nat×Nat:=(156661224,1688029)
private def rt81:Nat×Nat:=(131725357,2028389)
private def rt82:Nat×Nat:=(163323151,1611904)
private def rt83:Nat×Nat:=(134187230,1991293)
private def rt84:Nat×Nat:=(52610033,5281656)
private def rt85:Nat×Nat:=(112971090,2388190)
private def rt86:Nat×Nat:=(78265570,3508992)
private def rt87:Nat×Nat:=(68051531,4055676)
private def rt88:Nat×Nat:=(101423539,2676633)
private def rt89:Nat×Nat:=(132260432,2020326)
private def rt90:Nat×Nat:=(62418011,4432191)
private def rt91:Nat×Nat:=(93882356,2899985)
private def rt92:Nat×Nat:=(81967587,3343681)
private def rt93:Nat×Nat:=(95422148,2850712)
private def rt94:Nat×Nat:=(82537756,3320412)
private def rt95:Nat×Nat:=(84760006,3229722)
private def rt96:Nat×Nat:=(96478215,2820079)
private def rt97:Nat×Nat:=(82928806,3304454)
private def rt98:Nat×Nat:=(75882104,3622123)
private def rt99:Nat×Nat:=(75906271,3620976)
private def rt100:Nat×Nat:=(99102850,2743948)
private def rt101:Nat×Nat:=(80674327,3396459)
private def rt102:Nat×Nat:=(81231121,3373736)
private def rt103:Nat×Nat:=(85379205,3204453)
private def rt104:Nat×Nat:=(78455768,3499964)
private def rt105:Nat×Nat:=(75661076,3632614)
private def rt106:Nat×Nat:=(134643798,1984413)
private def rt107:Nat×Nat:=(84568017,3237557)
private def rt108:Nat×Nat:=(86385343,3163392)
private def rt109:Nat×Nat:=(99517103,2731932)
private def rt110:Nat×Nat:=(84908368,3223668)
private def rt111:Nat×Nat:=(88783530,3076696)
private def rt112:Nat×Nat:=(85525940,3198465)
private def rt113:Nat×Nat:=(92462352,2949198)
private def rt114:Nat×Nat:=(167462783,1564601)
private def rt115:Nat×Nat:=(100846103,2693382)
private def rt116:Nat×Nat:=(132755461,2012867)
private def rt117:Nat×Nat:=(75050014,3661619)
private def rt118:Nat×Nat:=(71781496,3838089)
private def rt119:Nat×Nat:=(97044615,2803650)
private def rt120:Nat×Nat:=(87128795,3134044)
private def rt121:Nat×Nat:=(83318897,3288534)
private def rt122:Nat×Nat:=(91431343,2984930)
private def rt123:Nat×Nat:=(70835601,3889757)
private def rt124:Nat×Nat:=(66569663,4147970)
private def rt125:Nat×Nat:=(75255316,3651874)
private def rt126:Nat×Nat:=(77856149,3528425)
private def rt127:Nat×Nat:=(79264968,3461555)
private def rt128:Nat×Nat:=(74482875,3690533)
private def rt129:Nat×Nat:=(79359222,3457081)
private def rt130:Nat×Nat:=(69263860,3980170)
private def rt131:Nat×Nat:=(65995342,4183740)
private def rt132:Nat×Nat:=(74761687,3675304)
private def rt133:Nat×Nat:=(83562299,3278601)
private def rt134:Nat×Nat:=(91258461,2990922)
private def rt135:Nat×Nat:=(81342641,3369185)
private def rt136:Nat×Nat:=(77532743,3543776)
private def rt137:Nat×Nat:=(85645189,3193598)
private def rt138:Nat×Nat:=(69392415,3972163)
private def rt139:Nat×Nat:=(64988846,4251091)
private def rt140:Nat×Nat:=(129037452,2069290)
private def rt141:Nat×Nat:=(135400527,1973010)
private def rt142:Nat×Nat:=(137372545,1943296)
private def rt143:Nat×Nat:=(119905337,2244737)
private def rt144:Nat×Nat:=(108938046,2484411)
private def rt145:Nat×Nat:=(127263974,2103362)
private def rt146:Nat×Nat:=(93978039,2896669)
private def rt147:Nat×Nat:=(100540920,2702234)
private def rt148:Nat×Nat:=(117056486,2299469)
private def rt149:Nat×Nat:=(67042661,4118511)
private def rt150:Nat×Nat:=(61088545,4531659)
private def rt151:Nat×Nat:=(83936685,3263322)
private def rt152:Nat×Nat:=(89046043,3067598)
private def rt153:Nat×Nat:=(82105721,3338044)
private def rt154:Nat×Nat:=(96883805,2808314)
private def rt155:Nat×Nat:=(81142838,3377339)
private def rt156:Nat×Nat:=(101696759,2668708)
private def rt157:Nat×Nat:=(92848151,2935828)
private def rt158:Nat×Nat:=(89688526,3045331)
private def rt159:Nat×Nat:=(97708668,2784388)
private def rt160:Nat×Nat:=(98194543,2770295)
private def rt161:Nat×Nat:=(100011869,2717580)
private def rt162:Nat×Nat:=(113145126,2384038)
private def rt163:Nat×Nat:=(98534894,2760422)
private def rt164:Nat×Nat:=(102410056,2648017)
private def rt165:Nat×Nat:=(240532714,1048803)
private def rt166:Nat×Nat:=(99152466,2742509)
private def rt167:Nat×Nat:=(106088879,2552387)
private def rt168:Nat×Nat:=(91947022,2967058)
private def rt169:Nat×Nat:=(89181891,3062890)
private def rt170:Nat×Nat:=(94930507,2864973)
private def rt171:Nat×Nat:=(94952614,2864331)
private def rt172:Nat×Nat:=(99472240,2733233)
private def rt173:Nat×Nat:=(109566302,2469422)
private def rt174:Nat×Nat:=(95163094,2858226)
private def rt175:Nat×Nat:=(97369588,2794224)
private def rt176:Nat×Nat:=(88430340,3088936)
private def rt177:Nat×Nat:=(85120408,3215014)
private def rt178:Nat×Nat:=(92001646,2965165)
private def rt179:Nat×Nat:=(92028108,2964248)
private def rt180:Nat×Nat:=(97438215,2792233)
private def rt181:Nat×Nat:=(107228791,2525191)
private def rt182:Nat×Nat:=(92280058,2955516)
private def rt183:Nat×Nat:=(94998525,2863000)
private def rt184:Nat×Nat:=(91494583,2982738)
private def rt185:Nat×Nat:=(94921287,2865240)
private def rt186:Nat×Nat:=(99532934,2731473)
private def rt187:Nat×Nat:=(100099786,2715030)
private def rt188:Nat×Nat:=(140449490,1896931)
private def rt189:Nat×Nat:=(143934065,1844425)
private def rt190:Nat×Nat:=(135210784,1975870)
private def rt191:Nat×Nat:=(122245371,2199780)
private def rt192:Nat×Nat:=(90140497,3029667)
private def rt193:Nat×Nat:=(120025088,2242436)
private def rt194:Nat×Nat:=(133172227,2006587)
private def rt195:Nat×Nat:=(137765818,1937370)
private def rt196:Nat×Nat:=(74189433,3706562)
private def rt197:Nat×Nat:=(70879501,3887359)
private def rt198:Nat×Nat:=(77531922,3543815)
private def rt199:Nat×Nat:=(77889985,3526819)
private def rt200:Nat×Nat:=(77914231,3525668)
private def rt201:Nat×Nat:=(79191996,3465019)
private def rt202:Nat×Nat:=(83319809,3288497)
private def rt203:Nat×Nat:=(93162728,2924925)
private def rt204:Nat×Nat:=(78414779,3501910)
private def rt205:Nat×Nat:=(81463526,3364252)
private def rt206:Nat×Nat:=(77380824,3550986)
private def rt207:Nat×Nat:=(80802889,3391212)
private def rt208:Nat×Nat:=(70797515,3891837)
private def rt209:Nat×Nat:=(71354309,3861423)
private def rt210:Nat×Nat:=(54508736,5095690)
private def rt211:Nat×Nat:=(83783660,3269567)
private def rt212:Nat×Nat:=(77554639,3542736)
private def rt213:Nat×Nat:=(74789508,3673984)
private def rt214:Nat×Nat:=(80346969,3410198)
private def rt215:Nat×Nat:=(80640469,3397841)
private def rt216:Nat×Nat:=(80662576,3396938)
private def rt217:Nat×Nat:=(81733803,3353222)
private def rt218:Nat×Nat:=(85182202,3212492)
private def rt219:Nat×Nat:=(95276264,2854944)
private def rt220:Nat×Nat:=(84000063,3260736)
private def rt221:Nat×Nat:=(80216866,3416373)
private def rt222:Nat×Nat:=(83079550,3298302)
private def rt223:Nat×Nat:=(113075256,2385705)
private def rt224:Nat×Nat:=(96885000,2808280)
private def rt225:Nat×Nat:=(64858720,4260257)
private def rt226:Nat×Nat:=(80839924,3389701)
private def rt227:Nat×Nat:=(48669645,5723304)
private def rt228:Nat×Nat:=(79811646,3435607)
private def rt229:Nat×Nat:=(116447916,2311161)
private def rt230:Nat×Nat:=(120462860,2234026)
private def rt231:Nat×Nat:=(150242275,1761377)
private def rt232:Nat×Nat:=(79818137,3435299)
private def rt233:Nat×Nat:=(118057871,2280231)
private def rt234:Nat×Nat:=(103851265,2606213)
private def rt235:Nat×Nat:=(89290921,3059111)
private def rt236:Nat×Nat:=(85595598,3195622)
private def rt237:Nat×Nat:=(102689037,2639925)
private def rt238:Nat×Nat:=(108825648,2487093)
private def rt239:Nat×Nat:=(100473998,2704176)
private def rt240:Nat×Nat:=(96664100,2814687)
private def rt241:Nat×Nat:=(97099182,2802067)
private def rt242:Nat×Nat:=(141832325,1876094)
private def rt243:Nat×Nat:=(39886208,7013073)
private def rt244:Nat×Nat:=(54874740,5059842)
private def rt245:Nat×Nat:=(48983605,5686009)
private def rt246:Nat×Nat:=(60823822,4552601)
private def rt247:Nat×Nat:=(63778482,4336354)
private def rt248:Nat×Nat:=(66645607,4143240)
private def rt249:Nat×Nat:=(79539943,3448503)
private def rt250:Nat×Nat:=(60462778,4581162)
private def rt251:Nat×Nat:=(56118530,4945518)
private def rt252:Nat×Nat:=(143549505,1850219)
private def rt253:Nat×Nat:=(65663920,4204382)
private def rt254:Nat×Nat:=(74141571,3709176)
private def rt255:Nat×Nat:=(81381649,3367593)
private def rt256:Nat×Nat:=(71465829,3855332)
private def rt257:Nat×Nat:=(67655931,4080315)
private def rt258:Nat×Nat:=(75768377,3627521)
private def rt259:Nat×Nat:=(166480984,1575820)
private def rt260:Nat×Nat:=(177067590,1475603)
private def rt261:Nat×Nat:=(195836934,1320051)
private def rt262:Nat×Nat:=(137510875,1941211)
private def rt263:Nat×Nat:=(128454221,2080495)
private def rt264:Nat×Nat:=(135001519,1979023)
private def rt265:Nat×Nat:=(46960184,5936659)
private def rt266:Nat×Nat:=(58353357,4748239)
private def rt267:Nat×Nat:=(53875352,5157726)
private def rt268:Nat×Nat:=(62709666,4411646)
private def rt269:Nat×Nat:=(64955581,4253434)
private def rt270:Nat×Nat:=(63561640,4351629)
private def rt271:Nat×Nat:=(67134957,4112763)
private def rt272:Nat×Nat:=(123702024,2171795)
private def rt273:Nat×Nat:=(125370883,2139733)
private def rt274:Nat×Nat:=(91673246,2976546)
private def rt275:Nat×Nat:=(92685131,2941477)
private def rt276:Nat×Nat:=(93848662,2901153)
private def rt277:Nat×Nat:=(237649746,1065093)
private def rt278:Nat×Nat:=(162773790,1618182)
private def rt279:Nat×Nat:=(93183602,2924202)
private def rt280:Nat×Nat:=(107109256,2528042)
private def rt281:Nat×Nat:=(92880527,2934706)
private def rt282:Nat×Nat:=(92966901,2931712)
private def rt283:Nat×Nat:=(104699937,2585524)
private def rt284:Nat×Nat:=(125417734,2138832)
private def rt285:Nat×Nat:=(93080613,2927771)
private def rt286:Nat×Nat:=(86485254,3159315)
private def rt287:Nat×Nat:=(95245996,2855821)
private def rt288:Nat×Nat:=(107007885,2530461)
private def rt289:Nat×Nat:=(75051392,3661553)
private def rt290:Nat×Nat:=(139165457,1916279)
private def rt291:Nat×Nat:=(117492768,2291088)
private def rt292:Nat×Nat:=(106952758,2531776)
private def rt293:Nat×Nat:=(133296020,2004722)
private def rt294:Nat×Nat:=(73796052,3728049)
private def rt295:Nat×Nat:=(99706558,2726436)
private def rt296:Nat×Nat:=(71296346,3864590)
private def rt297:Nat×Nat:=(75765607,3627653)
private def rt298:Nat×Nat:=(98683968,2756098)
private def rt299:Nat×Nat:=(117600538,2289017)
private def rt300:Nat×Nat:=(93013145,2930109)
private def rt301:Nat×Nat:=(91512783,2982108)
private def rt302:Nat×Nat:=(107748826,2512784)
private def rt303:Nat×Nat:=(75386877,3645629)
private def rt304:Nat×Nat:=(163822828,1606194)
private def rt305:Nat×Nat:=(46443320,6003833)
private def rt306:Nat×Nat:=(59295830,4673478)
private def rt307:Nat×Nat:=(92904860,2933862)
private def rt308:Nat×Nat:=(96737015,2812572)
private def rt309:Nat×Nat:=(63184975,4378163)
private def rt310:Nat×Nat:=(63220776,4375641)
private def rt311:Nat×Nat:=(132780458,2012490)
private def rt312:Nat×Nat:=(137497796,1941408)
private def rt313:Nat×Nat:=(132365758,2018739)
private def rt314:Nat×Nat:=(137214085,1945683)
private def rt315:Nat×Nat:=(60146755,4606162)
private def rt316:Nat×Nat:=(98632557,2757589)
private def rt317:Nat×Nat:=(100438469,2705206)
private def rt318:Nat×Nat:=(133498835,2001666)
private def rt319:Nat×Nat:=(108628640,2491793)
private def rt320:Nat×Nat:=(143045622,1857812)
private def rt321:Nat×Nat:=(119555077,2251466)
private def rt322:Nat×Nat:=(178478255,1463912)
private def rt323:Nat×Nat:=(184802707,1411498)
private def rt324:Nat×Nat:=(145477637,1821166)
private def rt325:Nat×Nat:=(144623477,1834036)
private def rt326:Nat×Nat:=(66833940,4131511)
private def rt327:Nat×Nat:=(111832397,2415357)
private def rt328:Nat×Nat:=(137610407,1939711)
private def rt329:Nat×Nat:=(132496471,2016770)
private def rt330:Nat×Nat:=(137303511,1944336)
private def rt331:Nat×Nat:=(133695846,1998697)
private def rt332:Nat×Nat:=(138124044,1931972)
private def rt333:Nat×Nat:=(133748868,1997898)
private def rt334:Nat×Nat:=(138160318,1931425)
private def rt335:Nat×Nat:=(135736046,1967955)
private def rt336:Nat×Nat:=(139519815,1910940)
private def rt337:Nat×Nat:=(134464507,1987115)
private def rt338:Nat×Nat:=(138649912,1924048)
private def rt339:Nat×Nat:=(133975951,1994476)
private def rt340:Nat×Nat:=(138315674,1929084)
private def rt341:Nat×Nat:=(135016237,1978801)
private def rt342:Nat×Nat:=(139027369,1918360)
private def rt343:Nat×Nat:=(133988599,1994286)
private def rt344:Nat×Nat:=(138324327,1928954)
private def rt345:Nat×Nat:=(116928560,2301927)
private def rt346:Nat×Nat:=(42646703,6549990)
private def rt347:Nat×Nat:=(69934834,3938959)
private def rt348:Nat×Nat:=(119109333,2260030)
private def rt349:Nat×Nat:=(128530117,2079037)
private def rt350:Nat×Nat:=(119648614,2249669)
private def rt351:Nat×Nat:=(135004885,1978972)
private def rt352:Nat×Nat:=(138911453,1920107)
private def rt353:Nat×Nat:=(100844633,2693425)
private def rt354:Nat×Nat:=(153620533,1722774)
private def rt355:Nat×Nat:=(119813707,2246497)
private def rt356:Nat×Nat:=(141629557,1879150)
private def rt357:Nat×Nat:=(69940493,3938650)
private def rt358:Nat×Nat:=(98129909,2772169)
private def rt359:Nat×Nat:=(133964880,1994643)
private def rt360:Nat×Nat:=(88203298,3096805)
private def rt361:Nat×Nat:=(128010764,2089015)
private def rt362:Nat×Nat:=(145888856,1814969)
private def rt363:Nat×Nat:=(146903662,1799678)
private def rt364:Nat×Nat:=(174031475,1500765)
private def rt365:Nat×Nat:=(147599668,1791573)
private def rt366:Nat×Nat:=(134813614,1981854)
private def rt367:Nat×Nat:=(155968262,1695947)
private def rt368:Nat×Nat:=(123242814,2180617)
private def rt369:Nat×Nat:=(149027940,1775253)
private def rt370:Nat×Nat:=(147880611,1788363)
private def rt371:Nat×Nat:=(163806024,1606386)
private def rt372:Nat×Nat:=(142681042,1863305)
private def rt373:Nat×Nat:=(134033703,1993606)
private def rt374:Nat×Nat:=(121181161,2220226)
private def rt375:Nat×Nat:=(89355776,3056863)
private def rt376:Nat×Nat:=(194331602,1332526)
private def rt377:Nat×Nat:=(96131370,2830140)
private def rt378:Nat×Nat:=(122094569,2202677)
private def rt379:Nat×Nat:=(90240235,3026210)
private def rt380:Nat×Nat:=(86668039,3151856)
private def rt381:Nat×Nat:=(102080452,2657578)
private def rt382:Nat×Nat:=(102652319,2640990)
private def rt383:Nat×Nat:=(102685013,2640042)
private def rt384:Nat×Nat:=(103201284,2625067)
private def rt385:Nat×Nat:=(105826538,2558646)
private def rt386:Nat×Nat:=(107772075,2512229)
private def rt387:Nat×Nat:=(101168148,2684041)
private def rt388:Nat×Nat:=(107902238,2509123)
private def rt389:Nat×Nat:=(136268633,1959930)
private def rt390:Nat×Nat:=(98051232,2774451)
private def rt391:Nat×Nat:=(92097116,2961856)
private def rt392:Nat×Nat:=(109135176,2479708)
private def rt393:Nat×Nat:=(109888400,2461737)
private def rt394:Nat×Nat:=(114945257,2341090)
private def rt395:Nat×Nat:=(138117827,1932065)
private def rt396:Nat×Nat:=(120054615,2241869)
private def rt397:Nat×Nat:=(113114292,2384773)
private def rt398:Nat×Nat:=(127892377,2091289)
private def rt399:Nat×Nat:=(126512996,2117790)
private def rt400:Nat×Nat:=(167150669,1568168)
private def rt401:Nat×Nat:=(161196553,1636204)
private def rt402:Nat×Nat:=(180172866,1449868)
private def rt403:Nat×Nat:=(189154051,1375436)
private def rt404:Nat×Nat:=(182213729,1432954)
private def rt405:Nat×Nat:=(196991813,1310480)
private def rt406:Nat×Nat:=(160726045,1641581)
private def rt407:Nat×Nat:=(54178960,5127989)
private def rt408:Nat×Nat:=(114308359,2356285)
private def rt409:Nat×Nat:=(70897148,3886395)
private def rt410:Nat×Nat:=(92165863,2959474)
private def rt411:Nat×Nat:=(74780903,3674392)
private def rt412:Nat×Nat:=(69505383,3965127)
private def rt413:Nat×Nat:=(80738590,3393836)
private def rt414:Nat×Nat:=(128695495,2075860)
private def rt415:Nat×Nat:=(70540107,3905897)
private def rt416:Nat×Nat:=(86886984,3142920)
private def rt417:Nat×Nat:=(97542359,2789212)
private def rt418:Nat×Nat:=(97841168,2780545)
private def rt419:Nat×Nat:=(94506905,2878340)
private def rt420:Nat×Nat:=(159307787,1657787)
private def rt421:Nat×Nat:=(133810562,1996969)
private def rt422:Nat×Nat:=(138094376,1932419)
private def rt423:Nat×Nat:=(115813307,2323353)
private def rt424:Nat×Nat:=(133395862,2003217)
private def rt425:Nat×Nat:=(137810665,1936694)
private def rt426:Nat×Nat:=(114696194,2347032)
private def rt427:Nat×Nat:=(134186982,1991297)
private def rt428:Nat×Nat:=(138351898,1928538)
private def rt429:Nat×Nat:=(116827303,2303872)
private def rt430:Nat×Nat:=(97578701,2788158)
private def rt431:Nat×Nat:=(67036017,4118925)
private def rt432:Nat×Nat:=(97308494,2795996)
private def rt433:Nat×Nat:=(94208798,2888672)
private def rt434:Nat×Nat:=(73533394,3742396)
private def rt435:Nat×Nat:=(106693482,2537962)
private def rt436:Nat×Nat:=(105576369,2564614)
private def rt437:Nat×Nat:=(89272735,3059741)
private def rt438:Nat×Nat:=(89297009,3058900)
private def rt439:Nat×Nat:=(94848156,2867361)
private def rt440:Nat×Nat:=(108632613,2491698)
private def rt441:Nat×Nat:=(95485780,2848866)
private def rt442:Nat×Nat:=(137989262,1934003)
private def rt443:Nat×Nat:=(142222968,1870208)
private def rt444:Nat×Nat:=(217590283,1178442)
private def rt445:Nat×Nat:=(104906210,2580603)
private def rt446:Nat×Nat:=(102749155,2638181)
private def rt447:Nat×Nat:=(109248871,2476995)
private def rt448:Nat×Nat:=(109623889,2468048)
private def rt449:Nat×Nat:=(111026573,2434583)
private def rt450:Nat×Nat:=(121162192,2220590)
private def rt451:Nat×Nat:=(109886586,2461781)
private def rt452:Nat×Nat:=(112877590,2390421)
private def rt453:Nat×Nat:=(110363252,2450408)
private def rt454:Nat×Nat:=(115717053,2325203)
private def rt455:Nat×Nat:=(102315042,2650773)
private def rt456:Nat×Nat:=(100180803,2712680)
private def rt457:Nat×Nat:=(104617815,2587484)
private def rt458:Nat×Nat:=(104634878,2587077)
private def rt459:Nat×Nat:=(107235204,2525038)
private def rt460:Nat×Nat:=(115914307,2321413)
private def rt461:Nat×Nat:=(104797335,2583201)
private def rt462:Nat×Nat:=(106633746,2539387)
private def rt463:Nat×Nat:=(106453240,2543694)
private def rt464:Nat×Nat:=(104060771,2600774)
private def rt465:Nat×Nat:=(106500395,2542569)
private def rt466:Nat×Nat:=(202282967,1266629)
private def rt467:Nat×Nat:=(143294990,1854054)
private def rt468:Nat×Nat:=(133199236,2006180)
private def rt469:Nat×Nat:=(137784297,1937091)
private def rt470:Nat×Nat:=(133239492,2005574)
private def rt471:Nat×Nat:=(137811837,1936676)
private def rt472:Nat×Nat:=(133241794,2005539)
private def rt473:Nat×Nat:=(137813412,1936652)
private def rt474:Nat×Nat:=(105035113,2577528)
private def rt475:Nat×Nat:=(61944654,4465537)
private def rt476:Nat×Nat:=(66515445,4151347)
private def rt477:Nat×Nat:=(133609054,2000005)
private def rt478:Nat×Nat:=(138064667,1932866)
private def rt479:Nat×Nat:=(93366387,2917867)
private def rt480:Nat×Nat:=(142822178,1861179)
private def rt481:Nat×Nat:=(81764652,3351963)
private def rt482:Nat×Nat:=(198713126,1296214)
private def rt483:Nat×Nat:=(51413580,5411011)
private def rt484:Nat×Nat:=(61077616,4532523)
private def rt485:Nat×Nat:=(67266618,4104562)
private def rt486:Nat×Nat:=(75710405,3630273)
private def rt487:Nat×Nat:=(76118800,3610889)
private def rt488:Nat×Nat:=(56224555,4936159)
private def rt489:Nat×Nat:=(65635769,4206135)
private def rt490:Nat×Nat:=(154458385,1713200)
private def rt491:Nat×Nat:=(71806844,3836705)
private def rt492:Nat×Nat:=(72564038,3795345)
private def rt493:Nat×Nat:=(75216428,3653720)
private def rt494:Nat×Nat:=(73105199,3765785)
private def rt495:Nat×Nat:=(75201084,3654448)
private def rt496:Nat×Nat:=(75757878,3628020)
private def rt497:Nat×Nat:=(83973079,3261837)
private def rt498:Nat×Nat:=(180897987,1443858)
private def rt499:Nat×Nat:=(128035088,2088548)
private def rt500:Nat×Nat:=(134714776,1983344)
private def rt501:Nat×Nat:=(129643457,2059760)
private def rt502:Nat×Nat:=(135815116,1966763)
private def rt503:Nat×Nat:=(130003124,2054340)
private def rt504:Nat×Nat:=(136061177,1963056)
private def rt505:Nat×Nat:=(129514568,2061702)
private def rt506:Nat×Nat:=(135726939,1968092)
private def rt507:Nat×Nat:=(130554854,2046027)
private def rt508:Nat×Nat:=(136438634,1957368)
private def rt509:Nat×Nat:=(134202331,1991065)
private def rt510:Nat×Nat:=(116868651,2303078)
private def rt511:Nat×Nat:=(81084876,3379704)
private def rt512:Nat×Nat:=(83551129,3279057)
private def rt513:Nat×Nat:=(65082986,4244459)
private def rt514:Nat×Nat:=(73019305,3770477)
private def rt515:Nat×Nat:=(70224613,3923130)
private def rt516:Nat×Nat:=(77959059,3523540)
private def rt517:Nat×Nat:=(79127625,3468074)
private def rt518:Nat×Nat:=(80948880,3385254)
private def rt519:Nat×Nat:=(94080640,2893113)
private def rt520:Nat×Nat:=(79466601,3451985)
private def rt521:Nat×Nat:=(83347067,3287384)
private def rt522:Nat×Nat:=(80089477,3422420)
private def rt523:Nat×Nat:=(87025889,3137610)
private def rt524:Nat×Nat:=(78695419,3488589)
private def rt525:Nat×Nat:=(85393557,3203867)
private def rt526:Nat×Nat:=(85521127,3198661)
private def rt527:Nat×Nat:=(86190032,3171363)
private def rt528:Nat×Nat:=(89474381,3052753)
private def rt529:Nat×Nat:=(81371738,3367997)
private def rt530:Nat×Nat:=(80873056,3388349)
private def rt531:Nat×Nat:=(83018455,3300795)
private def rt532:Nat×Nat:=(60315086,4592846)
private def rt533:Nat×Nat:=(76514540,3592105)
private def rt534:Nat×Nat:=(77084709,3565042)
private def rt535:Nat×Nat:=(79306959,3459562)
private def rt536:Nat×Nat:=(77475759,3546480)
private def rt537:Nat×Nat:=(70408861,3913066)
private def rt538:Nat×Nat:=(70433028,3911746)
private def rt539:Nat×Nat:=(66005292,4183121)
private def rt540:Nat×Nat:=(66029459,4181615)
private def rt541:Nat×Nat:=(68184991,4047364)
private def rt542:Nat×Nat:=(152968702,1730222)
private def rt543:Nat×Nat:=(166954224,1570413)
private def rt544:Nat×Nat:=(146447337,1806554)
private def rt545:Nat×Nat:=(84387016,3244944)
private def rt546:Nat×Nat:=(80121078,3420920)
private def rt547:Nat×Nat:=(94196644,2889093)
private def rt548:Nat×Nat:=(99430328,2734449)
private def rt549:Nat×Nat:=(87864491,3108547)
private def rt550:Nat×Nat:=(91125584,2995527)
private def rt551:Nat×Nat:=(92658489,2942401)
private def rt552:Nat×Nat:=(87876397,3108134)
private def rt553:Nat×Nat:=(92192775,2958541)
private def rt554:Nat×Nat:=(111914472,2413399)
private def rt555:Nat×Nat:=(95885990,2837258)
private def rt556:Nat×Nat:=(196296513,1316242)
private def rt557:Nat×Nat:=(177362477,1473159)
private def rt558:Nat×Nat:=(95873020,2837634)
private def rt559:Nat×Nat:=(112678790,2395164)
private def rt560:Nat×Nat:=(55643818,4987424)
private def rt561:Nat×Nat:=(88606671,3082825)
private def rt562:Nat×Nat:=(241747318,1041940)
private def rt563:Nat×Nat:=(237007164,1068724)
private def rt564:Nat×Nat:=(75650858,3633099)
private def rt565:Nat×Nat:=(80350219,3410044)
private def rt566:Nat×Nat:=(114493222,2351875)
private def rt567:Nat×Nat:=(164416773,1599408)
private def rt568:Nat×Nat:=(65663914,4204382)
private def rt569:Nat×Nat:=(82315638,3329477)
private def rt570:Nat×Nat:=(72562745,3795416)
private def rt571:Nat×Nat:=(74474706,3690979)
private def rt572:Nat×Nat:=(70661450,3899269)
private def rt573:Nat×Nat:=(80192143,3417547)
private def rt574:Nat×Nat:=(69836752,3944488)
private def rt575:Nat×Nat:=(62237918,4444878)
private def rt576:Nat×Nat:=(87501037,3121143)
private def rt577:Nat×Nat:=(77585217,3541285)
private def rt578:Nat×Nat:=(73775319,3729182)
private def rt579:Nat×Nat:=(81887765,3346938)
private def rt580:Nat×Nat:=(63803673,4334579)
private def rt581:Nat×Nat:=(60522099,4576470)
private def rt582:Nat×Nat:=(70067489,3931713)
private def rt583:Nat×Nat:=(78089056,3517370)
private def rt584:Nat×Nat:=(85785218,3187883)
private def rt585:Nat×Nat:=(74463913,3691569)
private def rt586:Nat×Nat:=(75869398,3622726)
private def rt587:Nat×Nat:=(72059500,3822904)
private def rt588:Nat×Nat:=(80171946,3418505)
private def rt589:Nat×Nat:=(98866753,2750796)
private def rt590:Nat×Nat:=(74079527,3712565)
private def rt591:Nat×Nat:=(149011319,1775443)
private def rt592:Nat×Nat:=(97888696,2779166)
private def rt593:Nat×Nat:=(85907456,3182895)
private def rt594:Nat×Nat:=(90047764,3032881)
private def rt595:Nat×Nat:=(86234509,3169548)
private def rt596:Nat×Nat:=(95765201,2840761)
private def rt597:Nat×Nat:=(88720971,3078864)
private def rt598:Nat×Nat:=(79839917,3434265)
private def rt599:Nat×Nat:=(87459499,3122583)
private def rt600:Nat×Nat:=(79455335,3452519)
private def rt601:Nat×Nat:=(69610023,3958610)
private def rt602:Nat×Nat:=(66328449,4162994)
private def rt603:Nat×Nat:=(91591568,2979377)
private def rt604:Nat×Nat:=(81675748,3355591)
private def rt605:Nat×Nat:=(77865850,3527965)
private def rt606:Nat×Nat:=(85978296,3180004)
private def rt607:Nat×Nat:=(65362358,4224779)
private def rt608:Nat×Nat:=(61096420,4531036)
private def rt609:Nat×Nat:=(70225390,3923088)
private def rt610:Nat×Nat:=(74366674,3696880)
private def rt611:Nat×Nat:=(83247728,3291438)
private def rt612:Nat×Nat:=(69478936,3966774)
private def rt613:Nat×Nat:=(72382906,3805239)
private def rt614:Nat×Nat:=(73791725,3728285)
private def rt615:Nat×Nat:=(69009632,3996003)
private def rt616:Nat×Nat:=(73885979,3723137)
private def rt617:Nat×Nat:=(69643063,3956552)
private def rt618:Nat×Nat:=(60958789,4541924)
private def rt619:Nat×Nat:=(56692851,4894820)
private def rt620:Nat×Nat:=(65821821,4194548)
private def rt621:Nat×Nat:=(70961990,3882853)
private def rt622:Nat×Nat:=(79914290,3430735)
private def rt623:Nat×Nat:=(65378504,4223641)
private def rt624:Nat×Nat:=(69402724,3971521)
private def rt625:Nat×Nat:=(64616544,4277317)
private def rt626:Nat×Nat:=(69482410,3966558)
private def rt627:Nat×Nat:=(150363385,1759993)
private def rt628:Nat×Nat:=(145246515,1824648)
private def rt629:Nat×Nat:=(158234773,1670048)
private def rt630:Nat×Nat:=(159021625,1661057)
private def rt631:Nat×Nat:=(183233418,1424503)
private def rt632:Nat×Nat:=(159572809,1654759)
private def rt633:Nat×Nat:=(165848458,1583048)
private def rt634:Nat×Nat:=(160572938,1643330)
private def rt635:Nat×Nat:=(171806144,1519208)
private def rt636:Nat×Nat:=(135210727,1975870)
private def rt637:Nat×Nat:=(122245320,2199781)
private def rt638:Nat×Nat:=(90140459,3029668)
private def rt639:Nat×Nat:=(195395761,1323707)
private def rt640:Nat×Nat:=(144079673,1842230)
private def rt641:Nat×Nat:=(128319075,2083092)
private def rt642:Nat×Nat:=(134909061,1980416)
private def rt643:Nat×Nat:=(148904048,1776668)
private def rt644:Nat×Nat:=(122879252,2187602)
private def rt645:Nat×Nat:=(127904375,2091059)
private def rt646:Nat×Nat:=(134625350,1984691)
private def rt647:Nat×Nat:=(144426043,1837011)
private def rt648:Nat×Nat:=(115345268,2332345)
private def rt649:Nat×Nat:=(153260357,1726890)
private def rt650:Nat×Nat:=(135166583,1976536)
private def rt651:Nat×Nat:=(153771467,1721049)
private def rt652:Nat×Nat:=(161090798,1637413)
private def rt653:Nat×Nat:=(62498970,4426488)
private def rt654:Nat×Nat:=(157685648,1676323)
private def rt655:Nat×Nat:=(94543242,2877081)
private def rt656:Nat×Nat:=(161420837,1633642)
private def rt657:Nat×Nat:=(62016200,4460497)
private def rt658:Nat×Nat:=(91071374,2997406)
private def rt659:Nat×Nat:=(92750657,2939206)
private def rt660:Nat×Nat:=(92816383,2936929)
private def rt661:Nat×Nat:=(107248418,2524722)
private def rt662:Nat×Nat:=(91411298,2985625)
private def rt663:Nat×Nat:=(98759871,2753896)
private def rt664:Nat×Nat:=(218913230,1170966)
private def rt665:Nat×Nat:=(108244197,2500965)
private def rt666:Nat×Nat:=(119637369,2249885)
private def rt667:Nat×Nat:=(115159365,2335982)
private def rt668:Nat×Nat:=(109669546,2466959)
private def rt669:Nat×Nat:=(123993679,2166191)
private def rt670:Nat×Nat:=(124468988,2157060)
private def rt671:Nat×Nat:=(124504789,2156372)
private def rt672:Nat×Nat:=(126239593,2123043)
private def rt673:Nat×Nat:=(131824119,2026901)
private def rt674:Nat×Nat:=(145069786,1827311)
private def rt675:Nat×Nat:=(124845652,2149823)
private def rt676:Nat×Nat:=(128523465,2079165)
private def rt677:Nat×Nat:=(123782983,2170239)
private def rt678:Nat×Nat:=(128418970,2081172)
private def rt679:Nat×Nat:=(82272379,3331242)
private def rt680:Nat×Nat:=(94167109,2890116)
private def rt681:Nat×Nat:=(95124889,2859334)
private def rt682:Nat×Nat:=(90008020,3034258)
private def rt683:Nat×Nat:=(202454969,1265203)
private def rt684:Nat×Nat:=(102348576,2649801)
private def rt685:Nat×Nat:=(102931463,2632893)
private def rt686:Nat×Nat:=(106726207,2537181)
private def rt687:Nat×Nat:=(127994923,2089319)
private def rt688:Nat×Nat:=(96494637,2819603)
private def rt689:Nat×Nat:=(110609962,2444522)
private def rt690:Nat×Nat:=(105334442,2570386)
private def rt691:Nat×Nat:=(116567649,2308861)
private def rt692:Nat×Nat:=(132915604,2010454)
private def rt693:Nat×Nat:=(137590254,1940015)
private def rt694:Nat×Nat:=(96458787,2820643)
private def rt695:Nat×Nat:=(115561720,2328187)
private def rt696:Nat×Nat:=(141639737,1878996)
private def rt697:Nat×Nat:=(142646614,1863824)
private def rt698:Nat×Nat:=(107317082,2523084)
private def rt699:Nat×Nat:=(185654800,1404436)
private def rt700:Nat×Nat:=(76136340,3610056)
private def rt701:Nat×Nat:=(52766464,5266335)
private def rt702:Nat×Nat:=(115653350,2326427)
private def rt703:Nat×Nat:=(204402989,1252958)
private def rt704:Nat×Nat:=(141220604,1885312)
private def rt705:Nat×Nat:=(142359871,1868145)
private def rt706:Nat×Nat:=(78966637,3475716)
private def rt707:Nat×Nat:=(79981443,3427548)
private def rt708:Nat×Nat:=(117193001,2296847)
private def rt709:Nat×Nat:=(142828973,1861076)
private def rt710:Nat×Nat:=(143460211,1851565)
private def rt711:Nat×Nat:=(164928327,1593562)
private def rt712:Nat×Nat:=(80677449,3396331)
private def rt713:Nat×Nat:=(143188640,1855657)
private def rt714:Nat×Nat:=(143706272,1847857)
private def rt715:Nat×Nat:=(142700084,1863019)
private def rt716:Nat×Nat:=(143372034,1852893)
private def rt717:Nat×Nat:=(143740370,1847343)
private def rt718:Nat×Nat:=(144083729,1842169)
private def rt719:Nat×Nat:=(176924507,1476789)
private def rt720:Nat×Nat:=(69437992,3969324)
private def rt721:Nat×Nat:=(36577389,7658193)
private def rt722:Nat×Nat:=(162409308,1622346)
private def rt723:Nat×Nat:=(214942524,1193403)
private def rt724:Nat×Nat:=(179428568,1456036)
private def rt725:Nat×Nat:=(192409208,1348458)
private def rt726:Nat×Nat:=(153193047,1727659)
private def rt727:Nat×Nat:=(180617963,1446179)
private def rt728:Nat×Nat:=(45842640,6081900)
private def rt729:Nat×Nat:=(75175740,3655651)
private def rt730:Nat×Nat:=(61395689,4507361)
private def rt731:Nat×Nat:=(61428382,4504775)
private def rt732:Nat×Nat:=(103375878,2620002)
private def rt733:Nat×Nat:=(105996573,2554589)
private def rt734:Nat×Nat:=(124287319,2160550)
private def rt735:Nat×Nat:=(133278136,2004991)
private def rt736:Nat×Nat:=(137838275,1936278)
private def rt737:Nat×Nat:=(133462938,2002207)
private def rt738:Nat×Nat:=(137964704,1934373)
private def rt739:Nat×Nat:=(64569908,4280602)
private def rt740:Nat×Nat:=(133599892,2000143)
private def rt741:Nat×Nat:=(138058399,1932961)
private def rt742:Nat×Nat:=(133135016,2007148)
private def rt743:Nat×Nat:=(137740361,1937753)
private def rt744:Nat×Nat:=(59911517,4624772)
private def rt745:Nat×Nat:=(202490438,1264909)
private def rt746:Nat×Nat:=(215968878,1187604)
private def rt747:Nat×Nat:=(132045017,2023572)
private def rt748:Nat×Nat:=(126153883,2124689)
private def rt749:Nat×Nat:=(137994100,1933930)
private def rt750:Nat×Nat:=(138631393,1924327)
private def rt751:Nat×Nat:=(141896360,1875129)
private def rt752:Nat×Nat:=(138674547,1923677)
private def rt753:Nat×Nat:=(165814370,1583438)
private def rt754:Nat×Nat:=(144991709,1828488)
private def rt755:Nat×Nat:=(99042336,2745703)
private def rt756:Nat×Nat:=(137725170,1937982)
private def rt757:Nat×Nat:=(143815885,1846205)
private def rt758:Nat×Nat:=(123120095,2182975)
private def rt759:Nat×Nat:=(139741300,1907602)
private def rt760:Nat×Nat:=(113568721,2373932)
private def rt761:Nat×Nat:=(192975196,1343768)
private def rt762:Nat×Nat:=(78126605,3515588)
private def rt763:Nat×Nat:=(165593583,1585960)
private def rt764:Nat×Nat:=(116269365,2314592)
private def rt765:Nat×Nat:=(78879829,3479836)
private def rt766:Nat×Nat:=(116388755,2312298)
private def rt767:Nat×Nat:=(134104840,1992534)
private def rt768:Nat×Nat:=(138403851,1927755)
private def rt769:Nat×Nat:=(120863303,2226333)
private def rt770:Nat×Nat:=(110873921,2438225)
private def rt771:Nat×Nat:=(118000167,2281339)
private def rt772:Nat×Nat:=(171631196,1520657)
private def rt773:Nat×Nat:=(116900080,2302474)
private def rt774:Nat×Nat:=(119242503,2257471)
private def rt775:Nat×Nat:=(68925717,4001230)
private def rt776:Nat×Nat:=(79525021,3449212)
private def rt777:Nat×Nat:=(93985876,2896397)
private def rt778:Nat×Nat:=(94685295,2872158)
private def rt779:Nat×Nat:=(101518031,2673892)
private def rt780:Nat×Nat:=(90999913,2999882)
private def rt781:Nat×Nat:=(174978671,1492915)
private def rt782:Nat×Nat:=(131627010,2029871)
private def rt783:Nat×Nat:=(64504618,4285202)
private def rt784:Nat×Nat:=(122169619,2201235)
private def rt785:Nat×Nat:=(119502205,2252482)
private def rt786:Nat×Nat:=(177167206,1474777)
private def rt787:Nat×Nat:=(97915552,2778387)
private def rt788:Nat×Nat:=(155580553,1700377)
private def rt789:Nat×Nat:=(89621439,3047656)
private def rt790:Nat×Nat:=(147286440,1795152)
private def rt791:Nat×Nat:=(104088156,2600120)
private def rt792:Nat×Nat:=(164947162,1593347)
private def rt793:Nat×Nat:=(75550099,3637882)
private def rt794:Nat×Nat:=(92215645,2957748)
private def rt795:Nat×Nat:=(94260518,2886879)
private def rt796:Nat×Nat:=(95721971,2842015)
private def rt797:Nat×Nat:=(53321300,5211992)
private def rt798:Nat×Nat:=(88329557,3092429)
private def rt799:Nat×Nat:=(66412338,4157769)
private def rt800:Nat×Nat:=(85454603,3201376)
private def rt801:Nat×Nat:=(93812282,2902414)
private def rt802:Nat×Nat:=(95041826,2861744)
private def rt803:Nat×Nat:=(99823272,2723051)
private def rt804:Nat×Nat:=(91529158,2981540)
private def rt805:Nat×Nat:=(109189880,2478403)
private def rt806:Nat×Nat:=(133526575,2001248)
private def rt807:Nat×Nat:=(137900091,1935346)
private def rt808:Nat×Nat:=(93625475,2908888)
private def rt809:Nat×Nat:=(80064858,3423588)
private def rt810:Nat×Nat:=(135134944,1977012)
private def rt811:Nat×Nat:=(139000431,1918766)
private def rt812:Nat×Nat:=(119380912,2254812)
private def rt813:Nat×Nat:=(111914010,2413410)
private def rt814:Nat×Nat:=(212022018,1209906)
private def rt815:Nat×Nat:=(80789979,3391739)
private def rt816:Nat×Nat:=(135494611,1971593)
private def rt817:Nat×Nat:=(139246492,1915058)
private def rt818:Nat×Nat:=(135006055,1978954)
private def rt819:Nat×Nat:=(138912254,1920095)
private def rt820:Nat×Nat:=(136046341,1963279)
private def rt821:Nat×Nat:=(139623949,1909371)
private def rt822:Nat×Nat:=(165230806,1590106)
private def rt823:Nat×Nat:=(165580346,1586112)
private def rt824:Nat×Nat:=(159339672,1657423)
private def rt825:Nat×Nat:=(138362398,1928380)
private def rt826:Nat×Nat:=(171805192,1519215)
private def rt827:Nat×Nat:=(171852291,1518825)
private def rt828:Nat×Nat:=(71125325,3873931)
private def rt829:Nat×Nat:=(178962836,1459896)
private def rt830:Nat×Nat:=(170902703,1526695)
private def rt831:Nat×Nat:=(177001674,1476149)
private def rt832:Nat×Nat:=(91758419,2973595)
private def rt833:Nat×Nat:=(95536015,2847409)
private def rt834:Nat×Nat:=(96631812,2815624)
private def rt835:Nat×Nat:=(50382776,5522456)
private def rt836:Nat×Nat:=(73289230,3755733)
private def rt837:Nat×Nat:=(79511042,3449875)
private def rt838:Nat×Nat:=(94890995,2866119)
private def rt839:Nat×Nat:=(96398197,2822400)
private def rt840:Nat×Nat:=(103798622,2607740)
private def rt841:Nat×Nat:=(97783875,2782207)
private def rt842:Nat×Nat:=(107821584,2511048)
private def rt843:Nat×Nat:=(107930025,2508460)
private def rt844:Nat×Nat:=(107936224,2508313)
private def rt845:Nat×Nat:=(133407226,2003046)
private def rt846:Nat×Nat:=(108381865,2497680)
private def rt847:Nat×Nat:=(106145255,2551042)
private def rt848:Nat×Nat:=(108925547,2484709)
private def rt849:Nat×Nat:=(125646942,2134429)
private def rt850:Nat×Nat:=(100555741,2701804)
private def rt851:Nat×Nat:=(95289485,2854560)
private def rt852:Nat×Nat:=(112950530,2388681)
private def rt853:Nat×Nat:=(91076147,2997240)
private def rt854:Nat×Nat:=(93004297,2930416)
private def rt855:Nat×Nat:=(82535905,3320488)
private def rt856:Nat×Nat:=(107263263,2524368)
private def rt857:Nat×Nat:=(132091597,2022870)
private def rt858:Nat×Nat:=(98651406,2757043)
private def rt859:Nat×Nat:=(102959645,2632076)
private def rt860:Nat×Nat:=(89749653,3043213)
private def rt861:Nat×Nat:=(115889100,2321897)
private def rt862:Nat×Nat:=(128093803,2087420)
private def rt863:Nat×Nat:=(119242450,2257472)
private def rt864:Nat×Nat:=(143934004,1844425)
private def rt865:Nat×Nat:=(221103075,1158592)
private def rt866:Nat×Nat:=(204135746,1254468)
private def rt867:Nat×Nat:=(153735666,1721458)
private def rt868:Nat×Nat:=(155506271,1701226)
private def rt869:Nat×Nat:=(177437675,1472536)
private def rt870:Nat×Nat:=(154112330,1717154)
private def rt871:Nat×Nat:=(238743756,1058912)
private def rt872:Nat×Nat:=(166644505,1573952)
private def rt873:Nat×Nat:=(165259632,1589776)
private def rt874:Nat×Nat:=(237102148,1068188)
private def rt875:Nat×Nat:=(107894005,2509320)
private def rt876:Nat×Nat:=(153184219,1727760)
private def rt877:Nat×Nat:=(135003124,1978999)
private def rt878:Nat×Nat:=(227649604,1121600)
private def rt879:Nat×Nat:=(141564588,1880129)
private def rt880:Nat×Nat:=(142657697,1863657)
private def rt881:Nat×Nat:=(166793592,1572248)
private def rt882:Nat×Nat:=(221360877,1157136)
private def rt883:Nat×Nat:=(173455389,1505539)
private def rt884:Nat×Nat:=(152119376,1739927)
private def rt885:Nat×Nat:=(188663738,1379499)
private def rt886:Nat×Nat:=(204316436,1253447)
private def rt887:Nat×Nat:=(168374576,1554183)
private def rt888:Nat×Nat:=(215708355,1189076)
private def rt889:Nat×Nat:=(118654828,2268762)
private def rt890:Nat×Nat:=(139565441,1910252)
private def rt891:Nat×Nat:=(166736468,1572901)
private def rt892:Nat×Nat:=(45047463,6194285)
private def rt893:Nat×Nat:=(197261079,1308248)
private def rt894:Nat×Nat:=(73871756,3723914)
private def rt895:Nat×Nat:=(142949849,1859255)
private def rt896:Nat×Nat:=(57201807,4849892)
private def rt897:Nat×Nat:=(45332027,6153979)
private def rt898:Nat×Nat:=(152588351,1734569)
private def rt899:Nat×Nat:=(74338403,3698425)
private def rt900:Nat×Nat:=(81636706,3357184)
private def rt901:Nat×Nat:=(67725881,4075958)
private def rt902:Nat×Nat:=(114861553,2343087)
private def rt903:Nat×Nat:=(119686391,2248943)
private def rt904:Nat×Nat:=(118488647,2271955)
private def rt905:Nat×Nat:=(178501788,1463717)
private def rt906:Nat×Nat:=(202986875,1260960)
private def rt907:Nat×Nat:=(74597035,3684297)
private def rt908:Nat×Nat:=(67170993,4110518)
private def rt909:Nat×Nat:=(167852637,1560147)
private def rt910:Nat×Nat:=(83721942,3272086)
private def rt911:Nat×Nat:=(119030562,2261543)
private def rt912:Nat×Nat:=(151943537,1741937)
private def rt913:Nat×Nat:=(122421975,2196387)
private def rt914:Nat×Nat:=(113962548,2364536)
private def rt915:Nat×Nat:=(108330319,2498910)
private def rt916:Nat×Nat:=(60483683,4579509)
private def rt917:Nat×Nat:=(139456677,1911891)
private def rt918:Nat×Nat:=(141887851,1875258)
private def rt919:Nat×Nat:=(128282171,2083801)
private def rt920:Nat×Nat:=(94591874,2875395)
private def rt921:Nat×Nat:=(175975496,1484654)
private def rt922:Nat×Nat:=(98298006,2767293)
private def rt923:Nat×Nat:=(81548122,3360799)
private def rt924:Nat×Nat:=(196480095,1314721)
private def rt925:Nat×Nat:=(121356921,2216849)
private def rt926:Nat×Nat:=(224698128,1138278)
private def rt927:Nat×Nat:=(190839507,1361467)
private def rt928:Nat×Nat:=(140720011,1892855)
private def rt929:Nat×Nat:=(122355375,2197667)
private def rt930:Nat×Nat:=(205286129,1247968)
private def rt931:Nat×Nat:=(127980357,2089599)
private def rt932:Nat×Nat:=(134677332,1983908)
private def rt933:Nat×Nat:=(67167218,4110753)
private def rt934:Nat×Nat:=(171794758,1519302)
private def rt935:Nat×Nat:=(67954071,4061746)
private def rt936:Nat×Nat:=(129528598,2061490)
private def rt937:Nat×Nat:=(135736537,1967947)
private def rt938:Nat×Nat:=(131498254,2031811)
private def rt939:Nat×Nat:=(137084046,1947643)
private def rt940:Nat×Nat:=(68505254,4027417)
private def rt941:Nat×Nat:=(129888265,2056071)
private def rt942:Nat×Nat:=(135982598,1964240)
private def rt943:Nat×Nat:=(129399709,2063433)
private def rt944:Nat×Nat:=(135648360,1969276)
private def rt945:Nat×Nat:=(130439995,2047757)
private def rt946:Nat×Nat:=(136360055,1958552)
private def rt947:Nat×Nat:=(178478180,1463913)
private def rt948:Nat×Nat:=(230062749,1107965)
private def rt949:Nat×Nat:=(216119549,1186752)
private def rt950:Nat×Nat:=(90715082,3009754)
private def rt951:Nat×Nat:=(94456913,2880073)
private def rt952:Nat×Nat:=(114159318,2359841)
private def rt953:Nat×Nat:=(128722504,2075341)
private def rt954:Nat×Nat:=(135185061,1976257)
private def rt955:Nat×Nat:=(128766522,2074495)
private def rt956:Nat×Nat:=(135215175,1975803)
private def rt957:Nat×Nat:=(128769837,2074432)
private def rt958:Nat×Nat:=(135217443,1975769)
private def rt959:Nat×Nat:=(128930494,2071345)
private def rt960:Nat×Nat:=(129447667,2062710)
private def rt961:Nat×Nat:=(135681169,1968782)
private def rt962:Nat×Nat:=(128801404,2073825)
private def rt963:Nat×Nat:=(135239039,1975444)
private def rt964:Nat×Nat:=(170265251,1532578)
private def rt965:Nat×Nat:=(67414751,4095336)
private def rt966:Nat×Nat:=(67898659,4065197)
private def rt967:Nat×Nat:=(128702992,2075716)
private def rt968:Nat×Nat:=(135171712,1976458)
private def rt969:Nat×Nat:=(129132322,2067467)
private def rt970:Nat×Nat:=(135465431,1972032)
private def rt971:Nat×Nat:=(163315780,1611988)
private def rt972:Nat×Nat:=(243300991,1033160)
private def rt973:Nat×Nat:=(161740468,1629989)
private def rt974:Nat×Nat:=(164745681,1595649)
private def rt975:Nat×Nat:=(134213991,1990890)
private def rt976:Nat×Nat:=(138370376,1928260)
private def rt977:Nat×Nat:=(116900062,2302475)
private def rt978:Nat×Nat:=(134258009,1990226)
private def rt979:Nat×Nat:=(138400490,1927806)
private def rt980:Nat×Nat:=(117018635,2300197)
private def rt981:Nat×Nat:=(167123718,1568476)
private def rt982:Nat×Nat:=(134261324,1990176)
private def rt983:Nat×Nat:=(138402758,1927772)
private def rt984:Nat×Nat:=(117027567,2300025)
private def rt985:Nat×Nat:=(134421981,1987755)
private def rt986:Nat×Nat:=(138512669,1926116)
private def rt987:Nat×Nat:=(134939154,1979963)
private def rt988:Nat×Nat:=(138866484,1920784)
private def rt989:Nat×Nat:=(118853496,2264945)
private def rt990:Nat×Nat:=(134292891,1989701)
private def rt991:Nat×Nat:=(138424354,1927447)
private def rt992:Nat×Nat:=(185186385,1408318)
private def rt993:Nat×Nat:=(134623809,1984714)
private def rt994:Nat×Nat:=(138650746,1924035)
private def rt995:Nat×Nat:=(118004024,2281265)
private def rt996:Nat×Nat:=(150455330,1758942)
private def rt997:Nat×Nat:=(148880017,1776943)
private def rt998:Nat×Nat:=(133156878,2006818)
private def rt999:Nat×Nat:=(137755318,1937528)
private def rt1000:Nat×Nat:=(107707478,2513770)
private def rt1001:Nat×Nat:=(107285024,2523849)
private def rt1002:Nat×Nat:=(73359054,3751919)
private def rt1003:Nat×Nat:=(91434742,2984812)
private def rt1004:Nat×Nat:=(83785774,3269481)
private def rt1005:Nat×Nat:=(67239452,4106254)
private def rt1006:Nat×Nat:=(164228002,1601565)
private def rt1007:Nat×Nat:=(189883539,1369390)
private def rt1008:Nat×Nat:=(98376052,2765030)
private def rt1009:Nat×Nat:=(179669500,1454040)
private def rt1010:Nat×Nat:=(66519517,4151094)
private def rt1011:Nat×Nat:=(67102404,4114790)
private def rt1012:Nat×Nat:=(159162478,1659447)
private def rt1013:Nat×Nat:=(107057538,2529276)
private def rt1014:Nat×Nat:=(118241810,2276697)
private def rt1015:Nat×Nat:=(201692072,1271526)
private def rt1016:Nat×Nat:=(143589300,1849620)
private def rt1017:Nat×Nat:=(143331600,1853503)
private def rt1018:Nat×Nat:=(139838535,1906137)
private def rt1019:Nat×Nat:=(129206006,2066351)
private def rt1020:Nat×Nat:=(252958112,983473)
private def rt1021:Nat×Nat:=(145020821,1828049)
private def rt1022:Nat×Nat:=(144310953,1838745)
private def rt1023:Nat×Nat:=(141087569,1887316)
private def rt1024:Nat×Nat:=(117389674,2293068)
private def rt1025:Nat×Nat:=(218315520,1174344)
private def rt1026:Nat×Nat:=(170646875,1528815)
private def rt1027:Nat×Nat:=(150858904,1754331)
private def rt1028:Nat×Nat:=(121011253,2223490)
private def rt1029:Nat×Nat:=(144460179,1836497)
private def rt1030:Nat×Nat:=(144576175,1834749)
private def rt1031:Nat×Nat:=(124684256,2152924)
private def rt1032:Nat×Nat:=(121821120,2207931)
private def rt1033:Nat×Nat:=(226123888,1130222)
private def rt1034:Nat×Nat:=(120721033,2229066)
private def rt1035:Nat×Nat:=(123063456,2184063)
private def rt1036:Nat×Nat:=(115090327,2337629)
private def rt1037:Nat×Nat:=(102029508,2659056)
private def rt1038:Nat×Nat:=(211814316,1211080)
private def rt1039:Nat×Nat:=(114206968,2358704)
private def rt1040:Nat×Nat:=(181786247,1436497)
private def rt1041:Nat×Nat:=(228809788,1115045)
private def rt1042:Nat×Nat:=(141504591,1881033)
private def rt1043:Nat×Nat:=(142554156,1865217)
private def rt1044:Nat×Nat:=(141089891,1887281)
private def rt1045:Nat×Nat:=(142270445,1869492)
private def rt1046:Nat×Nat:=(62031715,4459404)
private def rt1047:Nat×Nat:=(141923369,1874722)
private def rt1048:Nat×Nat:=(142840657,1860900)
private def rt1049:Nat×Nat:=(61461115,4502185)
private def rt1050:Nat×Nat:=(61504269,4498771)
private def rt1051:Nat×Nat:=(142131359,1871588)
private def rt1052:Nat×Nat:=(142982950,1858756)
private def rt1053:Nat×Nat:=(143336765,1853425)
private def rt1054:Nat×Nat:=(71125311,3873932)
private def rt1055:Nat×Nat:=(148295589,1783621)
private def rt1056:Nat×Nat:=(88644092,3081528)
private def rt1057:Nat×Nat:=(62395163,4433801)
private def rt1058:Nat×Nat:=(67821432,4070007)
private def rt1059:Nat×Nat:=(199064584,1293301)
private def rt1060:Nat×Nat:=(98303469,2767135)
private def rt1061:Nat×Nat:=(60554892,4573875)
private def rt1062:Nat×Nat:=(142333187,1868547)
private def rt1063:Nat×Nat:=(143121027,1856676)
private def rt1064:Nat×Nat:=(117190300,2296899)
private def rt1065:Nat×Nat:=(79865350,3433058)
private def rt1066:Nat×Nat:=(168231824,1555814)
private def rt1067:Nat×Nat:=(145243508,1824693)
private def rt1068:Nat×Nat:=(71725160,3841167)
private def rt1069:Nat×Nat:=(127070966,2107070)
private def rt1070:Nat×Nat:=(58004129,4779067)
private def rt1071:Nat×Nat:=(30554447,9195399)
private def rt1072:Nat×Nat:=(102846772,2635350)
private def rt1073:Nat×Nat:=(132823107,2011848)
private def rt1074:Nat×Nat:=(137526974,1940969)
private def rt1075:Nat×Nat:=(73962008,3718984)
private def rt1076:Nat×Nat:=(126508557,2117875)
private def rt1077:Nat×Nat:=(119467977,2253140)
private def rt1078:Nat×Nat:=(96354603,2823665)
private def rt1079:Nat×Nat:=(145320260,1823537)
private def rt1080:Nat×Nat:=(151199822,1750435)
private def rt1081:Nat×Nat:=(97543729,2789172)
private def rt1082:Nat×Nat:=(146463145,1806316)
private def rt1083:Nat×Nat:=(134025183,1993735)
private def rt1084:Nat×Nat:=(138349355,1928577)
private def rt1085:Nat×Nat:=(103740619,2609422)
private def rt1086:Nat×Nat:=(158585838,1666036)
private def rt1087:Nat×Nat:=(161888601,1628296)
private def rt1088:Nat×Nat:=(151357873,1748629)
private def rt1089:Nat×Nat:=(82135507,3336828)
private def rt1090:Nat×Nat:=(73556295,3741145)
private def rt1091:Nat×Nat:=(80149170,3419586)
private def rt1092:Nat×Nat:=(121409924,2215831)
private def rt1093:Nat×Nat:=(194919124,1327657)
private def rt1094:Nat×Nat:=(133945708,1994932)
private def rt1095:Nat×Nat:=(138186834,1931026)
private def rt1096:Nat×Nat:=(249566757,997755)
private def rt1097:Nat×Nat:=(243430225,1032430)
private def rt1098:Nat×Nat:=(235621857,1076552)
private def rt1099:Nat×Nat:=(78393780,3502906)
private def rt1100:Nat×Nat:=(131612888,2030084)
private def rt1101:Nat×Nat:=(137162472,1946461)
private def rt1102:Nat×Nat:=(194919145,1327657)
private def rt1103:Nat×Nat:=(76991132,3569483)
private def rt1104:Nat×Nat:=(164803988,1594983)
private def rt1105:Nat×Nat:=(134229340,1990658)
private def rt1106:Nat×Nat:=(138380877,1928102)
private def rt1107:Nat×Nat:=(171179889,1524398)
private def rt1108:Nat×Nat:=(116941409,2301680)
private def rt1109:Nat×Nat:=(61449125,4503134)
private def rt1110:Nat×Nat:=(61496224,4499408)
private def rt1111:Nat×Nat:=(134437330,1987524)
private def rt1112:Nat×Nat:=(138523170,1925958)
private def rt1113:Nat×Nat:=(116989870,2300749)
private def rt1114:Nat×Nat:=(138876985,1920626)
private def rt1115:Nat×Nat:=(181481392,1439023)
private def rt1116:Nat×Nat:=(92630808,2943360)
private def rt1117:Nat×Nat:=(68606769,4021095)
private def rt1118:Nat×Nat:=(60546636,4574528)
private def rt1119:Nat×Nat:=(134639158,1984483)
private def rt1120:Nat×Nat:=(138661247,1923877)
private def rt1121:Nat×Nat:=(118045372,2280471)
private def rt1122:Nat×Nat:=(92390463,2951690)
private def rt1123:Nat×Nat:=(173743126,1503155)
private def rt1124:Nat×Nat:=(93079520,2927809)
private def rt1125:Nat×Nat:=(117572273,2289560)
private def rt1126:Nat×Nat:=(134785083,1982284)
private def rt1127:Nat×Nat:=(138761079,1922373)
private def rt1128:Nat×Nat:=(134856519,1981208)
private def rt1129:Nat×Nat:=(138809951,1921636)
private def rt1130:Nat×Nat:=(136766150,1952433)
private def rt1131:Nat×Nat:=(140116395,1901950)
private def rt1132:Nat×Nat:=(134905513,1980469)
private def rt1133:Nat×Nat:=(138843470,1921131)
private def rt1134:Nat×Nat:=(137926590,1934947)
private def rt1135:Nat×Nat:=(134855493,1981223)
private def rt1136:Nat×Nat:=(138917399,1920017)
private def rt1137:Nat×Nat:=(112283188,2404602)
private def rt1138:Nat×Nat:=(108034123,2505977)
private def rt1139:Nat×Nat:=(108531940,2494100)
private def rt1140:Nat×Nat:=(108900864,2485298)
private def rt1141:Nat×Nat:=(107648587,2515175)
private def rt1142:Nat×Nat:=(191653009,1354725)
private def rt1143:Nat×Nat:=(198204446,1300430)
private def rt1144:Nat×Nat:=(131274663,2035180)
private def rt1145:Nat×Nat:=(136931080,1949948)
private def rt1146:Nat×Nat:=(175389678,1489509)
private def rt1147:Nat×Nat:=(128710844,2075565)
private def rt1148:Nat×Nat:=(135177083,1976377)
private def rt1149:Nat×Nat:=(99283519,2738707)
private def rt1150:Nat×Nat:=(105928482,2556214)
private def rt1151:Nat×Nat:=(109159344,2479131)
private def rt1152:Nat×Nat:=(109302175,2475724)
private def rt1153:Nat×Nat:=(114655212,2348010)
private def rt1154:Nat×Nat:=(111229955,2429730)
private def rt1155:Nat×Nat:=(109913888,2461129)
private def rt1156:Nat×Nat:=(112716199,2394271)
private def rt1157:Nat×Nat:=(202128385,1267910)
private def rt1158:Nat×Nat:=(118563198,2270522)
private def rt1159:Nat×Nat:=(86870898,3143577)
private def rt1160:Nat×Nat:=(66813178,4132804)

namespace pk1_26_18_16_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![624884060127,108455901454,6869352910,437015400],
![0,0,25542717673,0],
![2212810928321,0,0,0],
![620118564886,0,0,0],
![0,97927914052,0,0],
![0,0,0,423174827],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,544238007509,135023180194,0],
![6453661553399,0,0,2399520967],
![0,33686515016,9255330892,0],
![32017891965978,654650577050,13113273487,0],
vx7] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732043306,111149069301,21550214506,395586612]
  | some i => match i.val with
    | 1 => ![339162344145,51041100438,8669966998,546762873]
    | 3 => ![738978235257,59395480719,13236652598,259662526]
    | 4 => ![579802628079,54741731620,11418553598,328538437]
    | 5 => ![1415603843869,104247194237,16169001792,534984794]
    | 7 => ![1415603843869,104247194237,16169001762,534984794]
    | 9 => ![1464553913359,113634212789,16728106767,515607892]
    | 10 => ![1415603838714,104247194237,16169001762,534984794]
    | 12 => ![1489031339149,115554737897,17007687210,506774108]
    | 13 => ![1415603838714,104247194237,16578821642,534984794]
    | 15 => ![1580584617379,129534919145,20523160280,476861372]
    | 16 => ![2242211764339,136732826417,23542373265,359618838]
    | 17 => ![1415603838714,104247194237,16169001762,534984794]
    | 18 => ![1506177529189,109982903045,17203530755,501093238]
    | 23 => ![1701400457538,126936762629,19433360910,442636376]
    | 24 => ![1537289599538,122468052869,17558891550,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187291983,1390868),(151041910,1752239),rt0,rt918,rt919,rt920,rt1,rt921,rt0,rt1,(215343634,1191137),rt2,rt0,rt2,rt2,rt2,rt0,rt2,rt2,rt922,rt923,rt924,rt925,rt145,rt83] [rt84,rt84,rt84,rt84,rt84,rt84,rt305,rt305,(234700317,1081760),(234700317,1081760),rt262,rt62,rt62,rt62,rt262,rt62,rt62,rt62,rt262,rt62,rt62,rt85,rt85,rt145,rt83],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt0,rt926,rt0,rt1,rt927,rt928,rt3,rt1,rt0,rt1,rt1,rt1,rt2,rt0,rt3,rt3,rt2,rt1,rt0,(109043148,2481903),(89170050,3063300),(203800317,1256364),(125878293,2129984),rt263,rt264] [rt86,rt86,rt86,rt86,rt86,rt86,rt306,rt306,rt1,rt3,rt627,rt157,rt157,rt157,rt627,rt157,rt157,rt157,rt627,rt157,rt157,rt861,(117180033,2297096),rt263,rt264],
quote90 11937 54740946090 8045946900 169532929 1540946 169532929 1540946 119793929 2246877 98005851 2775768 [(242263714,1039022),rt2,rt2,rt0,rt2,rt929,rt4,rt930,rt0,rt1,(229511606,1111079),rt0,rt0,rt1,rt3,rt1,rt1,rt2,rt1,(104765268,2583966),(86135591,3173585),(200885974,1278207),(124078234,2164567),rt931,rt932] [rt87,rt87,rt87,rt87,rt87,rt87,rt407,rt407,(250141815,994506),(250141815,994506),rt628,rt158,rt158,rt158,rt628,rt158,rt158,rt158,rt628,rt158,rt158,(114727375,2346288),(115504359,2329289),rt931,rt932],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt2,rt6,rt4,rt6,rt6,rt45,rt1,rt2,rt2,rt3,rt7,rt2,rt2,rt4,rt0,rt4,rt6,rt7,rt7,rt408,rt307,(207387288,1236095),rt862,rt140,rt141] [rt5,rt5,rt5,rt5,rt5,rt5,rt46,rt46,rt6,rt6,rt80,rt25,rt25,rt25,rt2,rt25,rt25,rt25,rt80,rt25,rt308,rt223,rt863,rt140,rt141],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt0,rt1,rt2,rt0,rt0,rt2,rt2,rt4,rt4,rt0,rt2,rt3,rt1,rt3,rt0,rt0,rt1,rt4,rt1,rt408,rt307,(207387288,1236095),rt862,rt140,rt141] [rt5,rt5,rt5,rt5,rt5,rt5,rt46,rt46,rt3,rt3,rt80,rt25,rt25,rt25,rt80,rt25,rt25,rt25,rt80,rt25,rt308,rt223,rt863,rt140,rt141],
quote90 11937 113633410954 5014531186 141763546 1877131 0 0 0 0 0 0 [rt1,rt0,rt1,rt1,rt0,(168970714,1547371),rt2,rt0,rt1,rt3,rt1,rt1,rt3,rt11,rt1,rt0,rt3,rt2,rt3,(115623900,2326992),(93838022,2901522),(208283512,1231031),(128647361,2076785),(129183176,2066695),(135500222,1971508)] [rt146,rt146,rt146,rt146,rt146,rt146,rt933,rt933,rt1,rt1,rt629,rt159,rt159,rt159,rt629,rt159,rt159,rt159,rt629,rt159,rt159,(115839394,2322852),(119757756,2247572),(129183176,2066695),(135500222,1971508)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt6,rt0,rt1,rt0,rt2,rt4,rt0,rt1,rt4,rt10,rt0,rt6,rt0,rt2,rt1,rt0,rt0,rt2,rt4,rt408,rt307,rt0,rt862,rt140,rt141] [rt5,rt5,rt5,rt5,rt5,rt5,rt46,rt46,rt1,rt4,rt80,rt25,rt25,rt25,rt80,rt25,rt25,rt25,rt80,rt25,rt308,rt223,rt863,rt140,rt141],
quote90 11937 115553910939 4759730009 144132871 1841429 0 0 0 0 0 0 [rt0,rt1,rt2,rt1,rt1,rt934,rt0,rt2,rt2,rt1,rt3,rt0,rt3,rt2,rt0,rt2,rt1,rt3,rt2,(116281736,2314354),(94304650,2885350),(208731668,1228498),(128924167,2071467),(129256045,2065597),(135550074,1970757)] [rt53,rt53,rt53,rt53,rt53,rt53,rt935,rt935,rt0,rt1,rt630,rt160,rt160,rt160,rt630,rt160,rt160,rt160,rt630,rt160,rt160,(116354135,2312963),(120015435,2242622),(129256045,2065597),(135550074,1970757)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt0,rt4,rt7,rt4,rt4,rt114,rt4,rt6,rt6,rt1,rt6,rt7,rt0,rt4,rt0,rt7,rt8,rt1,rt0,(115272641,2333741),rt307,rt4,rt862,rt140,rt141] [rt5,rt5,rt5,rt5,rt5,rt5,rt46,rt46,rt0,rt1,rt80,rt25,rt25,rt25,rt2,rt25,rt25,rt25,rt80,rt25,rt308,rt223,rt863,rt140,rt141],
quote90 11937 129534080775 4156957445 173925015 1501647 0 0 0 0 0 0 [rt7,rt4,rt7,rt8,rt1,rt2,rt2,rt6,rt2,rt4,rt0,rt0,rt6,rt1,rt6,rt1,rt8,rt6,rt4,(124553438,2155437),(96049984,2832501),rt1,(129959509,2054997),rt936,rt937] [rt88,rt88,rt88,rt88,rt88,rt88,rt409,rt409,rt6,rt10,rt2,rt161,rt161,rt161,rt2,rt161,rt161,rt161,(161964703,1627427),rt161,rt161,(120101159,2240975),(120979235,2224105),rt936,rt937],
quote90 11937 136731971563 894854515 199511562 1289597 0 0 0 0 0 0 [rt3,rt0,rt11,rt2,rt0,rt0,rt1,rt3,rt0,rt0,rt1,rt1,rt0,rt0,rt0,rt1,rt1,rt1,rt1,(131657467,2029412),(108662978,2490974),rt1,(137441610,1942255),rt938,rt939] [rt89,rt89,rt89,rt89,rt89,rt89,rt410,rt410,(314350716,767621),rt1,rt631,rt162,rt162,rt162,rt631,rt162,rt162,rt162,rt631,rt162,rt162,(122030369,2203911),(127944318,2090291),rt938,rt939],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt0,rt6,rt1,rt6,rt4,rt2,rt2,rt2,rt7,rt2,rt0,rt2,rt2,rt1,rt2,rt7,rt2,rt4,rt2,rt408,rt307,rt2,rt862,rt140,rt141] [rt5,rt5,rt5,rt5,rt5,rt5,rt46,rt46,rt1,rt0,rt2,rt25,rt25,rt25,rt2,rt25,rt25,rt25,rt80,rt25,rt308,rt223,rt863,rt140,rt141],
quote90 11937 109982060249 5522240992 145792562 1816420 0 0 0 0 0 0 [rt1,rt1,rt1,rt3,rt0,rt0,rt1,rt0,rt3,rt3,rt1,rt0,rt0,rt3,rt1,rt1,rt0,rt1,rt0,(116742545,2305501),(94631518,2874021),rt1,(129118067,2067741),(129307089,2064828),(135584995,1970231)] [rt54,rt54,rt54,rt54,rt54,rt54,rt940,rt940,rt1,rt3,rt632,rt163,rt163,rt163,rt632,rt163,rt163,rt163,rt632,rt163,rt163,(114818810,2344107),(120195937,2239154),(129307089,2064828),(135584995,1970231)],
quote90 11937 126935967451 2075082189 164689428 1596292 0 0 0 0 0 0 [rt3,rt1,rt1,rt2,rt3,rt2,rt1,rt1,rt1,rt1,rt1,rt0,rt0,rt0,rt4,rt2,rt0,rt1,rt1,(121989204,2204702),(98353168,2765693),(212619930,1206527),(131325771,2034410),rt941,rt942] [rt12,rt12,rt12,rt12,rt12,rt12,rt411,rt411,rt3,rt1,rt633,rt164,rt164,rt164,rt633,rt164,rt164,rt164,rt633,rt164,rt164,(119404802,2254353),(122251088,2199670),rt941,rt942],
quote90 11937 122467177259 1045716640 148804093 1777810 0 0 0 0 0 0 [rt1,rt3,rt1,rt3,rt165,rt2,rt3,rt1,rt1,rt4,rt4,rt0,rt2,rt0,rt2,rt3,rt0,rt2,rt3,(117578687,2289437),(95224625,2856441),(209615227,1223506),(129469901,2062375),rt943,rt944] [rt13,rt13,rt13,rt13,rt13,rt13,rt412,rt412,rt3,rt3,rt634,rt166,rt166,rt166,rt634,rt166,rt166,rt166,rt634,rt166,rt166,(118207058,2277365),(120523459,2232862),rt943,rt944],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt1,rt4,rt1,rt0,rt1,rt0,rt0,rt1,rt2,rt1,(278156071,894879),rt0,rt0,rt1,rt0,rt2,rt1,rt0,rt0,(126970036,2109009),(101886257,2663211),rt1,(133421620,2002829),rt945,rt946] [rt14,rt14,rt14,rt14,rt14,rt14,rt413,rt413,rt3,rt1,rt635,rt167,rt167,rt167,rt635,rt167,rt167,rt167,rt635,rt167,rt167,rt6,(124202112,2162187),rt945,rt946]]
private theorem success : checkAll pk1_26_18_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23199431902564472,41670427613501808,37026423573305312,49255094598441232,31859095614967712,45579781753541968,43786778283606160,51265139736379008⟩,⟨23199431592797584,38272247389621344,32601785928901352,44210749538666848,28998313543067608,41475341234738816,37535803958571184,46548979463184112⟩,⟨22189323107247804,29532179953360724,29283307808299432,36611919847576040,26988034347349884,34628148088663236,32706293699571132,39066297031073376⟩,⟨15836394122014866,28772124666089572,29283302615625936,35853339022766892,25248530941456800,33837324105222220,32706288506897636,38407975704086488⟩,⟨13440413087847560,27126673982262372,28060850881946068,34300256361132332,23446750292244328,32171531408563064,31592922708308516,36934465118850920⟩,⟨12469359768774168,27126672651965348,25136761992829336,32865538555061316,22309665188720400,31598250825277324,29415172701393044,35627747672469616⟩,⟨11073220240591496,24398961041118880,25136756591186592,31427218232644460,21270480548674940,29448829740879716,29086058783706936,34237407949988372⟩,⟨11073217969458152,24398958769985536,23378812276228864,30548683812570416,20420706585201304,29028005078099632,27714917820114084,33381320936870940⟩,⟨6347433205688573,23366641957170740,21620864115358564,29492750914490688,16930793285102532,27843458345900268,25644668910375212,32055724453990436⟩,⟨6347432559707981,21448983987079480,21620863469377972,28605777108044504,16930792639121940,26613861636731200,25644668264394620,31333351352391228⟩,⟨6347432225155701,21448983652527200,21620863134825692,28605776773492224,16930792304569660,26613861302178920,25644667929842340,31333351017838948⟩,⟨5837381406998324,19579262225973472,21620857599279864,27740972406492444,16815052856168070,25414999605024328,25644662394296512,30629032338064968⟩,⟨5837375619141060,19579256438116208,18990272446042344,25208959470144248,16001886220224158,24982716974274408,23789145196698664,29509699649800764⟩,⟨5837375196273572,12737224671114822,13729113292414340,19178961916886608,11936081556923430,18364689807442612,17896190026910562,22565304239041776⟩,⟨3659394812,5576553757654100,5849125746426351,11425675844685638,7409202966620572,13046438468793588,13258325053652112,18895560555825128⟩]
private theorem credit : claim92 pk1_26_18_16_0 mn introIndices startCap (flat92 52461185610964504) qs92 = true := by decide +kernel
private theorem amount : price pk1_26_18_16_0 lg 52461185610964504 ≤ 95888399297039365 := by decide +kernel
theorem cert : Cert pk1_26_18_16_0 vx1 95888399297039365 := approve _ lg mn tickets _ success 52461185610964504 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_26_18_16_0 95888399297039365 ≤ 99790496472305141 := by decide +kernel
end pk1_26_18_16_0_v
namespace pk1_26_18_18_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![868551194827,217190632445,32852760727,907787208],
vx0,
![1311912373816,0,0,0],
vx0,
![1504938514079,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,380623868,0,0],
![6453661553399,547947610073,135023180194,2280537283],
![0,19251893078,22368604378,0],
![32017891965978,534647017194,0,0],
![23136688578751,119541138424,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883090439,96252013782,18379831328,466973315]
  | some i => match i.val with
    | 1 => ![339162344145,51041093886,8669966999,546762948]
    | 3 => ![693581342800,59423138920,14009949199,259446018]
    | 4 => ![554279421711,53828834459,11911107571,328445965]
    | 5 => ![1073148459261,92916531718,16168998030,534984859]
    | 7 => ![1082221261150,92916326250,16168998030,534984859]
    | 9 => ![1097007235150,99347388354,16528474361,522526396]
    | 10 => ![1073148563150,92916531718,16168997992,534984859]
    | 12 => ![1098120823150,102744631314,16545254214,521944870]
    | 13 => ![1152087124150,92916326250,16578821642,534984859]
    | 15 => ![1325810555781,111142525422,18616333651,460707708]
    | 16 => ![1834329252921,118411136250,21665203286,393376894]
    | 17 => ![1108724459150,93156079206,16360709861,528340588]
    | 18 => ![1228586929358,93775670092,16856265960,511166080]
    | 23 => ![1243640457150,109426005774,17896295931,480998462]
    | 24 => ![1075666902150,104326072062,15757091396,549260394]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt947,rt864,rt0,rt636,rt637,rt638,rt2,(177933913,1468423),rt0,rt3,rt1,rt0,rt4,rt3,rt1,rt1,rt0,rt0,rt0,rt922,rt923,rt924,rt925,rt145,rt83] [rt9,rt9,rt9,rt9,rt9,rt9,rt265,rt265,(234700338,1081759),(234700338,1081759),rt262,rt62,rt62,rt62,rt262,rt62,rt62,rt62,rt262,rt62,rt62,rt85,rt85,rt145,rt83],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt1,rt948,rt0,rt949,rt639,rt640,rt3,rt865,rt2,rt2,rt2,rt1,rt0,rt2,rt4,rt3,rt1,rt0,rt0,(110862670,2438493),(88304619,3093293),(202969143,1261060),(125364914,2139847),rt641,rt642] [rt55,rt55,rt55,rt55,rt55,rt55,rt266,rt266,rt3,rt3,rt643,rt168,rt168,rt168,rt643,rt168,rt168,rt168,rt643,rt168,rt168,(116383219,2312404),(116702129,2306277),rt641,rt642],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt1,rt2,rt1,rt2,rt2,rt644,rt2,rt866,rt2,rt1,(232050544,1096732),rt0,rt0,rt2,rt0,rt1,rt0,rt4,rt2,(105924219,2556315),(85649026,3193441),(200418669,1282079),(123789601,2170112),rt645,rt646] [rt56,rt56,rt56,rt56,rt56,rt56,rt267,rt267,rt1,rt3,rt647,rt169,rt169,rt169,rt647,rt169,rt169,rt169,rt647,rt169,rt169,(115042106,2338779),(115235671,2334451),rt645,rt646],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt0,rt8,rt6,rt7,rt2,rt82,rt0,rt4,rt4,rt0,rt2,rt1,rt8,rt2,rt2,rt4,rt2,rt7,rt7,rt648,rt950,(205284190,1247979),(126794815,2112376),rt414,rt83] [rt5,rt5,rt5,rt5,rt5,rt5,rt90,rt90,rt1,rt1,rt4,rt28,rt28,rt28,rt2,rt28,rt28,rt28,rt542,rt28,rt951,rt952,(118033222,2280704),rt414,rt83],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt0,rt3,rt1,rt4,rt2,rt82,rt2,rt0,rt1,rt1,rt2,rt3,rt2,rt3,rt1,rt2,rt0,rt1,rt0,rt648,(90888043,3003759),rt1,(126897416,2110405),rt953,rt954] [rt5,rt5,rt5,rt5,rt5,rt5,rt268,rt268,rt2,rt2,rt649,rt28,rt28,rt28,rt649,rt28,rt28,rt28,rt649,rt28,(94637008,2873831),rt952,(118128734,2278869),rt953,rt954],
quote90 11937 99346572339 5535527809 133781347 1997409 0 0 0 0 0 0 [rt3,rt4,rt0,rt0,rt2,rt543,rt0,rt2,rt0,rt3,rt0,rt1,rt0,rt3,rt3,rt2,(324876509,730613),rt0,rt3,(116191095,2316095),(91169915,2993990),rt1,(127064624,2107192),rt955,rt956] [rt41,rt41,rt41,rt41,rt41,rt41,rt309,rt309,rt0,rt2,rt867,rt170,rt170,rt170,rt867,rt170,rt170,rt170,rt867,rt170,rt170,(116002944,2319710),(118284388,2275879),rt955,rt956],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt8,rt1,rt1,rt2,rt0,rt2,rt0,rt1,rt0,rt10,rt0,rt2,rt0,rt0,rt1,rt0,rt0,rt0,rt0,rt648,rt950,rt0,(126794815,2112376),rt414,rt650] [rt5,rt5,rt5,rt5,rt5,rt5,rt90,rt90,rt2,rt0,rt542,rt28,rt28,rt28,rt542,rt28,rt28,rt28,rt542,rt28,rt951,rt952,(118033222,2280704),rt414,rt650],
quote90 11937 102743789036 5246563582 133917164 1995362 0 0 0 0 0 0 [rt2,rt0,rt6,rt1,rt1,rt4,rt2,rt0,rt0,rt0,rt3,rt0,rt1,rt0,rt1,rt0,rt1,rt3,rt1,(116230577,2315337),(91191147,2993255),(205741410,1245395),(127077219,2106950),rt957,rt958] [rt42,rt42,rt42,rt42,rt42,rt42,rt310,rt310,rt4,rt0,rt651,rt171,rt171,rt171,rt651,rt171,rt171,rt171,rt651,rt171,rt171,(116913480,2302217),(118296112,2275654),rt957,rt958],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt1,rt8,rt2,rt7,rt6,rt114,rt6,rt4,rt4,rt1,rt2,rt10,rt2,rt2,rt0,rt7,rt6,rt1,rt2,(116309559,2313819),(92219938,2957600),rt0,(127687504,2095225),rt959,(135327354,1974113)] [rt5,rt5,rt5,rt5,rt5,rt5,rt269,rt269,rt4,rt10,rt4,rt28,rt28,rt28,rt868,rt28,rt28,rt28,rt868,rt28,(96023841,2833259),rt952,(118864226,2264739),rt959,(135327354,1974113)],
quote90 11937 111141724594 4865732834 157765465 1675411 0 0 0 0 0 0 [rt4,rt6,rt7,rt4,rt2,rt0,rt1,rt4,rt1,rt2,rt0,rt2,rt6,rt0,rt7,rt0,rt8,rt8,rt6,(121103704,2221714),(95531732,2847533),rt1,(129652079,2059630),rt960,rt961] [rt35,rt35,rt35,rt35,rt35,rt35,rt415,rt415,rt0,rt2,rt652,rt172,rt172,rt172,rt652,rt172,rt172,rt172,rt652,rt172,rt172,(119164331,2258973),(120693048,2229603),rt960,rt961],
quote90 11937 118410319246 1987655621 170456489 1530393 0 0 0 0 0 0 [rt11,rt2,rt11,rt3,rt1,rt2,rt3,rt3,rt3,rt2,rt0,rt0,rt4,rt4,rt4,rt3,rt2,rt1,rt0,(128277516,2083890),(105225926,2572975),(219220636,1169229),(135402731,1972977),(130961521,2039899),(136716849,1953176)] [rt57,rt57,rt57,rt57,rt57,rt57,rt416,rt416,rt3,rt3,rt869,rt173,rt173,rt173,rt869,rt173,rt173,rt173,rt0,rt173,rt173,(121112490,2221545),(126046327,2126756),(130961521,2039899),(136716849,1953176)],
quote90 11937 93155213694 6104213960 135210282 1975877 0 0 0 0 0 0 [rt0,rt2,rt1,rt4,rt6,rt2,rt4,rt4,rt4,rt1,rt4,rt0,rt1,rt0,rt2,rt7,rt0,rt4,rt0,(115796355,2323679),(91393289,2986249),rt1,(127197131,2104646),rt962,rt963] [rt36,rt36,rt36,rt36,rt36,rt36,rt270,rt270,rt0,rt6,rt870,rt174,rt174,rt174,rt870,rt174,rt174,rt174,rt2,rt174,rt174,(114232185,2358103),(118407738,2273509),rt962,rt963],
quote90 11937 93774829179 6060318359 142849641 1860765 0 0 0 0 0 0 [rt1,rt0,rt1,rt3,rt0,rt964,rt1,rt2,rt3,rt1,rt2,rt1,rt1,rt3,rt1,rt3,rt1,rt1,rt2,(116962369,2301278),(93678301,2907057),rt1,(128552613,2078605),(129158233,2067071),(135483158,1971765)] [rt8,rt8,rt8,rt8,rt8,rt8,rt965,rt965,rt1,rt1,(157965442,1673126),rt417,rt417,rt417,(157965442,1673126),rt417,rt417,rt417,(157965442,1673126),rt417,rt417,(114420537,2353609),(119669556,2249267),(129158233,2067071),(135483158,1971765)],
quote90 11937 109425133997 3040225229 151663452 1745137 0 0 0 0 0 0 [rt1,rt0,rt3,rt3,(245154692,1022686),(180770602,1444914),rt11,rt1,rt3,rt2,rt3,rt1,rt0,rt0,rt1,rt3,rt1,rt0,rt0,(119409498,2254263),(93965273,2897111),rt0,(128722846,2075334),(129203047,2066396),(135513817,1971303)] [rt147,rt147,rt147,rt147,rt147,rt147,rt966,rt966,rt1,rt3,(158449350,1667596),rt418,rt418,rt418,(158449350,1667596),rt418,rt418,rt418,(158449350,1667596),rt418,rt418,(118704243,2267813),(119828026,2246222),(129203047,2066396),(135513817,1971303)],
quote90 11937 104325208582 2227687386 131178877 2036624 0 0 0 0 0 0 [rt1,rt1,rt3,rt871,(215850524,1188272),rt2,rt3,rt0,rt3,rt0,rt0,rt0,rt0,rt2,rt4,rt3,rt3,rt0,rt0,(114376076,2354670),(90763094,3008090),(205330301,1247718),(126823295,2111829),rt967,rt968] [rt43,rt43,rt43,rt43,rt43,rt43,rt653,rt653,rt3,rt3,(153049661,1729297),rt419,rt419,rt419,(153049661,1729297),rt419,rt419,rt419,(153049661,1729297),rt419,rt419,(117337339,2294074),(118059735,2280195),rt967,rt968],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt2,rt2,rt1,rt0,rt0,rt2,rt0,rt3,rt0,rt2,rt1,rt0,rt0,rt0,rt4,rt11,rt0,rt2,rt0,(120547229,2232405),(93512374,2912808),rt1,(128454184,2080496),rt969,rt970] [rt19,rt19,rt19,rt19,rt19,rt19,rt271,rt271,rt1,rt3,rt654,rt175,rt175,rt175,rt654,rt175,rt175,rt175,rt654,rt175,rt175,rt6,(119577929,2251027),rt969,rt970]]
private theorem success : checkAll pk1_26_18_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541561616221338,34012557327158664,29368553286962176,41597224312098096,24201225328624576,37921911467198832,36128907997263024,43607269450035872⟩,⟨15541560353548702,30614376150372460,24943914689652472,36552878299417960,21340442303818724,33817469995489936,29877932719322304,38891108223935232⟩,⟨11210415624305998,23624152503357904,21625436491898876,28954048531175476,19330163030949328,26970276772262680,25048422383170576,31408425714672824⟩,⟨11210396268762422,22339202488403692,21625417136355300,28195453543496256,18926092279649076,26179438625951584,25048403027627000,30750090224815856⟩,⟨9013125067222002,20923596793023636,20678592936030136,26774627440532660,17382749195497786,24814634156911000,24067814055814460,29303943465304572⟩,⟨9013122996847786,20923594722649420,18345497291894296,25604419240656640,16431653474183140,24372468749731400,22232469272299340,28087709045456752⟩,⟨6688230485834378,18707050980633904,18345476314994332,24253522654457852,15522011382000702,22572547982599252,21933450450752836,26786919426136488⟩,⟨6688227781885226,18707048276684752,16888317882400186,23560210991280704,14785860270037690,22250420528486320,20778376198142208,26035127850039812⟩,⟨1788374434293091,17631681926517414,15431157924328360,22703024747456800,11539284981097394,21276048782637288,18973294674498624,24886444491239328⟩,⟨1788374083581479,15846520168231226,15431157573616748,21883659120899728,11539284630385782,20178948285273292,18973294323787012,24220173738641436⟩,⟨1788373746358011,15846519831007758,15431157236393280,21883658783676260,11539284293162314,20178947948049824,18973293986563544,24220173401417968⟩,⟨1788365753594047,14105979465858588,15431149243629316,21084769646962976,11539276300398350,19109267312299788,18973285993799580,23570551766814888⟩,⟨1788360681021303,14105974393285844,13157346922717362,19921632877539500,10816981557691954,18738648325175844,17395247277293844,22611786958666160⟩,⟨1788360273736705,9062893009603082,8609752018754339,13916475136222650,7205532799739095,12922371292128850,12302265156802828,16656846260481798⟩,⟨2453757752,4824752152781670,3816176488844773,8640926187868691,4790484833128021,9666992137171588,8606658868215043,13483166172258608⟩]
private theorem credit : claim92 pk1_26_18_18_0 mn introIndices startCap (flat92 44803314278959064) qs92 = true := by decide +kernel
private theorem amount : price pk1_26_18_18_0 lg 44803314278959064 ≤ 85998644123162577 := by decide +kernel
theorem cert : Cert pk1_26_18_18_0 vx1 85998644123162577 := approve _ lg mn tickets _ success 44803314278959064 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_26_18_18_0 85998644123162577 ≤ 89699853710604573 := by decide +kernel
end pk1_26_18_18_0_v
namespace pk1_26_18_2_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![868551194827,125095086475,22829233163,466950977],
vx0,
![1311912373816,0,10023527564,0],
vx0,
![1504938514079,0,0,0],
![0,92095545971,0,440836231],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,380623868,135023209900,0],
![9809580782645,626276274024,0,2195426419],
![0,5748592587,30962751827,0],
![30506618134902,472042900186,0,0],
![22856032845581,117319891971,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883086370,96252015532,18379831389,466973239]
  | some i => match i.val with
    | 1 => ![339162339016,51041093886,8669966999,546762948]
    | 3 => ![693581342800,59423138920,14009949199,259446018]
    | 4 => ![554279421711,53828834459,11911107571,328445965]
    | 5 => ![1073148563150,92916301277,16168998030,534984859]
    | 7 => ![1082221261150,92916301277,16168997992,534984859]
    | 9 => ![1097007235150,93365761710,16528474361,522526396]
    | 10 => ![1073148563150,92916301277,16168997992,534984859]
    | 12 => ![1098120823150,93386743380,16545254214,521944917]
    | 13 => ![1152087124150,92916402718,16578821642,534984859]
    | 15 => ![1325810555781,98936610604,18616333188,460707708]
    | 16 => ![1834329252921,106075688068,21665203286,393376894]
    | 17 => ![1108724459150,93156010078,16360709861,528340588]
    | 18 => ![1230417827150,93741208252,16828709236,512121228]
    | 23 => ![1216805409411,96176609410,18333458286,468317920]
    | 24 => ![1060648912251,92917657423,15980669008,541511698]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt947,rt864,rt0,rt636,rt637,rt638,rt0,rt0,rt0,rt3,rt2,rt3,rt2,rt1,rt11,rt1,rt2,rt3,rt0,rt922,rt923,rt1,rt420,rt116,rt142] [rt9,rt9,rt9,rt9,rt9,rt9,rt265,rt265,(234700338,1081759),rt1,rt262,rt62,rt62,rt62,rt262,rt62,rt62,rt62,rt262,rt62,rt62,rt85,rt85,rt116,rt142],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,rt948,rt1,rt1,rt639,rt640,rt3,rt865,rt1,rt4,rt4,rt1,rt2,rt1,rt0,rt3,rt0,rt0,rt2,(110862670,2438493),(88304619,3093293),rt3,rt971,rt421,rt422] [rt55,rt55,rt55,rt55,rt55,rt55,rt266,rt266,rt1,rt3,rt643,rt168,rt168,rt168,rt643,rt168,rt168,rt168,rt643,rt168,rt168,rt423,rt423,rt421,rt422],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt972,rt0,(238530372,1060117),rt0,rt872,rt644,rt2,rt1,rt2,rt1,(232050544,1096732),rt2,rt4,rt0,rt1,rt3,rt0,rt0,rt4,(105924219,2556315),(85649026,3193441),rt3,rt973,rt424,rt425] [rt56,rt56,rt56,rt56,rt56,rt56,rt267,rt267,rt1,rt1,rt647,rt169,rt169,rt169,rt647,rt169,rt169,rt169,rt647,rt169,rt169,rt426,rt426,rt424,rt425],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt1,rt6,rt6,rt2,rt2,rt82,rt2,rt10,rt7,rt1,rt2,rt0,rt2,rt1,rt0,rt6,rt4,rt2,rt10,rt648,rt950,rt1,rt974,rt427,rt428] [rt5,rt5,rt5,rt5,rt5,rt5,rt90,rt90,rt1,rt0,rt542,rt28,rt28,rt28,rt2,rt28,rt28,rt28,rt542,rt28,rt951,rt429,rt429,rt427,rt428],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt1,rt0,rt0,rt2,rt2,rt2,rt4,rt1,rt1,rt1,rt4,rt1,rt0,rt1,rt2,rt2,rt2,rt2,rt1,rt648,(90888043,3003759),rt1,(164848282,1594477),rt975,rt976] [rt5,rt5,rt5,rt5,rt5,rt5,rt268,rt268,rt0,rt2,rt649,rt28,rt28,rt28,rt649,rt28,rt28,rt28,rt649,rt28,(94637008,2873831),rt977,rt977,rt975,rt976],
quote90 11937 93364977043 5753658008 133781347 1997409 0 0 0 0 0 0 [rt0,rt1,rt2,rt2,rt1,rt543,rt1,rt0,rt2,rt1,rt2,rt1,rt0,rt3,rt3,rt1,rt1,rt2,rt3,(116191095,2316095),(91169915,2993990),rt3,(165015491,1592566),rt978,rt979] [rt41,rt41,rt41,rt41,rt41,rt41,rt309,rt309,rt1,rt2,rt867,rt170,rt170,rt170,rt867,rt170,rt170,rt170,rt2,rt170,rt170,rt980,rt980,rt978,rt979],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt4,rt0,rt0,rt0,rt2,rt2,rt0,rt1,rt0,rt7,rt0,rt6,rt2,rt0,rt2,rt0,rt1,rt3,rt0,rt648,rt950,rt4,rt974,rt427,rt428] [rt5,rt5,rt5,rt5,rt5,rt5,rt90,rt90,rt1,rt0,rt2,rt28,rt28,rt28,rt2,rt28,rt28,rt28,rt542,rt28,rt951,rt429,rt429,rt427,rt428],
quote90 11937 93385957731 5602196923 133917164 1995362 0 0 0 0 0 0 [rt1,rt2,rt1,rt4,rt0,rt981,rt0,rt0,rt2,rt0,rt3,rt2,rt1,rt2,rt1,rt2,rt1,rt3,rt1,(116230577,2315337),(91191147,2993255),rt3,(165028085,1592422),rt982,rt983] [rt42,rt42,rt42,rt42,rt42,rt42,rt310,rt310,rt4,rt0,rt651,rt171,rt171,rt171,rt651,rt171,rt171,rt171,rt651,rt171,rt171,rt984,rt984,rt982,rt983],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt3,rt2,rt2,rt6,rt6,rt2,rt4,rt6,rt8,rt0,rt6,rt4,rt0,rt6,rt0,rt7,rt2,rt2,rt0,(116309559,2313819),(92219938,2957600),rt2,(165638370,1585449),rt985,rt986] [rt5,rt5,rt5,rt5,rt5,rt5,rt269,rt269,rt6,rt6,rt868,rt28,rt28,rt28,rt868,rt28,rt28,rt28,rt868,rt28,(96023841,2833259),(116948523,2301544),(117460342,2291710),rt985,rt986],
quote90 11937 98935777976 5336106204 157765465 1675411 0 0 0 0 0 0 [rt7,rt7,rt4,rt6,rt2,rt0,rt0,rt8,rt0,rt4,rt4,rt2,rt7,rt0,rt6,rt2,rt6,rt2,rt6,(121103704,2221714),(95531732,2847533),rt1,(167602945,1563000),rt987,rt988] [rt35,rt35,rt35,rt35,rt35,rt35,rt415,rt415,rt1,rt1,rt652,rt172,rt172,rt172,rt652,rt172,rt172,rt172,rt652,rt172,rt172,rt989,rt989,rt987,rt988],
quote90 11937 106074859301 2723408272 183603345 1421438 0 0 0 0 0 0 [rt3,rt2,rt1,rt3,rt3,rt1,rt3,rt1,rt3,rt2,rt1,rt1,rt1,rt4,rt1,rt1,rt0,rt4,rt4,(128277516,2083890),(105225926,2572975),rt3,(173353597,1506383),(136453008,1957151),(139902164,1905178)] [rt57,rt57,rt57,rt57,rt57,rt57,rt416,rt416,rt1,rt3,rt869,rt173,rt173,rt173,rt869,rt173,rt173,rt173,rt869,rt173,rt173,(121112490,2221545),(122931497,2186598),(136453008,1957151),(139902164,1905178)],
quote90 11937 93155213694 6104213960 135210282 1975877 0 0 0 0 0 0 [rt2,rt4,rt1,rt6,rt6,rt873,rt1,rt0,rt6,rt0,rt2,rt0,rt0,rt2,rt0,rt6,rt1,rt0,rt4,(115796355,2323679),(91393289,2986249),rt2,(165147997,1591052),rt990,rt991] [rt36,rt36,rt36,rt36,rt36,rt36,rt270,rt270,rt7,rt8,rt870,rt174,rt174,rt174,rt870,rt174,rt174,rt174,rt870,rt174,rt174,(117024372,2300086),(117112601,2298391),rt990,rt991],
quote90 11937 93740373638 6061462277 142616108 1864284 0 0 0 0 0 0 [rt1,rt1,rt4,(254980388,976363),rt1,rt2,rt3,rt2,rt11,rt3,rt0,rt3,rt1,rt3,rt3,rt3,rt0,rt2,rt2,(116897530,2302523),(93713203,2905847),rt3,(166524184,1575327),(134655171,1984242),(138672202,1923712)] [rt655,rt655,rt655,rt655,rt655,rt655,(67473606,4091671),(67473606,4091671),rt3,rt3,(158024297,1672453),rt430,rt430,rt430,(158024297,1672453),rt430,rt430,rt430,(158024297,1672453),rt430,rt430,(117209532,2296529),(118088506,2279642),(134655171,1984242),(138672202,1923712)],
quote90 11937 96175826468 3770486125 148390884 1782532 0 0 0 0 0 0 [rt1,rt1,rt1,rt3,rt3,rt992,rt3,rt3,rt1,rt4,rt3,rt0,rt1,rt0,rt0,rt1,rt0,rt4,rt2,(120438116,2234501),(93453700,2914841),rt3,(166370245,1577086),(134614647,1984852),(138644478,1924130)] [rt30,rt30,rt30,rt30,rt30,rt30,rt431,rt431,rt1,rt1,(157586708,1677453),rt432,rt432,rt432,(157586708,1677453),rt432,rt432,rt432,(157586708,1677453),rt432,rt432,(117979342,2281739),(117979342,2281739),(134614647,1984852),(138644478,1924130)],
quote90 11937 92916828623 2970956852 129347411 2064221 0 0 0 0 0 0 [rt1,rt3,rt1,(242131295,1039770),rt1,rt656,rt3,rt2,rt1,rt0,rt0,rt0,rt2,rt0,rt0,rt11,rt1,rt0,rt2,(114902141,2342119),(90476796,3018012),rt1,(164604328,1597264),(134149771,1991857),(138326440,1928922)] [rt44,rt44,rt44,rt44,rt44,rt44,rt657,rt657,rt1,rt3,(152566891,1734814),rt433,rt433,rt433,(152566891,1734814),rt433,rt433,rt433,(152566891,1734814),rt433,rt433,(116727065,2305798),(116727065,2305798),(134149771,1991857),(138326440,1928922)],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt1,rt0,rt1,rt1,rt1,rt2,rt0,(254376890,978485),rt1,rt0,(264085489,944350),rt1,rt0,rt0,rt2,rt3,rt0,rt3,rt0,(120547229,2232405),(93512374,2912808),rt3,(166405051,1576688),rt993,rt994] [rt19,rt19,rt19,rt19,rt19,rt19,rt271,rt271,rt3,rt3,rt654,rt175,rt175,rt175,rt654,rt175,rt175,rt175,rt654,rt175,rt175,rt995,rt995,rt993,rt994]]
private theorem success : checkAll pk1_26_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541522265691750,34012517976629080,29368513936432592,41597184961568512,24201185978094992,37921872116669248,36128868646733440,43607230099506288⟩,⟨15541521003019122,30614336799842876,24943875339122892,36552838948888384,21340402953289148,33817430644960360,29877893368792724,38891068873405656⟩,⟨15541520623858198,23124039531273820,21625396958984176,28954008998260764,19330123498034620,26970237239347972,25048382850255880,31408386181758120⟩,⟨11210373440686554,22339179660327816,21625394308279436,28195430715420380,18926069451573212,26179415797875708,25048380199551140,30750067396739992⟩,⟨9013104253758530,20923575979560152,20678572122566668,26774606627069172,17382728382034316,24814613343447516,24067793242350992,29303922651841100⟩,⟨9013103582775302,20923575308576924,18345477877821812,25604399826584140,16431634060110658,24372449335658908,22232449858226856,28087689631384264⟩,⟨6688229291809994,18707049786609516,18345475120969952,24253521460433464,15522010187976324,22572546788574868,21933449256728456,26786918232112104⟩,⟨6688228976381522,18707049471181044,16888319076896482,23560212185776996,14785861464533990,22250421722982616,20778377392638512,26035129044536100⟩,⟨1788368764792300,17631676257016650,15431152254827598,22703019077956028,11539279311596624,21276043113136524,18973289004997864,24886438821738548⟩,⟨1788368414105692,15846514498755466,15431151904140990,21883653451423960,11539278960910016,20178942615797532,18973288654311256,24220168069165668⟩,⟨1788368076882224,15846514161531998,15431151566917522,21883653114200492,11539278623686548,20178942278574064,18973288317087788,24220167731942200⟩,⟨1788365690952104,14105979403216670,15431149180987402,21084769584321056,11539276237756428,19109267249657872,18973285931157668,23570551704172960⟩,⟨1788360654197480,14105974366462046,13157346895893562,19921632850715700,10816981530868152,18738648298352048,17395247250470050,22611786931842356⟩,⟨1788360256110430,9062892991976820,8609752001128080,13916475118596396,7205532782112834,12922371274502596,12302265139176576,16656846242855574⟩,⟨2420299348,4824752119323266,3816176455386369,8640926154410287,4790484799669617,9666992103713184,8606658834756639,13483166138800204⟩]
private theorem credit : claim92 pk1_26_18_2_0 mn introIndices startCap (flat92 44803274835722800) qs92 = true := by decide +kernel
private theorem amount : price pk1_26_18_2_0 lg 44803274835722800 ≤ 86559506313513187 := by decide +kernel
theorem cert : Cert pk1_26_18_2_0 vx1 86559506313513187 := approve _ lg mn tickets _ success 44803274835722800 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_26_18_2_0 86559506313513187 ≤ 90260715900955183 := by decide +kernel
end pk1_26_18_2_0_v
namespace pk1_26_26_10_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![868551194827,125095086475,26516184175,466934470],
![0,0,0,542780889],
![891348804280,0,0,0],
![0,0,738366666,0],
vx0,
![0,34351506569,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,118825498537,6362281664,2413431883],
![10597858928408,546334960347,122833358072,0],
![0,614351863154,0,0],
![31297819838112,0,40776419117,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883091045,96251996136,18379831359,466974119]
  | some i => match i.val with
    | 1 => ![339162358799,51041119335,8669967012,546762948]
    | 3 => ![693581342802,59423138920,14009949212,259446018]
    | 4 => ![554279421713,53828834459,11911107571,328445965]
    | 5 => ![1073148563152,92916295584,16168998122,534984840]
    | 7 => ![1082221261152,92916295584,16168998122,534984840]
    | 9 => ![1095756312401,94387871856,16667667259,523179478]
    | 10 => ![1073148563152,92916295584,16168998122,534984840]
    | 12 => ![1096532929152,94403376626,16679610132,522774172]
    | 13 => ![1152087124152,92916295584,16578821797,534984840]
    | 15 => ![1269301484975,97608066516,19090230522,452177044]
    | 16 => ![1834329252923,103032301490,21665203138,393376894]
    | 17 => ![1108724459152,93488875916,16271223054,531442060]
    | 18 => ![1166749366152,95570721627,17579269247,490194298]
    | 23 => ![1216805409413,96549312174,18333458234,468317920]
    | 24 => ![1060648912253,93496464654,15980669008,541511698]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt947,rt864,rt2,rt636,rt637,rt638,rt0,rt0,rt1,rt11,rt0,rt3,rt1,rt3,rt1,rt2,rt2,rt2,rt0,(85125747,3214796),(44841128,6223511),rt874,rt544,rt81,rt58] [rt9,rt9,rt9,rt9,rt9,rt9,rt265,rt265,(199101594,1292995),(199101594,1292995),(75613547,3634870),rt434,rt434,rt434,(75613547,3634870),rt434,rt434,rt434,(75613547,3634870),rt434,rt434,rt234,rt234,rt81,rt58],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt1,rt1,rt2,rt949,rt639,rt640,rt1,rt865,rt0,rt2,rt1,rt1,rt1,rt2,rt0,rt3,rt2,rt4,rt1,(97690411,2784918),(51597625,5391113),(243591196,1031521),rt996,rt311,rt312] [rt55,rt55,rt55,rt55,rt55,rt55,rt266,rt266,(229101494,1113396),(229101494,1113396),(87006719,3138275),rt545,rt545,rt545,(87006719,3138275),rt545,rt545,rt545,(87006719,3138275),rt545,(84613137,3235716),rt435,rt435,rt311,rt312],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt972,rt2,rt1,rt0,rt872,rt644,rt2,rt866,rt0,rt1,(203193792,1259791),rt0,rt2,rt0,rt1,rt1,rt0,rt2,rt2,(92751960,2939161),(48942032,5690947),(241040722,1045932),rt997,rt313,rt314] [rt56,rt56,rt56,rt56,rt56,rt56,rt267,rt267,(217310248,1180024),(217310248,1180024),(82528715,3320781),rt546,rt546,rt546,(82528715,3320781),rt546,rt546,rt546,(82528715,3320781),rt546,(80258324,3414405),rt436,rt436,rt313,rt314],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt0,rt2,rt2,rt6,rt2,rt82,rt0,rt6,rt6,rt0,rt0,rt3,rt4,rt0,rt6,rt6,rt2,rt2,rt7,(102173010,2654893),(54008088,5144725),(245906243,1018439),(151885231,1742603),rt998,rt999] [rt5,rt5,rt5,rt5,rt5,rt5,rt90,rt90,rt0,(239804327,1052919),rt658,rt10,rt10,rt10,rt658,rt10,rt10,rt10,rt658,rt10,(88565972,3084235),rt1000,rt1000,rt998,rt999],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt2,rt1,rt0,rt82,rt2,rt1,rt0,rt3,rt1,rt1,rt4,rt1,rt0,rt1,rt1,rt3,rt0,(102173010,2654893),(54181048,5127785),(246072357,1017501),(151987832,1741431),(133183887,2006411),(137773796,1937249)] [rt5,rt5,rt5,rt5,rt5,rt5,rt268,rt268,rt1,rt0,(91363029,2987298),rt10,rt10,rt10,(91363029,2987298),rt10,rt10,rt10,(91363029,2987298),rt10,(88849603,3074406),(107780237,2512034),(107780237,2512034),(133183887,2006411),(137773796,1937249)],
quote90 11937 94387079063 5716385123 133628813 1999707 0 0 0 0 0 0 [rt3,rt0,rt0,rt1,rt2,(168360213,1554347),rt0,rt0,rt4,rt3,rt0,rt11,rt1,rt1,rt1,rt2,rt1,rt4,rt3,(103346349,2620859),(54439077,5102512),(246320172,1016100),(152140896,1739682),(133224181,2005804),(137801362,1936834)] [rt659,rt659,rt659,rt659,rt659,rt659,(63144768,4380995),(63144768,4380995),rt4,rt2,(91798131,2972218),rt437,rt437,rt437,(91798131,2972218),rt437,rt437,rt437,(91798131,2972218),rt437,rt437,(107888780,2509444),(107888780,2509444),(133224181,2005804),(137801362,1936834)],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt0,rt0,rt2,rt0,rt2,rt4,rt4,rt4,rt0,rt6,rt2,rt7,rt0,rt0,rt0,rt0,rt2,rt0,rt1,(102173010,2654893),(54008088,5144725),rt0,rt2,rt998,rt999] [rt5,rt5,rt5,rt5,rt5,rt5,rt90,rt90,rt0,rt0,rt658,rt10,rt10,rt10,rt658,rt10,rt10,rt10,rt658,rt10,(88565972,3084235),rt1000,rt1000,rt998,rt999],
quote90 11937 94402575463 5563561565 133723506 1998280 0 0 0 0 0 0 [rt4,rt4,rt0,rt1,rt2,(168480849,1552968),rt6,rt1,rt2,rt0,rt0,rt0,rt3,rt2,rt1,rt0,rt0,rt3,rt1,(103374450,2620044),(54453880,5101063),rt1,(152149677,1739581),(133226493,2005769),(137802944,1936810)] [rt660,rt660,rt660,rt660,rt660,rt660,(63169729,4379237),(63169729,4379237),rt1,rt2,(91823091,2971353),rt438,rt438,rt438,(91823091,2971353),rt438,rt438,rt438,(91823091,2971353),rt438,rt438,(107895007,2509296),(107895007,2509296),(133226493,2005769),(137802944,1936810)],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt0,rt4,rt4,rt6,rt6,rt2,rt7,rt2,rt7,rt2,rt6,rt4,rt2,rt2,rt2,rt7,rt2,rt2,rt2,(103137301,2626923),(55512944,4998977),rt0,(152777920,1732402),(133391877,2003277),(137916089,1935105)] [rt5,rt5,rt5,rt5,rt5,rt5,rt269,rt269,rt2,rt4,(93608943,2909461),rt10,rt10,rt10,(93608943,2909461),rt10,rt10,rt10,(93608943,2909461),rt10,(91033731,2998710),(108340517,2498667),(108340517,2498667),(133391877,2003277),(137916089,1935105)],
quote90 11937 97607283251 5387301622 154792858 1709378 0 0 0 0 0 0 [rt6,rt6,rt8,rt6,rt2,rt0,rt4,rt2,rt1,rt1,rt0,rt2,rt2,rt4,rt4,rt1,rt4,rt6,rt4,(109046498,2481823),(57747472,4801723),(249497607,998146),(154103455,1717256),(133740823,1998019),rt58] [rt661,rt661,rt661,rt661,rt661,rt661,(68723563,4013820),(68723563,4013820),rt0,rt0,(97376926,2794011),rt547,rt547,rt547,(97376926,2794011),rt547,rt547,rt547,(97376926,2794011),rt547,rt8,(109280504,2476241),(109280504,2476241),(133740823,1998019),rt58],
quote90 11937 103031494985 2904930759 183603345 1421438 0 0 0 0 0 0 [rt1,rt2,rt3,rt1,rt3,rt0,rt3,rt3,rt1,rt2,rt3,rt2,rt1,rt1,rt0,rt3,rt1,rt0,rt1,(115105257,2337273),(68518932,4026565),rt3,(160493147,1644242),(135422904,1972673),(139305584,1914168)] [rt57,rt57,rt57,rt57,rt57,rt57,rt416,rt416,rt3,rt3,(115540346,2328598),rt548,rt548,rt548,(115540346,2328598),rt548,rt548,rt548,(115540346,2328598),rt548,(112361795,2402727),(113811672,2368135),(113811672,2368135),(135422904,1972673),(139305584,1914168)],
quote90 11937 93488071971 6093242489 135210282 1975877 0 0 0 0 0 0 [rt0,rt7,rt0,rt0,rt2,(164355727,1600105),rt2,rt0,rt7,rt0,rt2,rt0,rt2,rt4,rt0,rt6,rt2,rt4,rt1,(102413539,2647916),(54686295,5078299),rt2,(152287546,1738006),(133262787,2005223),(137827774,1936436)] [rt662,rt662,rt662,rt662,rt662,rt662,rt270,rt270,rt7,rt4,(92215002,2957771),rt549,rt549,rt549,(92215002,2957771),rt549,rt549,rt549,(92215002,2957771),rt549,(89678138,3045691),(107992776,2506963),(107992776,2506963),(133262787,2005223),(137827774,1936436)],
quote90 11937 95569917607 6000721723 142286478 1869251 0 0 0 0 0 0 [rt4,rt0,rt0,rt3,rt1,rt0,rt3,rt1,rt3,rt3,rt0,rt0,rt2,rt3,rt3,rt3,rt1,rt0,rt0,(105491295,2566644),(55792456,4974303),rt1,(152943728,1730508),(133435526,2002620),(137945951,1934655)] [rt663,rt663,rt663,rt663,rt663,rt663,(65426909,4220232),(65426909,4220232),(247727198,1008150),(247727198,1008150),(94080272,2893126),rt550,rt550,rt550,(94080272,2893126),rt550,rt550,rt550,(94080272,2893126),rt550,(91492094,2982825),(108458098,2495862),(108458098,2495862),(133435526,2002620),(137945951,1934655)],
quote90 11937 96548507099 3749945120 148390884 1782532 0 0 0 0 0 0 [rt0,rt0,rt3,rt3,rt1,rt992,rt3,(254002003,979803),rt3,rt2,(234989700,1080124),rt0,rt0,rt1,rt0,rt1,rt0,rt4,rt0,(107265857,2524306),(56746706,4890066),(248536456,1003577),(153509794,1724039),(133584543,2000374),(138047898,1933119)] [rt30,rt30,rt30,rt30,rt30,rt30,rt431,rt431,rt0,rt1,(95689380,2842960),rt551,rt551,rt551,(95689380,2842960),rt551,rt551,rt551,(95689380,2842960),rt551,(93056935,2928592),(108859517,2486285),(108859517,2486285),(133584543,2000374),(138047898,1933119)],
quote90 11937 93495672312 2933244500 129347411 2064221 0 0 0 0 0 0 [rt0,rt3,rt1,(242131295,1039770),rt664,rt2,rt11,rt0,rt3,rt2,rt0,rt2,rt0,rt0,rt0,rt1,rt2,rt0,rt0,(101729882,2667747),(53769802,5168064),(245677389,1019732),(151743878,1744218),(133119667,2007379),(137729860,1937911)] [rt44,rt44,rt44,rt44,rt44,rt44,rt657,rt657,(238746298,1058897),(238746298,1058897),(90669562,3011331),rt552,rt552,rt552,(90669562,3011331),rt552,rt552,rt552,(90669562,3011331),rt552,(88175214,3097778),(107607240,2516162),(107607240,2516162),(133119667,2007379),(137729860,1937911)],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,rt1,rt2,rt0,rt3,rt4,rt2,(235228737,1078774),rt2,rt2,rt2,rt0,rt3,rt1,rt3,rt0,(107374970,2521703),(56805380,4884887),(248592807,1003258),(153544600,1723642),(133593705,2000236),(138054166,1933025)] [rt19,rt19,rt19,rt19,rt19,rt19,rt271,rt271,rt3,rt1,(95788320,2840091),rt553,rt553,rt553,(95788320,2840091),rt553,rt553,rt553,(95788320,2840091),rt553,(93153153,2925257),(108884199,2485696),(108884199,2485696),(133593705,2000236),(138054166,1933025)]]
private theorem success : checkAll pk1_26_26_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541510359731818,34012506070669144,29368502030472660,41597173055608584,24201174072135056,37921860210709312,36128856740773504,43607218193546344⟩,⟨15541509092688498,30614324889512256,24943863428792268,36552827038557752,21340391042958524,33817418734629732,29877881458462100,38891056963075032⟩,⟨11210364363442366,23624101242494268,21625385231035244,28953997270311844,19330111770085696,26970225511399048,25048371122306948,31408374453809192⟩,⟨11210362144038454,22339168363679720,21625383011631332,28195419418772288,18926058154925108,26179404501227616,25048368902903036,30750056100091888⟩,⟨9013093401463230,20923565127264860,20678561270271360,26774595774773884,17382717529739010,24814602491152220,24067782390055688,29303911799545800⟩,⟨9013093190115218,20923564915916848,18345467485161724,25604389433924068,16431623667450570,24372438942998828,22232439465566768,28087679238724184⟩,⟨6688219338545330,18707039833344856,18345465167705284,24253511507168808,15522000234711656,22572536835310212,21933439303463788,26786908278847440⟩,⟨6688218736782798,18707039231582324,16888308837297758,23560201946178284,14785851224935264,22250411483383900,20778367153039784,26035118804937384⟩,⟨1788368124349454,17631675616573768,15431151614384706,22703018437513140,11539278671153744,21276042472693644,18973288364554972,24886438181295668⟩,⟨1788367970326966,15846514054976710,15431151460362218,21883653007645192,11539278517131256,20178942172018776,18973288210532484,24220167625386904⟩,⟨1788367639689230,15846513724338974,15431151129724482,21883652677007456,11539278186493520,20178941841381040,18973287879894748,24220167294749168⟩,⟨1788364483138102,14105978195402640,15431147973173354,21084768376507008,11539275029942392,19109266041843836,18973284723343620,23570550496358920⟩,⟨1788361098455674,14105974810720212,13157347340151718,19921633294973852,10816981975126314,18738648742610208,17395247694728200,22611787376100512⟩,⟨1788360706589124,9062893442455498,8609752451606750,13916475569075054,7205533232591508,12922371724981264,12302265589655236,16656846693334218⟩,⟨2870777164,4824752569801082,3816176905864185,8640926604888103,4790485250147433,9666992554191000,8606659285234455,13483166589278020⟩]
private theorem credit : claim92 pk1_26_26_10_0 mn introIndices startCap (flat92 44803268974795560) qs92 = true := by decide +kernel
private theorem amount : price pk1_26_26_10_0 lg 44803268974795560 ≤ 82659708478478739 := by decide +kernel
theorem cert : Cert pk1_26_26_10_0 vx1 82659708478478739 := approve _ lg mn tickets _ success 44803268974795560 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_26_26_10_0 82659708478478739 ≤ 86360918065920735 := by decide +kernel
end pk1_26_26_10_0_v
namespace pk1_26_26_18_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![868551194827,125095086475,7890617053,942727370],
![0,0,22549961719,0],
![1151813960175,67188586758,0,0],
![754609104372,0,0,0],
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
![0,567161928545,0,2314529176],
![6823958595274,0,128536668859,0],
![0,13067430313,5481237564,0],
![32558022747450,666445882992,25786060105,0],
vx7] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883090494,96252008838,18379831416,466973250]
  | some i => match i.val with
    | 1 => ![339162344842,51041093886,8669967104,546762948]
    | 3 => ![693581342801,59423138920,14009949304,259446018]
    | 4 => ![554279421712,53828834459,11911107629,328445965]
    | 5 => ![1073148563151,92916315790,16168998030,534985061]
    | 7 => ![1082221261151,92916315790,16168997992,534985061]
    | 9 => ![1097007235151,93365761710,16528474976,522526396]
    | 10 => ![1073148563151,92916315790,16168997992,534985061]
    | 12 => ![1098120823151,93386743380,16545254906,521944870]
    | 13 => ![1152087056716,92916315790,16578821666,534985061]
    | 15 => ![1325810555782,96749185398,18616333651,461331425]
    | 16 => ![1737856703498,104821304249,22316029646,380873284]
    | 17 => ![1108724459151,93315436216,16317849991,529825998]
    | 18 => ![1223133842151,94170969689,16856265960,511166080]
    | 23 => ![1216805409412,96176609410,18333458391,468317920]
    | 24 => ![1075666902151,93088876483,15757091396,549260394]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,rt864,rt2,rt636,rt637,rt638,rt0,rt0,rt0,rt3,rt2,rt11,rt0,rt3,rt3,rt2,rt0,rt0,rt2,(92622284,2943656),(64192093,4307217),(186590850,1396678),(115248779,2334199),rt145,rt83] [rt9,rt9,rt9,rt9,rt9,rt9,rt265,rt265,(221148754,1158334),rt1,rt665,rt63,rt63,rt63,rt665,rt63,rt63,rt63,rt665,rt63,rt63,rt1001,rt1001,rt145,rt83],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt1,rt0,rt0,rt949,rt639,rt640,rt3,rt1,rt0,rt1,rt0,rt1,rt0,rt4,rt0,rt3,rt0,rt0,rt1,(105186948,2573905),(70948591,3883585),(193079898,1342900),(119256772,2257197),rt641,rt642] [rt55,rt55,rt55,rt55,rt55,rt55,rt266,rt266,rt3,rt3,rt666,rt176,rt176,rt176,rt666,rt176,rt176,rt176,rt666,rt176,rt176,(110697153,2442442),(111016063,2434833),rt641,rt642],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt1,rt0,(238530372,1060117),(184318917,1415507),rt872,rt644,rt0,rt866,rt2,rt0,(219616616,1166992),rt4,rt0,rt0,rt0,rt3,rt0,rt0,rt2,(100248497,2710717),(68292998,4040637),(190529424,1364037),(117681459,2287462),rt645,rt646] [rt56,rt56,rt56,rt56,rt56,rt56,rt267,rt267,rt1,(239357409,1055444),rt667,rt177,rt177,rt177,rt667,rt177,rt177,rt177,rt667,rt177,rt177,(109356040,2474438),(109549605,2469820),rt645,rt646],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt2,rt8,rt6,rt7,rt7,rt82,rt0,rt7,rt4,rt0,rt4,rt0,rt10,rt4,rt7,rt7,rt4,rt6,rt7,rt668,rt1002,(195394945,1323714),(120686673,2229726),rt414,rt650] [rt5,rt5,rt5,rt5,rt5,rt5,rt90,rt90,rt2,rt1,rt272,rt29,rt29,rt29,rt272,rt29,rt29,rt29,rt272,rt29,rt1003,rt554,(112347156,2403076),rt414,rt650],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt4,rt2,rt1,rt0,rt2,rt2,rt1,rt0,rt1,rt1,rt2,rt3,rt2,rt1,rt1,rt1,rt4,rt1,rt4,rt668,(73532014,3742472),rt0,(120789274,2227755),rt953,rt954] [rt5,rt5,rt5,rt5,rt5,rt5,rt268,rt268,rt1,rt1,rt669,rt29,rt29,rt29,rt669,rt29,rt29,rt29,rt669,rt29,(91650320,2977341),rt554,(112442668,2400797),rt953,rt954],
quote90 11937 93364977043 5753658008 133781347 1997409 0 0 0 0 0 0 [rt1,rt2,rt4,rt2,rt0,rt543,rt0,rt0,rt1,rt3,rt0,rt3,rt0,rt3,rt3,rt0,rt1,rt0,rt3,(110515373,2446779),(73813887,3727075),rt0,(120956482,2224542),rt955,rt956] [rt41,rt41,rt41,rt41,rt41,rt41,rt309,rt309,rt1,rt0,rt670,rt178,rt178,rt178,rt670,rt178,rt178,rt178,rt670,rt178,rt178,(112144170,2407919),(112598322,2397084),rt955,rt956],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt2,rt2,rt0,rt0,rt1,rt8,rt1,rt1,rt2,rt6,rt2,rt0,rt0,rt0,rt1,rt1,rt0,rt0,rt1,rt668,rt1002,rt2,(120686673,2229726),rt414,rt650] [rt5,rt5,rt5,rt5,rt5,rt5,rt90,rt90,rt4,rt4,rt272,rt29,rt29,rt29,rt272,rt29,rt29,rt29,rt272,rt29,rt1003,rt554,(112347156,2403076),rt414,rt650],
quote90 11937 93385957731 5602196923 133917164 1995362 0 0 0 0 0 0 [rt1,rt0,rt1,rt2,rt1,rt2,rt1,rt0,rt1,rt0,(242194978,1039410),rt2,rt1,rt0,rt0,rt1,rt0,rt3,rt2,(110554855,2445837),(73835118,3725915),(195852165,1319925),(120969077,2224300),rt957,rt958] [rt42,rt42,rt42,rt42,rt42,rt42,rt310,rt310,rt2,rt2,rt671,rt179,rt179,rt179,rt671,rt179,rt179,rt179,rt671,rt179,rt179,(112154892,2407663),(112610046,2396804),rt957,rt958],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt4,rt4,rt2,rt7,rt4,rt2,rt4,rt7,rt4,rt0,rt7,rt7,rt0,rt4,rt0,rt7,rt6,rt0,rt1,(110633837,2443953),(74863910,3670452),rt2,(121579362,2212576),rt959,rt83] [rt5,rt5,rt5,rt5,rt5,rt5,rt269,rt269,rt2,rt8,rt672,rt29,rt29,rt29,rt672,rt29,rt29,rt29,rt672,rt29,(93310394,2919808),(112176340,2407151),(113178160,2383250),rt959,rt83],
quote90 11937 96748332960 5420402484 157765465 1675411 0 0 0 0 0 0 [rt4,rt6,rt7,rt2,rt0,rt2,rt1,rt4,rt2,rt0,rt1,rt1,rt6,rt1,rt2,rt0,rt6,rt6,rt4,(115427982,2330756),(78175703,3513257),(200020932,1285376),(123543937,2174832),rt960,rt961] [rt35,rt35,rt35,rt35,rt35,rt35,rt415,rt415,rt1,rt0,rt673,rt180,rt180,rt180,rt673,rt180,rt180,rt180,rt673,rt180,rt180,(113478265,2376090),(115006982,2339617),rt960,rt961],
quote90 11937 104820427549 2798229275 189118820 1375728 0 0 0 0 0 0 [rt3,rt2,rt3,rt1,rt3,rt0,rt3,rt1,rt3,rt0,rt3,rt2,rt1,rt0,rt0,rt1,rt1,rt0,rt3,(124133149,2163512),(86030786,3177862),rt1,(128203617,2085310),(130674323,2044226),(136520367,1956136)] [rt273,rt273,rt273,rt273,rt273,rt273,rt1004,rt1004,rt3,rt3,rt674,rt181,rt181,rt181,rt674,rt181,rt181,rt181,rt674,rt181,rt181,(115842288,2322797),(119344676,2255509),(130674323,2044226),(136520367,1956136)],
quote90 11937 93314637156 6098959142 135210282 1975877 0 0 0 0 0 0 [rt2,rt7,rt2,rt6,rt8,rt4,rt0,rt2,rt4,rt1,rt4,rt0,rt1,rt2,rt4,rt6,rt0,rt4,rt1,(110019786,2458603),(74037260,3714874),(196046306,1318316),(121088989,2221997),rt962,rt963] [rt274,rt274,rt274,rt274,rt274,rt274,rt270,rt270,rt4,rt4,rt675,rt182,rt182,rt182,rt675,rt182,rt182,rt182,rt675,rt182,rt182,(112009585,2411130),(112721672,2394141),rt962,rt963],
quote90 11937 94170156934 6047193544 142849641 1860765 0 0 0 0 0 0 [rt0,rt1,rt0,rt3,rt2,rt964,rt1,rt1,rt3,rt11,rt0,rt1,rt0,rt1,rt3,rt0,rt4,rt0,rt0,(111286647,2428378),(76218315,3606165),(198141025,1300956),(122382803,2197140),(129141999,2067316),(135472052,1971933)] [rt8,rt8,rt8,rt8,rt8,rt8,rt1005,rt1005,rt0,rt3,rt676,rt183,rt183,rt183,rt676,rt183,rt183,rt183,rt676,rt183,rt183,(112353621,2402922),(113926083,2365406),(129141999,2067316),(135472052,1971933)],
quote90 11937 96175826468 3770486125 148390884 1782532 0 0 0 0 0 0 [rt3,rt4,rt11,rt3,rt3,rt4,rt11,rt3,rt3,rt4,rt0,rt0,rt1,rt2,rt0,rt0,rt1,rt2,rt0,(114762394,2345453),(76097672,3611891),(198025158,1301916),(122311237,2198515),(129123160,2067643),(135459163,1972127)] [rt30,rt30,rt30,rt30,rt30,rt30,rt431,rt431,rt3,rt3,(128320030,2083073),rt439,rt439,rt439,(128320030,2083073),rt439,rt439,rt439,(128320030,2083073),rt439,rt439,(113297514,2380402),(113859462,2366995),(129123160,2067643),(135459163,1972127)],
quote90 11937 93088089053 2959799032 131178877 2036624 0 0 0 0 0 0 [rt3,rt3,rt1,rt871,rt1,rt2,rt1,rt1,rt3,rt0,rt0,rt0,rt0,rt0,rt2,rt1,rt1,rt2,rt2,(108700354,2490082),(73407065,3749297),(195441056,1323332),(120715153,2229179),rt967,rt968] [rt43,rt43,rt43,rt43,rt43,rt43,rt653,rt653,rt1,rt1,rt677,rt184,rt184,rt184,rt677,rt184,rt184,rt184,rt677,rt184,rt184,(111651273,2419678),(112373669,2402443),rt967,rt968],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt4,rt0,rt11,rt4,rt2,rt4,rt0,rt0,rt0,rt0,rt3,rt4,rt2,rt2,rt0,rt0,rt1,rt1,rt1,(114871507,2342850),(76156346,3609106),(198081509,1301449),(122346042,2197846),rt969,rt970] [rt19,rt19,rt19,rt19,rt19,rt19,rt271,rt271,rt1,rt1,rt678,rt185,rt185,rt185,rt678,rt185,rt185,rt185,rt678,rt185,rt185,(113327145,2379695),(113891863,2366222),rt969,rt970]]
private theorem success : checkAll pk1_26_26_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541517118816304,34012512829753632,29368508789557144,41597179814693064,24201180831219540,37921866969793800,36128863499857984,43607224952630832⟩,⟨15541515820928516,30614331617752268,24943870157032288,36552833766797776,21340397771198540,33817425462869752,29877888186702120,38891063691315056⟩,⟨11210371086526736,23624107965578640,21625391954119616,28954003993396208,19330118493170068,26970232234483420,25048377845391320,31408381176893560⟩,⟨11210366988895460,22339173208536728,21625387856488340,28195424263629288,18926062999782120,26179409346084620,25048373747760044,30750060944948892⟩,⟨9013096270766700,20923567996568332,20678564139574836,26774598644077360,17382720399042490,24814605360455696,24067785259359164,29303914668849276⟩,⟨9013095582516068,20923567308317700,18345469877562576,25604391826324920,16431626059851426,24372441335399684,22232441857967616,28087681631125036⟩,⟨6688219750897819,18707040245697352,18345465580057776,24253511919521300,15522000647064144,22572537247662704,21933439715816276,26786908691199932⟩,⟨6688219411027687,18707039905827220,16888309511542650,23560202620423172,14785851899180152,22250412157628792,20778367827284672,26035119479182272⟩,⟨1788366949995706,17631674442220038,15431150440030974,22703017263159412,11539277496800008,21276041298339912,18973287190201236,24886437006941936⟩,⟨1788366599280822,15846512683930582,15431150089316090,21883651636599072,11539277146085124,20178940800972644,18973286839486352,24220166254340776⟩,⟨1788366430692022,15846512515341782,15431149920727290,21883651468010272,11539276977496324,20178940632383844,18973286670897552,24220166085751976⟩,⟨1788363801151406,14105977513415956,15431147291186674,21084767694520332,11539274347955708,19109265359857148,18973284041356936,23570549814372240⟩,⟨1788360375928822,14105974088193372,13157346617624880,19921632572447020,10816981252599472,18738648020083368,17395246972201362,22611786653573676⟩,⟨1788359965271324,9062892701137706,8609751710288959,13916474827757270,7205532491273714,12922370983663472,12302264848337448,16656845952016444⟩,⟨2145291966,4824751844315884,3816176180378987,8640925879402905,4790484524662235,9666991828705802,8606658559749257,13483165863792822⟩]
private theorem credit : claim92 pk1_26_26_18_0 mn introIndices startCap (flat92 44803269899890872) qs92 = true := by decide +kernel
private theorem amount : price pk1_26_26_18_0 lg 44803269899890872 ≤ 84550729414456734 := by decide +kernel
theorem cert : Cert pk1_26_26_18_0 vx1 84550729414456734 := approve _ lg mn tickets _ success 44803269899890872 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_26_26_18_0 84550729414456734 ≤ 88251939001898730 := by decide +kernel
end pk1_26_26_18_0_v
namespace pk1_26_26_24_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![624884060127,108455901454,29999878528,437015400],
vx0,
![1114570373840,39659851886,0,0],
![0,0,0,572699959],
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
![0,564344343777,7698862242,2688953811],
![6385792909612,0,103318558422,0],
![0,7904524328,6245052211,0],
![33804119729130,587415397897,42541503752,0],
![23136688578751,131178895740,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732029593,111149038616,21550214542,395586230]
  | some i => match i.val with
    | 1 => ![339162323400,51041100438,8669967003,546762873]
    | 3 => ![738978235259,59395480719,13236652540,259662526]
    | 4 => ![579802635719,54741731620,11418553598,328538437]
    | 5 => ![1415603831337,104247273426,16169001792,534985341]
    | 7 => ![1415603831337,104247273426,16169001792,534985341]
    | 9 => ![1444405165540,113142642429,18970357760,523583716]
    | 10 => ![1415603831337,104247273426,16169001762,534985341]
    | 12 => ![1462537795540,113606954189,19249248786,516406044]
    | 13 => ![1415603831337,104247273426,16578821642,534985341]
    | 15 => ![1580584617381,115727916946,20523160285,476441484]
    | 16 => ![2242211764341,121559834803,23542372774,359618838]
    | 17 => ![1415603831337,104247273426,16169001762,534985341]
    | 18 => ![1503772466540,110155281841,17176061635,505774616]
    | 23 => ![1701400457540,113913504801,19433361295,441215106]
    | 24 => ![1537289599540,110792638863,17558891935,494669376]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187291983,1390868),(151041910,1752239),rt2,rt918,rt919,rt920,rt1,rt921,rt0,rt1,(202909654,1261435),rt0,rt2,rt4,rt0,rt2,rt1,rt2,rt4,(92622260,2943656),(48790017,5709005),(163776082,1606729),(101157122,2684361),rt145,rt83] [rt84,rt84,rt84,rt84,rt84,rt84,rt305,rt305,rt1006,rt1006,rt679,rt63,rt63,rt63,rt679,rt63,rt63,rt63,rt679,rt63,rt63,rt680,rt680,rt145,rt83],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt2,rt926,rt2,rt1,rt927,rt928,rt3,rt1,rt2,rt0,rt1,rt1,rt0,rt0,rt1,rt1,rt4,rt2,rt2,(103367402,2620248),(56411946,4919617),(171096304,1525090),(105678494,2562178),rt263,rt264] [rt86,rt86,rt86,rt86,rt86,rt86,rt306,rt306,rt1007,rt1007,rt681,rt235,rt235,rt235,rt681,rt235,rt235,rt235,rt681,rt235,(92507973,2947617),rt1008,rt1008,rt263,rt264],
quote90 11937 54740946090 8045946900 169532929 1540946 169532929 1540946 119793929 2246877 98005851 2775768 [(242263714,1039022),rt4,rt0,rt2,rt2,rt929,rt2,rt930,rt1,rt0,rt1,rt0,rt0,rt2,rt1,rt0,rt4,rt0,rt2,(99089522,2744334),(53377487,5206489),(168181961,1556384),(103878436,2605425),rt931,rt932] [rt87,rt87,rt87,rt87,rt87,rt87,rt407,rt407,rt1009,rt1009,rt682,rt236,rt236,rt236,rt682,rt236,rt236,rt236,rt682,rt236,(87531870,3120074),(96700378,2813635),(96700378,2813635),rt931,rt932],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt1,rt4,rt7,rt4,rt6,rt45,rt0,rt4,rt6,rt1,rt7,rt0,rt4,rt0,rt7,rt2,rt6,rt6,rt2,rt440,rt315,(174683275,1495363),rt875,rt140,rt141] [rt5,rt5,rt5,rt5,rt5,rt5,rt46,rt46,rt4,rt6,rt67,rt10,rt10,rt10,rt67,rt10,rt10,rt10,rt67,rt10,rt316,rt317,rt317,rt140,rt141],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt3,rt1,rt0,rt1,rt2,rt45,rt0,rt2,rt4,rt0,rt0,rt3,rt0,rt3,rt1,rt0,rt1,rt0,rt1,rt440,rt315,(174683275,1495363),rt875,rt140,rt141] [rt5,rt5,rt5,rt5,rt5,rt5,rt46,rt46,rt683,rt683,rt67,rt10,rt10,rt10,rt67,rt10,rt10,rt10,rt67,rt10,rt316,rt317,rt317,rt140,rt141],
quote90 11937 113141829741 5032457626 160765673 1641128 0 0 0 0 0 0 [rt11,rt0,rt2,rt0,rt0,rt0,rt2,rt0,rt2,rt1,rt2,rt0,rt0,rt0,rt3,rt2,rt1,rt0,rt3,(115224039,2334675),(60695811,4562727),(175210597,1490993),(108219708,2501549),(129123193,2067643),(135459186,1972127)] [rt275,rt275,rt275,rt275,rt275,rt275,rt1010,rt1010,(204303101,1253522),(204303101,1253522),rt684,rt186,rt186,rt186,rt684,rt186,rt186,rt186,rt684,rt186,rt186,(100741666,2696411),(100741666,2696411),(129123193,2067643),(135459186,1972127)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt6,rt0,rt0,rt1,rt4,rt10,rt2,rt2,rt0,rt6,rt0,rt7,rt2,rt2,rt2,rt2,rt0,rt3,rt0,rt440,rt315,rt0,rt875,rt140,rt141] [rt5,rt5,rt5,rt5,rt5,rt5,rt46,rt46,rt0,rt0,rt67,rt10,rt10,rt10,rt67,rt10,rt10,rt10,rt67,rt10,rt316,rt317,rt317,rt140,rt141],
quote90 11937 113606161161 4833751942 163129156 1614121 0 0 0 0 0 0 [rt0,rt2,rt1,rt0,rt0,(194436795,1331655),rt0,rt1,rt0,rt0,rt3,rt0,rt1,rt0,rt0,rt0,rt0,rt1,rt0,(115880253,2322067),(61041481,4535382),(175542584,1488242),(108424762,2496657),(129177173,2066786),(135496116,1971570)] [rt276,rt276,rt276,rt276,rt276,rt276,rt1011,rt1011,rt2,rt0,rt685,rt187,rt187,rt187,rt685,rt187,rt187,rt187,rt685,rt187,rt187,(100932550,2690875),(100932550,2690875),(129177173,2066786),(135496116,1971570)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt2,rt6,rt8,rt6,rt4,rt2,rt10,rt4,rt2,rt1,rt4,rt7,rt2,rt8,rt1,rt4,rt4,rt4,rt1,(109596895,2468692),rt315,(174683275,1495363),rt875,rt140,rt141] [rt5,rt5,rt5,rt5,rt5,rt5,rt46,rt46,rt0,rt0,rt67,rt10,rt10,rt10,rt67,rt10,rt10,rt10,rt67,rt10,rt316,rt317,rt317,rt140,rt141],
quote90 11937 115727121932 4689028080 173925015 1501647 0 0 0 0 0 0 [rt4,rt4,rt7,rt4,rt4,rt1,rt1,rt6,rt1,rt1,rt0,rt0,rt4,rt0,rt4,rt1,rt6,rt7,rt8,(118877692,2264480),(63291880,4370632),(177703902,1470330),(109759711,2464808),rt936,rt937] [rt88,rt88,rt88,rt88,rt88,rt88,rt409,rt409,rt4,rt2,rt686,rt237,rt237,rt237,rt686,rt237,rt237,rt237,rt686,rt237,(103790135,2607986),(102175254,2654828),(102175254,2654828),rt936,rt937],
quote90 11937 121558974822 1799853002 199511562 1289597 0 0 0 0 0 0 [rt3,rt2,rt1,rt0,rt1,(237801683,1064235),rt1,rt3,rt4,rt4,rt3,rt0,rt0,rt1,rt1,rt0,rt2,rt4,rt2,(125981721,2127997),(75904873,3621043),(189817623,1369936),(117241811,2295909),rt938,rt939] [rt89,rt89,rt89,rt89,rt89,rt89,rt410,rt410,(255497053,974547),rt1,rt687,rt238,rt238,rt238,rt687,rt238,rt238,rt238,rt687,rt238,(124473742,2156968),(105149888,2574789),(109140337,2479585),rt938,rt939],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt2,rt6,rt4,rt7,rt6,rt4,rt2,rt0,rt2,rt1,rt1,rt0,rt0,rt2,rt2,rt7,rt4,rt1,rt1,rt440,rt315,rt0,rt875,rt140,rt141] [rt5,rt5,rt5,rt5,rt5,rt5,rt46,rt46,rt0,rt0,rt67,rt10,rt10,rt10,rt67,rt10,rt10,rt10,rt67,rt10,rt316,rt317,rt317,rt140,rt141],
quote90 11937 110154469069 5516517048 145559769 1819928 0 0 0 0 0 0 [rt0,rt1,rt2,rt1,rt0,rt0,rt3,rt2,rt1,rt3,rt4,rt1,rt2,rt1,rt11,rt3,rt1,rt0,rt2,(111002164,2435165),(61827566,4473785),(176297552,1481985),(108891072,2485532),(129299929,2064936),(135580097,1970305)] [rt688,rt688,rt688,rt688,rt688,rt688,(68427943,4032232),(68427943,4032232),rt1,(208112606,1231996),(104257003,2596092),rt555,rt555,rt555,(104257003,2596092),rt555,rt555,rt555,(104257003,2596092),rt555,(101388859,2677639),(101081958,2686541),(101366638,2678283),(129299929,2064936),(135580097,1970305)],
quote90 11937 113912693064 2792884837 164689428 1596292 0 0 0 0 0 0 [rt1,rt0,rt3,rt0,rt1,rt556,rt2,rt3,rt2,rt2,rt0,rt0,rt0,rt0,rt2,rt1,rt0,rt1,rt0,(116313458,2313745),(65595064,4208671),(179915918,1451997),(111125973,2432211),rt941,rt942] [rt12,rt12,rt12,rt12,rt12,rt12,rt411,rt411,rt1,(220794065,1160338),rt689,rt239,rt239,rt239,rt689,rt239,rt239,rt239,rt689,rt239,(107567047,2517120),(102524322,2644703),(103447107,2617936),rt941,rt942],
quote90 11937 110791850779 1806377988 148804093 1777810 0 0 0 0 0 0 [rt1,(283207871,877117),rt3,rt3,rt165,rt557,rt1,rt3,rt1,rt0,rt1,rt2,rt1,rt4,rt0,rt3,rt0,rt0,rt2,(111902941,2413674),(62466521,4428774),(176911215,1476899),(109270103,2476489),rt943,rt944] [rt13,rt13,rt13,rt13,rt13,rt13,rt412,rt412,(210263337,1219844),rt1,rt690,rt240,rt240,rt240,rt690,rt240,rt240,rt240,rt690,rt240,(102436659,2647246),(101326578,2679445),(101719478,2668049),rt943,rt944],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt3,rt0,rt0,rt0,rt0,rt0,rt0,rt1,rt0,rt0,(265722092,938596),rt1,rt1,rt0,rt0,rt2,rt0,rt0,rt4,(121294290,2218052),(69128153,3988622),(183309153,1423876),(113221822,2382208),rt945,rt946] [rt14,rt14,rt14,rt14,rt14,rt14,rt413,rt413,(232686501,1093139),rt1,rt691,rt241,rt241,rt241,rt691,rt241,rt241,rt241,rt691,rt241,(113360836,2378891),(103509253,2616133),(105398131,2568867),rt945,rt946]]
private theorem success : checkAll pk1_26_26_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23199463661308720,41670459372246048,37026455332049560,49255126357185480,31859127373711956,45579813512286216,43786810042350400,51265171495123256⟩,⟨23199463370979428,38272279167803184,32601817707083200,44210781316848688,28998345321249452,41475373012920656,37535835736753024,46549011241365952⟩,⟨22189354872319364,29532211718432336,29283339573371048,36611951612647648,26988066112421488,34628179853734848,32706325464642748,39066328796144992⟩,⟨15836419042693624,28772149586768328,29283327536304696,35853363943445644,25248555862135560,33837349025900972,32706313427576396,38408000624765248⟩,⟨13440430742546148,27126691636960952,28060868536644652,34300274015830912,23446767946942916,32171549063261652,31592940363007104,36934482773549504⟩,⟨12469378459884760,27126691343075972,25136780683939988,32865557246171960,22309683879831048,31598269516387968,29415191392503700,35627766363580264⟩,⟨11073231654560574,24398972455087960,25136768005155672,31427229646613532,21270491962644028,29448841154848792,29086070197676020,34237419363957452⟩,⟨11073230851121510,24398971651648896,23378825157892220,30548696694233772,20420719466864676,29028017959762992,27714930701777480,33381333818534304⟩,⟨6347437687182925,23366646438665088,21620868596852912,29492755395985032,16930797766596884,27843462827394616,25644673391869588,32055728935484796⟩,⟨6347437041195529,21448988468567024,21620867950865516,28605781589532044,16930797120609488,26613866118218744,25644672745882192,31333355833878784⟩,⟨6347436728500369,21448988155871864,21620867638170356,28605781276836884,16930796807914328,26613865805523584,25644672433187032,31333355521183624⟩,⟨5837378586680728,19579259405655868,21620854778962256,27740969586174832,16815050035850474,25414996784706720,25644659573978932,30629029517747372⟩,⟨5837373214064132,19579254033039272,18990270040965404,25208957065067220,16001883815147230,24982714569197468,23789142791621752,29509697244723836⟩,⟨5837372745108284,12737222219949734,13729110841249048,19178959465721280,11936079105758142,18364687356277316,17896187575745274,22565301787876472⟩,⟨1197367052,5576551295626340,5849123284398591,11425673382657878,7409200504592812,13046436006765828,13258322591624352,18895558093797368⟩]
private theorem credit : claim92 pk1_26_26_24_0 mn introIndices startCap (flat92 52461216999778048) qs92 = true := by decide +kernel
private theorem amount : price pk1_26_26_24_0 lg 52461216999778048 ≤ 92241819433689832 := by decide +kernel
theorem cert : Cert pk1_26_26_24_0 vx1 92241819433689832 := approve _ lg mn tickets _ success 52461216999778048 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_26_26_24_0 92241819433689832 ≤ 96143916608955608 := by decide +kernel
end pk1_26_26_24_0_v
namespace pk1_26_26_2_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![868551194827,192283673232,7310043054,466950977],
![0,0,23130535717,0],
![1151813960175,0,0,0],
vx0,
![754609104372,0,0,475776393],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,651563857106,0,2160486258],
![10720008605993,0,137435391856,0],
![0,2163426095,30962751828,0],
![30506618134902,475628066678,0,0],
![22856032845581,117319891971,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883090494,96252015532,18379831417,466973218]
  | some i => match i.val with
    | 1 => ![339162333660,51041093886,8669967105,546762948]
    | 3 => ![693581342800,59423138920,14009949305,259446018]
    | 4 => ![554279421711,53828834459,11911107630,328445965]
    | 5 => ![1073148563150,92916315791,16168998030,534985061]
    | 7 => ![1082221261150,92916315791,16168997992,534985061]
    | 9 => ![1097007235150,93365761710,16528474467,522526396]
    | 10 => ![1073148563150,92916315791,16168997992,534985061]
    | 12 => ![1098120823150,93386743380,16545254317,521944917]
    | 13 => ![1152087124150,92916402718,16578821667,534985061]
    | 15 => ![1325810555781,98936610604,18616333292,460707708]
    | 16 => ![1737856714989,107389891432,22316029646,380873284]
    | 17 => ![1108724459150,93315455692,16317849992,529825998]
    | 18 => ![1223133842150,94170969690,16856265960,511166080]
    | 23 => ![1243640457150,96854138860,17896295752,480998462]
    | 24 => ![1075666902150,93088876484,15757091412,549260394]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt947,rt864,(174978597,1492916),rt636,rt637,rt638,rt1,(177933913,1468423),rt4,rt2,(202909706,1261435),rt2,rt0,rt1,rt1,rt1,rt0,rt2,rt0,(92622284,2943656),(64192093,4307217),rt3,rt420,rt116,rt142] [rt9,rt9,rt9,rt9,rt9,rt9,rt265,rt265,rt1,(221148754,1158334),rt665,rt63,rt63,rt63,rt665,rt63,rt63,rt63,rt665,rt63,rt63,rt85,rt85,rt116,rt142],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt2,rt948,rt2,rt1,rt639,rt640,rt3,rt865,rt2,rt1,rt0,rt1,rt0,rt2,rt0,rt3,rt2,rt0,rt2,(105186948,2573905),(70948591,3883585),(264412609,943200),rt971,rt421,rt422] [rt55,rt55,rt55,rt55,rt55,rt55,rt266,rt266,rt3,rt3,rt666,rt176,rt176,rt176,rt666,rt176,rt176,rt176,rt666,rt176,rt176,rt423,rt423,rt421,rt422],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt972,(196210464,1316955),rt1,(184318917,1415507),rt872,rt644,rt0,rt866,rt0,rt1,(219616616,1166992),rt4,rt0,rt1,rt0,rt3,rt1,rt0,rt0,(100248497,2710717),(68292998,4040637),rt3,rt973,rt424,rt425] [rt56,rt56,rt56,rt56,rt56,rt56,rt267,rt267,(239357409,1055444),(239357409,1055444),rt667,rt177,rt177,rt177,rt667,rt177,rt177,rt177,rt667,rt177,rt177,rt426,rt426,rt424,rt425],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt0,rt2,rt6,rt6,rt10,rt82,rt1,rt8,rt6,rt0,rt1,rt0,rt6,rt0,rt6,rt6,rt4,rt4,rt4,rt668,rt1002,rt3,rt974,rt427,rt428] [rt5,rt5,rt5,rt5,rt5,rt5,rt90,rt90,rt0,rt0,rt272,rt29,rt29,rt29,rt272,rt29,rt29,rt29,rt272,rt29,rt1003,rt429,rt429,rt427,rt428],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt1,rt4,rt1,rt2,rt0,rt0,rt2,rt1,rt1,rt11,rt1,rt0,rt2,rt1,rt0,rt2,rt0,rt668,(73532014,3742472),rt3,(164848282,1594477),rt975,rt976] [rt5,rt5,rt5,rt5,rt5,rt5,rt268,rt268,rt0,rt4,rt669,rt29,rt29,rt29,rt669,rt29,rt29,rt29,rt669,rt29,(91650320,2977341),rt977,rt977,rt975,rt976],
quote90 11937 93364977043 5753658008 133781347 1997409 0 0 0 0 0 0 [rt1,rt1,rt0,rt0,rt2,rt543,rt2,rt0,rt1,rt3,rt1,rt1,rt0,rt1,rt3,rt0,rt1,rt0,rt1,(110515373,2446779),(73813887,3727075),rt1,(165015491,1592566),rt978,rt979] [rt41,rt41,rt41,rt41,rt41,rt41,rt309,rt309,rt1,rt2,rt670,rt178,rt178,rt178,rt670,rt178,rt178,rt178,rt670,rt178,rt178,rt980,rt980,rt978,rt979],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt2,rt0,rt3,rt0,rt1,rt6,rt2,rt2,rt1,rt4,rt0,rt7,rt4,rt0,rt4,rt4,rt4,rt0,rt2,rt668,rt1002,rt1,rt974,rt427,rt428] [rt5,rt5,rt5,rt5,rt5,rt5,rt90,rt90,rt1,rt0,rt272,rt29,rt29,rt29,rt272,rt29,rt29,rt29,rt272,rt29,rt1003,rt429,rt429,rt427,rt428],
quote90 11937 93385957731 5602196923 133917164 1995362 0 0 0 0 0 0 [rt2,rt1,rt0,rt1,rt1,rt981,rt0,rt2,rt4,rt4,(242194978,1039410),rt1,rt3,rt0,rt1,rt0,rt2,rt1,rt0,(110554855,2445837),(73835118,3725915),rt1,(165028085,1592422),rt982,rt983] [rt42,rt42,rt42,rt42,rt42,rt42,rt310,rt310,rt0,rt2,rt671,rt179,rt179,rt179,rt671,rt179,rt179,rt179,rt671,rt179,rt179,rt984,rt984,rt982,rt983],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt0,rt4,rt4,rt4,rt2,rt114,rt4,rt2,rt7,rt2,rt4,rt7,rt2,rt7,rt1,rt6,rt7,rt1,rt1,(110633837,2443953),(74863910,3670452),rt0,(165638370,1585449),rt985,rt986] [rt5,rt5,rt5,rt5,rt5,rt5,rt269,rt269,rt6,rt6,rt672,rt29,rt29,rt29,rt672,rt29,rt29,rt29,rt672,rt29,(93310394,2919808),(116948523,2301544),(117460342,2291710),rt985,rt986],
quote90 11937 98935777976 5336106204 157765465 1675411 0 0 0 0 0 0 [rt6,rt6,rt6,rt6,rt0,(188043709,1384638),rt0,rt2,rt1,rt4,rt0,rt2,rt6,rt1,rt4,rt0,rt2,rt2,rt4,(115427982,2330756),(78175703,3513257),rt1,(167602945,1563000),rt987,rt988] [rt35,rt35,rt35,rt35,rt35,rt35,rt415,rt415,rt0,rt2,rt673,rt180,rt180,rt180,rt673,rt180,rt180,rt180,rt673,rt180,rt180,rt989,rt989,rt987,rt988],
quote90 11937 107389108428 2645019442 189118820 1375728 0 0 0 0 0 0 [rt3,rt2,rt1,rt1,rt3,rt1,rt3,rt1,rt3,rt0,rt3,rt0,rt0,rt0,rt0,rt1,rt4,rt0,rt3,(124133149,2163512),(86030786,3177862),rt3,(172262626,1515424),(136165810,1961479),(139705682,1908139)] [rt273,rt273,rt273,rt273,rt273,rt273,rt1004,rt1004,rt3,(296385370,830786),rt674,rt181,rt181,rt181,rt674,rt181,rt181,rt181,rt674,rt181,rt181,(121528354,2213555),(122157849,2201462),(136165810,1961479),(139705682,1908139)],
quote90 11937 93314637156 6098959142 135210282 1975877 0 0 0 0 0 0 [rt1,rt2,rt2,rt7,rt7,(164826704,1594723),rt0,rt2,rt4,rt0,rt6,rt2,rt0,rt0,rt0,rt6,rt4,rt1,rt0,(110019786,2458603),(74037260,3714874),rt4,(165147997,1591052),rt990,rt991] [rt274,rt274,rt274,rt274,rt274,rt274,rt270,rt270,rt6,rt6,rt675,rt182,rt182,rt182,rt675,rt182,rt182,rt182,rt675,rt182,rt182,(117074818,2299117),(117112601,2298391),rt990,rt991],
quote90 11937 94170156934 6047193544 142849641 1860765 0 0 0 0 0 0 [rt1,rt1,rt0,rt3,rt1,rt964,rt3,rt2,rt3,rt3,rt0,rt3,rt4,rt3,rt1,rt3,rt2,rt4,rt2,(111286647,2428378),(76218315,3606165),(269473736,925406),(166441811,1576268),(134633486,1984568),(138657367,1923935)] [rt8,rt8,rt8,rt8,rt8,rt8,rt1005,rt1005,rt3,rt3,rt676,rt183,rt183,rt183,rt676,rt183,rt183,rt183,rt676,rt183,rt183,(117345527,2293916),(118030092,2280764),(134633486,1984568),(138657367,1923935)],
quote90 11937 96853293348 3733146244 151663452 1745137 0 0 0 0 0 0 [rt1,rt4,rt3,rt1,(245154692,1022686),(180770602,1444914),rt1,rt3,rt0,rt1,(249159109,1000059),rt4,rt2,rt4,rt0,rt1,rt1,rt0,rt0,(113733776,2369994),(76609244,3587610),rt1,(166673713,1573618),(134694534,1983649),(138699132,1923306)] [rt147,rt147,rt147,rt147,rt147,rt147,rt966,rt966,(271555407,918086),rt3,(129182671,2066703),rt441,rt441,rt441,(129182671,2066703),rt441,rt441,rt441,(129182671,2066703),rt441,rt441,(118194542,2277605),(118194542,2277605),(134694534,1983649),(138699132,1923306)],
quote90 11937 93088089053 2959799032 131178877 2036624 0 0 0 0 0 0 [rt1,rt3,(308962517,786565),rt871,(215850524,1188272),rt1012,rt1,rt1,rt3,rt0,rt2,rt1,rt2,rt2,rt0,rt1,rt0,rt1,rt2,(108700354,2490082),(73407065,3749297),rt3,(164774162,1595324),(134194479,1991184),(138357027,1928461)] [rt43,rt43,rt43,rt43,rt43,rt43,rt653,rt653,rt1,rt0,rt677,rt184,rt184,rt184,rt677,rt184,rt184,rt184,rt677,rt184,rt184,(116847500,2303484),(116847500,2303484),(134194479,1991184),(138357027,1928461)],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt0,rt0,rt3,rt1,rt1,rt2,rt0,rt3,rt2,rt2,(251651561,988067),rt0,rt1,rt2,rt0,rt1,rt1,rt1,rt0,(114871507,2342850),(76156346,3609106),rt0,(166405051,1576688),rt993,rt994] [rt19,rt19,rt19,rt19,rt19,rt19,rt271,rt271,rt1,rt3,rt678,rt185,rt185,rt185,rt678,rt185,rt185,rt185,rt678,rt185,rt185,rt995,rt995,rt993,rt994]]
private theorem success : checkAll pk1_26_26_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541527167282638,34012522878219968,29368518838023480,41597189863159408,24201190879685880,37921877018260128,36128873548324320,43607235001097168⟩,⟨15541525869065238,30614341665888992,24943880205169008,36552843814934496,21340407819335264,33817435511006476,29877898234838840,38891073739451776⟩,⟨11210381134576260,23624118013628160,21625402002169144,28954014041445732,19330128541219588,26970242282532940,25048387893440848,31408391224943088⟩,⟨11210377036875992,22339183256517256,21625397904468876,28195434311609820,18926073047762652,26179419394065148,25048383795740580,30750070992929432⟩,⟨9013106318674082,20923578044475704,20678574187482220,26774608691984724,17382730446949868,24814615408363068,24067795307266544,29303924716756652⟩,⟨9013105644715222,20923577370516844,18345479939761732,25604401888524060,16431636122050578,24372451397598828,22232451920166776,28087691693324184⟩,⟨6688229813024498,18707050307824020,18345475642184456,24253521981647968,15522010709190828,22572547309789372,21933449777942960,26786918753326608⟩,⟨6688229493958478,18707049988758000,16888319594473438,23560212703353952,14785861982110946,22250422240559572,20778377910215468,26035129562113056⟩,⟨1788368776640720,17631676268865070,15431152266676018,22703019089804448,11539279323445044,21276043124984944,18973289016846284,24886438833586968⟩,⟨1788368425948496,15846514510598270,15431151915983794,21883653463266764,11539278972752820,20178942627640336,18973288666154060,24220168081008472⟩,⟨1788368249293016,15846514333942790,15431151739328314,21883653286611284,11539278796097340,20178942450984856,18973288489498580,24220167904352992⟩,⟨1788364039738104,14105977752002670,15431147529773402,21084767933107056,11539274586542428,19109265598443872,18973284279943668,23570550052958960⟩,⟨1788360614441352,14105974326705918,13157346856137434,19921632810959572,10816981491112024,18738648258595920,17395247210713922,22611786892086228⟩,⟨1788360228583054,9062892964449444,8609751973600704,13916475091069020,7205532754585458,12922371246975220,12302265111649200,16656846215328198⟩,⟨2408152744,4824752107176662,3816176443239765,8640926142263683,4790484787523013,9666992091566580,8606658822610035,13483166126653600⟩]
private theorem credit : claim92 pk1_26_26_2_0 mn introIndices startCap (flat92 44803279747249592) qs92 = true := by decide +kernel
private theorem amount : price pk1_26_26_2_0 lg 44803279747249592 ≤ 85161799783866710 := by decide +kernel
theorem cert : Cert pk1_26_26_2_0 vx1 85161799783866710 := approve _ lg mn tickets _ success 44803279747249592 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_26_26_2_0 85161799783866710 ≤ 88863009371308706 := by decide +kernel
end pk1_26_26_2_0_v
namespace pk1_26_26_8_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![624884060127,108455901454,12292788135,437015400],
![0,0,9643330330,572699959],
![1114570373840,0,0,0],
vx0,
![0,0,8063760064,0],
![0,39659851886,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,89173204986,7698862242,2354961994],
![10390715964160,575575439628,119137027792,0],
![0,0,39950150987,0],
![31297819838112,626094517128,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732028701,111149075304,21550214506,395586230]
  | some i => match i.val with
    | 1 => ![339162358799,51041109132,8669967002,546762873]
    | 3 => ![738978242015,59395480719,13236652540,259662526]
    | 4 => ![579802651733,54741731620,11418553598,328538437]
    | 5 => ![1415603877291,104247135288,16169001792,534985813]
    | 7 => vx22
    | 9 => ![1444405165540,113142642429,18970357759,526361098]
    | 10 => vx22
    | 12 => ![1462537795540,113606954189,19249248726,520932113]
    | 13 => ![1415603877291,104247135288,16578821642,534985813]
    | 15 => ![1580584617381,115727916946,20523160284,485586588]
    | 16 => ![2242211764341,121559786347,23542373370,359618838]
    | 17 => vx22
    | 18 => ![1503213795261,110144650739,17169679934,508753283]
    | 23 => ![1701400457540,113913504801,19433360967,449410048]
    | 24 => ![1537289599540,110792638863,17558891292,498549483]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,(151041910,1752239),rt0,rt918,rt919,rt920,rt0,rt0,rt0,rt3,(202909654,1261435),rt1,rt0,rt11,rt1,rt0,rt4,rt1,rt1,(92622260,2943656),(48790017,5709005),rt874,rt544,rt81,rt58] [rt84,rt84,rt84,rt84,rt84,rt84,rt305,rt305,rt1006,rt1006,rt679,rt63,rt63,rt63,rt679,rt63,rt63,rt63,rt679,rt63,rt63,rt234,rt234,rt81,rt58],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt2,rt926,rt2,(211080056,1215229),rt927,rt928,rt11,rt1,rt2,rt4,rt1,rt1,rt2,rt2,rt2,rt3,rt1,rt1,rt0,(103367402,2620248),(56411946,4919617),(244422370,1026824),(150968709,1753076),rt692,rt693] [rt86,rt86,rt86,rt86,rt86,rt86,rt306,rt306,rt1007,rt1007,rt681,rt235,rt235,rt235,rt681,rt235,rt235,rt235,rt681,rt235,(92507973,2947617),rt1013,rt1013,rt692,rt693],
quote90 11937 54740946090 8045946900 169532929 1540946 169532929 1540946 119793929 2246877 98005851 2775768 [(242263714,1039022),rt2,rt4,(183533102,1422020),(165934042,1582070),rt929,rt0,rt930,rt2,rt0,rt1,rt0,rt2,rt2,rt1,rt2,rt0,rt2,rt2,(99089522,2744334),(53377487,5206489),(241508027,1043292),(149168650,1773645),(132441740,2017594),(137266067,1944900)] [rt87,rt87,rt87,rt87,rt87,rt87,rt407,rt407,rt1009,rt1009,rt682,rt236,rt236,rt236,rt682,rt236,rt236,rt236,rt682,rt236,(87531870,3120074),(105781050,2559731),(105781050,2559731),(132441740,2017594),(137266067,1944900)],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt1,rt6,rt4,rt7,rt6,rt45,rt1,rt2,rt6,rt1,rt6,rt2,rt7,rt4,rt4,rt6,rt6,rt4,rt4,rt440,rt315,(248009341,1006555),rt876,rt318,rt442] [rt5,rt5,rt5,rt5,rt5,rt5,rt46,rt46,rt4,rt6,rt67,rt10,rt10,rt10,rt67,rt10,rt10,rt10,rt67,rt10,rt316,rt319,rt319,rt318,rt442],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt2,rt1,rt0,rt4,rt0,rt2,rt0,rt0,rt1,rt1,rt0,rt1,rt0,rt3,rt2,rt0,rt0,rt1,rt4,rt440,rt315,(248009341,1006555),rt876,rt318,rt442] [rt5,rt5,rt5,rt5,rt5,rt5,rt46,rt46,rt683,rt683,rt67,rt10,rt10,rt10,rt67,rt10,rt10,rt10,rt67,rt10,rt316,rt319,rt319,rt318,rt442],
quote90 11937 113141829741 5032457626 160765673 1641128 0 0 0 0 0 0 [rt3,rt2,rt1,rt0,rt0,(191619713,1355001),rt1,rt0,rt0,rt0,rt1,rt3,rt2,rt3,rt3,rt0,(322172569,740120),rt4,rt3,(115224039,2334675),(60695811,4562727),(248536663,1003576),(153509922,1724038),(133584576,2000374),(138047921,1933119)] [rt275,rt275,rt275,rt275,rt275,rt275,rt1010,rt1010,rt1,(204303101,1253522),rt684,rt186,rt186,rt186,rt684,rt186,rt186,rt186,rt684,rt186,rt186,(108859608,2486282),(108859608,2486282),(133584576,2000374),(138047921,1933119)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt4,rt1,rt0,rt1,rt0,rt2,rt2,rt0,rt1,rt7,rt2,rt6,rt4,rt4,rt0,rt4,rt0,rt1,rt1,rt440,rt315,rt1,rt876,rt318,rt442] [rt5,rt5,rt5,rt5,rt5,rt5,rt46,rt46,rt683,rt0,rt67,rt10,rt10,rt10,rt67,rt10,rt10,rt10,rt67,rt10,rt316,rt319,rt319,rt318,rt442],
quote90 11937 113606161161 4833751942 163129156 1614121 0 0 0 0 0 0 [rt4,rt0,rt2,rt2,rt0,rt0,rt0,rt1,rt4,rt4,rt3,rt0,rt3,rt2,rt0,rt0,rt0,rt3,rt1,(115880253,2322067),(61041481,4535382),(248868650,1001700),(153714976,1721695),(133638556,1999560),(138084851,1932562)] [rt276,rt276,rt276,rt276,rt276,rt276,rt1011,rt1011,rt0,rt1,rt685,rt187,rt187,rt187,rt685,rt187,rt187,rt187,rt685,rt187,rt187,(109005019,2482813),(109005019,2482813),(133638556,1999560),(138084851,1932562)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt2,rt7,rt6,rt4,rt0,rt114,rt4,rt8,rt6,rt1,rt4,rt4,rt1,rt2,rt0,rt8,rt4,rt2,rt0,(109596895,2468692),rt315,rt0,rt876,rt318,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt46,rt46,rt0,rt683,rt67,rt10,rt10,rt10,rt67,rt10,rt10,rt10,rt67,rt10,rt316,rt319,rt319,rt318,rt58],
quote90 11937 115727121932 4689028080 173925015 1501647 0 0 0 0 0 0 [rt4,rt6,rt6,rt6,rt2,rt0,rt2,rt7,rt1,rt1,rt2,rt3,rt6,rt1,rt4,rt2,rt2,rt4,rt2,(118877692,2264480),(63291880,4370632),rt3,(155049925,1706441),(133989981,1994265),(138325272,1928940)] [rt88,rt88,rt88,rt88,rt88,rt88,rt409,rt409,rt2,rt2,rt686,rt237,rt237,rt237,rt686,rt237,rt237,rt237,rt686,rt237,(103790135,2607986),(109951681,2460228),(109951681,2460228),(133989981,1994265),(138325272,1928940)],
quote90 11937 121558974822 1799853002 199511562 1289597 0 0 0 0 0 0 [rt1,rt1,rt3,rt1,rt4,rt1,rt0,rt3,rt1,rt0,rt3,rt0,rt2,rt0,rt4,rt2,rt2,rt1,rt2,(125981721,2127997),(75904873,3621043),(263143689,947662),(162532026,1620944),(135959637,1964586),(139672781,1908635)] [rt89,rt89,rt89,rt89,rt89,rt89,rt410,rt410,(255497053,974547),rt3,rt687,rt238,rt238,rt238,rt687,rt238,rt238,rt238,rt687,rt238,(124473742,2156968),(115257518,2334031),(115257518,2334031),(135959637,1964586),(139672781,1908635)],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt0,rt4,rt1,rt6,rt7,rt2,rt1,rt0,rt7,rt4,rt0,rt1,rt0,rt0,rt0,rt8,rt0,rt0,rt0,rt440,rt315,rt2,rt876,rt318,rt442] [rt5,rt5,rt5,rt5,rt5,rt5,rt46,rt46,rt0,rt2,rt67,rt10,rt10,rt10,rt67,rt10,rt10,rt10,rt67,rt10,rt316,rt319,rt319,rt318,rt442],
quote90 11937 110143844810 5516869772 145505691 1820743 0 0 0 0 0 0 [rt1,rt1,rt0,rt1,rt4,rt2,rt3,rt2,rt3,rt11,rt1,rt3,rt0,rt3,rt11,rt0,rt2,rt0,rt4,(110987150,2435523),(61816916,4474535),(249613389,997492),(154174968,1716439),(133759649,1997736),(138167694,1931314)] [rt694,rt694,rt694,rt694,rt694,rt694,(68409984,4033351),(68409984,4033351),(208076756,1232199),rt1,(104239043,2596520),rt558,rt558,rt558,(104239043,2596520),rt558,rt558,rt558,(104239043,2596520),rt558,(101371394,2678145),(109331216,2475031),(109331216,2475031),(133759649,1997736),(138167694,1931314)],
quote90 11937 113912693064 2792884837 164689428 1596292 0 0 0 0 0 0 [rt1,rt2,rt1,rt4,(266210380,936879),rt556,rt1,rt1,rt0,rt0,rt2,rt2,rt2,rt2,rt2,rt1,rt1,rt1,rt2,(116313458,2313745),(65595064,4208671),rt3,(156416187,1690829),(134349648,1988845),(138571333,1925232)] [rt12,rt12,rt12,rt12,rt12,rt12,rt411,rt411,rt1,rt1,rt689,rt239,rt239,rt239,rt689,rt239,rt239,rt239,rt689,rt239,(107567047,2517120),(110920549,2437112),(110920549,2437112),(134349648,1988845),(138571333,1925232)],
quote90 11937 110791850779 1806377988 148804093 1777810 0 0 0 0 0 0 [rt1,(283207871,877117),rt3,rt3,rt165,rt2,rt1,rt1,rt0,rt0,rt0,rt0,rt1,rt2,rt2,rt3,rt1,rt1,rt0,(111902941,2413674),(62466521,4428774),(250237280,993966),(154560317,1712035),(133861092,1996207),(138237095,1930268)] [rt13,rt13,rt13,rt13,rt13,rt13,rt412,rt412,rt1,(210263337,1219844),rt690,rt240,rt240,rt240,rt690,rt240,rt240,rt240,rt690,rt240,(102436659,2647246),(109604482,2468511),(109604482,2468511),(133861092,1996207),(138237095,1930268)],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt3,rt2,rt1,rt0,rt1,rt0,rt2,rt3,rt0,rt2,rt1,rt2,rt0,rt1,rt3,rt0,rt2,rt1,rt4,(121294290,2218052),(69128153,3988622),rt1,(158512036,1666880),(134901378,1980532),(138948790,1919544)] [rt14,rt14,rt14,rt14,rt14,rt14,rt413,rt413,(232686501,1093139),(232686501,1093139),rt691,rt241,rt241,rt241,rt691,rt241,rt241,rt241,rt691,rt241,(113360836,2378891),(112406793,2401653),(112406793,2401653),(134901378,1980532),(138948790,1919544)]]
private theorem success : checkAll pk1_26_26_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23199415637234928,41670411348172256,37026407307975768,49255078333111688,31859079349638164,45579765488212424,43786762018276608,51265123471049464⟩,⟨23199415308315364,38272231105139120,32601769644419132,44210733254184624,28998297258585388,41475324950256592,37535787674088960,46548963178701904⟩,⟨22189306782175320,29532163628288240,29283291483226952,36611903522503560,26988018022277400,34628131763590752,32706277374498656,39066280706000896⟩,⟨15836380244670772,28772110788745472,29283288738281840,35853325145422796,25248517064112708,33837310227878120,32706274629553544,38407961826742400⟩,⟨13440401843228162,27126662737642972,28060839637326672,34300245116512932,23446739047624928,32171520163943660,31592911463689120,36934453874231520⟩,⟨12469349560594992,27126662443786052,25136751784650048,32865528346882024,22309654980541104,31598240617098028,29415162493213732,35627737464290320⟩,⟨11073212455456828,24398953255984216,25136748806051932,31427210447509796,21270472763540256,29448821955745048,29086050998572256,34237400164853700⟩,⟨11073211654136724,24398952454664112,23378805960907440,30548677497248996,20420700269879868,29027998762778208,27714911504792668,33381314621549516⟩,⟨6347429423660397,23366638175142564,21620860333330384,29492747132462512,16930789503074354,27843454563872096,25644665128347044,32055720671962264⟩,⟨6347428777673049,21448980205044552,21620859687343036,28605773326009568,16930788857087006,26613857854696272,25644664482359696,31333347570356296⟩,⟨6347428438442185,21448979865813688,21620859348112172,28605772986778704,16930788517856142,26613857515465408,25644664143128832,31333347231125432⟩,⟨5837380344530738,19579261163505892,21620856536812276,27740971344024860,16815051793700484,25414998542556748,25644661331828936,30629031275597384⟩,⟨5837375127860326,19579255946835480,18990271954761608,25208958978863648,16001885728943424,24982716482993680,23789144705417944,29509699158520036⟩,⟨5837374698166026,12737224173007448,13729112794306798,19178961418779080,11936081058815886,18364689309335068,17896189528803016,22565303740934252⟩,⟨3168565136,5576553266824424,5849125255596675,11425675353855962,7409202475790896,13046437977963912,13258324562822436,18895560064995452⟩]
private theorem credit : claim92 pk1_26_26_8_0 mn introIndices startCap (flat92 52461171553035328) qs92 = true := by decide +kernel
private theorem amount : price pk1_26_26_8_0 lg 52461171553035328 ≤ 92564870146633633 := by decide +kernel
theorem cert : Cert pk1_26_26_8_0 vx1 92564870146633633 := approve _ lg mn tickets _ success 52461171553035328 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_26_26_8_0 92564870146633633 ≤ 96466967321899409 := by decide +kernel
end pk1_26_26_8_0_v
namespace pk1_26_2_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![624884060127,108455901454,32412070582,437015400],
![0,0,0,423174827],
![2212810928321,0,0,0],
![0,97927914052,0,0],
![620118564886,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,60363059,139077570331,0],
![12961809215907,691023627527,0,2172819838],
![0,1277960037,743513438,0],
![29938890983030,540213148953,38206033343,0],
vx23] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732043306,111149067000,21550214506,395586536]
  | some i => match i.val with
    | 1 => ![339162339016,51041100438,8669966999,546762873]
    | 3 => ![738978220800,59395480719,13236652540,259662526]
    | 4 => ![579802640461,54741731620,11418553598,328538437]
    | 5 => ![1415603862003,104247176493,16169001792,534984794]
    | 7 => ![1415603862003,104247176493,16169001762,534984794]
    | 9 => ![1464553913359,104585127901,16728106852,515607892]
    | 10 => ![1415603862003,104247176493,16169001762,534984794]
    | 12 => ![1489031339149,104755076088,17007687210,506774108]
    | 13 => ![1415603838714,104247176493,16578821642,534984794]
    | 15 => ![1580584617379,105812325952,20523160281,476861372]
    | 16 => ![2242211764339,116280988959,23542373267,359618838]
    | 17 => ![1415603862003,104247176493,16169001792,534984794]
    | 18 => ![1506177529189,104953066936,17203530756,501093238]
    | 23 => ![1701400457538,107807276424,19433360881,442636376]
    | 24 => ![1537289599538,105312358520,17558891344,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187291983,1390868),rt2,rt2,rt918,rt919,rt920,rt0,rt921,rt2,rt2,(215343634,1191137),rt1,rt0,rt0,rt4,rt1,rt4,rt0,rt0,rt922,rt923,rt1,(194955189,1327358),rt188,rt242] [rt84,rt84,rt84,rt84,rt84,rt84,rt305,rt305,rt1,(234700317,1081760),rt262,rt62,rt62,rt62,rt262,rt62,rt62,rt62,rt262,rt62,rt62,rt695,rt695,rt188,rt242],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt0,rt926,rt0,(211080056,1215229),rt927,rt928,rt1,(224674142,1138414),rt0,rt2,rt1,rt2,rt2,rt2,rt0,rt3,rt2,rt0,rt0,(109043148,2481903),(89170050,3063300),rt3,rt0,rt696,rt697] [rt86,rt86,rt86,rt86,rt86,rt86,rt306,rt306,rt3,rt3,rt627,rt157,rt157,rt157,rt627,rt157,rt157,rt157,rt627,rt157,rt157,rt1014,rt1014,rt696,rt697],
quote90 11937 54740946090 8045946900 169532929 1540946 169532929 1540946 119793929 2246877 98005851 2775768 [rt1,rt2,rt2,rt2,(165934042,1582070),rt929,rt0,rt930,rt2,rt1,(229511606,1111079),rt0,rt0,rt0,rt1,rt0,rt0,rt1,rt0,(104765268,2583966),(86135591,3173585),rt1,(197676502,1304805),(141165873,1886136),(142322427,1868709)] [rt87,rt87,rt87,rt87,rt87,rt87,rt407,rt407,rt1,(250141815,994506),rt628,rt158,rt158,rt158,rt628,rt158,rt158,rt158,rt628,rt158,rt158,(117174807,2297196),(117174807,2297196),(141165873,1886136),(142322427,1868709)],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt2,rt4,rt10,rt8,rt2,rt45,rt0,rt4,rt7,rt3,rt7,rt4,rt4,rt1,rt8,rt10,rt2,rt4,rt7,rt408,rt307,rt1,rt1015,rt188,rt320] [rt5,rt5,rt5,rt5,rt5,rt5,rt46,rt46,rt7,rt6,rt80,rt25,rt25,rt25,rt80,rt25,rt25,rt25,rt80,rt25,rt308,rt321,rt321,rt188,rt320],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt1,rt2,rt1,rt0,rt0,rt2,rt0,rt0,rt2,rt0,rt2,rt3,rt2,rt1,rt0,rt2,rt4,rt4,rt0,rt408,rt307,rt3,rt1015,rt443,rt320] [rt5,rt5,rt5,rt5,rt5,rt5,rt46,rt46,rt3,rt1,rt80,rt25,rt25,rt25,rt80,rt25,rt25,rt25,rt80,rt25,rt308,rt321,rt321,rt443,rt320],
quote90 11937 104584323673 5344523289 141763546 1877131 0 0 0 0 0 0 [rt1,rt0,rt0,rt4,rt2,(168970714,1547371),rt0,rt0,rt0,rt3,rt2,rt1,rt0,rt3,rt3,rt0,rt3,rt1,rt3,(115623900,2326992),(93838022,2901522),rt1,(202245629,1266938),(142368692,1868012),(143145317,1856310)] [rt146,rt146,rt146,rt146,rt146,rt146,rt933,rt933,(276068324,902219),rt3,rt629,rt159,rt159,rt159,rt629,rt159,rt159,rt159,rt629,rt159,rt159,(119883204,2245162),(119883204,2245162),(142368692,1868012),(143145317,1856310)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt6,rt2,rt1,rt1,rt1,rt4,rt4,rt0,rt0,rt7,rt0,rt4,rt1,rt2,rt0,rt0,rt2,rt2,rt4,rt408,rt307,rt2,rt1015,rt443,rt320] [rt5,rt5,rt5,rt5,rt5,rt5,rt46,rt46,rt0,rt1,rt80,rt25,rt25,rt25,rt80,rt25,rt25,rt25,rt80,rt25,rt308,rt321,rt321,rt443,rt320],
quote90 11937 104754281287 5170157196 144132871 1841429 0 0 0 0 0 0 [rt2,rt1,rt0,rt0,rt1,rt934,rt2,rt2,rt2,rt0,rt1,rt2,rt3,rt1,rt1,rt0,rt0,rt1,rt1,(116281736,2314354),(94304650,2885350),rt3,(202522435,1264644),(142441561,1866914),(143195169,1855558)] [rt53,rt53,rt53,rt53,rt53,rt53,rt935,rt935,rt1,rt1,rt630,rt160,rt160,rt160,rt630,rt160,rt160,rt160,rt630,rt160,rt160,(120047284,2242010),(120047284,2242010),(142441561,1866914),(143195169,1855558)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt4,rt6,rt7,rt7,rt6,rt114,rt4,rt2,rt6,rt2,rt4,rt6,rt0,rt2,rt0,rt7,rt4,rt0,rt1,(115272641,2333741),rt307,rt0,rt0,rt443,rt320] [rt5,rt5,rt5,rt5,rt5,rt5,rt46,rt46,rt0,rt2,rt80,rt25,rt25,rt25,rt80,rt25,rt25,rt25,rt80,rt25,rt308,rt321,rt321,rt443,rt320],
quote90 11937 105811532334 5071139311 173925015 1501647 0 0 0 0 0 0 [rt4,rt8,rt4,rt6,rt2,rt0,rt0,rt6,rt2,rt0,rt0,rt0,rt4,rt2,rt2,rt1,rt2,rt4,rt7,(124553438,2155437),(96049984,2832501),rt3,(203557777,1257734),(142714114,1862807),(143381632,1852749)] [rt88,rt88,rt88,rt88,rt88,rt88,rt409,rt409,rt2,rt7,(161964703,1627427),rt161,rt161,rt161,(161964703,1627427),rt161,rt161,rt161,rt2,rt161,rt161,(120660994,2230219),(120660994,2230219),(142714114,1862807),(143381632,1852749)],
quote90 11937 116280119560 2114712097 199511562 1289597 0 0 0 0 0 0 [rt11,rt2,rt3,rt2,rt1,rt2,rt2,rt3,rt1,rt1,rt1,rt0,rt1,rt2,rt0,rt1,rt0,rt0,rt0,(131657467,2029412),(108662978,2490974),rt3,rt1,(144683770,1833128),(144729141,1832444)] [rt89,rt89,rt89,rt89,rt89,rt89,rt410,rt410,rt1,rt1,rt631,rt162,rt162,rt162,rt631,rt162,rt162,rt162,rt631,rt162,rt162,(124620999,2154139),(125096087,2145012),(144683770,1833128),(144729141,1832444)],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt2,rt8,rt4,rt6,rt6,rt45,rt0,rt4,rt4,rt2,rt1,rt2,rt0,rt2,rt2,rt2,rt2,rt2,rt0,rt408,rt307,rt0,rt1015,rt443,rt320] [rt5,rt5,rt5,rt5,rt5,rt5,rt46,rt46,rt0,rt0,rt80,rt25,rt25,rt25,rt80,rt25,rt25,rt25,rt80,rt25,rt308,rt321,rt321,rt443,rt320],
quote90 11937 104952284586 5689228705 145792562 1816420 0 0 0 0 0 0 [rt1,rt2,rt0,rt1,rt2,rt0,rt3,rt4,rt3,rt3,rt0,rt0,rt0,rt11,rt1,rt3,rt0,rt1,rt0,(116742545,2305501),(94631518,2874021),rt1,(202716335,1263037),(142492605,1866145),(143230090,1855032)] [rt54,rt54,rt54,rt54,rt54,rt54,rt940,rt940,rt3,rt3,rt632,rt163,rt163,rt163,rt632,rt163,rt163,rt163,rt632,rt163,rt163,(120162220,2239802),(120162220,2239802),(142492605,1866145),(143230090,1855032)],
quote90 11937 107806432148 3129443073 164689428 1596292 0 0 0 0 0 0 [rt1,rt0,rt1,rt3,(266210380,936879),rt0,rt2,rt3,rt4,rt0,rt1,rt0,rt0,rt1,rt0,rt0,rt2,rt2,rt2,(121989204,2204702),(98353168,2765693),rt3,rt1,(143073781,1857388),(143627693,1849041)] [rt12,rt12,rt12,rt12,rt12,rt12,rt411,rt411,rt1,rt3,rt633,rt164,rt164,rt164,rt633,rt164,rt164,rt164,rt633,rt164,rt164,(121470860,2214660),(121470860,2214660),(143073781,1857388),(143627693,1849041)],
quote90 11937 105311564238 2163425147 148804093 1777810 0 0 0 0 0 0 [rt3,rt1,rt11,rt0,rt165,rt0,rt3,rt3,rt0,rt1,rt2,rt1,rt1,rt1,rt0,rt3,rt0,rt2,rt0,(117578687,2289437),(95224625,2856441),(298654782,822807),(203068170,1260501),(142585225,1864749),(143293455,1854077)] [rt13,rt13,rt13,rt13,rt13,rt13,rt412,rt412,rt3,rt3,rt634,rt166,rt166,rt166,rt634,rt166,rt166,rt166,rt634,rt166,rt166,(120370774,2235795),(120370774,2235795),(142585225,1864749),(143293455,1854077)],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt1,rt0,rt2,rt1,rt1,rt2,rt2,(305921568,797257),rt0,rt0,rt3,rt0,rt1,rt2,rt2,rt0,rt2,rt1,rt2,(126970036,2109009),(101886257,2663211),rt3,(207019888,1238171),(143625511,1849074),(144005150,1843353)] [rt14,rt14,rt14,rt14,rt14,rt14,rt413,rt413,rt1,rt3,rt635,rt167,rt167,rt167,rt635,rt167,rt167,rt167,rt635,rt167,rt167,(122713196,2190792),(122713196,2190792),(143625511,1849074),(144005150,1843353)]]
private theorem success : checkAll pk1_26_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23199417074453912,41670412785391248,37026408745194752,49255079770330672,31859080786857152,45579766925431408,43786763455495600,51265124908268448⟩,⟨23199416866714432,38272232663538192,32601771202818200,44210734812583696,28998298816984456,41475326508655664,37535789232488032,46548964737100960⟩,⟨15836384567357698,30265673041178804,29283293060968768,36611905100245376,26988019600019220,34628133341332572,32706278952240468,39066282283742712⟩,⟨15836380596504314,28772111140579020,29283289090115384,35853325497256340,25248517415946248,33837310579711668,32706274981387084,38407962178575936⟩,⟨13440400857788668,27126661752203480,28060838651887176,34300244131073440,23446738062185436,32171519178504172,31592910478249624,36934452888792032⟩,⟨12469348354430192,27126661237621312,25136750578485312,32865527140717280,22309653774376344,31598239410933300,29415161287049024,35627736258125584⟩,⟨11073210075557034,24398950876084424,25136746426152136,31427208067609996,21270470383640488,29448819575845252,29086048618672484,34237397784953916⟩,⟨11073209552432290,24398950352959680,23378803859203000,30548675395544556,20420698168175460,29027996661073776,27714909403088260,33381312519845080⟩,⟨6347426381417386,23366635132899556,21620857291087376,29492744090219500,16930786460831342,27843451521629084,25644662086104056,32055717629719252⟩,⟨6347425735436738,21448977162808240,21620856645106728,28605770283773260,16930785814850694,26613854812459960,25644661440123408,31333344528119988⟩,⟨6347425400795414,21448976828166916,21620856310465404,28605769949131936,16930785480209370,26613854477818636,25644661105482084,31333344193478664⟩,⟨5837375842294920,19579256661270068,21620852034576456,27740966841789036,16815047291464666,25414994040320924,25644656829593136,30629026773361564⟩,⟨5837375332573672,19579256151548820,18990272159474952,25208959183576900,16001885933656770,24982716687707020,23789144910131300,29509699363233380⟩,⟨1390923654387835,13953050904093962,13729113009318246,19178961633790528,11936081273827338,18364689524346520,17896189743814476,22565303955945692⟩,⟨3382110396,5576553480369684,5849125469141935,11425675567401222,7409202689336156,13046438191509172,13258324776367696,18895560278540712⟩]
private theorem credit : claim92 pk1_26_2_0_0 mn introIndices startCap (flat92 52461170691154304) qs92 = true := by decide +kernel
private theorem amount : price pk1_26_2_0_0 lg 52461170691154304 ≤ 97923498206030255 := by decide +kernel
theorem cert : Cert pk1_26_2_0_0 vx1 97923498206030255 := approve _ lg mn tickets _ success 52461170691154304 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_26_2_0_0 97923498206030255 ≤ 101825595381296031 := by decide +kernel
end pk1_26_2_0_0_v
namespace pk1_2_2_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![663466399793,105849254090,6563106067,401350826],
![0,10952824255,32180464439,0],
![5002653697594,0,0,0],
vx0,
vx0,
![0,131339692185,0,347064821],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,171180048078,0],
![25016258072739,857172764091,0,1723250006],
![0,2367272070,5870058136,0],
![16769411498910,331277108391,0,0],
![22142733992091,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732054874,111149210535,21550214506,395587358]
  | some i => match i.val with
    | 1 => ![339162338805,51041100438,8669967153,546762948]
    | 3 => ![738978220801,59395480719,13236652829,259662526]
    | 4 => ![598187407801,55423529064,11628541504,303476398]
    | 5 => ![1415604036873,104247346863,16169001792,534984794]
    | 7 => vx24
    | 9 => ![1464553860384,107085646047,16728106800,515607892]
    | 10 => vx24
    | 12 => ![1489031286174,107321302731,17007687210,506774108]
    | 13 => ![1415604036873,104247346863,16578821642,534984794]
    | 15 => ![1580584564404,105835242195,20525432807,476441484]
    | 16 => ![2242136251873,115080314549,23545482807,359572024]
    | 17 => vx24
    | 18 => ![1506177476214,107486397711,17203530807,501093238]
    | 23 => ![1701400406873,109365225003,19433360882,441215106]
    | 24 => ![1537289548873,107785759167,17558891304,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt322,rt189,rt0,rt190,rt191,rt192,rt2,rt921,rt2,rt1,rt1,rt0,rt4,rt1,rt0,rt1,rt2,rt0,rt0,(112158744,2407571),(122910868,2186995),rt11,(245057255,1023236),rt1016,rt1017] [rt9,rt9,rt9,rt9,rt9,rt9,rt305,rt305,rt3,(267794775,931309),(207258985,1236820),rt224,rt224,rt224,rt1,rt224,rt224,rt224,(207258985,1236820),rt224,(98780641,2753294),rt1018,rt1018,rt1016,rt1017],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt0,rt444,rt0,rt1,rt323,rt4,rt3,(224674142,1138414),rt0,rt2,rt0,rt1,rt0,rt1,rt1,rt3,rt0,rt1,rt2,(122903886,2187129),(130532796,2046359),rt11,(250037283,995096),(144779547,1831685),(144145889,1841233)] [rt26,rt26,rt26,rt26,rt26,rt26,rt306,rt306,rt1,rt3,(220111495,1164195),rt445,rt445,rt445,(220111495,1164195),rt445,rt445,rt445,rt1,rt445,rt445,(141615494,1879361),(141615494,1879361),(144779547,1831685),(144145889,1841233)],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt277,rt0,rt4,(180037671,1450988),rt278,rt193,rt1,(207525418,1235314),rt0,rt2,rt3,rt1,rt0,rt4,rt1,rt1,rt2,rt0,rt2,(119120095,2259823),(127848813,2092126),rt11,(248283617,1005006),(144360414,1838000),(143859146,1845553)] [rt17,rt17,rt17,rt17,rt17,rt17,(54769952,5070105),(54769952,5070105),rt1,rt3,(215585616,1189769),rt446,rt446,rt446,(215585616,1189769),rt446,rt446,rt446,rt0,rt446,rt446,(140989757,1888790),(140989757,1888790),(144360414,1838000),(143859146,1845553)],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt1,rt6,rt6,rt4,rt6,rt45,rt0,rt0,rt2,rt1,rt4,rt0,rt6,rt4,rt7,rt7,rt6,rt6,rt6,rt1019,rt877,rt3,rt3,rt324,rt325] [rt5,rt5,rt5,rt5,rt5,rt5,rt326,rt326,rt8,rt6,rt878,rt47,rt47,rt47,rt1,rt47,rt47,rt47,rt1,rt47,rt47,rt879,rt880,rt324,rt325],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,rt2,rt2,rt1,rt4,rt0,rt1,rt2,rt3,rt2,rt3,rt0,rt0,rt0,rt2,rt1,rt1019,rt877,rt11,rt1020,rt324,rt325] [rt5,rt5,rt5,rt5,rt5,rt5,rt326,rt326,(308497508,788200),rt3,rt1,rt47,rt47,rt47,rt878,rt47,rt47,rt47,rt878,rt47,rt47,rt879,rt880,rt324,rt325],
quote90 11937 107084764911 5253339964 141763546 1877131 0 0 0 0 0 0 [rt0,rt4,rt1,rt0,rt0,(168970714,1547371),rt2,rt0,rt1,rt1,rt0,rt11,rt1,rt1,rt1,rt0,rt3,rt0,rt3,(130521547,2046528),(135936286,1964937),rt11,(253567823,981330),(145623361,1818970),(144723171,1832534)] [rt146,rt146,rt146,rt146,rt146,rt146,(68407488,4033506),(68407488,4033506),(311638548,777157),rt1,(229223153,1112709),rt447,rt447,rt447,(229223153,1112709),rt447,rt447,rt447,(229223153,1112709),rt447,rt447,(142875252,1860379),(142875252,1860379),(145623361,1818970),(144723171,1832534)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt6,rt2,rt1,rt4,rt0,rt4,rt1,rt0,rt0,rt8,rt0,rt6,rt0,rt2,rt2,rt0,rt0,rt0,rt0,rt1019,rt877,rt0,rt1020,rt324,rt325] [rt5,rt5,rt5,rt5,rt5,rt5,rt326,rt326,rt2,rt1,rt878,rt47,rt47,rt47,rt878,rt47,rt47,rt47,rt1,rt47,rt47,rt879,rt880,rt324,rt325],
quote90 11937 107320360818 5072636370 144132871 1841429 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt0,rt2,rt1,rt4,rt2,rt2,rt3,rt0,rt11,rt0,rt0,rt0,rt2,rt3,rt0,(131179383,2036616),(136402914,1957906),rt3,(253872709,980258),(145696230,1817872),(144773023,1831783)] [rt53,rt53,rt53,rt53,rt53,rt53,(69194341,3984499),(69194341,3984499),rt0,rt0,(230010006,1108263),rt448,rt448,rt448,(230010006,1108263),rt448,rt448,rt448,(230010006,1108263),rt448,rt448,(142984041,1858740),(142984041,1858740),(145696230,1817872),(144773023,1831783)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt0,rt4,rt6,rt6,rt0,rt2,rt4,rt4,rt2,rt1,rt6,rt6,rt0,rt8,rt2,rt4,rt4,rt1,rt0,(130170288,2051821),rt877,rt0,rt0,rt324,rt325] [rt5,rt5,rt5,rt5,rt5,rt5,rt326,rt326,rt0,rt2,rt2,rt47,rt47,rt47,rt4,rt47,rt47,rt47,rt0,rt47,rt47,rt879,rt880,rt324,rt325],
quote90 11937 105834291305 5070262262 173944274 1501488 0 0 0 0 0 0 [rt2,rt4,rt4,rt7,rt1,rt0,rt2,rt4,rt2,rt4,rt0,rt1,rt6,rt1,rt4,rt2,rt6,rt0,rt4,(139456432,1911895),(138148247,1931607),rt11,rt1,(145968783,1813765),(144959486,1828973)] [rt21,rt21,rt21,rt21,rt21,rt21,(72137417,3818648),(72137417,3818648),rt6,rt4,rt1,rt449,rt449,rt449,rt2,rt449,rt449,rt449,rt0,rt449,rt449,(142297835,1869080),(143390944,1852608),(145968783,1813765),(144959486,1828973)],
quote90 11937 115079509873 2186322865 199537918 1289379 0 0 0 0 0 0 [rt3,rt4,rt1,rt4,rt0,rt4,rt0,rt3,rt0,rt2,rt0,rt2,rt0,rt1,rt0,rt0,rt0,rt0,rt0,(146562432,1804820),(150759804,1755463),rt11,(261002257,955191),(147938214,1787705),(146306842,1808671)] [rt68,rt68,rt68,rt68,rt68,rt68,(93403710,2916574),(93403710,2916574),rt1,rt3,rt3,rt450,rt450,rt450,rt3,rt450,rt450,rt450,rt3,rt450,rt450,(146331174,1808304),(146331174,1808304),(147938214,1787705),(146306842,1808671)],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt1,rt4,rt2,rt7,rt6,rt2,rt2,rt1,rt4,rt1,rt0,rt1,rt0,rt0,rt2,rt7,rt2,rt1,rt2,rt1019,rt877,rt0,rt1020,rt324,rt325] [rt5,rt5,rt5,rt5,rt5,rt5,rt326,rt326,rt0,rt1,rt1,rt47,rt47,rt47,rt0,rt47,rt47,rt47,rt0,rt47,rt47,rt879,rt880,rt324,rt325],
quote90 11937 107485393603 5605129908 145792562 1816420 0 0 0 0 0 0 [rt2,rt0,rt1,rt3,rt4,rt2,rt1,rt0,rt1,rt3,rt0,rt0,rt0,rt3,rt3,rt11,rt2,rt2,rt0,(131640192,2029672),(136729782,1952981),rt11,(254086279,979507),(145747274,1817103),(144807944,1831257)] [rt54,rt54,rt54,rt54,rt54,rt54,(69745524,3950170),(69745524,3950170),rt1,(314309468,767766),(230561189,1105148),rt451,rt451,rt451,(230561189,1105148),rt451,rt451,rt451,(230561189,1105148),rt451,rt451,(143060246,1857592),(143060246,1857592),(145747274,1817103),(144807944,1831257)],
quote90 11937 109364420034 3043571595 164689428 1596292 0 0 0 0 0 0 [rt11,rt2,rt3,rt0,rt0,rt0,rt1,rt3,rt2,rt1,rt2,rt1,rt1,rt2,rt0,rt0,rt0,rt0,rt0,(136886851,1950614),(140451432,1896902),rt11,(256517937,970957),(146328450,1808345),(145205547,1825265)] [rt12,rt12,rt12,rt12,rt12,rt12,(76021173,3615522),(76021173,3615522),rt1,rt3,(236836838,1069687),rt452,rt452,rt452,(236836838,1069687),rt452,rt452,rt452,(236836838,1069687),rt452,rt452,(143927903,1844517),(143927903,1844517),(146328450,1808345),(145205547,1825265)],
quote90 11937 107784847813 2002287793 148804093 1777810 0 0 0 0 0 0 [rt3,(283207871,877117),rt3,rt3,rt1,rt557,rt0,rt3,rt0,rt2,rt1,rt2,rt2,rt0,rt0,rt3,rt0,rt0,rt0,(132476334,2017073),(137322889,1944044),rt11,(254473804,978144),(145839894,1815707),(144871309,1830302)] [rt13,rt13,rt13,rt13,rt13,rt13,(70745654,3894670),(70745654,3894670),rt3,rt1,rt1,rt453,rt453,rt453,(231561319,1099497),rt453,rt453,rt453,(231561319,1099497),rt453,rt453,(143198522,1855508),(143198522,1855508),(145839894,1815707),(144871309,1830302)],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt3,rt0,rt2,rt0,rt1,rt0,rt1,rt1,rt0,rt1,rt3,rt1,rt1,rt0,rt1,rt1,rt0,rt0,rt0,(141867683,1875561),(143984522,1843664),rt11,(258826392,962841),(146880180,1800032),(145583004,1819578)] [rt14,rt14,rt14,rt14,rt14,rt14,(81978860,3343221),(81978860,3343221),rt3,rt1,rt1,rt454,rt454,rt454,rt1,rt454,rt454,rt454,rt1,rt454,rt454,(144751600,1832106),(144751600,1832106),(146880180,1800032),(145583004,1819578)]]
private theorem success : checkAll pk1_2_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201202271858384,41672197982795712,37028193942599224,49256864967735152,31860865984261624,45581552122835880,43788548652900064,51266910105672920⟩,⟨23201201967203400,38274017764027160,32603556303307172,44212519913072656,29000083917473424,41477111609144640,37537574332977008,46550749837589928⟩,⟨15838169320318758,30261659394468800,29285077813929828,36613689853206424,26939584315151228,34629918094293632,32708063705201528,39068067036703776⟩,⟨15838151398549718,28768683728182472,29285059892160788,35855096299301744,25250288217991652,33833883167315116,32708045783432488,38409732980621344⟩,⟨13442156790107420,27123880691095404,28062594584205928,34301587609444300,23448493994504188,32168738117396088,31594666410568380,36935796367162880⟩,⟨12471104453702502,27123880343466872,25138506677757692,32866045878145988,22311409873648752,31595458516778844,29416917386321404,35628254995554280⟩,⟨11073714188893920,24396999686211324,25138487901332708,31427942452321392,21272211858821064,29446868385972156,29087790093853056,34238132169665300⟩,⟨11073713824058480,24396999321375884,23380390822442420,30549074241722192,20422336688158356,29026045629489980,27716638147372260,33381711366022740⟩,⟨6347808603638733,23364746585933920,21622272960140020,29492820789582600,16931168683052690,27841562974663452,25646348428060000,32055799442147840⟩,⟨6347808008011009,21447344527512368,21622272364512296,28605997903313460,16931168087424966,26612222177164088,25646347832432276,31333607182960920⟩,⟨6347807868207841,21447344387709200,21622272224709128,28605997763510292,16931167947621798,26612222037360920,25646347692629108,31333607043157752⟩,⟨5837623618060038,19577858611682308,21622252874906212,27741326680331996,16815295067229784,25413595990733168,25646328342826192,30629450821384624⟩,⟨5837623278695430,19577858272317700,18991480992733908,25209220542823124,16002133879778530,24981318808475904,23790562595939100,29509815935129784⟩,⟨5837622957976278,12736541559603276,13729937586399364,19179061679091024,11936329318626138,18363965578085468,17897089507813178,22565404001246184⟩,⟨12835036332,5576562933295620,5849134922067871,11425685020327158,7409212142262092,13046447644435108,13258334229293632,18895569731466648⟩]
private theorem credit : claim92 pk1_2_2_0_0 mn introIndices startCap (flat92 52462956454058288) qs92 = true := by decide +kernel
private theorem amount : price pk1_2_2_0_0 lg 52462956454058288 ≤ 115901148086414472 := by decide +kernel
theorem cert : Cert pk1_2_2_0_0 vx1 115901148086414472 := approve _ lg mn tickets _ success 52462956454058288 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_2_2_0_0 115901148086414472 ≤ 119803561144600248 := by decide +kernel
end pk1_2_2_0_0_v
namespace pk1_2_2_2_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![868551194827,125095086475,9367809360,466950977],
![0,0,29375764915,0],
![4862846580290,133511748256,0,0],
![0,0,0,317022081],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,53941305673,0],
![0,289375717,117238742406,0],
![25139986584730,856716116085,0,1666387833],
![0,2560145749,5870058135,0],
![16769411498910,208822873185,0,0],
![22142733992091,111963569616,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883080299,96252110847,18379831393,466973685]
  | some i => match i.val with
    | 1 => ![339162323802,51041093886,8669967154,546762948]
    | 3 => ![693581342802,83913249859,14009949203,259446018]
    | 4 => ![554279421803,53828844376,11911107571,328445965]
    | 5 => ![1073148563152,92916312387,16168998030,534984794]
    | 7 => ![1082221261152,92916312387,16168998030,534984794]
    | 9 => ![1097007235152,95069420907,16528474332,522526396]
    | 10 => ![1073148563152,92916312387,16168997992,534984794]
    | 12 => ![1098120823152,95080042551,16545254214,521944917]
    | 13 => ![1152087124152,92916478289,16578821642,534984794]
    | 15 => ![1267844055233,97632111578,19102452588,461946905]
    | 16 => ![1834329252923,103032280748,21665203138,402573935]
    | 17 => ![1108724459152,93156208803,16360709688,528340588]
    | 18 => ![1228586915153,93775718402,16856266135,511166080]
    | 23 => ![1216805409413,96222460323,18333458684,468317920]
    | 24 => ![1060648912253,94719485199,15980669008,541511698]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt4,rt0,rt636,rt637,rt638,rt4,(177933913,1468423),rt1,rt0,rt2,rt3,rt1,rt11,rt3,rt0,rt2,rt0,rt2,(227503067,1122428),(120552157,2232310),rt3,(245057255,1023236),rt1016,rt1017] [rt9,rt9,rt9,rt9,rt9,rt9,rt265,rt265,rt1,rt3,(203281599,1259295),rt224,rt224,rt224,rt1,rt224,rt224,rt224,(203281599,1259295),rt224,rt224,rt1018,rt1018,rt1016,rt1017],
quote90 11937 83912464743 7603473965 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,rt948,rt4,rt949,rt639,rt640,rt3,rt865,rt2,rt0,rt2,rt0,rt1,rt4,rt1,rt3,rt1,rt2,rt0,(251644127,988093),(127308655,2102504),rt11,(250880572,990778),(144644401,1833721),(144053431,1842626)] [rt55,rt55,rt55,rt55,rt55,rt55,rt266,rt266,rt3,rt3,(214674772,1194916),rt455,rt455,rt455,(214674772,1194916),rt455,rt455,rt455,(214674772,1194916),rt455,rt455,(141413730,1882402),(141413730,1882402),(144644401,1833721),(144053431,1842626)],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt972,rt0,(238530372,1060117),rt0,rt872,rt644,rt2,rt866,rt2,rt0,rt1,rt0,rt3,rt1,rt4,rt0,rt0,rt2,rt0,(229552864,1110846),(124653062,2153523),rt3,(248591759,1003264),(144229701,1839970),(143769720,1846901)] [rt56,rt56,rt56,rt56,rt56,rt56,rt267,rt267,rt0,rt3,(210196767,1220220),rt456,rt456,rt456,(210196767,1220220),rt456,rt456,rt456,rt1,rt456,rt456,(140794611,1891731),(140794611,1891731),(144229701,1839970),(143769720,1846901)],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt0,rt8,rt2,rt6,rt6,rt82,rt0,rt4,rt6,rt1,rt0,rt0,rt4,rt1,rt7,rt4,rt2,rt6,rt2,(224320539,1140412),(129719118,2058620),rt11,rt3,rt1021,rt1022] [rt5,rt5,rt5,rt5,rt5,rt5,rt90,rt90,rt4,rt1,rt4,rt7,rt7,rt7,rt4,rt7,rt7,rt7,rt1,rt7,(104252276,2596205),rt1023,(141975700,1873934),rt1021,rt1022],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt2,rt1,rt0,rt0,rt0,rt82,rt2,rt0,rt1,rt4,rt1,rt11,rt1,rt3,rt3,rt0,rt1,rt1,rt2,(224320539,1140412),(129892078,2056013),rt3,rt1020,(145047830,1827642),(144329431,1838467)] [rt5,rt5,rt5,rt5,rt5,rt5,rt268,rt268,rt2,rt2,rt1,rt7,rt7,rt7,(219031081,1170300),rt7,rt7,rt7,(219031081,1170300),rt7,(104391280,2592888),rt1023,(142016023,1873326),(145047830,1827642),(144329431,1838467)],
quote90 11937 95068514721 5691535281 133781347 1997409 0 0 0 0 0 0 [rt11,rt1,rt4,rt0,rt2,rt543,rt2,rt0,rt1,rt0,rt0,rt1,rt0,rt1,rt3,rt0,rt1,rt0,rt11,(225903620,1131466),(130173951,2051766),rt0,rt3,(145091848,1826979),(144359545,1838013)] [rt41,rt41,rt41,rt41,rt41,rt41,rt309,rt309,rt1,rt0,rt1,rt457,rt457,rt457,(219506391,1167615),rt457,rt457,rt457,rt1,rt457,rt457,(142081739,1872336),(142081739,1872336),(145091848,1826979),(144359545,1838013)],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt6,rt2,rt1,rt0,rt2,rt8,rt0,rt0,rt2,rt7,rt0,rt7,rt1,rt0,rt0,rt1,rt1,rt2,rt0,rt1,(129719118,2058620),rt1,rt3,rt1021,rt1022] [rt5,rt5,rt5,rt5,rt5,rt5,rt90,rt90,rt4,rt1,rt1,rt7,rt7,rt7,rt2,rt7,rt7,rt7,rt2,rt7,(104252276,2596205),rt1023,(141975700,1873934),rt1021,rt1022],
quote90 11937 95079234098 5537845952 133917164 1995362 0 0 0 0 0 0 [rt1,rt2,rt2,rt4,rt1,rt981,rt2,rt2,rt2,rt0,rt3,rt1,rt3,rt1,rt2,rt0,rt2,rt0,rt0,rt1,(130195182,2051446),rt1,rt0,(145095163,1826929),(144361813,1837979)] [rt42,rt42,rt42,rt42,rt42,rt42,rt310,rt310,rt1,rt1,(219542192,1167412),rt458,rt458,rt458,rt1,rt458,rt458,rt458,(219542192,1167412),rt458,rt458,(142086688,1872261),(142086688,1872261),(145095163,1826929),(144361813,1837979)],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt0,rt6,rt2,rt6,rt4,rt114,rt8,rt4,rt2,rt3,rt7,rt6,rt2,rt4,rt2,rt6,rt4,rt2,rt1,rt1,(131223974,2035944),rt0,rt1,(145255820,1824508),(144471724,1836323)] [rt5,rt5,rt5,rt5,rt5,rt5,rt269,rt269,rt7,rt2,rt2,rt7,rt7,rt7,rt0,rt7,rt7,rt7,rt0,rt7,(105461694,2567350),rt1023,(142269739,1869503),(145255820,1824508),(144471724,1836323)],
quote90 11937 97631325368 5386375126 154615124 1711409 0 0 0 0 0 0 [rt10,rt6,rt6,rt2,rt0,rt0,rt1,rt2,rt4,rt0,rt2,rt2,rt0,rt2,rt4,rt1,rt4,rt7,rt6,(227788024,1120818),(133430718,2002692),rt11,rt3,(145600427,1819315),(144707481,1832770)] [rt698,rt698,rt698,rt698,rt698,rt698,(68676713,4016738),(68676713,4016738),rt4,rt1,(224998128,1136583),rt459,rt459,rt459,(224998128,1136583),rt459,rt459,rt459,(224998128,1136583),rt459,rt459,(142841014,1860895),(142841014,1860895),(145600427,1819315),(144707481,1832770)],
quote90 11937 103031494985 2904930759 183603345 1421438 0 0 0 0 0 0 [rt3,rt2,rt3,rt3,rt1,rt2,rt3,rt3,rt3,rt2,rt3,rt2,rt0,rt0,rt0,rt3,rt1,rt2,rt0,(231758705,1098381),(144229961,1839966),rt1,(258951793,962400),(147286847,1795148),(145861219,1815386)] [rt57,rt57,rt57,rt57,rt57,rt57,rt416,rt416,rt3,rt1,(243208399,1033684),rt460,rt460,rt460,rt1,rt460,rt460,rt460,(243208399,1033684),rt460,rt460,(145358726,1822957),(145358726,1822957),(147286847,1795148),(145861219,1815386)],
quote90 11937 93155213694 6104213960 135210282 1975877 0 0 0 0 0 0 [rt0,rt2,rt1,rt8,rt8,rt873,rt1,(240837455,1047081),rt4,rt0,rt2,rt2,rt0,rt0,rt2,rt8,rt0,rt0,rt0,(224496792,1139416),(130397324,2048400),rt1,(253167176,982738),(145126730,1826453),(144383409,1837654)] [rt36,rt36,rt36,rt36,rt36,rt36,rt270,rt270,rt6,rt6,rt0,rt461,rt461,rt461,rt1,rt461,rt461,rt461,rt4,rt461,rt461,(141198255,1885649),(142133815,1871551),(145126730,1826453),(144383409,1837654)],
quote90 11937 93774829179 6060318359 142849641 1860765 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt1,rt964,rt11,rt3,rt3,rt1,rt0,rt3,rt4,rt1,rt3,rt1,rt2,rt2,rt4,(224952388,1136841),(132682336,2013969),rt3,(253707587,980838),(145483559,1821076),(144627528,1833975)] [rt8,rt8,rt8,rt8,rt8,rt8,rt965,rt965,rt1,rt1,rt1,rt462,rt462,rt462,(223736166,1143714),rt462,rt462,rt462,rt1,rt462,rt462,(141484368,1881337),(142666538,1863524),(145483559,1821076),(144627528,1833975)],
quote90 11937 96221576208 3767964541 148390884 1782532 0 0 0 0 0 0 [rt0,rt1,rt3,rt3,rt3,rt992,rt0,rt3,rt3,rt0,rt3,rt4,rt4,rt2,rt2,rt3,rt0,rt0,rt2,(226751452,1126676),(132457736,2017353),rt1,(255318484,975175),(145448486,1821605),(144603533,1834337)] [rt30,rt30,rt30,rt30,rt30,rt30,rt431,rt431,rt1,rt3,(223357432,1145854),rt463,rt463,rt463,rt1,rt463,rt463,rt463,(223357432,1145854),rt463,rt463,(142614175,1864313),(142614175,1864313),(145448486,1821605),(144603533,1834337)],
quote90 11937 94718565215 2853571579 129347411 2064221 0 0 0 0 0 0 [rt3,rt1,rt3,rt1,rt664,rt656,rt1,rt0,rt1,rt1,rt0,rt0,rt1,rt0,rt1,rt3,rt0,rt0,rt0,(225646306,1132920),(129480832,2062210),rt3,(252752737,984196),(144983610,1828610),(144285495,1839129)] [rt44,rt44,rt44,rt44,rt44,rt44,rt657,rt657,rt3,rt3,rt1,rt464,rt464,rt464,rt1,rt464,rt464,rt464,(218337615,1174219),rt464,rt464,(141920146,1874771),(141920146,1874771),(144983610,1828610),(144285495,1839129)],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt0,rt1,rt3,rt0,rt1,rt699,rt0,rt1,rt0,rt2,rt3,rt1,rt2,rt4,rt0,rt11,rt1,rt1,rt2,(226773234,1126552),(132516410,2016469),rt3,(255369054,974997),(145457648,1821467),(144609801,1834242)] [rt19,rt19,rt19,rt19,rt19,rt19,rt271,rt271,(320917942,744531),rt3,rt1,rt465,rt465,rt465,rt1,rt465,rt465,rt465,rt1,rt465,rt465,(142627854,1864107),(142627854,1864107),(145457648,1821467),(144609801,1834242)]]
private theorem success : checkAll pk1_2_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541557222887720,34012552933825048,29368548893628560,41597219918764480,24201220935290956,37921907073865216,36128903603929400,43607265056702248⟩,⟨15541554553695304,30614370350519056,24943908889799076,36552872499564560,21340436503965328,33817464195636540,29877926919468908,38891102424081840⟩,⟨11210409824294726,23624146703346632,21625430691887608,28954042731164200,19330157230938060,26970270972251412,25048416583159312,31408419914661552⟩,⟨11210406450019290,22339212669660560,21625427317612172,28195463724753120,18926102460905952,26179448807208452,25048413208883876,30750100406072724⟩,⟨9013136477790524,20923608203592156,20678604346598660,26774638851101184,17382760606066314,24814645567479520,24067825466382988,29303954875873100⟩,⟨9013135807615136,20923607533416768,18345510102661644,25604432051423988,16431666284950494,24372481560498752,22232482083066684,28087721856224104⟩,⟨6688260764725737,18707081259525260,18345506593885684,24253552933349208,15522041660892052,22572578261490612,21933480729644184,26786949705027840⟩,⟨6688260449291289,18707080944090812,16888350549806242,23560243658686764,14785892937443744,22250453195892384,20778408865548264,26035160517445864⟩,⟨1788393613616778,17631701105841110,15431177103652050,22703043926780476,11539304160421080,21276067961960984,18973313853822308,24886463670563012⟩,⟨1788393490516358,15846539575166118,15431176980551630,21883678527834600,11539304037320660,20178967692208180,18973313730721888,24220193145576316⟩,⟨1788393159878618,15846539244528378,15431176649913890,21883678197196860,11539303706682920,20178967361570440,18973313400084148,24220192814938576⟩,⟨1788374718398818,14105988430663368,15431158208434090,21084778611767744,11539285265203120,19109276277104568,18973294958604348,23570560731619656⟩,⟨1788365800866094,14105979513130644,13157352042562152,19921637997384292,10816986677536744,18738653445020644,17395252397138634,22611792078510948⟩,⟨1788365355134542,9062898091000924,8609757100152177,13916480217620488,7205537881136932,12922376373526694,12302270238200666,16656851341879660⟩,⟨7519322600,4824757218346518,3816181554409621,8640931253433539,4790489898692869,9666997202736436,8606663933779891,13483171237823456⟩]
private theorem credit : claim92 pk1_2_2_2_0 mn introIndices startCap (flat92 44803309674015992) qs92 = true := by decide +kernel
private theorem amount : price pk1_2_2_2_0 lg 44803309674015992 ≤ 105268878614000363 := by decide +kernel
theorem cert : Cert pk1_2_2_2_0 vx1 105268878614000363 := approve _ lg mn tickets _ success 44803309674015992 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_2_2_2_0 105268878614000363 ≤ 108970386742362359 := by decide +kernel
end pk1_2_2_2_0_v
namespace pk1_30_10_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![1582442790397,1949849043,20284723665,0],
![0,124417629670,742872174,0],
vx0,
![0,0,0,867639492],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,718781035114,361565815,0],
![14485249214657,0,148278113667,1882781547],
![0,540548931681,38806145830,0],
![29925221619630,0,0,0],
vx23] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732042954,111149102031,21550214739,395586872]
  | some i => match i.val with
    | 1 => ![339162338038,51041102788,8669967149,546762948]
    | 3 => ![738978229943,59395480719,13236652567,259662526]
    | 4 => ![598187407801,55423529064,11628541621,311080623]
    | 5 => vx5
    | 7 => vx5
    | 9 => ![1463062755894,104527015864,16894046724,516198140]
    | 10 => vx5
    | 12 => ![1487058832834,104732293976,17174569773,507427546]
    | 13 => ![1415604036873,104247140559,16578821656,534984929]
    | 15 => ![1580584564404,105812324688,20525432856,476441484]
    | 16 => ![2128523031867,116790530960,24311944466,348022850]
    | 17 => vx5
    | 18 => ![1503516604873,104922343648,17366966373,501974872]
    | 23 => ![1701400406873,107807311455,19433360961,441215106]
    | 24 => ![1537289548873,105312358879,17558891322,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt189,rt4,rt190,rt191,rt192,rt356,rt357,rt0,rt3,rt881,rt3,rt1,rt3,rt1,rt1,rt4,rt0,rt1,rt700,rt701,rt3,(195109771,1326077),rt188,rt242] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,(177612787,1471085),(177612787,1471085),rt148,rt37,rt37,rt37,rt148,rt37,rt37,rt37,rt148,rt37,rt37,rt702,rt702,rt188,rt242],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt2,rt1,rt0,rt703,rt323,rt4,rt0,rt358,rt2,rt0,rt0,rt0,rt1,rt2,rt0,rt3,rt1,rt2,rt0,(86881482,3143145),(60388393,4587047),rt1,(199631143,1288606),rt696,rt697] [rt26,rt26,rt26,rt26,rt26,rt26,rt149,rt149,rt2,rt1,rt359,rt117,rt117,rt117,rt359,rt117,rt117,rt117,rt359,rt117,(75268106,3651267),(118333440,2274936),(118333440,2274936),rt696,rt697],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt277,rt0,rt0,rt0,rt278,rt193,rt0,rt360,rt0,rt2,(182043976,1434361),rt0,rt0,rt2,rt0,rt0,rt2,rt0,rt2,(83097691,3297561),(57704409,4805525),(290610052,851092),(198038989,1301801),rt704,rt705] [rt17,rt17,rt17,rt17,rt17,rt17,rt150,rt150,rt4,(194233992,1333335),rt361,rt118,rt118,rt118,rt361,rt118,rt118,rt118,rt361,rt118,(71922789,3830372),rt1024,rt1024,rt704,rt705],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt1,rt6,rt2,rt2,rt2,rt45,rt2,rt61,rt4,rt0,rt4,rt1,rt4,rt0,rt2,rt2,rt7,rt6,rt6,rt279,rt225,rt1,rt466,rt69,rt73] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt2,rt1,rt52,rt16,rt16,rt16,rt52,rt16,rt16,rt16,rt52,rt16,rt226,rt143,rt143,rt69,rt73],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt2,rt1,rt1,rt0,rt4,rt45,rt2,rt61,rt1,rt0,rt0,rt11,rt1,rt1,rt2,rt0,rt2,rt0,rt0,rt279,rt225,rt3,rt466,rt69,rt73] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt1,rt1025,rt52,rt16,rt16,rt16,rt52,rt16,rt16,rt16,rt52,rt16,rt226,rt143,rt143,rt69,rt73],
quote90 11937 104526228055 5346641856 143169817 1855940 0 0 0 0 0 0 [rt11,rt0,rt0,rt1,rt2,rt1026,rt2,(119138835,2259463),rt0,rt3,rt0,rt0,rt0,rt3,rt1,rt0,rt3,rt1,rt3,(94889590,2866160),(65763456,4198183),rt3,(202819662,1262181),(142479112,1866348),(143220859,1855171)] [rt91,rt91,rt91,rt91,rt91,rt91,rt706,rt706,rt1,rt882,rt362,rt92,rt92,rt92,rt362,rt92,rt92,rt92,rt362,rt92,rt92,(120223468,2238625),(120223468,2238625),(142479112,1866348),(143220859,1855171)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt6,rt0,rt1,rt0,rt0,rt2,rt4,rt61,rt1,rt6,rt0,rt2,rt2,rt0,rt0,rt0,rt1,rt2,rt0,rt279,rt225,rt1,rt466,rt69,rt73] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt0,rt2,rt52,rt16,rt16,rt16,rt52,rt16,rt16,rt16,rt52,rt16,rt226,rt143,rt143,rt69,rt73],
quote90 11937 104731503790 5171022827 145547129 1820118 0 0 0 0 0 0 [rt0,rt0,rt0,rt2,rt2,(173480440,1505332),rt4,(120870458,2226195),rt0,rt4,(209322738,1225158),rt1,rt1,rt3,rt0,rt0,rt0,rt11,rt2,(95549644,2847014),(66220908,4169692),(298970367,821697),(203091025,1260371),(142550548,1865272),(143269731,1854435)] [rt93,rt93,rt93,rt93,rt93,rt93,rt707,rt707,rt0,rt2,rt363,rt94,rt94,rt94,rt363,rt94,rt94,rt94,rt363,rt94,rt94,(120384322,2235535),(120384322,2235535),(142550548,1865272),(143269731,1854435)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt1,rt4,rt6,rt4,rt6,rt114,rt7,rt708,rt6,rt1,rt7,rt7,rt0,rt6,rt2,rt4,rt2,rt2,rt1,(94147884,2890783),rt225,rt0,rt2,rt69,rt73] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt6,rt7,rt4,rt16,rt16,rt16,rt6,rt16,rt16,rt16,rt4,rt16,rt226,rt143,rt143,rt69,rt73],
quote90 11937 105811531901 5071139328 173944274 1501488 0 0 0 0 0 0 [rt4,rt2,rt4,rt4,rt1,rt0,rt1,rt6,rt1,rt1,rt0,rt0,rt0,rt0,rt4,rt0,rt8,rt6,rt6,(103434028,2618316),(68003844,4058646),rt3,(204148672,1254395),rt709,rt710] [rt21,rt21,rt21,rt21,rt21,rt21,rt151,rt151,rt4,rt1,rt2,rt95,rt95,rt95,rt1027,rt95,rt95,rt95,rt1027,rt95,rt95,rt1028,rt1028,rt709,rt710],
quote90 11937 116789733939 2084315976 170456489 1530393 0 0 0 0 0 0 [rt1,rt1,rt3,rt0,rt1,rt1,rt0,rt711,rt0,rt2,(246113329,1017269),rt2,rt2,rt0,rt0,rt1,rt0,rt0,rt0,(112343467,2403164),(78449524,3500260),rt3,(210345110,1219381),rt1029,rt1030] [rt27,rt27,rt27,rt27,rt27,rt27,rt280,rt280,rt2,rt0,rt364,rt119,rt119,rt119,rt364,rt119,rt119,rt119,rt364,rt119,(97779505,2782333),rt1031,rt1031,rt1029,rt1030],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt1,rt6,rt0,rt6,rt6,rt45,rt2,rt61,rt4,rt0,rt6,rt0,rt1,rt2,rt0,rt8,rt0,rt1,rt0,rt279,rt225,rt0,rt466,rt69,rt73] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt8,rt6,rt52,rt16,rt16,rt16,rt52,rt16,rt16,rt16,rt52,rt16,rt226,rt143,rt143,rt69,rt73],
quote90 11937 104921556735 5690248864 147177610 1796396 0 0 0 0 0 0 [rt1,rt4,rt0,rt3,rt1,rt2,rt1,(122058092,2203378),rt3,rt1,rt0,rt3,rt0,rt1,rt3,rt1,rt2,rt1,rt2,(96002342,2833883),(66534652,4150151),rt1,(203277140,1259320),(142599542,1864534),(143303250,1853930)] [rt96,rt96,rt96,rt96,rt96,rt96,rt712,rt712,(223956735,1142467),rt1,rt365,rt97,rt97,rt97,rt365,rt97,rt97,rt97,rt365,rt97,rt97,(120494643,2233415),(120494643,2233415),(142599542,1864534),(143303250,1853930)],
quote90 11937 107806432148 3129443073 164689428 1596292 0 0 0 0 0 0 [rt3,rt1,rt3,rt2,rt3,rt556,rt1,rt366,rt2,rt2,rt1,rt4,rt2,rt1,rt0,rt3,rt1,rt2,rt1,(100864447,2692850),(70307029,3918629),rt3,(205514935,1246675),rt713,rt714] [rt12,rt12,rt12,rt12,rt12,rt12,rt152,rt152,rt1,rt2,rt367,rt120,rt120,rt120,rt367,rt120,rt120,rt120,rt367,rt120,(87630697,3116649),rt1032,rt1032,rt713,rt714],
quote90 11937 105311564238 2163425147 148804093 1777810 0 0 0 0 0 0 [rt3,rt1,rt1,rt1,rt165,rt0,rt0,rt368,rt1,rt2,rt0,rt1,rt1,rt1,rt2,rt1,rt0,rt0,rt2,(96453930,2820784),(67178486,4110051),rt1,rt1,rt715,rt716] [rt13,rt13,rt13,rt13,rt13,rt13,rt153,rt153,rt1033,rt1,rt369,rt121,rt121,rt121,rt369,rt121,rt121,rt121,rt369,rt121,(83731280,3271705),rt1034,rt1034,rt715,rt716],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt3,rt0,rt2,rt1,rt2,rt0,rt2,rt370,rt2,rt1,rt1,rt2,rt2,rt0,rt2,rt0,rt0,rt2,rt2,(105845279,2558199),(73840118,3725642),(305882919,797393),(207610784,1234832),rt717,rt718] [rt14,rt14,rt14,rt14,rt14,rt14,rt154,rt154,rt0,rt2,rt371,rt122,rt122,rt122,rt371,rt122,rt122,rt122,rt371,rt122,(92034340,2964032),rt1035,rt1035,rt717,rt718]]
private theorem success : checkAll pk1_30_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201113436934128,41672109147871456,37028105107674968,49256776132810896,31860777149337368,45581463287911624,43788459817975808,51266821270748664⟩,⟨23201113167915976,38273928964739736,32603467504019748,44212431113785232,28999995118186000,41477022809857216,37537485533689584,46550661038302504⟩,⟨15838080510627688,30261570584777736,29284989004238764,36613601043515360,26939495505460164,34629829284602568,32707974895510464,39067978227012712⟩,⟨15838077839933984,28768610169566744,29284986333545060,35855022740686016,25250214659375924,33833809608699388,32707972224816760,38409659422005616⟩,⟨13442099442127510,27123823343115496,28062537236226020,34301530261464392,23448436646524280,32168680769416180,31594609062588472,36935739019182976⟩,⟨12471047050602958,27123822940367196,25138449274658016,32865988475046312,22311352470549076,31595401113679168,29416859983221728,35628197592454604⟩,⟨11073672758725296,24396958256042700,25138446471164084,31427901022152768,21272170428652440,29446826955803532,29087748663684432,34238090739496676⟩,⟨11073672459874868,24396957957192272,23380349458258808,30549032877538580,20422295323974744,29026004265306368,27716596783188660,33381670001839112⟩,⟨6347785421053956,23364723403349160,21622249777555260,29492797606997840,16931145500467912,27841539792078692,25646325245475244,32055776259563056⟩,⟨6347784825423584,21447321344924960,21622249181924888,28605974720726052,16931144904837540,26612198994576680,25646324649844872,31333584000373500⟩,⟨6347784707729904,21447321227231280,21622249064231208,28605974603032372,16931144787143860,26612198876883000,25646324532151192,31333583882679820⟩,⟨5837616880018235,19577851873640512,21622246136864420,27741319942290204,16815288329187982,25413589252691368,25646321604784404,30629444083342824⟩,⟨5837616469569131,19577851463191408,18991474183607616,25209213733696864,16002127070652230,24981311999349612,23790555786812812,29509809126003484⟩,⟨5837616139393671,12736534741020718,13729930767816762,19179054860508432,11936322500043530,18363958759502864,17897082689230578,22565397182663584⟩,⟨6015945916,5576556114205204,5849128102977455,11425678201236742,7409205323171676,13046440825344692,13258327410203216,18895562912376232⟩]
private theorem credit : claim92 pk1_30_10_0_0 mn introIndices startCap (flat92 52462868125221872) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_10_0_0 lg 52462868125221872 ≤ 94664101220102346 := by decide +kernel
theorem cert : Cert pk1_30_10_0_0 vx1 94664101220102346 := approve _ lg mn tickets _ success 52462868125221872 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_10_0_0 94664101220102346 ≤ 98566198395368122 := by decide +kernel
end pk1_30_10_0_0_v
namespace pk1_30_10_10_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
![0,0,0,687691841],
![975554278226,0,20496859268,0],
vx0,
vx0,
vx25,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,188894610729,4861862733,124368312],
![14764453557401,552466267919,171777492300,1761238135],
vx0,
![27564707872140,424415634493,0,0],
![22909134300221,117924425179,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883105220,96251993362,18379831433,466973182]
  | some i => match i.val with
    | 1 => ![339162323400,51041128462,8669967116,546763224]
    | 3 => ![693581342800,59423138920,14009949316,259446018]
    | 4 => ![554279434261,53828834459,11911107641,328445965]
    | 5 => vx26
    | 7 => ![1082221329199,92916394669,16168998046,534984794]
    | 9 => ![1095743564940,93341961280,16669089368,523186242]
    | 10 => vx26
    | 12 => ![1096516794199,93356523312,16680979783,522782538]
    | 13 => ![1152087060780,92916316774,16578821683,534984794]
    | 15 => ![1295872264440,97169749214,18867402058,454717652]
    | 16 => ![1766446603876,104074323940,22123154963,384578710]
    | 17 => ![1108724527199,93155995470,16360709688,528340588]
    | 18 => ![1170801166199,95050003504,17640319508,488423554]
    | 23 => ![1216805411199,96176609410,18333458456,468317920]
    | 24 => ![1060648871890,92916377214,15980669033,541511698]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt719,rt372,rt883,rt373,rt374,rt375,rt559,rt560,rt0,rt2,rt884,rt2,rt0,rt0,rt0,rt1,(194152371,1334012),rt1,rt0,rt720,rt721,rt1,rt885,rt81,rt58] [rt31,rt31,rt31,rt31,rt31,rt31,rt243,rt243,rt722,rt722,rt155,rt38,rt38,rt38,rt155,rt38,rt38,rt38,rt155,rt38,rt38,rt327,rt327,rt81,rt58],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt2,rt1,rt0,rt723,rt376,rt467,rt724,rt561,rt2,rt0,rt0,rt4,rt4,rt0,rt2,rt3,rt0,rt2,rt1,(82002656,3342250),(43333886,6444286),rt3,(192671731,1346283),rt311,rt312] [rt32,rt32,rt32,rt32,rt32,rt32,rt244,rt244,rt725,rt725,rt377,rt123,rt123,rt123,rt377,rt123,rt123,rt123,rt377,rt123,(71061722,3877405),(114208177,2358675),(114208177,2358675),rt311,rt312],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt562,rt2,rt563,rt2,rt2,rt378,rt726,rt564,rt0,rt0,(168826286,1549021),rt0,rt1,rt0,rt1,rt3,rt0,rt0,rt0,(77064205,3566015),(40678294,6871975),rt1,(191096418,1359338),rt313,rt314] [rt33,rt33,rt33,rt33,rt33,rt33,rt245,rt245,rt727,rt727,rt379,rt124,rt124,rt124,rt379,rt124,rt124,rt124,rt379,rt124,(66706909,4139422),(113274394,2380954),(113274394,2380954),rt313,rt314],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt0,rt6,rt6,rt7,rt8,rt82,rt0,rt115,rt4,rt1,rt0,rt1,rt4,rt0,rt7,rt6,rt0,rt6,rt6,rt380,rt728,rt1,(194159939,1333949),rt194,rt195] [rt5,rt5,rt5,rt5,rt5,rt5,rt74,rt74,rt0,rt0,rt156,rt18,rt18,rt18,rt156,rt18,rt18,rt18,rt156,rt18,rt729,rt1036,rt1036,rt194,rt195],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt0,rt1,rt0,rt0,rt0,rt82,rt1,rt115,rt2,rt0,rt2,rt3,rt0,rt3,rt0,rt2,rt2,rt1,rt4,rt380,(46015601,6059421),rt1,(194262540,1333099),rt468,rt469] [rt5,rt5,rt5,rt5,rt5,rt5,rt246,rt246,rt886,rt886,rt381,rt18,rt18,rt18,rt381,rt18,rt18,rt18,rt381,rt18,(75459371,3642188),(115151145,2336178),(115151145,2336178),rt468,rt469],
quote90 11937 93341173266 5754526058 133627255 1999731 0 0 0 0 0 0 [rt3,rt0,rt2,rt0,rt0,rt887,rt0,(103933085,2603840),rt1,rt1,rt0,rt1,rt2,rt1,rt3,rt0,(245618564,1020065),rt1,rt11,(87844724,3109232),(46273385,6025918),rt1,(194415459,1331831),rt470,rt471] [rt70,rt70,rt70,rt70,rt70,rt70,rt730,rt730,rt2,rt0,rt382,rt98,rt98,rt98,rt382,rt98,rt98,rt98,rt382,rt98,rt98,(115241790,2334333),(115241790,2334333),rt470,rt471],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt2,rt0,rt4,rt0,rt0,rt7,rt1,rt115,rt1,rt6,rt0,rt7,rt0,rt4,rt4,rt0,rt1,rt0,rt1,rt380,rt728,rt0,rt0,rt194,rt195] [rt5,rt5,rt5,rt5,rt5,rt5,rt74,rt74,rt0,rt0,rt156,rt18,rt18,rt18,rt156,rt18,rt18,rt18,rt156,rt18,rt729,rt1036,rt1036,rt194,rt195],
quote90 11937 93355737041 5603345424 133721533 1998310 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,rt2,rt2,rt1,(104006483,2602069),rt2,rt4,(192504694,1347667),rt0,rt3,rt6,rt2,rt2,rt2,rt3,rt0,(87872702,3108262),(46288123,6024003),rt3,(194424202,1331759),rt472,rt473] [rt71,rt71,rt71,rt71,rt71,rt71,rt731,rt731,rt0,rt1,rt383,rt99,rt99,rt99,rt383,rt99,rt99,rt99,rt383,rt99,rt99,(115246972,2334234),(115246972,2334234),rt472,rt473],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt0,rt0,rt4,rt2,rt4,rt2,rt4,rt732,rt7,rt0,rt4,rt6,rt0,rt8,rt0,rt4,rt7,rt2,rt4,(87632330,3116593),(47347496,5886323),rt2,(195052628,1326551),rt81,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt247,rt247,rt4,rt10,rt474,rt18,rt18,rt18,rt474,rt18,rt18,rt18,rt474,rt18,(77643500,3538518),(115619478,2327077),(115619478,2327077),rt81,rt58],
quote90 11937 97168962294 5404192939 158033198 1672351 0 0 0 0 0 0 [rt6,rt7,rt6,rt4,rt1,(190579756,1363620),rt2,(117502917,2290893),rt0,rt6,rt2,rt2,rt7,rt0,rt6,rt0,rt2,rt4,rt8,(93017225,2929968),(50088559,5554753),rt3,(196678642,1313075),(133835273,1996596),(138219431,1930534)] [rt733,rt733,rt733,rt733,rt733,rt733,(69859223,3943089),(69859223,3943089),rt0,rt0,(111115853,2432453),rt565,rt565,rt565,(111115853,2432453),rt565,rt565,rt565,(111115853,2432453),rt565,(82138473,3336707),(116583315,2308560),(116583315,2308560),(133835273,1996596),(138219431,1930534)],
quote90 11937 104073537028 2842777811 187484293 1389274 0 0 0 0 0 0 [rt11,rt0,rt3,rt3,rt3,rt1,rt3,(137600157,1939866),rt3,rt2,(220557144,1161677),rt0,rt0,rt2,rt1,rt1,rt2,rt1,rt2,(100677820,2698263),(59059398,4692182),rt1,(202000196,1268972),(135236167,1975487),(139177831,1916093)] [rt734,rt734,rt734,rt734,rt734,rt734,(89760025,3042853),(89760025,3042853),rt1,rt1,(131016655,2039068),rt10,rt10,rt10,(131016655,2039068),rt10,rt10,rt10,(131016655,2039068),rt10,(96849438,2809311),(119737721,2247957),(119737721,2247957),(135236167,1975487),(139177831,1916093)],
quote90 11937 93155213694 6104213960 135210282 1975877 0 0 0 0 0 0 [rt1,rt6,rt0,rt6,rt6,rt873,rt1,rt1037,rt10,rt0,rt6,rt1,rt2,rt0,rt0,rt6,rt0,rt2,rt4,(87119125,3134379),(46520847,5993757),rt1,(194562255,1330615),rt735,rt736] [rt36,rt36,rt36,rt36,rt36,rt36,rt475,rt475,rt7,rt6,rt384,rt125,rt125,rt125,rt384,rt125,rt125,rt125,rt384,rt125,(76287906,3602862),(115328804,2332662),(115328804,2332662),rt735,rt736],
quote90 11937 95049213025 6018009028 142780619 1861805 0 0 0 0 0 0 [rt0,rt1,rt2,rt3,rt0,rt0,(222604933,1150106),(109928333,2460785),rt11,rt3,rt0,rt3,rt1,rt3,rt3,rt3,rt0,rt2,rt1,(90129971,3030032),(47704253,5839957),rt3,(195264258,1324797),rt737,rt738] [rt100,rt100,rt100,rt100,rt100,rt100,rt739,rt739,rt1038,rt0,rt385,rt126,rt126,rt126,rt385,rt126,rt126,rt126,rt385,rt126,(78228533,3510750),(115744924,2324667),(115744924,2324667),rt737,rt738],
quote90 11937 96175826468 3770486125 148390884 1782532 0 0 0 0 0 0 [rt3,rt1,rt1,rt3,rt3,rt0,(231269170,1101148),rt1039,rt3,rt0,(201022625,1277074),rt2,rt0,rt2,rt0,rt1,rt4,rt4,rt1,(91760887,2973509),(48581258,5733803),rt1,(195784503,1320485),rt740,rt741] [rt30,rt30,rt30,rt30,rt30,rt30,rt476,rt476,rt1,rt888,rt386,rt127,rt127,rt127,rt386,rt127,rt127,rt127,rt386,rt127,(79666703,3442487),(116053304,2318743),(116053304,2318743),rt740,rt741],
quote90 11937 92915582784 2971038020 129347411 2064221 0 0 0 0 0 0 [(319613329,749118),rt1,rt3,rt0,rt664,rt656,rt0,(99683578,2727103),rt3,rt0,rt2,rt1,rt0,rt0,rt2,rt1,rt1,rt0,rt1,(86224912,3169940),(45604354,6115406),rt3,(194018586,1335120),rt742,rt743] [rt44,rt44,rt44,rt44,rt44,rt44,rt744,rt744,rt745,rt745,rt387,rt128,rt128,rt128,rt387,rt128,rt128,rt128,rt387,rt128,(74784982,3674198),(115006539,2339628),(115006539,2339628),rt742,rt743],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt4,rt1,rt11,rt0,rt1,rt0,rt2,rt566,rt2,rt0,(201261662,1275093),rt2,rt0,rt0,rt1,rt3,rt1,rt1,rt0,(91870000,2969727),(48639932,5726833),rt3,rt0,rt477,rt478] [rt19,rt19,rt19,rt19,rt19,rt19,rt248,rt248,rt746,rt746,rt388,rt129,rt129,rt129,rt388,rt129,rt129,rt129,rt388,rt129,(79762921,3437920),(116073936,2318346),(116073936,2318346),rt477,rt478]]
private theorem success : checkAll pk1_30_10_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541514558498190,34012510269435520,29368506229239032,41597177254374960,24201178270901432,37921864409475680,36128860939539872,43607222392312720⟩,⟨15541513256592186,30614329053415940,24943867592695956,36552831202461448,21340395206862212,33817422898533424,29877885622365788,38891061126978720⟩,⟨15541512797353762,23124031704769364,21625389132479720,28954001171756308,19330115671530164,26970229412843516,25048375023751424,31408378355253664⟩,⟨11210366553090650,22339172772731912,21625387420683532,28195423827824476,18926062563977308,26179408910279804,25048373311955236,30750060509144088⟩,⟨9013089507970194,20923561233771816,20678557376778332,26774591881280836,17382713636245980,24814598597659180,24067778496562656,29303907906052764⟩,⟨9013089198246502,20923560924048124,18345463493293012,25604385442055340,16431619675581858,24372434951130108,22232435473698056,28087675246855464⟩,⟨6688215874515146,18707036369314668,18345461703675104,24253508043138616,15521996770681476,22572533371280020,21933435839433608,26786904814817256⟩,⟨6688215113397458,18707035608196980,16888305213912418,23560198322792932,14785847601549926,22250407859998552,20778363529654448,26035115181552036⟩,⟨1788363184509172,17631670676733522,15431146674544470,22703013497672900,11539273731313496,21276037532853396,18973283424714736,24886433241455420⟩,⟨1788363039746684,15846509124396462,15431146529781982,21883648077064952,11539273586551008,20178937241438524,18973283279952248,24220162694806660⟩,⟨1788362914856144,15846508999505922,15431146404891442,21883647952174412,11539273461660468,20178937116547984,18973283155061708,24220162569916120⟩,⟨1788361283592952,14105974995857518,15431144773628250,21084765176961904,11539271830397276,19109262842298720,18973281523798516,23570547296813808⟩,⟨1788359614211976,14105973326476542,13157345855908058,19921631810730196,10816980490882648,18738647258366544,17395246210484546,22611785891856852⟩,⟨1788359192289328,9062891928155718,8609750937306978,13916474054775292,7205531718291732,12922370210681494,12302264075355474,16656845179034472⟩,⟨1372724566,4824751071748484,3816175407811587,8640925106835505,4790483752094835,9666991056138402,8606657787181857,13483165091225422⟩]
private theorem credit : claim92 pk1_30_10_10_0 mn introIndices startCap (flat92 44803276197870504) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_10_10_0 lg 44803276197870504 ≤ 81821283386740376 := by decide +kernel
theorem cert : Cert pk1_30_10_10_0 vx1 81821283386740376 := approve _ lg mn tickets _ success 44803276197870504 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_10_10_0 81821283386740376 ≤ 85522492974182372 := by decide +kernel
end pk1_30_10_10_0_v
namespace pk1_30_10_2_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
vx0,
![1204473439575,93749517951,23343657134,0],
vx0,
![620294949936,0,0,620626839],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,710795604376,0,0],
![14485249214657,0,148639679482,1837787190],
![0,420666823468,0,0],
![29925221619630,0,38806145830,0],
![22461283544191,113508323942,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883105219,96252092009,18379831467,466973921]
  | some i => match i.val with
    | 1 => ![339162338036,51041097717,8669967150,546762936]
    | 3 => ![693581342799,59423138920,14009949350,259446018]
    | 4 => ![554279434260,53828834459,11911107675,328445965]
    | 5 => ![1073148337244,92916377413,16168998042,540019383]
    | 7 => ![1082221329198,92916377413,16168998046,534985239]
    | 9 => ![1097290610198,94041558393,16532745909,526623207]
    | 10 => ![1073148418899,92916377413,16168998046,540019383]
    | 12 => ![1098311101089,94059869673,16548120567,526056915]
    | 13 => ![1152087192198,92916377413,16578821717,534984794]
    | 15 => ![1325810357198,98162082921,18636600778,460224082]
    | 16 => ![1740059294759,105631607697,22324368806,380712906]
    | 17 => ![1119377263198,92916377413,16168998046,534984794]
    | 18 => ![1247686856198,93415772925,16568361224,521144048]
    | 23 => ![1260359844831,96981915037,17629547942,488735944]
    | 24 => ![1075862047979,93655071061,15757091442,549260394]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt719,rt372,rt883,rt373,rt374,rt375,rt559,rt560,rt1,rt1,rt881,rt0,rt2,rt1,rt3,rt3,rt0,rt0,rt0,rt700,rt701,rt3,(195109771,1326077),rt188,rt242] [rt31,rt31,rt31,rt31,rt31,rt31,rt243,rt243,rt1040,rt1040,rt148,rt37,rt37,rt37,rt148,rt37,rt37,rt37,rt148,rt37,rt37,rt702,rt702,rt188,rt242],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,rt1041,rt1,rt723,rt376,rt467,rt724,rt561,rt0,rt1,(194319273,1332629),rt0,rt0,rt3,rt0,rt3,rt0,rt4,rt0,(88701004,3079556),(59522961,4655510),rt1,(199117764,1292861),rt1042,rt1043] [rt32,rt32,rt32,rt32,rt32,rt32,rt244,rt244,(211786147,1211239),rt0,rt747,rt196,rt196,rt196,rt747,rt196,rt196,rt196,rt747,rt196,rt196,(118029130,2280783),(118029130,2280783),rt1042,rt1043],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt562,rt4,rt0,rt2,rt2,rt378,rt726,rt564,rt2,rt0,(183500502,1422290),rt1,rt0,rt2,rt1,rt3,rt1,rt1,rt0,(83762553,3270428),(56867369,4879415),rt1,(197542451,1305916),rt1044,rt1045] [rt33,rt33,rt33,rt33,rt33,rt33,rt245,rt245,(199994902,1285591),(199994902,1285591),rt748,rt197,rt197,rt197,rt748,rt197,rt197,rt197,rt748,rt197,rt197,(117095347,2298723),(117095347,2298723),rt1044,rt1045],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt2,rt7,rt2,rt4,rt8,rt82,rt0,rt8,rt8,rt2,(204539829,1252185),rt1,rt4,rt2,rt6,rt6,rt6,rt2,rt4,rt479,rt1046,rt0,(200605971,1280527),rt188,rt480] [rt5,rt5,rt5,rt5,rt5,rt5,rt74,rt74,rt0,rt0,rt328,rt64,rt64,rt64,rt4,rt64,rt64,rt64,rt328,rt64,rt64,rt889,(118911280,2263835),rt188,rt480],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt2,rt2,rt2,rt0,rt2,rt82,rt2,rt115,rt0,rt2,rt1,rt1,rt2,rt1,rt2,rt0,rt1,rt1,rt0,rt479,(62204675,4447220),rt3,(200708572,1279677),rt1047,rt1048] [rt5,rt5,rt5,rt5,rt5,rt5,rt246,rt246,rt1,rt1,rt749,rt198,rt198,rt198,rt749,rt198,rt198,rt198,rt749,rt198,rt198,rt889,(118972098,2262667),rt1047,rt1048],
quote90 11937 94040671672 5729017524 133815921 1996888 0 0 0 0 0 0 [rt3,rt0,rt2,rt0,rt1,(166997372,1569920),rt2,(103091460,2628252),rt1,rt1,rt0,rt3,rt2,rt3,rt3,rt2,rt1,rt0,rt1,(94222264,2888205),(62491953,4426982),rt3,(200878987,1278264),(141968231,1874046),(142871348,1860438)] [rt281,rt281,rt281,rt281,rt281,rt281,rt1049,rt1049,rt2,rt2,rt750,rt199,rt199,rt199,rt750,rt199,rt199,rt199,rt750,rt199,rt199,(119073113,2260726),(119073113,2260726),(141968231,1874046),(142871348,1860438)],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt4,rt1,rt0,rt2,rt1,rt4,rt1,rt115,rt0,rt8,rt0,rt7,rt0,rt0,rt0,rt4,rt1,rt4,rt3,rt479,rt1046,rt0,(200605971,1280527),rt751,rt480] [rt5,rt5,rt5,rt5,rt5,rt5,rt74,rt74,rt2,rt0,rt328,rt64,rt64,rt64,rt328,rt64,rt64,rt64,rt328,rt64,rt64,rt889,(118911280,2263835),rt751,rt480],
quote90 11937 94059071449 5576616030 133940363 1995013 0 0 0 0 0 0 [rt1,rt1,rt1,rt0,rt0,(167152670,1568145),rt0,(103186365,2625499),rt0,rt2,(206494069,1241142),rt2,rt1,rt2,rt0,rt0,rt1,rt3,rt1,(94258440,2886951),(62511406,4425612),(298103445,824745),(200890527,1278169),(141971269,1874001),(142873426,1860407)] [rt282,rt282,rt282,rt282,rt282,rt282,rt1050,rt1050,rt1,rt2,rt752,rt200,rt200,rt200,rt752,rt200,rt200,rt200,rt752,rt200,rt200,(119079953,2260594),(119079953,2260594),(141971269,1874001),(142873426,1860407)],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt0,rt10,rt8,rt6,rt4,rt114,rt4,rt732,rt6,rt0,rt6,rt4,rt1,rt4,rt2,rt8,rt7,rt0,rt0,(94330678,2884448),(63536571,4353395),rt1,(201498660,1273129),rt1051,rt1052] [rt5,rt5,rt5,rt5,rt5,rt5,rt247,rt247,rt8,rt2,rt7,rt201,rt201,rt201,rt6,rt201,rt201,rt201,(140948760,1889408),rt201,rt201,rt889,(119440431,2253669),rt1051,rt1052],
quote90 11937 98161225677 5365954670 157937224 1673448 0 0 0 0 0 0 [rt2,rt7,rt8,rt4,rt0,rt0,rt0,rt6,rt0,rt2,rt1,rt2,rt7,rt2,rt6,rt0,rt8,rt4,rt2,(99172511,2741927),(66848358,4130613),rt3,(203463232,1258268),(142648531,1863795),rt1053] [rt283,rt283,rt283,rt283,rt283,rt283,rt1054,rt1054,rt0,rt0,rt1055,rt202,rt202,rt202,rt2,rt202,rt202,rt202,rt4,rt202,rt202,(120604951,2231296),(120604951,2231296),(142648531,1863795),rt1053],
quote90 11937 105630764225 2749896472 189189495 1375142 0 0 0 0 0 0 [rt11,rt0,rt11,rt3,rt1,rt1,rt1,(138842218,1921150),rt3,rt2,(236268545,1072898),rt2,rt2,rt2,rt0,rt1,rt0,rt0,rt2,(107849612,2510379),(74745436,3676191),rt3,(208147824,1231797),(143881745,1845213),(144180449,1840712)] [rt284,rt284,rt284,rt284,rt284,rt284,rt1056,rt1056,rt3,rt3,rt753,rt203,rt203,rt203,rt753,rt203,rt203,rt203,rt753,rt203,rt203,(123381792,2177947),(123381792,2177947),(143881745,1845213),(144180449,1840712)],
quote90 11937 92915508260 6112114985 136509397 1956302 0 0 0 0 0 0 [rt0,rt7,rt1,rt2,rt4,rt2,rt2,rt115,rt6,rt2,rt6,rt2,rt4,rt0,rt0,rt7,rt1,rt1,rt0,rt479,(62913001,4397322),rt0,(201128755,1276194),(142033982,1873056),(142916331,1859760)] [rt5,rt5,rt5,rt5,rt5,rt5,rt1057,rt1057,rt6,rt4,rt890,rt204,rt204,rt204,rt890,rt204,rt204,rt204,rt890,rt204,rt204,rt889,(119221166,2257881),(142033982,1873056),(142916331,1859760)],
quote90 11937 93414849221 6072269634 140409769 1897530 0 0 0 0 0 0 [rt0,rt1,rt1,rt1,rt0,(167357121,1565809),(209205455,1225821),(103311307,2621875),rt3,rt11,rt0,rt3,rt0,rt3,rt11,rt11,rt2,rt0,rt2,(94306065,2885301),(65359042,4225012),rt3,(202579761,1264169),(142415958,1867300),(143177654,1855822)] [rt285,rt285,rt285,rt285,rt285,rt285,rt1058,rt1058,(225169018,1135617),rt1,rt754,rt205,rt205,rt205,rt754,rt205,rt205,rt205,rt754,rt205,rt205,(118840460,2265196),(120081265,2241357),(142415958,1867300),(143177654,1855822)],
quote90 11937 96981056968 3726104308 149402877 1770968 0 0 0 0 0 0 [rt1,rt3,rt3,rt3,(241500612,1043334),rt2,(222470290,1150867),(109861842,2462371),rt3,rt0,rt1,rt0,rt0,rt0,rt0,rt3,rt1,rt0,rt0,(96802975,2810659),(65600639,4208323),rt1,(202723078,1262981),(142453686,1866731),(143203464,1855433)] [rt755,rt755,rt755,rt755,rt755,rt755,(68357387,4036627),(68357387,4036627),(231130741,1101930),(231130741,1101930),(145527664,1820412),rt481,rt481,rt481,(145527664,1820412),rt481,rt481,rt481,(145527664,1820412),rt481,rt481,(120166217,2239725),(120166217,2239725),(142453686,1866731),(143203464,1855433)],
quote90 11937 93654282713 2922910845 131202685 2036265 0 0 0 0 0 0 [rt1,rt3,rt3,rt1,(215850524,1188272),rt1012,rt1059,rt1060,rt3,rt0,rt4,rt0,rt0,rt2,rt1,rt3,rt1,rt2,rt0,(92397195,2951456),(62083448,4455759),rt0,(200636659,1280273),(141904438,1875008),(142827705,1861096)] [rt43,rt43,rt43,rt43,rt43,rt43,rt1061,rt1061,rt1,(220611323,1161371),rt756,rt206,rt206,rt206,rt756,rt206,rt206,rt206,rt756,rt206,rt206,(118929471,2263485),(118929471,2263485),(141904438,1875008),(142827705,1861096)],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt0,rt1,rt1,rt0,rt0,rt0,rt0,rt566,rt0,rt0,(215935878,1187790),rt0,rt2,rt2,rt1,rt3,rt2,rt4,rt0,(98568348,2759452),(64829007,4262350),rt0,(202265341,1266775),rt1062,rt1063] [rt19,rt19,rt19,rt19,rt19,rt19,rt248,rt248,(235345817,1078112),(235345817,1078112),rt757,rt207,rt207,rt207,rt757,rt207,rt207,rt207,rt757,rt207,rt207,(119894889,2244938),(119894889,2244938),rt1062,rt1063]]
private theorem success : checkAll pk1_30_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15542157827768508,34013153538705836,29369149498509348,41597820523645264,24201821540171744,37922507678746000,36129504208810192,43607865661583040⟩,⟨15542156514467056,30614972311290812,24944510850570828,36553474460336312,21341038464737080,33818066156408284,29878528880240660,38891704384853592⟩,⟨15542156046512580,23124674953928180,21626032381638528,28954644420915132,19330758920688980,26970872662002332,25049018272910228,31409021604412472⟩,⟨11202200384422310,22339810481606904,21626025129558516,28196061536699472,18926700272852288,26180046619154796,25049011020830216,30750698218019068⟩,⟨9013727788195552,20923079646990692,20678395304499748,26775128355414708,17383351916471336,24815122605741028,24068416776788012,29304535797901440⟩,⟨9013727537529888,20923079396325028,18345461550573248,25604718363064244,16432258014865244,24372844746126464,22233001053662904,28088251255878752⟩,⟨6678986912767465,18706756861980596,18345453375601004,24253772261103760,15522555965291988,22572923508955588,21933951378452996,26787449154200920⟩,⟨6678986463744351,18706756412957484,16887144618723698,23560394887190252,14785591428558500,22250742506017892,20778744679113004,26035613156827824⟩,⟨1788854819851916,17631985962015148,15428827160213482,22703081943292744,11539765366656216,21276352818135020,18973377917031628,24886825515252072⟩,⟨1788854023486104,15846843628504182,15428826363847670,21883446805171524,11539764570290404,20179271745546244,18973377120665816,24220520764157196⟩,⟨1788853886168684,15846843491186762,15428826226530250,21883446667854104,11539764432972984,20179271608228824,18973376983348396,24220520626839776⟩,⟨1788845112600128,14106321718901682,15428817452961694,21084294411074024,11539755659404428,19109609565342880,18973368209779840,23570865497410380⟩,⟨1788832041624412,14106308647925966,13155475658592384,19921285891402916,10817452918295060,18738982579815964,17395238672619392,22612048742965108⟩,⟨1788831845468858,9063283609335354,8608818015649640,13916048868909538,7206004371471246,12922761891861122,12302001711100320,16656823962862936⟩,⟨7101409676,4824756800433594,3816181136496697,8640930835520615,4790489480779945,9666996784823512,8606663515866967,13483170819910532⟩]
private theorem credit : claim92 pk1_30_10_2_0 mn introIndices startCap (flat92 44803911320069440) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_10_2_0 lg 44803911320069440 ≤ 85418254614342165 := by decide +kernel
theorem cert : Cert pk1_30_10_2_0 vx1 85418254614342165 := approve _ lg mn tickets _ success 44803911320069440 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_10_2_0 85418254614342165 ≤ 89119464201784161 := by decide +kernel
end pk1_30_10_2_0_v
namespace pk1_30_10_8_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
vx27,
vx28,
vx0,
vx29,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,744384068885,5333411803,124368312],
![14764453557401,0,171305943230,1728127895],
vx0,
![27564707872140,421597340645,0,0],
![22909134300221,129050354092,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732042954,111149038616,21550214577,395586230]
  | some i => match i.val with
    | 1 => ![339162325804,51041102788,8669967115,546763224]
    | 3 => ![738978223027,59395480719,13236652567,259662526]
    | 4 => vx30
    | 5 => vx11
    | 7 => vx11
    | 9 => ![1443199389864,105656830049,19104550518,524061112]
    | 10 => vx11
    | 12 => ![1461010009884,105902685843,19378493182,517010710]
    | 13 => ![1415604036873,104247294281,16578821642,534984929]
    | 15 => ![1580584564404,106932075429,20525432822,476441484]
    | 16 => ![2128523030080,116790530960,24311944454,348022850]
    | 17 => vx11
    | 18 => ![1484313766134,105339844673,18546433545,508336948]
    | 23 => ![1701400406873,107627865084,19433360961,441215106]
    | 24 => ![1537289548873,105312358520,17558891322,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt189,rt0,rt190,rt191,rt192,rt356,rt357,rt2,rt1,rt884,rt3,rt2,rt11,(243893898,1029810),rt0,rt0,rt2,rt1,rt720,rt721,rt3,rt885,rt81,rt58] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt758,rt758,rt155,rt38,rt38,rt38,rt155,rt38,rt38,rt38,rt155,rt38,rt38,rt327,rt327,rt81,rt58],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt2,rt444,rt4,rt703,rt323,rt389,rt482,rt358,rt0,rt1,rt2,rt0,rt0,rt0,rt0,rt1,rt0,rt1,rt2,(80183134,3417974),(44199318,6314418),rt1,(193185110,1342028),rt692,rt693] [rt26,rt26,rt26,rt26,rt26,rt26,rt149,rt149,(148775632,1778136),rt4,rt390,rt130,rt130,rt130,rt390,rt130,rt130,rt130,rt390,rt130,(72480912,3799885),(114512487,2351415),(114512487,2351415),rt692,rt693],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt277,rt2,rt1,rt2,rt2,rt193,rt0,rt360,rt0,rt0,(167369760,1565664),rt1,rt1,rt1,rt0,rt1,rt2,rt2,rt2,(76399343,3597573),(41515334,6732604),rt1,(191592956,1355223),rt329,rt330] [rt17,rt17,rt17,rt17,rt17,rt17,rt150,rt150,rt759,rt759,rt391,rt131,rt131,rt131,rt391,rt131,rt131,rt131,rt391,rt131,(68079543,4053932),rt760,rt760,rt329,rt330],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt0,rt4,rt6,rt4,rt2,rt2,rt0,rt8,rt4,rt1,rt0,rt0,rt6,rt0,rt7,rt7,rt7,rt7,rt7,rt286,rt227,rt1,rt261,rt34,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt304,rt304,rt40,rt22,rt22,rt22,rt40,rt22,rt22,rt22,rt40,rt22,rt228,rt72,rt72,rt34,rt39],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt1,rt2,rt0,rt0,rt0,rt2,rt0,rt61,rt2,rt1,rt2,rt3,rt0,rt1,rt0,rt4,rt2,rt0,rt0,rt286,rt227,rt3,rt261,rt34,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt304,rt304,rt40,rt22,rt22,rt22,rt40,rt22,rt22,rt22,rt40,rt22,rt228,rt72,rt72,rt34,rt39],
quote90 11937 105656025849 5305441640 161902900 1628133 0 0 0 0 0 0 [rt1,rt2,rt2,rt4,rt2,rt761,rt1,(132783920,2012438),rt1,rt1,rt1,rt11,rt0,rt3,rt3,rt2,rt1,rt1,rt3,(93392427,2916965),(49195714,5660813),(317570470,756300),(196149001,1317465),rt331,rt332] [rt59,rt59,rt59,rt59,rt59,rt59,rt762,rt762,rt763,rt763,rt392,rt101,rt101,rt101,rt392,rt101,rt101,rt101,rt392,rt101,rt101,rt764,rt764,rt331,rt332],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt6,rt2,rt0,rt1,rt1,rt2,rt2,rt61,rt0,rt6,rt2,rt6,rt0,rt4,rt2,rt0,rt2,rt1,rt1,rt286,rt227,rt0,rt0,rt34,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt304,rt4,rt40,rt22,rt22,rt22,rt40,rt22,rt22,rt22,rt40,rt22,rt228,rt72,rt72,rt34,rt39],
quote90 11937 105901889566 5126543697 164224448 1601605 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt2,rt0,rt2,(134474924,1986958),rt0,rt2,rt1,rt0,rt3,rt1,rt0,rt2,rt4,rt3,rt6,(94036998,2894626),(49535250,5620480),rt3,(196350416,1315795),rt333,rt334] [rt60,rt60,rt60,rt60,rt60,rt60,rt765,rt765,rt891,rt891,rt393,rt102,rt102,rt102,rt393,rt102,rt102,rt102,rt393,rt102,rt102,rt766,rt766,rt333,rt334],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt0,rt8,rt2,rt7,rt2,rt114,rt0,rt6,rt2,rt2,rt2,rt2,rt4,rt6,rt4,rt7,rt6,rt1,rt2,(87449536,3122928),rt227,rt0,rt261,rt34,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt7,rt6,rt40,rt132,rt132,rt132,rt40,rt132,rt132,rt132,rt7,rt132,rt228,rt72,rt72,rt34,rt39],
quote90 11937 106931268584 5027988696 173944274 1501488 0 0 0 0 0 0 [rt6,rt6,rt6,rt4,rt0,rt0,rt2,rt6,rt0,rt0,rt4,rt4,rt4,rt2,rt4,rt0,rt7,rt2,rt6,(96735680,2812611),(51814769,5367636),rt1,(197702640,1304589),rt767,rt768] [rt21,rt21,rt21,rt21,rt21,rt21,rt151,rt151,rt2,rt0,rt394,rt133,rt133,rt133,rt394,rt133,rt133,rt133,rt394,rt133,(84969224,3221184),rt1064,rt1064,rt767,rt768],
quote90 11937 116789733939 2084315976 206033356 1243745 0 0 0 0 0 0 [rt3,rt1,rt3,rt2,rt0,rt4,rt1,rt711,rt0,rt1,(231439114,1100187),rt0,rt2,rt2,rt0,rt3,rt1,rt0,rt2,(105645119,2562974),(62260449,4443291),rt3,rt1,rt335,rt336] [rt27,rt27,rt27,rt27,rt27,rt27,rt280,rt280,rt0,rt0,rt395,rt134,rt134,rt134,rt395,rt134,rt134,rt134,rt395,rt134,(102098729,2657048),rt769,rt769,rt335,rt336],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt1,rt6,rt0,rt7,rt4,rt45,rt0,rt61,rt4,rt0,rt6,rt2,rt1,rt2,rt0,rt4,rt0,rt0,rt1,rt286,rt227,rt0,rt261,rt34,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt4,rt4,rt40,rt22,rt22,rt22,rt40,rt22,rt22,rt22,rt40,rt22,rt228,rt72,rt72,rt34,rt39],
quote90 11937 105339062915 5676387729 157173095 1682180 0 0 0 0 0 0 [rt2,rt1,rt2,(281006516,884857),rt2,rt0,rt3,(129338753,2064351),rt11,rt3,rt0,rt3,rt0,rt1,(323418842,735738),rt3,rt2,rt2,rt3,(92079211,2962477),(49979501,5567708),rt3,(196613948,1313611),(133818243,1996853),(138207780,1930710)] [rt287,rt287,rt287,rt287,rt287,rt287,rt1065,rt1065,rt1066,rt1066,rt770,rt249,rt249,rt249,rt770,rt249,rt249,rt249,rt770,rt249,(81959633,3344005),(116544967,2309297),(116544967,2309297),(133818243,1996853),(138207780,1930710)],
quote90 11937 107627056160 3139329724 164689428 1596292 0 0 0 0 0 0 [rt3,rt0,rt11,rt1,rt1,rt0,rt1,rt366,rt0,rt2,(206291776,1242285),rt4,rt0,rt0,rt0,rt3,rt2,rt2,rt0,(94166099,2890151),(54117954,5133964),rt3,(199068903,1293266),rt337,rt338] [rt12,rt12,rt12,rt12,rt12,rt12,rt152,rt152,(182161924,1433383),rt0,rt396,rt135,rt135,rt135,rt396,rt135,rt135,rt135,rt396,rt135,(88746136,3077992),rt771,rt771,rt337,rt338],
quote90 11937 105311564238 2163425147 148804093 1777810 0 0 0 0 0 0 [rt1,rt1,rt3,rt3,rt165,rt2,rt1,rt368,rt3,rt0,rt0,rt0,rt0,rt2,rt0,rt1,rt1,rt0,rt1,(89755582,3043007),(50989411,5456870),rt3,(197213033,1308646),rt339,rt340] [rt13,rt13,rt13,rt13,rt13,rt13,rt153,rt153,rt772,rt772,rt397,rt136,rt136,rt136,rt397,rt136,rt136,rt136,rt397,rt136,(83615748,3276419),rt773,rt773,rt339,rt340],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt1,rt0,rt0,rt2,rt1,rt2,rt2,rt370,rt2,rt0,(217203392,1180628),rt0,rt0,rt0,rt1,rt4,rt0,rt4,rt2,(99146931,2742669),(57651043,4810236),rt3,(201164751,1275896),rt341,rt342] [rt14,rt14,rt14,rt14,rt14,rt14,rt154,rt154,rt2,rt4,rt398,rt137,rt137,rt137,rt398,rt137,rt137,rt137,rt398,rt137,(94539925,2877196),rt774,rt774,rt341,rt342]]
private theorem success : checkAll pk1_30_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201171522369668,41672167233306992,37028163193110512,49256834218246432,31860835234772908,45581521373347168,43788517903411344,51266879356184208⟩,⟨23201171292855708,38273987089679472,32603525628959480,44212489238724960,29000053243125732,41477080934796944,37537543658629312,46550719163242240⟩,⟨22185864220353920,29528721066466836,29285047135847500,36613659175124096,26939553637068896,34629887416211304,32708033027119200,39068036358621448⟩,⟨15838124387360242,28768656716993000,29285032880971316,35855069288112272,25250261206802180,33833856156125644,32708018772243016,38409705969431872⟩,⟨13442133672117348,27123857573105332,28062571466215856,34301564491454228,23448470876514116,32168714999406016,31594643292578308,36935773249172808⟩,⟨12471081173565376,27123857063329584,25138483397620404,32866022598008700,22311386593511464,31595435236641564,29416894106184116,35628231715416992⟩,⟨11073694727504032,24396980224821440,25138468439942820,31427922990931504,21272192397431176,29446848924582272,29087770632463168,34238112708275412⟩,⟨11073694552515960,24396980049833368,23380371550899900,30549054970179672,20422317416615836,29026026357947464,27716618875829752,33381692094480184⟩,⟨6347793720936464,23364731703231692,21622258077437784,29492805906880364,16931153800350414,27841548091961220,25646333545357768,32055784559445572⟩,⟨6347793125307928,21447329644809324,21622257481809248,28605983020610412,16931153204721878,26612207294461048,25646332949729232,31333592300257848⟩,⟨6347793010117420,21447329529618816,21622257366618740,28605982905419904,16931153089531370,26612207179270540,25646332834538724,31333592185067340⟩,⟨5837612714321780,19577847707944068,21622241971167976,27741315776593760,16815284163491526,25413585086994924,25646317439087960,30629439917646364⟩,⟨5837611703913564,19577846697535852,18991469417952060,25209208968041252,16002122304996664,24981307233694052,23790551021157256,29509804360347924⟩,⟨5837611373738116,13952315373594756,11506775559684496,19179050094852868,11936317734387974,18363953993847316,17897077923575028,22565392417008032⟩,⟨1250290364,5576551348549652,5849123337321903,11425673435581190,7409200557516124,13046436059689140,13258322644547664,18895558146720680⟩]
private theorem credit : claim92 pk1_30_10_8_0 mn introIndices startCap (flat92 52462927479655472) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_10_8_0 lg 52462927479655472 ≤ 91094237122063522 := by decide +kernel
theorem cert : Cert pk1_30_10_8_0 vx1 91094237122063522 := approve _ lg mn tickets _ success 52462927479655472 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_10_8_0 91094237122063522 ≤ 94996334297329298 := by decide +kernel
end pk1_30_10_8_0_v
namespace pk1_30_12_12_0_v
private def lg : Ledger := ⟨vx1,![597245532740,84294032014,253951401,441017534],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1975168618,2695565974,235108990],
vx0,
![666356259441,38759498874,3654761374,0],
![0,0,9377528946,0],
vx0,
![0,95318438534,0,1509080648],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,244392178263,9729504781,146191221],
![15080393019656,505223830331,171769241756,1195462763],
vx0,
![27564707872140,415125698857,0,0],
![22909134300221,138164101606,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2489703132503,121687412200,23726710542,356842674]
  | some i => match i.val with
    | 1 => ![339162332107,51041099753,8669966981,546762990]
    | 3 => ![690149252802,59262243525,14068412043,271202216]
    | 4 => ![888122907802,69126195855,19462919193,199191141]
    | 5 => vx12
    | 7 => vx12
    | 9 => ![1755468292573,120380870926,23712816741,515559476]
    | 10 => vx12
    | 12 => ![1768532068542,122207575470,21722626219,511244934]
    | 13 => ![1696653596542,113546458383,16578821874,534984794]
    | 15 => ![1896153804223,120893817570,21054895544,476471274]
    | 16 => ![2599332546542,128648870770,24771470202,341098472]
    | 17 => vx12
    | 18 => ![1699696483453,116985220366,19973046726,533979806]
    | 23 => ![2194530051542,120616075288,20913731592,416333019]
    | 24 => ![1997663769403,117524175656,19037609864,456012029]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478317,1463912),(143934115,1844424),rt2,rt4,(122245414,2199779),(90140528,3029666),rt1067,rt1068,rt0,rt0,rt1069,rt3,rt2,rt3,rt2,rt2,(162182690,1624936),rt0,rt0,rt1070,rt1071,rt1,rt885,rt81,rt58] [rt9,rt9,rt9,rt9,rt9,rt9,rt483,rt483,(85810263,3186861),(85810263,3186861),rt288,rt65,rt65,rt65,rt288,rt65,rt65,rt65,rt288,rt65,rt65,rt327,rt327,rt81,rt58],
quote90 11937 59261460183 8083544969 230510697 1105433 201797961 1270648 142592774 1864636 116658050 2307124 [rt0,rt1,rt1,(217005453,1181746),(196196716,1317069),(144670276,1833331),rt1,(105048895,2577199),rt1,rt2,(154898002,1708177),rt1,rt4,rt1,rt2,rt0,rt2,rt0,rt1,(70706353,3896817),(37245516,7519512),rt3,(192632919,1346604),(132770240,2012644),(137490806,1941514)] [rt775,rt775,rt775,rt775,rt775,rt775,(75300505,3649729),(75300505,3649729),(104601713,2587868),(104601713,2587868),(130441368,2047737),rt484,rt484,rt484,(130441368,2047737),rt484,rt484,rt484,(130441368,2047737),rt484,rt484,(114185170,2359224),(114185170,2359224),(132770240,2012644),(137490806,1941514)],
quote90 11937 69125411264 7735392554 259685035 959822 259685035 959822 183496450 1422323 150122180 1762749 [rt1,rt0,rt1,rt4,rt0,rt2,rt0,(138348321,1928592),rt2,rt0,rt4,rt1,rt1,rt11,rt1,rt0,rt1,rt0,rt0,(83399311,3285252),(41019608,6815145),rt1,(194871732,1328050),(133359606,2003764),(137894011,1935438)] [rt776,rt776,rt776,rt776,rt776,rt776,(99170006,2742000),(99170006,2742000),(115201017,2335117),(115201017,2335117),(143659007,1848569),rt485,rt485,rt485,(143659007,1848569),rt485,rt485,rt485,(143659007,1848569),rt485,rt485,(115512250,2329137),(115512250,2329137),(133359606,2003764),(137894011,1935438)],
quote90 11937 113545450892 5130767637 137025394 1948526 0 0 0 0 0 0 [rt1,rt7,rt6,rt7,rt4,(163323220,1611903),rt0,rt229,rt6,rt2,rt567,rt2,rt6,rt2,rt2,rt7,rt7,rt10,rt6,rt289,rt892,rt1,rt893,rt343,rt344] [rt5,rt5,rt5,rt5,rt5,rt5,rt24,rt24,rt399,rt399,rt75,rt23,rt23,rt23,rt75,rt23,rt23,rt23,rt75,rt23,rt894,rt345,rt345,rt343,rt344],
quote90 11937 113545450892 5378770050 137025394 1948526 0 0 0 0 0 0 [rt4,rt2,rt1,rt0,rt2,(163323220,1611903),rt2,rt229,rt2,rt0,rt567,rt11,rt0,rt1,rt1,rt2,rt1,rt1,rt0,rt289,rt892,rt1,rt893,rt343,rt344] [rt5,rt5,rt5,rt5,rt5,rt5,rt24,rt24,rt399,rt399,rt75,rt23,rt23,rt23,rt75,rt23,rt23,rt23,rt75,rt23,rt894,rt345,rt345,rt343,rt344],
quote90 11937 120380085688 4768500917 200956003 1277626 0 0 0 0 0 0 [rt3,rt0,rt2,rt0,rt1,(239523340,1054507),rt2,(163014656,1615429),rt1,rt0,rt4,rt0,rt0,rt2,rt3,rt2,rt3,rt0,rt11,(92801537,2937443),(46168683,6039526),(320447791,746184),(197926193,1302736),(134163690,1991648),(138444112,1927149)] [rt777,rt777,rt777,rt777,rt777,rt777,rt7,rt7,rt4,(129661872,2059482),(161692112,1630542),rt486,rt486,rt486,(161692112,1630542),rt486,rt486,rt486,(161692112,1630542),rt486,rt486,(117322814,2294353),(117322814,2294353),(134163690,1991648),(138444112,1927149)],
quote90 11937 113545450892 5482367526 137025394 1948526 0 0 0 0 0 0 [rt8,rt0,rt0,rt1,rt0,rt7,rt0,rt229,rt1,rt2,rt567,rt6,rt0,rt4,rt1,rt0,rt2,rt0,rt0,rt289,rt892,rt2,rt893,rt343,rt344] [rt5,rt5,rt5,rt5,rt5,rt5,rt24,rt24,rt399,rt399,rt6,rt23,rt23,rt23,rt7,rt23,rt23,rt23,rt75,rt23,rt894,rt345,rt345,rt343,rt344],
quote90 11937 122206781477 4506895512 184089981 1417404 0 0 0 0 0 0 [rt0,rt2,rt1,rt1,rt1,rt0,rt0,(150729529,1755809),rt1,rt2,(193043686,1343200),rt0,rt3,rt2,rt2,rt1,rt0,(309508053,784647),rt0,(88118736,3099735),(46417725,6007159),rt1,(198073926,1301512),(134202580,1991061),(138470719,1926748)] [rt778,rt778,rt778,rt778,rt778,rt778,(108045030,2505717),(108045030,2505717),(130361292,2048943),(130361292,2048943),rt2,rt487,rt487,rt487,(162564308,1620575),rt487,rt487,rt487,rt4,rt487,rt487,(117410384,2292670),(117410384,2292670),(134202580,1991061),(138470719,1926748)],
quote90 11937 113545450892 5580072009 140498418 1896194 0 0 0 0 0 0 [rt0,rt7,rt4,rt4,rt4,rt2,rt7,rt7,rt7,rt1,rt2,rt0,rt0,rt6,rt1,rt2,rt4,rt0,rt2,(76015666,3615784),rt892,rt1,rt893,rt343,rt344] [rt5,rt5,rt5,rt5,rt5,rt5,rt24,rt24,rt399,rt10,(142949835,1859255),rt568,rt568,rt568,(142949835,1859255),rt568,rt568,rt568,(142949835,1859255),rt568,rt894,rt345,rt345,rt343,rt344],
quote90 11937 120893028141 4489952597 178431246 1464302 0 0 0 0 0 0 [rt6,rt4,rt6,rt8,rt0,rt2,rt1,rt7,rt2,rt0,(189601775,1371725),rt0,rt2,rt2,rt7,rt2,rt6,rt7,rt7,(86547605,3156770),(48850656,5701802),rt3,(199517155,1289551),(134582509,1985337),(138730641,1922831)] [rt779,rt779,rt779,rt779,rt779,rt779,(105090470,2576207),(105090470,2576207),(137194027,1945985),(137194027,1945985),(162755471,1618391),rt18,rt18,rt18,(162755471,1618391),rt18,rt18,rt18,rt4,rt18,(80108479,3421518),(118265873,2276235),(118265873,2276235),(134582509,1985337),(138730641,1922831)],
quote90 11937 128648087405 1377020501 209927643 1221740 0 0 0 0 0 0 [rt3,rt2,rt0,rt0,rt4,rt1,rt0,(169549554,1540756),rt1,rt2,rt1,rt0,rt0,rt1,rt2,rt2,rt1,rt2,rt2,(95292486,2854473),(62255769,4443620),rt3,rt0,(136675863,1953793),(140162777,1901251)] [rt290,rt290,rt290,rt290,rt290,rt290,(121535491,2213418),(121535491,2213418),(174841453,1494052),(174841453,1494052),(179200492,1457926),rt569,rt569,rt569,(179200492,1457926),rt569,rt569,rt569,(179200492,1457926),rt569,(102091054,2657270),(122979498,2185676),(122979498,2185676),(136675863,1953793),(140162777,1901251)],
quote90 11937 113545450892 5432123420 137025394 1948526 0 0 0 0 0 0 [rt1,rt6,rt1,rt4,rt6,rt2,rt0,rt229,rt7,rt1,rt2,rt1,rt1,rt2,rt2,rt6,rt4,rt0,rt6,rt289,rt892,rt1,rt893,rt343,rt344] [rt5,rt5,rt5,rt5,rt5,rt5,rt24,rt24,rt399,rt399,rt75,rt23,rt23,rt23,rt75,rt23,rt23,rt23,rt75,rt23,rt894,rt345,rt345,rt343,rt344],
quote90 11937 116984435875 5289763290 169263037 1544030 0 0 0 0 0 0 [rt1,rt0,rt4,rt3,rt2,rt0,rt3,(139929656,1904764),rt4,rt3,rt2,rt2,rt2,rt2,rt1,rt1,rt0,rt1,rt3,(84002078,3260653),(45105471,6186069),rt1,(197295490,1307963),(133997658,1994149),(138330524,1928860)] [rt780,rt780,rt780,rt780,rt780,rt780,rt8,rt8,(126675910,2114660),(126675910,2114660),(157968530,1673090),rt570,rt570,rt570,(157968530,1673090),rt570,rt570,rt570,(157968530,1673090),rt570,(73966882,3718718),(116948958,2301535),(116948958,2301535),(133997658,1994149),(138330524,1928860)],
quote90 11937 120615289759 2423458415 177234943 1474216 0 0 0 0 0 0 [rt3,rt0,rt3,rt0,rt0,rt1,rt0,(145736353,1817267),rt0,rt4,rt4,rt3,rt1,rt11,rt3,rt2,rt4,rt1,rt2,(86215454,3170326),(54538778,5092747),rt11,(202891382,1261587),(135470771,1971952),(139338332,1913674)] [rt291,rt291,rt291,rt291,rt291,rt291,(104465851,2591109),(104465851,2591109),(153168764,1727936),(153168764,1727936),(162130852,1625528),rt571,rt571,rt571,(162130852,1625528),rt571,rt571,rt571,(162130852,1625528),rt571,(89436231,3054075),(120265981,2237808),(120265981,2237808),(135470771,1971952),(139338332,1913674)],
quote90 11937 117523387396 1367810405 161335606 1634615 0 0 0 0 0 0 [rt11,rt1,rt11,rt3,rt1,(192299027,1349371),rt1,(134155354,1991773),rt2,rt3,(179203396,1457902),rt1,rt4,rt0,rt1,rt2,rt0,rt0,rt0,(81801050,3350477),(50785798,5478883),rt3,(200665093,1280037),(134884703,1980783),(138937382,1919716)] [rt292,rt292,rt292,rt292,rt292,rt292,(96164427,2829181),(96164427,2829181),(142628754,1864093),(142628754,1864093),(153829429,1720387),rt572,rt572,rt572,(153829429,1720387),rt572,rt572,rt572,(153829429,1720387),rt572,(83281851,3290046),(118946325,2263162),(118946325,2263162),(134884703,1980783),(138937382,1919716)],
quote90 11937 121686488544 4493635924 201073747 1276650 0 0 0 0 0 0 [rt11,rt2,rt0,rt0,rt3,rt0,rt1,(163100420,1614449),rt4,rt0,rt0,rt3,rt0,rt3,rt0,rt1,rt1,rt4,rt1,(92834228,2936310),(60165840,4604653),rt3,(206229387,1242638),(136349498,1958711),(139939499,1904616)] [rt293,rt293,rt293,rt293,rt293,rt293,(106874919,2533633),(106874919,2533633),(168972016,1547356),(168972016,1547356),(174577662,1496238),rt573,rt573,rt573,(174577662,1496238),rt573,rt573,rt573,(174577662,1496238),rt573,(98663852,2756682),(122244619,2199795),(122244619,2199795),(136349498,1958711),(139939499,1904616)]]
private theorem success : checkAll pk1_30_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨30082123925182668,48553119636119992,43909115595923504,56137786621059440,38741787637585904,52462473776160152,50669470306224352,58147831758997200⟩,⟨30082122532025780,45154938328849528,39484476868129552,51093440477895040,35881004482295804,48358032173967008,44418494897799384,53431670402412304⟩,⟨20230851309832476,35984754777849316,36165998613761936,43494610653038528,32626342697866012,41483143562295568,39588984505033632,45948987836535872⟩,⟨20230833453745772,34354069720687180,36165980757675232,42736017164816184,31035221695381364,40566369125504752,39588966648946928,45290653846135784⟩,⟨17619884986578674,32504407715744592,34717312005484156,41050940497016704,28995665446316828,38660460978640984,38364557399144472,43781335672266048⟩,⟨16339259516830252,32504406846208352,31297825732166816,39341633071226040,27702962251810344,37960908601957440,35900669910988624,42369031819370840⟩,⟨15225162305423168,29496075944809924,31297807001930680,37844672616456464,26578890424963164,35547605708880840,35546586243920040,40909829868789208⟩,⟨15225161881140384,29496075520527140,29288725990584460,36801097608217856,25632745990718708,35043311137592148,33997549021294044,39953013606492880⟩,⟨10196584708505104,27960946786041928,27279624203773284,35570661546371252,21667780730495008,33643749600194380,31682025203793972,38466057242003280⟩,⟨10196584581323560,25959328396602716,27279624076591740,34636460028474448,21667780603313464,32294344529948116,31682025076612428,37701659138685480⟩,⟨10196584387392048,25959328202671204,27279623882660228,34636459834542936,21667780409381952,32294344336016604,31682024882680916,37701658944753968⟩,⟨9416081076270894,24007731155106328,27279604640796580,33725594236731904,21547181405573268,30978655274664852,31682005640817268,36956351676157464⟩,⟨9416080110905850,24007730189741284,24302349748010588,29680274907662052,20648580415815452,30462289559702884,29571347484030004,35674577714041352⟩,⟨1464613229221545,18033612262458288,18347841570626292,23700510649445064,16155579971309210,23080059461933344,22940480828771584,27770134879161204⟩,⟨12414740792,6107073209607708,7692746767120573,13799807561987490,9777080248379944,15950955459778314,17469814600759724,23643689812158100⟩]
private theorem credit : claim92 pk1_30_12_12_0 mn introIndices startCap (flat92 59343877892340784) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_12_12_0 lg 59343877892340784 ≤ 97919113378496735 := by decide +kernel
theorem cert : Cert pk1_30_12_12_0 vx1 97919113378496735 := approve _ lg mn tickets _ success 59343877892340784 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_12_12_0 97919113378496735 ≤ 101986076918942027 := by decide +kernel
end pk1_30_12_12_0_v
namespace pk1_30_14_12_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx31,
vx0,
![821471684109,34598871425,13032290319,0],
vx0,
vx0,
![0,101117400511,0,1509080648],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,250624346941,5333411803,1393173464],
![15080393019657,490516953933,176165334734,0],
vx0,
![27564707872140,421776716633,0,0],
![22909134300221,129050354092,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732042954,111149038616,21550214651,395586230]
  | some i => match i.val with
    | 1 => ![339162332107,51041099754,8669967003,546762990]
    | 3 => ![707907740801,60094764567,13765911919,254188806]
    | 4 => ![598187407801,55423529064,11628541546,303476355]
    | 5 => ![1415603850534,104247294280,16169001969,534984794]
    | 7 => vx32
    | 9 => ![1443199389864,108294975231,19104550560,524061112]
    | 10 => vx32
    | 12 => ![1461010009884,108732018129,19378493208,517010710]
    | 13 => ![1415604036873,104247294280,16578821776,534984794]
    | 15 => ![1553827027074,111009628409,20749826176,485306418]
    | 16 => ![2128523054046,118304173061,24311944551,348022850]
    | 17 => vx32
    | 18 => ![1475774613873,105499125001,18631855251,511166080]
    | 23 => ![1701400406873,108868682445,19433361051,441215106]
    | 24 => ![1537289548873,106249914901,17558891350,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt322,rt189,rt781,rt190,rt191,rt192,rt1067,rt1068,rt4,rt2,rt1069,rt1,rt2,(316048330,761652),rt1,rt0,(162182690,1624936),(203733610,1256740),rt2,rt1070,rt1071,rt1,rt885,rt81,rt58] [rt9,rt9,rt9,rt9,rt9,rt9,rt483,rt483,rt1072,rt1072,rt288,rt65,rt65,rt65,rt288,rt65,rt65,rt65,rt288,rt65,rt65,rt327,rt327,rt81,rt58],
quote90 11937 60093978491 8067331922 236442075 1071918 206990518 1238337 146261895 1809348 119659832 2249454 [rt0,(226126722,1130206),rt4,rt1,(192052834,1351412),(141614686,1879374),(208942818,1227305),(103181609,2625637),rt2,rt2,(153338723,1725994),rt1,rt0,rt11,rt1,rt0,rt0,rt4,rt0,(69994588,3935695),(37584057,7449243),rt3,(192833744,1344940),rt1073,rt1074] [rt294,rt294,rt294,rt294,rt294,rt294,rt1075,rt1075,rt1076,rt1076,rt782,rt250,rt250,rt250,rt782,rt250,rt250,rt250,rt782,rt250,(61632779,4488605),(114304211,2356384),(114304211,2356384),rt1073,rt1074],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt277,rt0,rt2,rt2,rt278,rt193,rt2,(89987966,3034953),rt0,rt1,(142321350,1868725),rt3,rt0,rt1,rt0,rt0,rt0,rt1,rt2,(64965481,4252737),(35492392,7897063),rt3,(191592956,1355223),rt329,rt330] [rt17,rt17,rt17,rt17,rt17,rt17,rt783,rt783,rt1077,rt1077,rt784,rt251,rt251,rt251,rt784,rt251,rt251,rt251,rt784,rt251,(58202731,4761535),rt760,rt760,rt329,rt330],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt0,rt2,rt8,rt6,rt6,rt45,rt2,rt229,rt10,rt1,rt567,rt0,rt7,rt2,rt6,rt6,rt7,rt4,rt2,rt289,rt346,rt3,rt261,rt34,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt24,rt24,rt252,rt252,rt75,rt23,rt23,rt23,rt75,rt23,rt23,rt23,rt75,rt23,rt347,rt72,rt72,rt34,rt58],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt0,rt0,rt2,rt1,rt2,rt45,rt4,rt229,rt0,rt4,rt4,rt3,rt0,rt0,rt0,rt2,rt0,rt2,rt0,rt289,rt346,rt1,rt261,rt34,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt24,rt24,rt4,rt252,rt75,rt23,rt23,rt23,rt75,rt23,rt23,rt23,rt75,rt23,rt347,rt72,rt72,rt34,rt39],
quote90 11937 108294181864 5209236285 161902900 1628133 0 0 0 0 0 0 [rt1,rt1,rt0,rt2,rt0,rt761,rt2,(134568588,1985546),rt0,rt0,rt0,rt0,rt0,rt0,rt3,rt0,rt0,rt1,rt1,(81958565,3344049),(43172771,6469069),rt1,(196149001,1317465),rt331,rt332] [rt59,rt59,rt59,rt59,rt59,rt59,rt1078,rt1078,rt1079,rt1079,rt1080,rt208,rt208,rt208,rt1080,rt208,rt208,rt208,rt6,rt208,rt208,rt764,rt764,rt331,rt332],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt4,rt1,rt1,rt0,rt1,rt6,rt4,rt229,rt0,rt0,rt567,rt2,rt0,rt0,rt0,rt1,rt1,rt2,rt0,rt289,rt346,rt1,rt261,rt34,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt24,rt24,rt252,rt252,rt4,rt23,rt23,rt23,rt6,rt23,rt23,rt23,rt4,rt23,rt347,rt72,rt72,rt34,rt39],
quote90 11937 108731234298 5019017787 164224448 1601605 0 0 0 0 0 0 [rt1,rt1,rt0,rt0,rt2,rt0,rt0,(136259592,1960066),rt0,rt2,(180960543,1443340),rt2,rt1,rt0,rt4,rt0,rt0,rt1,rt1,(82603136,3317744),(43512308,6416841),rt3,(196350416,1315795),rt333,rt334] [rt60,rt60,rt60,rt60,rt60,rt60,rt1081,rt1081,rt1082,rt1082,(152388947,1736847),rt209,rt209,rt209,rt4,rt209,rt209,rt209,rt4,rt209,rt209,rt766,rt766,rt333,rt334],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt2,rt2,rt10,rt4,rt6,rt114,rt7,rt8,rt8,rt0,rt4,rt2,rt2,rt4,rt3,rt2,rt2,rt2,rt2,(76015674,3615783),rt346,rt2,rt261,rt34,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt24,rt24,rt4,rt252,rt895,rt253,rt253,rt253,rt895,rt253,rt253,rt253,rt895,rt253,rt347,rt72,rt72,rt34,rt39],
quote90 11937 111008845332 4870853524 175845913 1485728 0 0 0 0 0 0 [rt8,rt7,rt6,rt6,rt2,rt0,rt0,rt4,rt1,rt4,rt4,rt2,rt7,rt4,rt6,rt0,rt7,rt6,rt4,(85829802,3186064),(45281734,6161102),rt3,(197400050,1307096),rt1083,rt1084] [rt295,rt295,rt295,rt295,rt295,rt295,rt1085,rt1085,rt2,(152419063,1736503),rt1086,rt254,rt254,rt254,rt2,rt254,rt254,rt254,rt2,rt254,(74255929,3702929),(117010937,2300344),(117010937,2300344),rt1083,rt1084],
quote90 11937 118303384487 1994033781 206033356 1243745 0 0 0 0 0 0 [rt1,rt0,rt11,rt1,rt3,rt0,rt0,(166712994,1573169),rt0,rt1,rt4,rt3,rt2,rt3,rt0,rt4,rt0,rt1,rt1,(94211257,2888586),(56237507,4935016),rt3,(203899078,1255805),rt335,rt336] [rt27,rt27,rt27,rt27,rt27,rt27,rt785,rt785,(189296374,1374256),rt2,rt786,rt255,rt255,rt255,rt786,rt255,rt255,rt255,rt786,rt255,(92221917,2957531),rt769,rt769,rt335,rt336],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt0,rt10,rt4,rt2,rt7,rt2,rt1,rt229,rt6,rt0,rt4,rt0,rt0,rt0,rt0,rt4,rt0,rt2,rt2,rt289,rt346,rt2,rt261,rt34,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt24,rt24,rt252,rt7,rt75,rt23,rt23,rt23,rt75,rt23,rt23,rt23,rt75,rt23,rt347,rt72,rt72,rt34,rt39],
quote90 11937 105498340787 5671099730 157897007 1673908 0 0 0 0 0 0 [rt2,rt0,rt0,rt3,rt0,rt0,rt3,(131650715,2029514),rt2,rt1,(177111893,1475236),rt2,rt0,rt2,rt1,rt0,rt1,rt1,rt0,(80846341,3389439),(43793773,6373545),rt3,rt0,(133792822,1997236),(138190389,1930972)] [rt8,rt8,rt8,rt8,rt8,rt8,rt10,rt10,(147410561,1793734),(147410561,1793734),(152034068,1740902),rt574,rt574,rt574,(152034068,1740902),rt574,rt574,rt574,(152034068,1740902),rt574,(71815874,3836212),(116487727,2310396),(116487727,2310396),(133792822,1997236),(138190389,1930972)],
quote90 11937 108867894480 3070938549 164689428 1596292 0 0 0 0 0 0 [rt1,rt0,rt1,rt1,(266210380,936879),rt2,rt0,(136598281,1954962),rt1,rt0,(181243366,1440996),rt3,rt1,rt3,rt1,rt1,rt0,rt0,rt1,(82732237,3312476),(48095012,5791564),rt3,(199068903,1293266),rt337,rt338] [rt12,rt12,rt12,rt12,rt12,rt12,rt787,rt787,rt1087,rt1087,rt788,rt256,rt256,rt256,rt788,rt256,rt256,rt256,rt788,rt256,(78869324,3480335),rt771,rt771,rt337,rt338],
quote90 11937 106249127050 2102341819 148804093 1777810 0 0 0 0 0 0 [rt3,rt3,rt1,rt3,rt165,rt0,rt1,(125027481,2146330),rt2,rt3,(171581152,1521072),rt1,rt0,rt2,rt0,rt0,rt2,rt1,rt1,(78321720,3506327),(44966468,6205757),rt3,(197213033,1308646),rt339,rt340] [rt13,rt13,rt13,rt13,rt13,rt13,rt789,rt789,rt1088,rt1088,rt790,rt257,rt257,rt257,rt790,rt257,rt257,rt257,rt790,rt257,(73738936,3731169),rt773,rt773,rt339,rt340],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt1,rt0,rt1,rt1,rt2,rt0,rt0,(149665279,1767970),rt1,rt0,rt4,rt3,rt0,rt1,rt0,rt1,rt0,rt0,rt2,(87713069,3113795),(51628101,5387818),rt3,(201164751,1275896),rt341,rt342] [rt14,rt14,rt14,rt14,rt14,rt14,rt791,rt791,(173781037,1502841),(173781037,1502841),rt792,rt258,rt258,rt258,rt792,rt258,rt258,rt258,rt792,rt258,(84663113,3233677),rt774,rt774,rt341,rt342]]
private theorem success : checkAll pk1_30_14_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201169546469400,41672165257406728,37028161217210240,49256832242346168,31860833258872640,45581519397446896,43788515927511080,51266877380283936⟩,⟨23201168431442896,38273984228266656,32603522767546668,44212486377312152,29000050381712920,41477078073384136,37537540797216504,46550716301829424⟩,⟨22185861358941104,29528718205054020,29285044274434684,36613656313711280,26939550775656084,34629884554798488,32708030165706384,39068033497208632⟩,⟨15838122947221422,28768655276854176,29285031440832492,35855067847973448,25250259766663356,33833854715986820,32708017332104192,38409704529293048⟩,⟨13442132478197132,27123856379185116,28062570272295640,34301563297534012,23448469682593900,32168713805485800,31594642098658092,36935772055252592⟩,⟨12471079978465974,27123855868230344,25138482202521164,32866021402909460,22311385398412224,31595434041542316,29416892911084876,35628230520317752⟩,⟨11073693795240296,24396979292557700,25138467507679084,31427922058667768,21272191465167440,29446847992318532,29087769700199432,34238111776011676⟩,⟨11073693619334008,24396979116651412,23380370617717948,30549054036997720,20422316483433884,29026025424765508,27716617942647788,33381691161298256⟩,⟨6347793063509994,23364731045805192,21622257420011292,29492805249453872,16931153142923950,27841547434534724,25646332887931272,32055783902019100⟩,⟨6347792937993226,21447329457494600,21622257294494524,28605982833295688,16931153017407182,26612207107146316,25646332762414504,31333592112943136⟩,⟨6347792795884954,21447329315386328,21622257152386252,28605982691187416,16931152875298910,26612206965038044,25646332620306232,31333591970834864⟩,⟨5837612735673859,19577847729296140,21622241992520044,27741315797945828,16815284184843606,25413585108346992,25646317460440024,30629439938998444⟩,⟨5837611736042595,19577846729664876,18991469450081080,25209209000170312,16002122337125694,24981307265823076,23790551053286272,29509804392476948⟩,⟨5837611395094139,12736529996721196,13729926023517230,19179050116208892,11936317755743998,18363954015203332,17897077944931042,22565392438364048⟩,⟨1270856444,5576551369115732,5849123357887983,11425673456147270,7409200578082204,13046436080255220,13258322665113744,18895558167286760⟩]
private theorem credit : claim92 pk1_30_14_12_0 mn introIndices startCap (flat92 52462923536005232) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_14_12_0 lg 52462923536005232 ≤ 89858375232071760 := by decide +kernel
theorem cert : Cert pk1_30_14_12_0 vx1 89858375232071760 := approve _ lg mn tickets _ success 52462923536005232 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_14_12_0 89858375232071760 ≤ 93760472407337536 := by decide +kernel
end pk1_30_14_12_0_v
namespace pk1_30_14_4_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx31,
vx0,
![1584974233941,37562378985,16043039313,0],
vx0,
![0,6066991907,0,0],
![0,132898312979,0,1205702886],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,710608027984,361565815,1581666968],
![14886900238365,0,152973554043,0],
vx0,
![29925221619630,540548931681,38806145830,0],
vx23] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732042954,111149102030,21550214577,395586872]
  | some i => match i.val with
    | 1 => ![339162338038,51041105710,8669967150,546763057]
    | 3 => ![735242692801,59551657832,13300284238,258440092]
    | 4 => ![598187407801,55423529064,11628541546,305052805]
    | 5 => vx13
    | 7 => vx13
    | 9 => ![1437088723873,108145029735,19784573451,526479954]
    | 10 => vx13
    | 12 => ![1468956096873,107686117437,18706206816,513865272]
    | 13 => ![1415603850534,104247132984,16578821682,534984794]
    | 15 => ![1580584564404,110644711205,20525432857,476441484]
    | 16 => ![2128523031867,118304177412,24311944466,348022850]
    | 17 => vx13
    | 18 => ![1491731330754,106915808373,18090835008,505879480]
    | 23 => ![1701400406873,108868682445,19433360961,441215106]
    | 24 => ![1537289548873,106249914901,17558891350,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt189,rt0,rt190,rt191,rt192,rt1067,rt1068,rt0,rt3,(142590291,1864673),rt0,(236431767,1071976),rt0,(228615860,1116140),rt0,rt0,rt0,(244801041,1024684),(65088245,4244088),(45109551,6185491),rt3,(195109771,1326077),rt188,rt242] [rt9,rt9,rt9,rt9,rt9,rt9,rt483,rt483,(151839492,1743126),(151839492,1743126),(122400480,2196800),rt488,rt488,rt488,(122400480,2196800),rt488,rt488,rt488,(122400480,2196800),rt488,rt488,rt702,rt702,rt188,rt242],
quote90 11937 59550872906 8077908742 245572029 1020328 201519402 1272957 151909639 1742324 117701575 2287076 [rt0,rt1,rt1,rt1,(185674373,1404274),(136911377,1950245),rt1,(100307365,2709009),rt2,rt2,(166457905,1576084),rt11,rt1,rt3,rt1,rt1,(212452862,1207471),rt1,rt0,(75983108,3617329),(52660267,5276736),rt1,(199588899,1288956),(141628616,1879164),(142639006,1863939)] [rt793,rt793,rt793,rt793,rt793,rt793,(71901709,3831523),(71901709,3831523),(177255325,1474047),(177255325,1474047),(142888609,1860178),rt489,rt489,rt489,(142888609,1860178),rt489,rt489,rt489,(142888609,1860178),rt489,rt489,(118308400,2275418),(118308400,2275418),(141628616,1879164),(142639006,1863939)],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt277,rt0,rt0,rt0,rt278,rt193,rt0,(89987966,3034953),rt1,rt0,rt2,rt3,rt1,rt1,rt0,rt0,rt0,rt1,rt0,(72049596,3823445),(50047496,5559631),rt3,(198038989,1301801),rt704,rt705] [rt17,rt17,rt17,rt17,rt17,rt17,rt783,rt783,(168460697,1553198),(168460697,1553198),(135491517,1971639),rt575,rt575,rt575,(135491517,1971639),rt575,rt575,rt575,(135491517,1971639),rt575,(62379211,4434925),rt1024,rt1024,rt704,rt705],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt4,rt10,rt6,rt4,rt4,rt45,rt0,rt7,rt6,rt2,rt2,rt0,rt2,rt2,rt6,rt6,rt4,rt6,rt8,rt1089,rt896,rt3,rt466,rt69,rt73] [rt5,rt5,rt5,rt5,rt5,rt5,rt24,rt24,(192542225,1347356),rt4,rt490,rt76,rt76,rt76,rt2,rt76,rt76,rt76,rt490,rt76,rt296,rt143,rt143,rt69,rt73],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt0,rt1,rt1,rt0,rt0,rt45,rt1,rt229,rt1,rt4,rt0,rt11,rt2,rt0,rt4,rt0,rt1,rt4,rt0,rt1089,rt896,rt1,rt466,rt69,rt73] [rt5,rt5,rt5,rt5,rt5,rt5,rt24,rt24,rt2,rt0,rt490,rt76,rt76,rt76,rt490,rt76,rt76,rt76,rt490,rt76,rt296,rt143,rt143,rt69,rt73],
quote90 11937 108144234865 5214704386 167665806 1562282 0 0 0 0 0 0 [rt11,rt1,rt2,rt2,rt1,(199844114,1286841),rt0,(138766260,1922295),rt0,rt0,(198573065,1297375),rt4,rt1,rt3,rt3,rt1,rt3,rt2,rt11,(90642734,3012261),(57611385,4813736),rt3,(202525931,1264615),(142401787,1867513),(143167959,1855968)] [rt794,rt794,rt794,rt794,rt794,rt794,(95946629,2835499),(95946629,2835499),rt0,rt2,rt0,rt491,rt491,rt491,rt0,rt491,rt491,rt491,rt0,rt491,rt491,(120049356,2241970),(120049356,2241970),(142401787,1867513),(143167959,1855968)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt8,rt2,rt4,rt2,rt0,rt4,rt4,rt229,rt1,rt6,(179936098,1451830),rt4,rt0,rt2,rt1,rt1,rt2,rt0,rt0,rt1089,rt896,rt0,rt466,rt69,rt73] [rt5,rt5,rt5,rt5,rt5,rt5,rt24,rt24,rt4,rt2,rt4,rt76,rt76,rt76,rt6,rt76,rt76,rt76,rt490,rt76,rt296,rt143,rt143,rt69,rt73],
quote90 11937 107685332946 5058766035 158527105 1666708 0 0 0 0 0 0 [rt0,rt2,rt2,rt1,rt0,rt0,rt1,(132109676,2022598),rt0,rt2,(193014474,1343442),rt0,rt3,rt1,rt1,rt2,rt0,rt3,rt0,(88105401,3100198),(58218890,4760109),rt1,(202886306,1261629),(142496656,1866084),(143232862,1854990)] [rt795,rt795,rt795,rt795,rt795,rt795,rt8,rt8,rt0,rt2,rt2,rt492,rt492,rt492,rt2,rt492,rt492,rt492,(165684955,1584916),rt492,rt492,(120262973,2237866),(120262973,2237866),(142496656,1866084),(143232862,1854990)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt4,rt0,rt6,rt4,rt6,rt114,rt7,(118977669,2262559),rt8,rt0,rt6,rt2,rt0,rt8,rt0,rt2,rt7,rt1,rt2,(83099789,3297476),rt896,rt0,rt4,rt69,rt242] [rt5,rt5,rt5,rt5,rt5,rt5,rt24,rt24,rt4,rt6,(156271747,1692479),rt296,rt296,rt296,rt2,rt296,rt296,rt296,(156271747,1692479),rt296,rt296,rt143,rt143,rt69,rt242],
quote90 11937 110643917102 4884916548 173944274 1501488 0 0 0 0 0 0 [rt7,rt4,rt7,rt7,rt2,rt4,rt0,rt4,rt0,rt1,rt4,rt1,rt4,rt1,rt6,rt2,rt8,rt4,rt4,(92385933,2951847),(60346931,4590327),(304263990,803085),rt1,rt709,rt710] [rt21,rt21,rt21,rt21,rt21,rt21,(102747728,2638223),(102747728,2638223),(203128762,1260158),rt2,rt0,rt493,rt493,rt493,rt2,rt493,rt493,rt493,rt0,rt493,rt493,rt1028,rt1028,rt709,rt710],
quote90 11937 118303384487 1994033781 206033356 1243745 0 0 0 0 0 0 [rt3,rt2,rt3,rt0,rt0,rt2,rt0,(166712994,1573169),rt0,rt2,rt0,rt3,rt1,rt1,rt4,rt2,rt0,rt0,rt1,(101295372,2680350),(70792611,3892105),rt1,rt1,rt1029,rt1030] [rt27,rt27,rt27,rt27,rt27,rt27,rt785,rt785,(238289094,1061481),rt2,(190489104,1364371),rt576,rt576,rt576,(190489104,1364371),rt576,rt576,rt576,(190489104,1364371),rt576,(88235927,3095674),rt1031,rt1031,rt1029,rt1030],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt2,rt2,rt0,rt4,rt7,rt45,rt2,rt229,rt8,rt1,rt7,rt1,rt1,rt0,rt0,rt6,rt0,rt1,rt1,rt1089,rt896,rt1,rt466,rt69,rt73] [rt5,rt5,rt5,rt5,rt5,rt5,rt24,rt24,rt6,rt6,rt490,rt76,rt76,rt76,rt490,rt76,rt76,rt76,rt2,rt76,rt296,rt143,rt143,rt69,rt73],
quote90 11937 106915012401 5624066469 153312090 1726299 0 0 0 0 0 0 [rt1,rt2,rt0,rt3,rt2,rt2,(259830004,959312),(128311084,2083245),rt1,rt3,rt4,rt0,rt2,rt0,rt3,rt4,rt1,rt0,(325924223,726929),(86657467,3152287),(58653069,4724326),rt1,rt1,(142564458,1865062),(143279247,1854292)] [rt796,rt796,rt796,rt796,rt796,rt796,(91975172,2966083),(91975172,2966083),rt0,rt0,(162962071,1616030),rt494,rt494,rt494,(162962071,1616030),rt494,rt494,rt494,(162962071,1616030),rt494,rt494,(120415642,2234933),(120415642,2234933),(142564458,1865062),(143279247,1854292)],
quote90 11937 108867894480 3070938549 164689428 1596292 0 0 0 0 0 0 [rt1,rt4,rt3,rt0,rt3,rt556,rt1,(136598281,1954962),rt1,rt1,rt2,rt1,rt0,rt1,rt0,rt2,rt1,rt4,rt1,(89816352,3040901),(62650116,4415841),rt1,rt0,rt713,rt714] [rt12,rt12,rt12,rt12,rt12,rt12,rt787,rt787,rt1,(210881321,1216352),(168902451,1548151),rt577,rt577,rt577,(168902451,1548151),rt577,rt577,rt577,(168902451,1548151),rt577,(78087119,3517462),rt1032,rt1032,rt713,rt714],
quote90 11937 106249127050 2102341819 148804093 1777810 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt165,rt0,rt3,(125027481,2146330),rt2,rt1,rt2,rt3,rt0,rt2,rt1,rt1,rt0,rt2,rt0,(85405835,3203366),(59521573,4655620),rt1,(203659065,1257162),rt715,rt716] [rt13,rt13,rt13,rt13,rt13,rt13,rt789,rt789,rt4,rt0,(160608338,1642926),rt578,rt578,rt578,(160608338,1642926),rt578,rt578,rt578,(160608338,1642926),rt578,(74187702,3706656),rt1034,rt1034,rt715,rt716],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt3,rt1,rt1,rt1,rt0,rt1,rt4,(149665279,1767970),rt1,rt0,rt0,rt3,rt0,rt3,rt2,rt2,rt1,rt2,rt0,(94797184,2868840),(66183205,4172040),rt3,rt1,rt717,rt718] [rt14,rt14,rt14,rt14,rt14,rt14,rt791,rt791,(222773757,1149152),rt1,(178269060,1465646),rt579,rt579,rt579,(178269060,1465646),rt579,rt579,rt579,(178269060,1465646),rt579,(82490762,3322330),rt1035,rt1035,rt717,rt718]]
private theorem success : checkAll pk1_30_14_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201109879548280,41672105590485600,37028101550289120,49256772575425040,31860773591951516,45581459730525776,43788456260589968,51266817713362816⟩,⟨23201109517712140,38273925314535896,32603463853815908,44212427463581400,28999991467982164,41477019159653376,37537481883485736,46550657388098672⟩,⟨15838076867092870,30261566941242900,29284985360703936,36613597399980544,26939491861925328,34629825641067740,32707971251975636,39067974583477880⟩,⟨15838075003318598,28768607332951348,29284983496929664,35855019904070620,25250211822760528,33833806772083992,32707969388201364,38409656585390216⟩,⟨13442097458620188,27123821359608164,28062535252718696,34301528277957068,23448434663016956,32168678785908856,31594607079081144,36935737035675648⟩,⟨12471045076847570,27123820966613132,25138447300903960,32865986501292256,22311350496795020,31595399139925108,29416858009467672,35628195618700552⟩,⟨11073671646652634,24396957143970020,25138445359091416,31427899910080100,21272169316579772,29446825843730840,29087747551611764,34238089627424012⟩,⟨11073671029043074,24396956526360460,23380348027427008,30549031446706780,20422293893142948,29026002834474544,27716595352356852,33381668571007316⟩,⟨6347786242142129,23364724224437304,21622250598643428,29492798428085996,16931146321556084,27841540613166832,25646326066563408,32055777080651228⟩,⟨6347785646511705,21447322166013052,21622250003013004,28605975541814160,16931145725925660,26612199815664776,25646325470932984,31333584821461612⟩,⟨6347785528818021,21447322048319368,21622249885319320,28605975424120476,16931145608231976,26612199697971092,25646325353239300,31333584703767928⟩,⟨5837618551002894,19577853544625156,21622247807849084,27741321613274856,16815290000172640,25413590923676012,25646323275769064,30629445754327480⟩,⟨5837616425281938,19577851418904200,18991474139320432,25209213689409632,16002127026365038,24981311955062400,23790555742525620,29509809081716292⟩,⟨5837616095106494,12736534696733488,13729930723529588,19179054816221240,11936322455756354,18363958715215676,17897082644943400,22565397138376400⟩,⟨5970868796,5576556069128084,5849128057900335,11425678156159622,7409205278094556,13046440780267572,13258327365126096,18895562867299112⟩]
private theorem credit : claim92 pk1_30_14_4_0 mn introIndices startCap (flat92 52462865822375808) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_14_4_0 lg 52462865822375808 ≤ 93309110318935178 := by decide +kernel
theorem cert : Cert pk1_30_14_4_0 vx1 93309110318935178 := approve _ lg mn tickets _ success 52462865822375808 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_14_4_0 93309110318935178 ≤ 97211207494200954 := by decide +kernel
end pk1_30_14_4_0_v
namespace pk1_30_14_8_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx33,
vx0,
![691062999520,1323463427,7865021941,0],
![0,115275332721,6902674910,0],
vx0,
![0,0,0,1329170246],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,216906167233,5333411803,1618062125],
![14939531654485,527323374598,173998778786,0],
vx0,
![27564707872140,550647694737,0,0],
![22909134300220,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732042954,111149038616,21550214576,395586230]
  | some i => match i.val with
    | 1 => ![339162329143,51041108255,8669967033,546763207]
    | 3 => ![738601170142,59411246451,13243075953,259539130]
    | 4 => ![598187407802,55423529064,11628541570,308508556]
    | 5 => vx14
    | 7 => vx14
    | 9 => ![1443199389864,104409875016,19104550577,524061112]
    | 10 => vx14
    | 12 => ![1461010009884,104514912312,19378493252,517010710]
    | 13 => ![1415604036874,104247132984,16578821732,534984794]
    | 15 => ![1580584564404,105812324688,20525432696,476441484]
    | 16 => ![2128523054046,116790530960,24311944453,348022850]
    | 17 => vx14
    | 18 => ![1481131914874,104663853160,18741862414,509391242]
    | 23 => ![1701400406874,107627865083,19433360960,441215106]
    | 24 => ![1537289548874,105312358520,17558891452,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt322,rt189,rt0,rt190,rt191,rt192,(150632876,1756913),(74386576,3695793),rt0,rt0,(138238780,1930243),rt3,rt1,rt1,(221639058,1155564),rt0,rt0,rt0,rt1,(63101908,4384015),(33239771,8441152),rt3,rt885,rt81,rt58] [rt9,rt9,rt9,rt9,rt9,rt9,rt797,rt797,(111885618,2414087),(111885618,2414087),rt798,rt210,rt210,rt210,rt798,rt210,rt210,rt210,rt798,rt210,rt210,rt327,rt327,rt81,rt58],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt1,rt1,rt2,rt1,(184890698,1410768),(136333515,1958952),(207796737,1233781),(102615643,2642054),rt3,rt4,rt4,rt2,rt1,rt4,rt4,rt1,rt0,rt1,rt1,(73862164,3724438),(40854511,6842634),rt3,(193180846,1342063),(132914481,2010471),(137589486,1940027)] [rt297,rt297,rt297,rt297,rt297,rt297,rt1090,rt1090,(137516957,1941119),(137516957,1941119),(108564552,2493322),rt580,rt580,rt580,(108564552,2493322),rt580,rt580,rt580,(108564552,2493322),rt580,(66995881,4121424),(114509960,2351475),(114509960,2351475),(132914481,2010471),(137589486,1940027)],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt1,rt0,rt0,rt0,rt278,rt193,rt0,(92649382,2942716),rt3,rt2,(153489164,1724275),rt2,rt0,rt2,rt4,rt0,(195900654,1319523),rt4,rt1,(70063260,3931944),(38177716,7332633),rt3,(191592956,1355223),rt329,rt330] [rt17,rt17,rt17,rt17,rt17,rt17,rt799,rt799,(128506823,2079485),(128506823,2079485),(101451384,2675825),rt581,rt581,rt581,(101451384,2675825),rt581,rt581,rt581,(101451384,2675825),rt581,(62606300,4418927),rt760,rt760,rt329,rt330],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt0,rt8,rt6,rt2,rt10,rt45,rt1,rt6,rt7,rt1,rt0,rt0,rt7,rt4,rt2,rt4,rt4,rt6,rt4,rt1091,rt897,rt1,rt261,rt34,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt103,rt103,rt898,rt4,rt230,rt77,rt77,rt77,rt230,rt77,rt77,rt77,rt230,rt77,rt899,rt72,rt72,rt34,rt39],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt3,rt0,rt1,rt0,rt2,rt45,rt2,rt348,rt1,rt2,rt0,rt3,rt1,rt3,rt1,rt1,rt0,rt0,rt0,rt1091,rt897,rt1,rt261,rt34,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt103,rt103,rt898,rt898,rt230,rt77,rt77,rt77,rt230,rt77,rt77,rt77,rt230,rt77,rt899,rt72,rt72,rt34,rt39],
quote90 11937 104409087165 5350913620 161902900 1628133 0 0 0 0 0 0 [rt1,rt1,rt1,rt2,rt0,rt761,rt2,(137230004,1945443),rt0,rt3,rt0,rt1,rt2,rt1,rt1,rt2,rt1,rt2,rt1,(87056344,3136555),(45858095,6079891),rt1,(196149001,1317465),rt331,rt332] [rt59,rt59,rt59,rt59,rt59,rt59,(86852548,3144326),(86852548,3144326),(154359105,1714334),(154359105,1714334),(121860805,2207168),rt495,rt495,rt495,(121860805,2207168),rt495,rt495,rt495,(121860805,2207168),rt495,rt495,rt764,rt764,rt331,rt332],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt2,rt1,rt2,rt0,rt0,rt6,rt0,rt348,rt2,rt2,rt0,rt2,rt2,rt2,rt1,rt3,rt2,rt1,rt2,rt1091,rt897,rt2,rt0,rt34,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt103,rt103,rt898,rt898,rt230,rt77,rt77,rt77,rt230,rt77,rt77,rt77,rt230,rt77,rt899,rt72,rt72,rt34,rt39],
quote90 11937 104514122775 5179284137 164224448 1601605 0 0 0 0 0 0 [rt4,rt0,rt1,rt2,rt1,rt2,rt0,(138921008,1919963),rt0,rt4,(192128357,1350786),rt1,rt3,rt0,rt2,rt0,rt1,rt1,rt1,(87700915,3114216),(46197632,6035764),rt1,(196350416,1315795),rt333,rt334] [rt60,rt60,rt60,rt60,rt60,rt60,(87754813,3112348),(87754813,3112348),(155501990,1701275),rt2,(122763071,2189834),rt496,rt496,rt496,(122763071,2189834),rt496,rt496,rt496,(122763071,2189834),rt496,rt496,rt766,rt766,rt333,rt334],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt1,rt6,rt7,rt8,rt4,rt114,rt6,(121639085,2211428),rt2,rt4,rt7,rt6,rt0,rt4,rt2,rt2,rt7,rt2,rt0,(81113452,3378538),rt897,rt2,rt261,rt34,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt800,rt800,rt4,rt6,rt230,rt582,rt582,rt582,rt230,rt582,rt582,rt582,rt230,rt582,rt899,rt72,rt72,rt34,rt39],
quote90 11937 105811531901 5071139328 173944274 1501488 0 0 0 0 0 0 [rt7,rt8,rt6,rt4,rt0,rt1,rt2,rt7,rt2,rt2,rt0,rt0,rt7,rt0,rt4,rt0,rt8,rt4,rt6,(90399596,3020687),(48477151,5746170),rt1,(197702640,1304589),rt767,rt768] [rt21,rt21,rt21,rt21,rt21,rt21,rt801,rt801,(163174887,1613598),rt2,(128820539,2073457),rt583,rt583,rt583,(128820539,2073457),rt583,rt583,rt583,(128820539,2073457),rt583,(79495981,3450590),rt1064,rt1064,rt767,rt768],
quote90 11937 116789733939 2084315976 170456489 1530393 0 0 0 0 0 0 [rt3,rt0,rt3,rt0,rt1,rt1,rt2,(169374410,1542758),rt3,rt0,rt0,rt0,rt0,rt2,rt0,rt1,rt1,rt2,rt1,(99309035,2737967),(58922831,4702985),rt3,(203899078,1255805),rt335,rt336] [rt27,rt27,rt27,rt27,rt27,rt27,rt1092,rt1092,(198335219,1299346),(198335219,1299346),(156578321,1688976),rt584,rt584,rt584,(156578321,1688976),rt584,rt584,rt584,(156578321,1688976),rt584,(96625486,2815807),rt769,rt769,rt335,rt336],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt0,rt4,rt4,rt4,rt6,rt45,rt0,rt348,rt7,rt2,rt8,rt2,rt2,rt0,rt2,rt2,rt0,rt2,rt0,rt1091,rt897,rt0,rt261,rt34,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt103,rt103,rt7,rt6,rt230,rt77,rt77,rt77,rt230,rt77,rt77,rt77,rt230,rt77,rt899,rt72,rt72,rt34,rt39],
quote90 11937 104663059999 5698830913 158829272 1663255 0 0 0 0 0 0 [rt2,rt0,rt2,(283967559,874446),rt4,(189311680,1374129),rt3,(134991188,1979179),rt1,rt0,rt4,rt1,rt0,rt11,rt3,rt0,rt1,rt2,rt2,(86202960,3170835),(46581227,5985910),rt3,(196577967,1313909),(133808770,1996996),(138201300,1930808)] [rt802,rt802,rt802,rt802,rt802,rt802,(88774158,3077020),(88774158,3077020),(156793177,1686521),(156793177,1686521),(123782415,2170250),rt585,rt585,rt585,(123782415,2170250),rt585,rt585,rt585,(123782415,2170250),rt585,(76386922,3598162),(116523639,2309707),(116523639,2309707),(133808770,1996996),(138201300,1930808)],
quote90 11937 107627056160 3139329724 164689428 1596292 0 0 0 0 0 0 [rt1,rt1,rt11,rt0,rt1,rt0,rt1,(139259697,1914859),rt1,rt3,rt2,rt0,rt0,rt2,rt2,rt3,(245577437,1020297),rt0,rt0,(87830015,3109742),(50780336,5479474),rt1,(199068903,1293266),rt337,rt338] [rt12,rt12,rt12,rt12,rt12,rt12,rt803,rt803,(170927447,1526490),(170927447,1526490),(134940898,1979936),rt586,rt586,rt586,(134940898,1979936),rt586,rt586,rt586,(134940898,1979936),rt586,(83272893,3290411),rt771,rt771,rt337,rt338],
quote90 11937 105311564238 2163425147 148804093 1777810 0 0 0 0 0 0 [rt3,rt1,rt1,rt3,rt1,rt0,rt3,(127688897,2095199),rt3,rt2,rt0,rt1,rt2,rt3,rt0,rt11,(233245401,1089981),rt2,rt0,(83419499,3284428),(47651792,5846775),rt3,(197213033,1308646),rt339,rt340] [rt13,rt13,rt13,rt13,rt13,rt13,rt804,rt804,(160396719,1645344),(160396719,1645344),(126627278,2115595),rt587,rt587,rt587,(126627278,2115595),rt587,rt587,rt587,(126627278,2115595),rt587,(78142505,3514833),rt773,rt773,rt339,rt340],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt3,rt2,rt0,rt1,rt1,rt0,rt0,(152326695,1737558),rt3,rt0,(203322797,1259062),rt1,rt1,rt0,rt2,rt3,rt0,rt0,rt2,(92810847,2937120),(54313425,5114819),rt3,(201164751,1275896),rt341,rt342] [rt14,rt14,rt14,rt14,rt14,rt14,rt805,rt805,(182819883,1427930),(182819883,1427930),(144329536,1838465),rt588,rt588,rt588,(144329536,1838465),rt588,rt588,rt588,(144329536,1838465),rt588,(89066682,3066882),rt774,rt774,rt341,rt342]]
private theorem success : checkAll pk1_30_14_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201112248719296,41672107959656624,37028103919460136,49256774944596056,31860775961122532,45581462099696784,43788458629760976,51266820082533832⟩,⟨23201111804103844,38273927600927600,32603466140207612,44212429749973104,28999993754373868,41477021446045072,37537484169877440,46550659674490368⟩,⟨15838079151348770,30261569225498812,29284987644959840,36613599684236448,26939494146181236,34629827925323648,32707973536231544,39067976867733784⟩,⟨15838075764240898,28768608093873652,29284984257851968,35855020664992924,25250212583682832,33833807533006300,32707970149123672,38409657346312528⟩,⟨13442096599784758,27123820500772736,28062534393883268,34301527419121628,23448433804181524,32168677927073436,31594606220245708,36935736176840208⟩,⟨12471044099576562,27123819989340756,25138446323631580,32865985524019864,22311349519522640,31595398162652744,29416857032195296,35628194641428168⟩,⟨11073669071105080,24396954568422376,25138442783543756,31427897334532428,21272166741032160,29446823268183208,29087744976064108,34238087051876356⟩,⟨11073668893644888,24396954390962184,23380345892028732,30549029311308480,20422291757744708,29026000699076276,27716593216958580,33381666435609012⟩,⟨6347782834421892,23364720816717104,21622247190923228,29492795020365776,16931142913835842,27841537205446632,25646322658843200,32055773672930992⟩,⟨6347782238800156,21447318758301544,21622246595301492,28605972134102624,16931142318214106,26612196407953260,25646322063221464,31333581413750072⟩,⟨6347782106889564,21447318626390952,21622246463390900,28605972002192032,16931142186303514,26612196276042668,25646321931310872,31333581281839480⟩,⟨5837613489506699,19577848483128988,21622242746352916,27741316551778672,16815284938676444,25413585862179840,25646318214272888,30629440692831288⟩,⟨5837611707185871,19577846700808160,18991469421224384,25209208971313560,16002122308268970,24981307236966352,23790551024429572,29509804363620224⟩,⟨5837611377128175,12736529978755448,13729926005551282,19179050098242928,11936317737778034,18363953997237372,17897077926965094,22565392420398092⟩,⟨1250012444,5576551348271732,5849123337043983,11425673435303270,7409200557238204,13046436059411220,13258322644269744,18895558146442760⟩]
private theorem credit : claim92 pk1_30_14_8_0 mn introIndices startCap (flat92 52462869308865568) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_14_8_0 lg 52462869308865568 ≤ 90489350436601466 := by decide +kernel
theorem cert : Cert pk1_30_14_8_0 vx1 90489350436601466 := approve _ lg mn tickets _ success 52462869308865568 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_14_8_0 90489350436601466 ≤ 94391447611867242 := by decide +kernel
end pk1_30_14_8_0_v
namespace pk1_30_18_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![2367153954973,11502137512,23365251603,0],
![0,142281498473,0,0],
vx0,
vx34,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![10534640253419,631496829884,142104262336,1996187127],
![0,7496841762,30962751828,0],
![30506618134902,592920137877,0,0],
![22856032845581,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732038191,111149118327,21550214751,395587230]
  | some i => match i.val with
    | 1 => ![339162335895,51041102788,8669967013,546762948]
    | 3 => ![738978220801,59395480719,13236652599,259662526]
    | 4 => ![598187407801,55423529064,11628541544,311080623]
    | 5 => ![1415603865936,104247151213,16169001792,534984958]
    | 7 => vx35
    | 9 => ![1459059500873,104503411424,17339548121,517782874]
    | 10 => vx35
    | 12 => ![1489031286174,104755076088,17007687242,506774108]
    | 13 => ![1415604036873,104247151213,16578821666,534984958]
    | 15 => ![1580584564404,105908963961,20525432650,476441484]
    | 16 => ![2242136251873,115178287707,23545483331,359572024]
    | 17 => vx35
    | 18 => ![1506177476214,104953066936,17203530667,501093238]
    | 23 => ![1701400406873,107627852792,19433361321,441215106]
    | 24 => ![1537289548873,105312358520,17558891961,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt189,rt781,rt190,rt191,rt192,rt356,rt357,rt2,rt3,rt0,rt1,rt1,rt3,rt1,rt0,rt0,rt1,rt0,rt900,rt901,rt1,rt420,rt116,rt142] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt1093,rt1093,rt231,rt48,rt48,rt48,rt231,rt48,rt48,rt48,rt231,rt48,rt48,rt85,rt85,rt116,rt142],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt2,rt1,rt4,rt0,rt323,rt389,rt482,rt358,rt4,rt0,rt0,rt0,rt2,rt0,rt0,rt3,rt4,rt1,rt0,(92381848,2951988),(75347809,3647484),rt3,(163829159,1606122),rt1094,rt1095] [rt26,rt26,rt26,rt26,rt26,rt26,rt149,rt149,rt0,rt0,rt400,rt104,rt104,rt104,rt400,rt104,rt104,rt104,rt400,rt104,rt104,rt861,(116177363,2316359),rt1094,rt1095],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt1,rt0,rt1,rt2,rt278,rt193,rt2,rt360,rt1,rt1,(194093748,1334498),rt2,rt1,rt0,rt2,rt0,rt2,rt0,rt4,(88598058,3083123),(72663826,3789894),rt3,(162237005,1624315),rt806,rt807] [rt17,rt17,rt17,rt17,rt17,rt17,rt150,rt150,rt0,rt1,rt401,rt105,rt105,rt105,rt401,rt105,rt105,rt105,rt401,rt105,rt105,rt902,(115048307,2338631),rt806,rt807],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt4,rt2,rt6,rt4,rt4,rt2,rt2,rt61,rt6,rt0,rt0,rt0,rt8,rt0,rt2,rt7,rt8,rt4,rt2,rt298,rt232,rt1,rt259,rt106,rt142] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt0,rt4,rt0,rt15,rt15,rt15,rt260,rt15,rt15,rt15,rt0,rt15,rt15,rt299,rt233,rt106,rt142],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt0,rt1,rt0,rt1,rt0,rt45,rt0,rt61,rt2,rt2,rt2,rt3,rt0,rt3,rt4,rt4,rt2,rt2,rt0,rt298,rt232,(269537157,925183),rt259,rt106,rt78] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt1,rt1,rt260,rt15,rt15,rt15,rt260,rt15,rt15,rt15,rt260,rt15,rt15,rt299,rt233,rt106,rt78],
quote90 11937 104502619668 5347502780 146945252 1799051 0 0 0 0 0 0 [rt3,rt2,rt2,rt0,rt2,(175146889,1491521),rt0,(121888843,2206630),rt0,rt3,rt1,rt3,rt0,rt3,rt3,rt1,rt1,rt1,rt3,(101438195,2676208),(80646557,3397592),rt3,(166972407,1570205),(134773165,1982464),(138752926,1922496)] [rt808,rt808,rt808,rt808,rt808,rt808,(78797338,3483751),(78797338,3483751),(242197960,1039393),(242197960,1039393),(178905346,1460372),rt497,rt497,rt497,(178905346,1460372),rt497,rt497,rt497,(178905346,1460372),rt497,rt497,(118348491,2274647),(118406358,2273536),(134773165,1982464),(138752926,1922496)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt4,rt0,rt2,rt0,rt2,rt6,rt2,rt61,rt0,rt2,rt0,rt0,rt2,rt1,rt0,rt2,rt3,rt0,rt1,rt298,rt232,rt2,rt2,rt106,rt78] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt2,rt4,rt260,rt15,rt15,rt15,rt260,rt15,rt15,rt15,rt0,rt15,rt15,rt299,rt233,rt106,rt78],
quote90 11937 104754281287 5170157196 144132871 1841429 0 0 0 0 0 0 [rt1,rt1,rt2,rt0,rt0,rt934,rt0,(119840319,2245986),rt1,rt0,rt1,rt1,rt3,rt4,rt2,rt2,rt0,rt3,rt0,(100657346,2698857),(81217927,3374274),rt3,(167311347,1566332),(134862391,1981119),(138813968,1921576)] [rt53,rt53,rt53,rt53,rt53,rt53,rt809,rt809,rt4,rt0,rt402,rt107,rt107,rt107,rt402,rt107,rt107,rt107,rt402,rt107,rt107,(118136439,2278721),(118646712,2268918),(134862391,1981119),(138813968,1921576)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt2,rt4,rt7,rt4,rt4,rt4,rt4,rt708,rt4,rt1,rt8,rt8,rt1,rt6,rt2,rt2,rt0,rt4,rt0,(99648250,2728128),rt232,rt0,rt259,rt116,rt78] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt7,rt7,rt2,rt15,rt15,rt15,rt7,rt15,rt15,rt15,rt4,rt15,rt15,(117862404,2283986),rt233,rt116,rt78],
quote90 11937 105908161765 5067415560 173944274 1501488 0 0 0 0 0 0 [rt7,rt6,rt2,rt4,rt0,rt4,rt1,rt4,rt0,rt0,rt1,rt1,rt6,rt0,rt7,rt0,rt6,rt4,rt6,(108934394,2484498),(82963260,3303047),rt3,(168346689,1554501),rt810,rt811] [rt21,rt21,rt21,rt21,rt21,rt21,rt151,rt151,rt1,rt1,rt0,rt108,rt108,rt108,rt0,rt108,rt108,rt108,(184044693,1417780),rt108,rt108,rt812,rt812,rt810,rt811],
quote90 11937 115177399595 2180484199 199537918 1289379 0 0 0 0 0 0 [rt3,rt0,rt11,rt2,rt0,rt2,rt0,(160197081,1647625),rt2,rt2,rt3,rt0,rt2,rt0,rt0,rt3,rt1,rt0,rt0,(116040394,2318991),(95574817,2846284),rt1,(175827937,1485877),(137104375,1947336),(140347787,1898464)] [rt68,rt68,rt68,rt68,rt68,rt68,rt813,rt813,rt1,rt0,rt814,rt109,rt109,rt109,rt1,rt109,rt109,rt109,rt814,rt109,rt109,(122313945,2198463),(124686144,2152888),(137104375,1947336),(140347787,1898464)],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt0,rt6,rt0,rt2,rt7,rt4,rt1,rt61,rt6,rt2,rt4,rt2,rt0,rt0,rt2,rt4,rt1,rt1,rt2,rt298,rt232,rt1,rt259,rt106,rt78] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt10,rt7,rt260,rt15,rt15,rt15,rt2,rt15,rt15,rt15,rt0,rt15,rt15,rt299,rt233,rt106,rt78],
quote90 11937 104952284586 5689228705 145792562 1816420 0 0 0 0 0 0 [rt2,rt0,rt1,rt1,rt1,(173772975,1502907),(245124749,1022855),(121049229,2222760),rt1,rt11,rt2,rt3,rt0,rt3,rt3,rt0,rt1,rt2,rt1,(101118154,2685491),(81544795,3360935),rt1,(167505247,1564116),(134913435,1980350),(138848889,1921050)] [rt54,rt54,rt54,rt54,rt54,rt54,rt815,rt815,rt1,(241433817,1043711),rt498,rt110,rt110,rt110,rt498,rt110,rt110,rt110,rt498,rt110,rt110,(118261579,2276317),(118784214,2266276),(134913435,1980350),(138848889,1921050)],
quote90 11937 107627056160 3139329724 164689428 1596292 0 0 0 0 0 0 [rt3,rt0,rt1,rt0,rt1,rt2,rt2,rt366,rt1,rt2,rt0,rt1,rt4,rt4,rt2,rt1,rt2,rt0,rt1,(106364813,2545804),(85266446,3209055),rt3,(169712952,1538889),rt816,rt817] [rt12,rt12,rt12,rt12,rt12,rt12,rt152,rt152,rt0,rt1,rt403,rt111,rt111,rt111,rt403,rt111,rt111,rt111,rt403,rt111,rt111,rt903,(120349780,2236198),rt816,rt817],
quote90 11937 105311564238 2163425147 148804093 1777810 0 0 0 0 0 0 [rt3,rt1,rt3,rt3,rt165,rt557,rt1096,rt368,rt3,rt1,rt2,rt2,rt2,rt1,rt1,rt1,rt0,rt0,rt2,(101954297,2661237),(82137902,3336730),(271765097,917349),(167857082,1560096),rt818,rt819] [rt13,rt13,rt13,rt13,rt13,rt13,rt153,rt153,rt1097,rt1097,rt404,rt112,rt112,rt112,rt404,rt112,rt112,rt112,rt404,rt112,rt112,rt904,(119033713,2261483),rt818,rt819],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt3,rt4,rt0,rt1,rt0,rt0,rt2,rt370,rt2,rt2,rt1,rt2,rt2,rt2,rt0,rt2,rt1,rt2,rt0,(111345645,2426970),(88799535,3076141),rt3,(171808800,1519186),rt820,rt821] [rt14,rt14,rt14,rt14,rt14,rt14,rt154,rt154,rt2,rt6,rt405,rt113,rt113,rt113,rt405,rt113,rt113,rt113,rt405,rt113,rt113,(121039013,2222957),(121836024,2207645),rt820,rt821]]
private theorem success : checkAll pk1_30_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201118308013304,41672114018950624,37028109978754144,49256781003890064,31860782020416540,45581468158990800,43788464689054992,51266826141827840⟩,⟨23201118080483756,38273933877307512,32603472416587524,44212436026353016,29000000030753780,41477027722424992,37537490446257352,46550665950870288⟩,⟨22185811008159792,29528667854272716,29284993923653384,36613605962929984,26939500424874784,34629834204017184,32707979814925084,39067983146427328⟩,⟨15838083052428644,28768615382061396,29284991546039720,35855027953180668,25250219871870584,33833814821194044,32707977437311420,38409664634500272⟩,⟨13442103811299106,27123827712287084,28062541605397620,34301534630635980,23448441015695880,32168685138587748,31594613431760068,36935743388354568⟩,⟨12471051473243802,27123827363007784,25138453697298616,32865992897686904,22311356893189712,31595405536319736,29416864405862324,35628202015095200⟩,⟨11073676347490866,24396961844808252,25138450059929660,31427904610918332,21272174017418008,29446830544569088,29087752252450004,34238094328262252⟩,⟨11073675981525318,24396961478842704,23380352979909264,30549036399189024,20422298845625200,29026007786956800,27716600304839108,33381673523489548⟩,⟨6347787911113747,23364725893408948,21622252267615064,29492800097057632,16931147990527700,27841542282138476,25646327735535052,32055778749622852⟩,⟨6347787315494499,21447323834995872,21622251671995816,28605977210796968,16931147394908452,26612201484647592,25646327139915804,31333586490444420⟩,⟨6347787130142443,21447323649643816,21622251486643760,28605977025444912,16931147209556396,26612201299295536,25646326954563748,31333586305092364⟩,⟨5837618451817243,19577853445439512,21622247708663436,27741321514089204,16815289900986990,25413590824490368,25646323176583424,30629445655141832⟩,⟨5837618119899231,19577853113521500,18991475833937728,25209215384026952,16002128720982330,24981313649679696,23790557437142924,29509810776333584⟩,⟨5837617746631775,13952321746488404,11506781932578010,19179056467746532,11936324107281634,18363960366740960,17897084296468690,22565398789901684⟩,⟨7605156548,5576557703415836,5849129692188087,11425679790447374,7409206912382308,13046442414555324,13258328999413848,18895564501586864⟩]
private theorem credit : claim92 pk1_30_18_0_0 mn introIndices startCap (flat92 52462872820609696) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_18_0_0 lg 52462872820609696 ≤ 94302824810951656 := by decide +kernel
theorem cert : Cert pk1_30_18_0_0 vx1 94302824810951656 := approve _ lg mn tickets _ success 52462872820609696 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_18_0_0 94302824810951656 ≤ 98204921986217432 := by decide +kernel
end pk1_30_18_0_0_v
namespace pk1_30_18_16_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![2367153954973,153783635984,23365251603,0],
vx0,
vx0,
vx34,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![7178721024173,543576717457,142104232630,2172550724],
![0,35201915556,22368604378,0],
![32017891965978,653135176510,0,0],
vx7] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732038191,111149093369,21550214506,395586613]
  | some i => match i.val with
    | 1 => ![339162344146,51041102788,8669967013,546762948]
    | 3 => ![738978235258,59395480719,13236652599,259662526]
    | 4 => ![598187407801,55423529064,11628541544,311080623]
    | 5 => vx15
    | 7 => vx15
    | 9 => ![1449516915873,113811124469,18401493442,521560212]
    | 10 => vx15
    | 12 => ![1489031286174,115557358865,17007687242,506774108]
    | 13 => ![1415604036873,104247194237,16578821642,534984958]
    | 15 => ![1580584564404,130590928445,20525432650,476441484]
    | 16 => ![2242136276418,137790858257,23545483331,359572024]
    | 17 => vx15
    | 18 => ![1506177476214,109985105693,17203530667,501093238]
    | 23 => ![1701400406873,127987364393,19433361321,441215106]
    | 24 => ![1537289548873,123518654633,17558891961,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,rt189,rt2,rt190,rt191,rt192,rt356,rt357,rt1,rt11,rt4,rt3,rt0,rt3,rt1,rt0,rt0,rt1,rt4,rt900,rt901,rt924,rt925,rt145,rt83] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt1093,rt1093,rt231,rt48,rt48,rt48,rt231,rt48,rt48,rt48,rt231,rt48,rt48,rt85,rt85,rt145,rt83],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt4,rt444,rt2,rt703,rt323,rt389,rt482,rt358,rt2,rt2,(202382980,1265800),rt1,rt1,rt2,rt1,rt3,rt2,rt0,rt2,(92381848,2951988),(75347809,3647484),(203800317,1256364),(125878293,2129984),rt263,rt264] [rt26,rt26,rt26,rt26,rt26,rt26,rt149,rt149,rt1,rt1,rt400,rt104,rt104,rt104,rt400,rt104,rt104,rt104,rt400,rt104,rt104,rt861,(117180033,2297096),rt263,rt264],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt1,rt2,rt2,rt2,rt278,rt193,rt0,rt360,rt0,rt0,(194093748,1334498),rt0,rt4,rt2,rt0,rt1,rt0,rt0,rt0,(88598058,3083123),(72663826,3789894),(201222576,1275417),(124286138,2160573),rt499,rt500] [rt17,rt17,rt17,rt17,rt17,rt17,rt150,rt150,rt0,rt0,rt401,rt105,rt105,rt105,rt401,rt105,rt105,rt105,rt401,rt105,rt105,rt902,(115697897,2325571),rt499,rt500],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt0,rt4,rt6,rt7,rt6,rt45,rt1,rt61,rt2,rt2,rt2,rt1,rt6,rt0,rt7,rt6,rt6,rt6,rt6,rt298,rt232,(208093691,1232103),rt349,rt49,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt2,rt2,rt2,rt15,rt15,rt15,rt4,rt15,rt15,rt15,rt0,rt15,rt15,rt223,rt350,rt49,rt51],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt1,rt1,rt2,rt0,rt2,rt45,rt2,rt61,rt2,rt0,rt0,rt3,rt0,rt3,rt0,rt0,rt2,rt0,rt1,rt298,rt232,(208093691,1232103),rt349,rt49,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt1098,rt1098,rt260,rt15,rt15,rt15,rt260,rt15,rt15,rt15,rt260,rt15,rt15,rt223,rt350,rt49,rt51],
quote90 11937 113810261194 5008082007 155944788 1696215 0 0 0 0 0 0 [rt0,rt1,rt1,rt2,rt0,(185873609,1402623),rt2,(128444061,2080690),rt0,rt1,rt4,rt11,rt0,rt11,rt11,rt1,rt3,rt2,rt3,rt7,(80464642,3405016),rt0,(128913627,2071669),(129253270,2065639),(135548176,1970786)] [rt300,rt300,rt300,rt300,rt300,rt300,rt1099,rt1099,(248163944,1005682),(248163944,1005682),rt905,rt211,rt211,rt211,rt905,rt211,rt211,rt211,rt905,rt211,rt211,(115886794,2321942),(120005624,2242810),(129253270,2065639),(135548176,1970786)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt6,rt0,rt2,rt2,rt1,rt7,rt0,rt61,rt2,rt8,rt0,rt7,rt1,rt1,rt0,rt4,rt0,rt2,rt2,rt298,rt232,rt0,rt349,rt49,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt1,rt0,rt2,rt15,rt15,rt15,rt2,rt15,rt15,rt15,rt0,rt15,rt15,rt223,rt350,rt49,rt51],
quote90 11937 115556502251 4759631530 144132871 1841429 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt4,rt4,rt1,(119840319,2245986),rt1,rt2,rt1,rt1,rt3,rt0,rt1,rt2,rt0,rt1,rt0,(100657346,2698857),(81217927,3374274),(209438072,1224507),(129360480,2064024),(129370904,2063867),(135628653,1969573)] [rt53,rt53,rt53,rt53,rt53,rt53,rt809,rt809,rt0,rt1,rt402,rt107,rt107,rt107,rt402,rt107,rt107,rt107,rt402,rt107,rt107,(116354829,2312950),(120421599,2234819),(129370904,2063867),(135628653,1969573)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt0,rt7,rt7,rt4,rt2,rt114,rt6,rt708,rt6,rt1,rt4,rt6,rt0,rt2,rt0,rt6,rt2,rt4,rt0,(99648250,2728128),rt232,rt0,rt349,rt49,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt6,rt6,rt2,rt15,rt15,rt15,rt7,rt15,rt15,rt15,rt6,rt15,rt15,rt223,rt350,rt49,rt51],
quote90 11937 130590107682 4116261959 173944274 1501488 0 0 0 0 0 0 [rt4,rt6,rt0,rt8,rt2,rt1,rt1,rt8,rt0,rt1,rt0,rt0,rt6,rt0,rt7,rt2,rt2,rt8,rt4,(108934394,2484498),(82963260,3303047),(211114318,1215035),(130395822,2048423),rt501,rt502] [rt21,rt21,rt21,rt21,rt21,rt21,rt151,rt151,rt2,rt2,rt0,rt108,rt108,rt108,rt0,rt108,rt108,rt108,rt0,rt108,rt108,(120384200,2235537),(121385398,2216302),rt501,rt502],
quote90 11937 137789994951 831748355 199537918 1289379 0 0 0 0 0 0 [rt3,rt1,rt1,rt2,rt0,rt2,rt1,(160197081,1647625),rt0,rt4,rt1,rt1,rt1,rt0,rt0,rt1,rt0,rt2,rt0,(116040394,2318991),(95574817,2846284),rt1,(137877071,1935693),rt1100,rt1101] [rt68,rt68,rt68,rt68,rt68,rt68,rt813,rt813,rt0,rt2,rt814,rt109,rt109,rt109,rt1,rt109,rt109,rt109,rt1,rt109,rt109,(122313945,2198463),(128349688,2082503),rt1100,rt1101],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt0,rt6,rt0,rt8,rt6,rt45,rt0,rt61,rt2,rt2,rt6,rt1,rt1,rt0,rt0,rt4,rt0,rt1,rt0,rt298,rt232,rt0,rt349,rt49,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt7,rt2,rt2,rt15,rt15,rt15,rt0,rt15,rt15,rt15,rt260,rt15,rt15,rt223,rt350,rt49,rt51],
quote90 11937 109984263872 5522167832 145792562 1816420 0 0 0 0 0 0 [rt1,rt0,rt1,rt1,rt0,rt0,(245124749,1022855),(121049229,2222760),rt1,rt3,rt1,rt1,rt1,rt3,rt3,rt3,rt1,rt0,rt2,(101118154,2685491),(81544795,3360935),(209752001,1222733),(129554381,2061102),(129421948,2063098),(135663574,1969047)] [rt54,rt54,rt54,rt54,rt54,rt54,rt815,rt815,(241433817,1043711),rt1,rt0,rt110,rt110,rt110,rt498,rt110,rt110,rt110,rt498,rt110,rt110,(114819480,2344091),(120602101,2231351),(129421948,2063098),(135663574,1969047)],
quote90 11937 127986576628 2017175857 164689428 1596292 0 0 0 0 0 0 [rt1,rt1,rt3,rt1,rt3,rt0,rt0,rt366,rt4,rt0,(233015764,1091278),rt1,rt2,rt0,rt2,rt3,rt1,rt2,rt0,(106364813,2545804),(85266446,3209055),(213326334,1202536),(131762085,2027836),rt503,rt504] [rt12,rt12,rt12,rt12,rt12,rt12,rt152,rt152,rt0,rt1,rt403,rt111,rt111,rt111,rt403,rt111,rt111,rt111,rt403,rt111,rt111,rt903,(122657252,2191867),rt503,rt504],
quote90 11937 123517786437 977268208 148804093 1777810 0 0 0 0 0 0 [rt1,rt3,rt3,rt3,rt165,rt0,rt1,rt368,rt0,rt2,rt6,rt1,rt4,rt0,rt0,rt3,rt2,rt4,rt0,(101954297,2661237),(82137902,3336730),rt1,(129906215,2055800),rt505,rt506] [rt13,rt13,rt13,rt13,rt13,rt13,rt153,rt153,rt1,rt1,rt404,rt112,rt112,rt112,rt404,rt112,rt112,rt112,rt404,rt112,rt112,rt904,(120929623,2225058),rt505,rt506],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt1,rt2,rt0,rt1,rt1,rt0,rt1,rt370,rt1,rt0,rt1,rt0,rt1,rt0,rt2,rt0,rt1,rt1,rt1,(111345645,2426970),(88799535,3076141),rt1,(133857934,1996255),rt507,rt508] [rt14,rt14,rt14,rt14,rt14,rt14,rt154,rt154,rt0,rt4,rt405,rt113,rt113,rt113,rt405,rt113,rt113,rt113,rt405,rt113,rt113,rt6,(124608276,2154384),rt507,rt508]]
private theorem success : checkAll pk1_30_18_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201145584188120,41672141295125440,37028137254928960,49256808280064880,31860809296591356,45581495435165616,43788491965229808,51266853418002656⟩,⟨23201145274080188,38273961070903944,32603499610183956,44212463219949448,29000027224350212,41477054916021424,37537517639853784,46550693144466720⟩,⟨22185838201756232,29528695047869152,29285021117249816,36613633156526424,26939527618471216,34629861397613620,32708007008521516,39068010340023760⟩,⟨15838105916663172,28768638246295932,29285014410274248,35855050817415204,25250242736105112,33833837685428576,32708000301545948,38409687498734800⟩,⟨13442123228106564,27123847129094540,28062561022205072,34301554047443436,23448460432503332,32168704555395228,31594632848567520,36935762805162016⟩,⟨12471067569870024,27123843459634276,25138469793925104,32866008994313392,22311372989816164,31595421632946252,29416880502488816,35628218111721696⟩,⟨11073689042381774,24396974539699160,25138462754820556,31427917305809232,21272186712308912,29446843239459996,29087764947340904,34238107023153152⟩,⟨11073685726368214,24396971223685600,23380362724752148,30549046144031916,20422308590468088,29026017531799700,27716610049681980,33381683268332440⟩,⟨6347793803917880,23364731786213092,21622258160419200,29492805989861768,16931153883331836,27841548174942620,25646333628339168,32055784642426980⟩,⟨6347793208298624,21447329727800012,21622257564799944,28605983103601100,16931153287712580,26612207377451728,25646333032719912,31333592383248540⟩,⟨6347793000100780,21447329519602168,21622257356602100,28605982895403256,16931153079514736,26612207169253884,25646332824522068,31333592175050696⟩,⟨5837620832184983,19577855825807268,21622250089031184,27741323894456956,16815292281354730,25413593204858124,25646325556951152,30629448035509572⟩,⟨5837615461209271,19577850454831556,18991473175247772,25209212725336992,16002126062292370,24981310990989756,23790554778452952,29509808117643624⟩,⟨5837615087941819,13952319087798460,11506779273887966,19179053809056572,11936321448591678,18363957708051016,17897081637778730,22565396131211732⟩,⟨4946466596,5576555044725884,5849127033498135,11425677131757422,7409204253692356,13046439755865372,13258326340723896,18895561842896912⟩]
private theorem credit : claim92 pk1_30_18_16_0 mn introIndices startCap (flat92 52462900245921336) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_18_16_0 lg 52462900245921336 ≤ 93739675290368230 := by decide +kernel
theorem cert : Cert pk1_30_18_16_0 vx1 93739675290368230 := approve _ lg mn tickets _ success 52462900245921336 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_18_16_0 93739675290368230 ≤ 97641772465634006 := by decide +kernel
end pk1_30_18_16_0_v
namespace pk1_30_18_2_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
![0,0,0,567846508],
![2609479554086,0,25681312898,0],
![0,122205742746,0,0],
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
![0,0,142104262336,0],
![10534640253419,621533811700,0,1946176794],
![0,5722391188,30962751827,0],
![30506618134902,472152804309,0,0],
![22856032845581,117105519794,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883134036,96252065356,18379831412,466973793]
  | some i => match i.val with
    | 1 => ![339162335894,51041126173,8669967011,546762936]
    | 3 => ![693581342800,59423138920,14009949175,259446018]
    | 4 => ![554279421711,53828834459,11911107565,328445965]
    | 5 => ![1073148418900,92916292424,16168998046,534984794]
    | 7 => ![1082221329199,92916292424,16168998046,534984794]
    | 9 => ![1097007098470,93365761710,16528474332,522526396]
    | 10 => ![1073148418900,92916292424,16168998046,534984794]
    | 12 => ![1098120891199,93386743380,16545254224,521944870]
    | 13 => ![1152087192199,92916322288,16578821642,534984794]
    | 15 => ![1325810515420,98936654872,18616333188,460707708]
    | 16 => ![1834329237199,106101928590,21665203228,393376894]
    | 17 => ![1119395499970,92916322288,16168998046,534984794]
    | 18 => ![1266256709950,93066769468,16289287390,530816034]
    | 23 => ![1243640525199,96854188684,17896295752,480998462]
    | 24 => ![1075666970199,92597100957,15757091420,549260394]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt719,rt372,rt883,rt373,rt374,rt375,rt559,rt560,rt1,rt2,(178843364,1460886),rt2,rt2,rt1,rt0,rt3,rt1,rt2,rt0,rt900,rt901,rt3,rt420,rt116,rt142] [rt31,rt31,rt31,rt31,rt31,rt31,rt243,rt243,rt1102,rt1102,rt231,rt48,rt48,rt48,rt231,rt48,rt48,rt48,rt231,rt48,rt48,rt85,rt85,rt116,rt142],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt1,rt1,rt0,rt723,rt376,rt467,rt0,rt561,rt1,rt0,rt0,rt1,rt1,rt0,rt0,rt1,rt0,rt0,rt0,(94201370,2888929),(74482378,3690560),rt1,rt971,rt421,rt422] [rt32,rt32,rt32,rt32,rt32,rt32,rt244,rt244,(224919045,1137030),(224919045,1137030),rt822,rt212,rt212,rt212,rt822,rt212,rt212,rt212,rt822,rt212,rt212,rt423,rt423,rt421,rt422],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt562,(194957503,1327339),rt1,rt2,rt823,rt378,rt2,rt564,rt1,rt0,(195550274,1322427),rt0,rt0,rt2,rt2,rt3,rt4,rt0,rt0,(89262919,3060081),(71826785,3835616),(261862135,952167),rt973,rt424,rt425] [rt33,rt33,rt33,rt33,rt33,rt33,rt245,rt245,rt1,(213127800,1203658),rt824,rt213,rt213,rt213,rt824,rt213,rt213,rt213,rt824,rt213,rt213,rt426,rt426,rt424,rt425],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt1,rt7,rt7,rt4,rt7,rt82,rt0,rt115,rt10,rt2,rt1,rt1,rt6,rt0,rt6,rt6,rt7,rt4,rt6,rt589,rt1103,rt1,rt1104,rt509,rt825] [rt5,rt5,rt5,rt5,rt5,rt5,rt74,rt74,rt2,rt0,rt2,rt66,rt66,rt66,rt0,rt66,rt66,rt66,rt0,rt66,rt66,rt510,rt510,rt509,rt825],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt4,rt0,rt0,rt82,rt2,rt115,rt2,rt0,rt1,rt3,rt0,rt3,rt1,rt0,rt1,rt0,rt1,rt589,(77164092,3561274),rt3,(164906589,1593811),rt1105,rt1106] [rt5,rt5,rt5,rt5,rt5,rt5,rt246,rt246,(236058303,1074086),rt1,rt1107,rt214,rt214,rt214,rt0,rt214,rt214,rt214,rt0,rt214,rt214,rt1108,rt1108,rt1105,rt1106],
quote90 11937 93364977043 5753658008 133781347 1997409 0 0 0 0 0 0 [rt3,rt1,rt2,rt0,rt0,rt543,rt0,(103065092,2629017),rt0,rt3,rt2,rt11,rt0,rt1,rt3,rt1,rt3,rt2,rt3,(99712580,2726262),(77445965,3547894),rt1,(165073797,1591900),(134273358,1989995),(138410990,1927648)] [rt41,rt41,rt41,rt41,rt41,rt41,rt1109,rt1109,rt2,rt4,rt826,rt215,rt215,rt215,rt826,rt215,rt215,rt215,rt826,rt215,rt215,(117059983,2299402),(117059983,2299402),(134273358,1989995),(138410990,1927648)],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt4,rt0,rt1,rt1,rt0,rt6,rt0,rt115,rt0,rt4,rt1,rt6,rt0,rt2,rt0,rt1,rt2,rt0,rt0,rt589,rt1103,rt0,rt1104,rt509,rt825] [rt5,rt5,rt5,rt5,rt5,rt5,rt74,rt74,rt1,rt2,rt2,rt66,rt66,rt66,rt2,rt66,rt66,rt66,rt2,rt66,rt66,rt510,rt510,rt509,rt825],
quote90 11937 93385957731 5602196923 133917164 1995362 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt0,rt2,rt4,(103168672,2626013),rt2,rt6,(218529066,1173137),rt4,rt3,rt0,rt1,rt2,rt4,rt3,rt1,(99752062,2725116),(77467196,3546887),rt3,(165086392,1591756),(134276673,1989945),(138413259,1927614)] [rt42,rt42,rt42,rt42,rt42,rt42,rt1110,rt1110,rt2,rt2,rt827,rt216,rt216,rt216,rt827,rt216,rt216,rt216,rt827,rt216,rt216,(117068914,2299231),(117068914,2299231),(134276673,1989945),(138413259,1927614)],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt2,rt6,rt2,rt2,rt6,rt114,rt7,rt732,rt4,rt2,rt4,rt2,rt0,rt7,rt0,rt4,rt4,rt1,rt2,(99831044,2722825),(78495987,3498055),rt4,(165696677,1584782),rt1111,rt1112] [rt5,rt5,rt5,rt5,rt5,rt5,rt247,rt247,rt10,rt6,rt6,rt217,rt217,rt217,rt4,rt217,rt217,rt217,rt4,rt217,rt217,rt1113,(117501690,2290916),rt1111,rt1112],
quote90 11937 98935777976 5336106204 157765465 1675411 0 0 0 0 0 0 [rt4,rt7,rt7,rt4,rt2,rt0,rt0,rt6,rt0,rt2,rt1,rt2,rt8,rt2,rt4,rt0,rt8,rt2,rt6,(104625189,2587308),(81807781,3350203),rt3,(167661252,1562334),(134954503,1979731),rt1114] [rt35,rt35,rt35,rt35,rt35,rt35,rt828,rt828,rt2,rt4,rt1115,rt218,rt218,rt218,rt1115,rt218,rt218,rt218,rt0,rt218,rt218,(118894843,2264151),(118894843,2264151),(134954503,1979731),rt1114],
quote90 11937 106101060699 2721845481 183603345 1421438 0 0 0 0 0 0 [rt3,rt4,rt3,rt0,(296783561,829386),rt2,rt1,(134773295,1982462),rt1,rt1,(244920555,1024009),rt0,rt2,rt1,rt2,rt3,rt2,rt0,rt2,(111799001,2416154),(91501975,2982482),rt1,(173411904,1505900),(136468357,1956920),(139912665,1905020)] [rt57,rt57,rt57,rt57,rt57,rt57,rt1116,rt1116,rt3,rt1,rt906,rt219,rt219,rt219,rt906,rt219,rt219,rt219,rt1,rt219,rt219,(121162128,2220591),(122972845,2185804),(136468357,1956920),(139912665,1905020)],
quote90 11937 92915508260 6112114985 136511635 1956268 0 0 0 0 0 0 [rt0,rt6,rt1,rt4,rt2,rt6,rt2,rt115,rt7,rt0,rt7,rt1,rt2,rt0,rt1,rt2,rt4,rt4,rt0,rt589,(77872768,3527636),rt2,(165326979,1589007),(134340008,1988991),(138456588,1926961)] [rt5,rt5,rt5,rt5,rt5,rt5,(62395939,4433746),(62395939,4433746),rt7,rt10,rt0,rt511,rt511,rt511,rt0,rt511,rt511,rt511,rt0,rt511,rt511,rt1113,(117239523,2295953),(134340008,1988991),(138456588,1926961)],
quote90 11937 93065911244 6083854316 138044737 1933167 0 0 0 0 0 0 [rt2,rt2,rt2,rt1,rt0,(164538194,1598020),rt1,(101588629,2671844),rt3,rt3,rt0,rt3,rt2,rt1,rt3,rt3,rt1,rt2,rt2,(99149787,2742586),(80672472,3396534),rt3,(166987780,1570029),(134777212,1982403),(138755694,1922454)] [rt301,rt301,rt301,rt301,rt301,rt301,rt1117,rt1117,rt1,(236734086,1070268),rt829,rt220,rt220,rt220,rt829,rt220,rt220,rt220,rt829,rt220,rt220,(117037462,2299835),(118417259,2273326),(134777212,1982403),(138755694,1922454)],
quote90 11937 96853293348 3733146244 151663452 1745137 0 0 0 0 0 0 [rt1,rt0,rt1,rt3,(245154692,1022686),rt0,(225804638,1132026),(111508434,2423086),rt3,rt4,rt1,rt4,rt2,rt0,rt0,rt11,rt0,rt3,rt0,(102930983,2632907),(80241322,3415212),rt1,(166732019,1572952),(134709883,1983417),(138709633,1923148)] [rt147,rt147,rt147,rt147,rt147,rt147,(67650312,4080665),(67650312,4080665),(245762222,1019253),rt1,(178006379,1467823),rt512,rt512,rt512,(178006379,1467823),rt512,rt512,rt512,(178006379,1467823),rt512,rt512,(118235890,2276811),(118235890,2276811),(134709883,1983417),(138709633,1923148)],
quote90 11937 92596246230 2991843175 131178877 2036624 0 0 0 0 0 0 [rt3,rt1,rt3,rt871,rt1,rt1012,rt1059,rt1060,rt11,rt0,rt0,rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt1,(97897561,2778909),(77039143,3567204),rt1,(164832468,1594657),(134209828,1990952),(138367528,1928303)] [rt43,rt43,rt43,rt43,rt43,rt43,rt1118,rt1118,(233744221,1087162),(233744221,1087162),rt830,rt221,rt221,rt221,rt830,rt221,rt221,rt221,rt830,rt221,rt221,(116888847,2302690),(116888847,2302690),(134209828,1990952),(138367528,1928303)],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt0,rt2,rt3,rt1,rt0,rt699,rt1,rt566,rt2,rt2,(227985650,1119702),rt0,rt0,rt0,rt2,rt1,rt1,rt0,rt2,(104068714,2600584),(79788424,3436709),(269508620,925283),(166463358,1576022),rt1119,rt1120] [rt19,rt19,rt19,rt19,rt19,rt19,rt248,rt248,(248478715,1003903),(248478715,1003903),rt831,rt222,rt222,rt222,rt831,rt222,rt222,rt222,rt831,rt222,rt222,rt1121,rt1121,rt1119,rt1120]]
private theorem success : checkAll pk1_30_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541517107353132,34012512818290460,29368508778093972,41597179803229888,24201180819756368,37921866958330624,36128863488394816,43607224941167664⟩,⟨15541515852728368,30614331649552120,24943870188832140,36552833798597624,21340397802998392,33817425494669604,29877888218501972,38891063723114904⟩,⟨11210371124019184,23624108003071088,21625391991612064,28954004030888656,19330118530662516,26970232271975868,25048377882883768,31408381214386008⟩,⟨11210370166179784,22339176385821052,21625391033772664,28195427440913612,18926066177066444,26179412523368944,25048376925044368,30750064122233224⟩,⟨9013101313746694,20923573039548320,20678569182554824,26774603687057348,17382725442022478,24814610403435684,24067790302339152,29303919711829264⟩,⟨9013101070565874,20923572796367500,18345475365612380,25604397314374720,16431631547901228,24372446823449484,22232447346017416,28087687119174840⟩,⟨6688228537889850,18707049032689372,18345474367049800,24253520706513316,15522009434056164,22572546034654720,21933448502808296,26786917478191960⟩,⟨6688228018777802,18707048513577324,16888318119292754,23560211228173276,14785860506930256,22250420765378892,20778376435034776,26035128086932380⟩,⟨1788374729149355,17631682221373660,15431158219184606,22703025042313032,11539285275953640,21276049077493536,18973294969354864,24886444786095576⟩,⟨1788374510322123,15846520594971858,15431158000357374,21883659547640344,11539285057126408,20178948712013920,18973294750527632,24220174165382068⟩,⟨1788374204546579,15846520289196314,15431157694581830,21883659241864800,11539284751350864,20178948406238376,18973294444752088,24220173859606524⟩,⟨1788370745742555,14105984458007084,15431154235777806,21084774639111460,11539281292546840,19109272304448280,18973290985948064,23570556758963380⟩,⟨1788364113272427,14105977825536956,13157350354968470,19921636309790604,10816984989943064,18738651757426952,17395250709544946,22611790390917264⟩,⟨1788363594718571,9062896330584942,8609755339736197,13916478457204502,7205536120720953,12922374613110704,12302268477784682,16656849581463656⟩,⟨5745481940,4824755444505858,3816179780568961,8640929479592879,4790488124852209,9666995428895776,8606662159939231,13483169463982796⟩]
private theorem credit : claim92 pk1_30_18_2_0 mn introIndices startCap (flat92 44803276765794016) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_18_2_0 lg 44803276765794016 ≤ 85057491735753616 := by decide +kernel
theorem cert : Cert pk1_30_18_2_0 vx1 85057491735753616 := approve _ lg mn tickets _ success 44803276765794016 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_18_2_0 85057491735753616 ≤ 88758701323195612 := by decide +kernel
end pk1_30_18_2_0_v
namespace pk1_30_22_16_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx33,
vx0,
![2122491712188,35333829850,19970246241,0],
vx0,
![103696527263,4609702524,0,0],
![0,142213444051,0,1015124719],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![7452599157187,540981964226,144778972426,2054455742],
![0,35201915556,9445938887,0],
![32017891965978,653135176510,12922665492,0],
vx7] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732029781,111149093367,21550214524,395586613]
  | some i => match i.val with
    | 1 => ![339162344145,51041097238,8669967105,546762954]
    | 3 => ![738978235257,59395480719,13236652598,259662526]
    | 4 => ![598187407800,55423529064,11628541562,308508556]
    | 5 => vx16
    | 7 => vx16
    | 9 => ![1429963331872,114041020558,20577527668,529300720]
    | 10 => vx16
    | 12 => ![1488833435183,115563746571,17024433532,506839612]
    | 13 => ![1415604036872,104247194235,16578821642,534985228]
    | 15 => ![1580584564403,130590928443,20525432812,476441484]
    | 16 => ![2242136276417,137790858255,23545483330,359572024]
    | 17 => vx16
    | 18 => ![1505910229872,109928351391,17219944312,501181882]
    | 23 => ![1701400406872,127987364391,19433361320,441215106]
    | 24 => ![1537289548872,123518654631,17558891960,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt322,rt189,rt781,rt190,rt191,rt192,(150632876,1756913),(74386576,3695793),rt3,rt0,(165056045,1592103),rt0,rt0,rt2,rt2,rt3,rt2,rt0,rt0,(75343201,3647702),(62504779,4426079),rt924,rt925,rt145,rt83] [rt9,rt9,rt9,rt9,rt9,rt9,rt797,rt797,rt0,(179892496,1452191),(141685221,1878311),rt513,rt513,rt513,(141685221,1878311),rt513,rt513,rt513,(141685221,1878311),rt513,rt513,rt85,rt85,rt145,rt83],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt1,rt444,rt4,rt703,rt323,rt389,(207716445,1234235),(102575993,2643204),rt3,rt1,rt2,rt2,rt0,rt0,rt2,rt3,rt0,rt4,rt2,(86088343,3175513),(70126707,3928478),(203800317,1256364),(125878293,2129984),rt263,rt264] [rt26,rt26,rt26,rt26,rt26,rt26,(73527873,3742698),(73527873,3742698),(205548032,1246488),(205548032,1246488),(161891794,1628260),rt514,rt514,rt514,(161891794,1628260),rt514,rt514,rt514,(161891794,1628260),rt514,rt514,rt861,(117180033,2297096),rt263,rt264],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt277,rt0,rt0,rt0,rt2,rt193,rt2,(92649382,2942716),rt1,rt0,(180306429,1448761),rt1,rt0,rt1,rt6,rt1,rt1,rt2,rt0,(82304552,3329929),(67442724,4093594),(201222576,1275417),(124286138,2160573),rt499,rt500] [rt17,rt17,rt17,rt17,rt17,rt17,rt799,rt799,(196513701,1314442),(196513701,1314442),(154776259,1709568),rt515,rt515,rt515,(154776259,1709568),rt515,rt515,rt515,(154776259,1709568),rt515,rt515,rt902,(115697897,2325571),rt499,rt500],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt1,rt4,rt6,rt6,rt6,rt45,rt1,rt348,rt4,rt2,rt2,rt2,rt6,rt0,rt4,rt7,rt4,rt2,rt6,rt1122,rt907,rt1,rt349,rt49,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt103,rt103,(220595229,1161462),rt0,rt1123,rt50,rt50,rt50,rt4,rt50,rt50,rt50,rt0,rt50,rt50,rt223,rt350,rt49,rt51],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt2,rt45,rt2,rt348,rt2,rt2,rt0,rt1,rt0,rt11,rt0,rt1,rt0,rt0,rt4,rt1122,rt907,rt1,rt349,rt49,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt103,rt103,rt1,rt1,rt1123,rt50,rt50,rt50,rt1123,rt50,rt50,rt50,rt1123,rt50,rt50,rt223,rt350,rt49,rt51],
quote90 11937 114040233269 4999695640 174385756 1497829 0 0 0 0 0 0 [rt3,rt4,rt1,rt0,rt2,(207853753,1233459),rt2,(146322455,1808436),rt2,rt3,rt2,rt3,rt0,rt1,rt3,rt1,rt3,rt1,rt3,(102763465,2637766),(74870776,3670126),(208356597,1230618),(128692502,2075917),(129195059,2066516),(135508352,1971386)] [rt832,rt832,rt832,rt832,rt832,rt832,(86182028,3171690),(86182028,3171690),(245362228,1021513),(245362228,1021513),(193249878,1341491),rt516,rt516,rt516,(193249878,1341491),rt516,rt516,rt516,(193249878,1341491),rt516,rt516,(115948432,2320757),(119799779,2246765),(129195059,2066516),(135508352,1971386)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt7,rt2,rt0,rt0,rt2,rt6,rt2,rt348,rt0,rt4,rt2,rt4,rt1,rt0,rt1,rt1,rt0,rt2,rt2,rt1122,rt907,rt0,rt349,rt49,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt103,rt103,rt0,rt1,rt4,rt50,rt50,rt50,rt2,rt50,rt50,rt50,rt4,rt50,rt50,rt223,rt350,rt49,rt51],
quote90 11937 115562961062 4759386070 144274789 1839290 0 0 0 0 0 0 [rt0,rt1,rt2,rt0,rt1,rt0,rt0,(124389775,2158582),rt0,rt1,(206811294,1239350),rt2,rt3,rt2,rt0,rt0,rt1,rt3,rt2,(94403243,2881933),(75993051,3616857),rt0,(129358242,2064057),(129370315,2063876),(135628250,1969579)] [rt833,rt833,rt833,rt833,rt833,rt833,(89164301,3063499),(89164301,3063499),rt0,rt1,(177528222,1471785),rt517,rt517,rt517,(177528222,1471785),rt517,rt517,rt517,(177528222,1471785),rt517,rt517,(116356560,2312916),(120419516,2234859),(129370315,2063876),(135628250,1969579)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt2,rt4,rt6,rt4,rt6,rt2,rt6,rt6,rt4,rt0,rt2,rt4,rt0,rt6,rt2,rt7,rt8,rt0,rt0,(93354745,2918271),rt907,rt1,rt349,rt49,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt800,rt800,rt4,rt4,rt0,rt50,rt50,rt50,rt0,rt50,rt50,rt50,rt2,rt50,rt50,rt223,rt350,rt49,rt51],
quote90 11937 130590107682 4116261959 173944274 1501488 0 0 0 0 0 0 [rt4,rt0,rt7,rt2,rt0,rt4,rt0,rt6,rt2,rt1,rt0,rt1,rt6,rt0,rt7,rt0,rt10,rt8,rt4,(102640889,2641322),(77742158,3533836),(211114318,1215035),(130395822,2048423),rt501,rt502] [rt21,rt21,rt21,rt21,rt21,rt21,rt801,rt801,rt2,rt2,rt0,rt518,rt518,rt518,rt0,rt518,rt518,rt518,(193019369,1343402),rt518,rt518,(120384200,2235537),(121385398,2216302),rt501,rt502],
quote90 11937 137789994951 831748355 199537918 1289379 0 0 0 0 0 0 [rt3,rt0,rt3,rt0,rt0,rt1,rt0,(164643165,1596821),rt1,rt1,rt1,rt2,rt4,rt0,rt0,rt3,rt6,rt2,rt2,(109746889,2465113),(90353715,3022278),(223226658,1146593),(137877071,1935693),rt1100,rt1101] [rt68,rt68,rt68,rt68,rt68,rt68,(118018501,2280987),(118018501,2280987),rt1,rt0,rt2,rt519,rt519,rt519,rt0,rt519,rt519,rt519,(206382422,1241773),rt519,rt519,(122313945,2198463),(128349688,2082503),rt1100,rt1101],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt0,rt4,rt0,rt6,rt0,rt45,rt1,rt348,rt6,rt1,rt4,rt2,rt0,rt0,rt0,rt6,rt4,rt0,rt0,rt1122,rt907,rt4,rt349,rt49,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt103,rt103,rt0,rt6,rt2,rt50,rt50,rt50,rt2,rt50,rt50,rt50,rt0,rt50,rt50,rt223,rt350,rt49,rt51],
quote90 11937 109927488150 5524052777 145931660 1814324 0 0 0 0 0 0 [rt0,rt1,rt4,rt3,rt2,rt0,rt3,(125596631,2135395),rt3,rt1,rt1,rt3,rt6,rt1,rt1,rt2,rt0,rt0,rt0,(94863269,2866923),(76318599,3601405),rt1,(129551359,2061147),(129421152,2063109),(135663030,1969055)] [rt834,rt834,rt834,rt834,rt834,rt834,(90029392,3033518),(90029392,3033518),rt0,(226499400,1128100),(178393314,1464616),rt520,rt520,rt520,(178393314,1464616),rt520,rt520,rt520,(178393314,1464616),rt520,rt520,(114802221,2344503),(120599288,2231405),(129421152,2063109),(135663030,1969055)],
quote90 11937 127986576628 2017175857 164689428 1596292 0 0 0 0 0 0 [rt3,rt0,rt3,rt3,rt3,rt0,rt0,(139259697,1914859),rt3,rt0,rt0,rt0,rt2,rt0,rt0,rt3,rt2,rt1,rt2,(100071308,2715856),(80045343,3424515),rt1,(131762085,2027836),rt503,rt504] [rt12,rt12,rt12,rt12,rt12,rt12,rt803,rt803,rt1,(238934325,1057835),rt4,rt521,rt521,rt521,(188187193,1383449),rt521,rt521,rt521,(188187193,1383449),rt521,rt521,rt903,(122657252,2191867),rt503,rt504],
quote90 11937 123517786437 977268208 148804093 1777810 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt165,rt0,rt3,(127688897,2095199),rt3,rt1,rt0,rt4,rt0,rt3,rt1,rt1,rt0,rt0,rt0,(95660791,2843790),(76916800,3573011),rt0,(129906215,2055800),rt505,rt506] [rt13,rt13,rt13,rt13,rt13,rt13,rt804,rt804,(228403597,1117340),(228403597,1117340),(179893080,1452187),rt522,rt522,rt522,(179893080,1452187),rt522,rt522,rt522,(179893080,1452187),rt522,rt522,rt904,(120929623,2225058),rt505,rt506],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt11,rt0,rt2,rt0,rt1,rt2,rt0,(152326695,1737558),rt3,rt1,(230140062,1107528),rt1,rt1,rt0,rt1,rt3,rt1,rt0,rt0,(105052140,2577121),(83578432,3277942),(216719569,1183362),(133857934,1996255),rt507,rt508] [rt14,rt14,rt14,rt14,rt14,rt14,rt805,rt805,(250826761,990967),rt3,rt2,rt523,rt523,rt523,rt2,rt523,rt523,rt523,(197553802,1305822),rt523,rt523,rt6,(124608276,2154384),rt507,rt508]]
private theorem success : checkAll pk1_30_22_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201144508899260,41672140219836584,37028136179640104,49256807204776024,31860808221302496,45581494359876752,43788490889940944,51266852342713792⟩,⟨23201144199132368,38273959995956128,32603498535236136,44212462145001632,29000026149402392,41477053841073600,37537516564905968,46550692069518896⟩,⟨22185837125209568,29528693971322488,29285020040703152,36613632079979760,26939526541924552,34629860321066956,32708005931974852,39068009263477096⟩,⟨15838104354326152,28768636683958908,29285012847937224,35855049255078180,25250241173768088,33833836123091552,32707998739208924,38409685936397776⟩,⟨13442121159012184,27123845060000160,28062558953110692,34301551978349064,23448458363408952,32168702486300852,31594630779473140,36935760736067640⟩,⟨12471068482141826,27123844371906612,25138470706197440,32866009906585736,22311373902088500,31595422545218588,29416881414761152,35628219023994032⟩,⟨11073689414263798,24396974911581184,25138463126702580,31427917677691264,21272187084190936,29446843611342016,29087765319222928,34238107395035176⟩,⟨11073688726901654,24396974224219040,23380365725285588,30549049144565360,20422311591001528,29026020532333136,27716613050215432,33381686268865896⟩,⟨6347796142482018,23364734124777208,21622260498983324,29492808328425892,16931156221895978,27841550513506740,25646335966903304,32055786980991124⟩,⟨6347795546857294,21447332066358656,21622259903358600,28605985442159756,16931155626271254,26612209716010376,25646335371278580,31333594721807208⟩,⟨6347795338705814,21447331858207176,21622259695207120,28605985234008276,16931155418119774,26612209507858896,25646335163127100,31333594513655728⟩,⟨5837622685104382,19577857678726652,21622251941950572,27741325747376344,16815294134274128,25413595057777512,25646327409870552,30629449888428968⟩,⟨5837615438763858,19577850432386128,18991473152802352,25209212702891548,16002126039846958,24981310968544332,23790554756007540,29509808095198212⟩,⟨1391314180663797,13952319065474688,13729929694041152,19179053786732808,11936321426267918,18363957685727248,17897081615454964,22565396108887964⟩,⟨4924171464,5576555022430752,5849127011203003,11425677109462290,7409204231397224,13046439733570240,13258326318428764,18895561820601780⟩]
private theorem credit : claim92 pk1_30_22_16_0 mn introIndices startCap (flat92 52462898058916432) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_22_16_0 lg 52462898058916432 ≤ 92986965009533158 := by decide +kernel
theorem cert : Cert pk1_30_22_16_0 vx1 92986965009533158 := approve _ lg mn tickets _ success 52462898058916432 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_22_16_0 92986965009533158 ≤ 96889062184798934 := by decide +kernel
end pk1_30_22_16_0_v
namespace pk1_30_24_0_0_v
private def lg : Ledger := ⟨vx1,![601887191206,83949256816,298186073,436235100],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![324753541852,30698030872,3129962917,190262954],
vx0,
![1502114632664,3844678765,12808808634,0],
![0,135784486031,7451039441,0],
vx0,
![0,0,0,951239559],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,661982282392,144441918099,1939624829],
![11319351417995,0,0,0],
![0,10114278897,30962751827,0],
![30506618134902,458873515025,0,0],
![22856032845581,137661643100,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2489703284006,121687336402,23726710478,356842044]
  | some i => match i.val with
    | 1 => ![339162325880,51041103412,8669967148,546762990]
    | 3 => ![767009209251,58285707578,12759173073,270022592]
    | 4 => ![883220272800,68858188509,20376990373,200261251]
    | 5 => vx17
    | 7 => vx17
    | 9 => ![1772374043701,113697061794,22056027796,510169992]
    | 10 => vx17
    | 12 => ![1800525634507,113716775201,19015727396,502388010]
    | 13 => ![1696653552463,113546359154,16578821642,534984806]
    | 15 => ![1938750729127,115570649092,20697668721,464178530]
    | 16 => ![2599332438740,123797129953,24771470209,341098472]
    | 17 => vx17
    | 18 => ![1826407456006,113765471978,18876700122,495233656]
    | 23 => ![2194529958844,117048371672,20913732292,410884624]
    | 24 => ![1997663837006,114882655816,19037610292,450656938]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(179363011,1456580),(144647577,1833673),rt0,rt4,(122851368,2188138),(90587343,3014181),(151226404,1750131),(74679676,3679783),rt2,rt0,rt881,rt0,rt0,rt2,rt0,rt1,rt1,rt0,rt0,rt700,rt701,rt3,rt420,rt116,rt142] [rt835,rt835,rt835,rt835,rt835,rt835,(53531381,5191416),(53531381,5191416),rt4,rt2,rt148,rt37,rt37,rt37,rt148,rt37,rt37,rt37,rt148,rt37,rt37,rt85,rt85,rt116,rt142],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt2,(210602512,1217927),rt2,(197838720,1303461),(178867888,1460683),(131892454,2025871),(202341478,1266144),(99921688,2720196),rt1,rt2,(187871973,1386061),rt1,rt0,rt2,rt0,rt1,rt2,rt2,rt1,(85758001,3188994),(60922762,4544774),rt3,(164146150,1602500),(134029156,1993675),(138243923,1930165)] [rt836,rt836,rt836,rt836,rt836,rt836,(71625212,3846626),(71625212,3846626),rt2,(171097784,1525078),(135150317,1976781),rt590,rt590,rt590,(135150317,1976781),rt590,rt590,rt590,(135150317,1976781),rt590,(75934144,3619653),(115584001,2327759),(116402153,2312041),(134029156,1993675),(138243923,1930165)],
quote90 11937 68857401908 7741178760 258251484 964862 250671290 991514 182483486 1430718 149293454 1772219 [rt1,rt1,rt2,rt2,rt0,rt0,rt2,rt2,rt2,rt2,(227139073,1124485),rt2,rt2,rt0,rt2,rt0,rt4,rt0,rt2,(103682277,2611115),(63138161,4381461),rt1,(165460338,1587483),(134375114,1988462),(138480606,1926599)] [rt837,rt837,rt837,rt837,rt837,rt837,(76539829,3590904),(76539829,3590904),(177319597,1473514),rt4,(140064934,1902726),rt524,rt524,rt524,(140064934,1902726),rt524,rt524,rt524,(140064934,1902726),rt524,rt524,(117334093,2294136),(117334093,2294136),(134375114,1988462),(138480606,1926599)],
quote90 11937 113545450892 5130767637 137025394 1948526 0 0 0 0 0 0 [rt4,rt2,rt4,rt2,rt6,rt2,rt1,rt8,rt4,rt1,rt1,rt0,rt4,rt0,rt4,rt4,rt6,rt4,rt6,rt1124,rt908,rt1,rt909,rt351,rt352] [rt5,rt5,rt5,rt5,rt5,rt5,rt525,rt525,rt4,rt0,rt591,rt24,rt24,rt24,rt591,rt24,rt24,rt24,rt2,rt24,rt910,rt1125,rt911,rt351,rt352],
quote90 11937 113545450892 5378770050 137025394 1948526 0 0 0 0 0 0 [rt0,rt0,rt2,rt2,rt1,rt2,rt1,(119129379,2259645),rt0,rt0,rt1,rt3,rt1,rt1,rt1,rt0,rt0,rt0,rt0,rt1124,rt908,rt1,rt909,rt351,rt352] [rt5,rt5,rt5,rt5,rt5,rt5,rt525,rt525,rt0,rt0,rt591,rt24,rt24,rt24,rt591,rt24,rt24,rt24,rt591,rt24,rt910,rt1125,rt911,rt351,rt352],
quote90 11937 113696258255 5012239340 186915419 1393988 0 0 0 0 0 0 [rt1,rt0,rt2,rt0,rt1,(222788098,1149071),rt2,rt4,rt0,rt3,rt2,rt0,rt1,rt3,rt3,rt2,rt3,rt0,rt3,(106931339,2532287),(68614499,4020613),(273144267,912500),(168708933,1550362),(135230304,1975575),(139065670,1917783)] [rt838,rt838,rt838,rt838,rt838,rt838,(88688469,3079990),(88688469,3079990),(192699549,1346052),(192699549,1346052),(152213574,1738851),rt526,rt526,rt526,(152213574,1738851),rt526,rt526,rt526,(152213574,1738851),rt526,rt526,(119637793,2249877),(119637793,2249877),(135230304,1975575),(139065670,1917783)],
quote90 11937 113545450892 5482367526 137025394 1948526 0 0 0 0 0 0 [rt4,rt1,rt0,rt0,rt0,rt8,rt2,(119129379,2259645),rt1,rt6,rt1,rt4,rt0,rt1,rt0,rt2,rt1,rt1,rt1,rt1124,rt908,rt0,rt909,rt351,rt352] [rt5,rt5,rt5,rt5,rt5,rt5,rt525,rt525,rt0,rt0,rt2,rt24,rt24,rt24,rt591,rt24,rt24,rt24,rt4,rt24,rt910,rt1125,rt911,rt351,rt352],
quote90 11937 113715971654 4829578724 161150161 1636734 0 0 0 0 0 0 [rt1,rt1,rt0,rt2,rt1,rt0,rt0,(136701740,1953403),rt0,rt2,(218585212,1172820),rt4,rt3,rt0,rt2,rt0,rt1,rt1,rt0,(99777691,2724373),(69151168,3987188),rt3,(169027288,1546724),(135314111,1974313),(139123005,1916919)] [rt839,rt839,rt839,rt839,rt839,rt839,(89879010,3038729),(89879010,3038729),(194206752,1333561),(194206752,1333561),(153404115,1725247),rt527,rt527,rt527,(153404115,1725247),rt527,rt527,rt527,(153404115,1725247),rt527,rt527,(119391265,2254613),(119863550,2245540),(135314111,1974313),(139123005,1916919)],
quote90 11937 113545450892 5580072009 140498418 1896194 0 0 0 0 0 0 [rt1,rt4,rt6,rt6,rt4,rt2,rt6,(121659112,2211043),rt4,rt2,rt6,rt6,rt0,rt2,rt1,rt6,rt6,rt1,rt4,(94043795,2894390),rt908,rt2,rt909,rt351,rt352] [rt5,rt5,rt5,rt5,rt5,rt5,(85486214,3200086),(85486214,3200086),rt4,rt2,rt4,rt24,rt24,rt24,rt7,rt24,rt24,rt24,rt4,rt24,rt910,(117834137,2284529),rt911,rt351,rt352],
quote90 11937 115569776039 4695091626 175403901 1489391 0 0 0 0 0 0 [rt6,rt6,rt8,rt7,rt1,rt2,rt2,rt7,rt0,rt0,rt1,rt3,rt6,rt1,rt7,rt0,rt4,rt2,rt6,(103735200,2609580),(71786236,3837830),rt1,(170590426,1529283),(135725605,1968112),(139404523,1912677)] [rt840,rt840,rt840,rt840,rt840,rt840,(95724613,2841938),(95724613,2841938),rt4,rt0,(159249718,1658450),rt528,rt528,rt528,(159249718,1658450),rt528,rt528,rt528,(159249718,1658450),rt528,rt528,(120465988,2233966),(120972030,2224244),(135725605,1968112),(139404523,1912677)],
quote90 11937 123796229959 1666411168 209927643 1221740 0 0 0 0 0 0 [rt1,rt0,rt0,rt0,rt0,rt0,rt2,(172231017,1515686),rt0,rt1,rt1,rt4,rt2,rt1,rt0,rt11,rt0,rt1,rt2,(113320615,2379851),(84379300,3245259),rt1,(178060704,1467373),(137692149,1938480),(140749903,1892404)] [rt290,rt290,rt290,rt290,rt290,rt290,(123457563,2176491),(123457563,2176491),rt1,rt0,(187186018,1391746),rt592,rt592,rt592,(187186018,1391746),rt592,rt592,rt592,(187186018,1391746),rt592,(105170379,2574300),(123069056,2183955),(126269482,2122469),(137692149,1938480),(140749903,1892404)],
quote90 11937 113545450892 5432123420 137025394 1948526 0 0 0 0 0 0 [rt0,rt2,rt4,rt4,rt4,(163323220,1611903),rt0,(119129379,2259645),rt6,rt0,rt4,rt0,rt4,rt0,rt2,rt7,rt0,rt2,rt1,rt1124,rt908,rt2,rt909,rt351,rt352] [rt5,rt5,rt5,rt5,rt5,rt5,rt525,rt525,rt0,rt2,rt591,rt24,rt24,rt24,rt4,rt24,rt24,rt24,rt2,rt24,rt910,rt1125,rt911,rt351,rt352],
quote90 11937 113764672920 5396658883 159971961 1650198 0 0 0 0 0 0 [rt2,rt0,rt2,(286010550,867263),rt1,rt2,rt3,(135843545,1966335),rt3,rt1,rt1,rt11,rt2,rt3,rt3,rt3,rt1,rt0,rt2,(99450567,2733862),(69644566,3956458),rt0,(169319975,1543380),(135391160,1973152),(139175718,1916125)] [rt841,rt841,rt841,rt841,rt841,rt841,(90973558,3000796),(90973558,3000796),(195592429,1322077),(195592429,1322077),(154498663,1712740),rt593,rt593,rt593,(154498663,1712740),rt593,rt593,rt593,(154498663,1712740),rt593,(86805003,3146266),(119302430,2256320),(120071105,2241552),(135391160,1973152),(139175718,1916125)],
quote90 11937 117047571815 2620100006 177234943 1474216 0 0 0 0 0 0 [rt1,rt0,rt3,rt1,rt0,rt1,rt1,(148417815,1782224),rt0,rt0,(228368739,1117537),rt1,rt0,rt2,rt0,rt3,rt0,rt4,rt1,(104243583,2596412),(76662309,3585091),rt1,(173482940,1505311),(136487057,1956638),(139925458,1904827)] [rt291,rt291,rt291,rt291,rt291,rt291,(106387923,2545252),(106387923,2545252),rt4,rt2,(170066738,1534847),rt594,rt594,rt594,(170066738,1534847),rt594,rt594,rt594,(170066738,1534847),rt594,(95551919,2846948),(120604048,2231313),(123023219,2184836),(136487057,1956638),(139925458,1904827)],
quote90 11937 114881869571 1539908419 161335606 1634615 0 0 0 0 0 0 [rt3,(307058170,793261),rt3,rt3,rt1,rt0,rt0,(136836817,1951368),rt1,rt4,rt2,rt2,rt2,rt1,rt2,rt11,rt0,rt0,rt1,(99829179,2722879),(72909329,3776484),rt3,(171256651,1523762),(135900988,1965469),(139524509,1910869)] [rt292,rt292,rt292,rt292,rt292,rt292,(98086499,2773429),(98086499,2773429),(196496418,1314585),rt0,(161741173,1629981),rt595,rt595,rt595,(161741173,1629981),rt595,rt595,rt595,(161741173,1629981),rt595,(90874204,3004239),(119405248,2254345),(121444475,2215167),(135900988,1965469),(139524509,1910869)],
quote90 11937 121686488544 4493635924 201073747 1276650 0 0 0 0 0 0 [rt3,rt4,rt1,rt4,rt1,(239663680,1053714),rt0,(165781882,1583809),rt0,rt0,(242868630,1035604),rt1,rt1,rt2,rt0,rt2,rt1,rt4,rt1,(110862357,2438500),(82289370,3330549),(286277832,866323),(176820946,1477647),(137365784,1943397),(140526626,1895769)] [rt293,rt293,rt293,rt293,rt293,rt293,(118834732,2265306),(118834732,2265306),rt0,rt1,(182549743,1430169),rt596,rt596,rt596,(182549743,1430169),rt596,rt596,rt596,(182549743,1430169),rt596,(102565490,2643509),(122401478,2196781),(125390323,2139359),(137365784,1943397),(140526626,1895769)]]
private theorem success : checkAll pk1_30_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨30082080402949164,48553076113886488,43909072073690000,56137743098825936,38741744115352400,52462430253926648,50669426783990848,58147788236763696⟩,⟨30082079423887748,45154895220711496,39484433759991520,51093397369757008,35880961374157772,48357989065828976,44418451789661352,53431627294274272⟩,⟨25102230661367500,35422254914278308,36165952914561560,43494564953838152,32553430899396272,41491510974361128,39588938805833256,45948942137335496⟩,⟨20230795513115428,34354031780056836,36165942817044888,42735979224185840,31035183754751020,40566331184874408,39588928708316584,45290615905505440⟩,⟨17619855305053642,32504378034219556,34717282323959116,41050910815491664,28995635764791788,38660431297115952,38364527717619432,43781305990741008⟩,⟨16339230353927684,32504377683305576,31297796569264080,39341603908323304,27702933088907612,37960879439054688,35900640748085888,42369002656468112⟩,⟨15225141279074034,29496054918460780,31297785975581536,37844651590107320,26578869398614020,35547584682531696,35546565217570896,40909808842440072⟩,⟨15225140918520898,29496054557907644,29288705027964964,36801076645598360,25632725028099220,35043290174972648,33997528058674548,39952992643873384⟩,⟨10196573015565178,27960935093101996,27279612510833352,35570649853431320,21667769037555084,33643737907254440,31682013510854048,38466045549063360⟩,⟨10196572742741730,25959316558020880,27279612238009904,34636448189892612,21667768764731636,32294332691366280,31682013238030600,37701647300103648⟩,⟨10196572623758822,25959316439037972,27279612119026996,34636448070909704,21667768645748728,32294332572383372,31682013119047692,37701647181120736⟩,⟨9416077682367540,24007727761202968,27279601246893220,33725590842828544,21547178011669912,30978651880761500,31682002246913916,36956348282254112⟩,⟨9416074439537140,24007724518372568,24302344076641872,29680269236293176,20648574744446744,30462283888334172,29571341812661292,35674572042672640⟩,⟨9416074213965892,18033606688060728,14372102716658004,23700505075047456,16155574396911654,23080053887535784,22940475254374032,27770129304763624⟩,⟨6799875228,6107067594742144,7692741152255009,13799801947121926,9777074633514380,15950949844912750,17469808985894160,23643684197292536⟩]
private theorem credit : claim92 pk1_30_24_0_0 mn introIndices startCap (flat92 59343835241576160) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_24_0_0 lg 59343835241576160 ≤ 101272596447488765 := by decide +kernel
theorem cert : Cert pk1_30_24_0_0 vx1 101272596447488765 := approve _ lg mn tickets _ success 59343835241576160 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_24_0_0 101272596447488765 ≤ 105339559987934057 := by decide +kernel
end pk1_30_24_0_0_v
namespace pk1_30_26_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![1582442790397,1949849043,20284723665,0],
![0,3058487472,0,0],
![0,0,742872174,0],
![0,121359142198,0,867639492],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,658912987156,361565815,1943650298],
![11319351417995,0,144080352285,0],
![0,3005143941,30962751827,0],
![30506618134902,468870771904,0,0],
![22856032845580,128541063795,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732024615,111149118327,21550214751,395587231]
  | some i => match i.val with
    | 1 => ![339162325881,51041102788,8669967149,546762948]
    | 3 => ![738978229943,59395480719,13236652599,259662526]
    | 4 => ![598187407802,55423529064,11628541546,311080623]
    | 5 => vx18
    | 7 => vx18
    | 9 => ![1463062755894,104527015864,16894047096,516198140]
    | 10 => vx18
    | 12 => ![1487058822654,104732293976,17174570216,507427546]
    | 13 => ![1415604036874,104247266786,16578821666,534984929]
    | 15 => ![1580584564404,105908963961,20525432856,476441484]
    | 16 => ![2128523047140,116790573360,24311944466,348022850]
    | 17 => vx18
    | 18 => ![1503516604874,104922343648,17366966621,501974872]
    | 23 => ![1701400406874,107627852792,19433361321,441215106]
    | 24 => ![1537289548874,105312358879,17558891961,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt322,rt189,rt781,rt190,rt191,rt192,rt356,rt357,rt0,rt2,rt881,rt2,rt1,rt2,rt0,rt0,rt1,rt0,rt0,rt700,rt701,rt1,rt420,rt116,rt142] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt0,rt2,rt148,rt37,rt37,rt37,rt148,rt37,rt37,rt37,rt148,rt37,rt37,rt85,rt85,rt116,rt142],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt0,rt444,rt0,rt1,rt323,rt389,rt482,rt358,rt2,rt0,rt2,rt1,rt0,rt1,rt0,rt11,rt2,rt1,rt0,(86881482,3143145),(60388393,4587047),rt3,(163829159,1606122),rt1094,rt1095] [rt26,rt26,rt26,rt26,rt26,rt26,rt149,rt149,rt1,rt2,rt359,rt117,rt117,rt117,rt359,rt117,rt117,rt117,rt359,rt117,(75268106,3651267),rt861,(116177363,2316359),rt1094,rt1095],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt1,rt0,rt2,rt0,rt2,rt193,(178611738,1462806),rt360,rt0,rt4,(182043976,1434361),rt4,rt0,rt2,rt1,rt1,rt0,rt4,rt0,(83097691,3297561),(57704409,4805525),(262666043,949341),(162237005,1624315),rt806,rt807] [rt17,rt17,rt17,rt17,rt17,rt17,rt150,rt150,rt0,rt2,rt361,rt118,rt118,rt118,rt361,rt118,rt118,rt118,rt361,rt118,(71922789,3830372),rt902,(115048307,2338631),rt806,rt807],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt0,rt4,rt6,rt4,rt4,rt45,rt4,rt10,rt2,rt2,rt1,rt2,rt7,rt1,rt4,rt6,rt2,rt7,rt4,rt279,rt225,rt3,rt259,rt106,rt78] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt1,rt0,rt52,rt16,rt16,rt16,rt52,rt16,rt16,rt16,rt52,rt16,rt226,rt299,rt233,rt106,rt78],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt2,rt4,rt0,rt2,rt2,rt45,rt1,rt61,rt0,rt0,rt0,rt11,rt1,rt3,rt0,rt1,rt0,rt0,rt1,rt279,rt225,rt3,rt259,rt106,rt78] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt1025,rt1025,rt52,rt16,rt16,rt16,rt52,rt16,rt16,rt16,rt52,rt16,rt226,rt299,rt233,rt106,rt78],
quote90 11937 104526228055 5346641856 143169817 1855940 0 0 0 0 0 0 [rt3,rt0,rt0,rt0,(231425255,1100266),rt1026,rt2,(119138835,2259463),rt1,rt1,rt0,rt3,rt0,rt3,rt3,rt0,rt1,rt2,rt3,(94889590,2866160),(65763456,4198183),rt3,(167017678,1569688),rt1126,rt1127] [rt91,rt91,rt91,rt91,rt91,rt91,rt706,rt706,rt882,rt882,rt362,rt92,rt92,rt92,rt362,rt92,rt92,rt92,rt362,rt92,rt92,(118063826,2280116),(118438461,2272919),rt1126,rt1127],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt4,rt0,rt0,rt1,rt2,rt7,rt0,rt61,rt1,rt6,rt0,rt10,rt2,rt1,rt1,rt0,rt0,rt2,rt0,rt279,rt225,rt0,rt259,rt106,rt78] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt1,rt1,rt52,rt16,rt16,rt16,rt52,rt16,rt16,rt16,rt52,rt16,rt226,rt299,rt233,rt106,rt78],
quote90 11937 104731503790 5171022827 145547129 1820118 0 0 0 0 0 0 [rt3,rt0,rt0,rt0,rt0,rt4,rt0,(120870458,2226195),rt0,rt2,(209322738,1225158),rt2,rt3,rt1,rt1,rt0,rt0,rt3,rt0,(95549644,2847014),(66220908,4169692),rt3,(167289041,1566587),rt1128,rt1129] [rt93,rt93,rt93,rt93,rt93,rt93,rt707,rt707,rt0,rt0,rt363,rt94,rt94,rt94,rt363,rt94,rt94,rt94,rt363,rt94,rt94,(118243074,2276673),(118630895,2269222),rt1128,rt1129],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt0,rt4,rt4,rt6,rt4,rt2,rt4,rt708,rt4,rt0,rt7,rt6,rt1,rt7,rt1,rt6,rt6,rt1,rt1,(94147884,2890783),rt225,rt0,rt259,rt106,rt78] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt7,rt4,rt52,rt16,rt16,rt16,rt10,rt16,rt16,rt16,rt7,rt16,rt226,(117862404,2283986),rt233,rt106,rt78],
quote90 11937 105908161765 5067415560 173944274 1501488 0 0 0 0 0 0 [rt2,rt4,rt7,rt4,rt0,rt1,rt1,rt6,rt0,rt0,rt4,rt0,rt4,rt1,rt6,rt0,rt6,rt6,rt4,(103434028,2618316),(68003844,4058646),rt3,(168346689,1554501),rt810,rt811] [rt21,rt21,rt21,rt21,rt21,rt21,rt151,rt151,rt1,rt1,rt1027,rt95,rt95,rt95,rt2,rt95,rt95,rt95,rt1027,rt95,rt95,rt812,rt812,rt810,rt811],
quote90 11937 116789733939 2084315976 206033356 1243745 0 0 0 0 0 0 [rt3,rt0,rt1,rt0,rt0,rt0,rt1,rt711,rt2,rt4,rt0,rt2,rt6,rt1,rt4,rt3,rt0,rt1,rt2,(112343467,2403164),(78449524,3500260),rt3,(174543127,1496525),rt1130,rt1131] [rt27,rt27,rt27,rt27,rt27,rt27,rt280,rt280,rt2,rt0,rt364,rt119,rt119,rt119,rt364,rt119,rt119,rt119,rt364,rt119,(97779505,2782333),(122803696,2189054),(123775037,2170392),rt1130,rt1131],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt4,rt7,rt2,rt6,rt6,rt45,rt1,rt61,rt4,rt2,rt4,rt0,rt2,rt0,rt1,rt6,rt2,rt0,rt0,rt279,rt225,rt2,rt259,rt106,rt78] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt6,rt7,rt52,rt16,rt16,rt16,rt52,rt16,rt16,rt16,rt52,rt16,rt226,rt299,rt233,rt106,rt78],
quote90 11937 104921556735 5690248864 147177610 1796396 0 0 0 0 0 0 [rt0,rt2,rt0,rt3,rt2,rt2,(247167695,1011311),(122058092,2203378),rt3,rt3,rt0,rt3,rt2,rt3,rt1,rt1,rt2,rt1,rt0,(96002342,2833883),(66534652,4150151),rt1,(167475156,1564460),rt1132,rt1133] [rt96,rt96,rt96,rt96,rt96,rt96,rt712,rt712,(223956735,1142467),(223956735,1142467),rt365,rt97,rt97,rt97,rt365,rt97,rt97,rt97,rt365,rt97,rt97,(118366011,2274311),(118762876,2266686),rt1132,rt1133],
quote90 11937 107627056160 3139329724 164689428 1596292 0 0 0 0 0 0 [rt1,rt0,rt3,rt0,rt0,rt556,rt4,rt366,rt2,rt2,(220965992,1159367),rt4,rt1,rt1,rt0,rt1,rt1,rt2,rt0,(100864447,2692850),(70307029,3918629),rt1,(169712952,1538889),rt816,rt817] [rt12,rt12,rt12,rt12,rt12,rt12,rt152,rt152,rt0,rt4,rt367,rt120,rt120,rt120,rt367,rt120,rt120,rt120,rt367,rt120,(87630697,3116649),rt903,(120349780,2236198),rt816,rt817],
quote90 11937 105311564238 2163425147 148804093 1777810 0 0 0 0 0 0 [rt1,rt1,rt1,rt3,rt165,rt557,rt1096,rt368,rt0,rt2,rt1,rt2,rt0,rt2,rt1,rt1,rt0,rt1,rt1,(96453930,2820784),(67178486,4110051),rt3,(167857082,1560096),rt818,rt819] [rt13,rt13,rt13,rt13,rt13,rt13,rt153,rt153,rt1033,rt1033,rt369,rt121,rt121,rt121,rt369,rt121,rt121,rt121,rt369,rt121,(83731280,3271705),rt904,(119033713,2261483),rt818,rt819],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt3,rt1,rt0,rt2,rt2,rt2,rt0,rt370,rt0,rt2,(231877608,1097710),rt1,rt0,rt0,rt0,rt2,rt2,rt1,rt1,(105845279,2558199),(73840118,3725642),rt1,(171808800,1519186),rt820,rt821] [rt14,rt14,rt14,rt14,rt14,rt14,rt154,rt154,rt4,rt0,rt371,rt122,rt122,rt122,rt371,rt122,rt122,rt122,rt371,rt122,(92034340,2964032),(121039013,2222957),(121836024,2207645),rt820,rt821]]
private theorem success : checkAll pk1_30_26_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201166248533844,41672161959471168,37028157919274688,49256828944410608,31860829960937080,45581516099511336,43788512629575528,51266874082348376⟩,⟨23201165968785192,38273981765608944,32603520304888960,44212483914654448,29000047919055216,41477075610726432,37537538334558784,46550713839171728⟩,⟨22185858896281688,29528715742394608,29285041811775272,36613653851051880,26939548312996664,34629882092139076,32708027703046972,39068031034549216⟩,⟨15838121135249864,28768653464882620,29285029628860936,35855066036001892,25250257954691800,33833852904015264,32708015520132636,38409702717321488⟩,⟨13442132623119356,27123856524107332,28062570417217864,34301563442456236,23448469827516124,32168713950408024,31594642243580312,36935772200174816⟩,⟨12471080221152034,27123856110916256,25138482445207084,32866021645595380,22311385641098144,31595434284228232,29416893153770796,35628230763003672⟩,⟨11073695949003782,24396981446321184,25138469661442572,31427924212431256,21272193618930928,29446850146082012,29087771853962920,34238113929775164⟩,⟨11073695664926202,24396981162243604,23380372663310144,30549056082589916,20422318529026084,29026027470357696,27716619988239988,33381693206890428⟩,⟨6347797291449124,23364735273744344,21622261647950444,29492809477393028,16931157370863082,27841551662473872,25646337115870432,32055788129958244⟩,⟨6347796695818748,21447333215320140,21622261052320068,28605986591121236,16931156775232706,26612210864971860,25646336520240056,31333595870768676⟩,⟨6347796567403428,21447333086904820,21622260923904748,28605986462705916,16931156646817386,26612210736556540,25646336391824736,31333595742353356⟩,⟨5837618501665011,19577853495287292,21622247758511200,27741321563936984,16815289950834758,25413590874338148,25646323226431188,30629445704989596⟩,⟨5837618078021519,19577853071643800,18991475792060012,25209215342149232,16002128679104620,24981313607802000,23790557395265208,29509810734455876⟩,⟨5837617704752119,12736536306379124,13729932333175216,19179056425866872,11936324065401980,18363960324861316,17897084254589030,22565398748022032⟩,⟨7563276476,5576557661535764,5849129650308015,11425679748567302,7409206870502236,13046442372675252,13258328957533776,18895564459706792⟩]
private theorem credit : claim92 pk1_30_26_0_0 mn introIndices startCap (flat92 52462920717083808) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_26_0_0 lg 52462920717083808 ≤ 93204318884971953 := by decide +kernel
theorem cert : Cert pk1_30_26_0_0 vx1 93204318884971953 := approve _ lg mn tickets _ success 52462920717083808 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_26_0_0 93204318884971953 ≤ 97106416060237729 := by decide +kernel
end pk1_30_26_0_0_v
namespace pk1_30_26_10_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
![0,0,0,687691841],
![975554278227,0,20496859268,0],
vx0,
vx0,
vx25,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,665451068939,2032430445,124368312],
![11031341591428,0,174606924588,2021596125],
![0,500428275820,0,0],
![31297819838112,0,0,0],
![22909134300221,117821593561,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883134036,96251993362,18379831433,466973287]
  | some i => match i.val with
    | 1 => ![339162358797,51041097717,8669967116,546763224]
    | 3 => ![693581342800,59423138920,14009949316,259446018]
    | 4 => ![554279421711,53828834459,11911107641,328445965]
    | 5 => ![1073148418900,92916302429,16168998058,534984794]
    | 7 => ![1082221329199,92916302429,16168998046,534984794]
    | 9 => ![1095743538784,93341961280,16669089368,523186242]
    | 10 => vx26
    | 12 => ![1096516794199,93356523312,16680979783,522782538]
    | 13 => ![1152087192199,92916413551,16578821683,534984794]
    | 15 => ![1292716466199,97221811980,18893867658,454086286]
    | 16 => ![1638574411199,106037252694,22985812331,368005308]
    | 17 => ![1108724527199,93155995470,16360709688,528340588]
    | 18 => ![1170801166199,95050003504,17640319508,488423554]
    | 23 => ![1216805411199,96176609410,18333458456,468317920]
    | 24 => ![1060648871890,92916377214,15980669033,541511698]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt372,rt0,rt373,rt374,rt375,rt559,rt560,rt0,rt1,rt2,rt3,rt1,rt3,rt1,rt2,rt0,rt0,rt0,rt720,rt721,rt1,rt544,rt81,rt58] [rt31,rt31,rt31,rt31,rt31,rt31,rt243,rt243,rt722,rt722,rt155,rt38,rt38,rt38,rt155,rt38,rt38,rt38,rt155,rt38,rt38,rt234,rt234,rt81,rt58],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt4,rt1041,rt2,rt723,rt376,rt467,rt724,rt561,rt3,rt0,rt2,rt1,rt4,rt1,rt0,rt1,rt1,rt2,rt2,(82002656,3342250),(43333886,6444286),rt1,rt996,rt311,rt312] [rt32,rt32,rt32,rt32,rt32,rt32,rt244,rt244,rt725,rt725,rt377,rt123,rt123,rt123,rt377,rt123,rt123,rt123,rt377,rt123,(71061722,3877405),rt435,rt435,rt311,rt312],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt562,rt0,rt563,rt0,rt823,rt378,rt726,rt564,rt0,rt4,(168826286,1549021),rt0,rt1,rt0,rt0,rt1,rt0,rt0,rt0,(77064205,3566015),(40678294,6871975),(241040722,1045932),rt997,rt313,rt314] [rt33,rt33,rt33,rt33,rt33,rt33,rt245,rt245,rt727,rt727,rt379,rt124,rt124,rt124,rt379,rt124,rt124,rt124,rt379,rt124,(66706909,4139422),rt436,rt436,rt313,rt314],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt1,rt4,rt7,rt6,rt0,rt82,rt0,rt115,rt6,rt2,(189865614,1369539),rt0,rt7,rt1,rt8,rt0,rt7,rt4,rt6,rt380,rt728,(246000643,1017906),rt912,rt194,rt195] [rt5,rt5,rt5,rt5,rt5,rt5,rt74,rt74,rt0,rt0,rt156,rt18,rt18,rt18,rt156,rt18,rt18,rt18,rt156,rt18,rt729,rt302,rt302,rt194,rt195],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt2,rt82,rt4,rt115,rt2,rt2,rt0,rt1,rt1,rt3,rt1,rt1,rt2,rt0,rt1,rt380,(46015601,6059421),rt1,(152046138,1740764),rt468,rt469] [rt5,rt5,rt5,rt5,rt5,rt5,rt246,rt246,rt886,rt1,rt381,rt18,rt18,rt18,rt381,rt18,rt18,rt18,rt381,rt18,(75459371,3642188),rt842,rt842,rt468,rt469],
quote90 11937 93341173266 5754526058 133627255 1999731 0 0 0 0 0 0 [rt1,rt4,rt0,rt0,rt0,rt887,rt1,(103933085,2603840),rt0,rt1,rt0,rt1,rt2,rt1,rt3,rt1,(245618564,1020065),rt2,rt1,(87844724,3109232),(46273385,6025918),(246414338,1015568),(152199058,1739017),rt470,rt471] [rt70,rt70,rt70,rt70,rt70,rt70,rt730,rt730,rt1,rt1,rt382,rt98,rt98,rt98,rt382,rt98,rt98,rt98,rt382,rt98,rt98,rt843,rt843,rt470,rt471],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt4,rt4,rt2,rt0,rt1,rt4,rt1,rt115,rt0,rt4,rt0,rt6,rt2,rt0,rt0,rt2,rt1,rt2,rt2,rt380,rt728,rt0,rt912,rt194,rt195] [rt5,rt5,rt5,rt5,rt5,rt5,rt74,rt74,rt0,rt0,rt156,rt18,rt18,rt18,rt156,rt18,rt18,rt18,rt156,rt18,rt729,rt302,rt302,rt194,rt195],
quote90 11937 93355737041 5603345424 133721533 1998310 0 0 0 0 0 0 [rt0,rt6,rt2,rt2,rt2,(168494682,1552810),rt0,(104006483,2602069),rt4,rt0,(192504694,1347667),rt1,rt3,rt0,rt4,rt0,rt0,rt3,rt1,(87872702,3108262),(46288123,6024003),(246428492,1015488),(152207800,1738917),rt472,rt473] [rt71,rt71,rt71,rt71,rt71,rt71,rt731,rt731,rt1,rt0,rt383,rt99,rt99,rt99,rt383,rt99,rt99,rt99,rt383,rt99,rt99,rt844,rt844,rt472,rt473],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt0,rt8,rt6,rt4,rt7,rt2,rt10,rt732,rt6,rt2,rt7,rt8,rt0,rt4,rt0,rt6,rt4,rt0,rt4,(87632330,3116593),(47347496,5886323),rt0,(152836226,1731736),rt845,rt1134] [rt5,rt5,rt5,rt5,rt5,rt5,rt247,rt247,rt2,rt4,rt474,rt18,rt18,rt18,rt474,rt18,rt18,rt18,rt7,rt18,(77643500,3538518),rt846,rt846,rt845,rt1134],
quote90 11937 97221022015 5402186744 157648340 1676749 0 0 0 0 0 0 [rt7,rt4,rt6,rt6,rt1,(190847085,1361405),rt2,(117666285,2287754),rt0,rt0,rt0,rt0,rt4,rt2,rt6,rt2,rt6,rt4,rt8,(93079497,2927810),(50028397,5561900),rt1,(154426552,1713564),(133825878,1996738),(138213004,1930631)] [rt847,rt847,rt847,rt847,rt847,rt847,(69725761,3951401),(69725761,3951401),rt0,rt0,(110982392,2435637),rt24,rt24,rt24,(110982392,2435637),rt24,rt24,rt24,(110982392,2435637),rt24,(82039816,3340733),(109509624,2470774),(109509624,2470774),(133825878,1996738),(138213004,1930631)],
quote90 11937 106036462498 2725698462 194794948 1328686 0 0 0 0 0 0 [rt3,rt2,rt3,rt1,rt1,rt1,rt1,(142925202,1859626),rt1,rt2,(225003831,1136551),rt1,rt1,rt0,rt1,rt3,rt3,rt1,rt0,(102707602,2639387),(56621691,4901102),rt1,(158337732,1668872),rt1135,rt1136] [rt4,rt4,rt4,rt4,rt4,rt4,(84352245,3246363),(84352245,3246363),(245228868,1022267),(245228868,1022267),(125608875,2135160),rt597,rt597,rt597,(125608875,2135160),rt597,rt597,rt597,(125608875,2135160),rt597,(92851928,2935697),rt1137,rt1137,rt1135,rt1136],
quote90 11937 93155213694 6104213960 135210282 1975877 0 0 0 0 0 0 [rt2,rt6,rt0,rt6,rt4,rt2,rt4,rt1037,rt2,rt1,rt7,rt0,rt0,rt1,rt2,rt6,rt2,rt1,rt1,(87119125,3134379),(46520847,5993757),rt0,(152345853,1737339),rt735,rt736] [rt36,rt36,rt36,rt36,rt36,rt36,rt475,rt475,rt6,rt2,rt384,rt125,rt125,rt125,rt384,rt125,rt125,rt125,rt384,rt125,(76287906,3602862),rt1138,rt1138,rt735,rt736],
quote90 11937 95049213025 6018009028 142780619 1861805 0 0 0 0 0 0 [rt1,rt1,rt0,rt3,rt0,rt2,(222604933,1150106),(109928333,2460785),rt1,rt3,(197449744,1306685),rt1,rt0,rt1,rt3,rt3,rt2,rt0,rt1,(90129971,3030032),(47704253,5839957),rt1,(153047856,1729318),rt737,rt738] [rt100,rt100,rt100,rt100,rt100,rt100,rt739,rt739,rt1,rt1038,rt385,rt126,rt126,rt126,rt385,rt126,rt126,rt126,rt385,rt126,(78228533,3510750),rt1139,rt1139,rt737,rt738],
quote90 11937 96175826468 3770486125 148390884 1782532 0 0 0 0 0 0 [rt3,rt2,rt3,rt1,rt1,rt4,(231269170,1101148),rt1039,rt3,rt2,(201022625,1277074),rt0,rt1,rt0,rt2,rt3,rt1,rt0,rt1,(91760887,2973509),(48581258,5733803),(248630855,1003043),(153568101,1723373),rt740,rt741] [rt30,rt30,rt30,rt30,rt30,rt30,rt476,rt476,rt888,rt888,rt386,rt127,rt127,rt127,rt386,rt127,rt127,rt127,rt386,rt127,(79666703,3442487),rt1140,rt1140,rt740,rt741],
quote90 11937 92915582784 2971038020 129347411 2064221 0 0 0 0 0 0 [rt3,rt3,rt1,rt1,rt664,rt656,(201859304,1270140),(99683578,2727103),rt3,rt1,rt0,rt2,rt1,rt2,rt1,rt11,rt0,rt0,rt0,(86224912,3169940),(45604354,6115406),(245771789,1019199),(151802184,1743552),rt742,rt743] [rt44,rt44,rt44,rt44,rt44,rt44,rt744,rt744,rt745,rt745,rt387,rt128,rt128,rt128,rt387,rt128,rt128,rt128,rt387,rt128,(74784982,3674198),rt1141,rt1141,rt742,rt743],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt0,rt0,rt3,rt0,rt1,rt699,rt0,rt566,rt0,rt0,rt0,rt2,rt0,rt0,rt0,rt3,rt2,rt1,rt0,(91870000,2969727),(48639932,5726833),(248687207,1002725),(153602907,1722975),rt477,rt478] [rt19,rt19,rt19,rt19,rt19,rt19,rt248,rt248,rt746,rt746,rt388,rt129,rt129,rt129,rt388,rt129,rt129,rt129,rt388,rt129,(79762921,3437920),rt848,rt848,rt477,rt478]]
private theorem success : checkAll pk1_30_26_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541516823805302,34012512534742632,29368508494546144,41597179519682064,24201180536208544,37921866674782800,36128863204846992,43607224657619840⟩,⟨15541515521899294,30614331318723048,24943869858003064,36552833467768560,21340397472169320,33817425163840532,29877887887672896,38891063392285824⟩,⟨11210370786432198,23624107665484096,21625391654025080,28954003693301668,19330118193075524,26970231934388876,25048377545296784,31408380876799024⟩,⟨11210369070602186,22339175290243448,21625389938195068,28195426345336012,18926065081488844,26179411427791340,25048375829466772,30750063026655624⟩,⟨9013099416488450,20923571142290072,20678567285296588,26774601789799092,17382723544764236,24814608506177436,24067788405080912,29303917814571020⟩,⟨9013099188476102,20923570914277724,18345473483522612,25604395432284940,16431629665811458,24372444941359708,22232445463927656,28087685237085064⟩,⟨6688225864744746,18707046359544268,18345471693904704,24253518033368216,15522006760911076,22572543361509620,21933445829663208,26786914805046856⟩,⟨6688225103627058,18707045598426580,16888315204142018,23560208313022532,14785857591779526,22250417850228152,20778373519884048,26035125171781636⟩,⟨1788363605003500,17631671097227850,15431147095038798,22703013918167228,11539274151807824,21276037953347724,18973283845209064,24886433661949752⟩,⟨1788363414549372,15846509499199150,15431146904584670,21883648451867640,11539273961353696,20178937616241212,18973283654754936,24220163069609348⟩,⟨1788363168518744,15846509253168522,15431146658554042,21883648205837012,11539273715323068,20178937370210584,18973283408724308,24220162823578720⟩,⟨1788361537255552,14105975249520118,15431145027290850,21084765430624504,11539272084059876,19109263095961320,18973281777461116,23570547550476412⟩,⟨1788359867874580,14105973580139146,13157346109570662,19921632064392800,10816980744545252,18738647512029148,17395246464147150,22611786145519460⟩,⟨1788359445951936,9062892181818326,8609751190969586,13916474308437900,7205531971954340,12922370464344102,12302264329018082,16656845432697080⟩,⟨1626387174,4824751325411092,3816175661474195,8640925360498113,4790484005757443,9666991309801010,8606658040844465,13483165344888030⟩]
private theorem credit : claim92 pk1_30_26_10_0 mn introIndices startCap (flat92 44803272247765744) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_26_10_0 lg 44803272247765744 ≤ 81775156971302917 := by decide +kernel
theorem cert : Cert pk1_30_26_10_0 vx1 81775156971302917 := approve _ lg mn tickets _ success 44803272247765744 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_26_10_0 81775156971302917 ≤ 85476366558744913 := by decide +kernel
end pk1_30_26_10_0_v
namespace pk1_30_26_16_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![1582442790397,1949849043,21027595839,0],
![0,124417629670,0,0],
vx0,
![0,0,0,867639492],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,36182880366,361565815,0],
![7423301407277,534809994364,135181629289,2120013896],
![0,16229734863,31267297669,0],
![32558022747450,672107357203,0,0],
vx7] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732030478,111149057151,21550214577,395586613]
  | some i => match i.val with
    | 1 => ![339162344842,51041126939,8669967149,546762948]
    | 3 => ![738978235258,59395480719,13236652599,259662526]
    | 4 => ![598187407801,55423529064,11628541546,311080623]
    | 5 => vx5
    | 7 => vx5
    | 9 => ![1463062755894,104527015864,16894047096,516198140]
    | 10 => vx5
    | 12 => ![1487058822654,104732293976,17174570216,507427546]
    | 13 => ![1415604036873,104247140559,16578821666,534984929]
    | 15 => ![1580584564404,109585909155,20525432856,476441484]
    | 16 => ![2128523031867,118403373459,24311944466,348022850]
    | 17 => vx5
    | 18 => ![1503516604873,104922343648,17366966621,501974872]
    | 23 => ![1701400406873,107627852792,19433361321,441215106]
    | 24 => ![1537289548873,105312358879,17558891961,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt322,rt189,rt0,rt190,rt191,rt192,rt356,rt357,rt2,rt0,rt881,rt0,rt2,rt1,rt0,rt1,rt0,rt3,rt2,rt700,rt701,(186590850,1396678),(115248779,2334199),rt145,rt83] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt2,rt0,rt148,rt37,rt37,rt37,rt148,rt37,rt37,rt37,rt148,rt37,rt37,rt1001,rt1001,rt145,rt83],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt1,rt1,rt2,rt703,rt323,rt389,rt482,rt358,rt1,rt2,rt0,rt4,rt2,rt4,rt2,rt1,rt1,rt1,rt0,(86881482,3143145),(60388393,4587047),(193911072,1336012),(119770151,2247334),rt263,rt264] [rt26,rt26,rt26,rt26,rt26,rt26,rt149,rt149,rt0,rt1,rt359,rt117,rt117,rt117,rt359,rt117,rt117,rt117,rt359,rt117,(75268106,3651267),(110203034,2454231),(111493967,2423431),rt263,rt264],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt277,rt1142,rt2,rt2,rt278,rt193,rt0,rt360,rt4,rt1,(182043976,1434361),rt0,rt1,rt2,rt4,rt1,rt0,rt2,rt1,(83097691,3297561),(57704409,4805525),(191333332,1357375),(118177996,2277923),rt499,rt500] [rt17,rt17,rt17,rt17,rt17,rt17,rt150,rt150,(194233992,1333335),rt2,rt361,rt118,rt118,rt118,rt361,rt118,rt118,rt118,rt361,rt118,(71922789,3830372),(109175487,2478746),(110011831,2458792),rt499,rt500],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt4,rt6,rt2,rt7,rt6,rt45,rt1,rt61,rt10,rt1,rt1,rt0,rt6,rt1,rt2,rt6,rt6,rt7,rt6,rt279,rt225,rt1143,rt913,rt49,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt0,rt0,rt52,rt16,rt16,rt16,rt52,rt16,rt16,rt16,rt52,rt16,rt226,rt554,rt914,rt49,rt51],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt1,rt2,rt0,rt0,rt0,rt45,rt2,rt61,rt2,rt0,rt1,rt1,rt2,rt3,rt0,rt2,rt0,rt0,rt1,rt279,rt225,rt1143,rt913,rt49,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt1025,rt1,rt52,rt16,rt16,rt16,rt52,rt16,rt16,rt16,rt52,rt16,rt226,rt554,rt914,rt49,rt51],
quote90 11937 104526228055 5346641856 143169817 1855940 0 0 0 0 0 0 [rt11,rt2,rt3,rt0,rt0,rt1026,rt1,(119138835,2259463),rt4,rt3,rt1,rt3,rt2,rt3,rt1,rt0,rt3,rt2,rt3,(94889590,2866160),(65763456,4198183),(199073369,1293229),(122958670,2186076),(129293596,2065032),(135575764,1970370)] [rt91,rt91,rt91,rt91,rt91,rt91,rt706,rt706,rt882,rt882,rt362,rt92,rt92,rt92,rt362,rt92,rt92,rt92,rt362,rt92,rt92,(112377760,2402346),(114462157,2352616),(129293596,2065032),(135575764,1970370)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt7,rt0,rt2,rt2,rt0,rt2,rt2,rt61,rt1,rt4,rt0,rt7,rt1,rt2,rt0,rt0,rt0,rt0,rt4,rt279,rt225,rt1143,rt913,rt49,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt0,rt2,rt52,rt16,rt16,rt16,rt52,rt16,rt16,rt16,rt52,rt16,rt226,rt554,rt914,rt49,rt51],
quote90 11937 104731503790 5171022827 145547129 1820118 0 0 0 0 0 0 [rt0,rt3,rt0,rt1,rt0,rt4,rt0,(120870458,2226195),rt2,rt2,(209322738,1225158),rt1,rt1,rt4,rt1,rt4,rt4,rt1,rt2,(95549644,2847014),(66220908,4169692),(199512713,1289588),(123230033,2180863),(129365032,2063955),(135624636,1969634)] [rt93,rt93,rt93,rt93,rt93,rt93,rt707,rt707,rt0,rt0,rt363,rt94,rt94,rt94,rt363,rt94,rt94,rt94,rt363,rt94,rt94,(112557008,2398069),(114714769,2346589),(129365032,2063955),(135624636,1969634)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt2,rt7,rt4,rt6,rt6,rt114,rt6,rt6,rt4,rt1,rt2,rt4,rt1,rt6,rt2,rt7,rt2,rt1,rt2,(94147884,2890783),rt225,rt2,rt913,rt49,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt6,rt4,rt8,rt16,rt16,rt16,rt6,rt16,rt16,rt16,rt4,rt16,rt226,(112176338,2407151),rt914,rt49,rt51],
quote90 11937 109585076167 4925720477 173944274 1501488 0 0 0 0 0 0 [rt4,rt2,rt7,rt6,rt4,rt0,rt1,rt6,rt0,rt2,rt0,rt2,rt7,rt2,rt7,rt2,rt7,rt4,rt7,(103434028,2618316),(68003844,4058646),(201225073,1275396),(124287680,2160543),rt501,rt502] [rt21,rt21,rt21,rt21,rt21,rt21,rt151,rt151,rt2,rt4,rt4,rt95,rt95,rt95,rt4,rt95,rt95,rt95,rt2,rt95,rt95,(114698134,2346986),(115699332,2325543),rt501,rt502],
quote90 11937 118402517589 1988120953 206033356 1243745 0 0 0 0 0 0 [rt3,rt0,rt1,rt0,rt2,rt2,rt1,rt711,rt0,rt0,rt1,rt0,rt4,rt2,rt0,rt3,rt2,rt0,rt1,(112343467,2403164),(78449524,3500260),(211257271,1214227),(130484118,2047092),rt1144,rt1145] [rt27,rt27,rt27,rt27,rt27,rt27,rt280,rt280,rt1,rt2,rt364,rt119,rt119,rt119,rt364,rt119,rt119,rt119,rt364,rt119,(97779505,2782333),(117117630,2298295),(121467593,2214723),rt1144,rt1145],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt4,rt7,rt1,rt4,rt4,rt45,rt2,rt61,rt2,rt0,rt6,rt0,rt2,rt4,rt1,rt2,rt0,rt2,rt1,rt279,rt225,rt1143,rt913,rt49,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt6,rt4,rt52,rt16,rt16,rt16,rt52,rt16,rt16,rt16,rt52,rt16,rt226,rt554,rt914,rt49,rt51],
quote90 11937 104921556735 5690248864 147177610 1796396 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt2,rt0,(247167695,1011311),(122058092,2203378),rt3,rt3,rt4,rt1,rt0,rt1,rt3,rt11,rt1,rt0,rt0,(96002342,2833883),(66534652,4150151),(199814038,1287090),(123416147,2177287),(129414026,2063217),(135658155,1969128)] [rt96,rt96,rt96,rt96,rt96,rt96,rt712,rt712,rt1,rt1,rt365,rt97,rt97,rt97,rt365,rt97,rt97,rt97,rt365,rt97,rt97,(112679945,2395136),(114888023,2342456),(129414026,2063217),(135658155,1969128)],
quote90 11937 107627056160 3139329724 164689428 1596292 0 0 0 0 0 0 [rt1,rt2,rt3,rt2,rt3,rt0,rt2,rt366,rt0,rt0,(220965992,1159367),rt0,rt2,rt4,rt0,rt0,rt2,rt0,rt0,(100864447,2692850),(70307029,3918629),(203437089,1258416),(125653943,2134294),rt503,rt504] [rt12,rt12,rt12,rt12,rt12,rt12,rt152,rt152,rt6,rt2,rt367,rt120,rt120,rt120,rt367,rt120,rt120,rt120,rt367,rt120,(87630697,3116649),(114000325,2363634),(116971186,2301108),rt503,rt504],
quote90 11937 105311564238 2163425147 148804093 1777810 0 0 0 0 0 0 [rt1,rt3,rt11,(266043754,937465),rt165,rt557,rt1,rt368,rt11,rt4,rt0,rt4,rt2,rt0,rt1,rt1,rt4,rt0,rt0,(96453930,2820784),(67178486,4110051),(200432386,1281966),(123798073,2169949),rt505,rt506] [rt13,rt13,rt13,rt13,rt13,rt13,rt153,rt153,rt1033,rt1,rt369,rt121,rt121,rt121,rt369,rt121,rt121,rt121,rt369,rt121,(83731280,3271705),(112802581,2392210),(115243557,2334300),rt505,rt506],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt3,rt0,rt0,rt2,rt2,rt0,rt0,rt370,rt4,rt0,rt1,rt0,rt0,rt2,rt1,rt0,rt3,rt0,rt2,(105845279,2558199),(73840118,3725642),(206830324,1239242),(127749792,2094029),rt507,rt508] [rt14,rt14,rt14,rt14,rt14,rt14,rt154,rt154,rt0,rt1,rt371,rt122,rt122,rt122,rt371,rt122,rt122,rt122,rt371,rt122,(92034340,2964032),rt6,(118922210,2263625),rt507,rt508]]
private theorem success : checkAll pk1_30_26_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201110512118088,41672106223055408,37028102182858928,49256773207994848,31860774224521324,45581460363095584,43788456893159776,51266818345932624⟩,⟨23201110202010156,38273925998833912,32603464538113924,44212428147879416,28999992152280180,41477019843951392,37537482567783752,46550658072396688⟩,⟨15838077551390870,30261567625540908,29284986045001936,36613598084278528,26939492546223344,34629826325365744,32707971936273644,39067975267775888⟩,⟨15838074880697158,28768607210329908,29284983374308224,35855019781449176,25250211700139096,33833806649462556,32707969265579932,38409656462768784⟩,⟨13442096482890680,27123820383878656,28062534276989176,34301527302227544,23448433687287448,32168677810179348,31594606103351636,36935736059946144⟩,⟨12471044080923280,27123819970687580,25138446304978404,32865985505366692,22311349500869468,31595398143999556,29416857013542120,35628194622774996⟩,⟨11073669789045688,24396955286363084,25138443501484472,31427898052473148,21272167458972832,29446823986123916,29087745694004824,34238087769817072⟩,⟨11073669504968112,24396955002285508,23380346503352048,30549029922631812,20422292369067992,29026001310399604,27716593828281896,33381667046932344⟩,⟨6347782462011962,23364720444307176,21622246818513276,29492794647955848,16931142541425920,27841536833036704,25646322286433264,32055773300521076⟩,⟨6347781866381586,21447318385882972,21622246222882900,28605971761684056,16931141945795544,26612196035534692,25646321690802888,31333581041331508⟩,⟨6347781748687910,21447318268189296,21622246105189224,28605971643990380,16931141828101868,26612195917841016,25646321573109212,31333580923637832⟩,⟨5837613920976249,19577848914598528,21622243177822436,27741316983248212,16815285370145994,25413586293649384,25646318645742424,30629441124300832⟩,⟨5837613497336025,19577848490958304,18991471211374512,25209210761463736,16002124098419124,24981309027116504,23790552814579712,29509806153770380⟩,⟨1391312239114472,13952317123925208,13729927752491664,19179051845183328,11936319484718432,18363955744177768,17897079673905482,22565394167338484⟩,⟨2982593348,5576553080852636,5849125069624887,11425675167884174,7409202289819108,13046437791992124,13258324376850648,18895559879023664⟩]
private theorem credit : claim92 pk1_30_26_16_0 mn introIndices startCap (flat92 52462870708336600) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_26_16_0 lg 52462870708336600 ≤ 92588817779598870 := by decide +kernel
theorem cert : Cert pk1_30_26_16_0 vx1 92588817779598870 := approve _ lg mn tickets _ success 52462870708336600 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_26_16_0 92588817779598870 ≤ 96490914954864646 := by decide +kernel
end pk1_30_26_16_0_v
namespace pk1_30_26_24_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
vx27,
vx28,
vx0,
vx29,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,569670455532,5333411803,2395364398],
![7026418536881,0,115732283306,0],
![0,8935250032,48591595529,0],
![33804119729130,585169966417,0,0],
![23136688578751,131256091643,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732055390,111149066157,21550214577,395586706]
  | some i => match i.val with
    | 1 => ![339162325804,51041102788,8669967115,546763224]
    | 3 => ![738978235258,59395480719,13236652567,259662526]
    | 4 => vx30
    | 5 => ![1415603853714,104247144755,16169001969,534985951]
    | 7 => vx36
    | 9 => ![1443199389864,105656830049,19104550518,524061112]
    | 10 => vx36
    | 12 => ![1461010009884,105902685843,19378493213,517010710]
    | 13 => ![1415604036873,104247141829,16578821642,534985951]
    | 15 => ![1580584564404,107413072041,20525432822,476441484]
    | 16 => ![2128523034918,116790585789,24311944454,348022850]
    | 17 => vx36
    | 18 => ![1484313766134,105339844673,18546433545,508336948]
    | 23 => ![1701400406873,108334045065,19433360961,441215846]
    | 24 => ![1537289548873,105312358520,17558891787,494669986]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt322,rt189,rt0,rt190,rt191,rt192,rt356,rt357,rt2,rt3,rt884,rt1,rt0,rt3,(243893898,1029810),rt1,(194152371,1334012),rt1,rt0,rt720,rt721,(163776082,1606729),(101157122,2684361),rt145,rt83] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt758,rt758,rt155,rt38,rt38,rt38,rt155,rt38,rt38,rt38,rt155,rt38,rt38,rt680,rt680,rt145,rt83],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt0,rt444,rt2,rt1,rt323,rt389,rt482,rt358,rt2,rt0,rt0,rt0,rt1,rt0,rt2,rt0,rt4,rt2,rt6,(80183134,3417974),(44199318,6314418),(171096304,1525090),(105678494,2562178),rt263,rt264] [rt26,rt26,rt26,rt26,rt26,rt26,rt149,rt149,(148775632,1778136),rt4,rt390,rt130,rt130,rt130,rt390,rt130,rt130,rt130,rt390,rt130,(72480912,3799885),rt1008,rt1008,rt263,rt264],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt277,rt1142,rt2,rt0,rt278,rt193,rt2,rt360,rt2,rt2,(167369760,1565664),rt2,rt0,rt2,rt2,rt0,rt4,rt2,rt0,(76399343,3597573),(41515334,6732604),(168518564,1552537),(104086340,2600164),rt499,rt500] [rt17,rt17,rt17,rt17,rt17,rt17,rt150,rt150,rt759,rt759,rt391,rt131,rt131,rt131,rt391,rt131,rt131,rt131,rt391,rt131,(68079543,4053932),(96893916,2808021),(96893916,2808021),rt499,rt500],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt1,rt7,rt7,rt7,rt10,rt2,rt1,rt61,rt4,rt1,rt2,rt1,rt2,rt0,rt6,rt6,rt7,rt8,rt4,rt286,rt227,rt1146,rt915,rt49,rt83] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt2,rt2,rt40,rt22,rt22,rt22,rt40,rt22,rt22,rt22,rt40,rt22,rt228,rt353,rt353,rt49,rt83],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt1,rt2,rt2,rt0,rt1,rt45,rt1,rt61,rt2,rt0,rt0,rt1,rt0,rt3,rt4,rt2,rt0,rt2,rt1,rt286,rt227,rt1146,rt915,rt49,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt304,rt304,rt40,rt22,rt22,rt22,rt40,rt22,rt22,rt22,rt40,rt22,rt228,rt353,rt353,rt49,rt51],
quote90 11937 105656025849 5305441640 161902900 1628133 0 0 0 0 0 0 [rt3,rt2,rt1,rt2,rt2,rt761,rt0,(132783920,2012438),rt0,rt3,rt2,rt1,rt0,rt3,rt11,rt0,rt1,rt4,rt3,(93392427,2916965),(49195714,5660813),(175894923,1485322),(108642385,2491465),(129234463,2065923),(135535309,1970980)] [rt59,rt59,rt59,rt59,rt59,rt59,rt762,rt762,rt763,rt763,rt392,rt101,rt101,rt101,rt392,rt101,rt101,rt101,rt392,rt101,rt101,(101135136,2684998),(101135136,2684998),(129234463,2065923),(135535309,1970980)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt8,rt0,rt4,rt1,rt2,rt2,rt1,rt61,rt0,rt2,rt2,rt2,rt1,rt4,rt0,rt4,rt2,rt0,rt1,rt286,rt227,rt1146,rt915,rt49,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt2,rt2,rt40,rt22,rt22,rt22,rt40,rt22,rt22,rt22,rt40,rt22,rt228,rt353,rt353,rt49,rt51],
quote90 11937 105901889566 5126543697 164224448 1601605 0 0 0 0 0 0 [rt2,rt2,rt0,rt0,rt0,rt0,rt0,(134474924,1986958),rt2,rt0,(206008953,1243883),rt4,rt1,rt0,rt2,rt0,rt0,rt1,rt1,(94036998,2894626),(49535250,5620480),(176221019,1482619),(108843800,2486659),(129287485,2065124),(135571583,1970433)] [rt60,rt60,rt60,rt60,rt60,rt60,rt765,rt765,rt891,rt2,rt393,rt102,rt102,rt102,rt393,rt102,rt102,rt102,rt393,rt102,rt102,(101322633,2679560),(101322633,2679560),(129287485,2065124),(135571583,1970433)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt3,rt4,rt4,rt4,rt7,rt114,rt8,rt708,rt4,rt0,rt2,rt4,rt0,rt8,rt2,rt4,rt4,rt1,rt0,(87449536,3122928),rt227,rt1146,rt915,rt49,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt6,rt6,rt40,rt132,rt132,rt132,rt40,rt132,rt132,rt132,rt40,rt132,rt228,rt353,rt353,rt49,rt51],
quote90 11937 107412220866 5009454521 173944274 1501488 0 0 0 0 0 0 [rt6,rt4,rt6,rt4,rt2,rt0,rt0,rt6,rt1,rt0,rt0,rt0,rt8,rt1,rt7,rt0,rt4,rt4,rt6,(96735680,2812611),(51814769,5367636),(178410305,1464475),(110196024,2454398),rt501,rt502] [rt21,rt21,rt21,rt21,rt21,rt21,rt151,rt151,rt2,(174409365,1497633),rt394,rt133,rt133,rt133,rt394,rt133,rt133,rt133,rt394,rt133,(84969224,3221184),(102581417,2643047),(102581417,2643047),rt501,rt502],
quote90 11937 116789733939 2084315976 206033356 1243745 0 0 0 0 0 0 [rt3,rt2,rt3,rt2,rt3,rt2,rt0,rt711,rt1,rt1,(231439114,1100187),rt0,rt0,rt0,rt2,rt11,rt0,rt2,rt2,(105645119,2562974),(62260449,4443291),(188442503,1381333),(116392462,2312227),rt1144,rt1145] [rt27,rt27,rt27,rt27,rt27,rt27,rt280,rt280,rt1,rt2,rt395,rt134,rt134,rt134,rt395,rt134,rt134,rt134,rt395,rt134,(102098729,2657048),(105633522,2563251),(108349678,2498448),rt1144,rt1145],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt2,rt4,rt0,rt2,rt4,rt2,rt0,rt61,rt4,rt0,rt7,rt0,rt4,rt0,rt0,rt4,rt1,rt2,rt2,rt286,rt227,rt2,rt915,rt49,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt2,rt4,rt40,rt22,rt22,rt22,rt40,rt22,rt22,rt22,rt40,rt22,rt228,rt353,rt353,rt49,rt51],
quote90 11937 105339062915 5676387729 157173095 1682180 0 0 0 0 0 0 [rt2,rt2,rt2,rt3,rt1,(187337651,1390489),rt1,(129338753,2064351),rt1,rt3,rt0,rt3,rt0,rt3,rt1,rt1,rt2,rt1,rt0,(92079211,2962477),(49979501,5567708),(176647685,1479083),(109107333,2480372),(129356860,2064078),(135619045,1969718)] [rt287,rt287,rt287,rt287,rt287,rt287,rt1065,rt1065,rt1066,rt1066,rt770,rt249,rt249,rt249,rt770,rt249,rt249,rt249,rt770,rt249,(81959633,3344005),(101567955,2672444),(101567955,2672444),(129356860,2064078),(135619045,1969718)],
quote90 11937 108333208192 3100408805 164689428 1596292 0 0 0 0 0 0 [rt3,rt2,rt3,rt0,rt1,rt556,rt2,rt366,rt4,rt2,(206291776,1242285),rt1,rt0,rt0,rt0,rt3,rt4,rt0,rt4,(94166099,2890151),(54117954,5133964),(180622321,1446143),(111562287,2421801),rt503,rt504] [rt12,rt12,rt12,rt12,rt12,rt12,rt152,rt152,(182161924,1433383),rt2,rt396,rt135,rt135,rt135,rt396,rt135,rt135,rt135,rt396,rt135,(88746136,3077992),(102910269,2633508),(103853271,2606155),rt503,rt504],
quote90 11937 105311564238 2163425147 148804093 1777810 0 0 0 0 0 0 [rt11,rt3,rt3,rt0,rt165,rt0,rt1096,rt368,rt3,rt2,(196629562,1313482),rt4,rt1,rt0,rt0,rt1,rt1,rt0,rt0,(89755582,3043007),(50989411,5456870),(177617618,1471045),(109706417,2466079),rt505,rt506] [rt13,rt13,rt13,rt13,rt13,rt13,rt153,rt153,rt772,rt772,rt397,rt136,rt136,rt136,rt397,rt136,rt136,rt136,rt397,rt136,(83615748,3276419),(101732742,2667664),(102125642,2656267),rt505,rt506],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt1,rt0,rt1,rt0,rt0,rt0,rt0,rt370,rt1,rt2,(217203392,1180628),rt0,rt0,rt1,rt0,rt0,rt0,rt2,rt0,(99146931,2742669),(57651043,4810236),(184015556,1418021),(113658136,2371798),rt507,rt508] [rt14,rt14,rt14,rt14,rt14,rt14,rt154,rt154,(194054360,1334824),rt0,rt398,rt137,rt137,rt137,rt398,rt137,rt137,rt137,rt398,rt137,(94539925,2877196),(103915418,2604352),(105804295,2559176),rt507,rt508]]
private theorem success : checkAll pk1_30_26_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201121976934624,41672117687871952,37028113647675472,49256784672811392,31860785689337860,45581471827912112,43788468357976304,51266829810749152⟩,⟨23201121677557188,38273937474380944,32603476013660956,44212439623426448,29000003627827212,41477031319498424,37537494043330784,46550669547943720⟩,⟨15838089026937916,30261579101087944,29284997520548984,36613609559825584,26939504021770376,34629837800912784,32707983411820684,39067986743322928⟩,⟨15838085417700548,28768617747333292,29284993911311616,35855030318452564,25250222237142480,33833817186465940,32707979802583316,38409666999772176⟩,⟨13442104820317522,27123828721305492,28062542614416024,34301535639654388,23448442024714284,32168686147606180,31594614440778472,36935744397372976⟩,⟨12471052321765526,27123828211529748,25138454545820576,32865993746208864,22311357741711636,31595406384841724,29416865254384284,35628202863617168⟩,⟨11073675708963358,24396961206280756,25138449421402144,31427903972390820,21272173378890492,29446829906041584,29087751613922488,34238093689734736⟩,⟨11073675532880486,24396961030197884,23380352531264424,30549035950544192,20422298396980360,29026007338311976,27716599856194264,33381673074844720⟩,⟨6347785879468454,23364723861763660,21622250235969760,29492798065412336,16931145958882408,27841540250493188,25646325703889740,32055776717977560⟩,⟨6347785283839914,21447321803341296,21622249640341220,28605975179142384,16931145363253868,26612199452993012,25646325108261200,31333584458789828⟩,⟨6347785165253126,21447321684754508,21622249521754432,28605975060555596,16931145244667080,26612199334406224,25646324989674412,31333584340203040⟩,⟨5837615214363945,19577850207986224,21622244471210132,27741318276635912,16815286663533690,25413587587037080,25646319939130112,30629442417688528⟩,⟨5837614203955729,19577849197578008,18991471917994220,25209211468083324,16002124805038828,24981309733736208,23790553521199412,29509806860390084⟩,⟨5837613873780313,13952317873636948,11506778059726558,19179052594895028,11936320234430172,18363956493889508,17897080423617218,22565394917050212⟩,⟨3737213972,5576553835473260,5849125824245511,11425675922504798,7409203044439732,13046438546612748,13258325131471272,18895560633644288⟩]
private theorem credit : claim92 pk1_30_26_24_0 mn introIndices startCap (flat92 52462877934220424) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_26_24_0 lg 52462877934220424 ≤ 90718641711518161 := by decide +kernel
theorem cert : Cert pk1_30_26_24_0 vx1 90718641711518161 := approve _ lg mn tickets _ success 52462877934220424 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_26_24_0 90718641711518161 ≤ 94620738886783937 := by decide +kernel
end pk1_30_26_24_0_v
namespace pk1_30_26_26_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
vx0,
![975554278226,0,20031260683,0],
![0,0,465598586,687691841],
vx0,
vx25,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,564460445847,4068084298,2475459321],
![7026418536880,0,114610666475,0],
![0,7922562794,4501063023,0],
![33804119729130,711317929678,46477476843,0],
vx7] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883109113,96252023395,18379831432,466973503]
  | some i => match i.val with
    | 1 => ![339162323400,51041097717,8669967115,546763224]
    | 3 => ![693581342801,59423138920,14009949315,259446018]
    | 4 => ![554279421712,53828834459,11911107640,328445965]
    | 5 => ![1073148418901,92916302429,16168998046,534985273]
    | 7 => ![1082221329200,92916302429,16168998046,534984794]
    | 9 => ![1095743515701,93341961280,16669089367,524188338]
    | 10 => ![1073148418901,92916302429,16168998046,534985273]
    | 12 => ![1096516794200,93356523312,16680979782,523818998]
    | 13 => ![1152087192200,92916302429,16578821682,534984794]
    | 15 => ![1325810515421,96675878574,18616333403,460707708]
    | 16 => ![1730573081200,104625087257,22365167880,379929172]
    | 17 => ![1108724527200,93155995470,16360709858,528340588]
    | 18 => ![1170801166200,95050003504,17640319588,488424958]
    | 23 => ![1216805411200,96176609410,18333458455,468319403]
    | 24 => ![1060648871891,92916377214,15980669032,541511698]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,rt372,rt4,rt373,rt374,rt375,rt559,rt560,rt2,rt1,rt884,rt1,rt0,rt3,rt1,rt0,(194152371,1334012),rt0,rt1,rt720,rt721,(163776082,1606729),(101157122,2684361),rt145,rt83] [rt31,rt31,rt31,rt31,rt31,rt31,rt243,rt243,rt722,rt722,rt155,rt38,rt38,rt38,rt155,rt38,rt38,rt38,rt155,rt38,rt38,rt680,rt680,rt145,rt83],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,rt1041,rt1,rt723,rt376,rt467,rt724,rt561,rt0,rt1,rt0,rt0,rt0,rt2,rt1,rt1,rt0,rt0,rt0,(82002656,3342250),(43333886,6444286),(170265130,1532580),(105165116,2574426),rt641,rt642] [rt32,rt32,rt32,rt32,rt32,rt32,rt244,rt244,rt725,rt725,rt377,rt123,rt123,rt123,rt377,rt123,rt123,rt123,rt377,rt123,(71061722,3877405),(97898148,2778892),(97898148,2778892),rt641,rt642],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt1,rt0,rt563,rt0,rt823,rt378,rt726,rt564,rt1,rt2,(168826286,1549021),rt2,rt0,rt0,rt1,rt3,rt2,rt2,rt1,(77064205,3566015),(40678294,6871975),(167714656,1561723),(103589803,2613797),rt645,rt646] [rt33,rt33,rt33,rt33,rt33,rt33,rt245,rt245,rt727,rt727,rt379,rt124,rt124,rt124,rt379,rt124,rt124,rt124,rt379,rt124,(66706909,4139422),(96431690,2821429),(96431690,2821429),rt645,rt646],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt0,rt4,rt6,rt7,rt6,rt82,rt0,rt115,rt2,rt1,rt0,rt0,rt7,rt2,rt8,rt4,rt4,rt4,rt2,rt380,rt728,(172674577,1512010),(106653323,2538920),rt1147,rt1148] [rt5,rt5,rt5,rt5,rt5,rt5,rt74,rt74,rt0,rt2,rt156,rt18,rt18,rt18,rt156,rt18,rt18,rt18,rt156,rt18,rt729,rt1149,rt1149,rt1147,rt1148],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt2,rt1,rt0,rt4,rt0,rt82,rt2,rt115,rt0,rt1,rt2,rt3,rt2,rt3,rt4,rt4,rt0,rt1,rt0,rt380,(46015601,6059421),(172840691,1510634),(106755924,2536472),(128737853,2075046),(135195562,1976099)] [rt5,rt5,rt5,rt5,rt5,rt5,rt246,rt246,rt886,rt886,rt381,rt18,rt18,rt18,rt381,rt18,rt18,rt18,rt381,rt18,(75459371,3642188),(99369067,2736226),(99379030,2735937),(128737853,2075046),(135195562,1976099)],
quote90 11937 93341173266 5754526058 133627255 1999731 0 0 0 0 0 0 [rt3,rt0,rt0,rt1,rt0,rt887,rt2,(103933085,2603840),rt1,rt1,rt4,rt3,rt0,rt3,rt0,rt2,rt1,rt2,rt3,(87844724,3109232),(46273385,6025918),rt0,(106908843,2532824),(128778109,2074273),(135223102,1975684)] [rt70,rt70,rt70,rt70,rt70,rt70,rt730,rt730,rt2,rt0,rt382,rt98,rt98,rt98,rt382,rt98,rt98,rt98,rt382,rt98,rt98,(99521383,2731808),(99521383,2731808),(128778109,2074273),(135223102,1975684)],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt4,rt0,rt1,rt1,rt1,rt4,rt2,rt115,rt0,rt7,rt0,rt4,rt0,rt0,rt4,rt0,rt0,rt2,rt2,rt380,rt728,rt0,(106653323,2538920),rt1147,rt1148] [rt5,rt5,rt5,rt5,rt5,rt5,rt74,rt74,rt2,rt1,rt156,rt18,rt18,rt18,rt156,rt18,rt18,rt18,rt156,rt18,rt729,rt1149,rt1149,rt1147,rt1148],
quote90 11937 93355737041 5603345424 133721533 1998310 0 0 0 0 0 0 [rt4,rt0,rt2,rt0,rt1,(168494682,1552810),rt1,(104006483,2602069),rt1,rt0,rt0,rt2,rt1,rt2,rt0,rt0,rt0,rt3,rt1,(87872702,3108262),(46288123,6024003),(173102426,1508465),(106917586,2532615),(128780411,2074228),(135224677,1975660)] [rt71,rt71,rt71,rt71,rt71,rt71,rt731,rt731,rt2,rt0,rt383,rt99,rt99,rt99,rt383,rt99,rt99,rt99,rt383,rt99,rt99,(99529521,2731572),(99529521,2731572),(128780411,2074228),(135224677,1975660)],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt0,rt0,rt4,rt4,rt6,rt114,rt4,rt732,rt4,rt0,rt6,rt6,rt0,rt4,rt2,rt4,rt7,rt2,rt1,(87632330,3116593),(47347496,5886323),rt2,(107546012,2517622),(128945843,2071050),(135337855,1973955)] [rt5,rt5,rt5,rt5,rt5,rt5,rt247,rt247,rt10,rt7,rt474,rt18,rt18,rt18,rt474,rt18,rt18,rt18,rt474,rt18,(77643500,3538518),(99590684,2729797),(100114523,2714603),(128945843,2071050),(135337855,1973955)],
quote90 11937 96675090540 5423224984 157765465 1675411 0 0 0 0 0 0 [rt4,rt2,rt6,rt6,rt0,rt0,rt0,(115953110,2320668),rt0,rt4,rt0,rt0,rt2,rt2,rt6,rt0,rt6,rt4,rt8,(92426475,2950442),(50659289,5492561),(177300564,1473672),(109510587,2470751),(129463016,2062479),(135691670,1968623)] [rt35,rt35,rt35,rt35,rt35,rt35,rt828,rt828,rt0,rt2,(112381955,2402246),rt598,rt598,rt598,(112381955,2402246),rt598,rt598,rt598,(112381955,2402246),rt598,(83074394,3298512),(100932860,2690866),(101943344,2661555),(129463016,2062479),(135691670,1968623)],
quote90 11937 104624222730 2809931978 189535248 1372276 0 0 0 0 0 0 [rt1,rt0,rt3,rt1,rt3,rt0,rt3,(139094063,1917355),rt3,rt1,(221804632,1154628),rt0,rt1,rt1,rt1,rt3,rt0,rt0,rt2,(101247262,2681746),(58375516,4746283),(184711351,1412255),(114087897,2361545),(130667989,2044322),(136516034,1956202)] [rt849,rt849,rt849,rt849,rt849,rt849,(88242908,3095432),(88242908,3095432),rt1,(241742101,1041969),(129499538,2061928),rt599,rt599,rt599,(129499538,2061928),rt599,rt599,rt599,(129499538,2061928),rt599,(95727963,2841841),(103328281,2621383),(106204360,2549632),(130667989,2044322),(136516034,1956202)],
quote90 11937 93155213694 6104213960 135210282 1975877 0 0 0 0 0 0 [rt2,rt6,rt1,rt7,rt6,rt873,rt0,rt1037,rt8,rt0,rt6,rt0,rt2,rt0,rt2,rt4,rt2,rt4,rt4,(87119125,3134379),(46520847,5993757),(173325938,1506612),(107055639,2529322),(128816753,2073530),(135249540,1975286)] [rt36,rt36,rt36,rt36,rt36,rt36,rt475,rt475,rt4,rt8,rt384,rt125,rt125,rt125,rt384,rt125,rt125,rt125,rt384,rt125,(76287906,3602862),(99491567,2732672),(99658035,2727844),(128816753,2073530),(135249540,1975286)],
quote90 11937 95049213025 6018009028 142780619 1861805 0 0 0 0 0 0 [rt0,rt1,rt2,rt3,rt4,rt0,(222604933,1150106),(109928333,2460785),rt3,rt3,rt0,rt1,rt1,rt3,rt3,rt1,rt4,rt1,rt0,(90129971,3030032),(47704253,5839957),(174462500,1497193),(107757642,2512573),(129001555,2069980),(135375969,1973381)] [rt100,rt100,rt100,rt100,rt100,rt100,rt739,rt739,rt1038,rt1038,rt385,rt126,rt126,rt126,rt385,rt126,rt126,rt126,rt385,rt126,(78228533,3510750),(100309209,2708956),(100311529,2708888),(129001555,2069980),(135375969,1973381)],
quote90 11937 96175826468 3770486125 148390884 1782532 0 0 0 0 0 0 [rt3,rt4,rt3,(277779618,896203),rt3,rt992,(231269170,1101148),rt1039,rt11,rt2,(201022625,1277074),rt1,rt2,rt0,rt0,rt3,rt0,rt1,rt1,(91760887,2973509),(48581258,5733803),(175304790,1490212),(108277887,2500161),(129138509,2067368),(135469664,1971969)] [rt30,rt30,rt30,rt30,rt30,rt30,rt476,rt476,rt888,rt888,rt386,rt127,rt127,rt127,rt386,rt127,rt127,rt127,rt386,rt127,(79666703,3442487),(100752109,2696109),(100795824,2694841),(129138509,2067368),(135469664,1971969)],
quote90 11937 92915582784 2971038020 129347411 2064221 0 0 0 0 0 0 [rt3,rt3,rt1,rt1,rt664,rt656,(201859304,1270140),(99683578,2727103),rt3,rt2,rt2,rt0,rt1,rt0,rt2,rt1,rt0,rt2,rt2,(86224912,3169940),(45604354,6115406),(172445723,1513907),(106511970,2542293),(128673633,2076280),(135151626,1976761)] [rt44,rt44,rt44,rt44,rt44,rt44,rt744,rt744,rt745,rt745,rt387,rt128,rt128,rt128,rt387,rt128,rt128,rt128,rt387,rt128,(74784982,3674198),(99151934,2742524),(99151934,2742524),(128673633,2076280),(135151626,1976761)],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt0,rt0,rt3,rt1,rt1,rt2,rt0,rt566,rt0,rt0,(201261662,1275093),rt2,rt1,rt0,rt1,rt1,rt2,rt1,rt3,(91870000,2969727),(48639932,5726833),(175361141,1489745),(108312693,2499331),(129147671,2067230),(135475932,1971874)] [rt19,rt19,rt19,rt19,rt19,rt19,rt248,rt248,rt746,rt746,rt388,rt129,rt129,rt129,rt388,rt129,rt129,rt129,rt388,rt129,(79762921,3437920),(100781740,2695249),(100828225,2693901),(129147671,2067230),(135475932,1971874)]]
private theorem success : checkAll pk1_30_26_26_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541513363202386,34012509074139712,29368505033943224,41597176059079152,24201177075605624,37921863214179872,36128859744244064,43607221197016912⟩,⟨15541512061625994,30614327858449752,24943866397729764,36552830007495248,21340394011896016,33817421703567228,29877884427399596,38891059932012528⟩,⟨11210367326246094,23624104205298000,21625388193838972,28954000233115572,19330114732889424,26970228474202776,25048374085110672,31408377416612920⟩,⟨11210364776787502,22339170996428772,21625385644380380,28195422051521336,18926060787674156,26179407133976664,25048371535652080,30750058732840936⟩,⟨9013095122666802,20923566848468436,20678562991474936,26774597495977460,17382719250942586,24814604212355800,24067784111259260,29303913520749372⟩,⟨9013094966793818,20923566692595452,18345469261840328,25604391210602672,16431625444129172,24372440719677432,22232441242245372,28087681015402784⟩,⟨6688220710757090,18707041205556616,18345466539917044,24253512879380564,15522001606923414,22572538207521964,21933440675675548,26786909651059200⟩,⟨6688219949671726,18707040444471252,16888310050186686,23560203159067204,14785852437824190,22250412696272820,20778368365928708,26035120017826312⟩,⟨1788368426099063,17631675918323386,15431151916134332,22703018739262772,11539278972903366,21276042774443260,18973288666304596,24886438483045300⟩,⟨1788368207256963,15846514291906710,15431151697292232,21883653244575212,11539278754061266,20178942408948776,18973288447462496,24220167862316920⟩,⟨1788367915167787,15846513999817534,15431151405203056,21883652952486036,11539278461972090,20178942116859600,18973288155373320,24220167570227744⟩,⟨1788366222331663,14105979934596204,15431149712366932,21084770115700592,11539276769135966,19109267781037404,18973286462537196,23570552235552504⟩,⟨1788361514824807,14105975227089348,13157347756520866,19921633711343004,10816982391495458,18738649158979348,17395248111097348,22611787792469664⟩,⟨1788361093019905,9062893828886282,8609752838037539,13916475955505850,7205533619022295,12922372111412050,12302265976086028,16656847079764998⟩,⟨3273482900,4824752972506818,3816177308569921,8640927007593839,4790485652853169,9666992956896736,8606659687940191,13483166991983756⟩]
private theorem credit : claim92 pk1_30_26_26_0 mn introIndices startCap (flat92 44803268146355016) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_26_26_0 lg 44803268146355016 ≤ 81452152344766865 := by decide +kernel
theorem cert : Cert pk1_30_26_26_0 vx1 81452152344766865 := approve _ lg mn tickets _ success 44803268146355016 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_26_26_0 81452152344766865 ≤ 85153361932208861 := by decide +kernel
end pk1_30_26_26_0_v
namespace pk1_30_26_2_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
vx0,
![1204473439575,0,23343657134,620626839],
![620294949936,0,0,0],
![0,93749517951,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,649990036495,0,1893396463],
![11319351417995,0,144441918100,0],
![0,3540991707,991488036,0],
![30506618134902,591439723584,29971263792,0],
![22856032845580,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883134035,96252065356,18379831467,466973793]
  | some i => match i.val with
    | 1 => ![339162325879,51041097717,8669967150,546762936]
    | 3 => ![693581342800,59423138920,14009949350,259446018]
    | 4 => ![554279421710,53828834459,11911107675,328445965]
    | 5 => ![1073148418899,92916292424,16168998046,540019383]
    | 7 => ![1082221329199,92916292424,16168998046,534985239]
    | 9 => ![1097290610199,93371110380,16532745909,526623207]
    | 10 => ![1073148418899,92916292424,16168998046,540019383]
    | 12 => ![1098311101089,93390327632,16548120567,526056915]
    | 13 => ![1152087192199,92916322288,16578821717,534984794]
    | 15 => ![1325810357199,98936638204,18636600778,460224082]
    | 16 => ![1740059272948,107432937544,22324369382,380712906]
    | 17 => ![1119377263199,92916322288,16168998046,534984794]
    | 18 => ![1247686856199,93415739638,16568361224,521144048]
    | 23 => ![1243823675913,96858739762,17898933890,480921922]
    | 24 => ![1075862056653,92602037074,15757091476,549260394]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt719,rt372,rt0,rt373,rt374,rt375,rt559,rt560,rt0,rt1,rt2,rt1,rt0,rt11,rt1,rt4,rt1,rt4,rt4,rt700,rt701,rt1,rt420,rt116,rt142] [rt31,rt31,rt31,rt31,rt31,rt31,rt243,rt243,rt1040,rt1040,rt148,rt37,rt37,rt37,rt148,rt37,rt37,rt37,rt148,rt37,rt37,rt85,rt85,rt116,rt142],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,rt1041,rt0,rt1,rt376,rt467,rt724,rt561,rt0,rt0,rt0,rt4,rt0,rt0,rt1,rt1,rt0,rt2,rt0,(88701004,3079556),(59522961,4655510),rt3,rt971,rt421,rt422] [rt32,rt32,rt32,rt32,rt32,rt32,rt244,rt244,(211786147,1211239),(211786147,1211239),rt747,rt196,rt196,rt196,rt747,rt196,rt196,rt196,rt747,rt196,rt196,rt423,rt423,rt421,rt422],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt562,rt2,rt563,rt4,rt823,rt378,rt726,rt564,rt2,rt0,(183500502,1422290),rt2,rt2,rt2,rt2,rt1,rt0,rt2,rt1,(83762553,3270428),(56867369,4879415),rt3,rt973,rt424,rt425] [rt33,rt33,rt33,rt33,rt33,rt33,rt245,rt245,rt0,rt0,rt748,rt197,rt197,rt197,rt748,rt197,rt197,rt197,rt748,rt197,rt197,rt426,rt426,rt424,rt425],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt0,rt7,rt4,rt8,rt7,rt82,rt2,rt115,rt6,rt2,rt0,rt4,rt6,rt0,rt6,rt7,rt6,rt4,rt6,rt479,rt1046,rt3,rt1104,rt509,rt142] [rt5,rt5,rt5,rt5,rt5,rt5,rt74,rt74,rt2,rt1,rt328,rt64,rt64,rt64,rt328,rt64,rt64,rt64,rt328,rt64,rt64,rt510,rt510,rt509,rt142],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt2,rt1,rt1,rt0,rt1,rt2,rt1,rt115,rt0,rt0,rt0,rt1,rt4,rt3,rt1,rt0,rt2,rt1,rt1,rt479,(62204675,4447220),rt3,(164906589,1593811),rt1105,rt1106] [rt5,rt5,rt5,rt5,rt5,rt5,rt246,rt246,(222925405,1148295),(222925405,1148295),rt749,rt198,rt198,rt198,rt749,rt198,rt198,rt198,rt749,rt198,rt198,rt1108,rt1108,rt1105,rt1106],
quote90 11937 93370318004 5753463240 133815921 1996888 0 0 0 0 0 0 [rt3,rt1,rt2,rt2,rt0,(166997372,1569920),rt2,(103091460,2628252),rt0,rt1,rt2,rt3,rt2,rt3,rt11,rt1,rt3,rt0,rt3,(94222264,2888205),(62491953,4426982),rt1,(165077003,1591863),(134274202,1989982),(138411568,1927639)] [rt281,rt281,rt281,rt281,rt281,rt281,rt1049,rt1049,rt2,rt0,rt750,rt199,rt199,rt199,rt750,rt199,rt199,rt199,rt750,rt199,rt199,(117062256,2299359),(117062256,2299359),(134274202,1989982),(138411568,1927639)],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt6,rt0,rt2,rt0,rt0,rt7,rt2,rt115,rt0,rt2,rt0,rt7,rt4,rt0,rt6,rt2,rt0,rt0,rt1,rt479,rt1046,rt0,rt1104,rt509,rt825] [rt5,rt5,rt5,rt5,rt5,rt5,rt74,rt74,rt2,rt1,rt328,rt64,rt64,rt64,rt328,rt64,rt64,rt64,rt4,rt64,rt64,rt510,rt510,rt509,rt825],
quote90 11937 93389541515 5602060725 133940363 1995013 0 0 0 0 0 0 [rt1,rt1,rt3,rt0,rt1,rt2,rt1,(103186365,2625499),rt4,rt0,rt0,rt2,rt3,rt1,rt2,rt4,rt0,rt3,rt0,(94258440,2886951),(62511406,4425612),rt3,(165088543,1591731),(134277240,1989936),(138413646,1927608)] [rt282,rt282,rt282,rt282,rt282,rt282,rt1050,rt1050,rt2,rt1,rt752,rt200,rt200,rt200,rt752,rt200,rt200,rt200,rt752,rt200,rt200,(117070439,2299201),(117070439,2299201),(134277240,1989936),(138413646,1927608)],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt0,rt6,rt7,rt6,rt4,rt114,rt8,rt8,rt4,rt2,rt4,rt6,rt2,rt2,rt0,rt0,rt6,rt2,rt1,(94330678,2884448),(63536571,4353395),rt0,(165696677,1584782),rt1111,rt1112] [rt5,rt5,rt5,rt5,rt5,rt5,rt247,rt247,rt2,rt6,rt6,rt201,rt201,rt201,rt7,rt201,rt201,rt201,rt6,rt201,rt201,rt1113,(117501690,2290916),rt1111,rt1112],
quote90 11937 98935769486 5336106532 157937224 1673448 0 0 0 0 0 0 [rt6,rt8,rt4,rt4,rt0,(188248431,1382941),rt0,(116078218,2318264),rt2,rt2,rt0,rt1,rt4,rt0,rt7,rt1,rt2,rt4,rt7,(99172511,2741927),(66848358,4130613),rt3,(167661248,1562334),(134954502,1979731),rt1114] [rt283,rt283,rt283,rt283,rt283,rt283,rt1054,rt1054,rt1,rt0,rt1055,rt202,rt202,rt202,rt1055,rt202,rt202,rt202,rt1055,rt202,rt202,(118894840,2264151),(118894840,2264151),(134954502,1979731),rt1114],
quote90 11937 107432150543 2642452180 189189495 1375142 0 0 0 0 0 0 [rt3,rt0,rt3,rt3,rt3,rt0,rt3,(138842218,1921150),rt11,rt2,(236268545,1072898),rt0,rt0,rt0,rt1,rt3,rt2,rt0,rt0,(107849612,2510379),(74745436,3676191),rt3,(172345840,1514735),(136187716,1961149),(139720669,1907913)] [rt284,rt284,rt284,rt284,rt284,rt284,rt1056,rt1056,rt3,rt3,rt753,rt203,rt203,rt203,rt753,rt203,rt203,rt203,rt753,rt203,rt203,(121583321,2212499),(122216859,2200328),(136187716,1961149),(139720669,1907913)],
quote90 11937 92915508260 6112114985 136509397 1956302 0 0 0 0 0 0 [rt2,rt4,rt0,rt2,rt2,rt82,rt0,rt115,rt6,rt2,rt2,rt0,rt2,rt2,rt3,rt4,rt0,rt0,rt2,rt479,(62913001,4397322),rt0,(165326772,1589009),(134339953,1988992),(138456551,1926961)] [rt5,rt5,rt5,rt5,rt5,rt5,rt1057,rt1057,rt6,rt4,rt890,rt204,rt204,rt204,rt4,rt204,rt204,rt204,rt890,rt204,rt204,rt1113,(117239376,2295956),(134339953,1988992),(138456551,1926961)],
quote90 11937 93414849221 6072269634 140409769 1897530 0 0 0 0 0 0 [rt2,rt0,rt1,rt3,rt0,rt2,(209205455,1225821),(103311307,2621875),rt3,rt3,rt0,rt3,rt2,rt1,rt3,rt3,rt2,rt1,rt1,(94306065,2885301),(65359042,4225012),rt3,(166777778,1572429),(134721929,1983236),(138717874,1923024)] [rt285,rt285,rt285,rt285,rt285,rt285,rt1058,rt1058,rt1,rt1,rt754,rt205,rt205,rt205,rt754,rt205,rt205,rt205,rt754,rt205,rt205,(117147875,2297714),(118268339,2276187),(134721929,1983236),(138717874,1923024)],
quote90 11937 96857939591 3732890157 151685809 1744882 0 0 0 0 0 0 [rt11,rt2,rt1,rt1,(245190831,1022482),rt0,(225837615,1131839),(111524719,2422698),rt3,rt2,rt1,rt2,rt1,rt0,rt1,rt1,rt0,rt0,rt0,(97436824,2792273),(65285400,4230200),rt3,(166734093,1572928),(134710429,1983409),(138710006,1923142)] [rt850,rt850,rt850,rt850,rt850,rt850,(67658065,4080182),(67658065,4080182),(232644146,1093378),rt0,(144828343,1830949),rt529,rt529,rt529,(144828343,1830949),rt529,rt529,rt529,(144828343,1830949),rt529,rt529,(118237360,2276782),(118237360,2276782),(134710429,1983409),(138710006,1923142)],
quote90 11937 92601193856 2991520831 131202685 2036265 0 0 0 0 0 0 [rt3,rt1,rt1,rt0,rt1,rt1012,rt1059,rt1060,rt3,rt0,(202416600,1265521),rt4,rt0,rt4,rt2,rt3,rt0,rt1,rt0,(92397195,2951456),(62083448,4455759),rt3,(164834676,1594632),(134210409,1990944),(138367925,1928297)] [rt43,rt43,rt43,rt43,rt43,rt43,rt1061,rt1061,(220611323,1161371),rt0,rt756,rt206,rt206,rt206,rt756,rt206,rt206,rt206,rt756,rt206,rt206,(116890413,2302660),(116890413,2302660),(134210409,1990944),(138367925,1928297)],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt0,rt0,rt11,rt0,rt2,rt699,rt4,rt566,rt0,rt0,rt1,rt1,rt0,rt0,rt0,rt3,rt0,rt1,rt0,(98568348,2759452),(64829007,4262350),rt3,(166463358,1576022),rt1119,rt1120] [rt19,rt19,rt19,rt19,rt19,rt19,rt248,rt248,(235345817,1078112),rt0,rt757,rt207,rt207,rt207,rt757,rt207,rt207,rt207,rt757,rt207,rt207,rt1121,rt1121,rt1119,rt1120]]
private theorem success : checkAll pk1_30_26_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15542124944945318,34013120655882644,29369116615686156,41597787640822080,24201788657348552,37922474795922816,36129471325986992,43607832778759840⟩,⟨15542123631638154,30614939428461908,24944477967741928,36553441577507408,21341005581908176,33818033273579388,29878495997411756,38891671502024680⟩,⟨15542123225806174,23124642133221796,21625999560932156,28954611600208752,19330726099982596,26970839841295948,25048985452203848,31408988783706096⟩,⟨11202173447646590,22339783544831180,21625998192782804,28196034599923752,18926673336076572,26180019682379072,25048984084054496,30750671281243352⟩,⟨9013707661411462,20923059520206596,20678375177715664,26775108228630612,17383331789687246,24815102478956932,24068396650003920,29304515671117348⟩,⟨9013707410742674,20923059269537808,18345441423786040,25604698236277024,16432237888078028,24372824619339240,22232980926875692,28088231129091544⟩,⟨6678973505720530,18706743454933648,18345439968554068,24253758854056820,15522542558245046,22572910101908648,21933937971406052,26787435747153984⟩,⟨6678973056697426,18706743005910544,16887131211676772,23560381480143316,14785578021511566,22250729098970960,20778731272066068,26035599749780888⟩,⟨1788846360983639,17631977503146888,15428818701345228,22703073484424492,11539756907787952,21276344359266764,18973369458163368,24886817056383812⟩,⟨1788845564614559,15846835169632656,15428817904976148,21883438346300004,11539756111418872,20179263286674716,18973368661794288,24220512305285668⟩,⟨1788845382671047,15846834987689144,15428817723032636,21883438164356492,11539755929475360,20179263104731204,18973368479850776,24220512123342156⟩,⟨1788841080173767,14106317686475336,15428813420535356,21084290378647684,11539751626978080,19109605532916536,18973364177353496,23570861464984040⟩,⟨1788830671885975,14106307278187544,13155474288853966,19921284521664500,10817451548556636,18738981210077544,17395237302880972,22612047373226684⟩,⟨1788830507144925,9063282271011430,8608816677325719,13916047530585620,7206003033147321,12922760553537200,12302000372776400,16656822624538996⟩,⟨5758483456,4824755457507374,3816179793570477,8640929492594395,4790488137853725,9666995441897292,8606662172940747,13483169476984312⟩]
private theorem credit : claim92 pk1_30_26_2_0 mn introIndices startCap (flat92 44803878217508480) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_26_2_0 lg 44803878217508480 ≤ 83960758921011055 := by decide +kernel
theorem cert : Cert pk1_30_26_2_0 vx1 83960758921011055 := approve _ lg mn tickets _ success 44803878217508480 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_26_2_0 83960758921011055 ≤ 87661968508453051 := by decide +kernel
end pk1_30_26_2_0_v
namespace pk1_30_26_8_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
vx27,
vx28,
vx0,
vx29,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,669735804581,5333411803,2068257847],
![11031341591429,0,129202926114,0],
![0,0,42103017116,0],
![31297819838112,625295959041,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732044434,111149056318,21550214577,395586230]
  | some i => match i.val with
    | 1 => ![339162358798,51041102788,8669967115,546763224]
    | 3 => ![738978242014,59395480719,13236652567,259662526]
    | 4 => vx30
    | 5 => vx19
    | 7 => vx19
    | 9 => ![1443199389864,105656830049,19104550518,526722392]
    | 10 => vx19
    | 12 => ![1461010029054,105902685843,19378493213,521390437]
    | 13 => ![1415603847012,104247141829,16578821642,534985592]
    | 15 => ![1580584564404,106932075429,20525432822,485586367]
    | 16 => ![2128523030080,116790530960,24311944454,348022850]
    | 17 => vx19
    | 18 => ![1484991355783,105320498305,18504806447,514208652]
    | 23 => ![1701400406873,107627852792,19433360961,449409827]
    | 24 => ![1537289548873,105312358520,17558891322,498549262]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt322,rt189,rt781,rt190,rt191,rt192,rt356,rt357,rt0,rt0,rt884,rt0,rt4,rt1,rt2,rt1,rt4,rt1,rt2,rt720,rt721,rt874,rt544,rt81,rt58] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt758,rt758,rt155,rt38,rt38,rt38,rt155,rt38,rt38,rt38,rt155,rt38,rt38,rt234,rt234,rt81,rt58],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt0,rt444,rt0,rt1,rt323,rt389,rt482,rt358,rt0,rt0,(175658992,1487277),rt1,rt0,rt2,rt0,rt1,rt1,rt2,rt2,(80183134,3417974),(44199318,6314418),rt1,(150968709,1753076),rt692,rt693] [rt26,rt26,rt26,rt26,rt26,rt26,rt149,rt149,rt4,rt2,rt390,rt130,rt130,rt130,rt390,rt130,rt130,rt130,rt390,rt130,(72480912,3799885),rt1013,rt1013,rt692,rt693],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt277,rt1142,rt0,(180037671,1450988),rt2,rt193,rt2,rt360,rt1,rt2,(167369760,1565664),rt0,rt2,rt2,rt2,rt3,rt1,rt0,rt2,(76399343,3597573),(41515334,6732604),(241844630,1041390),(149376554,1771269),rt329,rt330] [rt17,rt17,rt17,rt17,rt17,rt17,rt150,rt150,rt759,rt759,rt391,rt131,rt131,rt131,rt391,rt131,rt131,rt131,rt391,rt131,(68079543,4053932),rt1150,rt1150,rt329,rt330],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt2,rt6,rt7,rt7,rt7,rt2,rt2,rt7,rt4,rt2,(189465183,1372857),rt2,rt4,rt0,rt7,rt4,rt8,rt7,rt7,rt286,rt227,(248715744,1002564),rt354,rt34,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt304,rt2,rt40,rt22,rt22,rt22,rt40,rt22,rt22,rt22,rt40,rt22,rt228,rt144,rt144,rt34,rt39],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt0,rt2,rt0,rt4,rt2,rt45,rt0,rt61,rt0,rt1,rt0,rt1,rt0,rt3,rt2,rt0,rt0,rt2,rt0,rt286,rt227,rt1,rt354,rt34,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt304,rt304,rt40,rt22,rt22,rt22,rt40,rt22,rt22,rt22,rt40,rt22,rt228,rt144,rt144,rt34,rt39],
quote90 11937 105656025849 5305441640 161902900 1628133 0 0 0 0 0 0 [rt3,rt0,rt0,rt2,rt4,rt761,rt1,(132783920,2012438),rt2,rt11,rt1,rt3,rt1,rt3,rt1,rt0,rt1,rt0,rt3,(93392427,2916965),(49195714,5660813),(249220988,999709),(153932599,1719208),rt331,rt332] [rt59,rt59,rt59,rt59,rt59,rt59,rt762,rt762,rt763,rt763,rt392,rt101,rt101,rt101,rt392,rt101,rt101,rt101,rt392,rt101,rt101,rt1151,rt1151,rt331,rt332],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt6,rt4,rt2,rt0,rt2,rt4,rt1,rt61,rt0,rt4,rt0,rt6,rt0,rt0,rt2,rt0,rt2,rt2,rt2,rt286,rt227,rt1,rt354,rt34,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt2,rt304,rt40,rt22,rt22,rt22,rt40,rt22,rt22,rt22,rt40,rt22,rt228,rt144,rt144,rt34,rt39],
quote90 11937 105901889566 5126543697 164224448 1601605 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt4,rt0,rt6,(134474924,1986958),rt0,rt0,(206008953,1243883),rt0,rt3,rt2,rt0,rt0,rt1,rt11,rt0,(94036998,2894626),(49535250,5620480),rt1,(154134015,1716907),rt333,rt334] [rt60,rt60,rt60,rt60,rt60,rt60,rt765,rt765,rt891,rt891,rt393,rt102,rt102,rt102,rt393,rt102,rt102,rt102,rt393,rt102,rt102,rt1152,rt1152,rt333,rt334],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt4,rt6,rt10,rt7,rt6,rt114,rt7,rt8,rt4,rt0,rt6,rt6,rt0,rt4,rt2,rt2,rt7,rt2,rt2,(87449536,3122928),rt227,rt2,rt354,rt34,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt4,rt2,rt40,rt132,rt132,rt132,rt40,rt132,rt132,rt132,rt7,rt132,rt228,rt144,rt144,rt34,rt58],
quote90 11937 106931268584 5027988696 173944274 1501488 0 0 0 0 0 0 [rt4,rt7,rt4,rt6,rt2,rt1,rt0,(141554798,1880276),rt0,rt2,rt1,rt4,rt2,rt0,rt7,rt1,rt7,rt7,rt7,(96735680,2812611),(51814769,5367636),rt3,(155486238,1701455),rt767,rt768] [rt21,rt21,rt21,rt21,rt21,rt21,rt151,rt151,rt0,(174409365,1497633),rt394,rt133,rt133,rt133,rt394,rt133,rt133,rt133,rt394,rt133,(84969224,3221184),(110261087,2452846),(110261087,2452846),rt767,rt768],
quote90 11937 116789733939 2084315976 206033356 1243745 0 0 0 0 0 0 [rt1,rt2,rt3,rt1,rt1,rt0,rt2,rt711,rt1,rt0,rt1,rt2,rt0,rt0,rt2,rt3,rt2,rt4,rt0,(105645119,2562974),(62260449,4443291),rt3,(161682676,1630650),rt335,rt336] [rt27,rt27,rt27,rt27,rt27,rt27,rt280,rt280,rt0,rt4,rt395,rt134,rt134,rt134,rt395,rt134,rt134,rt134,rt395,rt134,(102098729,2657048),rt1153,rt1153,rt335,rt336],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt1,rt7,rt0,rt4,rt4,rt45,rt1,rt61,rt8,rt0,rt6,rt1,rt2,rt0,rt1,rt6,rt0,rt0,rt0,rt286,rt227,rt2,rt354,rt34,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt6,rt7,rt40,rt22,rt22,rt22,rt40,rt22,rt22,rt22,rt40,rt22,rt228,rt144,rt144,rt34,rt39],
quote90 11937 105319714349 5677030098 156820323 1686211 0 0 0 0 0 0 [rt0,rt2,rt1,rt3,rt2,rt2,(261390696,953825),(129081796,2068438),rt3,rt3,rt2,rt3,rt0,rt3,rt3,rt1,rt0,rt0,rt0,(91981265,2965871),(49992421,5566173),(249986159,995385),(154405211,1713808),(133820260,1996822),(138209160,1930689)] [rt851,rt851,rt851,rt851,rt851,rt851,(79894011,3431698),(79894011,3431698),(168275313,1555317),(168275313,1555317),(110902583,2437541),rt600,rt600,rt600,(110902583,2437541),rt600,rt600,rt600,(110902583,2437541),rt600,(81980820,3343141),(109494490,2471135),(109494490,2471135),(133820260,1996822),(138209160,1930689)],
quote90 11937 107627056160 3139329724 164689428 1596292 0 0 0 0 0 0 [rt3,rt0,rt3,rt1,rt1,rt2,rt0,rt366,rt2,rt1,(206291776,1242285),rt3,rt2,rt1,rt0,rt0,rt0,rt0,rt2,(94166099,2890151),(54117954,5133964),rt3,(156852501,1685843),rt337,rt338] [rt12,rt12,rt12,rt12,rt12,rt12,rt152,rt152,rt0,rt2,rt396,rt135,rt135,rt135,rt396,rt135,rt135,rt135,rt396,rt135,(88746136,3077992),rt1154,rt1154,rt337,rt338],
quote90 11937 105311564238 2163425147 148804093 1777810 0 0 0 0 0 0 [rt3,rt1,rt1,rt1,rt165,rt0,rt1096,rt368,rt3,rt0,rt0,rt0,rt0,rt0,rt0,rt3,rt0,rt2,rt2,(89755582,3043007),(50989411,5456870),rt1,(154996631,1707050),rt339,rt340] [rt13,rt13,rt13,rt13,rt13,rt13,rt153,rt153,rt772,rt772,rt397,rt136,rt136,rt136,rt397,rt136,rt136,rt136,rt397,rt136,(83615748,3276419),rt1155,rt1155,rt339,rt340],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt3,rt0,rt1,rt4,rt0,rt4,rt2,rt370,rt0,rt1,(217203392,1180628),rt1,rt0,rt0,rt1,rt1,rt1,rt1,rt2,(99146931,2742669),(57651043,4810236),rt1,(158948350,1661894),rt341,rt342] [rt14,rt14,rt14,rt14,rt14,rt14,rt154,rt154,rt4,rt0,rt398,rt137,rt137,rt137,rt398,rt137,rt137,rt137,rt398,rt137,(94539925,2877196),rt1156,rt1156,rt341,rt342]]
private theorem success : checkAll pk1_30_26_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201117202216000,41672112913153328,37028108872956840,49256779898092768,31860780914619240,45581467053193496,43788463583257680,51266825036030536⟩,⟨23201116864248296,38273932661072056,32603471200352068,44212434810117552,28999998814518320,41477026506189536,37537489230021904,46550664734634824⟩,⟨22185809791746504,29528666637859420,29284992707240084,36613604746516680,26939499208461484,34629832987603888,32707978598511784,39067981930014040⟩,⟨15838080067305262,28768612396938016,29284988560916332,35855024968057288,25250216886747196,33833811836070660,32707974452188032,38409661649376896⟩,⟨13442100124468274,27123824025456244,28062537918566776,34301530943805148,23448437328865036,32168681451756936,31594609744929228,36935739701523728⟩,⟨12471047625916240,27123823515680504,25138449849971340,32865989050359628,22311353045862340,31595401688992484,29416860558535044,35628198167767928⟩,⟨11073671711851610,24396957209168992,25138445424290396,31427899975279076,21272169381778744,29446825908929824,29087747616810736,34238089692622984⟩,⟨11073671478488782,24396956975806164,23380348476872720,30549031896152492,20422294342588656,29026003283920260,27716595801802556,33381669020453004⟩,⟨6347783980794733,23364721963089940,21622248337296056,29492796166738628,16931144060208690,27841538351819468,25646323805216032,32055774819303844⟩,⟨6347783385166201,21447319904667576,21622247741667524,28605973280468680,16931143464580158,26612197554319300,25646323209587500,31333582560116124⟩,⟨6347783269975685,21447319789477060,21622247626477008,28605973165278164,16931143349389642,26612197439128784,25646323094396984,31333582444925608⟩,⟨5837613945351246,19577848938973516,21622243202197444,27741317007623220,16815285394520992,25413586318024376,25646318670117420,30629441148675832⟩,⟨5837612666022570,19577847659644840,18991470380061068,25209209930150352,16002123267105666,24981308195803040,23790551983266256,29509805322456924⟩,⟨1391311450893351,13952316335703750,13729926964270218,19179051056961868,11936318696496976,18363954955956304,17897078885684026,22565393379117040⟩,⟨2212399364,5576552310658652,5849124299430903,11425674397690190,7409201519625124,13046437021798140,13258323606656664,18895559108829680⟩]
private theorem credit : claim92 pk1_30_26_8_0 mn introIndices startCap (flat92 52462873755868352) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_26_8_0 lg 52462873755868352 ≤ 91041919837163056 := by decide +kernel
theorem cert : Cert pk1_30_26_8_0 vx1 91041919837163056 := approve _ lg mn tickets _ success 52462873755868352 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_26_8_0 91041919837163056 ≤ 94944017012428832 := by decide +kernel
end pk1_30_26_8_0_v
namespace pk1_30_2_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![2013687585785,153783635984,23365251603,0],
vx0,
![353466369189,0,0,0],
vx34,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,146158622768,0],
![13686868686681,691118398526,0,1938073407],
![0,1209495582,703681017,0],
![29938890983030,414848830942,38245865764,0],
![22461283544191,124737084473,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732042953,111149041868,21550214506,395586240]
  | some i => match i.val with
    | 1 => ![339162335894,51041102788,8669967013,546762948]
    | 3 => ![738978220800,59395480719,13236652567,259662526]
    | 4 => ![598187407800,55423529064,11628541535,311080623]
    | 5 => vx20
    | 7 => vx20
    | 9 => ![1449516939933,104447126928,18401493442,521560212]
    | 10 => vx20
    | 12 => ![1489031286173,104755076088,17007687242,506774108]
    | 13 => ![1415604036872,104247250830,16578821642,534984958]
    | 15 => ![1580584564403,105812324688,20525432650,476441484]
    | 16 => ![2242136256613,116348108746,23545483331,359572024]
    | 17 => vx20
    | 18 => ![1506177476213,104953066936,17203530667,501093238]
    | 23 => ![1701400406872,107807251292,19433360922,441215106]
    | 24 => ![1537289548872,105312358520,17558891417,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt322,rt189,rt0,rt190,rt191,rt192,rt356,rt357,rt1,rt0,(178843364,1460886),rt2,rt0,rt2,rt1,rt1,rt0,rt2,rt0,rt900,rt901,rt3,(194955189,1327358),rt188,rt242] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt0,rt0,rt231,rt48,rt48,rt48,rt231,rt48,rt48,rt48,rt231,rt48,rt48,rt695,rt695,rt188,rt242],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt1,rt444,rt0,rt703,rt0,rt389,rt482,rt358,rt1,rt4,rt0,rt0,rt1,rt1,rt1,rt1,rt2,rt0,rt2,(92381848,2951988),(75347809,3647484),rt1,(199476561,1289887),rt696,rt697] [rt26,rt26,rt26,rt26,rt26,rt26,rt149,rt149,rt2,rt4,rt400,rt104,rt104,rt104,rt400,rt104,rt104,rt104,rt400,rt104,rt104,rt1014,rt1014,rt696,rt697],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt277,rt1142,rt0,(180037671,1450988),rt278,rt193,(178611738,1462806),rt360,rt0,rt0,(194093748,1334498),rt2,rt4,rt4,rt0,rt1,rt1,rt1,rt4,(88598058,3083123),(72663826,3789894),rt3,(197884407,1303082),rt704,rt705] [rt17,rt17,rt17,rt17,rt17,rt17,rt150,rt150,rt2,rt0,rt401,rt105,rt105,rt105,rt401,rt105,rt105,rt105,rt401,rt105,rt105,(117298044,2294829),(117298044,2294829),rt704,rt705],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt0,rt2,rt6,rt7,rt6,rt45,rt0,rt61,rt2,rt2,rt1,rt4,rt4,rt1,rt6,rt7,rt6,rt6,rt4,rt298,rt232,rt3,rt1157,rt69,rt73] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt2,rt4,rt0,rt15,rt15,rt15,rt2,rt15,rt15,rt15,rt2,rt15,rt15,rt355,rt355,rt69,rt73],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt0,rt4,rt1,rt61,rt1,rt0,rt0,rt1,rt2,rt1,rt4,rt0,rt0,rt0,rt0,rt298,rt232,rt1,rt1157,rt69,rt73] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt1098,rt1098,rt0,rt15,rt15,rt15,rt260,rt15,rt15,rt15,rt260,rt15,rt15,rt355,rt355,rt69,rt73],
quote90 11937 104446344166 5349554973 155944788 1696215 0 0 0 0 0 0 [rt3,rt1,rt2,rt4,rt0,(185873609,1402623),rt1,(128444061,2080690),rt2,rt1,rt1,rt3,rt0,rt3,rt1,rt0,rt3,rt1,rt3,rt7,(80464642,3405016),rt1,(202511895,1264732),(142438786,1866956),(143193271,1855587)] [rt300,rt300,rt300,rt300,rt300,rt300,rt1099,rt1099,rt1,(248163944,1005682),rt0,rt211,rt211,rt211,rt905,rt211,rt211,rt211,rt905,rt211,rt211,(120041037,2242130),(120041037,2242130),(142438786,1866956),(143193271,1855587)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt4,rt4,rt4,rt2,rt2,rt6,rt0,rt61,rt1,rt7,rt0,rt4,rt1,rt2,rt0,rt2,rt0,rt2,rt1,rt298,rt232,rt0,rt1157,rt69,rt73] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt0,rt1,rt2,rt15,rt15,rt15,rt0,rt15,rt15,rt15,rt0,rt15,rt15,rt355,rt355,rt69,rt73],
quote90 11937 104754281287 5170157196 144132871 1841429 0 0 0 0 0 0 [rt0,rt0,rt1,rt2,rt1,rt934,rt4,(119840319,2245986),rt1,rt2,(220512291,1161931),rt4,rt3,rt1,rt2,rt0,rt1,rt1,rt2,(100657346,2698857),(81217927,3374274),rt0,(202958749,1261119),(142556420,1865183),(143273748,1854374)] [rt53,rt53,rt53,rt53,rt53,rt53,rt809,rt809,rt0,rt0,rt402,rt107,rt107,rt107,rt402,rt107,rt107,rt107,rt402,rt107,rt107,(120305913,2237041),(120305913,2237041),(142556420,1865183),(143273748,1854374)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt1,rt4,rt6,rt0,rt6,rt114,rt7,rt708,rt7,rt2,rt4,rt6,rt0,rt7,rt2,rt2,rt7,rt0,rt4,(99648250,2728128),rt232,rt0,rt2,rt69,rt73] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt2,rt4,rt4,rt15,rt15,rt15,rt6,rt15,rt15,rt15,rt7,rt15,rt15,rt355,rt355,rt69,rt73],
quote90 11937 105811531901 5071139328 173944274 1501488 0 0 0 0 0 0 [rt8,rt6,rt8,rt6,rt1,rt0,rt4,rt4,rt0,rt0,rt1,rt0,rt4,rt0,rt6,rt4,rt10,rt2,rt7,(108934394,2484498),(82963260,3303047),rt1,(203994090,1255269),rt709,rt710] [rt21,rt21,rt21,rt21,rt21,rt21,rt151,rt151,rt1,rt1,rt2,rt108,rt108,rt108,rt0,rt108,rt108,rt108,rt0,rt108,rt108,(120919623,2225250),(120919623,2225250),rt709,rt710],
quote90 11937 116347224144 2110709621 199537918 1289379 0 0 0 0 0 0 [rt1,rt2,rt11,rt1,rt4,rt0,rt2,(160197081,1647625),rt0,rt2,rt1,rt0,rt2,rt2,rt0,rt3,rt1,rt0,rt0,(116040394,2318991),(95574817,2846284),rt3,(211475339,1212995),(144798404,1831400),(144807567,1831262)] [rt68,rt68,rt68,rt68,rt68,rt68,rt813,rt813,rt4,rt0,rt814,rt109,rt109,rt109,rt814,rt109,rt109,rt109,rt814,rt109,rt109,(124904575,2148691),(125354211,2140053),(144798404,1831400),(144807567,1831262)],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt0,rt7,rt0,rt6,rt4,rt45,rt0,rt61,rt6,rt0,rt6,rt0,rt0,rt3,rt4,rt7,rt1,rt1,rt2,rt298,rt232,rt0,rt1157,rt69,rt73] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt2,rt7,rt0,rt15,rt15,rt15,rt2,rt15,rt15,rt15,rt260,rt15,rt15,rt355,rt355,rt69,rt73],
quote90 11937 104952284586 5689228705 145792562 1816420 0 0 0 0 0 0 [rt0,rt0,rt1,rt3,rt0,rt0,(245124749,1022855),(121049229,2222760),rt1,rt3,rt0,rt3,rt1,rt1,rt1,rt3,rt2,rt1,rt0,(101118154,2685491),(81544795,3360935),rt1,(203152649,1260023),(142607464,1864414),(143308669,1853848)] [rt54,rt54,rt54,rt54,rt54,rt54,rt815,rt815,(241433817,1043711),rt1,rt498,rt110,rt110,rt110,rt498,rt110,rt110,rt110,rt498,rt110,rt110,(120420850,2234833),(120420850,2234833),(142607464,1864414),(143308669,1853848)],
quote90 11937 107806432148 3129443073 164689428 1596292 0 0 0 0 0 0 [rt3,rt2,rt3,rt1,rt3,rt2,rt0,rt366,rt1,rt3,(233015764,1091278),rt0,rt0,rt0,rt4,rt3,rt0,rt0,rt2,(106364813,2545804),(85266446,3209055),rt3,(205360353,1247548),rt713,rt714] [rt12,rt12,rt12,rt12,rt12,rt12,rt152,rt152,rt2,rt0,rt403,rt111,rt111,rt111,rt403,rt111,rt111,rt111,rt403,rt111,rt111,(121729490,2209691),(121729490,2209691),rt713,rt714],
quote90 11937 105311564238 2163425147 148804093 1777810 0 0 0 0 0 0 [rt3,rt3,rt0,(266043754,937465),rt1,rt557,rt0,rt368,rt1,rt0,rt0,rt0,rt0,rt1,rt2,rt3,rt0,rt0,rt0,(101954297,2661237),(82137902,3336730),rt3,rt1,rt715,rt716] [rt13,rt13,rt13,rt13,rt13,rt13,rt153,rt153,rt1097,rt1097,rt404,rt112,rt112,rt112,rt404,rt112,rt112,rt112,rt404,rt112,rt112,(120629403,2230826),(120629403,2230826),rt715,rt716],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt0,rt2,rt2,rt2,rt0,rt1,rt2,rt370,rt0,rt1,(243927380,1029621),rt2,rt1,rt0,rt1,rt1,rt0,rt0,rt0,(111345645,2426970),(88799535,3076141),rt3,(207456202,1235706),rt717,rt718] [rt14,rt14,rt14,rt14,rt14,rt14,rt154,rt154,rt2,rt2,rt405,rt113,rt113,rt113,rt405,rt113,rt113,rt113,rt405,rt113,rt113,(122971826,2185823),(122971826,2185823),rt717,rt718]]
private theorem success : checkAll pk1_30_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201153490959228,41672149201896560,37028145161700064,49256816186836000,31860817203362468,45581503341936720,43788499872000912,51266861324773760⟩,⟨23201153274165892,38273969070989648,32603507610269664,44212471220035152,29000035224435916,41477062916107136,37537525639939504,46550701144552416⟩,⟨22185846202643936,29528703048756852,29285029118137516,36613641157414112,26939535619358916,34629869398501320,32708015009409216,39068018340911464⟩,⟨15838109652821942,28768641982454696,29285018146433012,35855054553573968,25250246472263876,33833841421587340,32708004037704712,38409691234893568⟩,⟨13442122429588388,27123846330576372,28062560223686896,34301553248925268,23448459633985156,32168703756877056,31594632050049348,36935762006643848⟩,⟨12471070122858302,27123846012622540,25138472346913360,32866011547301656,22311375542804420,31595424185934512,29416883055477072,35628220664709948⟩,⟨11073687120794488,24396972618111892,25138460833233276,31427915384221960,21272184790721632,29446841317872724,29087763025753624,34238105101565868⟩,⟨11073686754831924,24396972252149328,23380363753215864,30549047172495636,20422309618931800,29026018560263424,27716611078145704,33381684296796184⟩,⟨6347789752430881,23364727734726068,21622254108932168,29492801938374748,16931149831844838,27841544123455600,25646329576852148,32055780590939988⟩,⟨6347789156814905,21447325676316264,21622253513316192,28605979052117356,16931149236228862,26612203325967984,25646328981236172,31333588331764816⟩,⟨6347788968135361,21447325487636720,21622253324636648,28605978863437812,16931149047549318,26612203137288440,25646328792556628,31333588143085272⟩,⟨5837612210081754,19577847203704024,21622241466927928,27741315272353712,16815283659251500,25413584582754884,25646316934847908,30629439413406340⟩,⟨5837611878167014,19577846871789284,18991469592205492,25209209142294708,16002122479250114,24981307407947488,23790551195410684,29509804534601368⟩,⟨5837611552661814,12736530154288812,13729926181084900,19179050273776560,11936317913311674,18363954172771004,17897078102498714,22565392595931720⟩,⟨1426534332,5576551524793620,5849123513565871,11425673611825158,7409200733760092,13046436235933108,13258322820791632,18895558322964648⟩]
private theorem credit : claim92 pk1_30_2_0_0 mn introIndices startCap (flat92 52462908003537544) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_2_0_0 lg 52462908003537544 ≤ 95773584596056142 := by decide +kernel
theorem cert : Cert pk1_30_2_0_0 vx1 95773584596056142 := approve _ lg mn tickets _ success 52462908003537544 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_2_0_0 95773584596056142 ≤ 99675681771321918 := by decide +kernel
end pk1_30_2_0_0_v
namespace pk1_30_2_2_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
vx0,
![1359625491238,122205742746,25681312898,0],
![1249854062849,0,0,0],
vx0,
![0,0,0,567846508],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,682092900265,0,0],
![13686868686680,0,146158622768,1893322552],
![0,4021475760,264991410,0],
![29938890983030,416909463833,38684555371,0],
![22461283544191,113490687133,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883105220,96252031845,18379831328,466973290]
  | some i => match i.val with
    | 1 => ![339162335893,51041126173,8669966988,546762936]
    | 3 => ![693581342800,59423138920,14009949175,259446018]
    | 4 => ![554279434261,53828834459,11911107622,328445965]
    | 5 => ![1073148418900,92916317249,16168998046,534984794]
    | 7 => ![1082221329199,92916317249,16168998046,534984794]
    | 9 => ![1097007119540,94036461489,16528474356,522526396]
    | 10 => ![1073148418900,92916317249,16168998046,534984794]
    | 12 => ![1098120891199,94056455109,16545254224,521944870]
    | 13 => ![1152087192199,92916317249,16578821642,534984794]
    | 15 => ![1325810522760,98162033869,18616333272,460707708]
    | 16 => ![1834329237199,106875968249,21665203228,393376894]
    | 17 => ![1108724527199,93156021805,16360709803,528340588]
    | 18 => ![1266256752480,93066922574,16289287366,530816034]
    | 23 => ![1216805411199,96196624913,18333458258,468317920]
    | 24 => ![1075666970199,93651616773,15757091396,549260394]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt719,rt372,rt883,rt373,rt374,rt375,rt559,rt560,rt0,rt3,rt4,rt3,rt1,rt3,rt3,rt1,rt2,rt0,rt0,rt900,rt901,rt1,(194955189,1327358),rt188,rt242] [rt31,rt31,rt31,rt31,rt31,rt31,rt243,rt243,rt1102,rt1102,rt231,rt48,rt48,rt48,rt231,rt48,rt48,rt48,rt231,rt48,rt48,rt695,rt695,rt188,rt242],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,rt1,rt2,rt1,rt376,rt467,rt724,rt561,rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt3,rt4,rt4,rt1,(94201370,2888929),(74482378,3690560),rt1,(198963182,1294142),rt1042,rt1043] [rt32,rt32,rt32,rt32,rt32,rt32,rt244,rt244,rt1,(224919045,1137030),rt822,rt212,rt212,rt212,rt822,rt212,rt212,rt212,rt822,rt212,rt212,(117937500,2282543),(117937500,2282543),rt1042,rt1043],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt562,rt2,rt563,rt2,rt823,rt378,rt726,rt564,rt4,rt0,(195550274,1322427),rt2,rt0,rt1,rt1,rt3,rt6,rt1,rt1,(89262919,3060081),(71826785,3835616),(290829902,850319),(197387869,1307197),rt1044,rt1045] [rt33,rt33,rt33,rt33,rt33,rt33,rt245,rt245,rt1,rt1,rt824,rt213,rt213,rt213,rt824,rt213,rt213,rt213,rt824,rt213,rt213,(117003717,2300483),(117003717,2300483),rt1044,rt1045],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt0,rt6,rt2,rt10,rt6,rt82,rt2,rt115,rt2,rt2,rt0,rt0,rt6,rt1,rt8,rt6,rt7,rt4,rt2,rt589,rt1103,rt3,(200451389,1281808),rt751,rt480] [rt5,rt5,rt5,rt5,rt5,rt5,rt74,rt74,rt0,rt0,rt0,rt66,rt66,rt66,rt2,rt66,rt66,rt66,rt0,rt66,rt66,rt1158,(118819650,2265595),rt751,rt480],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt2,rt2,rt1,rt4,rt0,rt82,rt4,rt115,rt1,rt2,(216589601,1184096),rt3,rt0,rt3,rt1,rt2,rt4,rt1,rt1,rt589,(77164092,3561274),rt3,(200553990,1280958),rt1047,rt1048] [rt5,rt5,rt5,rt5,rt5,rt5,rt246,rt246,(236058303,1074086),(236058303,1074086),rt1107,rt214,rt214,rt214,rt1107,rt214,rt214,rt214,rt1107,rt214,rt214,rt1158,(118880468,2264427),rt1047,rt1048],
quote90 11937 94035559573 5729203946 133781347 1997409 0 0 0 0 0 0 [rt3,rt2,rt0,rt2,rt0,rt543,rt1,(103065092,2629017),rt2,rt3,rt2,rt1,rt0,rt3,rt1,rt1,(278801714,892609),rt0,rt3,(99712580,2726262),(77445965,3547894),rt1,(200721199,1279572),(141967387,1874059),(142870770,1860447)] [rt41,rt41,rt41,rt41,rt41,rt41,rt1109,rt1109,(238077833,1062675),rt0,rt826,rt215,rt215,rt215,rt826,rt215,rt215,rt215,rt826,rt215,rt215,(118979583,2262523),(118979583,2262523),(141967387,1874059),(142870770,1860447)],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt4,rt1,rt0,rt1,rt0,rt2,rt1,rt115,rt0,rt0,rt0,rt4,rt0,rt4,rt0,rt2,rt2,rt2,rt0,rt589,rt1103,rt4,(200451389,1281808),rt751,rt480] [rt5,rt5,rt5,rt5,rt5,rt5,rt74,rt74,rt0,rt0,(170796196,1527578),rt66,rt66,rt66,rt0,rt66,rt66,rt66,rt2,rt66,rt66,rt1158,(118819650,2265595),rt751,rt480],
quote90 11937 94055641232 5576746391 133917164 1995362 0 0 0 0 0 0 [rt0,rt1,rt1,rt0,rt2,rt981,rt2,(103168672,2626013),rt2,rt2,(218529066,1173137),rt0,rt1,rt0,rt0,rt0,rt0,rt3,rt1,(99752062,2725116),(77467196,3546887),rt1,(200733793,1279468),(141970702,1874009),(142873039,1860412)] [rt42,rt42,rt42,rt42,rt42,rt42,rt1110,rt1110,rt1,rt0,rt827,rt216,rt216,rt216,rt827,rt216,rt216,rt216,rt827,rt216,rt216,(118987048,2262379),(118987048,2262379),(141970702,1874009),(142873039,1860412)],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt2,rt6,rt4,rt6,rt6,rt114,rt4,rt732,rt4,rt1,rt7,rt6,rt4,rt4,rt1,rt6,rt4,rt2,rt0,(99831044,2722825),(78495987,3498055),rt2,rt2,rt1051,rt1052] [rt5,rt5,rt5,rt5,rt5,rt5,rt247,rt247,rt4,rt4,rt7,rt217,rt217,rt217,rt2,rt217,rt217,rt217,rt8,rt217,rt217,rt1158,(119348801,2255429),rt1051,rt1052],
quote90 11937 98161231718 5365954437 157765465 1675411 0 0 0 0 0 0 [rt4,rt2,rt7,rt8,rt0,(188043709,1384638),rt2,rt6,rt0,rt0,rt2,rt0,rt8,rt2,rt4,rt2,rt6,rt6,rt7,(104625189,2587308),(81807781,3350203),rt1,(203308654,1259142),(142648532,1863795),rt1053] [rt35,rt35,rt35,rt35,rt35,rt35,rt828,rt828,rt4,rt2,rt2,rt218,rt218,rt218,rt1115,rt218,rt218,rt218,rt1115,rt218,rt218,(120513323,2233056),(120513323,2233056),(142648532,1863795),rt1053],
quote90 11937 106875122308 2675676316 183603345 1421438 0 0 0 0 0 0 [rt1,rt0,rt3,rt3,rt3,rt2,rt1,(134773295,1982462),rt0,rt2,(244920555,1024009),rt1,rt0,rt1,rt2,rt3,rt1,rt0,rt0,(111799001,2416154),(91501975,2982482),rt1,(209059305,1226647),(144162386,1840984),(144372445,1837819)] [rt57,rt57,rt57,rt57,rt57,rt57,rt1116,rt1116,rt3,rt1,rt906,rt219,rt219,rt219,rt906,rt219,rt219,rt219,rt906,rt219,rt219,(123752758,2170820),(123922082,2167567),(144162386,1840984),(144372445,1837819)],
quote90 11937 93155213694 6104213960 135210282 1975877 0 0 0 0 0 0 [rt2,rt4,rt0,rt8,rt2,rt2,rt2,rt1037,rt2,rt1,rt2,rt2,rt2,rt0,rt0,rt8,rt0,rt0,rt4,(99317840,2737712),(77669338,3537292),rt2,(200853705,1278474),(142002269,1873533),(142894635,1860087)] [rt36,rt36,rt36,rt36,rt36,rt36,rt475,rt475,rt7,rt4,rt0,rt530,rt530,rt530,rt4,rt530,rt530,rt530,rt0,rt530,rt530,(118652309,2268810),(119058127,2261014),(142002269,1873533),(142894635,1860087)],
quote90 11937 93065911244 6083854316 138044737 1933167 0 0 0 0 0 0 [rt1,rt2,rt0,rt1,rt0,rt2,(205717034,1245533),(101588629,2671844),rt1,rt1,rt0,rt1,rt0,rt3,rt1,rt1,rt0,rt0,rt1,(99149787,2742586),(80672472,3396534),rt0,(202635182,1263710),(142471241,1866467),(143215474,1855252)] [rt301,rt301,rt301,rt301,rt301,rt301,rt1117,rt1117,rt1,rt1,rt829,rt220,rt220,rt220,rt829,rt220,rt220,rt220,rt829,rt220,rt220,(118619111,2269448),(120114116,2240726),(142471241,1866467),(143215474,1855252)],
quote90 11937 96195702584 3769390615 148390884 1782532 0 0 0 0 0 0 [rt3,rt1,rt11,rt0,rt1,rt0,rt1,rt1039,rt1,rt1,(227746613,1121052),rt3,rt0,rt1,rt2,rt3,rt1,rt4,rt0,(103959601,2603187),(79729750,3439494),rt3,(202075953,1268345),(142324025,1868685),(143114759,1856770)] [rt30,rt30,rt30,rt30,rt30,rt30,rt476,rt476,(248218192,1005375),(248218192,1005375),(176871512,1477228),rt531,rt531,rt531,(176871512,1477228),rt531,rt531,rt531,(176871512,1477228),rt531,rt531,(119782627,2247095),(119782627,2247095),(142324025,1868685),(143114759,1856770)],
quote90 11937 93650762562 2923140187 131178877 2036624 0 0 0 0 0 0 [rt1,rt3,rt3,rt871,rt1,rt2,rt1059,rt1060,rt3,rt0,rt0,rt2,rt2,rt0,rt0,rt1,rt4,rt0,rt2,(97897561,2778909),(77039143,3567204),rt1,(200479870,1281572),(141903857,1875016),(142827308,1861101)] [rt43,rt43,rt43,rt43,rt43,rt43,rt1118,rt1118,rt1,rt1,rt830,rt221,rt221,rt221,rt830,rt221,rt221,rt221,rt830,rt221,rt221,(118836532,2265271),(118836532,2265271),(141903857,1875016),(142827308,1861101)],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt0,rt0,rt11,rt0,rt3,rt0,rt1,rt566,rt2,rt0,rt1,rt1,rt1,rt0,rt1,rt3,rt0,rt2,rt2,(104068714,2600584),(79788424,3436709),rt3,(202110759,1268056),rt1062,rt1063] [rt19,rt19,rt19,rt19,rt19,rt19,rt248,rt248,rt1,rt1,rt831,rt222,rt222,rt222,rt831,rt222,rt222,rt222,rt831,rt222,rt222,(119803259,2246698),(119803259,2246698),rt1062,rt1063]]
private theorem success : checkAll pk1_30_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541532867710396,34012528578647724,29368524538451236,41597195563587152,24201196580113632,37921882718687888,36128879248752080,43607240701524928⟩,⟨15541531613085632,30614347409909384,24943885949189404,36552849558954888,21340413563355656,33817441255026868,29877903978859236,38891079483472168⟩,⟨11210386857772208,23624123736824112,21625407725365088,28954019764641680,19330134264415540,26970248005728892,25048393616636792,31408396948139032⟩,⟨11210384029170456,22339190248811724,21625404896763336,28195441303904284,18926080040057116,26179426386359616,25048390788035040,30750077985223896⟩,⟨9013113187559766,20923584913361392,20678581056367896,26774615560870420,17382737315835550,24814622277248756,24067802176152224,29303931585642336⟩,⟨9013112877882538,20923584603684164,18345487172929044,25604409121691384,16431643355217892,24372458630766148,22232459153334088,28087698926491504⟩,⟨6688238382393062,18707058877192584,18345484211553012,24253530551016528,15522019278559380,22572555879157932,21933458347311512,26786927322695172⟩,⟨6688237863281014,18707058358080536,16888327963795986,23560221072676488,14785870351433474,22250430609882104,20778386279537988,26035137931435588⟩,⟨1788385025968319,17631692518192644,15431168516003604,22703035339132016,11539295572772620,21276059374312520,18973305266173856,24886455082914544⟩,⟨1788384783156775,15846530867806530,15431168273192060,21883669820475020,11539295329961076,20178958984848592,18973305023362312,24220184438216724⟩,⟨1788384477381227,15846530562030982,15431167967416512,21883669514699472,11539295024185528,20178958679073044,18973304717586764,24220184132441176⟩,⟨1788380668491463,14105994380756010,15431164158526748,21084784561860388,11539291215295764,19109282227197204,18973300908697000,23570566681712292⟩,⟨1788361550763919,14105975263028466,13157347792459990,19921633747282116,10816982427434568,18738649194918464,17395248147036468,22611787828408768⟩,⟨1788361152541865,9062893888408246,8609752897559507,13916476015027812,7205533678544254,12922372170934012,12302266035607994,16656847139286982⟩,⟨3303982344,4824753003006262,3816177339069365,8640927038093283,4790485683352613,9666992987396180,8606659718439635,13483167022483200⟩]
private theorem credit : claim92 pk1_30_2_2_0 mn introIndices startCap (flat92 44803292502971424) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_2_2_0 lg 44803292502971424 ≤ 86526803314764114 := by decide +kernel
theorem cert : Cert pk1_30_2_2_0 vx1 86526803314764114 := approve _ lg mn tickets _ success 44803292502971424 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_2_2_0 86526803314764114 ≤ 90228012902206110 := by decide +kernel
end pk1_30_2_2_0_v
namespace pk1_30_30_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx33,
vx0,
![1485858271846,28876250662,16943150693,0],
![0,0,681280456,0],
![0,124611265496,0,0],
![0,0,0,1081771168],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,657571536919,361565815,0],
![11548848354037,0,146763251409,1811445696],
![0,3005143941,1520148077,0],
![30506618134902,468870771904,29442603751,0],
![22856032845581,128541063795,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732019785,111149118327,21550214750,395587230]
  | some i => match i.val with
    | 1 => ![339162324440,51041097238,8669967072,546763037]
    | 3 => ![738601137007,59411246451,13243075953,259539130]
    | 4 => ![598187407801,55423529064,11628541672,335275853]
    | 5 => ![1415604036873,104247169165,16169001968,534984794]
    | 7 => vx37
    | 9 => ![1463062755894,104527015864,16894047095,516198140]
    | 10 => vx37
    | 12 => ![1487058822654,104732293976,17174570215,507427546]
    | 13 => ![1415604036873,104247132984,16578821665,534984794]
    | 15 => ![1580584564404,105908963961,20525432779,476441484]
    | 16 => ![2128523047140,116790573360,24311944465,348022850]
    | 17 => vx37
    | 18 => ![1503516604873,104922343648,17366966620,501974872]
    | 23 => ![1701400406873,107627852792,19433361320,441215106]
    | 24 => ![1537289548873,105312358520,17558891960,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt322,rt189,rt4,rt190,rt191,rt192,(150632876,1756913),(74386576,3695793),rt0,rt1,(152964215,1730274),rt1,rt2,rt1,rt1,rt0,rt2,rt0,rt3,(69823636,3945305),(48391427,5756353),rt3,rt420,rt116,rt142] [rt9,rt9,rt9,rt9,rt9,rt9,rt797,rt797,(162886341,1616895),(162886341,1616895),(128592742,2077834),rt532,rt532,rt532,(128592742,2077834),rt532,rt532,rt532,(128592742,2077834),rt532,rt532,rt85,rt85,rt116,rt142],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt2,(217693885,1177856),rt0,(204500312,1252408),(184890698,1410768),(136333515,1958952),(207796737,1233781),(102615643,2642054),rt3,rt2,rt0,rt4,rt1,rt1,rt0,rt11,rt0,rt0,rt2,(80583892,3400149),(56006167,4955437),rt3,(163824895,1606171),(133944585,1994949),(138186066,1931037)] [rt297,rt297,rt297,rt297,rt297,rt297,rt1090,rt1090,(188517681,1380710),(188517681,1380710),rt2,rt601,rt601,rt601,(148827737,1777540),rt601,rt601,rt601,(148827737,1777540),rt601,(69806100,3946398),(115893204,2321818),(116174339,2316417),(133944585,1994949),(138186066,1931037)],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt277,rt0,rt2,rt2,rt278,rt193,rt2,(92649382,2942716),rt1,rt4,(168214599,1556011),rt0,rt2,rt1,rt1,rt3,rt1,rt0,rt0,(76784988,3579268),(53329372,5211201),(262666043,949341),(162237005,1624315),rt806,rt807] [rt17,rt17,rt17,rt17,rt17,rt17,rt799,rt799,(179507546,1455382),(179507546,1455382),(141714569,1877869),rt602,rt602,rt602,(141714569,1877869),rt602,rt602,rt602,(141714569,1877869),rt602,(66469742,4154194),rt902,(115048307,2338631),rt806,rt807],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt2,rt6,rt6,rt2,rt7,rt45,rt1,rt6,rt4,rt0,rt0,rt1,rt2,rt2,rt6,rt6,rt4,rt6,rt4,rt1159,rt916,rt1,rt259,rt116,rt78] [rt5,rt5,rt5,rt5,rt5,rt5,rt103,rt103,rt2,rt0,rt406,rt79,rt79,rt79,rt406,rt79,rt79,rt79,rt406,rt79,rt303,rt299,rt233,rt116,rt78],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt0,rt0,rt2,rt0,rt0,rt45,rt0,rt348,rt0,rt0,rt0,rt3,rt1,rt3,rt0,rt0,rt2,rt2,rt4,rt1159,rt916,rt3,rt259,rt106,rt78] [rt5,rt5,rt5,rt5,rt5,rt5,rt103,rt103,rt1,(203589074,1257557),rt406,rt79,rt79,rt79,rt406,rt79,rt79,rt79,rt406,rt79,rt303,rt299,rt233,rt106,rt78],
quote90 11937 104526228055 5346641856 143169817 1855940 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt2,rt1026,rt0,(123584919,2174045),rt0,rt3,rt2,rt11,rt0,rt3,rt1,rt0,rt1,rt0,rt0,(88576886,3083857),(61388419,4507936),(270406080,922127),(167017678,1569688),rt1126,rt1127] [rt91,rt91,rt91,rt91,rt91,rt91,(87858799,3108744),(87858799,3108744),(206634431,1240349),rt1,(163130241,1614108),rt533,rt533,rt533,(163130241,1614108),rt533,rt533,rt533,(163130241,1614108),rt533,rt533,(118063826,2280116),(118438461,2272919),rt1126,rt1127],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt4,rt0,rt0,rt0,rt0,rt4,rt0,rt348,rt0,rt7,rt2,rt2,rt1,rt2,rt4,rt0,rt0,rt0,rt6,rt1159,rt916,rt2,rt259,rt106,rt78] [rt5,rt5,rt5,rt5,rt5,rt5,rt103,rt103,rt1,rt2,rt7,rt79,rt79,rt79,rt4,rt79,rt79,rt79,rt4,rt79,rt303,rt299,rt233,rt106,rt78],
quote90 11937 104731503790 5171022827 145547129 1820118 0 0 0 0 0 0 [rt0,rt1,rt0,rt1,rt0,rt0,rt1,(125316541,2140777),rt1,rt1,(195493361,1322898),rt1,rt3,rt2,rt0,rt0,rt0,rt3,rt4,(89236940,3060982),(61845872,4472495),rt1,(167289041,1566587),rt1128,rt1129] [rt93,rt93,rt93,rt93,rt93,rt93,(89074407,3066615),(89074407,3066615),rt0,rt0,(164345850,1600218),rt534,rt534,rt534,(164345850,1600218),rt534,rt534,rt534,(164345850,1600218),rt534,rt534,(118243074,2276673),(118630895,2269222),rt1128,rt1129],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt0,rt2,rt4,rt4,rt8,rt114,rt7,rt6,rt4,rt1,rt2,rt7,rt1,rt4,rt6,rt7,rt7,rt2,rt0,(87835180,3109563),rt916,rt1,rt259,rt116,rt78] [rt5,rt5,rt5,rt5,rt5,rt5,rt800,rt800,rt4,rt4,rt4,rt303,rt303,rt303,rt406,rt303,rt303,rt303,rt406,rt303,rt303,(117862404,2283986),rt233,rt116,rt78],
quote90 11937 105908161765 5067415560 173944274 1501488 0 0 0 0 0 0 [rt4,rt4,rt4,rt6,rt0,(207327541,1236433),rt0,rt4,rt0,rt0,rt1,rt0,rt4,rt0,rt6,rt0,rt6,rt4,rt7,(97121324,2801425),(63628807,4346898),rt1,(168346689,1554501),rt810,rt811] [rt21,rt21,rt21,rt21,rt21,rt21,rt801,rt801,rt0,rt1,rt4,rt535,rt535,rt535,(169083724,1546079),rt535,rt535,rt535,(169083724,1546079),rt535,rt535,rt812,rt812,rt810,rt811],
quote90 11937 116789733939 2084315976 202924386 1261313 0 0 0 0 0 0 [rt0,rt0,rt3,rt1,rt1,rt1,rt0,(169374410,1542758),rt3,rt0,rt0,rt1,rt0,rt4,rt0,rt3,rt1,rt2,rt0,(106030763,2553773),(74074487,3712840),rt3,(174543127,1496525),rt1130,rt1131] [rt27,rt27,rt27,rt27,rt27,rt27,rt1092,rt1092,(249335943,999059),(249335943,999059),rt0,rt603,rt603,rt603,rt0,rt603,rt603,rt603,(196841506,1311725),rt603,(92326458,2953908),(122803696,2189054),(123775037,2170392),rt1130,rt1131],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt0,rt6,rt1,rt4,rt6,rt45,rt1,rt348,rt4,rt0,rt4,rt1,rt0,rt1,rt1,rt4,rt1,rt1,rt1,rt1159,rt916,rt0,rt259,rt106,rt78] [rt5,rt5,rt5,rt5,rt5,rt5,rt103,rt103,rt7,rt2,rt406,rt79,rt79,rt79,rt4,rt79,rt79,rt79,rt4,rt79,rt303,rt299,rt233,rt106,rt78],
quote90 11937 104921556735 5690248864 147177610 1796396 0 0 0 0 0 0 [rt0,rt2,rt0,rt1,rt2,rt0,(256171015,972177),(126504176,2117960),rt3,rt3,rt0,rt3,rt4,rt3,rt3,rt0,rt2,rt0,rt2,(89689638,3045293),(62159615,4450394),rt1,(167475156,1564460),rt1132,rt1133] [rt96,rt96,rt96,rt96,rt96,rt96,(89908133,3037720),(89908133,3037720),rt1,(209230289,1225681),(165179575,1590691),rt536,rt536,rt536,(165179575,1590691),rt536,rt536,rt536,(165179575,1590691),rt536,rt536,(118366011,2274311),(118762876,2266686),rt1132,rt1133],
quote90 11937 107627056160 3139329724 164689428 1596292 0 0 0 0 0 0 [rt11,rt1,rt11,rt4,rt3,rt556,rt2,(139259697,1914859),rt0,rt0,rt1,rt4,rt0,rt1,rt0,rt1,rt1,rt0,rt0,(94551743,2876786),(65931992,4187686),(274769800,906785),(169712952,1538889),rt816,rt817] [rt12,rt12,rt12,rt12,rt12,rt12,rt803,rt803,(221928170,1153930),(221928170,1153930),(175204083,1491047),rt604,rt604,rt604,rt2,rt604,rt604,rt604,(175204083,1491047),rt604,(82177650,3335108),rt903,(120349780,2236198),rt816,rt817],
quote90 11937 105311564238 2163425147 148804093 1777810 0 0 0 0 0 0 [rt3,rt1,rt3,rt3,rt165,rt4,rt3,(127688897,2095199),rt3,rt1,rt0,rt2,rt1,rt1,rt0,rt3,rt2,rt0,rt0,(90141226,3029642),(62803449,4405039),rt3,(167857082,1560096),rt818,rt819] [rt13,rt13,rt13,rt13,rt13,rt13,rt804,rt804,(211397442,1213435),(211397442,1213435),(166890463,1571141),rt605,rt605,rt605,(166890463,1571141),rt605,rt605,rt605,(166890463,1571141),rt605,(78278233,3508391),rt904,(119033713,2261483),rt818,rt819],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt1,rt0,rt1,rt2,rt1,rt0,rt0,(152326695,1737558),rt11,rt1,rt1,rt0,rt0,rt2,rt2,rt3,rt1,rt0,rt2,(99532575,2731483),(69465081,3967637),rt1,(171808800,1519186),rt820,rt821] [rt14,rt14,rt14,rt14,rt14,rt14,rt805,rt805,rt1,(233820606,1086730),rt0,rt606,rt606,rt606,(184592721,1413238),rt606,rt606,rt606,(184592721,1413238),rt606,(86581293,3155396),(121039013,2222957),(121836024,2207645),rt820,rt821]]
private theorem success : checkAll pk1_30_30_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201145536632020,41672141247569344,37028137207372864,49256808232508784,31860809249035260,45581495387609520,43788491917673696,51266853370446560⟩,⟨23201145281283692,38273961078107456,32603499617387464,44212463227152944,29000027231553716,41477054923224928,37537517647057296,46550693151670224⟩,⟨15838112619460500,30261602693610536,29285021113071564,36613633152348160,26939527614292960,34629861393435368,32708007004343272,39068010335845520⟩,⟨15838108029494588,28768640359127336,29285016523105652,35855052930246608,25250244848936524,33833839798259980,32708002414377360,38409689611566216⟩,⟨13442119763866790,27123843664854768,28062557557965292,34301550583203664,23448456968263556,32168701091155488,31594629384327748,36935759340922240⟩,⟨12471067361927494,27123843251691792,25138469585982624,32866008786370908,22311372781873500,31595421425003792,29416880294546332,35628217903779212⟩,⟨11073683352909244,24396968850226624,25138457065348032,31427911616336704,21272181022836380,29446837549987456,29087759257868376,34238101333680628⟩,⟨11073683068866984,24396968566184364,23380360067250924,30549043486530684,20422305932966860,29026014874298460,27716607392180812,33381680610831216⟩,⟨6347797037356854,23364735019652052,21622261393858168,29492809223300740,16931157116770812,27841551408381580,25646336861778188,32055787875865968⟩,⟨6347796441730642,21447332961232012,21622260798231956,28605986337033112,16931156521144600,26612210610883732,25646336266151976,31333595616680564⟩,⟨6347796313419410,21447332832920780,21622260669920724,28605986208721880,16931156392833368,26612210482572500,25646336137840744,31333595488369332⟩,⟨5837618483553829,19577853477176096,21622247740400016,27741321545825792,16815289932723574,25413590856226948,25646323208320036,30629445686878420⟩,⟨5837618059966789,19577853053589056,18991475774005280,25209215324094504,16002128661049888,24981313589747252,23790557377210500,29509810716401148⟩,⟨5837617686819037,12736536288445994,13729932315242132,19179056407933792,11936324047468896,18363960306928220,17897084236655954,22565398730088956⟩,⟨7545372028,5576557643631316,5849129632403567,11425679730662854,7409206852597788,13046442354770804,13258328939629328,18895564441802344⟩]
private theorem credit : claim92 pk1_30_30_0_0 mn introIndices startCap (flat92 52462899155663840) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_30_0_0 lg 52462899155663840 ≤ 92517114236249528 := by decide +kernel
theorem cert : Cert pk1_30_30_0_0 vx1 92517114236249528 := approve _ lg mn tickets _ success 52462899155663840 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_30_0_0 92517114236249528 ≤ 96419211411515304 := by decide +kernel
end pk1_30_30_0_0_v
namespace pk1_30_30_10_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![245743830275,66933793905,689230440,499090443],
vx0,
![910751331680,0,17282872285,0],
![0,93712670134,0,0],
vx0,
![0,0,0,1010982620],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,220925686871,2032430445,135000519],
![11206419688512,439136894792,177299760144,1776529836],
![0,618249869380,0,0],
![31297819838112,0,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883134037,96251993362,18379831423,466973288]
  | some i => match i.val with
    | 1 => ![339162358798,51041110505,8669966988,546763207]
    | 3 => ![693581342801,59423138920,14009949208,259446018]
    | 4 => ![554279421712,53828834459,11911107541,328445965]
    | 5 => ![1073148418901,92916292424,16168998030,534984794]
    | 7 => ![1082221329200,92916292424,16168998030,534984794]
    | 9 => ![1095743538785,93341961280,16669089367,523186242]
    | 10 => ![1073148418901,92916292424,16168998026,534984794]
    | 12 => ![1096516794200,93356523312,16680979703,522782538]
    | 13 => ![1152087076001,92916302434,16578821642,534984794]
    | 15 => ![1325810515421,96675878574,18616333363,460707708]
    | 16 => ![1638574411200,106037252694,22985812330,368005308]
    | 17 => ![1117025995777,92969518896,16211566288,533509530]
    | 18 => ![1170801166200,95050003504,17640319507,488423554]
    | 23 => ![1216805411200,96176609410,18333458455,468317920]
    | 24 => ![1060648871891,92680814480,15980669008,541511698]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt372,rt0,rt373,rt374,rt375,(119193183,2258419),(58860802,4707892),rt0,rt1,(138238780,1930243),rt1,rt0,rt3,(221639058,1155564),rt2,rt4,rt2,(237330306,1066899),(63101908,4384015),(33239771,8441152),rt1,rt544,rt81,rt58] [rt31,rt31,rt31,rt31,rt31,rt31,(42192205,6619902),(42192205,6619902),(147589764,1791686),(147589764,1791686),rt798,rt210,rt210,rt210,rt798,rt210,rt210,rt210,rt798,rt210,rt210,rt234,rt234,rt81,rt58],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,rt1,rt0,rt723,rt376,rt4,(185942961,1402048),(91823655,2971334),rt3,rt0,(165764462,1584008),rt1,rt0,rt4,rt4,rt3,rt1,rt0,rt0,(75666572,3632354),(39996268,6993296),rt1,rt996,rt311,rt312] [rt32,rt32,rt32,rt32,rt32,rt32,(60146553,4606178),(60146553,4606178),(177589664,1471276),(177589664,1471276),(106283905,2547734),rt607,rt607,rt607,(106283905,2547734),rt607,rt607,rt607,(106283905,2547734),rt607,(65588479,4209081),rt435,rt435,rt311,rt312],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt1,rt0,rt563,rt2,rt2,rt378,rt2,(78867842,3480405),rt3,rt4,(154945690,1707632),rt2,rt0,rt0,rt4,rt3,rt0,rt1,rt0,(70728121,3895627),(37340675,7499761),rt1,rt997,rt313,rt314] [rt33,rt33,rt33,rt33,rt33,rt33,(53089725,5234673),(53089725,5234673),(165798418,1583620),(165798418,1583620),(99227077,2740344),rt608,rt608,rt608,(99227077,2740344),rt608,rt608,rt608,(99227077,2740344),rt608,(61233666,4520178),rt436,rt436,rt313,rt314],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt4,rt6,rt4,rt4,rt4,rt82,rt2,(104063087,2600718),rt2,rt2,rt4,rt0,rt7,rt0,rt8,rt2,rt8,rt2,rt4,(80331955,3410911),(42505022,6571784),rt0,rt912,rt194,rt195] [rt5,rt5,rt5,rt5,rt5,rt5,rt1160,rt1160,rt0,rt0,rt852,rt138,rt138,rt138,rt852,rt138,rt138,rt138,rt852,rt138,(69702497,3952850),rt302,rt302,rt194,rt195],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt1,(244984765,1023646),rt0,rt82,rt0,(104063087,2600718),rt2,rt2,(175985018,1484575),rt3,rt2,rt11,rt1,rt0,rt2,rt0,rt1,(80331955,3410911),(42677982,6545178),(246166757,1016967),(152046138,1740764),rt468,rt469] [rt5,rt5,rt5,rt5,rt5,rt5,(67272794,4104178),(67272794,4104178),(189496892,1372594),(189496892,1372594),(113410146,2377715),rt138,rt138,rt138,(113410146,2377715),rt138,rt138,rt138,(113410146,2377715),rt138,(69986128,3936157),rt842,rt842,rt468,rt469],
quote90 11937 93341173266 5754526058 133627255 1999731 0 0 0 0 0 0 [rt3,rt1,rt1,rt0,rt1,rt887,rt0,(107150069,2527069),rt0,rt3,rt0,rt3,rt1,rt1,rt1,rt1,rt1,rt0,rt3,(81508640,3362410),(42935767,6505525),rt1,(152199058,1739017),rt470,rt471] [rt70,rt70,rt70,rt70,rt70,rt70,(67957817,4061513),(67957817,4061513),rt4,rt2,(114095169,2361372),rt537,rt537,rt537,(114095169,2361372),rt537,rt537,rt537,(114095169,2361372),rt537,rt537,rt843,rt843,rt470,rt471],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt6,rt1,rt0,(244984765,1023646),rt4,rt7,rt2,(104063087,2600718),rt0,rt4,rt2,rt6,rt1,rt2,rt0,rt1,rt1,rt0,rt0,(80331955,3410911),(42505022,6571784),rt0,rt912,rt194,rt195] [rt5,rt5,rt5,rt5,rt5,rt5,rt1160,rt1160,rt0,rt4,rt852,rt138,rt138,rt138,rt852,rt138,rt138,rt138,rt852,rt138,(69702497,3952850),rt302,rt302,rt194,rt195],
quote90 11937 93355737041 5603345424 133721533 1998310 0 0 0 0 0 0 [rt0,rt2,rt2,rt2,rt0,rt4,rt0,(107223467,2525318),rt2,rt2,(178624099,1462703),rt0,rt3,rt2,rt4,rt2,rt0,rt3,rt2,(81536618,3361269),(42950505,6503258),rt1,(152207800,1738917),rt472,rt473] [rt71,rt71,rt71,rt71,rt71,rt71,(67996980,4059074),(67996980,4059074),(190706935,1362566),rt2,(114134332,2360437),rt538,rt538,rt538,(114134332,2360437),rt538,rt538,rt538,(114134332,2360437),rt538,rt538,rt844,rt844,rt472,rt473],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt1,rt6,rt6,rt7,rt7,rt114,rt8,(106592862,2540363),rt4,rt1,rt8,rt0,rt2,rt7,rt0,rt6,rt4,rt0,rt1,(81296246,3371078),(44009878,6341251),rt1,(152836226,1731736),rt845,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,(70812100,3891040),(70812100,3891040),rt6,rt7,(116949452,2301526),rt609,rt609,rt609,(116949452,2301526),rt609,rt609,rt609,(116949452,2301526),rt609,(72170257,3816854),rt846,rt846,rt845,rt58],
quote90 11937 96675090540 5423224984 157765465 1675411 0 0 0 0 0 0 [rt6,rt8,rt4,rt6,rt2,rt0,rt0,rt7,rt0,rt3,rt0,rt1,rt8,rt0,rt6,rt3,rt4,rt4,rt2,(86090391,3175429),(47321671,5889679),rt1,(154800801,1709287),(133924399,1995253),(138280405,1929616)] [rt35,rt35,rt35,rt35,rt35,rt35,(79612679,3445051),(79612679,3445051),rt1,rt4,(125750031,2132448),rt610,rt610,rt610,(125750031,2132448),rt610,rt610,rt610,(125750031,2132448),rt610,(77601151,3540529),(109775018,2464442),(109775018,2464442),(133924399,1995253),(138280405,1929616)],
quote90 11937 106036462498 2725698462 194794948 1328686 0 0 0 0 0 0 [rt1,rt0,rt11,rt1,rt1,rt0,rt3,(146142186,1811152),rt3,rt2,rt1,rt2,rt1,rt1,rt0,rt3,rt0,rt0,rt0,(96371518,2823174),(53284073,5215638),(256353016,971537),(158337732,1668872),rt1135,rt1136] [rt4,rt4,rt4,rt4,rt4,rt4,(95456841,2849706),(95456841,2849706),rt1,rt1,(141594193,1879682),rt611,rt611,rt611,(141594193,1879682),rt611,rt611,rt611,(141594193,1879682),rt611,(87378685,3125383),rt1137,rt1137,rt1135,rt1136],
quote90 11937 92968732992 6110360623 136222679 1960622 0 0 0 0 0 0 [rt2,rt8,rt1,rt2,rt6,(163753131,1606991),rt2,(104325853,2594449),rt6,rt1,rt2,rt0,rt0,rt0,rt0,rt4,rt0,rt1,rt0,(80432116,3406343),(43341488,6443116),rt2,(152439733,1736267),(133302850,2004619),(137855182,1936023)] [rt853,rt853,rt853,rt853,rt853,rt853,(69035957,3994364),(69035957,3994364),rt6,rt8,rt6,rt612,rt612,rt612,rt6,rt612,rt612,rt612,rt6,rt612,(71074188,3876724),(108100697,2504389),(108100697,2504389),(133302850,2004619),(137855182,1936023)],
quote90 11937 95049213025 6018009028 142780619 1861805 0 0 0 0 0 0 [rt1,rt3,rt1,rt3,rt0,rt0,rt1,(113145317,2384033),rt11,rt3,rt0,rt1,rt0,rt11,rt3,rt0,rt2,rt1,rt4,(83793888,3269150),(44366635,6290719),(247788566,1007803),(153047856,1729318),rt737,rt738] [rt100,rt100,rt100,rt100,rt100,rt100,(71760126,3839257),(71760126,3839257),(196994772,1310455),(196994772,1310455),(117897478,2283312),rt613,rt613,rt613,(117897478,2283312),rt613,rt613,rt613,(117897478,2283312),rt613,(72755290,3784898),rt1139,rt1139,rt737,rt738],
quote90 11937 96175826468 3770486125 148390884 1782532 0 0 0 0 0 0 [rt3,rt2,rt3,rt1,rt3,rt2,(237783563,1064337),(117423953,2292410),rt3,rt1,(187142030,1392110),rt1,rt0,rt1,rt2,rt3,rt0,rt2,rt1,(85424803,3202592),(45243640,6166498),rt1,(153568101,1723373),rt740,rt741] [rt30,rt30,rt30,rt30,rt30,rt30,(74090632,3711958),(74090632,3711958),(200888811,1278183),(200888811,1278183),(120227984,2238538),rt614,rt614,rt614,(120227984,2238538),rt614,rt614,rt614,(120227984,2238538),rt614,(74193460,3706342),rt1140,rt1140,rt740,rt741],
quote90 11937 92680032258 2986384416 129347411 2064221 0 0 0 0 0 0 [rt1,rt3,rt3,rt1,rt664,rt656,(208373696,1230521),(102900562,2633789),rt3,rt1,(175014250,1492620),rt1,rt2,rt3,rt0,rt3,rt2,rt0,rt2,(79888828,3431944),(42266736,6608437),(245771789,1019199),(151802184,1743552),rt742,rt743] [rt44,rt44,rt44,rt44,rt44,rt44,(66179969,4172241),(66179969,4172241),(187670893,1387727),(187670893,1387727),(112317321,2403788),rt615,rt615,rt615,(112317321,2403788),rt615,rt615,rt615,(112317321,2403788),rt615,(69311739,3977188),rt1141,rt1141,rt742,rt743],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt0,rt4,rt3,rt0,rt0,rt699,rt2,(117710206,2286910),rt3,rt4,(187381066,1390129),rt0,rt0,rt2,rt0,rt1,rt0,rt2,rt1,(85533916,3198139),(45302314,6158187),(248687207,1002725),(153602907,1722975),rt477,rt478] [rt19,rt19,rt19,rt19,rt19,rt19,(74246550,3703442),(74246550,3703442),(201149334,1276024),(201149334,1276024),(120383902,2235543),rt616,rt616,rt616,(120383902,2235543),rt616,rt616,rt616,(120383902,2235543),rt616,(74289678,3701086),rt848,rt848,rt477,rt478]]
private theorem success : checkAll pk1_30_30_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541502787616208,34012498498553536,29368494458357048,41597165483492968,24201166500019444,37921852638593704,36128849168657888,43607210621430736⟩,⟨15541501521919908,30614317318743660,24943855858023680,36552819467789168,21340383472189932,33817411163861144,29877873887693512,38891049392306448⟩,⟨11210356795343088,23624093674394992,21625377662935968,28953989702212560,19330104201986420,26970217943299772,25048363554207672,31408366885709912⟩,⟨11210355842875760,22339162062517028,21625376710468640,28195413117609588,18926051853762420,26179398200064920,25048362601740344,30750049798929200⟩,⟨9013086996151846,20923558721953472,20678554864959976,26774589369462500,17382711124427630,24814596085840836,24067775984744304,29303905394234416⟩,⟨9013086768164446,20923558493966072,18345461063210952,25604383011973292,16431617245499800,24372432521048056,22232433043615996,28087672816773408⟩,⟨6688214242819459,18707034737618984,18345460071979412,24253506411442928,15521995138985780,22572531739584332,21933434207737912,26786903183121572⟩,⟨6688213484524059,18707033979323584,16888303585038996,23560196693919536,14785845972676522,22250406231125152,20778361900781036,26035113552678636⟩,⟨1788362757552181,17631670249776508,15431146247587436,22703013070715880,11539273304356484,21276037105896384,18973282997757712,24886432814498408⟩,⟨1788362538712233,15846508623361990,15431146028747488,21883647576030476,11539273085516536,20178936740404052,18973282778917764,24220162193772184⟩,⟨1788362292784969,15846508377434726,15431145782820224,21883647330103212,11539272839589272,20178936494476788,18973282532990500,24220161947844920⟩,⟨1788361535246529,14105975247511078,15431145025281784,21084765428615452,11539272082050832,19109263093952272,18973281775452060,23570547548467360⟩,⟨1788359866219281,14105973578483830,13157346107915326,19921632062737472,10816980742889932,18738647510373828,17395246462491822,22611786143864132⟩,⟨1788359444414385,9062892180280766,8609751189432011,13916474306900326,7205531970416775,12922370462806532,12302264327480508,16656845431159506⟩,⟨1625554484,4824751324578402,3816175660641505,8640925359665423,4790484004924753,9666991308968320,8606658040011775,13483165344055340⟩]
private theorem credit : claim92 pk1_30_30_10_0 mn introIndices startCap (flat92 44803260840142576) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_30_10_0 lg 44803260840142576 ≤ 81365311109254748 := by decide +kernel
theorem cert : Cert pk1_30_30_10_0 vx1 81365311109254748 := approve _ lg mn tickets _ success 44803260840142576 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_30_10_0 81365311109254748 ≤ 85066520696696744 := by decide +kernel
end pk1_30_30_10_0_v
namespace pk1_30_30_12_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx31,
vx0,
![821471684109,11473271447,6687256894,0],
![0,0,6345033426,0],
![0,124243000489,0,0],
![0,0,0,1509080648],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,666672412557,5333411803,146191221],
![11347281053684,0,134062317618,1462743885],
vx0,
![31297819838112,625295959041,42103017116,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732044435,111149056318,21550214650,395586230]
  | some i => match i.val with
    | 1 => ![339162358799,51041096714,8669966981,546762990]
    | 3 => ![707907740802,60094764567,13765911918,254188806]
    | 4 => ![598187407802,55423529064,11628541545,303476355]
    | 5 => vx21
    | 7 => vx21
    | 9 => ![1443199389865,108294975231,19104550560,526722392]
    | 10 => vx21
    | 12 => ![1461010029055,108732018129,19378493208,521390437]
    | 13 => ![1415604036874,104247132984,16578821775,534985592]
    | 15 => ![1553827015456,111009628409,20749826175,493597602]
    | 16 => ![2128523035539,118304173061,24311944550,348022850]
    | 17 => vx21
    | 18 => ![1449379126135,107473763785,18536560088,524872562]
    | 23 => ![1701400406874,108868682445,19433361050,449409827]
    | 24 => ![1537289548874,106249914901,17558891350,498549262]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,rt189,rt781,rt190,rt191,rt192,rt1067,rt1068,rt0,rt1,rt1069,rt1,(210698870,1217382),rt1,(203733637,1256740),rt3,rt4,rt2,rt1,rt1070,rt1071,rt874,rt544,rt81,rt58] [rt9,rt9,rt9,rt9,rt9,rt9,rt483,rt483,rt1072,rt1072,rt288,rt65,rt65,rt65,rt288,rt65,rt65,rt65,rt288,rt65,rt65,rt234,rt234,rt81,rt58],
quote90 11937 60093978491 8067331922 236442075 1071918 206990518 1238337 146261895 1809348 119659832 2249454 [rt0,(226126722,1130206),rt1,(212422069,1207645),(192052834,1351412),rt4,(208942818,1227305),(103181609,2625637),rt1,rt1,(153338723,1725994),rt3,rt2,rt3,rt0,rt0,rt2,rt2,rt1,(69994588,3935695),(37584057,7449243),(243853498,1030038),(150617342,1757091),rt1073,rt1074] [rt294,rt294,rt294,rt294,rt294,rt294,rt1075,rt1075,rt1076,rt1076,rt782,rt250,rt250,rt250,rt782,rt250,rt250,rt250,rt782,rt250,(61632779,4488605),(106808371,2535221),(106808371,2535221),rt1073,rt1074],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt277,rt0,rt0,rt0,rt278,rt193,rt2,(89987966,3034953),rt2,rt1,(142321350,1868725),rt3,rt2,rt1,rt0,rt2,(181646997,1437651),rt0,rt1,(64965481,4252737),(35492392,7897063),rt1,(149376554,1771269),rt329,rt330] [rt17,rt17,rt17,rt17,rt17,rt17,rt783,rt783,rt1077,rt1077,rt784,rt251,rt251,rt251,rt784,rt251,rt251,rt251,rt784,rt251,(58202731,4761535),rt1150,rt1150,rt329,rt330],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt2,rt8,rt6,rt6,rt7,rt45,rt1,rt229,rt8,rt0,rt4,rt0,rt6,rt2,rt6,rt6,rt7,rt6,rt0,rt289,rt346,rt1,rt354,rt34,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt24,rt24,rt252,rt252,rt75,rt23,rt23,rt23,rt75,rt23,rt23,rt23,rt4,rt23,rt347,rt144,rt144,rt34,rt39],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt0,rt0,rt0,rt2,rt0,rt2,rt0,rt229,rt0,rt2,rt567,rt11,rt2,rt2,rt0,rt0,rt1,rt0,rt2,rt289,rt346,(248715744,1002564),rt354,rt34,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt24,rt24,rt252,rt252,rt75,rt23,rt23,rt23,rt75,rt23,rt23,rt23,rt75,rt23,rt347,rt144,rt144,rt34,rt39],
quote90 11937 108294181864 5209236285 161902900 1628133 0 0 0 0 0 0 [rt3,rt0,rt0,rt0,rt4,rt761,rt4,(134568588,1985546),rt4,rt0,rt4,rt1,rt1,rt0,rt3,rt2,rt1,rt0,rt3,(81958565,3344049),(43172771,6469069),(249220988,999709),(153932599,1719208),rt331,rt332] [rt59,rt59,rt59,rt59,rt59,rt59,rt1078,rt1078,rt1079,rt1079,rt1080,rt208,rt208,rt208,rt1080,rt208,rt208,rt208,rt4,rt208,rt208,rt1151,rt1151,rt331,rt332],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt4,rt0,rt0,rt1,rt1,rt7,rt0,rt229,rt0,rt2,rt567,rt2,rt0,rt0,rt0,rt2,rt1,rt1,rt0,rt289,rt346,rt0,rt354,rt34,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt24,rt24,rt252,rt252,rt75,rt23,rt23,rt23,rt4,rt23,rt23,rt23,rt4,rt23,rt347,rt144,rt144,rt34,rt39],
quote90 11937 108731234298 5019017787 164224448 1601605 0 0 0 0 0 0 [rt2,rt0,rt4,rt0,rt0,rt2,rt1,(136259592,1960066),rt2,rt0,(180960543,1443340),rt1,rt1,rt1,rt2,rt1,rt1,rt3,rt1,(82603136,3317744),(43512308,6416841),(249547085,997866),(154134015,1716907),rt333,rt334] [rt60,rt60,rt60,rt60,rt60,rt60,rt1081,rt1081,rt1082,rt1082,rt2,rt209,rt209,rt209,rt4,rt209,rt209,rt209,rt2,rt209,rt209,rt1152,rt1152,rt333,rt334],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt2,rt4,rt0,rt2,rt2,rt2,rt7,(118977669,2262559),rt6,rt2,rt6,rt6,rt2,rt6,rt0,rt4,rt8,rt1,rt1,(76015674,3615783),rt346,rt2,rt354,rt34,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt24,rt24,rt4,rt7,rt4,rt253,rt253,rt253,rt895,rt253,rt253,rt253,rt895,rt253,rt347,rt144,rt144,rt34,rt39],
quote90 11937 111008845332 4870853524 175845913 1485728 0 0 0 0 0 0 [rt7,rt10,rt6,rt6,rt2,rt0,rt0,rt8,rt0,rt0,rt4,rt0,rt6,rt0,rt2,rt2,rt6,rt4,rt8,(85829802,3186064),(45281734,6161102),rt3,(155183648,1704913),rt1083,rt1084] [rt295,rt295,rt295,rt295,rt295,rt295,rt1085,rt1085,(152419063,1736503),(152419063,1736503),rt1086,rt254,rt254,rt254,rt1086,rt254,rt254,rt254,rt1086,rt254,(74255929,3702929),(110046509,2457965),(110046509,2457965),rt1083,rt1084],
quote90 11937 118303384487 1994033781 202924386 1261313 0 0 0 0 0 0 [rt1,rt1,rt3,rt4,rt0,rt1,rt1,(166712994,1573169),rt2,rt0,rt0,rt1,rt1,rt1,rt0,rt1,rt2,rt1,rt1,(94211257,2888586),(56237507,4935016),(261768569,952496),(161682676,1630650),rt335,rt336] [rt27,rt27,rt27,rt27,rt27,rt27,rt785,rt785,(189296374,1374256),rt0,rt786,rt255,rt255,rt255,rt786,rt255,rt255,rt255,rt786,rt255,(92221917,2957531),rt1153,rt1153,rt335,rt336],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt0,rt4,rt0,rt4,rt4,rt2,rt2,rt229,rt4,rt2,rt7,rt4,rt0,rt0,rt1,rt4,rt1,rt0,rt0,rt289,rt346,rt0,rt354,rt34,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt24,rt24,rt7,rt252,rt75,rt23,rt23,rt23,rt75,rt23,rt23,rt23,rt75,rt23,rt347,rt144,rt144,rt34,rt39],
quote90 11937 107472969662 5605542381 157089421 1683136 0 0 0 0 0 0 [rt0,rt2,rt2,rt3,rt1,(187237918,1391316),rt0,(131062473,2038378),rt1,rt3,rt4,rt0,rt1,rt2,rt3,rt1,rt2,rt0,rt3,(80622117,3398589),(43290579,6450947),rt0,(154002484,1718410),(133714243,1998420),(138136630,1931782)] [rt854,rt854,rt854,rt854,rt854,rt854,(93947406,2897731),(93947406,2897731),(145716802,1817562),(145716802,1817562),(151612408,1745720),rt617,rt617,rt617,(151612408,1745720),rt617,rt617,rt617,(151612408,1745720),rt617,(70990704,3881285),(109208901,2477949),(109208901,2477949),(133714243,1998420),(138136630,1931782)],
quote90 11937 108867894480 3070938549 164689428 1596292 0 0 0 0 0 0 [rt3,rt0,rt3,rt1,rt3,rt0,rt1,(136598281,1954962),rt4,rt0,rt2,rt11,rt2,rt0,rt1,rt1,rt2,rt1,rt4,(82732237,3312476),(48095012,5791564),rt3,(156852501,1685843),rt337,rt338] [rt12,rt12,rt12,rt12,rt12,rt12,rt787,rt787,rt1087,rt1087,rt788,rt256,rt256,rt256,rt788,rt256,rt256,rt256,rt788,rt256,(78869324,3480335),rt1154,rt1154,rt337,rt338],
quote90 11937 106249127050 2102341819 148804093 1777810 0 0 0 0 0 0 [rt3,rt1,rt3,rt1,rt1,rt557,rt3,(125027481,2146330),rt1,rt3,(171581152,1521072),rt3,rt0,rt1,rt1,rt0,rt0,rt1,rt1,(78321720,3506327),(44966468,6205757),rt3,(154996631,1707050),rt339,rt340] [rt13,rt13,rt13,rt13,rt13,rt13,rt789,rt789,rt1088,rt1088,rt790,rt257,rt257,rt257,rt790,rt257,rt257,rt257,rt790,rt257,(73738936,3731169),rt1155,rt1155,rt339,rt340],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt3,rt2,rt0,rt1,rt0,rt0,rt2,(149665279,1767970),rt2,rt0,rt0,rt11,rt1,rt11,rt2,rt0,rt2,rt2,rt1,(87713069,3113795),(51628101,5387818),rt3,(158948350,1661894),rt341,rt342] [rt14,rt14,rt14,rt14,rt14,rt14,rt791,rt791,rt0,(173781037,1502841),rt792,rt258,rt258,rt258,rt792,rt258,rt258,rt258,rt792,rt258,(84663113,3233677),rt1156,rt1156,rt341,rt342]]
private theorem success : checkAll pk1_30_30_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201117272392316,41672112983329648,37028108943133152,49256779968269088,31860780984795556,45581467123369808,43788463653434000,51266825106206848⟩,⟨23201116157695428,38273931954519184,32603470493799204,44212434103564688,28999998107965452,41477025799636672,37537488523469024,46550664028081952⟩,⟨22185809085280788,29528665931393764,29284992000774420,36613604040051016,26939498501995820,34629832281138224,32707977892046128,39067981223548376⟩,⟨15838080248208406,28768612577841152,29284988741819468,35855025148960424,25250217067650340,33833812016973796,32707974633091176,38409661830280032⟩,⟨13442101248908390,27123825149896368,28062539043006888,34301532068245260,23448438453305156,32168682576197048,31594610869369348,36935740825963840⟩,⟨12471048749174214,27123824638938468,25138450973229284,32865990173617584,22311354169120352,31595402812250436,29416861681793000,35628199291025888⟩,⟨11073673766155746,24396959263473132,25138447478594516,31427902029583196,21272171436082876,29446827963233960,29087749671114868,34238091746927124⟩,⟨11073673532966506,24396959030283892,23380350531350428,30549033950630200,20422296397066376,29026005338397984,27716597856280296,33381671074930736⟩,⟨6347785498924582,23364723481219780,21622249855425884,29492797684868460,16931145578338554,27841539869949308,25646325323345872,32055776337433680⟩,⟨6347785385133326,21447321904634700,21622249741634628,28605975280435788,16931145464547298,26612199554286416,25646325209554616,31333584560083240⟩,⟨6347785256121038,21447321775622412,21622249612622340,28605975151423500,16931145335535010,26612199425274128,25646325080542328,31333584431070952⟩,⟨5837616886573763,19577851880196040,21622246143419948,27741319948845724,16815288335743510,25413589259246896,25646321611339936,30629444089898348⟩,⟨5837612697759571,19577847691381848,18991470411798056,25209209961887252,16002123298842670,24981308227540048,23790552015003252,29509805354193924⟩,⟨1391311471975227,13952316356785510,13729926985351966,19179051078043620,11936318717578734,18363954977038068,17897078906765784,22565393400198780⟩,⟨2232690760,5576552330950048,5849124319722299,11425674417981586,7409201539916520,13046437042089536,13258323626948060,18895559129121076⟩]
private theorem credit : claim92 pk1_30_30_12_0 mn introIndices startCap (flat92 52462871044402496) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_30_12_0 lg 52462871044402496 ≤ 89806059179657416 := by decide +kernel
theorem cert : Cert pk1_30_30_12_0 vx1 89806059179657416 := approve _ lg mn tickets _ success 52462871044402496 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_30_12_0 89806059179657416 ≤ 93708156354923192 := by decide +kernel
end pk1_30_30_12_0_v
namespace pk1_30_30_14_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![163780746368,25744240805,2484131640,257139819],
vx0,
![851853050415,11134886716,12818290557,0],
![0,2629225087,0,0],
![0,128066496038,503124580,0],
![0,0,0,1477821904],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,653134197055,956874325,146191221],
![11347281053685,0,136918707020,1540450473],
![0,0,43623165193,0],
![31297819838112,618249869380,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883134036,96251993362,18379831423,466973289]
  | some i => match i.val with
    | 1 => ![339162358797,51041096288,8669966989,546762984]
    | 3 => ![693581342800,59423138920,14009949240,259446018]
    | 4 => ![554279421711,53828834459,11911107575,328445965]
    | 5 => ![1073148418900,92916292424,16168998161,534984794]
    | 7 => ![1082221329199,92916292424,16168998161,534984794]
    | 9 => ![1095743538784,93341961280,16669089367,523186242]
    | 10 => ![1073148418900,92916292424,16168998161,534984794]
    | 12 => ![1096516794199,93356523312,16680979599,522782538]
    | 13 => ![1152087192199,92916302435,16578821874,534984794]
    | 15 => ![1267208328640,97613266400,19107784800,452803779]
    | 16 => ![1560530147329,107380076116,23512316383,364974414]
    | 17 => ![1108724527199,93155995470,16360709711,528340588]
    | 18 => ![1165467924199,94919395226,17741501275,490754464]
    | 23 => ![1216365475199,96165844210,18340626218,468510338]
    | 24 => ![1060302598199,92674299710,15985825549,541692724]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt719,rt372,rt883,rt373,rt374,rt375,(141629448,1879151),(69940439,3938653),rt0,rt0,rt1069,rt3,rt0,rt3,rt4,rt1,(162182690,1624936),rt1,rt1,rt1070,rt1071,rt874,rt544,rt81,rt58] [rt31,rt31,rt31,rt31,rt31,rt31,rt9,rt9,rt4,(135666506,1969003),rt288,rt65,rt65,rt65,rt288,rt65,rt65,rt65,rt288,rt65,rt65,rt234,rt234,rt81,rt58],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,rt1,rt0,rt1,rt376,rt467,(208379226,1230490),(102903292,2633710),rt2,rt2,(154596648,1711620),rt11,rt1,rt11,rt0,rt0,rt2,rt0,rt1,(70568793,3904330),(37310944,7505932),rt1,rt996,rt311,rt312] [rt32,rt32,rt32,rt32,rt32,rt32,(73762507,3729881),(73762507,3729881),(165666406,1585128),(165666406,1585128),(130670511,2044284),rt618,rt618,rt618,(130670511,2044284),rt618,rt618,rt618,(130670511,2044284),rt618,(61184910,4524036),rt435,rt435,rt311,rt312],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt562,(194957503,1327339),rt563,rt2,rt823,rt378,rt2,(89947480,3036356),rt2,rt0,(143777876,1846778),rt1,rt1,rt3,rt2,rt0,(183505984,1422244),rt2,rt0,(65630342,4206473),(34655351,8091655),(241040722,1045932),rt997,rt313,rt314] [rt33,rt33,rt33,rt33,rt33,rt33,(64475597,4287246),(64475597,4287246),rt4,rt4,(121370086,2216596),rt619,rt619,rt619,(121370086,2216596),rt619,rt619,rt619,(121370086,2216596),rt619,(56830097,4882705),rt436,rt436,rt313,rt314],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt2,rt7,rt4,rt4,rt7,rt2,rt4,(115142724,2336379),rt6,rt1,(164817204,1594832),rt1,rt6,rt0,rt6,rt7,rt4,rt4,rt4,(75234177,3652877),(39819698,7025024),rt1,rt912,rt194,rt195] [rt5,rt5,rt5,rt5,rt5,rt5,rt855,rt855,rt0,rt0,rt917,rt139,rt139,rt139,rt917,rt139,rt139,rt139,rt917,rt139,(65298928,4229247),rt302,rt302,rt194,rt195],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt1,rt4,rt2,rt1,rt0,rt4,rt0,(115142724,2336379),rt2,rt0,(164817204,1594832),rt1,rt0,rt0,rt4,rt2,rt4,rt2,rt1,(75234177,3652877),(39992658,6993945),(246166757,1016967),(152046138,1740764),rt468,rt469] [rt5,rt5,rt5,rt5,rt5,rt5,rt855,rt855,rt0,rt2,(140062419,1902764),rt139,rt139,rt139,(140062419,1902764),rt139,rt139,rt139,(140062419,1902764),rt139,(65582559,4209449),rt842,rt842,rt468,rt469],
quote90 11937 93341173266 5754526058 133627255 1999731 0 0 0 0 0 0 [rt3,rt1,rt2,rt4,rt0,rt887,rt1,(118229706,2276929),rt4,rt1,(167394993,1565376),rt2,rt1,rt4,rt1,rt4,(213648883,1200713),rt0,rt1,(76410862,3597026),(40250443,6947624),(246414338,1015568),(152199058,1739017),rt470,rt471] [rt70,rt70,rt70,rt70,rt70,rt70,(84091616,3256999),(84091616,3256999),(178718240,1461923),rt2,(140965234,1889160),rt539,rt539,rt539,(140965234,1889160),rt539,rt539,rt539,(140965234,1889160),rt539,rt539,rt843,rt843,rt470,rt471],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt4,rt1,rt4,rt1,rt0,rt2,rt0,(115142724,2336379),rt1,rt2,(164817204,1594832),rt6,rt1,rt1,rt4,rt0,rt0,rt0,rt1,(75234177,3652877),(39819698,7025024),rt1,rt2,rt194,rt195] [rt5,rt5,rt5,rt5,rt5,rt5,rt855,rt855,rt0,(176805664,1477774),rt917,rt139,rt139,rt139,rt917,rt139,rt139,rt139,rt6,rt139,(65298928,4229247),rt302,rt302,rt194,rt195],
quote90 11937 93355737041 5603345424 133721533 1998310 0 0 0 0 0 0 [rt0,rt2,rt4,rt2,rt0,(168494682,1552810),rt1,(118303104,2275519),rt1,rt2,(167456284,1564676),rt2,rt1,rt1,rt2,rt0,rt1,rt3,rt2,(76438839,3595698),(40265181,6944976),rt1,(152207800,1738917),rt472,rt473] [rt71,rt71,rt71,rt71,rt71,rt71,(84143230,3254893),(84143230,3254893),rt2,rt0,(141016848,1888382),rt540,rt540,rt540,rt4,rt540,rt540,rt540,(141016848,1888382),rt540,rt540,rt844,rt844,rt472,rt473],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt2,rt7,rt8,rt4,rt7,rt4,rt4,rt6,rt6,rt1,rt6,rt6,rt1,rt6,rt4,rt8,rt6,rt2,rt2,(76198468,3607107),(41324554,6764370),rt2,(152836226,1731736),rt845,rt1134] [rt5,rt5,rt5,rt5,rt5,rt5,(84349284,3246484),(84349284,3246484),rt4,rt2,(143293598,1854075),rt620,rt620,rt620,(143293598,1854075),rt620,rt620,rt620,rt4,rt620,(67766688,4073417),rt846,rt846,rt845,rt1134],
quote90 11937 97612480889 5387101324 154537584 1712295 0 0 0 0 0 0 [rt2,rt4,rt7,rt4,rt0,rt2,rt2,rt6,rt1,rt2,rt0,rt0,rt4,rt1,rt4,rt2,rt6,rt6,rt6,(82148969,3336279),(43519177,6415784),rt1,(154138089,1716860),(133749941,1997882),(138161052,1931414)] [rt856,rt856,rt856,rt856,rt856,rt856,(95539386,2847311),(95539386,2847311),rt4,rt2,(152413004,1736572),rt621,rt621,rt621,(152413004,1736572),rt621,rt621,rt621,(152413004,1736572),rt621,(71365573,3860808),(109305064,2475655),(109305064,2475655),(133749941,1997882),(138161052,1931414)],
quote90 11937 107379293553 2645604853 190308552 1365868 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt3,rt0,rt3,(160471848,1644485),rt0,rt1,rt2,rt3,rt1,rt1,rt2,rt2,rt2,rt2,rt0,(92512572,2947458),(49110948,5670882),rt3,(157455160,1678956),(134623156,1984724),(138758449,1922412)] [rt857,rt857,rt857,rt857,rt857,rt857,(115028463,2339105),(115028463,2339105),rt1,rt2,(171996523,1517630),rt622,rt622,rt622,(171996523,1517630),rt622,rt622,rt622,(171996523,1517630),rt622,(80535323,3402132),(111657323,2419534),(111657323,2419534),(134623156,1984724),(138758449,1922412)],
quote90 11937 93155213694 6104213960 135210282 1975877 0 0 0 0 0 0 [rt4,rt4,rt2,rt7,rt6,rt873,rt0,(116326129,2313501),rt6,rt0,rt2,rt1,rt1,rt0,rt0,rt4,rt0,rt2,rt1,(75685263,3631466),(40497904,6903158),rt1,(152345853,1737339),rt735,rt736] [rt36,rt36,rt36,rt36,rt36,rt36,(83384186,3285869),(83384186,3285869),rt2,rt4,(141831894,1876101),rt623,rt623,rt623,(141831894,1876101),rt623,rt623,rt623,(141831894,1876101),rt623,(66411094,4157846),rt1138,rt1138,rt735,rt736],
quote90 11937 94918602333 6022345281 142130209 1871606 0 0 0 0 0 0 [rt4,rt0,rt1,rt3,rt0,rt4,rt3,(124849534,2149749),rt2,rt3,(172922890,1509952),rt0,rt2,rt1,rt1,rt2,rt0,rt2,(296876477,829059),(78934184,3477256),(41579638,6721897),(247690917,1008355),(152987543,1730007),(133447060,2002446),(137953842,1934536)] [rt858,rt858,rt858,rt858,rt858,rt858,(88746725,3077971),(88746725,3077971),rt0,rt0,(145620343,1819015),rt541,rt541,rt541,(145620343,1819015),rt541,rt541,rt541,(145620343,1819015),rt541,rt541,(108489169,2495120),(108489169,2495120),(133447060,2002446),(137953842,1934536)],
quote90 11937 96165051186 3771080026 148337226 1783145 0 0 0 0 0 0 [rt3,rt0,rt11,rt3,rt1,(185258788,1407718),rt1,(128547836,2078697),rt0,rt1,rt2,rt11,rt1,rt3,rt3,rt2,rt4,rt0,rt2,(80343890,3410344),(42549928,6564876),(248622799,1003089),(153563125,1723430),(133598582,2000163),(138057503,1932974)] [rt859,rt859,rt859,rt859,rt859,rt859,(92144879,2960201),(92144879,2960201),rt0,(188928309,1377307),(149018497,1775361),rt624,rt624,rt624,(149018497,1775361),rt624,rt624,rt624,(149018497,1775361),rt624,(69776136,3948264),(108897336,2485382),(108897336,2485382),(133598582,2000163),(138057503,1932974)],
quote90 11937 92673507035 2986809542 129305171 2064857 0 0 0 0 0 0 [rt3,rt3,rt1,(242209424,1039328),rt1,(161472923,1633046),(230874418,1103378),(114012029,2363355),rt0,rt3,(163873016,1605621),rt1,rt0,rt1,rt0,rt2,rt2,rt1,rt1,(74803182,3673335),(39574808,7069028),(245765447,1019235),(151798267,1743597),(133133985,2007163),(137739656,1937764)] [rt860,rt860,rt860,rt860,rt860,rt860,(81725407,3353564),(81725407,3353564),rt0,rt0,(138599025,1924815),rt625,rt625,rt625,(138599025,1924815),rt625,rt625,rt625,(138599025,1924815),rt625,(64897342,4257537),(107645809,2515241),(107645809,2515241),(133133985,2007163),(137739656,1937764)],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt0,rt0,rt11,rt0,rt3,rt699,rt1,(128789843,2074047),rt1,rt0,rt2,rt1,rt2,rt3,rt0,rt0,rt0,rt2,rt0,(80436137,3406179),(42616990,6554560),(248687207,1002725),(153602907,1722975),rt477,rt478] [rt19,rt19,rt19,rt19,rt19,rt19,(92318353,2954189),(92318353,2954189),rt0,(189089610,1375970),(149253362,1772677),rt626,rt626,rt626,(149253362,1772677),rt626,rt626,rt626,(149253362,1772677),rt626,(69886109,3941620),rt848,rt848,rt477,rt478]]
private theorem success : checkAll pk1_30_30_14_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541505665612844,34012501376550172,29368497336353684,41597168361489600,24201169378016080,37921855516590336,36128852046654528,43607213499427376⟩,⟨15541504389191760,30614320186015512,24943858725295532,36552822335061016,21340386339461784,33817414031132996,29877876754965364,38891052259578296⟩,⟨11210359659593376,23624096538645280,21625380527186256,28953992566462848,19330107066236708,26970220807550060,25048366418457960,31408369749960200⟩,⟨11210358663096496,22339164882737764,21625379530689376,28195415937830324,18926054673983156,26179401020285656,25048365421961080,30750052619149936⟩,⟨9013089769578622,20923561495380248,20678557638386752,26774592142889276,17382713897854406,24814598859267612,24067778758171080,29303908167661192⟩,⟨9013089541594346,20923561267395972,18345463836640852,25604385785403192,16431620018929700,24372435294477956,22232435817045896,28087675590203312⟩,⟨6688216966726886,18707037461526408,18345462795886836,24253509135350352,15521997862893204,22572534463491756,21933436931645336,26786905907028996⟩,⟨6688216212107338,18707036706906860,16888306312622312,23560199421502812,14785848700259798,22250408958708428,20778364628364312,26035116280261912⟩,⟨1788364608606391,17631672100830716,15431148098641678,22703014921770100,11539275155410692,21276038956950592,18973284848811928,24886434665552624⟩,⟨1788364381950079,15846510466599834,15431147871985366,21883649419268332,11539274928754380,20178938583641896,18973284622155616,24220164037010032⟩,⟨1788364250513159,15846510335162914,15431147740548446,21883649287831412,11539274797317460,20178938452204976,18973284490718696,24220163905573112⟩,⟨1788362610920471,14105976323185018,15431146100955758,21084766504289404,11539273157724772,19109264169626212,18973282851126008,23570548624141308⟩,⟨1788360015157839,14105973727422386,13157346256853910,19921632211676040,10816980891828488,18738647659312384,17395246611430384,22611786292802692⟩,⟨1788359487323783,9062892223190164,8609751232341425,13916474349809734,7205532013326172,12922370505715930,12302264370389912,16656845474068900⟩,⟨1627079826,4824751326103744,3816175662166847,8640925361190765,4790484006450095,9666991310493662,8606658041537117,13483165345580682⟩]
private theorem credit : claim92 pk1_30_30_14_0 mn introIndices startCap (flat92 44803259317519520) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_30_14_0 lg 44803259317519520 ≤ 80765268253439396 := by decide +kernel
theorem cert : Cert pk1_30_30_14_0 vx1 80765268253439396 := approve _ lg mn tickets _ success 44803259317519520 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_30_14_0 80765268253439396 ≤ 84466477840881392 := by decide +kernel
end pk1_30_30_14_0_v

end
end Band78A1.Early80

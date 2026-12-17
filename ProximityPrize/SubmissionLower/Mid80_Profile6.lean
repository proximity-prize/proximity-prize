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
def pk1_30_30_16_0 : Profile := ⟨HS119, ML269, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk1_30_30_16_0_seedTab (i : ℕ) : Mass := ML183.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 0) i k = pk1_30_30_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_16_0_seedLimit_eq : pk1_30_30_16_0.seedLimit = 1590019825 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0.history pk1_30_30_16_0_seedTab pk1_30_30_16_0_seedRun]; decide +kernel
private def pk1_30_30_16_0_pointTab (i : ℕ) : Mass := ML184.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 2) i k = pk1_30_30_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_16_0.cutWeight 2) pk1_30_30_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_16_0_pointLimit_eq : pk1_30_30_16_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_16_0.cutWeight 2) (fun _ => pk1_30_30_16_0.initialMass) pk1_30_30_16_0_pointTab pk1_30_30_16_0_pointRun]; decide +kernel
theorem pk1_30_30_16_0_valid : pk1_30_30_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_16_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_16_0
section Prof_pk1_30_30_24_0
def pk1_30_30_24_0 : Profile := ⟨HS304, ML590, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk1_30_30_24_0_seedTab (i : ℕ) : Mass := ML591.getD i (fun _ => 0)
private theorem pk1_30_30_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_24_0.cutWeight 0) i k = pk1_30_30_24_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_24_0.cutWeight 0) pk1_30_30_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_24_0_seedLimit_eq : pk1_30_30_24_0.seedLimit = 1570028279 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_24_0.cutWeight 0) pk1_30_30_24_0.history pk1_30_30_24_0_seedTab pk1_30_30_24_0_seedRun]; decide +kernel
private def pk1_30_30_24_0_pointTab (i : ℕ) : Mass := ML592.getD i (fun _ => 0)
private theorem pk1_30_30_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_24_0.cutWeight 2) i k = pk1_30_30_24_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_24_0.cutWeight 2) pk1_30_30_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_24_0_pointLimit_eq : pk1_30_30_24_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_24_0.cutWeight 2) (fun _ => pk1_30_30_24_0.initialMass) pk1_30_30_24_0_pointTab pk1_30_30_24_0_pointRun]; decide +kernel
theorem pk1_30_30_24_0_valid : pk1_30_30_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_24_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_24_0
section Prof_pk1_30_30_26_0
def pk1_30_30_26_0 : Profile := ⟨HS120, ML270, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk1_30_30_26_0_seedTab (i : ℕ) : Mass := ML186.getD i (fun _ => 0)
private theorem pk1_30_30_26_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_26_0.cutWeight 0) i k = pk1_30_30_26_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_26_0.cutWeight 0) pk1_30_30_26_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_26_0_seedLimit_eq : pk1_30_30_26_0.seedLimit = 1420056619 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_26_0.cutWeight 0) pk1_30_30_26_0.history pk1_30_30_26_0_seedTab pk1_30_30_26_0_seedRun]; decide +kernel
private def pk1_30_30_26_0_pointTab (i : ℕ) : Mass := ML187.getD i (fun _ => 0)
private theorem pk1_30_30_26_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_26_0.cutWeight 2) i k = pk1_30_30_26_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_26_0.cutWeight 2) pk1_30_30_26_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_26_0_pointLimit_eq : pk1_30_30_26_0.pointLimit = 997238783472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_26_0.cutWeight 2) (fun _ => pk1_30_30_26_0.initialMass) pk1_30_30_26_0_pointTab pk1_30_30_26_0_pointRun]; decide +kernel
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
def pk1_30_30_28_0 : Profile := ⟨HS305, ML593, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk1_30_30_28_0_seedTab (i : ℕ) : Mass := ML591.getD i (fun _ => 0)
private theorem pk1_30_30_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_28_0.cutWeight 0) i k = pk1_30_30_28_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_28_0.cutWeight 0) pk1_30_30_28_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_28_0_seedLimit_eq : pk1_30_30_28_0.seedLimit = 1564163923 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_28_0.cutWeight 0) pk1_30_30_28_0.history pk1_30_30_28_0_seedTab pk1_30_30_28_0_seedRun]; decide +kernel
private def pk1_30_30_28_0_pointTab (i : ℕ) : Mass := ML592.getD i (fun _ => 0)
private theorem pk1_30_30_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_28_0.cutWeight 2) i k = pk1_30_30_28_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_28_0.cutWeight 2) pk1_30_30_28_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_28_0_pointLimit_eq : pk1_30_30_28_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_28_0.cutWeight 2) (fun _ => pk1_30_30_28_0.initialMass) pk1_30_30_28_0_pointTab pk1_30_30_28_0_pointRun]; decide +kernel
theorem pk1_30_30_28_0_valid : pk1_30_30_28_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_28_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_28_0
section Prof_pk1_30_30_2_0
def pk1_30_30_2_0 : Profile := ⟨HS121, ML271, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk1_30_30_2_0_seedTab (i : ℕ) : Mass := ML272.getD i (fun _ => 0)
private theorem pk1_30_30_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_2_0.cutWeight 0) i k = pk1_30_30_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_2_0.cutWeight 0) pk1_30_30_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_2_0_seedLimit_eq : pk1_30_30_2_0.seedLimit = 1445264500 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_2_0.cutWeight 0) pk1_30_30_2_0.history pk1_30_30_2_0_seedTab pk1_30_30_2_0_seedRun]; decide +kernel
private def pk1_30_30_2_0_pointTab (i : ℕ) : Mass := ML273.getD i (fun _ => 0)
private theorem pk1_30_30_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_2_0.cutWeight 2) i k = pk1_30_30_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_2_0.cutWeight 2) pk1_30_30_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_2_0_pointLimit_eq : pk1_30_30_2_0.pointLimit = 997238783472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_2_0.cutWeight 2) (fun _ => pk1_30_30_2_0.initialMass) pk1_30_30_2_0_pointTab pk1_30_30_2_0_pointRun]; decide +kernel
theorem pk1_30_30_2_0_valid : pk1_30_30_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_2_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_2_0
section Prof_pk1_30_30_30_0
def pk1_30_30_30_0 : Profile := ⟨HS4, ML12, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk1_30_30_30_0_seedTab (i : ℕ) : Mass := ML1.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 0) i k = pk1_30_30_30_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_30_0_seedLimit_eq : pk1_30_30_30_0.seedLimit = 1406202079 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0.history pk1_30_30_30_0_seedTab pk1_30_30_30_0_seedRun]; decide +kernel
private def pk1_30_30_30_0_pointTab (i : ℕ) : Mass := ML2.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 2) i k = pk1_30_30_30_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_30_0.cutWeight 2) pk1_30_30_30_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_30_0_pointLimit_eq : pk1_30_30_30_0.pointLimit = 997238783472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_30_0.cutWeight 2) (fun _ => pk1_30_30_30_0.initialMass) pk1_30_30_30_0_pointTab pk1_30_30_30_0_pointRun]; decide +kernel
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
def pk1_30_30_4_0 : Profile := ⟨HS122, ML274, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk1_30_30_4_0_seedTab (i : ℕ) : Mass := ML177.getD i (fun _ => 0)
private theorem pk1_30_30_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_4_0.cutWeight 0) i k = pk1_30_30_4_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_4_0.cutWeight 0) pk1_30_30_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_4_0_seedLimit_eq : pk1_30_30_4_0.seedLimit = 1590623956 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_4_0.cutWeight 0) pk1_30_30_4_0.history pk1_30_30_4_0_seedTab pk1_30_30_4_0_seedRun]; decide +kernel
private def pk1_30_30_4_0_pointTab (i : ℕ) : Mass := ML178.getD i (fun _ => 0)
private theorem pk1_30_30_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_4_0.cutWeight 2) i k = pk1_30_30_4_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_4_0.cutWeight 2) pk1_30_30_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_4_0_pointLimit_eq : pk1_30_30_4_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_4_0.cutWeight 2) (fun _ => pk1_30_30_4_0.initialMass) pk1_30_30_4_0_pointTab pk1_30_30_4_0_pointRun]; decide +kernel
theorem pk1_30_30_4_0_valid : pk1_30_30_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_4_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_4_0
section Prof_pk1_30_30_8_0
def pk1_30_30_8_0 : Profile := ⟨HS306, ML594, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk1_30_30_8_0_seedTab (i : ℕ) : Mass := ML267.getD i (fun _ => 0)
private theorem pk1_30_30_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_8_0.cutWeight 0) i k = pk1_30_30_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_8_0.cutWeight 0) pk1_30_30_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_8_0_seedLimit_eq : pk1_30_30_8_0.seedLimit = 1574452158 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_8_0.cutWeight 0) pk1_30_30_8_0.history pk1_30_30_8_0_seedTab pk1_30_30_8_0_seedRun]; decide +kernel
private def pk1_30_30_8_0_pointTab (i : ℕ) : Mass := ML268.getD i (fun _ => 0)
private theorem pk1_30_30_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_8_0.cutWeight 2) i k = pk1_30_30_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_8_0.cutWeight 2) pk1_30_30_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_8_0_pointLimit_eq : pk1_30_30_8_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_8_0.cutWeight 2) (fun _ => pk1_30_30_8_0.initialMass) pk1_30_30_8_0_pointTab pk1_30_30_8_0_pointRun]; decide +kernel
theorem pk1_30_30_8_0_valid : pk1_30_30_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_8_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_8_0
section Prof_pk2_0_0_0_0
def pk2_0_0_0_0 : Profile := ⟨HS123, ML275, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk2_0_0_0_0_seedTab (i : ℕ) : Mass := ML276.getD i (fun _ => 0)
private theorem pk2_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_0_0_0_0.cutWeight 0) i k = pk2_0_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_0_0_0_0.cutWeight 0) pk2_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_0_0_0_0_seedLimit_eq : pk2_0_0_0_0.seedLimit = 8580487146 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_0_0_0_0.cutWeight 0) pk2_0_0_0_0.history pk2_0_0_0_0_seedTab pk2_0_0_0_0_seedRun]; decide +kernel
private def pk2_0_0_0_0_pointTab (i : ℕ) : Mass := ML277.getD i (fun _ => 0)
private theorem pk2_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_0_0_0_0.cutWeight 2) i k = pk2_0_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_0_0_0_0.cutWeight 2) pk2_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_0_0_0_0_pointLimit_eq : pk2_0_0_0_0.pointLimit = 1520395450344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_0_0_0_0.cutWeight 2) (fun _ => pk2_0_0_0_0.initialMass) pk2_0_0_0_0_pointTab pk2_0_0_0_0_pointRun]; decide +kernel
theorem pk2_0_0_0_0_valid : pk2_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_0_0_0_0 W30 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_0_0_0_0
section Prof_pk2_12_0_0_0
def pk2_12_0_0_0 : Profile := ⟨HS307, ML595, [], [], ![0, 0, 0, 0], 0, 0, 311, 8616⟩
private def pk2_12_0_0_0_seedTab (i : ℕ) : Mass := ML285.getD i (fun _ => 0)
private theorem pk2_12_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_0_0_0.cutWeight 0) i k = pk2_12_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_12_0_0_0.cutWeight 0) pk2_12_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_0_0_0_seedLimit_eq : pk2_12_0_0_0.seedLimit = 7187142447 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_0_0_0.cutWeight 0) pk2_12_0_0_0.history pk2_12_0_0_0_seedTab pk2_12_0_0_0_seedRun]; decide +kernel
private def pk2_12_0_0_0_pointTab (i : ℕ) : Mass := ML286.getD i (fun _ => 0)
private theorem pk2_12_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_0_0_0.cutWeight 2) i k = pk2_12_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_12_0_0_0.cutWeight 2) pk2_12_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_0_0_0_pointLimit_eq : pk2_12_0_0_0.pointLimit = 1520395450344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_0_0_0.cutWeight 2) (fun _ => pk2_12_0_0_0.initialMass) pk2_12_0_0_0_pointTab pk2_12_0_0_0_pointRun]; decide +kernel
theorem pk2_12_0_0_0_valid : pk2_12_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_12_0_0_0 W33 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_0_0_0
section Prof_pk2_12_12_0_0
def pk2_12_12_0_0 : Profile := ⟨HS124, ML278, [], [], ![0, 0, 0, 0], 0, 0, 322, 8616⟩
private def pk2_12_12_0_0_seedTab (i : ℕ) : Mass := ML279.getD i (fun _ => 0)
private theorem pk2_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_0_0.cutWeight 0) i k = pk2_12_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_12_12_0_0.cutWeight 0) pk2_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_12_0_0_seedLimit_eq : pk2_12_12_0_0.seedLimit = 6434507445 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_0_0.cutWeight 0) pk2_12_12_0_0.history pk2_12_12_0_0_seedTab pk2_12_12_0_0_seedRun]; decide +kernel
private def pk2_12_12_0_0_pointTab (i : ℕ) : Mass := ML280.getD i (fun _ => 0)
private theorem pk2_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_0_0.cutWeight 2) i k = pk2_12_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_12_12_0_0.cutWeight 2) pk2_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_12_0_0_pointLimit_eq : pk2_12_12_0_0.pointLimit = 1520395450344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_0_0.cutWeight 2) (fun _ => pk2_12_12_0_0.initialMass) pk2_12_12_0_0_pointTab pk2_12_12_0_0_pointRun]; decide +kernel
theorem pk2_12_12_0_0_valid : pk2_12_12_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_12_12_0_0 W31 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_12_0_0
section Prof_pk2_12_12_12_0
def pk2_12_12_12_0 : Profile := ⟨HS308, ML596, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk2_12_12_12_0_seedTab (i : ℕ) : Mass := ML413.getD i (fun _ => 0)
private theorem pk2_12_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_12_0.cutWeight 0) i k = pk2_12_12_12_0_seedTab i k := running_eq_table_fast 25 (pk2_12_12_12_0.cutWeight 0) pk2_12_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_12_12_0_seedLimit_eq : pk2_12_12_12_0.seedLimit = 5390409592 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_12_0.cutWeight 0) pk2_12_12_12_0.history pk2_12_12_12_0_seedTab pk2_12_12_12_0_seedRun]; decide +kernel
private def pk2_12_12_12_0_pointTab (i : ℕ) : Mass := ML414.getD i (fun _ => 0)
private theorem pk2_12_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_12_0.cutWeight 2) i k = pk2_12_12_12_0_pointTab i k := running_eq_table_fast 25 (pk2_12_12_12_0.cutWeight 2) pk2_12_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_12_12_0_pointLimit_eq : pk2_12_12_12_0.pointLimit = 1520395450344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_12_0.cutWeight 2) (fun _ => pk2_12_12_12_0.initialMass) pk2_12_12_12_0_pointTab pk2_12_12_12_0_pointRun]; decide +kernel
theorem pk2_12_12_12_0_valid : pk2_12_12_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_12_12_12_0 W65 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_12_12_0
section Prof_pk2_12_4_4_0
def pk2_12_4_4_0 : Profile := ⟨HS125, ML281, [], [], ![0, 0, 0, 0], 0, 0, 311, 8616⟩
private def pk2_12_4_4_0_seedTab (i : ℕ) : Mass := ML282.getD i (fun _ => 0)
private theorem pk2_12_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_4_4_0.cutWeight 0) i k = pk2_12_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_12_4_4_0.cutWeight 0) pk2_12_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_4_4_0_seedLimit_eq : pk2_12_4_4_0.seedLimit = 5439713277 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_4_4_0.cutWeight 0) pk2_12_4_4_0.history pk2_12_4_4_0_seedTab pk2_12_4_4_0_seedRun]; decide +kernel
private def pk2_12_4_4_0_pointTab (i : ℕ) : Mass := ML283.getD i (fun _ => 0)
private theorem pk2_12_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_4_4_0.cutWeight 2) i k = pk2_12_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_12_4_4_0.cutWeight 2) pk2_12_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_4_4_0_pointLimit_eq : pk2_12_4_4_0.pointLimit = 1520395450344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_4_4_0.cutWeight 2) (fun _ => pk2_12_4_4_0.initialMass) pk2_12_4_4_0_pointTab pk2_12_4_4_0_pointRun]; decide +kernel
theorem pk2_12_4_4_0_valid : pk2_12_4_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_12_4_4_0 W32 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_4_4_0
section Prof_pk2_12_8_8_0
def pk2_12_8_8_0 : Profile := ⟨HS309, ML597, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk2_12_8_8_0_seedTab (i : ℕ) : Mass := ML296.getD i (fun _ => 0)
private theorem pk2_12_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_8_8_0.cutWeight 0) i k = pk2_12_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_12_8_8_0.cutWeight 0) pk2_12_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_8_8_0_seedLimit_eq : pk2_12_8_8_0.seedLimit = 7155386594 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_8_8_0.cutWeight 0) pk2_12_8_8_0.history pk2_12_8_8_0_seedTab pk2_12_8_8_0_seedRun]; decide +kernel
private def pk2_12_8_8_0_pointTab (i : ℕ) : Mass := ML297.getD i (fun _ => 0)
private theorem pk2_12_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_8_8_0.cutWeight 2) i k = pk2_12_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_12_8_8_0.cutWeight 2) pk2_12_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_8_8_0_pointLimit_eq : pk2_12_8_8_0.pointLimit = 1520395450344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_8_8_0.cutWeight 2) (fun _ => pk2_12_8_8_0.initialMass) pk2_12_8_8_0_pointTab pk2_12_8_8_0_pointRun]; decide +kernel
theorem pk2_12_8_8_0_valid : pk2_12_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_12_8_8_0 W33 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_8_8_0
section Prof_pk2_13_0_0_0
def pk2_13_0_0_0 : Profile := ⟨HS126, ML284, [], [], ![0, 0, 0, 0], 0, 0, 311, 8616⟩
private def pk2_13_0_0_0_seedTab (i : ℕ) : Mass := ML285.getD i (fun _ => 0)
private theorem pk2_13_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_0_0_0.cutWeight 0) i k = pk2_13_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_0_0_0.cutWeight 0) pk2_13_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_0_0_0_seedLimit_eq : pk2_13_0_0_0.seedLimit = 7031056167 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_0_0_0.cutWeight 0) pk2_13_0_0_0.history pk2_13_0_0_0_seedTab pk2_13_0_0_0_seedRun]; decide +kernel
private def pk2_13_0_0_0_pointTab (i : ℕ) : Mass := ML286.getD i (fun _ => 0)
private theorem pk2_13_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_0_0_0.cutWeight 2) i k = pk2_13_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_0_0_0.cutWeight 2) pk2_13_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_0_0_0_pointLimit_eq : pk2_13_0_0_0.pointLimit = 1397749831776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_0_0_0.cutWeight 2) (fun _ => pk2_13_0_0_0.initialMass) pk2_13_0_0_0_pointTab pk2_13_0_0_0_pointRun]; decide +kernel
theorem pk2_13_0_0_0_valid : pk2_13_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_0_0_0 W33 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_0_0_0
section Prof_pk2_13_12_8_0
def pk2_13_12_8_0 : Profile := ⟨HS310, ML598, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk2_13_12_8_0_seedTab (i : ℕ) : Mass := ML599.getD i (fun _ => 0)
private theorem pk2_13_12_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_12_8_0.cutWeight 0) i k = pk2_13_12_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_12_8_0.cutWeight 0) pk2_13_12_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_12_8_0_seedLimit_eq : pk2_13_12_8_0.seedLimit = 6338039232 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_12_8_0.cutWeight 0) pk2_13_12_8_0.history pk2_13_12_8_0_seedTab pk2_13_12_8_0_seedRun]; decide +kernel
private def pk2_13_12_8_0_pointTab (i : ℕ) : Mass := ML600.getD i (fun _ => 0)
private theorem pk2_13_12_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_12_8_0.cutWeight 2) i k = pk2_13_12_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_12_8_0.cutWeight 2) pk2_13_12_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_12_8_0_pointLimit_eq : pk2_13_12_8_0.pointLimit = 1397749831776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_12_8_0.cutWeight 2) (fun _ => pk2_13_12_8_0.initialMass) pk2_13_12_8_0_pointTab pk2_13_12_8_0_pointRun]; decide +kernel
theorem pk2_13_12_8_0_valid : pk2_13_12_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_12_8_0 W34 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_12_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_12_8_0
section Prof_pk2_13_13_0_0
def pk2_13_13_0_0 : Profile := ⟨HS127, ML287, [], [], ![0, 0, 0, 0], 0, 0, 322, 8616⟩
private def pk2_13_13_0_0_seedTab (i : ℕ) : Mass := ML279.getD i (fun _ => 0)
private theorem pk2_13_13_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_0_0.cutWeight 0) i k = pk2_13_13_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_0_0.cutWeight 0) pk2_13_13_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_0_0_seedLimit_eq : pk2_13_13_0_0.seedLimit = 6281098485 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_0_0.cutWeight 0) pk2_13_13_0_0.history pk2_13_13_0_0_seedTab pk2_13_13_0_0_seedRun]; decide +kernel
private def pk2_13_13_0_0_pointTab (i : ℕ) : Mass := ML280.getD i (fun _ => 0)
private theorem pk2_13_13_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_0_0.cutWeight 2) i k = pk2_13_13_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_0_0.cutWeight 2) pk2_13_13_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_0_0_pointLimit_eq : pk2_13_13_0_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_0_0.cutWeight 2) (fun _ => pk2_13_13_0_0.initialMass) pk2_13_13_0_0_pointTab pk2_13_13_0_0_pointRun]; decide +kernel
theorem pk2_13_13_0_0_valid : pk2_13_13_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_0_0 W34 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_0_0
section Prof_pk2_13_13_12_0
def pk2_13_13_12_0 : Profile := ⟨HS311, ML601, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk2_13_13_12_0_seedTab (i : ℕ) : Mass := ML413.getD i (fun _ => 0)
private theorem pk2_13_13_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_12_0.cutWeight 0) i k = pk2_13_13_12_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_12_0.cutWeight 0) pk2_13_13_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_12_0_seedLimit_eq : pk2_13_13_12_0.seedLimit = 5311371472 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_12_0.cutWeight 0) pk2_13_13_12_0.history pk2_13_13_12_0_seedTab pk2_13_13_12_0_seedRun]; decide +kernel
private def pk2_13_13_12_0_pointTab (i : ℕ) : Mass := ML414.getD i (fun _ => 0)
private theorem pk2_13_13_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_12_0.cutWeight 2) i k = pk2_13_13_12_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_12_0.cutWeight 2) pk2_13_13_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_12_0_pointLimit_eq : pk2_13_13_12_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_12_0.cutWeight 2) (fun _ => pk2_13_13_12_0.initialMass) pk2_13_13_12_0_pointTab pk2_13_13_12_0_pointRun]; decide +kernel
theorem pk2_13_13_12_0_valid : pk2_13_13_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_12_0 W65 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_12_0
section Prof_pk2_13_13_5_0
def pk2_13_13_5_0 : Profile := ⟨HS128, ML288, [], [], ![0, 0, 0, 0], 0, 0, 322, 8616⟩
private def pk2_13_13_5_0_seedTab (i : ℕ) : Mass := ML289.getD i (fun _ => 0)
private theorem pk2_13_13_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_5_0.cutWeight 0) i k = pk2_13_13_5_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_5_0.cutWeight 0) pk2_13_13_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_5_0_seedLimit_eq : pk2_13_13_5_0.seedLimit = 5311213069 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_5_0.cutWeight 0) pk2_13_13_5_0.history pk2_13_13_5_0_seedTab pk2_13_13_5_0_seedRun]; decide +kernel
private def pk2_13_13_5_0_pointTab (i : ℕ) : Mass := ML290.getD i (fun _ => 0)
private theorem pk2_13_13_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_5_0.cutWeight 2) i k = pk2_13_13_5_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_5_0.cutWeight 2) pk2_13_13_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_5_0_pointLimit_eq : pk2_13_13_5_0.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_5_0.cutWeight 2) (fun _ => pk2_13_13_5_0.initialMass) pk2_13_13_5_0_pointTab pk2_13_13_5_0_pointRun]; decide +kernel
theorem pk2_13_13_5_0_valid : pk2_13_13_5_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_5_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_5_0
section Prof_pk2_13_13_9_0
def pk2_13_13_9_0 : Profile := ⟨HS312, ML602, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk2_13_13_9_0_seedTab (i : ℕ) : Mass := ML599.getD i (fun _ => 0)
private theorem pk2_13_13_9_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_9_0.cutWeight 0) i k = pk2_13_13_9_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_9_0.cutWeight 0) pk2_13_13_9_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_9_0_seedLimit_eq : pk2_13_13_9_0.seedLimit = 6158131392 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_9_0.cutWeight 0) pk2_13_13_9_0.history pk2_13_13_9_0_seedTab pk2_13_13_9_0_seedRun]; decide +kernel
private def pk2_13_13_9_0_pointTab (i : ℕ) : Mass := ML600.getD i (fun _ => 0)
private theorem pk2_13_13_9_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_9_0.cutWeight 2) i k = pk2_13_13_9_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_9_0.cutWeight 2) pk2_13_13_9_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_9_0_pointLimit_eq : pk2_13_13_9_0.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_9_0.cutWeight 2) (fun _ => pk2_13_13_9_0.initialMass) pk2_13_13_9_0_pointTab pk2_13_13_9_0_pointRun]; decide +kernel
theorem pk2_13_13_9_0_valid : pk2_13_13_9_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_9_0 W34 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_9_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_9_0
section Prof_pk2_13_1_0_0
def pk2_13_1_0_0 : Profile := ⟨HS129, ML291, [], [], ![0, 0, 0, 0], 0, 0, 311, 8616⟩
private def pk2_13_1_0_0_seedTab (i : ℕ) : Mass := ML285.getD i (fun _ => 0)
private theorem pk2_13_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_1_0_0.cutWeight 0) i k = pk2_13_1_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_1_0_0.cutWeight 0) pk2_13_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_1_0_0_seedLimit_eq : pk2_13_1_0_0.seedLimit = 6950028087 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_1_0_0.cutWeight 0) pk2_13_1_0_0.history pk2_13_1_0_0_seedTab pk2_13_1_0_0_seedRun]; decide +kernel
private def pk2_13_1_0_0_pointTab (i : ℕ) : Mass := ML286.getD i (fun _ => 0)
private theorem pk2_13_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_1_0_0.cutWeight 2) i k = pk2_13_1_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_1_0_0.cutWeight 2) pk2_13_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_1_0_0_pointLimit_eq : pk2_13_1_0_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_1_0_0.cutWeight 2) (fun _ => pk2_13_1_0_0.initialMass) pk2_13_1_0_0_pointTab pk2_13_1_0_0_pointRun]; decide +kernel
theorem pk2_13_1_0_0_valid : pk2_13_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_1_0_0 W33 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_1_0_0
section Prof_pk2_13_4_4_0
def pk2_13_4_4_0 : Profile := ⟨HS313, ML603, [], [], ![0, 0, 0, 0], 0, 0, 311, 8616⟩
private def pk2_13_4_4_0_seedTab (i : ℕ) : Mass := ML282.getD i (fun _ => 0)
private theorem pk2_13_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_4_4_0.cutWeight 0) i k = pk2_13_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_13_4_4_0.cutWeight 0) pk2_13_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_4_4_0_seedLimit_eq : pk2_13_4_4_0.seedLimit = 5387684517 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_4_4_0.cutWeight 0) pk2_13_4_4_0.history pk2_13_4_4_0_seedTab pk2_13_4_4_0_seedRun]; decide +kernel
private def pk2_13_4_4_0_pointTab (i : ℕ) : Mass := ML283.getD i (fun _ => 0)
private theorem pk2_13_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_4_4_0.cutWeight 2) i k = pk2_13_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_13_4_4_0.cutWeight 2) pk2_13_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_4_4_0_pointLimit_eq : pk2_13_4_4_0.pointLimit = 1397749831776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_4_4_0.cutWeight 2) (fun _ => pk2_13_4_4_0.initialMass) pk2_13_4_4_0_pointTab pk2_13_4_4_0_pointRun]; decide +kernel
theorem pk2_13_4_4_0_valid : pk2_13_4_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_4_4_0 W32 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_4_4_0
section Prof_pk2_13_5_0_0
def pk2_13_5_0_0 : Profile := ⟨HS130, ML292, [], [], ![0, 0, 0, 0], 0, 0, 311, 8616⟩
private def pk2_13_5_0_0_seedTab (i : ℕ) : Mass := ML293.getD i (fun _ => 0)
private theorem pk2_13_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_0_0.cutWeight 0) i k = pk2_13_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_5_0_0.cutWeight 0) pk2_13_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_5_0_0_seedLimit_eq : pk2_13_5_0_0.seedLimit = 6296572445 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_0_0.cutWeight 0) pk2_13_5_0_0.history pk2_13_5_0_0_seedTab pk2_13_5_0_0_seedRun]; decide +kernel
private def pk2_13_5_0_0_pointTab (i : ℕ) : Mass := ML294.getD i (fun _ => 0)
private theorem pk2_13_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_0_0.cutWeight 2) i k = pk2_13_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_5_0_0.cutWeight 2) pk2_13_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_5_0_0_pointLimit_eq : pk2_13_5_0_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_0_0.cutWeight 2) (fun _ => pk2_13_5_0_0.initialMass) pk2_13_5_0_0_pointTab pk2_13_5_0_0_pointRun]; decide +kernel
theorem pk2_13_5_0_0_valid : pk2_13_5_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_5_0_0 W34 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_5_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_5_0_0
section Prof_pk2_13_5_4_0
def pk2_13_5_4_0 : Profile := ⟨HS314, ML604, [], [], ![0, 0, 0, 0], 0, 0, 311, 8616⟩
private def pk2_13_5_4_0_seedTab (i : ℕ) : Mass := ML282.getD i (fun _ => 0)
private theorem pk2_13_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_4_0.cutWeight 0) i k = pk2_13_5_4_0_seedTab i k := running_eq_table_fast 25 (pk2_13_5_4_0.cutWeight 0) pk2_13_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_5_4_0_seedLimit_eq : pk2_13_5_4_0.seedLimit = 5360675157 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_4_0.cutWeight 0) pk2_13_5_4_0.history pk2_13_5_4_0_seedTab pk2_13_5_4_0_seedRun]; decide +kernel
private def pk2_13_5_4_0_pointTab (i : ℕ) : Mass := ML283.getD i (fun _ => 0)
private theorem pk2_13_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_4_0.cutWeight 2) i k = pk2_13_5_4_0_pointTab i k := running_eq_table_fast 25 (pk2_13_5_4_0.cutWeight 2) pk2_13_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_5_4_0_pointLimit_eq : pk2_13_5_4_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_4_0.cutWeight 2) (fun _ => pk2_13_5_4_0.initialMass) pk2_13_5_4_0_pointTab pk2_13_5_4_0_pointRun]; decide +kernel
theorem pk2_13_5_4_0_valid : pk2_13_5_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_5_4_0 W32 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_5_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_5_4_0
section Prof_pk2_13_8_0_0
def pk2_13_8_0_0 : Profile := ⟨HS131, ML295, [], [], ![0, 0, 0, 0], 0, 0, 322, 8616⟩
private def pk2_13_8_0_0_seedTab (i : ℕ) : Mass := ML296.getD i (fun _ => 0)
private theorem pk2_13_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_0_0.cutWeight 0) i k = pk2_13_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_8_0_0.cutWeight 0) pk2_13_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_8_0_0_seedLimit_eq : pk2_13_8_0_0.seedLimit = 7020875367 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_0_0.cutWeight 0) pk2_13_8_0_0.history pk2_13_8_0_0_seedTab pk2_13_8_0_0_seedRun]; decide +kernel
private def pk2_13_8_0_0_pointTab (i : ℕ) : Mass := ML297.getD i (fun _ => 0)
private theorem pk2_13_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_0_0.cutWeight 2) i k = pk2_13_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_8_0_0.cutWeight 2) pk2_13_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_8_0_0_pointLimit_eq : pk2_13_8_0_0.pointLimit = 1397749831776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_0_0.cutWeight 2) (fun _ => pk2_13_8_0_0.initialMass) pk2_13_8_0_0_pointTab pk2_13_8_0_0_pointRun]; decide +kernel
theorem pk2_13_8_0_0_valid : pk2_13_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_8_0_0 W33 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_8_0_0
section Prof_pk2_13_8_8_0
def pk2_13_8_8_0 : Profile := ⟨HS315, ML605, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk2_13_8_8_0_seedTab (i : ℕ) : Mass := ML296.getD i (fun _ => 0)
private theorem pk2_13_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_8_0.cutWeight 0) i k = pk2_13_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_8_8_0.cutWeight 0) pk2_13_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_8_8_0_seedLimit_eq : pk2_13_8_8_0.seedLimit = 6999300314 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_8_0.cutWeight 0) pk2_13_8_8_0.history pk2_13_8_8_0_seedTab pk2_13_8_8_0_seedRun]; decide +kernel
private def pk2_13_8_8_0_pointTab (i : ℕ) : Mass := ML297.getD i (fun _ => 0)
private theorem pk2_13_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_8_0.cutWeight 2) i k = pk2_13_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_8_8_0.cutWeight 2) pk2_13_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_8_8_0_pointLimit_eq : pk2_13_8_8_0.pointLimit = 1397749831776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_8_0.cutWeight 2) (fun _ => pk2_13_8_8_0.initialMass) pk2_13_8_8_0_pointTab pk2_13_8_8_0_pointRun]; decide +kernel
theorem pk2_13_8_8_0_valid : pk2_13_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_8_8_0 W33 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_8_8_0
section Prof_pk2_13_9_0_0
def pk2_13_9_0_0 : Profile := ⟨HS132, ML298, [], [], ![0, 0, 0, 0], 0, 0, 322, 8616⟩
private def pk2_13_9_0_0_seedTab (i : ℕ) : Mass := ML296.getD i (fun _ => 0)
private theorem pk2_13_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_0_0.cutWeight 0) i k = pk2_13_9_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_9_0_0.cutWeight 0) pk2_13_9_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_9_0_0_seedLimit_eq : pk2_13_9_0_0.seedLimit = 6939847287 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_0_0.cutWeight 0) pk2_13_9_0_0.history pk2_13_9_0_0_seedTab pk2_13_9_0_0_seedRun]; decide +kernel
private def pk2_13_9_0_0_pointTab (i : ℕ) : Mass := ML297.getD i (fun _ => 0)
private theorem pk2_13_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_0_0.cutWeight 2) i k = pk2_13_9_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_9_0_0.cutWeight 2) pk2_13_9_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_9_0_0_pointLimit_eq : pk2_13_9_0_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_0_0.cutWeight 2) (fun _ => pk2_13_9_0_0.initialMass) pk2_13_9_0_0_pointTab pk2_13_9_0_0_pointRun]; decide +kernel
theorem pk2_13_9_0_0_valid : pk2_13_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_9_0_0 W33 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_9_0_0
section Prof_pk2_13_9_8_0
def pk2_13_9_8_0 : Profile := ⟨HS316, ML606, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk2_13_9_8_0_seedTab (i : ℕ) : Mass := ML296.getD i (fun _ => 0)
private theorem pk2_13_9_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_8_0.cutWeight 0) i k = pk2_13_9_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_9_8_0.cutWeight 0) pk2_13_9_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_9_8_0_seedLimit_eq : pk2_13_9_8_0.seedLimit = 6918272234 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_8_0.cutWeight 0) pk2_13_9_8_0.history pk2_13_9_8_0_seedTab pk2_13_9_8_0_seedRun]; decide +kernel
private def pk2_13_9_8_0_pointTab (i : ℕ) : Mass := ML297.getD i (fun _ => 0)
private theorem pk2_13_9_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_8_0.cutWeight 2) i k = pk2_13_9_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_9_8_0.cutWeight 2) pk2_13_9_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_9_8_0_pointLimit_eq : pk2_13_9_8_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_8_0.cutWeight 2) (fun _ => pk2_13_9_8_0.initialMass) pk2_13_9_8_0_pointTab pk2_13_9_8_0_pointRun]; decide +kernel
theorem pk2_13_9_8_0_valid : pk2_13_9_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_9_8_0 W33 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_9_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_9_8_0
section Prof_pk2_16_16_16_0
def pk2_16_16_16_0 : Profile := ⟨HS133, ML299, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_16_16_16_0_seedTab (i : ℕ) : Mass := ML300.getD i (fun _ => 0)
private theorem pk2_16_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_16_16_16_0.cutWeight 0) i k = pk2_16_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_16_16_16_0.cutWeight 0) pk2_16_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_16_16_16_0_seedLimit_eq : pk2_16_16_16_0.seedLimit = 8417221623 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_16_16_16_0.cutWeight 0) pk2_16_16_16_0.history pk2_16_16_16_0_seedTab pk2_16_16_16_0_seedRun]; decide +kernel
private def pk2_16_16_16_0_pointTab (i : ℕ) : Mass := ML301.getD i (fun _ => 0)
private theorem pk2_16_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_16_16_16_0.cutWeight 2) i k = pk2_16_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_16_16_16_0.cutWeight 2) pk2_16_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_16_16_16_0_pointLimit_eq : pk2_16_16_16_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_16_16_16_0.cutWeight 2) (fun _ => pk2_16_16_16_0.initialMass) pk2_16_16_16_0_pointTab pk2_16_16_16_0_pointRun]; decide +kernel
theorem pk2_16_16_16_0_valid : pk2_16_16_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_16_16_16_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_16_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_16_16_16_0
section Prof_pk2_20_0_0_0
def pk2_20_0_0_0 : Profile := ⟨HS317, ML607, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_20_0_0_0_seedTab (i : ℕ) : Mass := ML312.getD i (fun _ => 0)
private theorem pk2_20_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_0_0_0.cutWeight 0) i k = pk2_20_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_0_0_0.cutWeight 0) pk2_20_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_0_0_0_seedLimit_eq : pk2_20_0_0_0.seedLimit = 7167031003 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_0_0_0.cutWeight 0) pk2_20_0_0_0.history pk2_20_0_0_0_seedTab pk2_20_0_0_0_seedRun]; decide +kernel
private def pk2_20_0_0_0_pointTab (i : ℕ) : Mass := ML313.getD i (fun _ => 0)
private theorem pk2_20_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_0_0_0.cutWeight 2) i k = pk2_20_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_0_0_0.cutWeight 2) pk2_20_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_0_0_0_pointLimit_eq : pk2_20_0_0_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_0_0_0.cutWeight 2) (fun _ => pk2_20_0_0_0.initialMass) pk2_20_0_0_0_pointTab pk2_20_0_0_0_pointRun]; decide +kernel
theorem pk2_20_0_0_0_valid : pk2_20_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_0_0_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_0_0_0
section Prof_pk2_20_16_16_0
def pk2_20_16_16_0 : Profile := ⟨HS134, ML302, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_20_16_16_0_seedTab (i : ℕ) : Mass := ML303.getD i (fun _ => 0)
private theorem pk2_20_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_16_16_0.cutWeight 0) i k = pk2_20_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_20_16_16_0.cutWeight 0) pk2_20_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_16_16_0_seedLimit_eq : pk2_20_16_16_0.seedLimit = 7148679065 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_16_16_0.cutWeight 0) pk2_20_16_16_0.history pk2_20_16_16_0_seedTab pk2_20_16_16_0_seedRun]; decide +kernel
private def pk2_20_16_16_0_pointTab (i : ℕ) : Mass := ML304.getD i (fun _ => 0)
private theorem pk2_20_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_16_16_0.cutWeight 2) i k = pk2_20_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_20_16_16_0.cutWeight 2) pk2_20_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_16_16_0_pointLimit_eq : pk2_20_16_16_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_16_16_0.cutWeight 2) (fun _ => pk2_20_16_16_0.initialMass) pk2_20_16_16_0_pointTab pk2_20_16_16_0_pointRun]; decide +kernel
theorem pk2_20_16_16_0_valid : pk2_20_16_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_16_16_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_16_16_0
section Prof_pk2_20_20_0_0
def pk2_20_20_0_0 : Profile := ⟨HS318, ML608, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_20_20_0_0_seedTab (i : ℕ) : Mass := ML609.getD i (fun _ => 0)
private theorem pk2_20_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_0_0.cutWeight 0) i k = pk2_20_20_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_0_0.cutWeight 0) pk2_20_20_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_0_0_seedLimit_eq : pk2_20_20_0_0.seedLimit = 6403115830 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_0_0.cutWeight 0) pk2_20_20_0_0.history pk2_20_20_0_0_seedTab pk2_20_20_0_0_seedRun]; decide +kernel
private def pk2_20_20_0_0_pointTab (i : ℕ) : Mass := ML610.getD i (fun _ => 0)
private theorem pk2_20_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_0_0.cutWeight 2) i k = pk2_20_20_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_0_0.cutWeight 2) pk2_20_20_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_0_0_pointLimit_eq : pk2_20_20_0_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_0_0.cutWeight 2) (fun _ => pk2_20_20_0_0.initialMass) pk2_20_20_0_0_pointTab pk2_20_20_0_0_pointRun]; decide +kernel
theorem pk2_20_20_0_0_valid : pk2_20_20_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_20_0_0 W38 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_20_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_0_0
section Prof_pk2_20_20_16_0
def pk2_20_20_16_0 : Profile := ⟨HS135, ML305, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_20_20_16_0_seedTab (i : ℕ) : Mass := ML306.getD i (fun _ => 0)
private theorem pk2_20_20_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_16_0.cutWeight 0) i k = pk2_20_20_16_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_16_0.cutWeight 0) pk2_20_20_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_16_0_seedLimit_eq : pk2_20_20_16_0.seedLimit = 6399090711 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_16_0.cutWeight 0) pk2_20_20_16_0.history pk2_20_20_16_0_seedTab pk2_20_20_16_0_seedRun]; decide +kernel
private def pk2_20_20_16_0_pointTab (i : ℕ) : Mass := ML307.getD i (fun _ => 0)
private theorem pk2_20_20_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_16_0.cutWeight 2) i k = pk2_20_20_16_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_16_0.cutWeight 2) pk2_20_20_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_16_0_pointLimit_eq : pk2_20_20_16_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_16_0.cutWeight 2) (fun _ => pk2_20_20_16_0.initialMass) pk2_20_20_16_0_pointTab pk2_20_20_16_0_pointRun]; decide +kernel
theorem pk2_20_20_16_0_valid : pk2_20_20_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_20_16_0 W38 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_20_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_16_0
section Prof_pk2_20_20_4_0
def pk2_20_20_4_0 : Profile := ⟨HS319, ML611, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_20_20_4_0_seedTab (i : ℕ) : Mass := ML321.getD i (fun _ => 0)
private theorem pk2_20_20_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_4_0.cutWeight 0) i k = pk2_20_20_4_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_4_0.cutWeight 0) pk2_20_20_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_4_0_seedLimit_eq : pk2_20_20_4_0.seedLimit = 5381955510 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_4_0.cutWeight 0) pk2_20_20_4_0.history pk2_20_20_4_0_seedTab pk2_20_20_4_0_seedRun]; decide +kernel
private def pk2_20_20_4_0_pointTab (i : ℕ) : Mass := ML322.getD i (fun _ => 0)
private theorem pk2_20_20_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_4_0.cutWeight 2) i k = pk2_20_20_4_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_4_0.cutWeight 2) pk2_20_20_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_4_0_pointLimit_eq : pk2_20_20_4_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_4_0.cutWeight 2) (fun _ => pk2_20_20_4_0.initialMass) pk2_20_20_4_0_pointTab pk2_20_20_4_0_pointRun]; decide +kernel
theorem pk2_20_20_4_0_valid : pk2_20_20_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_20_4_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_20_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_4_0
section Prof_pk2_20_4_0_0
def pk2_20_4_0_0 : Profile := ⟨HS136, ML308, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_20_4_0_0_seedTab (i : ℕ) : Mass := ML309.getD i (fun _ => 0)
private theorem pk2_20_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_0_0.cutWeight 0) i k = pk2_20_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_4_0_0.cutWeight 0) pk2_20_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_4_0_0_seedLimit_eq : pk2_20_4_0_0.seedLimit = 6417442649 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_0_0.cutWeight 0) pk2_20_4_0_0.history pk2_20_4_0_0_seedTab pk2_20_4_0_0_seedRun]; decide +kernel
private def pk2_20_4_0_0_pointTab (i : ℕ) : Mass := ML310.getD i (fun _ => 0)
private theorem pk2_20_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_0_0.cutWeight 2) i k = pk2_20_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_4_0_0.cutWeight 2) pk2_20_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_4_0_0_pointLimit_eq : pk2_20_4_0_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_0_0.cutWeight 2) (fun _ => pk2_20_4_0_0.initialMass) pk2_20_4_0_0_pointTab pk2_20_4_0_0_pointRun]; decide +kernel
theorem pk2_20_4_0_0_valid : pk2_20_4_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_4_0_0 W38 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_4_0_0
section Prof_pk2_20_4_4_0
def pk2_20_4_4_0 : Profile := ⟨HS320, ML612, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_20_4_4_0_seedTab (i : ℕ) : Mass := ML324.getD i (fun _ => 0)
private theorem pk2_20_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_4_0.cutWeight 0) i k = pk2_20_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_20_4_4_0.cutWeight 0) pk2_20_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_4_4_0_seedLimit_eq : pk2_20_4_4_0.seedLimit = 5396282329 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_4_0.cutWeight 0) pk2_20_4_4_0.history pk2_20_4_4_0_seedTab pk2_20_4_4_0_seedRun]; decide +kernel
private def pk2_20_4_4_0_pointTab (i : ℕ) : Mass := ML325.getD i (fun _ => 0)
private theorem pk2_20_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_4_0.cutWeight 2) i k = pk2_20_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_20_4_4_0.cutWeight 2) pk2_20_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_4_4_0_pointLimit_eq : pk2_20_4_4_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_4_0.cutWeight 2) (fun _ => pk2_20_4_4_0.initialMass) pk2_20_4_4_0_pointTab pk2_20_4_4_0_pointRun]; decide +kernel
theorem pk2_20_4_4_0_valid : pk2_20_4_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_4_4_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_4_4_0
section Prof_pk2_21_0_0_0
def pk2_21_0_0_0 : Profile := ⟨HS137, ML311, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_21_0_0_0_seedTab (i : ℕ) : Mass := ML312.getD i (fun _ => 0)
private theorem pk2_21_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_0_0_0.cutWeight 0) i k = pk2_21_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_0_0_0.cutWeight 0) pk2_21_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_0_0_0_seedLimit_eq : pk2_21_0_0_0.seedLimit = 7010944723 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_0_0_0.cutWeight 0) pk2_21_0_0_0.history pk2_21_0_0_0_seedTab pk2_21_0_0_0_seedRun]; decide +kernel
private def pk2_21_0_0_0_pointTab (i : ℕ) : Mass := ML313.getD i (fun _ => 0)
private theorem pk2_21_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_0_0_0.cutWeight 2) i k = pk2_21_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_0_0_0.cutWeight 2) pk2_21_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_0_0_0_pointLimit_eq : pk2_21_0_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_0_0_0.cutWeight 2) (fun _ => pk2_21_0_0_0.initialMass) pk2_21_0_0_0_pointTab pk2_21_0_0_0_pointRun]; decide +kernel
theorem pk2_21_0_0_0_valid : pk2_21_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_0_0_0 W37 (by decide +kernel)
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

private def quote90 (z x y q t a b c d f n : Nat) (v w : List (Nat × Nat)) : Ticket :=
  ⟨z,x,y,q,t,a,b,c,d,f,n,v.map Prod.fst,v.map Prod.snd,w.map Prod.fst,w.map Prod.snd⟩
private def vx0:Vec:=![0,0,0,0]
private def vx1:Vec:=![5000000000000,1490000000000,0,0]
private def vx2:Vec:=![1706379840978,131726217913,19536080458,714398446]
private def vx3:Vec:=![2044025258485,144073288906,19536084092,714398587]
private def vx4:Vec:=![904854541683,116042192301,3219924375,646892395]
private def vx5:Vec:=![650488125176,98710238837,2660397319,707385268]
private def vx6:Vec:=![2044025245433,144073545739,19536084374,714398490]
private def vx7:Vec:=![405211970651,72710841571,2561760545,719101610]
private def vx8:Vec:=![1578100148453,122989368746,23811646855,580764745]
private def vx9:Vec:=![1294739629453,116673469542,19536076039,714398328]
private def vx10:Vec:=![1706379840977,131726208490,19536080265,714398328]
private def vx11:Vec:=![1294739629453,116673288390,19536076039,714398328]
private def vx12:Vec:=![1706379840977,131726219700,19536080459,714398421]
private def vx13:Vec:=![2044025258485,144073347755,19536084092,714398328]
private def vx14:Vec:=![1706379934429,131726359664,19536080110,714398328]
private def vx15:Vec:=![1294739629451,116673372390,19536075348,714398328]
private def vx16:Vec:=![442130108072,67124425878,253948307,441017534]
private def vx17:Vec:=![1415604036875,104247169165,16169001968,534984794]
private def vx18:Vec:=![1415603961691,104247159381,16169002421,534985690]
private def vx19:Vec:=![1415604036874,104247132984,16169001969,534984794]
private def vx20:Vec:=![1415604036874,104247153202,16169001968,534985592]
private def vx21:Vec:=![2706973962972,147432658804,25872312039,531601807]
private def vx22:Vec:=![2044025258485,144073301640,19536084160,714398643]
private def vx23:Vec:=![1294739629452,116673474719,19536076040,714398485]
private def vx24:Vec:=![0,0,0,1268]
private def vx25:Vec:=![2044025258485,144073301638,19536084159,714398643]
private def vx26:Vec:=![1706379840978,131726208490,19536080265,714398328]
private def vx27:Vec:=![1294739629452,116673288390,19536076040,714398485]
private def vx28:Vec:=![1294739629453,116673288390,19536076040,714398485]
private def vx29:Vec:=![2706973960854,147432658804,25872312039,531601806]
private def vx30:Vec:=![2044025258485,144073299311,19536084092,714398328]
private def vx31:Vec:=![1706379934428,131726255109,19536080110,714398328]
private def vx32:Vec:=![1706379934429,131726246467,19536080110,714398328]
private def vx33:Vec:=![1294739629451,116673524754,19536075348,714398328]
private def vx34:Vec:=![2044025258484,144073347755,19536084092,714398328]
private def vx35:Vec:=![23136688578751,0,0,0]
private def vx36:Vec:=![247967995399,46540120715,176260917,450245449]
private def vx37:Vec:=![1415604036874,104247137632,16169001969,534985952]
private def vx38:Vec:=![2981228574282,165167135966,21658692518,641556946]
private def vx39:Vec:=![767009073753,58285707578,12759172987,270022592]
private def vx40:Vec:=![1578100148453,122989368746,23811646649,580764076]
private def vx41:Vec:=![1578100148453,122989368746,23811646802,580764076]
private def vx42:Vec:=![0,156521471321,0,0]
private def vx43:Vec:=![1578100148452,122989435053,23811646855,580764744]
private def vx44:Vec:=![339162341194,51041093398,8669967155,546762934]
private def vx45:Vec:=![1383724160487,118305673662,20878747784,667135400]
private def vx46:Vec:=![899820796631,116415686661,3171813642,652093889]
private def vx47:Vec:=![0,0,0,1073790541]
private def vx48:Vec:=![339162330499,51041105761,8669967115,546763225]
private def vx49:Vec:=![767009083291,58285707578,12759173264,270022592]
private def vx50:Vec:=![1439923149163,52578385776,19735360804,354778694]
private def vx51:Vec:=![2044025245433,144073545739,19536084311,714398490]
private def vx52:Vec:=![2194046986146,147487337062,24474626276,663975242]
private def vx53:Vec:=![2342662247433,148253501149,25263680496,620333964]
private def vx54:Vec:=![2203648593174,145750196076,22539082996,660794744]
private def vx55:Vec:=![2701267292158,148972475668,25817769126,532901796]
private def vx56:Vec:=![2079830119575,135226508722,23811651240,580764590]
private def vx57:Vec:=![1294739629453,116673288390,19536076040,714398350]
private def vx58:Vec:=![2079830119575,135226508722,23811651240,580764589]
private def vx59:Vec:=![2044025258484,144073301639,19536084160,714398643]
private def vx60:Vec:=![1578100148452,122989368746,23811646855,580764745]
private def vx61:Vec:=![2079830115088,135226508722,23811651375,580764497]
private def vx62:Vec:=![2044025245433,144073273968,19536084374,714398490]
private def vx63:Vec:=![2981228574282,165167383862,21658692518,641556946]
private def vx64:Vec:=![0,0,0,784691784]
private def vx65:Vec:=![22461283544191,0,0,0]
private def rt0:Nat×Nat:=(170456489,1530393)
private def rt1:Nat×Nat:=(202924386,1261313)
private def rt2:Nat×Nat:=(250671290,991514)
private def rt3:Nat×Nat:=(146945252,1799051)
private def rt4:Nat×Nat:=(86442744,3161050)
private def rt5:Nat×Nat:=(129133709,2067441)
private def rt6:Nat×Nat:=(115173309,2335649)
private def rt7:Nat×Nat:=(105361200,2569748)
private def rt8:Nat×Nat:=(327800896,720331)
private def rt9:Nat×Nat:=(90837000,3005528)
private def rt10:Nat×Nat:=(103936890,2603729)
private def rt11:Nat×Nat:=(114479148,2352211)
private def rt12:Nat×Nat:=(72174219,3816638)
private def rt13:Nat×Nat:=(91309471,2989154)
private def rt14:Nat×Nat:=(84626878,3235155)
private def rt15:Nat×Nat:=(94698056,2871715)
private def rt16:Nat×Nat:=(86060491,3176650)
private def rt17:Nat×Nat:=(75620807,3634526)
private def rt18:Nat×Nat:=(66755472,4136398)
private def rt19:Nat×Nat:=(50134267,5549324)
private def rt20:Nat×Nat:=(114237810,2357968)
private def rt21:Nat×Nat:=(49697842,5601166)
private def rt22:Nat×Nat:=(52610033,5281656)
private def rt23:Nat×Nat:=(95834784,2838743)
private def rt24:Nat×Nat:=(133356951,2003804)
private def rt25:Nat×Nat:=(78706189,3488078)
private def rt26:Nat×Nat:=(132073982,2023136)
private def rt27:Nat×Nat:=(99072233,2744836)
private def rt28:Nat×Nat:=(77798909,3531142)
private def rt29:Nat×Nat:=(90348501,3022458)
private def rt30:Nat×Nat:=(76993370,3569377)
private def rt31:Nat×Nat:=(66983923,4122169)
private def rt32:Nat×Nat:=(71187020,3870561)
private def rt33:Nat×Nat:=(81309175,3370551)
private def rt34:Nat×Nat:=(115188429,2335359)
private def rt35:Nat×Nat:=(70703865,3896952)
private def rt36:Nat×Nat:=(70369262,3915229)
private def rt37:Nat×Nat:=(73344316,3752724)
private def rt38:Nat×Nat:=(92383772,2951922)
private def rt39:Nat×Nat:=(120593060,2231524)
private def rt40:Nat×Nat:=(144960945,1828951)
private def rt41:Nat×Nat:=(148475117,1781570)
private def rt42:Nat×Nat:=(148475046,1781570)
private def rt43:Nat×Nat:=(91821845,2971396)
private def rt44:Nat×Nat:=(100247837,2710736)
private def rt45:Nat×Nat:=(94390203,2882385)
private def rt46:Nat×Nat:=(130629444,2044903)
private def rt47:Nat×Nat:=(101466493,2675387)
private def rt48:Nat×Nat:=(83047550,3299608)
private def rt49:Nat×Nat:=(124638034,2153812)
private def rt50:Nat×Nat:=(189003151,1376686)
private def rt51:Nat×Nat:=(98939002,2748700)
private def rt52:Nat×Nat:=(85683555,3192032)
private def rt53:Nat×Nat:=(75674108,3631996)
private def rt54:Nat×Nat:=(170084695,1534641)
private def rt55:Nat×Nat:=(79877205,3432495)
private def rt56:Nat×Nat:=(54508736,5095690)
private def rt57:Nat×Nat:=(120593035,2231525)
private def rt58:Nat×Nat:=(120593006,2231525)
private def rt59:Nat×Nat:=(143752787,1847156)
private def rt60:Nat×Nat:=(144452507,1836613)
private def rt61:Nat×Nat:=(148895663,1776764)
private def rt62:Nat×Nat:=(69301710,3977812)
private def rt63:Nat×Nat:=(79310016,3459417)
private def rt64:Nat×Nat:=(112971090,2388190)
private def rt65:Nat×Nat:=(197334121,1307643)
private def rt66:Nat×Nat:=(164901219,1593872)
private def rt67:Nat×Nat:=(129391965,2063549)
private def rt68:Nat×Nat:=(60315086,4592846)
private def rt69:Nat×Nat:=(50105167,5552780)
private def rt70:Nat×Nat:=(129574098,2060805)
private def rt71:Nat×Nat:=(131771359,2027696)
private def rt72:Nat×Nat:=(92414726,2950849)
private def rt73:Nat×Nat:=(101423537,2676633)
private def rt74:Nat×Nat:=(109176096,2478732)
private def rt75:Nat×Nat:=(98645368,2757218)
private def rt76:Nat×Nat:=(121068532,2222390)
private def rt77:Nat×Nat:=(148832640,1777484)
private def rt78:Nat×Nat:=(162671243,1619353)
private def rt79:Nat×Nat:=(148895593,1776765)
private def rt80:Nat×Nat:=(138415562,1927579)
private def rt81:Nat×Nat:=(141146623,1886427)
private def rt82:Nat×Nat:=(143224833,1855111)
private def rt83:Nat×Nat:=(116494680,2310263)
private def rt84:Nat×Nat:=(143556490,1850114)
private def rt85:Nat×Nat:=(75040872,3662053)
private def rt86:Nat×Nat:=(63803673,4334579)
private def rt87:Nat×Nat:=(69281874,3979048)
private def rt88:Nat×Nat:=(64830953,4262213)
private def rt89:Nat×Nat:=(70950341,3883489)
private def rt90:Nat×Nat:=(69234522,3981997)
private def rt91:Nat×Nat:=(143331600,1853503)
private def rt92:Nat×Nat:=(144791334,1831507)
private def rt93:Nat×Nat:=(141146552,1886428)
private def rt94:Nat×Nat:=(94187686,2889403)
private def rt95:Nat×Nat:=(197334033,1307644)
private def rt96:Nat×Nat:=(143589300,1849620)
private def rt97:Nat×Nat:=(148832569,1777485)
private def rt98:Nat×Nat:=(150889197,1753984)
private def rt99:Nat×Nat:=(136583869,1955180)
private def rt100:Nat×Nat:=(70519449,3907026)
private def rt101:Nat×Nat:=(143589371,1849618)
private def rt102:Nat×Nat:=(99016711,2746446)
private def rt103:Nat×Nat:=(92301423,2954776)
private def rt104:Nat×Nat:=(184074986,1417529)
private def rt105:Nat×Nat:=(92624171,2943590)
private def rt106:Nat×Nat:=(89300947,3058763)
private def rt107:Nat×Nat:=(92327484,2953872)
private def rt108:Nat×Nat:=(93952079,2897569)
private def rt109:Nat×Nat:=(89924229,3037162)
private def rt110:Nat×Nat:=(197334081,1307643)
private def rt111:Nat×Nat:=(96490363,2819727)
private def rt112:Nat×Nat:=(146985449,1798592)
private def rt113:Nat×Nat:=(146985420,1798592)
private def rt114:Nat×Nat:=(61249507,4518925)
private def rt115:Nat×Nat:=(68279895,4041453)
private def rt116:Nat×Nat:=(66320951,4163461)
private def rt117:Nat×Nat:=(92746993,2939333)
private def rt118:Nat×Nat:=(74537096,3687571)
private def rt119:Nat×Nat:=(76278643,3603302)
private def rt120:Nat×Nat:=(85311469,3207217)
private def rt121:Nat×Nat:=(73940560,3720156)
private def rt122:Nat×Nat:=(151627587,1745547)
private def rt123:Nat×Nat:=(145029616,1827916)
private def rt124:Nat×Nat:=(151627658,1745546)
private def rt125:Nat×Nat:=(52397154,5304672)
private def rt126:Nat×Nat:=(59981979,4619198)
private def rt127:Nat×Nat:=(70490985,3908580)
private def rt128:Nat×Nat:=(98948825,2748415)
private def rt129:Nat×Nat:=(92787235,2937939)
private def rt130:Nat×Nat:=(90364877,3021891)
private def rt131:Nat×Nat:=(88048278,3102177)
private def rt132:Nat×Nat:=(93193291,2923866)
private def rt133:Nat×Nat:=(76034605,3614885)
private def rt134:Nat×Nat:=(86722981,3149613)
private def rt135:Nat×Nat:=(79052565,3471637)
private def rt136:Nat×Nat:=(85607594,3195132)
private def rt137:Nat×Nat:=(98954016,2748265)
private def rt138:Nat×Nat:=(95842052,2838532)
private def rt139:Nat×Nat:=(92712781,2940519)
private def rt140:Nat×Nat:=(93580979,2910430)
private def rt141:Nat×Nat:=(94073536,2893359)
private def rt142:Nat×Nat:=(94073953,2893345)
private def rt143:Nat×Nat:=(101379061,2677923)
private def rt144:Nat×Nat:=(73645886,3736252)
private def rt145:Nat×Nat:=(79765678,3437789)
private def rt146:Nat×Nat:=(86253712,3168764)
private def rt147:Nat×Nat:=(86433020,3161447)
private def rt148:Nat×Nat:=(99557120,2730771)
private def rt149:Nat×Nat:=(91652552,2977264)
private def rt150:Nat×Nat:=(86202511,3170854)
private def rt151:Nat×Nat:=(134187230,1991293)
private def rt152:Nat×Nat:=(86967603,3139630)
private def rt153:Nat×Nat:=(159705574,1653241)
private def rt154:Nat×Nat:=(69610023,3958610)
private def rt155:Nat×Nat:=(69392415,3972163)
private def rt156:Nat×Nat:=(60967165,4541261)
private def rt157:Nat×Nat:=(64988846,4251091)
private def rt158:Nat×Nat:=(78830843,3482161)
private def rt159:Nat×Nat:=(107610513,2516083)
private def rt160:Nat×Nat:=(212111390,1209401)
private def rt161:Nat×Nat:=(98828143,2751916)
private def rt162:Nat×Nat:=(68293373,4040614)
private def rt163:Nat×Nat:=(82472616,3323071)
private def rt164:Nat×Nat:=(85658493,3193055)
private def rt165:Nat×Nat:=(87262262,3129418)
private def rt166:Nat×Nat:=(97170829,2799989)
private def rt167:Nat×Nat:=(81724463,3353603)
private def rt168:Nat×Nat:=(88499318,3086546)
private def rt169:Nat×Nat:=(88388459,3090388)
private def rt170:Nat×Nat:=(85534646,3198109)
private def rt171:Nat×Nat:=(135479107,1971826)
private def rt172:Nat×Nat:=(80404011,3407490)
private def rt173:Nat×Nat:=(136775965,1952285)
private def rt174:Nat×Nat:=(152523754,1735307)
private def rt175:Nat×Nat:=(146311146,1808606)
private def rt176:Nat×Nat:=(152523825,1735306)
private def rt177:Nat×Nat:=(141536357,1880554)
private def rt178:Nat×Nat:=(137896872,1935395)
private def rt179:Nat×Nat:=(141536428,1880553)
private def rt180:Nat×Nat:=(141473333,1881504)
private def rt181:Nat×Nat:=(141473404,1881503)
private def rt182:Nat×Nat:=(88329557,3092429)
private def rt183:Nat×Nat:=(129152311,2067160)
private def rt184:Nat×Nat:=(67906497,4064709)
private def rt185:Nat×Nat:=(103257412,2623439)
private def rt186:Nat×Nat:=(151564563,1746267)
private def rt187:Nat×Nat:=(145551925,1820046)
private def rt188:Nat×Nat:=(151564634,1746266)
private def rt189:Nat×Nat:=(138235699,1930289)
private def rt190:Nat×Nat:=(178925601,1460205)
private def rt191:Nat×Nat:=(142831105,1861044)
private def rt192:Nat×Nat:=(143461670,1851543)
private def rt193:Nat×Nat:=(240521668,1048865)
private def rt194:Nat×Nat:=(183819675,1419645)
private def rt195:Nat×Nat:=(127263974,2103362)
private def rt196:Nat×Nat:=(128592742,2077834)
private def rt197:Nat×Nat:=(85379205,3204453)
private def rt198:Nat×Nat:=(108564552,2493322)
private def rt199:Nat×Nat:=(107007885,2530461)
private def rt200:Nat×Nat:=(71863297,3833621)
private def rt201:Nat×Nat:=(56224555,4936159)
private def rt202:Nat×Nat:=(111472855,2423935)
private def rt203:Nat×Nat:=(67661283,4079982)
private def rt204:Nat×Nat:=(118646354,2268925)
private def rt205:Nat×Nat:=(89025158,3068321)
private def rt206:Nat×Nat:=(128828481,2073305)
private def rt207:Nat×Nat:=(104746283,2584419)
private def rt208:Nat×Nat:=(136321246,1959137)
private def rt209:Nat×Nat:=(105303406,2571127)
private def rt210:Nat×Nat:=(136586773,1955136)
private def rt211:Nat×Nat:=(107699471,2513961)
private def rt212:Nat×Nat:=(137728750,1937928)
private def rt213:Nat×Nat:=(129282974,2065192)
private def rt214:Nat×Nat:=(79868210,3432922)
private def rt215:Nat×Nat:=(92308687,2954524)
private def rt216:Nat×Nat:=(80096559,3422084)
private def rt217:Nat×Nat:=(82057930,3339994)
private def rt218:Nat×Nat:=(91515402,2982017)
private def rt219:Nat×Nat:=(79724477,3439745)
private def rt220:Nat×Nat:=(92647763,2942772)
private def rt221:Nat×Nat:=(70215956,3923603)
private def rt222:Nat×Nat:=(94259699,2886907)
private def rt223:Nat×Nat:=(70970726,3882376)
private def rt224:Nat×Nat:=(73774600,3729221)
private def rt225:Nat×Nat:=(130527287,2046442)
private def rt226:Nat×Nat:=(93635813,2908530)
private def rt227:Nat×Nat:=(89775783,3042307)
private def rt228:Nat×Nat:=(79282660,3460715)
private def rt229:Nat×Nat:=(72496396,3799040)
private def rt230:Nat×Nat:=(91752854,2973787)
private def rt231:Nat×Nat:=(80191833,3417561)
private def rt232:Nat×Nat:=(90752092,3008471)
private def rt233:Nat×Nat:=(79574257,3446875)
private def rt234:Nat×Nat:=(96490384,2819726)
private def rt235:Nat×Nat:=(89949199,3036297)
private def rt236:Nat×Nat:=(91531424,2981462)
private def rt237:Nat×Nat:=(65768133,4197891)
private def rt238:Nat×Nat:=(93079659,2927804)
private def rt239:Nat×Nat:=(88505974,3086315)
private def rt240:Nat×Nat:=(91824627,2971300)
private def rt241:Nat×Nat:=(87800835,3110753)
private def rt242:Nat×Nat:=(91872899,2969627)
private def rt243:Nat×Nat:=(92958109,2932017)
private def rt244:Nat×Nat:=(93613808,2909292)
private def rt245:Nat×Nat:=(93907403,2899117)
private def rt246:Nat×Nat:=(108305539,2499501)
private def rt247:Nat×Nat:=(70274059,3920430)
private def rt248:Nat×Nat:=(75700394,3630748)
private def rt249:Nat×Nat:=(74188402,3706618)
private def rt250:Nat×Nat:=(80152873,3419411)
private def rt251:Nat×Nat:=(80529953,3402351)
private def rt252:Nat×Nat:=(100248144,2710727)
private def rt253:Nat×Nat:=(81874219,3347491)
private def rt254:Nat×Nat:=(88846045,3074529)
private def rt255:Nat×Nat:=(80069522,3423367)
private def rt256:Nat×Nat:=(150242275,1761377)
private def rt257:Nat×Nat:=(168336106,1554622)
private def rt258:Nat×Nat:=(196648952,1313321)
private def rt259:Nat×Nat:=(99627748,2728722)
private def rt260:Nat×Nat:=(82976916,3302490)
private def rt261:Nat×Nat:=(86399561,3162812)
private def rt262:Nat×Nat:=(133339793,2004062)
private def rt263:Nat×Nat:=(156986267,1684314)
private def rt264:Nat×Nat:=(150397423,1759604)
private def rt265:Nat×Nat:=(90445027,3019113)
private def rt266:Nat×Nat:=(69315098,3976978)
private def rt267:Nat×Nat:=(81142838,3377339)
private def rt268:Nat×Nat:=(99236670,2740066)
private def rt269:Nat×Nat:=(127694509,2095091)
private def rt270:Nat×Nat:=(87542235,3119715)
private def rt271:Nat×Nat:=(51924385,5355785)
private def rt272:Nat×Nat:=(85148980,3213848)
private def rt273:Nat×Nat:=(121532919,2213468)
private def rt274:Nat×Nat:=(119110562,2260006)
private def rt275:Nat×Nat:=(127817917,2092720)
private def rt276:Nat×Nat:=(162102636,1625851)
private def rt277:Nat×Nat:=(121938976,2205667)
private def rt278:Nat×Nat:=(142983495,1858748)
private def rt279:Nat×Nat:=(159145382,1659643)
private def rt280:Nat×Nat:=(113614634,2372836)
private def rt281:Nat×Nat:=(105299610,2571217)
private def rt282:Nat×Nat:=(120566188,2232041)
private def rt283:Nat×Nat:=(120462860,2234026)
private def rt284:Nat×Nat:=(147572122,1791888)
private def rt285:Nat×Nat:=(147438394,1793416)
private def rt286:Nat×Nat:=(135818404,1966714)
private def rt287:Nat×Nat:=(190256413,1366300)
private def rt288:Nat×Nat:=(97815051,2781302)
private def rt289:Nat×Nat:=(136230064,1960511)
private def rt290:Nat×Nat:=(136230135,1960510)
private def rt291:Nat×Nat:=(57940582,4784677)
private def rt292:Nat×Nat:=(87409312,3124322)
private def rt293:Nat×Nat:=(176025723,1484238)
private def rt294:Nat×Nat:=(81810614,3350087)
private def rt295:Nat×Nat:=(92008701,2964921)
private def rt296:Nat×Nat:=(77777790,3532144)
private def rt297:Nat×Nat:=(74079527,3712565)
private def rt298:Nat×Nat:=(102859197,2634989)
private def rt299:Nat×Nat:=(88107081,3100139)
private def rt300:Nat×Nat:=(94076827,2893245)
private def rt301:Nat×Nat:=(148827737,1777540)
private def rt302:Nat×Nat:=(130654359,2044527)
private def rt303:Nat×Nat:=(191584321,1355295)
private def rt304:Nat×Nat:=(240521619,1048866)
private def rt305:Nat×Nat:=(178063838,1467347)
private def rt306:Nat×Nat:=(75765607,3627653)
private def rt307:Nat×Nat:=(75386877,3645629)
private def rt308:Nat×Nat:=(79697742,3441014)
private def rt309:Nat×Nat:=(92749576,2939244)
private def rt310:Nat×Nat:=(92815013,2936976)
private def rt311:Nat×Nat:=(107317082,2523084)
private def rt312:Nat×Nat:=(92607754,2944159)
private def rt313:Nat×Nat:=(93750640,2904550)
private def rt314:Nat×Nat:=(71296346,3864590)
private def rt315:Nat×Nat:=(245057255,1023236)
private def rt316:Nat×Nat:=(144268351,1839387)
private def rt317:Nat×Nat:=(138473981,1926699)
private def rt318:Nat×Nat:=(144268422,1839386)
private def rt319:Nat×Nat:=(214271395,1197196)
private def rt320:Nat×Nat:=(145195259,1825420)
private def rt321:Nat×Nat:=(139765763,1907234)
private def rt322:Nat×Nat:=(145195330,1825419)
private def rt323:Nat×Nat:=(144205327,1840337)
private def rt324:Nat×Nat:=(138996290,1918828)
private def rt325:Nat×Nat:=(144205398,1840336)
private def rt326:Nat×Nat:=(163323189,1611904)
private def rt327:Nat×Nat:=(159368892,1657089)
private def rt328:Nat×Nat:=(240888334,1046793)
private def rt329:Nat×Nat:=(129158383,2067069)
private def rt330:Nat×Nat:=(135483261,1971764)
private def rt331:Nat×Nat:=(100866106,2692802)
private def rt332:Nat×Nat:=(141136486,1886579)
private def rt333:Nat×Nat:=(100844633,2693425)
private def rt334:Nat×Nat:=(137372545,1943296)
private def rt335:Nat×Nat:=(134643798,1984413)
private def rt336:Nat×Nat:=(138664422,1923829)
private def rt337:Nat×Nat:=(133613694,1999935)
private def rt338:Nat×Nat:=(138067842,1932819)
private def rt339:Nat×Nat:=(108938046,2484411)
private def rt340:Nat×Nat:=(133695581,1998701)
private def rt341:Nat×Nat:=(152895165,1731063)
private def rt342:Nat×Nat:=(147592264,1791658)
private def rt343:Nat×Nat:=(146070165,1812237)
private def rt344:Nat×Nat:=(145814693,1816087)
private def rt345:Nat×Nat:=(146202211,1810247)
private def rt346:Nat×Nat:=(144202978,1840372)
private def rt347:Nat×Nat:=(146202282,1810246)
private def rt348:Nat×Nat:=(152134852,1739751)
private def rt349:Nat×Nat:=(145569167,1819786)
private def rt350:Nat×Nat:=(186041274,1401233)
private def rt351:Nat×Nat:=(155249877,1704156)
private def rt352:Nat×Nat:=(147220279,1795908)
private def rt353:Nat×Nat:=(155249948,1704155)
private def rt354:Nat×Nat:=(152488902,1735705)
private def rt355:Nat×Nat:=(146299523,1808781)
private def rt356:Nat×Nat:=(152488973,1735704)
private def rt357:Nat×Nat:=(89131202,3064646)
private def rt358:Nat×Nat:=(62054866,4457773)
private def rt359:Nat×Nat:=(77345199,3552677)
private def rt360:Nat×Nat:=(170280320,1532406)
private def rt361:Nat×Nat:=(170767162,1527818)
private def rt362:Nat×Nat:=(169973878,1535908)
private def rt363:Nat×Nat:=(124065515,2164811)
private def rt364:Nat×Nat:=(77543771,3543252)
private def rt365:Nat×Nat:=(41046386,6810686)
private def rt366:Nat×Nat:=(67310530,4101827)
private def rt367:Nat×Nat:=(149957806,1764627)
private def rt368:Nat×Nat:=(117477950,2291372)
private def rt369:Nat×Nat:=(82409475,3325647)
private def rt370:Nat×Nat:=(46903210,5944064)
private def rt371:Nat×Nat:=(76914930,3573100)
private def rt372:Nat×Nat:=(129948144,2055169)
private def rt373:Nat×Nat:=(128947382,2071021)
private def rt374:Nat×Nat:=(128144489,2086446)
private def rt375:Nat×Nat:=(117056486,2299469)
private def rt376:Nat×Nat:=(135150317,1976781)
private def rt377:Nat×Nat:=(94127381,2891493)
private def rt378:Nat×Nat:=(68017499,4057796)
private def rt379:Nat×Nat:=(84777026,3229028)
private def rt380:Nat×Nat:=(157526112,1678146)
private def rt381:Nat×Nat:=(156271080,1692487)
private def rt382:Nat×Nat:=(197803404,1303754)
private def rt383:Nat×Nat:=(157404562,1679535)
private def rt384:Nat×Nat:=(131266938,2035297)
private def rt385:Nat×Nat:=(136925795,1950027)
private def rt386:Nat×Nat:=(140449490,1896931)
private def rt387:Nat×Nat:=(141832325,1876094)
private def rt388:Nat×Nat:=(121857385,2207234)
private def rt389:Nat×Nat:=(226597402,1127546)
private def rt390:Nat×Nat:=(134889156,1980716)
private def rt391:Nat×Nat:=(129397669,2063463)
private def rt392:Nat×Nat:=(135646964,1969297)
private def rt393:Nat×Nat:=(97932610,2777892)
private def rt394:Nat×Nat:=(134393891,1988179)
private def rt395:Nat×Nat:=(138493452,1926405)
private def rt396:Nat×Nat:=(142583185,1864780)
private def rt397:Nat×Nat:=(143292059,1854098)
private def rt398:Nat×Nat:=(142087920,1872243)
private def rt399:Nat×Nat:=(142953232,1859204)
private def rt400:Nat×Nat:=(164337136,1600318)
private def rt401:Nat×Nat:=(277114210,898542)
private def rt402:Nat×Nat:=(286025709,867210)
private def rt403:Nat×Nat:=(310562400,780940)
private def rt404:Nat×Nat:=(211870052,1210765)
private def rt405:Nat×Nat:=(157557880,1677783)
private def rt406:Nat×Nat:=(187837330,1386348)
private def rt407:Nat×Nat:=(244200896,1028075)
private def rt408:Nat×Nat:=(100505194,2703271)
private def rt409:Nat×Nat:=(74716971,3677746)
private def rt410:Nat×Nat:=(191268054,1357916)
private def rt411:Nat×Nat:=(169966649,1535990)
private def rt412:Nat×Nat:=(163518685,1609670)
private def rt413:Nat×Nat:=(178684263,1462205)
private def rt414:Nat×Nat:=(218208617,1174948)
private def rt415:Nat×Nat:=(112418916,2401364)
private def rt416:Nat×Nat:=(119109333,2260030)
private def rt417:Nat×Nat:=(160726045,1641581)
private def rt418:Nat×Nat:=(76514540,3592105)
private def rt419:Nat×Nat:=(77084709,3565042)
private def rt420:Nat×Nat:=(79306959,3459562)
private def rt421:Nat×Nat:=(77475759,3546480)
private def rt422:Nat×Nat:=(94167109,2890116)
private def rt423:Nat×Nat:=(85341131,3206007)
private def rt424:Nat×Nat:=(75262855,3651516)
private def rt425:Nat×Nat:=(75819118,3625113)
private def rt426:Nat×Nat:=(128710844,2075565)
private def rt427:Nat×Nat:=(135177083,1976377)
private def rt428:Nat×Nat:=(66813178,4132804)
private def rt429:Nat×Nat:=(99283519,2738707)
private def rt430:Nat×Nat:=(70408861,3913066)
private def rt431:Nat×Nat:=(70433028,3911746)
private def rt432:Nat×Nat:=(70797515,3891837)
private def rt433:Nat×Nat:=(71354309,3861423)
private def rt434:Nat×Nat:=(132755461,2012867)
private def rt435:Nat×Nat:=(68736386,4013022)
private def rt436:Nat×Nat:=(65426454,4220264)
private def rt437:Nat×Nat:=(72078875,3821846)
private def rt438:Nat×Nat:=(72430201,3802655)
private def rt439:Nat×Nat:=(72456664,3801210)
private def rt440:Nat×Nat:=(73738949,3731168)
private def rt441:Nat×Nat:=(77866770,3527921)
private def rt442:Nat×Nat:=(87679783,3114948)
private def rt443:Nat×Nat:=(72962168,3773598)
private def rt444:Nat×Nat:=(76010861,3616012)
private def rt445:Nat×Nat:=(75914335,3620594)
private def rt446:Nat×Nat:=(71596237,3848209)
private def rt447:Nat×Nat:=(75349842,3647387)
private def rt448:Nat×Nat:=(66005292,4183121)
private def rt449:Nat×Nat:=(66029459,4181615)
private def rt450:Nat×Nat:=(68184376,4047402)
private def rt451:Nat×Nat:=(122400480,2196800)
private def rt452:Nat×Nat:=(65635769,4206135)
private def rt453:Nat×Nat:=(71637537,3845953)
private def rt454:Nat×Nat:=(72726054,3786495)
private def rt455:Nat×Nat:=(75216428,3653720)
private def rt456:Nat×Nat:=(73105199,3765785)
private def rt457:Nat×Nat:=(75201084,3654448)
private def rt458:Nat×Nat:=(75757878,3628020)
private def rt459:Nat×Nat:=(286582832,865251)
private def rt460:Nat×Nat:=(113307201,2380171)
private def rt461:Nat×Nat:=(140401421,1897655)
private def rt462:Nat×Nat:=(148385094,1782598)
private def rt463:Nat×Nat:=(120099851,2241000)
private def rt464:Nat×Nat:=(73394339,3749992)
private def rt465:Nat×Nat:=(161404962,1633823)
private def rt466:Nat×Nat:=(98636351,2757479)
private def rt467:Nat×Nat:=(92657330,2942441)
private def rt468:Nat×Nat:=(89316511,3058224)
private def rt469:Nat×Nat:=(230989193,1102730)
private def rt470:Nat×Nat:=(114448063,2352952)
private def rt471:Nat×Nat:=(69940469,3938651)
private def rt472:Nat×Nat:=(160641081,1642552)
private def rt473:Nat×Nat:=(98169535,2771020)
private def rt474:Nat×Nat:=(79295297,3460116)
private def rt475:Nat×Nat:=(73992764,3717304)
private def rt476:Nat×Nat:=(113451731,2376723)
private def rt477:Nat×Nat:=(140396548,1897729)
private def rt478:Nat×Nat:=(69331600,3975951)
private def rt479:Nat×Nat:=(167432572,1564947)
private def rt480:Nat×Nat:=(102319891,2650633)
private def rt481:Nat×Nat:=(152391372,1736819)
private def rt482:Nat×Nat:=(188584353,1380157)
private def rt483:Nat×Nat:=(93128046,2926127)
private def rt484:Nat×Nat:=(92001400,2965174)
private def rt485:Nat×Nat:=(69913304,3940135)
private def rt486:Nat×Nat:=(147004062,1798379)
private def rt487:Nat×Nat:=(144052938,1842633)
private def rt488:Nat×Nat:=(147004133,1798378)
private def rt489:Nat×Nat:=(146052574,1812502)
private def rt490:Nat×Nat:=(143851945,1845662)
private def rt491:Nat×Nat:=(146052645,1812501)
private def rt492:Nat×Nat:=(74048550,3714257)
private def rt493:Nat×Nat:=(150043277,1763651)
private def rt494:Nat×Nat:=(144694945,1832959)
private def rt495:Nat×Nat:=(150043348,1763650)
private def rt496:Nat×Nat:=(151066954,1751953)
private def rt497:Nat×Nat:=(144873632,1830267)
private def rt498:Nat×Nat:=(155276547,1703851)
private def rt499:Nat×Nat:=(145800426,1816302)
private def rt500:Nat×Nat:=(155276618,1703850)
private def rt501:Nat×Nat:=(149753530,1766961)
private def rt502:Nat×Nat:=(144633738,1833882)
private def rt503:Nat×Nat:=(149753601,1766961)
private def rt504:Nat×Nat:=(134685674,1983782)
private def rt505:Nat×Nat:=(79147453,3467133)
private def rt506:Nat×Nat:=(73923419,3721092)
private def rt507:Nat×Nat:=(64640106,4275657)
private def rt508:Nat×Nat:=(62295200,4440843)
private def rt509:Nat×Nat:=(71112722,3874620)
private def rt510:Nat×Nat:=(72130133,3819046)
private def rt511:Nat×Nat:=(74214809,3705176)
private def rt512:Nat×Nat:=(85027329,3218813)
private def rt513:Nat×Nat:=(71416064,3858050)
private def rt514:Nat×Nat:=(92517350,2947292)
private def rt515:Nat×Nat:=(73980274,3717986)
private def rt516:Nat×Nat:=(65082986,4244459)
private def rt517:Nat×Nat:=(73011820,3770886)
private def rt518:Nat×Nat:=(78900109,3478873)
private def rt519:Nat×Nat:=(76354528,3599700)
private def rt520:Nat×Nat:=(81417751,3366120)
private def rt521:Nat×Nat:=(81650064,3356639)
private def rt522:Nat×Nat:=(83247052,3291466)
private def rt523:Nat×Nat:=(98653716,2756976)
private def rt524:Nat×Nat:=(89866673,3039157)
private def rt525:Nat×Nat:=(80651641,3397385)
private def rt526:Nat×Nat:=(196912154,1311140)
private def rt527:Nat×Nat:=(73687146,3733998)
private def rt528:Nat×Nat:=(99042076,2745711)
private def rt529:Nat×Nat:=(99161704,2742241)
private def rt530:Nat×Nat:=(135935485,1964950)
private def rt531:Nat×Nat:=(147769719,1789630)
private def rt532:Nat×Nat:=(156826425,1686141)
private def rt533:Nat×Nat:=(236302449,1072707)
private def rt534:Nat×Nat:=(95884880,2837290)
private def rt535:Nat×Nat:=(131425706,2032904)
private def rt536:Nat×Nat:=(109296760,2475853)
private def rt537:Nat×Nat:=(144804696,1831306)
private def rt538:Nat×Nat:=(144811871,1831197)
private def rt539:Nat×Nat:=(129645589,2059728)
private def rt540:Nat×Nat:=(135816575,1966741)
private def rt541:Nat×Nat:=(93004252,2930418)
private def rt542:Nat×Nat:=(93686573,2906770)
private def rt543:Nat×Nat:=(99072920,2744816)
private def rt544:Nat×Nat:=(95885129,2837282)
private def rt545:Nat×Nat:=(243508968,1031985)
private def rt546:Nat×Nat:=(79547741,3448133)
private def rt547:Nat×Nat:=(82541580,3320256)
private def rt548:Nat×Nat:=(138832279,1921300)
private def rt549:Nat×Nat:=(96491094,2819706)
private def rt550:Nat×Nat:=(87665861,3115431)
private def rt551:Nat×Nat:=(79696266,3441084)
private def rt552:Nat×Nat:=(82586500,3318423)
private def rt553:Nat×Nat:=(96491324,2819699)
private def rt554:Nat×Nat:=(87665930,3115428)
private def rt555:Nat×Nat:=(79861819,3433226)
private def rt556:Nat×Nat:=(82636569,3316380)
private def rt557:Nat×Nat:=(96491069,2819706)
private def rt558:Nat×Nat:=(87665853,3115431)
private def rt559:Nat×Nat:=(99074241,2744778)
private def rt560:Nat×Nat:=(95885607,2837269)
private def rt561:Nat×Nat:=(66328449,4162994)
private def rt562:Nat×Nat:=(91591568,2979377)
private def rt563:Nat×Nat:=(81675748,3355591)
private def rt564:Nat×Nat:=(77865850,3527965)
private def rt565:Nat×Nat:=(85978296,3180004)
private def rt566:Nat×Nat:=(60569451,4572724)
private def rt567:Nat×Nat:=(70114841,3929126)
private def rt568:Nat×Nat:=(78136921,3515098)
private def rt569:Nat×Nat:=(85832939,3185936)
private def rt570:Nat×Nat:=(74511417,3688974)
private def rt571:Nat×Nat:=(75916750,3620479)
private def rt572:Nat×Nat:=(72106852,3820318)
private def rt573:Nat×Nat:=(80219298,3416258)
private def rt574:Nat×Nat:=(65362358,4224779)
private def rt575:Nat×Nat:=(61096420,4531036)
private def rt576:Nat×Nat:=(104063087,2600718)
private def rt577:Nat×Nat:=(70225390,3923088)
private def rt578:Nat×Nat:=(75354721,3647156)
private def rt579:Nat×Nat:=(83247728,3291438)
private def rt580:Nat×Nat:=(69478936,3966774)
private def rt581:Nat×Nat:=(72382906,3805239)
private def rt582:Nat×Nat:=(73791725,3728285)
private def rt583:Nat×Nat:=(69009632,3996003)
private def rt584:Nat×Nat:=(73885979,3723137)
private def rt585:Nat×Nat:=(60462778,4581162)
private def rt586:Nat×Nat:=(56118530,4945518)
private def rt587:Nat×Nat:=(65663920,4204382)
private def rt588:Nat×Nat:=(73685487,3734088)
private def rt589:Nat×Nat:=(81381649,3367593)
private def rt590:Nat×Nat:=(69859223,3943089)
private def rt591:Nat×Nat:=(71465829,3855332)
private def rt592:Nat×Nat:=(67655931,4080315)
private def rt593:Nat×Nat:=(75768377,3627521)
private def rt594:Nat×Nat:=(56692851,4894820)
private def rt595:Nat×Nat:=(65821821,4194548)
private def rt596:Nat×Nat:=(70951152,3883445)
private def rt597:Nat×Nat:=(79914290,3430735)
private def rt598:Nat×Nat:=(65378504,4223641)
private def rt599:Nat×Nat:=(69402724,3971521)
private def rt600:Nat×Nat:=(64616544,4277317)
private def rt601:Nat×Nat:=(69482410,3966558)
private def rt602:Nat×Nat:=(62237918,4444878)
private def rt603:Nat×Nat:=(87501037,3121143)
private def rt604:Nat×Nat:=(77585217,3541285)
private def rt605:Nat×Nat:=(73775319,3729182)
private def rt606:Nat×Nat:=(81887765,3346938)
private def rt607:Nat×Nat:=(60522099,4576470)
private def rt608:Nat×Nat:=(70067489,3931713)
private def rt609:Nat×Nat:=(78089056,3517370)
private def rt610:Nat×Nat:=(85785218,3187883)
private def rt611:Nat×Nat:=(74364044,3697024)
private def rt612:Nat×Nat:=(75869398,3622726)
private def rt613:Nat×Nat:=(72059500,3822904)
private def rt614:Nat×Nat:=(80171946,3418505)
private def rt615:Nat×Nat:=(233889459,1086341)
private def rt616:Nat×Nat:=(156212946,1693151)
private def rt617:Nat×Nat:=(288978897,856827)
private def rt618:Nat×Nat:=(148623596,1779873)
private def rt619:Nat×Nat:=(155210426,1704607)
private def rt620:Nat×Nat:=(141629508,1879150)
private def rt621:Nat×Nat:=(151569741,1746208)
private def rt622:Nat×Nat:=(128881107,2072294)
private def rt623:Nat×Nat:=(69712932,3952200)
private def rt624:Nat×Nat:=(177993698,1467928)
private def rt625:Nat×Nat:=(87674081,3115146)
private def rt626:Nat×Nat:=(88258770,3094882)
private def rt627:Nat×Nat:=(128453098,2080517)
private def rt628:Nat×Nat:=(135000751,1979034)
private def rt629:Nat×Nat:=(93882356,2899985)
private def rt630:Nat×Nat:=(95422148,2850712)
private def rt631:Nat×Nat:=(167462783,1564601)
private def rt632:Nat×Nat:=(96478215,2820079)
private def rt633:Nat×Nat:=(50003383,5564871)
private def rt634:Nat×Nat:=(75634723,3633865)
private def rt635:Nat×Nat:=(152719234,1733073)
private def rt636:Nat×Nat:=(92603664,2944301)
private def rt637:Nat×Nat:=(93745458,2904730)
private def rt638:Nat×Nat:=(136584888,1955164)
private def rt639:Nat×Nat:=(95041748,2861746)
private def rt640:Nat×Nat:=(91076147,2997240)
private def rt641:Nat×Nat:=(99102850,2743948)
private def rt642:Nat×Nat:=(102996889,2630995)
private def rt643:Nat×Nat:=(89778972,3042196)
private def rt644:Nat×Nat:=(73796052,3728049)
private def rt645:Nat×Nat:=(143549505,1850219)
private def rt646:Nat×Nat:=(116447916,2311161)
private def rt647:Nat×Nat:=(94646531,2873501)
private def rt648:Nat×Nat:=(92856530,2935537)
private def rt649:Nat×Nat:=(92950799,2932270)
private def rt650:Nat×Nat:=(104586074,2588241)
private def rt651:Nat×Nat:=(125335095,2140420)
private def rt652:Nat×Nat:=(93081669,2927735)
private def rt653:Nat×Nat:=(100540920,2702234)
private def rt654:Nat×Nat:=(89673585,3045849)
private def rt655:Nat×Nat:=(79677264,3441986)
private def rt656:Nat×Nat:=(82535905,3320488)
private def rt657:Nat×Nat:=(132091597,2022870)
private def rt658:Nat×Nat:=(91914032,2968201)
private def rt659:Nat×Nat:=(98649741,2757091)
private def rt660:Nat×Nat:=(102959645,2632076)
private def rt661:Nat×Nat:=(89749653,3043213)
private def rt662:Nat×Nat:=(75550099,3637882)
private def rt663:Nat×Nat:=(91758419,2973595)
private def rt664:Nat×Nat:=(95721971,2842015)
private def rt665:Nat×Nat:=(137589486,1940027)
private def rt666:Nat×Nat:=(152588351,1734569)
private def rt667:Nat×Nat:=(95093160,2860255)
private def rt668:Nat×Nat:=(162875181,1617023)
private def rt669:Nat×Nat:=(150437052,1759151)
private def rt670:Nat×Nat:=(145566493,1819827)
private def rt671:Nat×Nat:=(150437123,1759150)
private def rt672:Nat×Nat:=(149493771,1769930)
private def rt673:Nat×Nat:=(145258635,1824466)
private def rt674:Nat×Nat:=(149493842,1769929)
private def rt675:Nat×Nat:=(152134923,1739750)
private def rt676:Nat×Nat:=(149689717,1767691)
private def rt677:Nat×Nat:=(145322586,1823502)
private def rt678:Nat×Nat:=(149689787,1767690)
private def rt679:Nat×Nat:=(114536518,2350842)
private def rt680:Nat×Nat:=(95615104,2845115)
private def rt681:Nat×Nat:=(99559051,2730715)
private def rt682:Nat×Nat:=(146511414,1805588)
private def rt683:Nat×Nat:=(144145121,1841244)
private def rt684:Nat×Nat:=(146511485,1805587)
private def rt685:Nat×Nat:=(151287119,1749437)
private def rt686:Nat×Nat:=(152009848,1741179)
private def rt687:Nat×Nat:=(145007593,1828248)
private def rt688:Nat×Nat:=(152009919,1741178)
private def rt689:Nat×Nat:=(152188369,1739139)
private def rt690:Nat×Nat:=(145195285,1825420)
private def rt691:Nat×Nat:=(254005691,979790)
private def rt692:Nat×Nat:=(99191370,2741380)
private def rt693:Nat×Nat:=(69174172,3985755)
private def rt694:Nat×Nat:=(86218704,3170193)
private def rt695:Nat×Nat:=(297645594,826355)
private def rt696:Nat×Nat:=(241553595,1043034)
private def rt697:Nat×Nat:=(141569430,1880056)
private def rt698:Nat×Nat:=(87603938,3117577)
private def rt699:Nat×Nat:=(46448258,6003191)
private def rt700:Nat×Nat:=(76168871,3608512)
private def rt701:Nat×Nat:=(131680201,2029069)
private def rt702:Nat×Nat:=(151067025,1751952)
private def rt703:Nat×Nat:=(182236180,1432768)
private def rt704:Nat×Nat:=(254113250,979412)
private def rt705:Nat×Nat:=(138842975,1921139)
private def rt706:Nat×Nat:=(137647343,1939155)
private def rt707:Nat×Nat:=(138843046,1921138)
private def rt708:Nat×Nat:=(143300603,1853970)
private def rt709:Nat×Nat:=(139017840,1918504)
private def rt710:Nat×Nat:=(143300674,1853969)
private def rt711:Nat×Nat:=(144302170,1838878)
private def rt712:Nat×Nat:=(138721105,1922975)
private def rt713:Nat×Nat:=(144302240,1838877)
private def rt714:Nat×Nat:=(145053463,1827557)
private def rt715:Nat×Nat:=(138604447,1924733)
private def rt716:Nat×Nat:=(145053534,1827556)
private def rt717:Nat×Nat:=(144806358,1831281)
private def rt718:Nat×Nat:=(139023784,1918414)
private def rt719:Nat×Nat:=(144806428,1831280)
private def rt720:Nat×Nat:=(147921383,1787897)
private def rt721:Nat×Nat:=(140674897,1893535)
private def rt722:Nat×Nat:=(147921454,1787896)
private def rt723:Nat×Nat:=(143065401,1857514)
private def rt724:Nat×Nat:=(138740660,1922680)
private def rt725:Nat×Nat:=(143065472,1857513)
private def rt726:Nat×Nat:=(102451005,2646830)
private def rt727:Nat×Nat:=(64562574,4281119)
private def rt728:Nat×Nat:=(105873902,2557516)
private def rt729:Nat×Nat:=(145160408,1825946)
private def rt730:Nat×Nat:=(139754140,1907409)
private def rt731:Nat×Nat:=(145160479,1825945)
private def rt732:Nat×Nat:=(241446035,1043642)
private def rt733:Nat×Nat:=(92469642,2948946)
private def rt734:Nat×Nat:=(54022516,5143312)
private def rt735:Nat×Nat:=(88589631,3083416)
private def rt736:Nat×Nat:=(244201005,1028075)
private def rt737:Nat×Nat:=(126252822,2122789)
private def rt738:Nat×Nat:=(136000913,1963964)
private def rt739:Nat×Nat:=(139592870,1909839)
private def rt740:Nat×Nat:=(130509426,2046711)
private def rt741:Nat×Nat:=(136407555,1957836)
private def rt742:Nat×Nat:=(103334483,2621203)
private def rt743:Nat×Nat:=(135237453,1975468)
private def rt744:Nat×Nat:=(139070561,1917709)
private def rt745:Nat×Nat:=(143694942,1848028)
private def rt746:Nat×Nat:=(144052650,1842638)
private def rt747:Nat×Nat:=(142931482,1859532)
private def rt748:Nat×Nat:=(143530341,1850508)
private def rt749:Nat×Nat:=(162773790,1618182)
private def rt750:Nat×Nat:=(120025088,2242436)
private def rt751:Nat×Nat:=(60483683,4579509)
private def rt752:Nat×Nat:=(122421975,2196387)
private def rt753:Nat×Nat:=(113962548,2364536)
private def rt754:Nat×Nat:=(138238780,1930243)
private def rt755:Nat×Nat:=(63101908,4384015)
private def rt756:Nat×Nat:=(33239771,8441152)
private def rt757:Nat×Nat:=(45370911,6148471)
private def rt758:Nat×Nat:=(108353385,2498360)
private def rt759:Nat×Nat:=(74402167,3694942)
private def rt760:Nat×Nat:=(163323151,1611904)
private def rt761:Nat×Nat:=(112950530,2388681)
private def rt762:Nat×Nat:=(42646703,6549990)
private def rt763:Nat×Nat:=(108330319,2498910)
private def rt764:Nat×Nat:=(69934834,3938959)
private def rt765:Nat×Nat:=(57201807,4849892)
private def rt766:Nat×Nat:=(166480984,1575820)
private def rt767:Nat×Nat:=(154458385,1713200)
private def rt768:Nat×Nat:=(118057871,2280231)
private def rt769:Nat×Nat:=(45332027,6153979)
private def rt770:Nat×Nat:=(74338403,3698425)
private def rt771:Nat×Nat:=(191772389,1353736)
private def rt772:Nat×Nat:=(199738670,1287715)
private def rt773:Nat×Nat:=(190289572,1366025)
private def rt774:Nat×Nat:=(155948589,1696172)
private def rt775:Nat×Nat:=(196704474,1312861)
private def rt776:Nat×Nat:=(253395524,981936)
private def rt777:Nat×Nat:=(157753773,1675544)
private def rt778:Nat×Nat:=(232497599,1094206)
private def rt779:Nat×Nat:=(228587097,1116303)
private def rt780:Nat×Nat:=(149311443,1772013)
private def rt781:Nat×Nat:=(153859238,1720046)
private def rt782:Nat×Nat:=(206667791,1240161)
private def rt783:Nat×Nat:=(247798069,1007749)
private def rt784:Nat×Nat:=(240961661,1046379)
private def rt785:Nat×Nat:=(149693815,1767644)
private def rt786:Nat×Nat:=(146046954,1812587)
private def rt787:Nat×Nat:=(139458110,1911870)
private def rt788:Nat×Nat:=(84627887,3235114)
private def rt789:Nat×Nat:=(55601490,4991160)
private def rt790:Nat×Nat:=(174414893,1497587)
private def rt791:Nat×Nat:=(215476716,1190385)
private def rt792:Nat×Nat:=(165086410,1591756)
private def rt793:Nat×Nat:=(141685221,1878311)
private def rt794:Nat×Nat:=(94650767,2873354)
private def rt795:Nat×Nat:=(76168217,3608543)
private def rt796:Nat×Nat:=(199995652,1285585)
private def rt797:Nat×Nat:=(183965680,1418435)
private def rt798:Nat×Nat:=(192784485,1345348)
private def rt799:Nat×Nat:=(185354205,1406927)
private def rt800:Nat×Nat:=(163488528,1610014)
private def rt801:Nat×Nat:=(163608157,1608647)
private def rt802:Nat×Nat:=(136562914,1955495)
private def rt803:Nat×Nat:=(127126340,2106007)
private def rt804:Nat×Nat:=(205576115,1246329)
private def rt805:Nat×Nat:=(130403923,2048301)
private def rt806:Nat×Nat:=(121392939,2216157)
private def rt807:Nat×Nat:=(167413018,1565170)
private def rt808:Nat×Nat:=(118718811,2267533)
private def rt809:Nat×Nat:=(129462151,2062492)
private def rt810:Nat×Nat:=(120516245,2233000)
private def rt811:Nat×Nat:=(165531666,1586668)
private def rt812:Nat×Nat:=(117384674,2293164)
private def rt813:Nat×Nat:=(119657049,2249507)
private def rt814:Nat×Nat:=(121299140,2217959)
private def rt815:Nat×Nat:=(123802494,2169865)
private def rt816:Nat×Nat:=(120183949,2239384)
private def rt817:Nat×Nat:=(122083404,2202892)
private def rt818:Nat×Nat:=(135210784,1975870)
private def rt819:Nat×Nat:=(122245371,2199780)
private def rt820:Nat×Nat:=(90140497,3029667)
private def rt821:Nat×Nat:=(152964215,1730274)
private def rt822:Nat×Nat:=(69823636,3945305)
private def rt823:Nat×Nat:=(48391427,5756353)
private def rt824:Nat×Nat:=(53321300,5211992)
private def rt825:Nat×Nat:=(73556295,3741145)
private def rt826:Nat×Nat:=(128035088,2088548)
private def rt827:Nat×Nat:=(134714776,1983344)
private def rt828:Nat×Nat:=(66412338,4157769)
private def rt829:Nat×Nat:=(86870898,3143577)
private def rt830:Nat×Nat:=(111914472,2413399)
private def rt831:Nat×Nat:=(85454603,3201376)
private def rt832:Nat×Nat:=(129643457,2059760)
private def rt833:Nat×Nat:=(93812282,2902414)
private def rt834:Nat×Nat:=(131274663,2035180)
private def rt835:Nat×Nat:=(136931080,1949948)
private def rt836:Nat×Nat:=(121409924,2215831)
private def rt837:Nat×Nat:=(130003124,2054340)
private def rt838:Nat×Nat:=(136061177,1963056)
private def rt839:Nat×Nat:=(99823272,2723051)
private def rt840:Nat×Nat:=(129514568,2061702)
private def rt841:Nat×Nat:=(135726939,1968092)
private def rt842:Nat×Nat:=(91529158,2981540)
private def rt843:Nat×Nat:=(130554854,2046027)
private def rt844:Nat×Nat:=(136438634,1957368)
private def rt845:Nat×Nat:=(109189880,2478403)
private def rt846:Nat×Nat:=(163776082,1606729)
private def rt847:Nat×Nat:=(101157122,2684361)
private def rt848:Nat×Nat:=(111885618,2414087)
private def rt849:Nat×Nat:=(73862164,3724438)
private def rt850:Nat×Nat:=(40854511,6842634)
private def rt851:Nat×Nat:=(137516957,1941119)
private def rt852:Nat×Nat:=(66995881,4121424)
private def rt853:Nat×Nat:=(80203987,3416985)
private def rt854:Nat×Nat:=(42192205,6619902)
private def rt855:Nat×Nat:=(60146553,4606178)
private def rt856:Nat×Nat:=(127904375,2091059)
private def rt857:Nat×Nat:=(134625350,1984691)
private def rt858:Nat×Nat:=(53089725,5234673)
private def rt859:Nat×Nat:=(96431690,2821429)
private def rt860:Nat×Nat:=(106653323,2538920)
private def rt861:Nat×Nat:=(128737853,2075046)
private def rt862:Nat×Nat:=(135195562,1976099)
private def rt863:Nat×Nat:=(67272794,4104178)
private def rt864:Nat×Nat:=(128778109,2074273)
private def rt865:Nat×Nat:=(135223102,1975684)
private def rt866:Nat×Nat:=(99521383,2731808)
private def rt867:Nat×Nat:=(128780411,2074228)
private def rt868:Nat×Nat:=(135224677,1975660)
private def rt869:Nat×Nat:=(99529521,2731572)
private def rt870:Nat×Nat:=(128945843,2071050)
private def rt871:Nat×Nat:=(135337855,1973955)
private def rt872:Nat×Nat:=(70812100,3891040)
private def rt873:Nat×Nat:=(129290450,2065079)
private def rt874:Nat×Nat:=(135573612,1970402)
private def rt875:Nat×Nat:=(129147671,2067230)
private def rt876:Nat×Nat:=(135475932,1971874)
private def rt877:Nat×Nat:=(74246550,3703442)
private def rt878:Nat×Nat:=(127070966,2107070)
private def rt879:Nat×Nat:=(162182690,1624936)
private def rt880:Nat×Nat:=(58004129,4779067)
private def rt881:Nat×Nat:=(30554447,9195399)
private def rt882:Nat×Nat:=(51413580,5411011)
private def rt883:Nat×Nat:=(64504618,4285202)
private def rt884:Nat×Nat:=(75051392,3661553)
private def rt885:Nat×Nat:=(102747728,2638223)
private def rt886:Nat×Nat:=(119502205,2252482)
private def rt887:Nat×Nat:=(97915552,2778387)
private def rt888:Nat×Nat:=(89621439,3047656)
private def rt889:Nat×Nat:=(104088156,2600120)
private def rt890:Nat×Nat:=(159307787,1657787)
private def rt891:Nat×Nat:=(87053683,3136647)
private def rt892:Nat×Nat:=(134202331,1991065)
private def rt893:Nat×Nat:=(138362398,1928380)
private def rt894:Nat×Nat:=(116868651,2303078)
private def rt895:Nat×Nat:=(82135507,3336828)
private def rt896:Nat×Nat:=(117600538,2289017)
private def rt897:Nat×Nat:=(80149170,3419586)
private def rt898:Nat×Nat:=(153620533,1722774)
private def rt899:Nat×Nat:=(248940709,1001293)
private def rt900:Nat×Nat:=(218774610,1171750)
private def rt901:Nat×Nat:=(180764007,1444969)
private def rt902:Nat×Nat:=(170836542,1527243)
private def rt903:Nat×Nat:=(184345573,1415286)
private def rt904:Nat×Nat:=(150716799,1755954)
private def rt905:Nat×Nat:=(148207767,1784625)
private def rt906:Nat×Nat:=(310853524,779917)
private def rt907:Nat×Nat:=(148154303,1785235)
private def rt908:Nat×Nat:=(150479416,1758667)
private def rt909:Nat×Nat:=(182747759,1428528)
private def rt910:Nat×Nat:=(149808140,1766337)
private def rt911:Nat×Nat:=(145027166,1827953)
private def rt912:Nat×Nat:=(149808211,1766337)
private def rt913:Nat×Nat:=(152188440,1739138)
private def rt914:Nat×Nat:=(183829251,1419565)
private def rt915:Nat×Nat:=(155378426,1702687)
private def rt916:Nat×Nat:=(146613710,1804047)
private def rt917:Nat×Nat:=(155378497,1702686)
private def rt918:Nat×Nat:=(149691166,1767674)
private def rt919:Nat×Nat:=(144995273,1828434)
private def rt920:Nat×Nat:=(149691237,1767673)
private def rt921:Nat×Nat:=(170177637,1533579)
private def rt922:Nat×Nat:=(139644827,1909056)
private def rt923:Nat×Nat:=(137497303,1941416)
private def rt924:Nat×Nat:=(139644897,1909055)
private def rt925:Nat×Nat:=(138693338,1923393)
private def rt926:Nat×Nat:=(137296310,1944444)
private def rt927:Nat×Nat:=(138693409,1923392)
private def rt928:Nat×Nat:=(169876883,1537016)
private def rt929:Nat×Nat:=(142552434,1865243)
private def rt930:Nat×Nat:=(138086156,1932543)
private def rt931:Nat×Nat:=(142552504,1865242)
private def rt932:Nat×Nat:=(142789716,1861668)
private def rt933:Nat×Nat:=(138135329,1931802)
private def rt934:Nat×Nat:=(142789787,1861667)
private def rt935:Nat×Nat:=(143707718,1847835)
private def rt936:Nat×Nat:=(138317997,1929049)
private def rt937:Nat×Nat:=(143707789,1847834)
private def rt938:Nat×Nat:=(147957629,1787483)
private def rt939:Nat×Nat:=(139241675,1915131)
private def rt940:Nat×Nat:=(147957700,1787482)
private def rt941:Nat×Nat:=(326186894,726006)
private def rt942:Nat×Nat:=(191780734,1353667)
private def rt943:Nat×Nat:=(150203832,1761816)
private def rt944:Nat×Nat:=(145307355,1823731)
private def rt945:Nat×Nat:=(150203903,1761815)
private def rt946:Nat×Nat:=(139152178,1916479)
private def rt947:Nat×Nat:=(139152249,1916478)
private def rt948:Nat×Nat:=(141884971,1875301)
private def rt949:Nat×Nat:=(137947837,1934627)
private def rt950:Nat×Nat:=(141885042,1875300)
private def rt951:Nat×Nat:=(144567025,1834887)
private def rt952:Nat×Nat:=(138449185,1927072)
private def rt953:Nat×Nat:=(144567096,1834886)
private def rt954:Nat×Nat:=(144110087,1841772)
private def rt955:Nat×Nat:=(138408950,1927679)
private def rt956:Nat×Nat:=(144110158,1841771)
private def rt957:Nat×Nat:=(144813146,1831178)
private def rt958:Nat×Nat:=(144813217,1831177)
private def rt959:Nat×Nat:=(148019191,1786779)
private def rt960:Nat×Nat:=(140058075,1902829)
private def rt961:Nat×Nat:=(148019261,1786779)
private def rt962:Nat×Nat:=(143545320,1850282)
private def rt963:Nat×Nat:=(138376671,1928165)
private def rt964:Nat×Nat:=(143545390,1850281)
private def rt965:Nat×Nat:=(246108599,1017296)
private def rt966:Nat×Nat:=(247560763,1009090)
private def rt967:Nat×Nat:=(210896380,1216266)
private def rt968:Nat×Nat:=(243334655,1032970)
private def rt969:Nat×Nat:=(151100647,1751568)
private def rt970:Nat×Nat:=(144607737,1834273)
private def rt971:Nat×Nat:=(151100717,1751567)
private def rt972:Nat×Nat:=(167092840,1568829)
private def rt973:Nat×Nat:=(244200956,1028075)
private def rt974:Nat×Nat:=(178082647,1467191)
private def rt975:Nat×Nat:=(161920216,1627935)
private def rt976:Nat×Nat:=(128924319,2071464)
private def rt977:Nat×Nat:=(180509850,1447075)
private def rt978:Nat×Nat:=(151138970,1751130)
private def rt979:Nat×Nat:=(145280571,1824135)
private def rt980:Nat×Nat:=(151139041,1751129)
private def rt981:Nat×Nat:=(150515875,1758250)
private def rt982:Nat×Nat:=(145220130,1825046)
private def rt983:Nat×Nat:=(150515945,1758249)
private def rt984:Nat×Nat:=(150612151,1757150)
private def rt985:Nat×Nat:=(145274717,1824223)
private def rt986:Nat×Nat:=(150612222,1757149)
private def rt987:Nat×Nat:=(109036151,2482070)
private def rt988:Nat×Nat:=(80655687,3397219)
private def rt989:Nat×Nat:=(100529267,2702572)
private def rt990:Nat×Nat:=(134391473,1988215)
private def rt991:Nat×Nat:=(139063397,1917817)
private def rt992:Nat×Nat:=(196529113,1314314)
private def rt993:Nat×Nat:=(141723185,1877739)
private def rt994:Nat×Nat:=(142703703,1862964)
private def rt995:Nat×Nat:=(143711822,1847773)
private def rt996:Nat×Nat:=(144064198,1842464)
private def rt997:Nat×Nat:=(143335904,1853438)
private def rt998:Nat×Nat:=(143807020,1846339)
private def rt999:Nat×Nat:=(143272477,1854394)
private def rt1000:Nat×Nat:=(143763628,1846993)
private def rt1001:Nat×Nat:=(258311365,964652)
private def rt1002:Nat×Nat:=(143368266,1852950)
private def rt1003:Nat×Nat:=(143829160,1846005)
private def rt1004:Nat×Nat:=(280077732,888123)
private def rt1005:Nat×Nat:=(126301337,2121857)
private def rt1006:Nat×Nat:=(144787707,1831562)
private def rt1007:Nat×Nat:=(144800248,1831373)
private def rt1008:Nat×Nat:=(131619180,2029989)
private def rt1009:Nat×Nat:=(137166776,1946396)
private def rt1010:Nat×Nat:=(120946353,2224737)
private def rt1011:Nat×Nat:=(204634344,1251651)
private def rt1012:Nat×Nat:=(202752992,1262734)

namespace pk1_30_30_16_0_v
private def lg : Ledger := ⟨vx1,vx16,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![271270049761,27482882366,3126718485,190130732],
vx0,
![1485858271846,27263467012,16943150693,0],
![0,126224049146,681280456,0],
vx0,
![0,0,0,1081771168],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,569651424492,361565815,1987809293],
![7652798343318,0,137864528413,0],
![0,16229734863,31267297668,0],
![32558022747450,540851265561,0,0],
![23136688578750,131256091643,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732030479,111149057152,21550214576,395586613]
  | some i => match i.val with
    | 1 => ![339162344843,51041097238,8669967072,546763037]
    | 3 => ![738601137007,59411246451,13243075953,259539130]
    | 4 => ![598187407803,55423529064,11628541672,335275853]
    | 5 => vx17
    | 7 => vx17
    | 9 => ![1463062755895,104527015864,16894047095,516198140]
    | 10 => vx17
    | 12 => ![1487058822655,104732293976,17174570215,507427546]
    | 13 => ![1415604036875,104247137632,16578821665,534984794]
    | 15 => ![1580584564405,109585909156,20525432779,476441484]
    | 16 => ![2128523031867,118403373460,24311944465,348022850]
    | 17 => vx17
    | 18 => ![1503516604875,104922343648,17366966620,501974872]
    | 23 => ![1701400406875,107627852792,19433361320,441215106]
    | 24 => ![1537289548875,105312358520,17558891960,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,rt5,rt3,rt818,rt819,rt820,(150632876,1756913),(74386576,3695793),rt0,rt2,rt821,rt1,rt0,rt1,(245248433,1022156),rt1,rt0,rt1,rt2,rt822,rt823,(186590850,1396678),(115248779,2334199),rt195,rt151] [rt19,rt19,rt19,rt19,rt19,rt19,rt824,rt824,(162886341,1616895),(162886341,1616895),rt196,rt68,rt68,rt68,rt196,rt68,rt68,rt68,rt196,rt68,rt68,(107285024,2523849),(107285024,2523849),rt195,rt151],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt3,(217693885,1177856),rt1,(204500312,1252408),(184890698,1410768),(136333515,1958952),(207796737,1233781),(102615643,2642054),rt1,rt0,rt3,rt5,rt0,rt0,rt3,rt2,rt1,rt0,rt1,(80583892,3400149),(56006167,4955437),(193904168,1336069),(119765886,2247416),rt627,rt628] [rt306,rt306,rt306,rt306,rt306,rt306,rt825,rt825,(188517681,1380710),(188517681,1380710),rt301,rt154,rt154,rt154,rt301,rt154,rt154,rt154,rt301,rt154,(69806100,3946398),(110207138,2454133),(111489997,2423526),rt627,rt628],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [(237649746,1065093),rt3,rt3,(180037671,1450988),rt749,rt750,(187615058,1388190),(92649382,2942716),rt8,rt3,(168214599,1556011),rt0,rt1,rt1,rt0,rt2,rt0,rt0,rt3,(76784988,3579268),(53329372,5211201),(191333332,1357375),(118177996,2277923),rt826,rt827] [rt18,rt18,rt18,rt18,rt18,rt18,rt828,rt828,(179507546,1455382),(179507546,1455382),(141714569,1877869),rt561,rt561,rt561,(141714569,1877869),rt561,rt561,rt561,(141714569,1877869),rt561,(66469742,4154194),(109175487,2478746),(110011831,2458792),rt826,rt827],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt3,rt6,rt15,rt5,rt10,rt326,rt0,rt416,rt5,rt3,rt0,rt1,rt5,rt0,rt10,rt5,rt15,rt5,rt5,rt829,rt751,(198204446,1300430),rt752,rt183,rt171] [rt9,rt9,rt9,rt9,rt9,rt9,rt197,rt197,rt0,rt0,rt417,rt85,rt85,rt85,rt417,rt85,rt85,rt85,rt5,rt85,rt307,rt830,rt753,rt183,rt171],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt1,rt0,rt3,rt0,rt3,rt3,rt3,rt416,rt1,rt1,rt3,rt1,rt3,rt2,rt0,rt0,rt0,rt0,rt3,rt829,rt751,(198204446,1300430),rt752,rt183,rt171] [rt9,rt9,rt9,rt9,rt9,rt9,rt197,rt197,rt1,(203589074,1257557),rt417,rt85,rt85,rt85,rt417,rt85,rt85,rt85,rt417,rt85,rt307,rt830,rt753,rt183,rt171],
quote90 11937 104526228055 5346641856 143169817 1855940 0 0 0 0 0 0 [rt1,rt0,rt0,rt0,rt0,(170646875,1528815),rt0,(123584919,2174045),rt3,rt2,rt3,rt1,rt5,rt1,rt2,rt1,rt1,rt0,rt2,(88576886,3083857),(61388419,4507936),(199073369,1293229),(122958670,2186076),(129293596,2065032),(135575764,1970370)] [rt629,rt629,rt629,rt629,rt629,rt629,(87858799,3108744),(87858799,3108744),(206634431,1240349),rt1,(163130241,1614108),rt418,rt418,rt418,(163130241,1614108),rt418,rt418,rt418,(163130241,1614108),rt418,rt418,(112377760,2402346),(114462157,2352616),(129293596,2065032),(135575764,1970370)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt5,rt5,rt0,rt0,rt1,rt5,rt0,rt416,rt0,rt6,rt0,rt0,rt0,rt3,rt1,rt5,rt1,rt3,rt0,rt829,rt751,rt0,rt752,rt183,rt171] [rt9,rt9,rt9,rt9,rt9,rt9,rt197,rt197,rt1,rt1,rt6,rt85,rt85,rt85,rt5,rt85,rt85,rt85,rt15,rt85,rt307,rt830,rt753,rt183,rt171],
quote90 11937 104731503790 5171022827 145547129 1820118 0 0 0 0 0 0 [rt0,rt0,rt3,rt3,rt5,rt0,rt1,(125316541,2140777),rt0,rt0,(195493361,1322898),rt5,rt2,rt3,rt0,rt0,rt0,rt2,rt0,(89236940,3060982),(61845872,4472495),(199512713,1289588),(123230033,2180863),(129365032,2063955),(135624636,1969634)] [rt630,rt630,rt630,rt630,rt630,rt630,(89074407,3066615),(89074407,3066615),rt1,rt1,(164345850,1600218),rt419,rt419,rt419,(164345850,1600218),rt419,rt419,rt419,(164345850,1600218),rt419,rt419,(112557008,2398069),(114714769,2346589),(129365032,2063955),(135624636,1969634)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt1,rt6,rt6,rt6,rt5,rt631,rt10,rt6,rt6,rt0,rt5,rt15,rt0,rt152,rt3,rt6,rt3,rt1,rt0,(87835180,3109563),rt751,rt0,rt752,rt183,rt171] [rt9,rt9,rt9,rt9,rt9,rt9,rt831,rt831,rt6,rt6,rt417,rt307,rt307,rt307,rt3,rt307,rt307,rt307,rt3,rt307,rt307,(112176338,2407151),rt753,rt183,rt171],
quote90 11937 109585076167 4925720477 173944274 1501488 0 0 0 0 0 0 [rt10,rt10,rt6,rt3,rt1,rt1,rt0,(146000881,1813281),rt1,rt2,rt0,rt0,rt5,rt0,rt10,rt0,rt6,rt0,rt6,(97121324,2801425),(63628807,4346898),(201225073,1275396),(124287680,2160543),rt832,rt151] [rt73,rt73,rt73,rt73,rt73,rt73,rt833,rt833,rt0,rt0,(169083724,1546079),rt420,rt420,rt420,(169083724,1546079),rt420,rt420,rt420,(169083724,1546079),rt420,rt420,(114698134,2346986),(115699332,2325543),rt832,rt151],
quote90 11937 118402517589 1988120953 202924386 1261313 0 0 0 0 0 0 [rt2,rt1,rt2,rt3,rt0,rt0,rt1,(169374410,1542758),rt1,rt3,rt1,rt1,rt0,rt3,rt0,rt0,rt5,rt3,rt1,(106030763,2553773),(74074487,3712840),rt1,(130484118,2047092),rt834,rt835] [rt99,rt99,rt99,rt99,rt99,rt99,rt836,rt836,(249335943,999059),(249335943,999059),rt0,rt562,rt562,rt562,(196841506,1311725),rt562,rt562,rt562,(196841506,1311725),rt562,(92326458,2953908),(117117630,2298295),(121467593,2214723),rt834,rt835],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt3,rt6,rt0,rt5,rt15,rt326,rt3,rt416,rt5,rt3,rt5,rt1,rt0,rt0,rt5,rt6,rt3,rt0,rt3,rt829,rt751,(198204446,1300430),rt752,rt183,rt171] [rt9,rt9,rt9,rt9,rt9,rt9,rt197,rt197,rt6,rt6,rt417,rt85,rt85,rt85,rt417,rt85,rt85,rt85,rt3,rt85,rt307,rt830,rt753,rt183,rt171],
quote90 11937 104921556735 5690248864 147177610 1796396 0 0 0 0 0 0 [rt5,rt1,rt3,rt1,rt0,(175423841,1489226),rt2,(126504176,2117960),rt2,rt8,rt0,rt8,rt3,rt2,(315025714,765248),rt3,rt0,rt5,rt0,(89689638,3045293),(62159615,4450394),(199814038,1287090),(123416147,2177287),(129414026,2063217),(135658155,1969128)] [rt632,rt632,rt632,rt632,rt632,rt632,(89908133,3037720),(89908133,3037720),rt0,(209230289,1225681),(165179575,1590691),rt421,rt421,rt421,(165179575,1590691),rt421,rt421,rt421,(165179575,1590691),rt421,rt421,(112679945,2395136),(114888023,2342456),(129414026,2063217),(135658155,1969128)],
quote90 11937 107627056160 3139329724 164689428 1596292 0 0 0 0 0 0 [rt1,rt0,rt2,rt0,rt1,(196296513,1316242),rt3,(139259697,1914859),rt8,rt0,rt0,rt0,rt0,rt1,rt0,rt2,rt1,rt0,rt0,(94551743,2876786),(65931992,4187686),rt1,(125653943,2134294),rt837,rt838] [rt74,rt74,rt74,rt74,rt74,rt74,rt839,rt839,(221928170,1153930),(221928170,1153930),rt0,rt563,rt563,rt563,rt0,rt563,rt563,rt563,(175204083,1491047),rt563,(82177650,3335108),(114000325,2363634),(116971186,2301108),rt837,rt838],
quote90 11937 105311564238 2163425147 148804093 1777810 0 0 0 0 0 0 [rt1,rt2,rt2,rt0,rt1,rt0,rt2,(127688897,2095199),rt2,rt3,(197474400,1306480),rt0,rt3,rt8,rt1,rt8,rt1,rt5,rt3,(90141226,3029642),(62803449,4405039),(200432386,1281966),(123798073,2169949),rt840,rt841] [rt75,rt75,rt75,rt75,rt75,rt75,rt842,rt842,(211397442,1213435),(211397442,1213435),(166890463,1571141),rt564,rt564,rt564,(166890463,1571141),rt564,rt564,rt564,(166890463,1571141),rt564,(78278233,3508391),(112802581,2392210),(115243557,2334300),rt840,rt841],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt1,rt3,rt1,rt0,rt3,rt3,rt0,(152326695,1737558),rt2,rt3,rt1,rt0,rt3,rt0,rt0,rt2,rt1,rt0,rt1,(99532575,2731483),(69465081,3967637),(206830324,1239242),(127749792,2094029),rt843,rt844] [rt76,rt76,rt76,rt76,rt76,rt76,rt845,rt845,(233820606,1086730),rt1,rt0,rt565,rt565,rt565,(184592721,1413238),rt565,rt565,rt565,(184592721,1413238),rt565,(86581293,3155396),rt6,(118922210,2263625),rt843,rt844]]
private theorem success : checkAll pk1_30_30_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201117921699864,41672113632637192,37028109592440704,49256780617576632,31860781634103104,45581467772677360,43788464302741544,51266825755514400⟩,⟨23201117666351536,38273933463175296,32603472002455308,44212435612220792,28999999616621560,41477027308292776,37537490032125144,46550665536738064⟩,⟨15838085004524898,30261575078674944,29284993498135972,36613605537412568,26939499999357372,34629833778499776,32707979389407672,39067982720909920⟩,⟨15838080414546274,28768612744179032,29284988908157348,35855025315298304,25250217233988212,33833812183311676,32707974799429048,38409661996617904⟩,⟨13442099971080036,27123823872068020,28062537765178544,34301530790416916,23448437175476804,32168681298368704,31594609591540996,36935739548135496⟩,⟨12471047569137646,27123823458901884,25138449793192704,32865988993581000,22311352989083764,31595401632213856,29416860501756416,35628198110989292⟩,⟨11073671278608116,24396956775925520,25138444991046904,31427899542035588,21272168948535260,29446825475686352,29087747183567252,34238089259379496⟩,⟨11073670994562868,24396956491880272,23380347992946808,30549031412226580,20422293858662752,29026002799994368,27716595317876660,33381668536527128⟩,⟨6347784545820910,23364722528116100,21622248902322200,29492796731764780,16931144625234870,27841538916845632,25646324370242184,32055775384330016⟩,⟨6347783950191434,21447320469692796,21622248306692724,28605973845493888,16931144029605394,26612198119344516,25646323774612708,31333583125141348⟩,⟨6347783832601814,21447320352103176,21622248189103104,28605973727904268,16931143912015774,26612198001754896,25646323657023088,31333583007551728⟩,⟨5837613920565810,19577848914188080,21622243177411984,27741316982837768,16815285369735556,25413586293238940,25646318645331968,30629441123890396⟩,⟨5837613496972246,19577848490594516,18991471211010724,25209210761099940,16002124098055346,24981309026752720,23790552814215916,29509806153406600⟩,⟨1391312238866510,13952317123677228,13729927752243684,19179051844935344,11936319484470458,18363955743929788,17897079673657498,22565394167090504⟩,⟨2982372740,5576553080632028,5849125069404279,11425675167663566,7409202289598500,13046437791771516,13258324376630040,18895559878803056⟩]
private theorem credit : claim92 pk1_30_30_16_0 mn introIndices startCap (flat92 52462871909515912) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_30_16_0 lg 52462871909515912 ≤ 91901635893232241 := by decide +kernel
theorem cert : Cert pk1_30_30_16_0 vx1 91901635893232241 := approve _ lg mn tickets _ success 52462871909515912 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_30_16_0 91901635893232241 ≤ 95803733068498017 := by decide +kernel
end pk1_30_30_16_0_v
namespace pk1_30_30_24_0_v
private def lg : Ledger := ⟨vx1,![440090418890,67283998949,230651036,443784980],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![270523251269,27483019015,3118113719,190487897],
vx0,
![693849487195,13463677288,14799598888,0],
vx0,
vx0,
![0,103123367365,0,1326045635],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,216758209009,123768837419,135000519],
![7201496633964,352829469771,0,2027722510],
![0,7572609022,48581288775,0],
![33804119729130,717728563613,0,0],
vx35] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732209691,111149049116,21550214506,395586445]
  | some i => match i.val with
    | 1 => ![339162329142,51041108254,8669966974,546763207]
    | 3 => ![738601132801,59411246451,13243075953,259539130]
    | 4 => ![600227021801,55499176089,11651838799,305919791]
    | 5 => vx18
    | 7 => vx18
    | 9 => ![1443135548868,104409503064,19111644726,524086388]
    | 10 => vx18
    | 12 => ![1460929347822,104514442408,19385325931,517042750]
    | 13 => ![1415603961691,104247132984,16578821645,534985690]
    | 15 => ![1580584520742,107413060556,20525685005,476441484]
    | 16 => ![2128539051882,118164255572,24312126231,348020002]
    | 17 => vx18
    | 18 => ![1481130857691,104663835032,18741937171,509391598]
    | 23 => ![1701400331691,108390688364,19433360881,441215106]
    | 24 => ![1537289473691,105312358520,17558891441,494669725]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,(143558302,1850087),rt0,(134857795,1981189),(121926231,2205911),(89905171,3037823),(150234101,1761470),(74189650,3706550),rt0,rt1,rt754,rt2,rt0,rt1,(221639058,1155564),rt3,rt0,rt3,rt1,rt755,rt756,rt846,rt847,rt195,rt151] [rt633,rt633,rt633,rt633,rt633,rt633,(53180140,5225818),(53180140,5225818),rt848,rt848,rt182,rt56,rt56,rt56,rt182,rt56,rt56,rt56,rt182,rt56,rt56,rt422,rt422,rt195,rt151],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt1,(217318122,1179980),rt3,(204147323,1254403),(184571557,1413413),(136098189,1962498),(207397961,1236035),(102418717,2647766),rt2,rt1,rt3,rt0,rt5,rt0,rt1,rt8,rt3,rt3,rt1,rt849,rt850,(171089400,1525148),(105674230,2562280),rt627,rt628] [rt634,rt634,rt634,rt634,rt634,rt634,(73415135,3748856),(73415135,3748856),rt851,rt851,rt198,rt86,rt86,rt86,rt198,rt86,rt86,rt86,rt198,rt86,rt852,(98372082,2765145),(98372082,2765145),rt627,rt628],
quote90 11937 55498389168 8029594033 175504932 1488554 175504932 1488554 124013816 2165805 101458226 2675627 [(237649746,1065093),(191653009,1354725),rt0,(180037671,1450988),rt749,rt750,(187507498,1389082),(92596266,2944557),rt2,rt1,(153609253,1722903),rt0,rt0,rt1,rt0,rt2,(196053926,1318252),rt0,rt0,(70118077,3928950),(38216600,7325114),(168555908,1552111),(104109406,2599613),(128041160,2088431),(134718930,1983281)] [rt18,rt18,rt18,rt18,rt18,rt18,(66374263,4160140),(66374263,4160140),(128637706,2076970),(128637706,2076970),(101554712,2672828),rt566,rt566,rt566,(101554712,2672828),rt566,rt566,rt566,(101554712,2672828),rt566,(62670064,4414436),(96915388,2807398),(96915388,2807398),(128041160,2088431),(134718930,1983281)],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt0,rt10,rt3,rt3,rt10,rt326,rt0,rt10,rt6,rt0,(175704676,1486898),rt0,rt10,rt3,rt6,rt6,rt10,rt10,rt10,rt853,rt757,(175427023,1489199),rt758,rt329,rt330] [rt9,rt9,rt9,rt9,rt9,rt9,rt423,rt423,rt635,rt635,rt282,rt87,rt87,rt87,rt282,rt87,rt87,rt87,rt282,rt87,rt759,rt331,rt331,rt329,rt330],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt0,rt1,rt1,rt3,rt0,rt326,rt0,(119056217,2261050),rt1,rt3,(175704676,1486898),rt2,rt1,rt1,rt3,rt1,(224254662,1140784),rt3,rt1,rt853,rt757,(175427023,1489199),rt758,rt329,rt330] [rt9,rt9,rt9,rt9,rt9,rt9,rt423,rt423,rt635,rt635,rt282,rt87,rt87,rt87,rt282,rt87,rt87,rt87,rt282,rt87,rt759,rt331,rt331,rt329,rt330],
quote90 11937 104408711222 5350927329 161963020 1627446 0 0 0 0 0 0 [rt2,rt5,rt0,rt1,rt3,(193046855,1343174),rt3,(137220679,1945584),rt3,rt2,rt3,rt1,rt1,rt2,rt2,rt3,(243614155,1031391),rt1,rt1,(87127853,3134077),(45895764,6074996),(175931100,1485022),(108664731,2490932),(129240345,2065834),(135539333,1970919)] [rt636,rt636,rt636,rt636,rt636,rt636,(86811486,3146001),(86811486,3146001),(154485898,1712886),(154485898,1712886),(121960903,2205245),rt424,rt424,rt424,(121960903,2205245),rt424,rt424,rt424,(121960903,2205245),rt424,rt424,(101155937,2684395),(101155937,2684395),(129240345,2065834),(135539333,1970919)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt5,rt1,rt3,rt3,rt5,rt5,rt0,(119056217,2261050),rt1,rt3,rt5,rt10,rt0,rt3,rt0,rt3,rt1,rt3,rt3,rt853,rt757,rt0,rt758,rt329,rt330] [rt9,rt9,rt9,rt9,rt9,rt9,rt423,rt423,rt635,rt635,rt6,rt87,rt87,rt87,rt282,rt87,rt87,rt87,rt282,rt87,rt759,rt331,rt331,rt329,rt330],
quote90 11937 104513646527 5179302236 164282351 1600944 0 0 0 0 0 0 [rt1,rt3,rt5,rt3,rt0,rt0,rt1,(138910069,1920128),rt3,rt3,(192283666,1349499),rt0,rt2,rt3,rt0,rt1,rt0,rt1,rt0,(87771809,3111759),(46234976,6030910),(176256885,1482322),(108865953,2486131),(129293317,2065036),(135575573,1970373)] [rt637,rt637,rt637,rt637,rt637,rt637,(87712891,3113801),(87712891,3113801),(155627692,1699839),(155627692,1699839),(122862307,2187927),rt425,rt425,rt425,(122862307,2187927),rt425,rt425,rt425,(122862307,2187927),rt425,rt425,(101343255,2678961),(101343255,2678961),(129293317,2065036),(135575573,1970373)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt1,rt5,rt5,rt6,rt6,rt631,rt5,rt15,rt15,rt1,rt5,rt6,rt1,rt6,rt3,rt6,rt6,rt1,rt3,(81168269,3376301),rt757,rt0,rt758,rt329,rt330] [rt9,rt9,rt9,rt9,rt9,rt9,(85416771,3202920),(85416771,3202920),rt10,rt6,rt282,rt567,rt567,rt567,rt282,rt567,rt567,rt567,rt282,rt567,rt759,rt331,rt331,rt329,rt330],
quote90 11937 107412220743 5009454526 173946411 1501470 0 0 0 0 0 0 [rt6,rt5,rt5,rt15,rt1,rt0,rt1,rt5,rt0,rt3,rt3,rt3,rt10,rt3,rt6,rt3,rt3,rt6,rt10,(90455006,3018767),(48516034,5741551),(178447650,1464166),(110219090,2453848),(129649529,2059668),rt151] [rt73,rt73,rt73,rt73,rt73,rt73,(93774450,2903725),(93774450,2903725),(163305771,1612103),rt3,(128923867,2071472),rt568,rt568,rt568,(128923867,2071472),rt568,rt568,rt568,(128923867,2071472),rt568,(79559745,3447564),(102602890,2642424),(102602890,2642424),(129649529,2059668),rt151],
quote90 11937 118163426043 2002381649 206034894 1243737 0 0 0 0 0 0 [rt2,rt3,rt2,rt3,rt1,rt5,rt1,(169322414,1543352),rt8,rt3,rt5,rt5,rt3,rt0,rt2,rt2,rt0,rt1,rt3,(99364279,2736365),(58962018,4699885),rt0,(116415708,2311780),(131280783,2035088),(136935267,1949885)] [rt638,rt638,rt638,rt638,rt638,rt638,(121372653,2216547),(121372653,2216547),(198467122,1298253),(198467122,1298253),rt5,rt569,rt569,rt569,(156682453,1687786),rt569,rt569,rt569,(156682453,1687786),rt569,(96689747,2813943),(106069380,2552852),(108371317,2497932),(131280783,2035088),(136935267,1949885)],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt0,rt10,rt1,rt0,rt5,rt3,rt0,(119056217,2261050),rt10,rt3,rt0,rt3,rt0,rt0,rt3,rt6,rt1,rt2,rt0,rt853,rt757,rt0,rt758,rt329,rt330] [rt9,rt9,rt9,rt9,rt9,rt9,rt423,rt423,rt6,rt5,rt282,rt87,rt87,rt87,rt282,rt87,rt87,rt87,rt282,rt87,rt759,rt331,rt331,rt329,rt330],
quote90 11937 104663045947 5698831379 158829905 1663248 0 0 0 0 0 0 [rt0,rt1,rt3,rt1,rt1,rt3,rt2,(134938534,1979972),rt1,rt2,rt3,rt2,rt1,rt1,rt2,rt0,(241181869,1045135),rt2,rt3,(86257953,3168591),(46620087,5980860),(176626752,1479256),(109094403,2480681),(129353456,2064130),(135616717,1969753)] [rt639,rt639,rt639,rt639,rt639,rt639,(88736264,3078334),(88736264,3078334),(156923983,1685026),(156923983,1685026),(123885681,2168266),rt570,rt570,rt570,(123885681,2168266),rt570,rt570,rt570,(123885681,2168266),rt570,(76450648,3595137),(101555919,2672793),(101555919,2672793),(129353456,2064130),(135616717,1969753)],
quote90 11937 108389827641 3097288116 164689428 1596292 0 0 0 0 0 0 [rt1,rt1,rt1,rt0,(266210380,936879),(196296513,1316242),rt0,(139206581,1915660),rt0,rt0,rt0,rt1,rt1,rt1,rt0,rt1,rt0,rt0,rt0,(87884832,3107842),(50819220,5475270),(180659666,1445833),(111585353,2421251),(130009196,2054249),(136065331,1962993)] [rt74,rt74,rt74,rt74,rt74,rt74,(99785197,2724155),(99785197,2724155),(171058330,1525405),(171058330,1525405),(135044226,1978379),rt571,rt571,rt571,(135044226,1978379),rt571,rt571,rt571,(135044226,1978379),rt571,(83336658,3287809),(102951958,2632299),(103874743,2605532),(130009196,2054249),(136065331,1962993)],
quote90 11937 105311564238 2163425147 148804093 1777810 0 0 0 0 0 0 [rt2,rt2,rt1,rt1,rt1,rt0,rt2,(127635782,2096219),rt8,rt1,rt3,rt1,rt0,rt0,rt1,rt2,rt3,rt0,rt1,(83474316,3282191),(47690676,5841722),(177654963,1470735),(109729483,2465529),(129520640,2061610),(135731093,1968029)] [rt75,rt75,rt75,rt75,rt75,rt75,(91491084,2982860),(91491084,2982860),(160527602,1643848),(160527602,1643848),(126730605,2113609),rt572,rt572,rt572,(126730605,2113609),rt572,rt572,rt572,(126730605,2113609),rt572,(78206269,3511807),(101754214,2667041),(102147115,2655644),(129520640,2061610),(135731093,1968029)],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt8,rt3,rt3,rt0,rt0,rt1,rt0,(152273579,1738165),rt0,rt3,(203442886,1258383),rt0,rt0,rt3,rt1,rt2,rt5,rt0,rt0,(92865664,2935221),(54352309,5111011),(184052901,1417712),(113681202,2371248),(130560926,2045935),(136442789,1957305)] [rt76,rt76,rt76,rt76,rt76,rt76,(109151806,2479311),(109151806,2479311),(182950766,1426846),(182950766,1426846),(144432864,1836908),rt573,rt573,rt573,rt5,rt573,rt573,rt573,(144432864,1836908),rt573,(89130447,3064672),rt10,(105825767,2558664),(130560926,2045935),(136442789,1957305)]]
private theorem success : checkAll pk1_30_30_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201311155212124,41672306866149456,37028302825952968,49256973851088896,31860974867615368,45581661006189624,43788657536253816,51267018989026664⟩,⟨23201310923888472,38274126720712224,32603665259992248,44212628869757728,29000192874158504,41477220565829712,37537683289662080,46550858794275008⟩,⟨22185427262194148,29528284108307068,29285186897511456,36613798936788064,26934121698740908,34630027177875268,32708172788783168,39068176120285408⟩,⟨15838273310228852,28768228920037880,29285181803839920,35855218210980876,25250410129670796,33833428359170524,32708167695111632,38409854892300480⟩,⟨13442292379073358,27123512919902076,28062730173171856,34301677438395748,23448629583470132,32168370346202768,31594801999534320,36935886196114344⟩,⟨12471240171185756,27123512700790864,25138642395240944,32866044315585800,22311545591132016,31595090874102844,29417053103804664,35628253432994112⟩,⟨11073725960061758,24396739051911800,25138636952543972,31427979771120620,21272360910032336,29446607751672636,29087939145064328,34238169488464540⟩,⟨11073725497951262,24396738589801304,23380522616373200,30549074219109028,20422474202090952,29025784897915400,27716785671308028,33381711343409552⟩,⟨6347826085827654,23364512135921940,21622405098867484,29492804375307500,16931186165241612,27841328524651472,25646510596796968,32055783595145624⟩,⟨6347825619224990,21447138593252316,21622404632264820,28605998356429900,16931185698638948,26612016242904036,25646510130194304,31333611523095224⟩,⟨6347825371387910,21447138345415236,21622404384427740,28605998108592820,16931185450801868,26612015995066956,25646509882357224,31333611275258144⟩,⟨5837641799215906,19577694195502508,21622398983680300,27741357294377324,16815313248385652,25413431574553360,25646504481609784,30629488559199160⟩,⟨5837639512317490,19577691908604092,18991603832704488,25209238264574280,16002150113400588,24981152444762288,23790708607213304,29509817593339280⟩,⟨5837639338322982,13952235499898040,11506875829747714,19179061639521672,11936345698972842,18363874120150600,17897178193638298,22565403961676856⟩,⟨2769853008,5576552868112296,5849124856884547,11425674955143834,7409202077078768,13046437579251784,13258324164110308,18895559666283324⟩]
private theorem credit : claim92 pk1_30_30_24_0 mn introIndices startCap (flat92 52463068155702352) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_30_24_0 lg 52463068155702352 ≤ 90113806760625788 := by decide +kernel
theorem cert : Cert pk1_30_30_24_0 vx1 90113806760625788 := approve _ lg mn tickets _ success 52463068155702352 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_30_24_0 90113806760625788 ≤ 94015903935891564 := by decide +kernel
end pk1_30_30_24_0_v
namespace pk1_30_30_26_0_v
private def lg : Ledger := ⟨vx1,vx36,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![245743830275,66933793905,689230440,499090443],
vx0,
![910751331680,93712670134,16872230359,0],
vx0,
![0,0,410641927,0],
![0,0,0,1010982620],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,559071958571,2032430445,2241025239],
![7201496633964,0,119339155884,0],
![0,3324319698,2364734736,0],
![33804119729130,715916172774,48613805130,0],
vx35] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883109113,96252023394,18379831422,466973504]
  | some i => match i.val with
    | 1 => ![339162326356,51041110505,8669966988,546763207]
    | 3 => ![693581342801,59423138920,14009949174,259446018]
    | 4 => ![554279421712,53828834459,11911107541,328445965]
    | 5 => ![1073148418901,92916292424,16168998030,534985274]
    | 7 => ![1082221329200,92916292424,16168998030,534984794]
    | 9 => ![1095743515701,93341961280,16669089366,524188339]
    | 10 => ![1073148418901,92916292424,16168998026,534985274]
    | 12 => ![1096516794200,93356523312,16680979702,523818999]
    | 13 => ![1152087192200,92916299874,16578821642,534984794]
    | 15 => ![1267844034113,97632110832,19102452837,449109762]
    | 16 => ![1638574411200,106037296176,22985812446,368005308]
    | 17 => ![1117025995777,92969518896,16211566287,533509530]
    | 18 => ![1170801166200,95050003504,17640319587,488424959]
    | 23 => ![1216805411200,96176609410,18333458454,468319404]
    | 24 => ![1060648871891,92680814480,15980669008,541511698]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,(142681042,1863305),rt0,rt5,(121181161,2220226),(89355776,3056863),(119193183,2258419),(58860802,4707892),rt0,rt1,rt754,rt1,rt0,rt2,(221639058,1155564),rt1,rt3,rt0,(237330306,1066899),rt755,rt756,rt846,rt847,rt195,rt151] [rt21,rt21,rt21,rt21,rt21,rt21,rt854,rt854,(147589764,1791686),(147589764,1791686),rt182,rt56,rt56,rt56,rt182,rt56,rt56,rt56,rt182,rt56,rt56,rt422,rt422,rt195,rt151],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,rt1,rt0,(214942524,1193403),(194331602,1332526),(143294990,1854054),(185942961,1402048),(91823655,2971334),rt2,rt0,rt3,rt3,rt3,rt3,rt3,rt2,rt3,rt1,rt0,(75666572,3632354),(39996268,6993296),(170265130,1532580),(105165116,2574426),(128319075,2083092),(134909061,1980416)] [rt308,rt308,rt308,rt308,rt308,rt308,rt855,rt855,(177589664,1471276),(177589664,1471276),(106283905,2547734),rt574,rt574,rt574,(106283905,2547734),rt574,rt574,rt574,(106283905,2547734),rt574,(65588479,4209081),(97898148,2778892),(97898148,2778892),(128319075,2083092),(134909061,1980416)],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt1,rt0,(237007164,1068724),rt3,(165580346,1586112),(122094569,2202677),(159707440,1653220),(78867842,3480405),rt1,rt0,(154945690,1707632),rt2,rt0,rt0,rt0,rt2,(197759641,1304116),rt0,rt1,(70728121,3895627),(37340675,7499761),(167714656,1561723),(103589803,2613797),rt856,rt857] [rt184,rt184,rt184,rt184,rt184,rt184,rt858,rt858,(165798418,1583620),(165798418,1583620),(99227077,2740344),rt575,rt575,rt575,(99227077,2740344),rt575,rt575,rt575,(99227077,2740344),rt575,(61233666,4520178),rt859,rt859,rt856,rt857],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt3,rt5,rt5,rt6,rt5,rt760,rt3,rt576,rt6,rt0,rt0,rt0,rt3,rt1,rt3,rt3,rt6,rt5,rt15,(80331955,3410911),(42505022,6571784),(172674577,1512010),rt860,rt426,rt427] [rt9,rt9,rt9,rt9,rt9,rt9,rt428,rt428,rt3,(188728922,1378959),rt761,rt155,rt155,rt155,rt761,rt155,rt155,rt155,rt761,rt155,(69702497,3952850),rt429,rt429,rt426,rt427],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt3,rt3,rt1,rt1,rt0,rt760,(210727810,1217219),rt576,rt1,rt0,rt3,rt1,rt1,rt1,rt1,rt0,(224612467,1138762),rt5,rt3,(80331955,3410911),(42677982,6545178),(172840691,1510634),(106755924,2536472),rt861,rt862] [rt9,rt9,rt9,rt9,rt9,rt9,rt863,rt863,(189496892,1372594),(189496892,1372594),(113410146,2377715),rt155,rt155,rt155,(113410146,2377715),rt155,rt155,rt155,(113410146,2377715),rt155,(69986128,3936157),(99369067,2736226),(99379030,2735937),rt861,rt862],
quote90 11937 93341173266 5754526058 133627255 1999731 0 0 0 0 0 0 [rt2,rt3,rt1,rt1,rt3,(168374576,1554183),rt1,(107150069,2527069),rt3,rt2,rt0,rt2,rt0,rt2,rt1,rt3,rt1,rt0,rt1,(81508640,3362410),(42935767,6505525),(173088272,1508582),(106908843,2532824),rt864,rt865] [rt309,rt309,rt309,rt309,rt309,rt309,(67957817,4061513),(67957817,4061513),rt0,rt0,(114095169,2361372),rt430,rt430,rt430,(114095169,2361372),rt430,rt430,rt430,(114095169,2361372),rt430,rt430,rt866,rt866,rt864,rt865],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt5,rt1,rt0,rt0,rt0,rt6,rt0,rt576,rt0,rt3,rt3,rt6,rt3,rt1,rt0,rt0,rt3,rt3,rt0,(80331955,3410911),(42505022,6571784),rt0,rt860,rt426,rt427] [rt9,rt9,rt9,rt9,rt9,rt9,rt428,rt428,(188728922,1378959),rt3,rt761,rt155,rt155,rt155,rt761,rt155,rt155,rt155,rt15,rt155,(69702497,3952850),rt429,rt429,rt426,rt427],
quote90 11937 93355737041 5603345424 133721533 1998310 0 0 0 0 0 0 [rt5,rt1,rt1,rt0,rt3,rt3,rt0,(107223467,2525318),rt3,rt0,(178624099,1462703),rt0,rt1,rt0,rt5,rt0,rt3,rt1,rt0,(81536618,3361269),(42950505,6503258),(173102426,1508465),(106917586,2532615),rt867,rt868] [rt310,rt310,rt310,rt310,rt310,rt310,(67996980,4059074),(67996980,4059074),rt3,(190706935,1362566),(114134332,2360437),rt431,rt431,rt431,(114134332,2360437),rt431,rt431,rt431,(114134332,2360437),rt431,rt431,rt869,rt869,rt867,rt868],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt0,rt15,rt15,rt3,rt6,rt631,rt6,rt10,rt6,rt3,rt6,rt10,rt0,rt10,rt0,rt3,rt10,rt3,rt0,(81296246,3371078),(44009878,6341251),rt0,(107546012,2517622),rt870,rt871] [rt9,rt9,rt9,rt9,rt9,rt9,rt872,rt872,rt10,rt10,(116949452,2301526),rt577,rt577,rt577,(116949452,2301526),rt577,rt577,rt577,(116949452,2301526),rt577,(72170257,3816854),(99590684,2729797),(100114523,2714603),rt870,rt871],
quote90 11937 97631325368 5386375126 154615124 1711409 0 0 0 0 0 0 [rt5,rt6,rt6,rt6,rt0,rt0,rt0,(122170832,2201212),rt5,rt1,rt5,rt0,rt15,rt3,rt15,rt1,rt3,rt6,rt5,(87234202,3130391),(46216622,6033296),(176239257,1482468),(108855065,2486391),rt873,rt874] [rt311,rt311,rt311,rt311,rt311,rt311,(76676182,3584432),(76676182,3584432),rt5,(205209004,1248404),rt6,rt578,rt578,rt578,(122813534,2188865),rt578,rt578,rt578,(122813534,2188865),rt578,(75789019,3626542),(101243479,2681856),(101333120,2679255),rt873,rt874],
quote90 11937 106036462498 2725698462 194794948 1328686 0 0 0 0 0 0 [rt2,rt2,rt8,rt2,rt2,rt0,rt2,(146142186,1811152),rt8,rt3,rt0,rt0,rt0,rt1,rt2,rt2,rt0,rt0,rt0,(96371518,2823174),(53284073,5215638),(183026950,1426214),(113047518,2386367),(130394110,2048449),(136328664,1959025)] [rt5,rt5,rt5,rt5,rt5,rt5,(95456841,2849706),(95456841,2849706),rt1,rt1,(141594193,1879682),rt579,rt579,rt579,(141594193,1879682),rt579,rt579,rt579,(141594193,1879682),rt579,(87378685,3125383),(103724859,2609880),(105235872,2572738),(130394110,2048449),(136328664,1959025)],
quote90 11937 92968732992 6110360623 136222679 1960622 0 0 0 0 0 0 [rt0,rt10,rt3,rt10,rt10,(163753131,1606991),rt5,(104325853,2594449),rt6,rt3,rt3,rt3,rt3,rt0,rt3,rt3,rt3,rt1,rt3,(80432116,3406343),(43341488,6443116),rt0,(107149519,2527082),(128841467,2073055),(135266447,1975031)] [rt640,rt640,rt640,rt640,rt640,rt640,(69035957,3994364),(69035957,3994364),rt15,rt5,rt6,rt580,rt580,rt580,rt6,rt580,rt580,rt580,rt6,rt580,(71074188,3876724),(99396267,2735437),(99745428,2725309),(128841467,2073055),(135266447,1975031)],
quote90 11937 95049213025 6018009028 142780619 1861805 0 0 0 0 0 0 [rt5,rt0,rt0,(267277512,933127),rt3,rt0,(229119326,1113296),(113145317,2384033),rt8,rt1,rt3,rt2,rt0,rt1,rt2,rt0,rt3,rt0,rt0,(83793888,3269150),(44366635,6290719),(174462500,1497193),(107757642,2512573),(129001555,2069980),(135375969,1973381)] [rt641,rt641,rt641,rt641,rt641,rt641,(71760126,3839257),(71760126,3839257),(196994772,1310455),(196994772,1310455),(117897478,2283312),rt581,rt581,rt581,(117897478,2283312),rt581,rt581,rt581,(117897478,2283312),rt581,(72755290,3784898),(100309209,2708956),(100311529,2708888),(129001555,2069980),(135375969,1973381)],
quote90 11937 96175826468 3770486125 148390884 1782532 0 0 0 0 0 0 [rt2,rt5,rt0,rt1,rt1,rt5,(237783563,1064337),(117423953,2292410),rt1,rt0,rt0,rt5,rt0,rt0,rt5,rt2,rt0,rt0,rt1,(85424803,3202592),(45243640,6166498),(175304790,1490212),(108277887,2500161),(129138509,2067368),(135469664,1971969)] [rt642,rt642,rt642,rt642,rt642,rt642,(74090632,3711958),(74090632,3711958),(200888811,1278183),(200888811,1278183),(120227984,2238538),rt582,rt582,rt582,(120227984,2238538),rt582,rt582,rt582,(120227984,2238538),rt582,(74193460,3706342),(100752109,2696109),(100795824,2694841),(129138509,2067368),(135469664,1971969)],
quote90 11937 92680032258 2986384416 129347411 2064221 0 0 0 0 0 0 [rt2,(257752672,966616),rt0,(242131295,1039770),rt1,(161420837,1633642),(208373696,1230521),(102900562,2633789),rt2,rt1,(175014250,1492620),rt0,rt3,rt2,rt0,rt1,rt1,rt3,rt0,(79888828,3431944),(42266736,6608437),(172445723,1513907),(106511970,2542293),(128673633,2076280),(135151626,1976761)] [rt643,rt643,rt643,rt643,rt643,rt643,(66179969,4172241),(66179969,4172241),(187670893,1387727),(187670893,1387727),(112317321,2403788),rt583,rt583,rt583,(112317321,2403788),rt583,rt583,rt583,(112317321,2403788),rt583,(69311739,3977188),(99151934,2742524),(99151934,2742524),(128673633,2076280),(135151626,1976761)],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt0,rt0,rt2,rt0,rt0,rt0,rt0,(117710206,2286910),rt2,rt3,(187381066,1390129),rt0,rt1,rt3,rt3,rt1,rt0,rt0,rt1,(85533916,3198139),(45302314,6158187),(175361141,1489745),(108312693,2499331),rt875,rt876] [rt185,rt185,rt185,rt185,rt185,rt185,rt877,rt877,(201149334,1276024),(201149334,1276024),(120383902,2235543),rt584,rt584,rt584,(120383902,2235543),rt584,rt584,rt584,(120383902,2235543),rt584,(74289678,3701086),(100781740,2695249),(100828225,2693901),rt875,rt876]]
private theorem success : checkAll pk1_30_30_26_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541509640124400,34012505351061728,29368501310865240,41597172336001160,24201173352527636,37921859491101896,36128856021166080,43607217473938928⟩,⟨15541508385829252,30614324182653004,24943862721933024,36552826331698512,21340390336099276,33817418027770488,29877880751602856,38891056256215792⟩,⟨11210363659252440,23624100538304340,21625384526845320,28953996566121912,19330111065895764,26970224807209116,25048370418117024,31408373749619264⟩,⟨11210361867380312,22339168087021576,21625382734973192,28195419142114140,18926057878266972,26179404224569468,25048368626244896,30750055823433752⟩,⟨9013093020656402,20923564746458024,20678560889464532,26774595393967048,17382717148932186,24814602110345388,24067782009248860,29303911418738972⟩,⟨9013092864811490,20923564590613112,18345467159857996,25604389108620332,16431623342146844,24372438617695092,22232439140263040,28087678913420452⟩,⟨6688219405221383,18707039900020904,18345465234381336,24253511573844852,15522000301387704,22572536901986248,21933439370139836,26786908345523488⟩,⟨6688218646961295,18707039141760816,16888308747476268,23560201856356772,14785851135113758,22250411393562380,20778367063218272,26035118715115872⟩,⟨1788367369274011,17631674861498332,15431150859309296,22703017682437708,11539277916078312,21276041717618204,18973287609479548,24886437426220228⟩,⟨1788367237610587,15846513322260338,15431150727645872,21883652274928828,11539277784414888,20178941439302400,18973287477816124,24220166892670532⟩,⟨1788366979612571,15846513064262322,15431150469647856,21883652016930812,11539277526416872,20178941181304384,18973287219818108,24220166634672516⟩,⟨1788366222436275,14105979934700818,15431149712471560,21084770115805200,11539276769240576,19109267781142016,18973286462641812,23570552235657104⟩,⟨1788361513145543,14105975225410086,13157347754841614,19921633709663736,10816982389816192,18738649157300080,17395248109418092,22611787790790392⟩,⟨1788361091460341,9062893827326720,8609752836477983,13916475953946288,7205533617462730,12922372109852486,12302265974526470,16656847078205458⟩,⟨3272600436,4824752971624354,3816177307687457,8640927006711375,4790485651970705,9666992956014272,8606659687057727,13483166991101292⟩]
private theorem credit : claim92 pk1_30_30_26_0 mn introIndices startCap (flat92 44803267106261616) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_30_26_0 lg 44803267106261616 ≤ 81042316850249080 := by decide +kernel
theorem cert : Cert pk1_30_30_26_0 vx1 81042316850249080 := approve _ lg mn tickets _ success 44803267106261616 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_30_26_0 81042316850249080 ≤ 84743526437691076 := by decide +kernel
end pk1_30_30_26_0_v
namespace pk1_30_30_28_0_v
private def lg : Ledger := ⟨vx1,vx16,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,11274271547,2695569068,235108990],
vx0,
![821471684109,135716271936,13032290319,0],
vx0,
vx0,
![0,0,0,1509080648],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,566607063508,5333411803,146191221],
![7342357999136,0,120591674810,1789850435],
![0,7421599484,48591595529,0],
![33804119729130,586683616965,0,0],
![23136688578751,131256091643,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732055391,111149066157,21550214651,395586707]
  | some i => match i.val with
    | 1 => ![339162332107,51041096714,8669966981,546762990]
    | 3 => ![707907740802,60094764567,13765911919,254188806]
    | 4 => ![598187407802,55423529064,11628541546,303476355]
    | 5 => ![1415604036874,104247132984,16169001969,534985952]
    | 7 => vx37
    | 9 => ![1443199389865,108294975231,19104550560,524061112]
    | 10 => vx37
    | 12 => ![1461010009885,108732018129,19378493208,517010710]
    | 13 => ![1415604036874,104247137632,16578821776,534985952]
    | 15 => ![1580584564405,110644711205,20525432697,476441484]
    | 16 => ![2128523035539,118304182465,24311945037,348022850]
    | 17 => vx37
    | 18 => ![1474971583219,105499125001,18642910879,511483988]
    | 23 => ![1701400406874,108868682445,19433361147,441215106]
    | 24 => ![1537289548874,106249914901,17558891787,494669987]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478255,1463912),(143934065,1844425),rt3,rt818,rt819,rt820,(145243508,1824693),(71725160,3841167),rt1,rt1,rt878,rt1,rt0,rt2,rt0,rt0,rt879,rt0,rt0,rt880,rt881,rt846,rt847,rt195,rt151] [rt19,rt19,rt19,rt19,rt19,rt19,rt882,rt882,(102846772,2635350),(102846772,2635350),rt199,rt69,rt69,rt69,rt199,rt69,rt69,rt69,rt199,rt69,rt69,rt422,rt422,rt195,rt151],
quote90 11937 60093978491 8067331922 236442075 1071918 206990518 1238337 146261895 1809348 119659832 2249454 [rt0,(226126722,1130206),rt3,rt1,(192052834,1351412),(141614686,1879374),(208942818,1227305),(103181609,2625637),rt1,rt5,(153338723,1725994),rt1,rt3,rt2,rt0,rt1,rt0,rt1,rt5,(69994588,3935695),(37584057,7449243),(170527433,1529805),(105327128,2570561),(128361724,2082272),(134938239,1979976)] [rt644,rt644,rt644,rt644,rt644,rt644,(73962008,3718984),(73962008,3718984),(126508557,2117875),(126508557,2117875),(131627010,2029871),rt585,rt585,rt585,(131627010,2029871),rt585,rt585,rt585,(131627010,2029871),rt585,(61632779,4488605),(98048965,2774517),(98048965,2774517),(128361724,2082272),(134938239,1979976)],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt1,rt0,rt0,rt3,rt749,rt750,(182225690,1432855),(89987966,3034953),rt0,rt0,rt5,rt0,rt1,rt2,rt0,rt0,rt3,rt0,rt3,(64965481,4252737),(35492392,7897063),(168518564,1552537),(104086340,2600164),rt826,rt827] [rt18,rt18,rt18,rt18,rt18,rt18,rt883,rt883,(119467977,2253140),(119467977,2253140),(122169619,2201235),rt586,rt586,rt586,(122169619,2201235),rt586,rt586,rt586,(122169619,2201235),rt586,(58202731,4761535),(96893916,2808021),(96893916,2808021),rt826,rt827],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt1,rt15,rt3,rt5,rt6,rt326,rt3,rt10,rt6,rt0,(164416773,1599408),rt0,rt6,rt0,rt6,rt5,rt5,rt152,rt5,rt884,rt762,(175389678,1489509),rt763,rt5,rt171] [rt9,rt9,rt9,rt9,rt9,rt9,rt172,rt172,rt645,rt645,rt332,rt88,rt88,rt88,rt332,rt88,rt88,rt88,rt332,rt88,rt764,rt333,rt333,rt5,rt171],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt3,rt0,rt1,rt1,rt0,rt326,rt0,rt646,rt0,rt0,(164416773,1599408),rt8,rt1,rt0,rt0,rt0,rt1,rt1,rt3,rt884,rt762,(175389678,1489509),rt763,rt183,rt171] [rt9,rt9,rt9,rt9,rt9,rt9,rt172,rt172,rt645,rt645,rt332,rt88,rt88,rt88,rt332,rt88,rt88,rt88,rt332,rt88,rt764,rt333,rt333,rt183,rt171],
quote90 11937 108294181864 5209236285 161902900 1628133 0 0 0 0 0 0 [rt2,rt1,rt1,rt0,rt0,(192975196,1343768),rt0,(134568588,1985546),rt1,rt0,rt3,rt3,rt3,rt3,rt2,rt5,(229160554,1113063),rt0,rt1,(81958565,3344049),(43172771,6469069),(175894923,1485322),(108642385,2491465),(129234463,2065923),(135535309,1970980)] [rt312,rt312,rt312,rt312,rt312,rt312,(96354603,2823665),(96354603,2823665),(145320260,1823537),(145320260,1823537),(151199822,1750435),rt432,rt432,rt432,(151199822,1750435),rt432,rt432,rt432,(151199822,1750435),rt432,rt432,(101135136,2684998),(101135136,2684998),(129234463,2065923),(135535309,1970980)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt5,rt3,rt1,rt5,rt0,rt6,rt0,rt646,rt5,rt15,(164416773,1599408),rt5,rt1,rt3,rt0,rt1,rt1,rt1,rt3,rt884,rt762,rt0,rt763,rt183,rt171] [rt9,rt9,rt9,rt9,rt9,rt9,rt172,rt172,rt645,rt645,rt332,rt88,rt88,rt88,rt10,rt88,rt88,rt88,rt10,rt88,rt764,rt333,rt333,rt183,rt171],
quote90 11937 108731234298 5019017787 164224448 1601605 0 0 0 0 0 0 [rt3,rt5,rt3,rt0,rt0,rt3,rt0,(136259592,1960066),rt1,rt1,(180960543,1443340),rt5,rt1,rt3,rt5,rt0,rt0,rt1,rt0,(82603136,3317744),(43512308,6416841),(176221019,1482619),(108843800,2486659),(129287485,2065124),(135571583,1970433)] [rt313,rt313,rt313,rt313,rt313,rt313,(97543729,2789172),(97543729,2789172),(146463145,1806316),(146463145,1806316),(152388947,1736847),rt433,rt433,rt433,(152388947,1736847),rt433,rt433,rt433,(152388947,1736847),rt433,rt433,(101322633,2679560),(101322633,2679560),(129287485,2065124),(135571583,1970433)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt3,rt10,rt6,rt0,rt3,rt631,rt5,rt6,rt6,rt0,rt3,rt152,rt0,rt10,rt1,rt6,rt15,rt0,rt1,(76015674,3615783),rt762,rt3,rt763,rt183,rt171] [rt9,rt9,rt9,rt9,rt9,rt9,rt172,rt172,rt6,rt6,(142949849,1859255),rt587,rt587,rt587,(142949849,1859255),rt587,rt587,rt587,(142949849,1859255),rt587,rt764,rt333,rt333,rt183,rt171],
quote90 11937 110643917102 4884916548 173944274 1501488 0 0 0 0 0 0 [rt10,rt6,rt152,rt15,rt1,rt3,rt3,rt5,rt3,rt0,rt0,rt0,rt6,rt0,rt5,rt0,rt5,rt5,rt10,(85301817,3207611),(45791826,6088852),(178410305,1464475),(110196024,2454398),rt832,(135815116,1966763)] [rt73,rt73,rt73,rt73,rt73,rt73,rt885,rt885,(154136042,1716883),(154136042,1716883),rt3,rt588,rt588,rt588,(160372285,1645623),rt588,rt588,rt588,(160372285,1645623),rt588,(75092412,3659606),(102581417,2643047),(102581417,2643047),rt832,(135815116,1966763)],
quote90 11937 118303384487 1994033781 202924386 1261313 0 0 0 0 0 0 [rt2,rt3,rt2,rt0,rt0,rt0,rt0,(166712994,1573169),rt1,rt3,rt3,rt2,rt3,rt2,rt3,rt3,rt0,rt1,rt1,(94211257,2888586),(56237507,4935016),(188442503,1381333),(116392462,2312227),rt834,rt835] [rt99,rt99,rt99,rt99,rt99,rt99,rt886,rt886,(189296374,1374256),rt0,(177167206,1474777),rt589,rt589,rt589,(177167206,1474777),rt589,rt589,rt589,(177167206,1474777),rt589,(92221917,2957531),(106047792,2553367),(108349678,2498448),rt834,rt835],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt1,rt10,rt0,rt10,rt3,rt326,rt3,rt646,rt15,rt1,rt5,rt1,rt0,rt1,rt0,rt5,rt1,rt0,rt0,rt884,rt762,rt5,rt763,rt183,rt171] [rt9,rt9,rt9,rt9,rt9,rt9,rt172,rt172,rt6,rt15,rt332,rt88,rt88,rt88,rt332,rt88,rt88,rt88,rt332,rt88,rt764,rt333,rt333,rt183,rt171],
quote90 11937 105498340787 5671099730 157990699 1672837 0 0 0 0 0 0 [rt1,rt0,rt1,rt1,rt1,rt0,rt2,(131718960,2028485),rt0,rt1,rt0,rt2,rt0,rt0,rt1,rt0,rt0,rt3,rt2,(80872354,3388377),(43778466,6375900),(176476641,1480501),(109001687,2482893),(129329048,2064497),(135600018,1970004)] [rt647,rt647,rt647,rt647,rt647,rt647,rt152,rt152,rt5,(147359036,1794323),(152082987,1740343),rt590,rt590,rt590,(152082987,1740343),rt590,rt590,rt590,(152082987,1740343),rt590,(71790772,3837583),(101469609,2675296),(101469609,2675296),(129329048,2064497),(135600018,1970004)],
quote90 11937 108867894480 3070938549 164689428 1596292 0 0 0 0 0 0 [rt2,rt3,rt2,rt1,(266210380,936879),rt3,rt0,(136598281,1954962),rt1,rt1,rt0,rt0,rt0,rt2,rt3,rt0,rt1,rt0,rt0,(82732237,3312476),(48095012,5791564),(180622321,1446143),(111562287,2421801),rt837,rt838] [rt74,rt74,rt74,rt74,rt74,rt74,rt887,rt887,(161888601,1628296),(161888601,1628296),(155580553,1700377),rt591,rt591,rt591,(155580553,1700377),rt591,rt591,rt591,(155580553,1700377),rt591,(78869324,3480335),(102930486,2632921),(103853271,2606155),rt837,rt838],
quote90 11937 106249127050 2102341819 148804093 1777810 0 0 0 0 0 0 [rt2,rt1,rt1,rt2,(240532714,1048803),rt3,rt2,(125027481,2146330),rt5,rt2,rt0,rt2,rt0,rt1,rt0,rt0,rt3,rt0,rt3,(78321720,3506327),(44966468,6205757),(177617618,1471045),(109706417,2466079),rt840,rt841] [rt75,rt75,rt75,rt75,rt75,rt75,rt888,rt888,(151357873,1748629),(151357873,1748629),(147286440,1795152),rt592,rt592,rt592,(147286440,1795152),rt592,rt592,rt592,(147286440,1795152),rt592,(73738936,3731169),(101732742,2667664),(102125642,2656267),rt840,rt841],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt2,rt0,rt0,rt1,rt1,rt1,rt3,(149665279,1767970),rt3,rt1,(192154983,1350565),rt8,rt5,rt1,rt3,rt3,rt3,rt3,rt1,(87713069,3113795),(51628101,5387818),(184015556,1418021),(113658136,2371798),rt843,rt844] [rt76,rt76,rt76,rt76,rt76,rt76,rt889,rt889,(173781037,1502841),(173781037,1502841),(164947162,1593347),rt593,rt593,rt593,(164947162,1593347),rt593,rt593,rt593,(164947162,1593347),rt593,(84663113,3233677),(103915418,2604352),(105804295,2559176),rt843,rt844]]
private theorem success : checkAll pk1_30_30_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201120828753564,41672116539690888,37028112499494400,49256783524630328,31860784541156800,45581470679731056,43788467209795240,51266828662568096⟩,⟨23201119713721344,38273935510545104,32603474049825116,44212437659590592,29000001663991372,41477029355662576,37537492079494944,46550667584107872⟩,⟨15838087063100350,30261577137250392,29284995556711420,36613607595988016,26939502057932820,34629835837075224,32707981447983132,39067984779485368⟩,⟨15838083174255646,28768615503888400,29284991667866716,35855028075007668,25250219993697592,33833814943021044,32707977559138428,38409664756327280⟩,⟨13442103145794162,27123827046782132,28062540939892660,34301533965131024,23448440350190936,32168684473082832,31594612766255124,36935742722849624⟩,⟨12471050646059916,27123826535824252,25138452870115080,32865992070503364,22311356066006152,31595404709136232,29416863578678804,35628201187911680⟩,⟨11073674594492046,24396960091809436,25138448306930820,31427902857919492,21272172264419188,29446828791570268,29087750499451180,34238092575263428⟩,⟨11073674418582770,24396959915900160,23380351416966700,30549034836246456,20422297282682648,29026006224014256,27716598741896552,33381671960546992⟩,⟨6347785084034816,23364723066330028,21622249440536132,29492797269978692,16931145163448774,27841539455059560,25646324908456116,32055775922543920⟩,⟨6347784488409764,21447321007911148,21622248844911080,28605974383712224,16931144567823722,26612198657562868,25646324312831064,31333583663359684⟩,⟨6347784308721224,21447320828222608,21622248665222540,28605974204023684,16931144388135182,26612198477874328,25646324133142524,31333583483671144⟩,⟨5837614933812618,19577849927434900,21622244190658812,27741317996084576,16815286382982364,25413587306485756,25646319658578796,30629442137137208⟩,⟨5837614248802774,19577849242425056,18991471962841272,25209211512930472,16002124849885870,24981309778583256,23790553566046464,29509806905237128⟩,⟨5837613896361174,12736532497988286,13729928524784270,19179052617475928,11936320257011032,18363956516470368,17897080446198082,22565394939631088⟩,⟨3759794420,5576553858053708,5849125846825959,11425675945085246,7409203067020180,13046438569193196,13258325154051720,18895560656224736⟩]
private theorem credit : claim92 pk1_30_30_28_0 mn introIndices startCap (flat92 52462874118305840) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_30_28_0 lg 52462874118305840 ≤ 89482779949394076 := by decide +kernel
theorem cert : Cert pk1_30_30_28_0 vx1 89482779949394076 := approve _ lg mn tickets _ success 52462874118305840 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_30_28_0 89482779949394076 ≤ 93384877124659852 := by decide +kernel
end pk1_30_30_28_0_v
namespace pk1_30_30_2_0_v
private def lg : Ledger := ⟨vx1,vx36,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![245743830275,66933793905,689230440,499090443],
vx0,
![1705546604006,0,20139606583,0],
![0,134149955044,0,0],
vx0,
![0,0,0,852068438],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,56230491554,0,1750811562],
![11548848354037,586663959288,147124817224,0],
![0,3541164144,990405936,0],
![30506618134902,474253450611,29972345892,0],
![22856032845581,117186100537,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883134036,96252065355,18379831393,466973793]
  | some i => match i.val with
    | 1 => ![339162323400,51041113982,8669967073,546762988]
    | 3 => ![693581342800,59423138920,14009949273,259446018]
    | 4 => ![554279421711,53828834459,11911107598,328445965]
    | 5 => ![1073148418900,92916292424,16168998081,534984890]
    | 7 => ![1082221329199,92916292424,16168998081,534984794]
    | 9 => ![1097007098470,93365761710,16528474440,522526396]
    | 10 => ![1073148418900,92916292424,16168998026,534984890]
    | 12 => ![1098120891199,93386743380,16545254291,521944870]
    | 13 => ![1152087192199,92916322287,16578821642,534984794]
    | 15 => ![1325810515420,98936654871,18616333322,460707708]
    | 16 => ![1738801111300,107403281481,22309659565,380995570]
    | 17 => ![1119395499970,92916322287,16168998026,534984794]
    | 18 => ![1247702706760,93415961403,16568549167,521137640]
    | 23 => ![1243640525199,96854188683,17896295752,480998462]
    | 24 => ![1061908870300,92657381076,15961910340,542162186]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(176924507,1476789),rt5,(173455389,1505539),(134033703,1993606),(121181161,2220226),(89355776,3056863),(119193183,2258419),(58860802,4707892),rt2,rt0,rt821,rt0,rt0,rt5,rt1,rt1,rt0,rt0,rt0,rt822,rt823,rt2,rt890,rt434,rt334] [rt21,rt21,rt21,rt21,rt21,rt21,rt854,rt854,(166713780,1573160),(166713780,1573160),rt196,rt68,rt68,rt68,rt196,rt68,rt68,rt68,rt196,rt68,rt68,rt64,rt64,rt434,rt334],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,(228809788,1115045),rt0,(214942524,1193403),(194331602,1332526),(143294990,1854054),(185942961,1402048),(91823655,2971334),rt2,rt0,rt0,rt1,rt0,rt0,rt0,rt1,rt0,rt0,rt0,(82388300,3326512),(55147924,5033085),rt1,(163315780,1611988),(133810562,1996969),(138094376,1932419)] [rt308,rt308,rt308,rt308,rt308,rt308,rt855,rt855,(196713680,1312785),(196713680,1312785),(146547090,1805051),rt435,rt435,rt435,(146547090,1805051),rt435,rt435,rt435,(146547090,1805051),rt435,rt435,(115813307,2323353),(115813307,2323353),(133810562,1996969),(138094376,1932419)],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt1,rt3,(237007164,1068724),(183141893,1425262),(165580346,1586112),(122094569,2202677),(159707440,1653220),(78867842,3480405),rt8,rt0,(169671125,1539367),rt0,rt0,rt3,rt0,rt2,(216553946,1184298),rt0,rt1,(77449849,3547710),(52492332,5294381),rt2,(161740468,1629989),(133395862,2003217),(137810665,1936694)] [rt184,rt184,rt184,rt184,rt184,rt184,rt858,rt858,(184922435,1410505),(184922435,1410505),(139490262,1911385),rt436,rt436,rt436,(139490262,1911385),rt436,rt436,rt436,(139490262,1911385),rt436,rt436,(114696194,2347032),(114696194,2347032),(133395862,2003217),(137810665,1936694)],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt1,rt3,rt10,rt6,rt5,rt760,rt3,rt576,rt10,rt1,(190710453,1362537),rt0,rt6,rt0,rt152,rt15,rt15,rt3,rt15,rt891,(57656678,4809738),rt2,(164803988,1594983),rt892,rt893] [rt9,rt9,rt9,rt9,rt9,rt9,rt428,rt428,rt0,rt0,(153213716,1727423),rt200,rt200,rt200,(153213716,1727423),rt200,rt200,rt200,(153213716,1727423),rt200,rt200,rt894,rt894,rt892,rt893],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt3,rt0,rt1,rt5,rt0,rt3,rt1,rt576,rt3,rt0,(190710453,1362537),rt2,rt0,rt1,rt0,rt3,rt0,rt3,rt0,rt891,(57829638,4794470),rt2,(164906589,1593811),(134229340,1990658),(138380877,1928102)] [rt9,rt9,rt9,rt9,rt9,rt9,rt863,rt863,(207852938,1233464),(207852938,1233464),(153673331,1722171),rt437,rt437,rt437,(153673331,1722171),rt437,rt437,rt437,(153673331,1722171),rt437,rt437,(116941409,2301680),(116941409,2301680),(134229340,1990658),(138380877,1928102)],
quote90 11937 93364977043 5753658008 133781347 1997409 0 0 0 0 0 0 [rt2,rt3,rt3,rt0,rt1,(166954224,1570413),rt3,(106282076,2547777),rt1,rt2,(192563423,1347180),rt1,rt0,rt8,rt1,rt0,rt1,rt0,rt8,(87899510,3107333),(58111511,4769588),rt1,(165073797,1591900),(134273358,1989995),(138410990,1927648)] [rt648,rt648,rt648,rt648,rt648,rt648,(68021827,4057526),(68021827,4057526),rt0,rt1,(154422364,1713612),rt438,rt438,rt438,(154422364,1713612),rt438,rt438,rt438,(154422364,1713612),rt438,rt438,(117059983,2299402),(117059983,2299402),(134273358,1989995),(138410990,1927648)],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt5,rt1,rt0,rt3,rt1,rt10,rt1,rt576,rt0,rt5,rt0,rt6,rt1,rt0,rt1,rt1,rt0,rt0,rt3,rt891,(57656678,4809738),rt3,(164803988,1594983),rt892,rt893] [rt9,rt9,rt9,rt9,rt9,rt9,rt428,rt428,rt1,rt0,rt15,rt200,rt200,rt200,rt3,rt200,rt200,rt200,rt3,rt200,rt200,rt894,rt894,rt892,rt893],
quote90 11937 93385957731 5602196923 133917164 1995362 0 0 0 0 0 0 [rt0,rt0,rt6,rt3,rt0,(167123718,1568476),rt0,(106385656,2545306),rt3,rt1,(192649918,1346463),rt3,(319436618,749739),rt1,rt1,rt1,rt5,rt1,rt0,(87938992,3105965),(58132742,4767714),(267279276,933121),(165086392,1591756),(134276673,1989945),(138413259,1927614)] [rt649,rt649,rt649,rt649,rt649,rt649,(68078245,4054012),(68078245,4054012),rt1,rt3,(154478782,1712967),rt439,rt439,rt439,(154478782,1712967),rt439,rt439,rt439,(154478782,1712967),rt439,rt439,(117068914,2299231),(117068914,2299231),(134276673,1989945),(138413259,1927614)],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt3,rt3,rt6,rt15,rt10,rt631,rt10,(106592862,2540363),rt10,rt3,rt6,rt6,rt0,rt6,rt0,rt3,rt5,rt1,rt5,(88017974,3103228),(59161534,4684102),rt0,(165696677,1584782),(134437330,1987524),(138523170,1925958)] [rt9,rt9,rt9,rt9,rt9,rt9,rt872,rt872,rt6,rt5,(157212637,1681728),rt440,rt440,rt440,rt3,rt440,rt440,rt440,rt3,rt440,rt440,(116989870,2300749),(117501690,2290916),(134437330,1987524),(138523170,1925958)],
quote90 11937 98935777976 5336106204 157765465 1675411 0 0 0 0 0 0 [rt10,rt5,rt5,rt6,rt0,(188043709,1384638),rt3,(119170095,2258863),rt3,rt3,rt0,rt1,rt5,rt1,rt15,rt0,rt6,rt15,rt10,(92812119,2937076),(62473327,4428295),rt1,(167661252,1562334),(134954503,1979731),(138876985,1920626)] [rt650,rt650,rt650,rt650,rt650,rt650,(79612679,3445051),(79612679,3445051),rt1,rt3,(166013216,1581165),rt441,rt441,rt441,(166013216,1581165),rt441,rt441,rt441,(166013216,1581165),rt441,rt441,(118894843,2264151),(118894843,2264151),(134954503,1979731),(138876985,1920626)],
quote90 11937 107402446010 2644223917 189064835 1376175 0 0 0 0 0 0 [rt8,rt1,rt8,rt1,rt2,rt1,rt2,(141968401,1874044),rt1,rt1,rt5,rt5,rt0,rt0,rt0,rt2,rt0,rt1,rt0,(101502297,2674348),(70346411,3916477),rt2,(172331611,1514853),(136183971,1961205),(139718106,1907952)] [rt651,rt651,rt651,rt651,rt651,rt651,(100534183,2702430),(100534183,2702430),rt1,rt0,rt0,rt442,rt442,rt442,(186934720,1393829),rt442,rt442,rt442,(186934720,1393829),rt442,rt442,(121573921,2212680),(122206769,2200522),(136183971,1961205),(139718106,1907952)],
quote90 11937 92915508260 6112114985 136511635 1956268 0 0 0 0 0 0 [rt0,rt5,rt0,rt10,rt3,rt3,rt0,rt576,rt5,rt3,rt3,rt1,rt3,rt0,rt1,rt3,rt3,rt0,rt3,rt891,(58538314,4733404),rt0,(165326979,1589007),(134340008,1988991),(138456588,1926961)] [rt9,rt9,rt9,rt9,rt9,rt9,(69155989,3986888),(69155989,3986888),rt6,rt5,(155556526,1700652),rt443,rt443,rt443,rt3,rt443,rt443,rt443,rt3,rt443,rt443,(116989870,2300749),(117239523,2295953),(134340008,1988991),(138456588,1926961)],
quote90 11937 93415084197 6072261833 140411362 1897506 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt1,(167359019,1565787),rt0,(106529451,2541876),rt2,rt8,rt0,rt2,rt3,rt2,rt1,rt0,rt1,rt2,rt1,(87993803,3104065),(60984312,4539905),rt2,(166777959,1572427),(134721977,1983235),(138717906,1923023)] [rt652,rt652,rt652,rt652,rt652,rt652,(75655851,3632862),(75655851,3632862),(210097607,1220780),(210097607,1220780),(162056388,1626379),rt444,rt444,rt444,(162056388,1626379),rt444,rt444,rt444,(162056388,1626379),rt444,rt444,(117147949,2297712),(118268467,2276185),(134721977,1983235),(138717906,1923023)],
quote90 11937 96853293348 3733146244 151663452 1745137 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,(245154692,1022686),rt3,(232319031,1095215),(114725418,2346335),rt8,rt0,(199614049,1288748),rt1,rt0,rt3,rt0,rt1,rt0,rt0,rt3,(91117913,2995793),(60906869,4546031),rt2,(166732019,1572952),(134709883,1983417),(138709633,1923148)] [rt653,rt653,rt653,rt653,rt653,rt653,(75450057,3642631),(75450057,3642631),rt1,(217556858,1178631),(161850594,1628731),rt445,rt445,rt445,rt3,rt445,rt445,rt445,(161850594,1628731),rt445,rt445,(118235890,2276811),(118235890,2276811),(134709883,1983417),(138709633,1923148)],
quote90 11937 92656577403 2987912527 129501076 2061905 0 0 0 0 0 0 [rt2,rt2,rt1,(241847071,1041376),(218656261,1172418),(161231355,1635807),rt1,(102784767,2637148),rt2,rt3,(189642990,1371384),rt1,rt1,rt1,rt3,rt2,rt5,rt2,rt0,(86566418,3156003),(57442413,4828652),rt2,(164676884,1596435),(134168871,1991569),(138339507,1928725)] [rt654,rt654,rt654,rt654,rt654,rt654,(66243802,4168266),(66243802,4168266),rt1,(206689524,1240038),(152644339,1733929),rt446,rt446,rt446,(152644339,1733929),rt446,rt446,rt446,(152644339,1733929),rt446,rt446,(116778517,2304810),(116778517,2304810),(134168871,1991569),(138339507,1928725)],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt3,rt1,rt0,rt0,rt0,rt0,rt3,(117710206,2286910),rt2,rt0,(202106501,1268091),rt1,rt3,rt0,rt0,rt2,rt0,rt0,rt1,(92255644,2956362),(60453970,4581859),(269508620,925283),(166463358,1576022),(134639158,1984483),(138661247,1923877)] [rt185,rt185,rt185,rt185,rt185,rt185,rt877,rt877,(220273350,1163281),(220273350,1163281),rt3,rt447,rt447,rt447,rt3,rt447,rt447,rt447,(160647087,1642483),rt447,rt447,(118045372,2280471),(118045372,2280471),(134639158,1984483),(138661247,1923877)]]
private theorem success : checkAll pk1_30_30_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541519081010610,34012514791947936,29368510751751448,41597181776887376,24201182793413848,37921868931988096,36128865462052288,43607226914825136⟩,⟨15541517793523702,30614333590347460,24943872129627472,36552835739392960,21340399743793724,33817427435464936,29877890159297304,38891065663910232⟩,⟨11210373061880208,23624109940932112,21625393929473084,28954005968749684,19330120468523488,26970234209836896,25048379820744784,31408383152247032⟩,⟨11210371924394528,22339178144035796,21625392791987404,28195429199128360,18926067935281180,26179414281583688,25048378683259104,30750065880447960⟩,⟨9013103059457366,20923574785259000,20678570928265500,26774605432768024,17382727187733150,24814612149146364,24067792048049824,29303921457539936⟩,⟨9013102813244770,20923574539046404,18345477108291276,25604399057053624,16431633290580124,24372448566128384,22232449088696320,28087688861853736⟩,⟨6688230101057358,18707050595856884,18345475930217308,24253522269680832,15522010997223676,22572547597822240,21933450065975808,26786919041359468⟩,⟨6688229579579146,18707050074378672,16888319680094098,23560212788974628,14785862067731606,22250422326180248,20778377995836124,26035129647733724⟩,⟨1788376290040465,17631683782264810,15431159780075742,22703026603204180,11539286836844776,21276050638384684,18973296530246004,24886446346986700⟩,⟨1788376071206005,15846522155855774,15431159561241282,21883661108524260,11539286618010316,20178950272897840,18973296311411544,24220175726265964⟩,⟨1788375786228897,15846521870878666,15431159276264174,21883660823547152,11539286333033208,20178949987920732,18973296026434436,24220175441288856⟩,⟨1788372334749017,14105986047013578,15431155824784294,21084776228117952,11539282881553328,19109273893454776,18973292574954556,23570558347969860⟩,⟨1788364058146757,14105977770411318,13157350299842820,19921636254664964,10816984934817418,18738651702301316,17395250654419306,22611790335791620⟩,⟨1788363539592909,9062896275459298,8609755284610546,13916478402078862,7205536065595304,12922374557985072,12302268422659040,16656849526338032⟩,⟨5740942850,4824755439966768,3816179776029871,8640929475053789,4790488120313119,9666995424356686,8606662155400141,13483169459443706⟩]
private theorem credit : claim92 pk1_30_30_2_0 mn introIndices startCap (flat92 44803276145030816) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_30_2_0 lg 44803276145030816 ≤ 83448174050664578 := by decide +kernel
theorem cert : Cert pk1_30_30_2_0 vx1 83448174050664578 := approve _ lg mn tickets _ success 44803276145030816 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_30_2_0 83448174050664578 ≤ 87149383638106574 := by decide +kernel
end pk1_30_30_2_0_v
namespace pk1_30_30_30_0_v
private def lg : Ledger := ⟨vx1,vx36,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![163780746368,25744240805,2484131640,257139819],
vx0,
![851853050415,141830607841,12954989308,0],
![0,0,366425830,0],
vx0,
![0,0,0,1477821904],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,250624346941,956874325,146191221],
![7342357999136,301519227023,122581267952,1869945358],
![0,1467070849,50978539865,0],
![33804119729130,598494831636,0,0],
![23136688578751,119278589988,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883109113,96252023394,18379831422,466973504]
  | some i => match i.val with
    | 1 => ![339162332106,51041099754,8669966989,546762984]
    | 3 => ![693339279801,59411799342,14014070268,259534836]
    | 4 => ![554279421712,53828834459,11911107575,328445965]
    | 5 => ![1073148418901,92916292424,16168998160,534985274]
    | 7 => ![1082221329200,92916292424,16168998160,534984794]
    | 9 => ![1095743515701,93341961280,16669089366,524188339]
    | 10 => ![1073148418901,92916292424,16168998160,534985274]
    | 12 => ![1096516794200,93356523312,16680979599,523818999]
    | 13 => ![1152087192200,92916370061,16578821873,534984794]
    | 15 => ![1267844034113,97632110832,19102452710,449109762]
    | 16 => ![1560530154785,107380076116,23512316382,360071670]
    | 17 => ![1108724527200,93155995470,16360709857,528340588]
    | 18 => ![1165448284200,94918910018,17741198786,490877314]
    | 23 => ![1216365475200,96181899222,18340626218,468510338]
    | 24 => ![1060302598200,92674590173,15985825548,541692724]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,(142681042,1863305),(173455389,1505539),(134033703,1993606),(121181161,2220226),(89355776,3056863),(141629448,1879151),(69940439,3938653),rt1,rt0,rt878,rt3,(210698870,1217382),rt0,rt1,rt0,rt879,rt1,(218157244,1175238),rt880,rt881,rt846,rt847,rt195,rt151] [rt21,rt21,rt21,rt21,rt21,rt21,rt19,rt19,(135666506,1969003),(135666506,1969003),rt199,rt69,rt69,rt69,rt199,rt69,rt69,rt69,rt199,rt69,rt69,rt422,rt422,rt195,rt151],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt1,rt1,rt1,(215004963,1193050),(194388054,1332059),(143336616,1853427),(208430738,1230199),(102928731,2632972),rt0,rt0,(154617890,1711377),rt2,rt0,rt2,rt1,rt1,(197341264,1307584),rt1,rt3,(70578490,3903801),(37306332,7506889),(170260701,1532630),(105162380,2574491),(128318354,2083105),(134908568,1980423)] [rt655,rt655,rt655,rt655,rt655,rt655,(73780741,3728885),(73780741,3728885),(165645928,1585362),(165645928,1585362),rt302,rt156,rt156,rt156,rt302,rt156,rt156,rt156,rt302,rt156,(61177347,4524634),(97895601,2778966),(97895601,2778966),(128318354,2083105),(134908568,1980423)],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [(241747318,1041940),rt0,(237007164,1068724),(183141893,1425262),(165580346,1586112),(122094569,2202677),(182143705,1433534),(89947480,3036356),rt0,rt3,(143777876,1846778),rt2,rt1,rt2,rt5,rt3,(183505984,1422244),rt0,rt5,(65630342,4206473),(34655351,8091655),(167714656,1561723),(103589803,2613797),rt856,rt857] [rt184,rt184,rt184,rt184,rt184,rt184,(64475597,4287246),(64475597,4287246),(153875161,1719864),rt3,(121370086,2216596),rt594,rt594,rt594,(121370086,2216596),rt594,rt594,rt594,(121370086,2216596),rt594,(56830097,4882705),rt859,rt859,rt856,rt857],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt1,rt10,rt6,rt15,rt5,rt760,rt1,(115142724,2336379),rt3,rt0,(164817204,1594832),rt1,rt6,rt0,rt5,rt10,rt152,rt5,rt6,(75234177,3652877),(39819698,7025024),rt0,rt860,rt426,rt427] [rt9,rt9,rt9,rt9,rt9,rt9,rt656,rt656,(176805664,1477774),(176805664,1477774),(139456677,1911891),rt157,rt157,rt157,(139456677,1911891),rt157,rt157,rt157,(139456677,1911891),rt157,(65298928,4229247),rt429,rt429,rt426,rt427],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt3,rt0,rt3,rt760,(233164075,1090440),(115142724,2336379),rt0,rt0,(164817204,1594832),rt1,rt3,rt1,rt1,rt5,rt1,rt0,rt1,(75234177,3652877),(39992658,6993945),(172840691,1510634),(106755924,2536472),rt861,rt862] [rt9,rt9,rt9,rt9,rt9,rt9,rt656,rt656,(177573635,1471409),rt0,(140062419,1902764),rt157,rt157,rt157,(140062419,1902764),rt157,rt157,rt157,(140062419,1902764),rt157,(65582559,4209449),(99369067,2736226),(99379030,2735937),rt861,rt862],
quote90 11937 93341173266 5754526058 133627255 1999731 0 0 0 0 0 0 [rt1,rt0,rt0,rt1,rt1,(168374576,1554183),rt5,(118229706,2276929),rt0,rt3,(167394993,1565376),rt1,rt0,rt0,rt1,rt5,rt1,rt0,rt2,(76410862,3597026),(40250443,6947624),(173088272,1508582),(106908843,2532824),rt864,rt865] [rt309,rt309,rt309,rt309,rt309,rt309,(84091616,3256999),(84091616,3256999),rt0,(178718240,1461923),(140965234,1889160),rt448,rt448,rt448,(140965234,1889160),rt448,rt448,rt448,(140965234,1889160),rt448,rt448,rt866,rt866,rt864,rt865],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt10,rt1,rt3,rt5,rt1,rt6,rt0,(115142724,2336379),rt1,rt6,(164817204,1594832),rt15,rt0,rt3,rt3,rt5,rt0,rt3,rt5,(75234177,3652877),(39819698,7025024),rt0,rt860,rt426,rt427] [rt9,rt9,rt9,rt9,rt9,rt9,rt656,rt656,rt5,rt3,rt6,rt157,rt157,rt157,rt6,rt157,rt157,rt157,rt6,rt157,(65298928,4229247),rt429,rt429,rt426,rt427],
quote90 11937 93355737041 5603345424 133721533 1998310 0 0 0 0 0 0 [rt1,rt3,rt1,rt3,rt1,(168494682,1552810),rt1,(118303104,2275519),rt3,rt3,(167456284,1564676),rt3,rt1,rt1,rt0,rt3,rt0,rt2,rt3,(76438839,3595698),(40265181,6944976),(173102426,1508465),(106917586,2532615),rt867,rt868] [rt310,rt310,rt310,rt310,rt310,rt310,(84143230,3254893),(84143230,3254893),rt0,rt3,(141016848,1888382),rt449,rt449,rt449,(141016848,1888382),rt449,rt449,rt449,(141016848,1888382),rt449,rt449,rt869,rt869,rt867,rt868],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt0,rt15,rt3,rt6,rt6,rt631,rt3,(117672499,2287635),rt3,rt5,rt5,rt10,rt0,rt5,rt2,rt5,rt6,rt0,rt0,(76198468,3607107),(41324554,6764370),rt0,(107546012,2517622),rt870,rt871] [rt9,rt9,rt9,rt9,rt9,rt9,(84349284,3246484),(84349284,3246484),rt5,rt6,(143293598,1854075),rt595,rt595,rt595,(143293598,1854075),rt595,rt595,rt595,(143293598,1854075),rt595,(67766688,4073417),(99590684,2729797),(100114523,2714603),rt870,rt871],
quote90 11937 97631325368 5386375126 154615124 1711409 0 0 0 0 0 0 [rt5,rt3,rt5,rt6,rt3,rt0,rt0,rt10,rt0,rt3,rt0,rt5,rt5,rt5,rt5,rt3,rt10,rt6,rt3,(82136423,3336791),(43531298,6413919),(176239257,1482468),(108855065,2486391),rt873,rt874] [rt311,rt311,rt311,rt311,rt311,rt311,(95515792,2847996),(95515792,2847996),rt5,rt0,(152455455,1736087),rt596,rt596,rt596,(152455455,1736087),rt596,rt596,rt596,(152455455,1736087),rt596,(71385450,3859722),(101243479,2681856),(101333120,2679255),rt873,rt874],
quote90 11937 107379293553 2645604853 190308552 1365868 0 0 0 0 0 0 [rt2,rt0,rt1,rt8,rt2,rt0,rt2,(160471848,1644485),rt5,rt0,(202669359,1263427),rt1,rt1,rt1,rt0,rt1,rt0,rt0,rt5,(92512572,2947458),(49110948,5670882),(181598042,1438057),(112164946,2407423),(130161773,2051950),(136169714,1961420)] [rt657,rt657,rt657,rt657,rt657,rt657,(115028463,2339105),(115028463,2339105),rt3,rt1,(171996523,1517630),rt597,rt597,rt597,(171996523,1517630),rt597,rt597,rt597,(171996523,1517630),rt597,(80535323,3402132),(104061283,2600761),(104414286,2592339),(130161773,2051950),(136169714,1961420)],
quote90 11937 93155213694 6104213960 135210282 1975877 0 0 0 0 0 0 [rt1,rt3,rt0,rt10,rt3,rt3,rt1,(116326129,2313501),rt6,rt0,rt6,rt1,rt0,rt0,rt0,rt3,rt1,rt3,rt1,(75685263,3631466),(40497904,6903158),(173325938,1506612),(107055639,2529322),(128816753,2073530),(135249540,1975286)] [rt658,rt658,rt658,rt658,rt658,rt658,(83384186,3285869),(83384186,3285869),rt6,rt6,(141831894,1876101),rt598,rt598,rt598,(141831894,1876101),rt598,rt598,rt598,(141831894,1876101),rt598,(66411094,4157846),(99491567,2732672),(99658035,2727844),(128816753,2073530),(135249540,1975286)],
quote90 11937 94918120745 6022361270 142127811 1871642 0 0 0 0 0 0 [rt3,rt0,rt5,(268805988,927753),rt0,(179203966,1457898),rt2,(124847667,2149785),rt3,rt2,rt0,rt0,rt0,rt0,rt2,rt3,rt0,rt3,(296873800,829069),(78933472,3477290),(41579263,6721959),(174364491,1498005),(107697107,2514017),(128985619,2070286),(135365067,1973545)] [rt659,rt659,rt659,rt659,rt659,rt659,(88745412,3078017),(88745412,3078017),(184618405,1413025),(184618405,1413025),(145619030,1819035),rt450,rt450,rt450,(145619030,1819035),rt450,rt450,rt450,(145619030,1819035),rt450,rt450,(100255177,2710523),(100255177,2710523),(128985619,2070286),(135365067,1973545)],
quote90 11937 96181041384 3770198695 148337226 1783145 0 0 0 0 0 0 [rt2,rt0,rt2,rt2,(251241411,989509),rt3,rt2,(128547836,2078697),rt0,rt1,(176011163,1484358),rt2,rt0,rt2,rt0,rt1,rt0,rt0,rt1,(80343890,3410344),(42549928,6564876),(175296734,1490279),(108272911,2500280),(129137199,2067388),(135468768,1971982)] [rt660,rt660,rt660,rt660,rt660,rt660,(92144879,2960201),(92144879,2960201),(188928309,1377307),rt0,(149018497,1775361),rt599,rt599,rt599,(149018497,1775361),rt599,rt599,rt599,(149018497,1775361),rt599,(69776136,3948264),(100756689,2695976),(100791193,2694975),(129137199,2067388),(135468768,1971982)],
quote90 11937 92673507035 2986809542 129305171 2064857 0 0 0 0 0 0 [rt2,rt1,rt2,(242209424,1039328),rt1,(161472923,1633046),rt1,(114012029,2363355),rt5,rt2,(163873016,1605621),rt1,rt3,rt0,rt2,rt1,rt5,rt0,rt3,(74803182,3673335),(39574808,7069028),(172439382,1513960),(106508053,2542386),(128672602,2076300),(135150921,1976772)] [rt661,rt661,rt661,rt661,rt661,rt661,(81725407,3353564),(81725407,3353564),rt3,(175718317,1486785),(138599025,1924815),rt600,rt600,rt600,(138599025,1924815),rt600,rt600,rt600,(138599025,1924815),rt600,(64897342,4257537),(99148287,2742630),(99148287,2742630),(128672602,2076300),(135150921,1976772)],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt0,rt0,rt8,rt3,(251778468,987621),rt3,rt0,(128789843,2074047),rt0,rt3,rt0,rt0,rt3,rt2,rt3,rt1,rt5,rt3,rt0,(80436137,3406179),(42616990,6554560),(175361141,1489745),(108312693,2499331),rt875,rt876] [rt185,rt185,rt185,rt185,rt185,rt185,(92318353,2954189),(92318353,2954189),rt3,rt3,(149253362,1772677),rt601,rt601,rt601,(149253362,1772677),rt601,rt601,rt601,(149253362,1772677),rt601,(69886109,3941620),(100781740,2695249),(100828225,2693901),rt875,rt876]]
private theorem success : checkAll pk1_30_30_30_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541516115228024,34012511826165352,29368507785968864,41597178811104784,24201179827631260,37921865966205520,36128862496269704,43607223949042552⟩,⟨15541515606580044,30614331403403796,24943869942683816,36552833552449296,21340397556850068,33817425248521280,29877887972353648,38891063476966576⟩,⟨11210370876979952,23624107756031852,21625391744572832,28954003783849424,19330118283623276,26970232024936628,25048377635844536,31408380967346776⟩,⟨11210369041408064,22339175261049328,21625389909000944,28195426316141892,18926065052294724,26179411398597220,25048375800272648,30750062997461496⟩,⟨9013100148240472,20923571874042100,20678568017048608,26774602521551124,17382724276516262,24814609237929464,24067789136832936,29303918546323048⟩,⟨9013099992395560,20923571718197188,18345474287442068,25604396236204408,16431630469730918,24372445745279168,22232446267847108,28087686041004528⟩,⟨6688226483643273,18707046978442796,18345472312803224,24253518652266744,15522007379809592,22572543980408148,21933446448561724,26786915423945380⟩,⟨6688225729020741,18707046223820264,16888315829535702,23560208938416220,14785858217173200,22250418475621836,20778374145277720,26035125797175320⟩,⟨1788368055613966,17631675547838288,15431151545649230,22703018368777656,11539278602418260,21276042403958160,18973288295819488,24886438112560192⟩,⟨1788367939079298,15846514023729050,15431151429114562,21883652976397532,11539278485883592,20178942140771112,18973288179284820,24220167594139248⟩,⟨1788367802512330,15846513887162082,15431151292547594,21883652839830564,11539278349316624,20178942004204144,18973288042717852,24220167457572280⟩,⟨1788366110038354,14105979822302896,15431149600073618,21084770003407272,11539276656842648,19109267668744088,18973286350243876,23570552123259184⟩,⟨1788361660652606,14105975372917148,13157347902348660,19921633857170796,10816982537323248,18738649304807144,17395248256925138,22611787938297452⟩,⟨1788361132816608,9062893868682986,8609752877834240,13916475995302546,7205533658818993,12922372151208748,12302266015882726,16656847119561718⟩,⟨3272600436,4824752971624354,3816177307687457,8640927006711375,4790485651970705,9666992956014272,8606659687057727,13483166991101292⟩]
private theorem credit : claim92 pk1_30_30_30_0 mn introIndices startCap (flat92 44803270057508896) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_30_30_0 lg 44803270057508896 ≤ 80442278468405308 := by decide +kernel
theorem cert : Cert pk1_30_30_30_0 vx1 80442278468405308 := approve _ lg mn tickets _ success 44803270057508896 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_30_30_0 80442278468405308 ≤ 84143488055847304 := by decide +kernel
end pk1_30_30_30_0_v
namespace pk1_30_30_4_0_v
private def lg : Ledger := ⟨vx1,vx16,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,11274271547,2695569068,235108990],
vx0,
![1584974233941,176527683869,15407961069,0],
vx0,
![0,0,635078244,0],
![0,0,0,1205702886],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,650739980027,361565815,1642535719],
![11721002441703,0,148775792661,0],
![0,2518788905,30962751827,0],
![30506618134902,597898190734,0,0],
![22856032845580,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732019995,111149146762,21550214751,395587231]
  | some i => match i.val with
    | 1 => ![339162324440,51041105712,8669967150,546763057]
    | 3 => ![735242699068,59551657832,13300284238,258440092]
    | 4 => ![598187407802,55423529064,11628541546,305052805]
    | 5 => vx19
    | 7 => vx19
    | 9 => ![1429963331874,107970179707,20577527657,529300720]
    | 10 => vx19
    | 12 => ![1475774613874,106963960769,18129302407,511166080]
    | 13 => ![1415604036874,104247132984,16578821682,534984794]
    | 15 => ![1580584564404,110644711205,20525432857,476441484]
    | 16 => ![2128523047140,118304173061,24311944466,348022850]
    | 17 => vx19
    | 18 => ![1491731330754,106915808373,18090835008,505879480]
    | 23 => ![1701400406874,108868682445,19433361321,441215106]
    | 24 => ![1537289548874,106249914901,17558891961,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478255,1463912),(143934065,1844425),(174978671,1492915),rt818,rt819,rt820,(145243508,1824693),(71725160,3841167),rt0,rt0,(142590291,1864673),rt1,rt0,rt2,(228615860,1116140),rt0,(181990250,1434806),rt0,rt0,(65088245,4244088),(45109551,6185491),rt1,rt890,rt434,rt334] [rt19,rt19,rt19,rt19,rt19,rt19,rt882,rt882,(151839492,1743126),(151839492,1743126),rt451,rt201,rt201,rt201,rt451,rt201,rt201,rt201,rt451,rt201,rt201,rt64,rt64,rt434,rt334],
quote90 11937 59550872906 8077908742 245572029 1020328 201519402 1272957 151909639 1742324 117701575 2287076 [rt3,(218616599,1172642),rt1,rt1,(185674373,1404274),(136911377,1950245),(203122472,1260194),(100307365,2709009),rt0,rt1,(166457905,1576084),rt2,rt1,rt2,rt1,rt0,rt0,rt0,rt3,(75983108,3617329),(52660267,5276736),rt1,(163786915,1606605),(133934587,1995100),(138179226,1931140)] [rt662,rt662,rt662,rt662,rt662,rt662,(71901709,3831523),(71901709,3831523),(177255325,1474047),(177255325,1474047),(142888609,1860178),rt452,rt452,rt452,(142888609,1860178),rt452,rt452,rt452,(142888609,1860178),rt452,rt452,(115929759,2321116),(116147407,2316935),(133934587,1995100),(138179226,1931140)],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt1,(191653009,1354725),rt0,rt3,rt749,rt750,rt0,(89987966,3034953),rt5,rt0,rt3,rt2,rt3,rt2,rt1,rt1,rt0,rt0,rt1,(72049596,3823445),(50047496,5559631),(262666043,949341),(162237005,1624315),(133526575,2001248),(137900091,1935346)] [rt18,rt18,rt18,rt18,rt18,rt18,rt883,rt883,(168460697,1553198),(168460697,1553198),(135491517,1971639),rt602,rt602,rt602,(135491517,1971639),rt602,rt602,rt602,(135491517,1971639),rt602,(62379211,4434925),(114861553,2343087),(115048307,2338631),(133526575,2001248),(137900091,1935346)],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt0,rt10,rt6,rt3,rt5,rt326,rt3,rt6,rt3,rt3,rt0,rt5,rt6,rt2,rt3,rt10,rt10,rt3,rt3,rt895,rt765,rt2,rt766,rt335,rt336] [rt9,rt9,rt9,rt9,rt9,rt9,rt172,rt172,rt0,rt3,rt767,rt89,rt89,rt89,rt5,rt89,rt89,rt89,rt3,rt89,rt314,rt896,rt768,rt335,rt336],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt3,rt1,rt1,rt0,rt0,rt326,rt0,rt646,rt0,rt1,(179936098,1451830),rt2,rt0,rt3,rt3,rt5,rt3,rt0,rt0,rt895,rt765,rt2,rt766,rt335,rt336] [rt9,rt9,rt9,rt9,rt9,rt9,rt172,rt172,rt0,(192542225,1347356),rt767,rt89,rt89,rt89,rt767,rt89,rt89,rt89,rt767,rt89,rt314,rt896,rt768,rt335,rt336],
quote90 11937 107969386192 5221080574 174385756 1497829 0 0 0 0 0 0 [rt2,rt0,rt0,rt3,rt1,(207853753,1233459),rt3,(143661039,1848539),rt1,rt1,(202660457,1263500),rt5,rt3,rt0,rt1,rt3,(258658752,963430),rt0,rt2,(92508509,2947599),(57475549,4825727),rt2,(166643369,1573965),(134686546,1983769),(138693667,1923388)] [rt663,rt663,rt663,rt663,rt663,rt663,(95470904,2849298),(95470904,2849298),rt3,rt0,(173965136,1501315),rt453,rt453,rt453,(173965136,1501315),rt453,rt453,rt453,rt3,rt453,rt453,(118173024,2278018),(118173024,2278018),(134686546,1983769),(138693667,1923388)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt6,rt3,rt1,rt3,rt3,rt6,rt3,rt646,rt0,rt5,(179936098,1451830),rt5,rt1,rt5,rt2,rt0,rt0,rt0,rt0,rt895,rt765,rt5,rt766,rt335,rt336] [rt9,rt9,rt9,rt9,rt9,rt9,rt172,rt172,(192542225,1347356),rt3,rt3,rt89,rt89,rt89,rt10,rt89,rt89,rt89,rt3,rt89,rt314,rt896,rt768,rt335,rt336],
quote90 11937 106963165746 5086211147 153638084 1722573 0 0 0 0 0 0 [rt1,rt3,rt1,rt3,rt3,rt0,rt1,(128548537,2078683),rt1,rt5,(190040739,1368087),rt3,rt1,rt3,rt0,rt3,rt3,rt1,rt5,(86747979,3148593),(58348877,4748634),rt2,(167161432,1568045),(134822926,1981714),(138786969,1921983)] [rt15,rt15,rt15,rt15,rt15,rt15,(92145381,2960184),(92145381,2960184),rt3,rt0,rt5,rt454,rt454,rt454,(163132281,1614085),rt454,rt454,rt454,rt3,rt454,rt454,(118540402,2270960),(118540402,2270960),(134822926,1981714),(138786969,1921983)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt1,rt5,rt6,rt10,rt5,rt5,rt15,(118977669,2262559),rt5,rt0,rt5,rt6,rt1,rt6,rt3,rt5,rt6,rt0,rt3,(83099789,3297476),rt765,rt0,rt766,rt335,rt336] [rt9,rt9,rt9,rt9,rt9,rt9,rt172,rt172,rt3,rt3,rt5,rt314,rt314,rt314,(156271747,1692479),rt314,rt314,rt314,rt3,rt314,rt314,(117862404,2283986),rt768,rt335,rt336],
quote90 11937 110643917102 4884916548 173944274 1501488 0 0 0 0 0 0 [rt10,rt6,rt10,rt5,rt3,rt1,rt1,rt10,rt0,rt1,(202391927,1265726),rt3,rt5,rt3,rt3,rt0,rt5,rt10,rt6,(92385933,2951847),(60346931,4590327),rt1,(168346689,1554501),(135134944,1977012),(139000431,1918766)] [rt73,rt73,rt73,rt73,rt73,rt73,rt885,rt885,rt3,rt3,rt3,rt455,rt455,rt455,rt0,rt455,rt455,rt455,rt0,rt455,rt455,(119380912,2254812),(119380912,2254812),(135134944,1977012),(139000431,1918766)],
quote90 11937 118303384487 1994033781 206033356 1243745 0 0 0 0 0 0 [rt2,rt5,rt1,rt0,rt1,rt0,rt0,(166712994,1573169),rt0,rt3,rt0,rt2,rt2,rt2,rt3,rt0,rt0,rt3,rt3,(101295372,2680350),(70792611,3892105),(282589982,879290),(174543127,1496525),(136766150,1952433),(140116395,1901950)] [rt99,rt99,rt99,rt99,rt99,rt99,rt886,rt886,rt1,rt1,(190489104,1364371),rt603,rt603,rt603,(190489104,1364371),rt603,rt603,rt603,(190489104,1364371),rt603,(88235927,3095674),(122803696,2189054),(123775037,2170392),(136766150,1952433),(140116395,1901950)],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt3,rt6,rt3,rt3,rt6,rt326,rt1,rt646,rt10,rt0,rt10,rt0,rt0,rt3,rt5,rt6,rt0,rt0,rt0,rt895,rt765,rt1,rt766,rt335,rt336] [rt9,rt9,rt9,rt9,rt9,rt9,rt172,rt172,rt5,rt10,rt3,rt89,rt89,rt89,rt767,rt89,rt89,rt89,rt3,rt89,rt314,rt896,rt768,rt335,rt336],
quote90 11937 106915012401 5624066469 153312090 1726299 0 0 0 0 0 0 [rt0,rt3,rt0,rt2,rt3,(182735645,1428629),rt2,(128311084,2083245),rt3,rt1,rt0,rt5,rt2,rt0,rt2,rt0,rt1,rt2,rt2,(86657467,3152287),(58653069,4724326),rt1,(167341880,1565983),(134870429,1980998),(138819467,1921493)] [rt664,rt664,rt664,rt664,rt664,rt664,(91975172,2966083),(91975172,2966083),(197427197,1306871),rt3,(162962071,1616030),rt456,rt456,rt456,(162962071,1616030),rt456,rt456,rt456,(162962071,1616030),rt456,rt456,(118668365,2268502),(118668365,2268502),(134870429,1980998),(138819467,1921493)],
quote90 11937 108867894480 3070938549 164689428 1596292 0 0 0 0 0 0 [rt2,rt3,rt2,rt0,rt2,rt0,rt1,(136598281,1954962),rt0,rt0,rt0,rt2,rt0,rt2,rt1,rt1,rt1,rt0,rt1,(89816352,3040901),(62650116,4415841),(274769800,906785),(169712952,1538889),(135494611,1971593),(139246492,1915058)] [rt74,rt74,rt74,rt74,rt74,rt74,rt887,rt887,rt1,rt1,(168902451,1548151),rt604,rt604,rt604,(168902451,1548151),rt604,rt604,rt604,(168902451,1548151),rt604,(78087119,3517462),(119686391,2248943),(120349780,2236198),(135494611,1971593),(139246492,1915058)],
quote90 11937 106249127050 2102341819 148804093 1777810 0 0 0 0 0 0 [rt2,rt1,rt1,(266043754,937465),(240532714,1048803),rt0,rt2,(125027481,2146330),rt3,rt2,rt0,rt1,rt3,rt1,rt0,rt1,rt0,rt2,rt5,(85405835,3203366),(59521573,4655620),rt2,(167857082,1560096),(135006055,1978954),(138912254,1920095)] [rt75,rt75,rt75,rt75,rt75,rt75,rt888,rt888,rt5,rt0,(160608338,1642926),rt605,rt605,rt605,(160608338,1642926),rt605,rt605,rt605,(160608338,1642926),rt605,(74187702,3706656),(118488647,2271955),(119033713,2261483),(135006055,1978954),(138912254,1920095)],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt8,rt0,rt3,rt1,rt1,rt3,rt3,(149665279,1767970),rt1,rt3,rt1,rt2,rt0,rt2,rt0,rt3,rt3,rt3,rt0,(94797184,2868840),(66183205,4172040),rt2,(171808800,1519186),(136046341,1963279),(139623949,1909371)] [rt76,rt76,rt76,rt76,rt76,rt76,rt889,rt889,rt0,(222773757,1149152),(178269060,1465646),rt606,rt606,rt606,(178269060,1465646),rt606,rt606,rt606,(178269060,1465646),rt606,(82490762,3322330),(121039013,2222957),(121836024,2207645),(136046341,1963279),(139623949,1909371)]]
private theorem success : checkAll pk1_30_30_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201114211866284,41672109922803616,37028105882607120,49256776907743056,31860777924269524,45581464062843776,43788460592907968,51266822045680816⟩,⟨23201113814233044,38273929611056800,32603468150336816,44212431760102304,28999995764503068,41477023456174288,37537486180006656,46550661684619568⟩,⟨22185806741729536,29528663587842452,29284989657223116,36613601696499712,26939496158444516,34629829937586920,32707975548494816,39067978879997064⟩,⟨15838079299831426,28768611629464184,29284987793442500,35855024200583456,25250216119273364,33833811068596828,32707973684714200,38409660881903056⟩,⟨13442101755126068,27123825656114052,28062539549224576,34301532574462948,23448438959522836,32168683082414736,31594611375587028,36935741332181528⟩,⟨12471049287487910,27123825177253056,25138451511543876,32865990711932172,22311354707434936,31595403350565028,29416862220107588,35628199829340472⟩,⟨11073675857285958,24396961354603348,25138449569724740,31427904120713424,21272173527213096,29446830054364176,29087751762245088,34238093838057336⟩,⟨11073675466985662,24396960964303052,23380352465369600,30549035884649368,20422298331085540,29026007272417144,27716599790299440,33381673008949904⟩,⟨6347789428438935,23364727410734128,21622253784940236,29492801614382816,16931149507852894,27841543799463656,25646329252860220,32055780266948032⟩,⟨6347788832808515,21447325352309880,21622253189309816,28605978728110980,16931148912222474,26612203001961600,25646328657229800,31333588007758428⟩,⟨6347788704393191,21447325223894556,21622253060894492,28605978599695656,16931148783807150,26612202873546276,25646328528814476,31333587879343104⟩,⟨5837621726570823,19577856720193096,21622250983417008,27741324788842792,16815293175740570,25413594099243952,25646326451336992,30629448929895412⟩,⟨5837619600849867,19577854594472140,18991477314888356,25209216864977584,16002130201932966,24981315130630340,23790558918093548,29509812257284220⟩,⟨5837619227580463,13952323227437096,11506783413526692,19179057948695216,11936325588230322,18363961847689652,17897085777417370,22565400270850372⟩,⟨9086104816,5576559184364104,5849131173136355,11425681271395642,7409208393330576,13046443895503592,13258330480362116,18895565982535132⟩]
private theorem credit : claim92 pk1_30_30_4_0 mn introIndices startCap (flat92 52462869909355904) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_30_4_0 lg 52462869909355904 ≤ 91849279478906946 := by decide +kernel
theorem cert : Cert pk1_30_30_4_0 vx1 91849279478906946 := approve _ lg mn tickets _ success 52462869909355904 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_30_4_0 91849279478906946 ≤ 95751376654172722 := by decide +kernel
end pk1_30_30_4_0_v
namespace pk1_30_30_8_0_v
private def lg : Ledger := ⟨vx1,vx16,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![271270049761,27482882366,3126718485,190130732],
vx0,
![691062999520,1323463427,7865021941,0],
![0,13319328291,6902674910,0],
vx0,
![0,101956004431,0,1329170246],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,216906167233,5333411803,135000519],
![11206419688512,452675110294,173998778786,1698823247],
vx0,
![31297819838112,625295959041,0,0],
![22909134300221,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732044435,111149056316,21550214576,395586230]
  | some i => match i.val with
    | 1 => ![339162358799,51041108254,8669967033,546763207]
    | 3 => ![738601132802,59411246451,13243075953,259539130]
    | 4 => ![598187407802,55423529064,11628541570,308508556]
    | 5 => vx20
    | 7 => vx20
    | 9 => ![1443199389865,104409875016,19104550577,526722392]
    | 10 => vx20
    | 12 => ![1461010029055,104514912312,19378493252,521390437]
    | 13 => ![1415604036874,104247132984,16578821732,534985592]
    | 15 => ![1580584564405,105812324688,20525432696,485586367]
    | 16 => ![2128523030080,116790530960,24311944453,348022850]
    | 17 => vx20
    | 18 => ![1481931835495,104673091672,18692726852,515125742]
    | 23 => ![1701400406874,107627852792,19433360960,449409827]
    | 24 => ![1537289548874,105312358520,17558891452,498549262]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478255,1463912),(143934065,1844425),rt0,rt818,rt819,rt820,rt3,(74386576,3695793),rt2,rt1,rt754,rt3,rt0,rt0,rt1,rt1,rt3,rt3,rt1,rt755,rt756,rt1,(146447337,1806554),(131725357,2028389),rt173] [rt19,rt19,rt19,rt19,rt19,rt19,rt824,rt824,rt848,rt848,rt182,rt56,rt56,rt56,rt182,rt56,rt56,rt56,rt182,rt56,rt56,(103851265,2606213),(103851265,2606213),(131725357,2028389),rt173],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt1,rt1,rt5,rt1,(184890698,1410768),(136333515,1958952),(207796737,1233781),(102615643,2642054),rt1,rt0,rt3,rt3,rt0,rt1,rt3,rt2,rt0,rt0,rt0,rt849,rt850,(244415466,1026863),(150964444,1753125),(132914481,2010471),rt665] [rt306,rt306,rt306,rt306,rt306,rt306,rt825,rt825,rt851,rt851,rt198,rt86,rt86,rt86,rt198,rt86,rt86,rt86,rt198,rt86,rt852,(107054514,2529349),(107054514,2529349),(132914481,2010471),rt665],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [(237649746,1065093),rt3,rt5,rt5,rt749,rt750,(187615058,1388190),(92649382,2942716),rt1,rt0,(153489164,1724275),rt0,rt3,rt0,rt1,rt2,(195900654,1319523),rt3,rt0,(70063260,3931944),(38177716,7332633),(241844630,1041390),(149376554,1771269),(132496471,2016770),(137303511,1944336)] [rt18,rt18,rt18,rt18,rt18,rt18,rt828,rt828,(128506823,2079485),(128506823,2079485),(101451384,2675825),rt607,rt607,rt607,(101451384,2675825),rt607,rt607,rt607,(101451384,2675825),rt607,(62606300,4418927),(105928482,2556214),(105928482,2556214),(132496471,2016770),(137303511,1944336)],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt3,rt15,rt3,rt5,rt5,rt3,rt0,rt416,rt6,rt3,(175584587,1487893),rt3,rt5,rt1,rt6,rt5,rt5,rt6,rt5,rt897,rt769,(248715744,1002564),rt898,rt337,rt338] [rt9,rt9,rt9,rt9,rt9,rt9,rt197,rt197,rt666,rt666,rt283,rt90,rt90,rt90,rt283,rt90,rt90,rt90,rt283,rt90,rt770,rt339,rt339,rt337,rt338],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt1,rt0,rt1,rt1,rt0,rt326,rt0,rt416,rt6,rt3,rt0,rt2,rt0,rt2,rt3,rt1,rt0,rt3,rt2,rt897,rt769,(248715744,1002564),rt898,rt337,rt338] [rt9,rt9,rt9,rt9,rt9,rt9,rt197,rt197,rt666,rt666,rt283,rt90,rt90,rt90,rt283,rt90,rt90,rt90,rt283,rt90,rt770,rt339,rt339,rt337,rt338],
quote90 11937 104409087165 5350913620 161902900 1628133 0 0 0 0 0 0 [rt1,rt0,rt3,rt3,rt3,(192975196,1343768),rt3,(137230004,1945443),rt0,rt1,rt3,rt2,rt3,rt2,rt1,rt3,(243414211,1032521),rt3,rt2,(87056344,3136555),(45858095,6079891),(249220988,999709),(153932599,1719208),(133695846,1998697),(138124044,1931972)] [rt312,rt312,rt312,rt312,rt312,rt312,(86852548,3144326),(86852548,3144326),(154359105,1714334),(154359105,1714334),(121860805,2207168),rt457,rt457,rt457,(121860805,2207168),rt457,rt457,rt457,(121860805,2207168),rt457,rt457,(109159344,2479131),(109159344,2479131),(133695846,1998697),(138124044,1931972)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt10,rt3,rt1,(244984822,1023646),rt3,rt3,rt3,rt416,rt0,rt6,rt0,rt3,rt3,rt1,rt3,rt3,rt0,rt1,rt0,rt897,rt769,rt0,rt3,rt337,rt338] [rt9,rt9,rt9,rt9,rt9,rt9,rt197,rt197,rt666,rt666,rt283,rt90,rt90,rt90,rt283,rt90,rt90,rt90,rt6,rt90,rt770,rt339,rt339,rt337,rt338],
quote90 11937 104514122775 5179284137 164224448 1601605 0 0 0 0 0 0 [rt0,rt0,rt3,rt0,rt1,rt3,rt1,(138921008,1919963),rt1,rt3,(192128357,1350786),rt1,rt2,rt3,rt3,rt1,rt5,rt1,rt0,(87700915,3114216),(46197632,6035764),(249547085,997866),(154134015,1716907),(133748868,1997898),(138160318,1931425)] [rt313,rt313,rt313,rt313,rt313,rt313,(87754813,3112348),(87754813,3112348),(155501990,1701275),rt5,(122763071,2189834),rt458,rt458,rt458,(122763071,2189834),rt458,rt458,rt458,(122763071,2189834),rt458,rt458,(109302175,2475724),(109302175,2475724),(133748868,1997898),(138160318,1931425)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt3,rt5,rt10,rt3,rt10,rt3,rt5,(121639085,2211428),rt5,rt3,rt3,rt10,rt0,rt10,rt1,rt10,rt3,rt1,rt3,(81113452,3378538),rt769,rt1,rt898,rt337,rt338] [rt9,rt9,rt9,rt9,rt9,rt9,rt831,rt831,rt10,rt6,rt283,rt608,rt608,rt608,rt283,rt608,rt608,rt608,rt283,rt608,rt770,rt339,rt339,rt337,rt338],
quote90 11937 105811531901 5071139328 173944274 1501488 0 0 0 0 0 0 [rt10,rt5,rt5,rt6,rt5,rt0,rt0,rt5,rt0,rt0,(198040416,1301789),rt0,rt152,rt5,rt6,rt1,rt5,rt6,rt10,(90399596,3020687),(48477151,5746170),rt2,(155486238,1701455),(134104840,1992534),(138403851,1927755)] [rt73,rt73,rt73,rt73,rt73,rt73,rt833,rt833,(163174887,1613598),rt3,(128820539,2073457),rt609,rt609,rt609,(128820539,2073457),rt609,rt609,rt609,(128820539,2073457),rt609,(79495981,3450590),(110261087,2452846),(110261087,2452846),(134104840,1992534),(138403851,1927755)],
quote90 11937 116789733939 2084315976 206033356 1243745 0 0 0 0 0 0 [rt2,rt3,rt2,rt3,rt1,rt0,rt1,(169374410,1542758),rt2,rt0,rt1,rt3,rt0,rt3,rt1,rt2,rt1,rt1,rt0,(99309035,2737967),(58922831,4702985),rt1,(161682676,1630650),(135736046,1967955),(139519815,1910940)] [rt99,rt99,rt99,rt99,rt99,rt99,rt836,rt836,(198335219,1299346),(198335219,1299346),(156578321,1688976),rt610,rt610,rt610,rt5,rt610,rt610,rt610,(156578321,1688976),rt610,(96625486,2815807),(114655212,2348010),(114655212,2348010),(135736046,1967955),(139519815,1910940)],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt3,rt6,rt3,rt3,rt6,rt3,rt0,rt416,rt10,rt0,rt5,rt0,rt3,rt0,rt0,rt10,rt1,rt1,rt1,rt897,rt769,rt0,rt898,rt337,rt338] [rt9,rt9,rt9,rt9,rt9,rt9,rt197,rt197,rt3,rt10,rt283,rt90,rt90,rt90,rt283,rt90,rt90,rt90,rt283,rt90,rt770,rt339,rt339,rt337,rt338],
quote90 11937 104672298096 5698524210 158412867 1668013 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt1,rt3,rt1,(134687881,1983749),rt0,rt2,rt0,rt2,rt3,rt2,rt2,rt0,rt0,rt1,rt3,(86087347,3175554),(46596477,5983928),(249930142,995702),(154370612,1714203),(133811152,1996960),(138202929,1930783)] [rt667,rt667,rt667,rt667,rt667,rt667,(88814683,3075616),(88814683,3075616),(156844510,1685934),(156844510,1685934),(123822941,2169472),rt611,rt611,rt611,(123822941,2169472),rt611,rt611,rt611,(123822941,2169472),rt611,(76411931,3596975),(109469955,2471721),(109469955,2471721),(133811152,1996960),(138202929,1930783)],
quote90 11937 107627056160 3139329724 164689428 1596292 0 0 0 0 0 0 [rt2,rt3,rt1,rt1,(266210380,936879),rt0,rt0,(139259697,1914859),rt2,rt5,rt3,rt0,rt3,rt3,rt1,rt2,rt0,rt0,rt2,(87830015,3109742),(50780336,5479474),rt2,(156852501,1685843),(134464507,1987115),(138649912,1924048)] [rt74,rt74,rt74,rt74,rt74,rt74,rt839,rt839,(170927447,1526490),(170927447,1526490),(134940898,1979936),rt612,rt612,rt612,(134940898,1979936),rt612,rt612,rt612,(134940898,1979936),rt612,(83272893,3290411),(111229955,2429730),(111229955,2429730),(134464507,1987115),(138649912,1924048)],
quote90 11937 105311564238 2163425147 148804093 1777810 0 0 0 0 0 0 [rt1,rt2,rt2,(266043754,937465),(240532714,1048803),rt3,rt2,(127688897,2095199),rt1,rt0,rt5,rt1,rt0,rt1,rt1,rt2,rt3,rt3,rt1,(83419499,3284428),(47651792,5846775),rt2,(154996631,1707050),(133975951,1994476),(138315674,1929084)] [rt75,rt75,rt75,rt75,rt75,rt75,rt842,rt842,(160396719,1645344),(160396719,1645344),(126627278,2115595),rt613,rt613,rt613,(126627278,2115595),rt613,rt613,rt613,(126627278,2115595),rt613,(78142505,3514833),(109913888,2461129),(109913888,2461129),(133975951,1994476),(138315674,1929084)],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt8,rt0,rt3,rt0,rt0,rt0,rt3,(152326695,1737558),rt2,rt1,rt1,rt0,rt0,rt1,rt0,rt2,rt0,rt0,rt0,(92810847,2937120),(54313425,5114819),(257341622,968061),(158948350,1661894),(135016237,1978801),(139027369,1918360)] [rt76,rt76,rt76,rt76,rt76,rt76,rt845,rt845,(182819883,1427930),(182819883,1427930),(144329536,1838465),rt614,rt614,rt614,rt5,rt614,rt614,rt614,(144329536,1838465),rt614,(89066682,3066882),(112716199,2394271),(112716199,2394271),(135016237,1978801),(139027369,1918360)]]
private theorem success : checkAll pk1_30_30_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201123264824200,41672118975761528,37028114935565040,49256785960700968,31860786977227440,45581473115801696,43788469645865880,51266831098638736⟩,⟨23201123033494832,38273938830318592,32603477369598604,44212440979364088,29000004983764856,41477032675436072,37537495399268440,46550670903881360⟩,⟨15838090380739758,30261580454889800,29284998874350828,36613610913627424,26939505375572224,34629839154714632,32707984765622528,39067988097124776⟩,⟨15838085598196766,28768617927829520,29284994091807836,35855030498948792,25250222417638700,33833817366962164,32707979983079536,38409667180268392⟩,⟨13442104978868850,27123828879856840,28062542772967364,34301535798205736,23448442183265624,32168686306157524,31594614599329816,36935744555924320⟩,⟨12471052478657350,27123828368421720,25138454702712540,32865993903100836,22311357898603600,31595406541733692,29416865411276252,35628203020509128⟩,⟨11073675897082594,24396961394400000,25138449609521384,31427904160510068,21272173567009740,29446830094160832,29087751802041732,34238093877853976⟩,⟨11073675662339454,24396961159656860,23380352660723396,30549036080003168,20422298526439332,29026007467770956,27716599985653248,33381673204303692⟩,⟨6347787646079027,23364725628374236,21622252002580336,29492799832022916,16931147725492982,27841542017103768,25646327470500320,32055778484588128⟩,⟨6347787050454027,21447323569955408,21622251406955336,28605976945756500,16931147129867982,26612201219607128,25646326874875320,31333586225403944⟩,⟨6347786935367579,21447323454868960,21622251291868888,28605976830670052,16931147014781534,26612201104520680,25646326759788872,31333586110317496⟩,⟨5837616925978766,19577851919601048,21622246182824956,27741319988250740,16815288375148512,25413589298651904,25646321650744940,30629444129303352⟩,⟨5837612669189954,19577847662812236,18991470383228444,25209209933317636,16002123270273050,24981308198970436,23790551986433640,29509805325624308⟩,⟨5837612339132258,13952316338988896,11506776525078614,19179051060247004,11936318699782116,18363954959241452,17897078888969164,22565393382402168⟩,⟨2212016520,5576552310275808,5849124299048059,11425674397307346,7409201519242280,13046437021415296,13258323606273820,18895559108446836⟩]
private theorem credit : claim92 pk1_30_30_8_0 mn introIndices startCap (flat92 52462880860779704) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_30_8_0 lg 52462880860779704 ≤ 90437098427550179 := by decide +kernel
theorem cert : Cert pk1_30_30_8_0 vx1 90437098427550179 := approve _ lg mn tickets _ success 52462880860779704 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_30_30_8_0 90437098427550179 ≤ 94339195602815955 := by decide +kernel
end pk1_30_30_8_0_v
namespace pk2_0_0_0_0_v
private def lg : Ledger := ⟨vx1,![1297430615240,155453906910,3219931837,646892395],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![5639240378631,96349611969,40969150237,0],
vx0,
![0,0,2352622152,0],
![0,101266587086,0,501882359],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,866121449788,446130961,1784694863],
![24187837284327,0,163189731705,0],
![0,0,5870058135,0],
![16769411498910,375221266239,0,0],
![22142733992091,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![4030791162042,168026067009,29283777821,465743754]
  | some i => match i.val with
    | 1 => ![339162327809,51041095206,8669967153,546762889]
    | 3 => ![807376612809,56765299641,12071549587,286428045]
    | 4 => ![1471964133801,52578385776,19235937787,354778694]
    | 5 => vx38
    | 7 => ![2981228574282,165167135966,21658692654,641556946]
    | 9 => ![3258447443041,168409891444,23748346752,584079722]
    | 10 => vx38
    | 12 => ![3275778462042,168612621843,23878986240,581075730]
    | 13 => vx38
    | 15 => ![3524760537042,171525027029,27609123454,537919674]
    | 16 => ![4615963752041,185799785124,33535062805,430345019]
    | 17 => ![2981228574282,165167135966,21658692654,641556946]
    | 18 => ![3350315199139,169484489502,24440838559,568156214]
    | 23 => ![4030791162042,177148829586,29283777821,465743754]
    | 24 => ![4021734930041,177014939330,29217983497,466734420]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,(191772509,1353735),rt1,(180149929,1450058),rt3,(120099926,2240999),rt3,(73394385,3749989),rt0,rt2,rt0,rt8,rt0,rt8,rt1,rt0,rt0,rt1,rt0,(129909768,2055747),(138703547,1923240),rt8,rt315,rt96,rt91] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt615,rt0,rt615,rt202,rt202,rt202,rt615,rt202,rt202,rt202,rt615,rt202,rt202,(139838535,1906137),(139838535,1906137),rt96,rt91],
quote90 11937 56764515659 8132172223 236696988 1070477 182902212 1427248 154763391 1709715 106827818 2534757 [rt5,rt0,rt1,rt1,rt3,(154459346,1713189),rt0,(94391808,2882329),rt3,rt0,rt2,rt3,rt0,rt0,rt1,rt8,rt0,rt0,rt0,(137913492,1935144),(147629395,1791234),rt8,(248766723,1002276),(144983168,1828616),(144285193,1839134)] [rt203,rt203,rt203,rt203,rt203,rt203,rt203,rt203,rt899,rt1,rt1,rt204,rt204,rt204,rt1,rt204,rt204,rt204,rt899,rt204,rt204,(141919487,1874781),(141919487,1874781),(144983168,1828616),(144285193,1839134)],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt2,rt2,rt1,rt2,rt0,(226826904,1126249),rt1,(138616427,1924552),rt5,rt3,rt1,rt5,rt1,rt1,rt0,rt0,rt0,rt8,rt1,(154770876,1709629),(160298821,1646463),rt8,(256579578,970741),(146961637,1798864),(145638732,1818738)] [rt205,rt205,rt205,rt205,rt205,rt205,rt205,rt205,rt1,rt1,rt2,rt206,rt206,rt206,rt2,rt206,rt206,rt206,rt1,rt206,rt206,(144873209,1830273),(144873209,1830273),(146961637,1798864),(145638732,1818738)],
quote90 11937 165166312335 3297673611 183548171 1421895 0 0 0 0 0 0 [rt5,rt1,rt0,rt3,rt1,rt0,rt0,rt340,rt6,rt1,rt3,rt3,rt15,rt0,rt6,rt6,rt10,rt6,rt3,rt341,rt400,rt0,rt2,rt342,rt343] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt3,rt1,rt0,rt26,rt26,rt26,rt1,rt26,rt26,rt26,rt1,rt26,rt26,rt344,rt344,rt342,rt343],
quote90 11937 165166312335 3653975928 183548171 1421895 0 0 0 0 0 0 [rt3,rt2,rt1,rt1,rt2,rt900,rt2,rt340,rt1,rt1,rt1,rt1,rt3,rt8,rt3,rt0,rt2,rt3,rt5,rt341,rt400,(361163147,657492),(255710247,973797),rt342,rt343] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt401,rt401,rt2,rt26,rt26,rt26,rt401,rt26,rt26,rt26,rt401,rt26,rt26,rt344,rt344,rt342,rt343],
quote90 11937 168409064138 3017033273 201257103 1275131 0 0 0 0 0 0 [rt3,rt0,rt3,rt8,rt0,(239882226,1052479),rt1,(146594679,1804334),rt0,rt2,rt2,rt2,rt0,rt1,rt1,rt1,rt1,rt0,rt2,(157811998,1674879),(169621926,1539929),rt1,(257989041,965785),(148417541,1782228),(146634766,1803730)] [rt207,rt207,rt207,rt207,rt207,rt207,rt207,rt207,rt402,rt402,rt402,rt208,rt208,rt208,rt402,rt208,rt208,rt208,rt402,rt208,rt208,(147046777,1797891),(147046777,1797891),(148417541,1782228),(146634766,1803730)],
quote90 11937 165166312335 3802813274 183548171 1421895 0 0 0 0 0 0 [rt6,rt0,rt15,rt0,rt3,rt900,rt0,rt340,rt0,rt5,rt5,rt6,rt3,rt1,rt5,rt1,rt1,rt3,rt1,rt341,rt400,rt3,rt2,rt342,rt343] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt2,rt1,rt1,rt26,rt26,rt26,rt0,rt26,rt26,rt26,rt2,rt26,rt26,rt344,rt344,rt342,rt343],
quote90 11937 168611792017 2743327824 202364216 1265956 0 0 0 0 0 0 [rt0,rt2,rt1,rt1,rt3,rt1,rt2,(147401095,1793842),rt1,rt1,rt1,rt0,rt2,rt0,rt2,rt0,rt3,rt1,rt1,(158119385,1671367),(169952316,1536154),rt2,(258131505,965284),(148469135,1781638),(146670063,1803198)] [rt209,rt209,rt209,rt209,rt209,rt209,rt209,rt209,rt459,rt2,rt459,rt210,rt210,rt210,rt459,rt210,rt210,rt210,rt459,rt210,rt210,(147123804,1797011),(147123804,1797011),(148469135,1781638),(146670063,1803198)],
quote90 11937 165166312335 3943184222 183548171 1421895 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt5,rt3,rt3,rt340,rt6,rt3,rt0,rt5,rt0,rt10,rt1,rt10,rt0,rt5,rt5,rt341,rt3,rt3,rt1,rt342,rt343] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt3,rt0,rt3,rt26,rt26,rt26,rt1,rt26,rt26,rt26,rt0,rt26,rt26,rt344,rt344,rt342,rt343],
quote90 11937 171524245013 2538807236 233975552 1085855 0 0 0 0 0 0 [rt5,rt0,rt15,rt1,rt3,rt5,rt1,rt3,rt0,rt3,rt1,rt2,rt152,rt2,rt5,rt1,rt10,rt10,rt15,(166896179,1571076),(174698810,1495234),rt2,rt2,(149210352,1773168),(147177155,1796401)] [rt460,rt460,rt460,rt460,rt460,rt460,rt460,rt460,rt3,rt0,rt2,rt461,rt461,rt461,rt1,rt461,rt461,rt461,rt0,rt461,rt461,(148230391,1784366),(148230391,1784366),(149210352,1773168),(147177155,1796401)],
quote90 0 185798971731 0 284195376 873645 0 0 0 0 0 0 [rt1,rt1,rt3,rt2,rt2,rt2,rt1,(207006508,1238247),rt0,rt1,rt1,rt1,rt2,rt3,rt0,rt3,rt0,rt1,rt0,(180839565,1444343),(195501065,1322834),rt8,(268661577,928261),(152458850,1736048),(149399565,1771006)] [rt462,rt462,rt462,rt462,rt462,rt462,rt462,rt462,rt1,rt2,rt2,rt616,rt616,rt616,rt0,rt616,rt616,rt616,rt8,rt616,(157119716,1682790),(153080182,1728948),(153080182,1728948),(152458850,1736048),(149399565,1771006)],
quote90 11937 165166312335 3730628123 183548171 1421895 0 0 0 0 0 0 [rt3,rt1,rt1,rt0,rt0,rt900,rt1,rt340,rt5,rt3,rt3,rt0,rt0,rt3,rt0,rt6,rt3,rt3,rt0,rt341,rt400,rt0,(255710247,973797),rt342,rt343] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt2,rt2,rt1,rt26,rt26,rt26,rt2,rt26,rt26,rt26,rt2,rt26,rt26,rt344,rt344,rt342,rt343],
quote90 11937 169483681765 3546797087 207125677 1237573 0 0 0 0 0 0 [rt3,rt2,rt6,rt2,rt2,(246877092,1012953),rt2,(150869320,1754212),rt2,rt8,rt2,rt1,rt0,rt8,rt2,rt2,rt2,rt0,rt3,(159441390,1656260),(171373256,1522795),(365558322,649213),(258744212,963130),(148691030,1779102),(146821869,1800910)] [rt211,rt211,rt211,rt211,rt211,rt211,rt211,rt211,rt2,rt617,rt2,rt212,rt212,rt212,rt617,rt212,rt212,rt212,rt617,rt212,rt212,(147455078,1793225),(147455078,1793225),(148691030,1779102),(146821869,1800910)],
quote90 0 177148012368 0 248167535 1005662 0 0 0 0 0 0 [rt1,rt2,rt2,rt1,rt2,rt2,rt2,rt901,rt5,rt0,rt0,rt3,rt0,rt1,rt0,rt1,rt3,rt1,rt1,rt902,rt903,(373209095,634803),(264025498,944561),rt904,rt905] [rt70,rt70,rt70,rt70,rt70,rt70,rt70,rt70,rt1,rt2,rt2,rt284,rt284,rt284,rt2,rt284,rt284,rt284,rt906,rt284,rt907,rt908,rt908,rt904,rt905],
quote90 0 177014127812 0 247609959 1008812 0 0 0 0 0 0 [rt1,rt1,rt1,rt2,rt1,rt2,rt8,(180357871,1448335),rt3,rt0,rt1,rt1,rt0,rt3,rt3,rt1,rt2,rt3,rt1,(170681732,1528526),(184172928,1416717),rt8,(263953748,944813),(150689838,1756262),(148189323,1784835)] [rt213,rt213,rt213,rt213,rt213,rt213,rt213,rt213,rt403,rt403,rt403,rt285,rt285,rt285,rt403,rt285,rt285,rt285,rt403,rt285,(148015552,1786821),(150439165,1759127),(150439165,1759127),(150689838,1756262),(148189323,1784835)],
quote90 11937 168025147989 3301506898 248167535 1005662 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,rt1,rt1,rt2,rt901,rt0,rt3,rt2,rt1,rt2,rt3,rt0,rt3,rt0,rt1,rt1,rt902,rt903,rt8,(264025498,944561),rt904,rt905] [rt70,rt70,rt70,rt70,rt70,rt70,rt70,rt70,rt2,rt0,rt2,rt286,rt286,rt286,rt906,rt286,rt286,rt286,rt906,rt286,rt907,rt908,rt908,rt904,rt905]]
private theorem success : checkAll pk2_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨52655687577829720,71126683288767056,66482679248570560,78711350273706480,61315351290232952,75036037428807216,73243033958871408,80721395411644256⟩,⟨52655687397958408,67728503194782168,62058041734062184,73667005343827664,58454569348228432,70931597039899648,66992059763732008,76005235268344944⟩,⟨28712735912891800,50704488879499064,58739563418868568,66068175458145168,46262148483771272,60994774066045664,62162549310140264,68522552641642520⟩,⟨28712731844885480,48428145469335152,57883989305837432,65309595758003200,46262144415764952,59469814016716200,62162545242133944,67864232439322816⟩,⟨24952020294060476,45732550310276992,55232052430285488,62688248703753536,42741978381509624,56578603614002256,60157356261619744,65921610570683896⟩,⟨24952020182883532,44800829320288832,49176045891863552,59297108913881280,40720392124031640,55346097445583824,55822208451402912,63512565868819560⟩,⟨21591421151099152,41106988368247976,49176041617860000,57413588427260088,39507436162247472,51738324416397080,55310960903588640,61722334271518856⟩,⟨21591420776614920,41106987993763744,45727963685030656,55375263045399336,38014434536834208,50852379371233752,52701556915486248,60049410196832312⟩,⟨14668860413578264,37705596206155000,42279881314670464,53093251641184880,32070626700714140,48475192770577144,49090026227483136,57563037180531560⟩,⟨14668860040137536,35109907292705624,42279880941229736,51874843343629856,32070626327273412,46626790586447632,49090025854042408,56608331347592424⟩,⟨14668859788900304,35109907041468392,42279880689992504,51874843092392624,32070626076036180,46626790335210400,49090025602805176,56608331096355192⟩,⟨12659003548547238,32579106283214636,42279876258247176,50686890934635856,31816646533570624,44824594138043504,49090021171059848,55677488841598912⟩,⟨12659003344835782,32579106079503180,37343063936252400,42785085602735296,30397561664301884,43917520759900280,45554231767901584,53409432392361000⟩,⟨12330966680,20745698856034572,27469439382924952,34103571329600112,23302138019754644,32798669533703328,34682713798990520,40922757782236992⟩,⟨12169495184,7569242919540760,12107882024612238,19677112774657812,14368769448003344,22020463315438228,26476639303120396,34128333170555280⟩]
private theorem credit : claim92 pk2_0_0_0_0 mn introIndices startCap (flat92 81917440068836864) qs92 = true := by decide +kernel
private theorem amount : price pk2_0_0_0_0 lg 81917440068836864 ≤ 154695972883177834 := by decide +kernel
theorem cert : Cert pk2_0_0_0_0 vx1 154695972883177834 := approve _ lg mn tickets _ success 81917440068836864 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_0_0_0_0 154695972883177834 ≤ 158920468622731049 := by decide +kernel
end pk2_0_0_0_0_v
namespace pk2_12_0_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2308611988614,166307651584,22805728453,0],
vx0,
vx0,
![0,0,0,848515396],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1118992727534,398147156,0],
![29666474347866,0,189623825042,1335645373],
![37156712891035,0,0,0],
vx0,
![0,153658535962,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx21
  | some i => match i.val with
    | 1 => ![339162335895,51041092743,8669967154,546762889]
    | 3 => vx39
    | 4 => ![1436494784802,54320831969,19386699034,319950399]
    | 5 => vx22
    | 7 => vx22
    | 9 => ![2190975338520,143888139348,24816464444,664992694]
    | 10 => vx22
    | 12 => ![2190191190738,143888715084,21130388644,665252368]
    | 13 => vx22
    | 15 => ![2342662260485,144360622560,25263680409,620333964]
    | 16 => ![3153358492710,154334224888,30138694813,482850492]
    | 17 => ![2044025258485,144073301640,19536084202,714398643]
    | 18 => ![2221590989485,143865484734,21437043929,654851622]
    | 23 => vx21
    | 24 => ![2701267284624,147375235750,25817769035,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt771,rt1,(180149816,1450059),rt668,rt463,rt618,rt464,rt1,rt2,rt3,rt1,rt0,rt1,rt1,rt0,rt3,rt0,rt1,(81636706,3357184),(67725881,4075958),rt1,rt315,rt96,rt91] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt256,rt256,rt256,rt100,rt100,rt100,rt256,rt100,rt100,rt100,rt256,rt100,rt100,rt101,rt101,rt96,rt91],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt3,rt1,rt3,rt1,rt5,rt465,rt772,rt466,rt0,rt5,rt0,rt1,rt0,rt0,rt0,rt1,rt1,rt5,rt0,(91258367,2990925),(75882178,3622120),rt2,rt1,rt345,rt346] [rt35,rt35,rt35,rt35,rt35,rt35,rt35,rt35,rt257,rt257,rt257,rt158,rt158,rt158,rt257,rt158,rt158,rt158,rt257,rt158,(79012179,3473554),rt347,rt347,rt345,rt346],
quote90 11937 54320046280 8055033943 217718796 1177716 217718796 1177716 172826437 1510752 96087418 2831415 [rt8,rt1,rt2,rt2,rt2,(228349662,1117645),rt1,(139547002,1910530),rt5,rt0,(234084247,1085241),rt1,rt0,rt1,rt3,rt3,rt5,rt5,rt3,(106852544,2534167),(88644981,3081497),rt1,rt2,rt669,rt670] [rt102,rt102,rt102,rt102,rt102,rt102,rt102,rt102,rt258,rt258,rt258,rt103,rt103,rt103,rt258,rt103,rt103,rt103,rt258,rt103,rt103,rt671,rt671,rt669,rt670],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt15,rt0,rt0,rt0,rt3,rt0,rt0,rt39,rt5,rt0,rt1,rt1,rt6,rt3,rt6,rt6,rt15,rt6,rt6,rt259,rt260,rt0,rt0,rt42,rt40] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt104,rt3,rt16,rt16,rt16,rt104,rt16,rt16,rt16,rt3,rt16,rt261,rt41,rt41,rt42,rt40],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt3,(315098077,764993),rt3,rt2,rt1,rt65,rt1,rt39,rt3,rt0,rt3,rt2,rt3,rt1,rt3,rt3,rt5,rt1,rt0,rt259,rt260,rt1,rt1,rt42,rt40] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt104,rt104,rt104,rt16,rt16,rt16,rt104,rt16,rt16,rt16,rt104,rt16,rt261,rt41,rt41,rt42,rt40],
quote90 11937 143887344375 3911264217 210308945 1219586 0 0 0 0 0 0 [rt0,rt1,rt1,rt2,rt1,rt2,rt1,(153187996,1727717),rt3,rt2,rt0,rt2,rt1,rt1,rt1,rt0,rt1,rt1,rt2,(112052171,2410114),(85778313,3188165),rt1,rt2,(151849091,1743016),(145260232,1824441)] [rt467,rt467,rt467,rt467,rt467,rt467,rt467,rt467,rt773,rt773,rt773,rt468,rt468,rt468,rt773,rt468,rt468,rt468,rt773,rt468,rt468,(151849162,1743015),(151849162,1743015),(151849091,1743016),(145260232,1824441)],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt5,rt0,rt5,rt0,rt3,rt65,rt0,rt39,rt0,rt0,rt3,rt5,rt0,rt3,rt1,rt1,rt1,rt0,rt0,rt259,rt260,rt0,rt1,rt42,rt40] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt0,rt0,rt16,rt16,rt16,rt0,rt16,rt16,rt16,rt3,rt16,rt261,rt41,rt41,rt42,rt40],
quote90 11937 143887924706 3682929238 179071017 1458999 0 0 0 0 0 0 [rt0,rt8,rt1,rt1,rt0,(213438205,1201904),rt1,(130434444,2047841),rt0,rt5,(226474792,1128239),rt0,rt2,rt0,rt3,rt0,rt0,rt1,rt0,(103379052,2619910),(85763366,3188775),rt2,rt1,rt672,rt673] [rt105,rt105,rt105,rt105,rt105,rt105,rt105,rt105,rt287,rt287,rt287,rt106,rt106,rt106,rt287,rt106,rt106,rt106,rt0,rt106,rt106,rt674,rt674,rt672,rt673],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt0,rt5,rt3,rt1,rt0,rt0,rt5,rt39,rt3,rt0,rt6,rt6,rt0,rt6,rt1,rt10,rt3,rt3,rt3,rt259,rt260,rt0,rt0,rt42,rt40] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt6,rt15,rt6,rt16,rt16,rt16,rt3,rt16,rt16,rt16,rt6,rt16,rt261,rt41,rt41,rt42,rt40],
quote90 11937 144359526300 3585637990 214098910 1198170 0 0 0 0 0 0 [rt6,rt3,rt6,rt0,rt5,rt0,rt1,rt774,rt0,rt1,rt5,rt0,rt152,rt3,rt10,rt0,rt10,rt3,rt6,(113104444,2385008),(88670009,3080630),rt1,rt1,rt348,rt349] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt0,rt775,rt775,rt107,rt107,rt107,rt0,rt107,rt107,rt107,rt775,rt107,rt107,rt675,rt675,rt348,rt349],
quote90 2643 154333424249 13654496 202924386 1261313 0 0 0 0 0 0 [rt2,rt8,rt1,rt2,rt1,rt2,rt2,rt350,rt1,rt0,rt1,rt0,rt3,rt3,rt1,rt1,rt3,rt3,rt1,(124575067,2155022),(104124798,2599246),rt8,rt1,rt351,rt352] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt469,rt469,rt469,rt159,rt159,rt159,rt1,rt159,rt159,rt159,rt1,rt159,(108419755,2496776),rt353,rt353,rt351,rt352],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt1,rt0,rt1,rt1,rt5,rt65,rt0,rt39,rt5,rt0,rt6,rt1,rt1,rt1,rt0,rt10,rt0,rt3,rt1,rt259,rt260,rt0,rt776,rt42,rt40] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt3,rt3,rt16,rt16,rt16,rt3,rt16,rt16,rt16,rt5,rt16,rt261,rt41,rt41,rt42,rt40],
quote90 11937 143864684210 4397343531 181669787 1437462 0 0 0 0 0 0 [rt0,rt1,rt1,(324803632,730869),rt2,(216535729,1184401),rt2,(132327376,2019318),rt2,rt1,rt0,rt1,rt1,rt8,rt2,rt1,rt3,rt3,rt3,(104100593,2599824),(86361957,3164347),rt2,(255468544,974647),rt676,rt677] [rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt0,rt303,rt303,rt109,rt109,rt109,rt303,rt109,rt109,rt109,rt303,rt109,rt109,rt678,rt678,rt676,rt677],
quote90 11937 147431854901 945412196 219256805 1169025 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,rt2,rt2,rt1,rt153,rt3,rt0,rt2,rt3,rt0,rt3,rt0,rt8,rt3,rt5,rt1,rt679,rt680,rt2,rt2,rt174,rt175] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt160,rt160,rt1,rt51,rt51,rt51,rt160,rt51,rt51,rt51,rt160,rt51,rt681,rt176,rt176,rt174,rt175],
quote90 0 147374452577 0 218794581 1171637 0 0 0 0 0 0 [rt2,rt1,rt1,rt0,rt1,rt2,rt2,rt327,rt2,rt0,rt0,rt1,rt5,rt1,rt1,rt1,rt1,rt0,rt0,(114408183,2353904),(95506314,2848271),rt2,rt2,rt354,rt355] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt404,rt404,rt404,rt161,rt161,rt161,rt1,rt161,rt161,rt161,rt404,rt161,(99445774,2734001),rt356,rt356,rt354,rt355],
quote90 11937 147431854901 4020226241 219256805 1169025 0 0 0 0 0 0 [rt8,rt2,rt2,rt2,rt1,rt2,rt2,rt153,rt5,rt3,rt2,rt3,rt1,rt1,rt3,rt1,rt3,rt0,rt1,rt679,rt680,rt1,rt2,rt174,rt175] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt160,rt0,rt1,rt51,rt51,rt51,rt160,rt51,rt51,rt51,rt1,rt51,rt681,rt176,rt176,rt174,rt175]]
private theorem success : checkAll pk2_12_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨39126049569566968,57597045280504296,52953041240307808,65181712265443720,47785713281970200,61506399420544464,59713395950608648,67191757403381496⟩,⟨39126049393308328,54198865190132080,48528403729412096,60137367339177584,44924931343578352,57401959035249560,53462421759081920,62475597263694856⟩,⟨23319436781637784,43031874942110016,45209924385449040,52538536424725632,40474203139663296,49586063333345184,48632910276720744,54992913608222984⟩,⟨23319431465786264,40991459360525408,44994905752719296,51779955476738464,36841664962842648,48642900558849392,48632904960869224,54334592158058072⟩,⟨20267594780413252,38743544094324808,43024402438860936,49810213897707952,34043566708289480,46284798532500904,47098053506498128,52693694393853024⟩,⟨20267594645273212,38515802274227464,38473040772031360,47596879801891280,32478115217708956,45427837665749944,43803733825388512,50978388349561728⟩,⟨17544750810667630,35119829764785980,38473035153180008,45898940013805904,31538838785593320,42410361785416864,43393674894740456,49355170009458928⟩,⟨17544750648021862,35119829602140212,35856999447720188,44551551070032648,30372664625037076,41802817287718520,41407251820890360,48159109006409952⟩,⟨11666308104704000,33222263004263560,33240957510314196,42984581274280176,25324989734991028,40114711666582888,38590787471182072,46341539884967808⟩,⟨11666307270371696,30793422181248488,33240956675981892,41886707339782688,25324988900658724,38448263290662768,38590786636849768,45468214834997680⟩,⟨11666307164506000,30793422075382792,33240956570116196,41886707233916992,25324988794793028,38448263184797072,38590786530984072,45468214729131984⟩,⟨10658626927173782,28425297378647904,33240950862347004,40816275253486752,25291546525371880,36823471123979760,38590780823214880,44616717911115904⟩,⟨10658626443274630,28425296894748752,29477229722585652,35216300677504952,24207626071235828,36201383695981960,35863351543964888,42979566579564712⟩,⟨10658626246060230,15855845767897168,21949788213646840,28180469564470104,18788026022836948,27235041997968412,27500551980054056,33205778493459684⟩,⟨5582497928,7011267035533259,9674638294315994,16685899747351324,11172587904516716,18256705786229168,20847220616334784,27931338498047228⟩]
private theorem credit : claim92 pk2_12_0_0_0 mn introIndices startCap (flat92 68387801658560488) qs92 = true := by decide +kernel
private theorem amount : price pk2_12_0_0_0 lg 68387801658560488 ≤ 118529547654587453 := by decide +kernel
theorem cert : Cert pk2_12_0_0_0 vx1 118529547654587453 := approve _ lg mn tickets _ success 68387801658560488 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_12_0_0_0 118529547654587453 ≤ 122754043394140668 := by decide +kernel
end pk2_12_0_0_0_v
namespace pk2_12_12_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1548770304503,40220659880,17731615442,0],
vx0,
![0,112781341766,613085179,0],
![0,0,0,1041737277],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1285956913435,195042527086,0],
![48043230595384,0,0,1110413201],
vx0,
vx0,
![19794164744135,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2079830114385,135226508722,23811651342,580764498]
  | some i => match i.val with
    | 1 => ![339162325144,51041099859,8669967154,546762984]
    | 3 => ![738601137007,59411246451,13243075954,259539130]
    | 4 => ![914801085209,70584567528,17473386680,193368364]
    | 5 => vx2
    | 7 => vx2
    | 9 => ![1812563240040,132296477532,24508522093,671536524]
    | 10 => vx2
    | 12 => ![1822173519657,132353871536,21062849073,667723452]
    | 13 => ![1706379798849,131726217913,19536080458,714398446]
    | 15 => ![1904719785360,133046682908,24787907592,637259433]
    | 16 => ![2601166651387,145707349760,29780347100,512561798]
    | 17 => vx2
    | 18 => ![1806514076605,132260368786,20879784763,673936870]
    | 23 => ![2079830114385,135226512572,23811651342,580764498]
    | 24 => ![2079830114385,135226512572,23811651473,580764498]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt909,rt5,rt3,rt619,rt470,rt620,rt471,rt1,rt1,rt821,rt2,rt5,rt1,(245248433,1022156),rt1,rt3,rt1,rt2,rt822,rt823,rt2,rt315,rt96,rt91] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt196,rt196,rt196,rt68,rt68,rt68,rt196,rt68,rt68,rt68,rt196,rt68,rt68,rt101,rt101,rt96,rt91],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt0,rt2,rt5,rt1,rt0,rt472,rt0,rt473,rt2,rt0,(176536941,1480001),rt0,rt0,rt1,rt2,rt2,rt1,rt3,rt1,(80583892,3400149),(56006167,4955437),rt1,rt1,rt682,rt683] [rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt301,rt301,rt301,rt154,rt154,rt154,rt301,rt154,rt154,rt154,rt301,rt154,(69806100,3946398),rt684,rt684,rt682,rt683],
quote90 11937 70583781400 7703906978 264748229 942020 264748229 942020 189008483 1376642 154631687 1711220 [rt1,rt2,rt8,rt2,rt2,(203371493,1258787),rt2,(124282565,2160641),rt0,rt0,(198342667,1299284),rt3,rt1,rt0,rt0,rt1,rt5,rt0,rt0,(90537564,3015906),(59365172,4667992),rt1,rt2,(149214488,1773121),(144503980,1835837)] [rt474,rt474,rt474,rt474,rt474,rt474,rt474,rt474,rt777,rt777,rt777,rt475,rt475,rt475,rt777,rt475,rt475,rt475,rt777,rt475,rt475,(149214559,1773120),(149214559,1773120),(149214488,1773121),(144503980,1835837)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt15,rt1,rt5,rt3,rt1,rt110,rt0,rt57,rt5,rt0,rt5,rt1,rt3,rt3,rt6,rt3,rt6,rt0,rt3,rt357,rt358,rt0,rt2,rt3,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt66,rt66,rt66,rt30,rt30,rt30,rt66,rt30,rt30,rt30,rt3,rt30,rt359,rt77,rt77,rt3,rt92],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt1,rt2,rt1,rt1,rt2,rt110,rt1,rt57,rt0,rt3,(195261719,1324818),rt1,rt5,rt1,rt3,rt3,rt0,rt1,rt1,rt357,rt358,rt2,rt1,rt97,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt66,rt66,rt66,rt30,rt30,rt30,rt66,rt30,rt30,rt30,rt66,rt30,rt359,rt77,rt77,rt97,rt92],
quote90 11937 132295694275 4333975687 207699265 1234332 0 0 0 0 0 0 [rt0,rt2,rt3,rt2,rt2,rt0,rt1,rt685,rt3,rt2,(220892861,1159780),rt0,rt1,rt1,rt2,rt0,rt1,rt1,rt1,(100831065,2693818),(64079104,4315177),rt2,rt0,rt686,rt687] [rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt360,rt360,rt360,rt214,rt214,rt214,rt360,rt214,rt214,rt214,rt360,rt214,rt214,rt688,rt688,rt686,rt687],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt6,rt0,rt6,rt1,rt0,rt110,rt1,rt57,rt3,rt5,(195261719,1324818),rt15,rt1,rt0,rt3,rt3,rt1,rt0,rt1,rt357,rt358,rt0,rt2,rt97,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt6,rt6,rt5,rt30,rt30,rt30,rt5,rt30,rt30,rt30,rt5,rt30,rt359,rt77,rt77,rt97,rt92],
quote90 11937 132353077858 4121297486 178498648 1463743 0 0 0 0 0 0 [rt3,rt2,rt1,rt2,rt0,(212755987,1205759),rt2,(130017533,2054123),rt3,rt0,rt1,rt0,rt1,rt3,rt2,rt3,rt0,rt2,rt0,(92723599,2940144),(64262310,4302271),rt2,(255670651,973936),rt910,rt911] [rt215,rt215,rt215,rt215,rt215,rt215,rt215,rt215,rt361,rt361,rt361,rt216,rt216,rt216,rt361,rt216,rt216,rt216,rt361,rt216,rt216,rt912,rt912,rt910,rt911],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt3,rt3,rt1,rt57,rt6,rt0,rt5,rt5,rt3,rt6,rt1,rt3,rt3,rt3,rt3,rt357,rt358,rt1,rt0,rt97,rt91] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt66,rt66,rt66,rt30,rt30,rt30,rt66,rt30,rt30,rt30,rt66,rt30,rt359,rt77,rt77,rt97,rt91],
quote90 11937 133045887317 4021625026 210066943 1220953 0 0 0 0 0 0 [rt3,rt3,rt6,rt1,rt3,rt0,rt0,(153011723,1729731),rt0,rt3,rt0,rt0,rt5,rt0,rt3,rt5,rt6,rt5,rt3,(101488443,2674750),(65835939,4193668),rt2,rt1,rt689,rt690] [rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt3,rt0,rt0,rt217,rt217,rt217,rt3,rt217,rt217,rt217,rt0,rt217,rt217,(148405393,1782366),rt913,rt689,rt690],
quote90 11937 145706555742 359562428 202924386 1261313 0 0 0 0 0 0 [rt2,rt1,rt0,rt2,rt2,rt2,rt0,rt914,rt1,rt0,rt0,rt0,rt0,rt0,rt3,rt2,rt3,rt0,rt1,(113235360,2381885),(79112721,3468782),rt8,rt1,rt915,rt916] [rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt3,rt5,rt0,rt288,rt288,rt288,rt1,rt288,rt288,rt288,rt1,rt288,(98606114,2758356),rt917,rt917,rt915,rt916],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt3,rt3,rt0,rt3,rt2,rt110,rt3,rt57,rt0,rt0,rt5,rt5,rt0,rt0,rt0,rt6,rt1,rt3,rt1,rt357,rt358,rt3,rt691,rt97,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt66,rt66,rt66,rt30,rt30,rt30,rt5,rt30,rt30,rt30,rt66,rt30,rt359,rt77,rt77,rt97,rt92],
quote90 11937 132259574173 4782631248 176947256 1476600 0 0 0 0 0 0 [rt1,rt1,rt0,rt2,rt1,(210906852,1216207),rt2,(128887507,2072171),rt1,rt1,rt0,rt8,rt0,rt8,rt2,rt0,rt0,rt0,rt1,(92292860,2955072),(63963785,4323300),rt1,rt2,rt918,rt919] [rt218,rt218,rt218,rt218,rt218,rt218,rt218,rt218,rt362,rt362,rt362,rt219,rt219,rt219,rt362,rt219,rt219,rt219,rt362,rt219,rt219,rt920,rt920,rt918,rt919],
quote90 11937 135225714690 1618176933 201793583 1270685 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt2,rt193,rt1,rt112,rt2,rt3,rt1,rt0,rt3,rt3,rt1,rt2,rt5,rt1,rt1,rt692,rt693,rt2,rt2,rt186,rt187] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt0,rt194,rt194,rt52,rt52,rt52,rt3,rt52,rt52,rt52,rt194,rt52,rt694,rt188,rt188,rt186,rt187],
quote90 10181 135225714690 221058815 201793583 1270685 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,rt2,rt1,rt1,rt112,rt0,rt0,rt0,rt3,rt3,rt2,rt1,rt2,rt0,rt0,rt0,rt692,rt693,rt8,(258668255,963397),rt186,rt187] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt194,rt194,rt194,rt52,rt52,rt52,rt194,rt52,rt52,rt52,rt194,rt52,rt694,rt188,rt188,rt186,rt187],
quote90 11937 135225714690 4446228486 201793583 1270685 0 0 0 0 0 0 [rt8,rt2,rt2,rt8,(326186959,726005),rt193,rt695,rt112,rt2,rt5,(217300745,1180078),rt5,rt0,rt0,rt1,rt1,rt1,rt3,rt3,rt692,rt693,rt0,rt2,rt186,rt187] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt3,rt0,rt194,rt52,rt52,rt52,rt3,rt52,rt52,rt52,rt194,rt52,rt694,rt188,rt188,rt186,rt187]]
private theorem success : checkAll pk2_12_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨32929275713375756,51400271424313088,46756267384116592,58984938409252512,41588939425778992,55309625564353256,53516622094417440,60994983547190288⟩,⟨32929275457692092,48002091254515848,42331629793795864,53940593403561352,38728157407962112,51205185099633328,47265647823465696,56278823328078624⟩,⟨28826617135177564,37938752918651688,39013151648881016,46341763688157608,35604625102157868,44284516739666672,42436137540152712,48796140871654952⟩,⟨20200536709002440,36995564142285696,38913948486594520,45583185264261184,32515011504527856,43386069024023400,42436134748391936,48137821945580784⟩,⟨17412548998336964,34859207395893104,37212726270792208,43837059710329232,30000007936288004,41274266532217384,41093243610669736,46606133029202672⟩,⟨17412548576120828,34859206973676968,33252690394085028,42041488825225872,28569614452941072,40545282117237120,38235743137725856,45142228570957248⟩,⟨14912274114942748,31612404361030480,33252687438382836,40405902304984024,27711375660560396,37800914353900592,37852428432512832,43591473685644960⟩,⟨14912273953215676,31612404199303408,30960135611225752,39306714900262760,26644783703365188,37285205026101016,36116074919036216,42570908715184256⟩,⟨9454385656430482,30436111202590872,28667580863167372,37997277881274400,22046444148381592,35851534308726512,33592483201360032,40994354928845088⟩,⟨9454384949216074,28071972405668252,28667580155952964,36946043707231032,22046443441167184,34296030484853520,33592482494145624,40160340505857720⟩,⟨9454384839603258,28071972296055436,28667580046340148,36946043597618216,22046443331554368,34296030375240704,33592482384532808,40160340396244904⟩,⟨8797429674355845,25766934677545468,28667577065295688,35921087986415520,22044651458569904,32779411855454128,33592479403488348,39347174042321808⟩,⟨8797429512452001,25766934515641624,25355885671568536,32514632549806508,21063375608946504,32259968939631124,31200288985639116,37954486263379016⟩,⟨8797429378427049,18819274724513676,11849185057912554,25277927606142036,16156997036323748,24133223681066212,23780315330121060,29421481618939952⟩,⟨2624635448,6706006115035564,8412593620965957,15118597111366072,9549353332950536,16322410433034108,17961944329281046,24735001429364616⟩]
private theorem credit : claim92 pk2_12_12_0_0 mn introIndices startCap (flat92 62191029719390928) qs92 = true := by decide +kernel
private theorem amount : price pk2_12_12_0_0 lg 62191029719390928 ≤ 109342357648138433 := by decide +kernel
theorem cert : Cert pk2_12_12_0_0 vx1 109342357648138433 := approve _ lg mn tickets _ success 62191029719390928 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_12_12_0_0 109342357648138433 ≤ 113566853387691648 := by decide +kernel
end pk2_12_12_0_0_v
namespace pk2_12_12_12_0_v
private def lg : Ledger := ⟨vx1,![405211970650,72710841571,2561760545,719101610],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![858389821530,36075768668,12952069680,0],
vx0,
![0,0,467977469,0],
![0,105328359122,0,1466105562],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,951974494420,267293517,831778157],
![65554235192017,0,188281319680,0],
vx0,
![0,208020807436,0,0],
![0,137559485435,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx40
  | some i => match i.val with
    | 1 => ![339162332108,51041092863,8669967027,546762934]
    | 3 => ![693339279803,59411799342,14014070839,259534836]
    | 4 => ![594651716803,55292408863,12524991638,305435323]
    | 5 => vx9
    | 7 => vx9
    | 9 => ![1387678215574,118380345744,21126236339,665067500]
    | 10 => vx9
    | 12 => ![1411822016453,118836514918,21497582874,652442010]
    | 13 => vx9
    | 15 => ![1501512141878,121000169884,22934256239,612627364]
    | 16 => ![1955037902453,135334493252,29585367078,499534297]
    | 17 => vx9
    | 18 => ![1377997026453,118197499774,20977331489,670130352]
    | 23 => vx41
    | 24 => vx40
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,rt3,rt3,rt921,rt3,rt476,rt477,rt478,rt0,rt0,rt878,rt1,(210698870,1217382),rt3,(203733637,1256740),rt3,rt879,rt1,rt1,rt880,rt881,rt2,rt778,rt289,rt173] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt199,rt199,rt199,rt69,rt69,rt69,rt199,rt69,rt69,rt69,rt199,rt69,rt69,rt290,rt290,rt289,rt173],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt3,rt2,rt3,rt2,rt3,rt479,rt0,rt480,rt3,rt3,(154617890,1711377),rt1,rt1,rt1,rt3,rt1,rt3,rt0,rt1,(70578490,3903801),(37306332,7506889),rt2,(238325411,1061276),rt922,rt923] [rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt302,rt302,rt302,rt156,rt156,rt156,rt302,rt156,rt156,rt156,rt302,rt156,(61177347,4524634),rt924,rt924,rt922,rt923],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt2,rt1,rt2,rt779,rt1,rt481,rt482,rt483,rt1,rt3,(146942226,1799097),rt8,rt0,rt2,rt1,rt0,(187544693,1388773),rt1,rt0,(67074775,4116511),(35424989,7912044),rt2,(236701552,1070451),rt925,rt926] [rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt363,rt363,rt363,rt291,rt291,rt291,rt363,rt291,rt291,rt291,rt363,rt291,(58092199,4771293),rt927,rt927,rt925,rt926],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt6,rt0,rt0,rt3,rt1,rt0,rt0,rt58,rt6,rt1,rt928,rt0,rt3,rt0,rt10,rt5,rt6,rt10,rt15,rt364,rt365,rt1,rt696,rt177,rt178] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt59,rt5,rt59,rt31,rt31,rt31,rt59,rt31,rt31,rt31,rt59,rt31,rt366,rt179,rt179,rt177,rt178],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt1,rt2,rt1,rt1,(267617427,931932),rt95,rt0,rt58,rt1,rt3,rt5,rt8,rt1,rt3,rt1,rt1,rt3,rt0,rt5,rt364,rt365,rt2,rt696,rt177,rt178] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt59,rt59,rt59,rt31,rt31,rt31,rt59,rt31,rt31,rt31,rt59,rt31,rt366,rt179,rt179,rt177,rt178],
quote90 11937 118379564233 4841453720 169229049 1544419 0 0 0 0 0 0 [rt3,rt2,rt0,rt1,rt2,rt1,rt2,(130408811,2048227),rt3,rt0,rt3,rt5,rt5,rt0,rt2,rt1,(227278139,1123699),rt0,rt2,(81285325,3371524),(42818133,6523620),rt2,(243287685,1033236),rt929,rt930] [rt220,rt220,rt220,rt220,rt220,rt220,rt220,rt220,rt367,rt367,rt367,rt221,rt221,rt221,rt367,rt221,rt221,rt221,rt367,rt221,rt221,rt931,rt931,rt929,rt930],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt6,rt0,rt6,rt0,rt0,rt95,rt3,rt58,rt1,rt6,rt928,rt5,rt1,rt1,rt1,rt2,rt3,rt3,rt1,rt364,rt365,rt0,rt696,rt177,rt178] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt6,rt59,rt59,rt31,rt31,rt31,rt6,rt31,rt31,rt31,rt10,rt31,rt366,rt179,rt179,rt177,rt178],
quote90 11937 118835590547 4635013647 172173387 1516164 0 0 0 0 0 0 [rt0,rt0,rt2,rt2,rt3,(217147235,1180945),rt2,(132701074,2013687),rt3,rt0,(179987744,1451402),rt3,rt1,rt5,rt5,rt0,rt3,rt2,rt1,(82159082,3335866),(43278396,6452821),rt2,(243692643,1030947),rt932,rt933] [rt222,rt222,rt222,rt222,rt222,rt222,rt222,rt222,rt621,rt621,rt621,rt223,rt223,rt223,rt621,rt223,rt223,rt223,rt621,rt223,rt223,rt934,rt934,rt932,rt933],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt1,rt3,rt3,rt3,rt0,rt3,rt3,rt58,rt3,rt1,rt6,rt6,rt3,rt5,rt1,rt3,rt5,rt5,rt2,rt364,rt365,rt0,rt1,rt177,rt178] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt59,rt59,rt59,rt31,rt31,rt31,rt59,rt31,rt31,rt31,rt59,rt31,rt366,rt179,rt179,rt177,rt178],
quote90 11937 120999376373 4485854318 183111233 1425516 0 0 0 0 0 0 [rt6,rt0,rt3,rt3,rt3,rt0,rt0,rt697,rt1,rt0,rt3,rt0,rt6,rt1,rt15,rt5,rt6,rt6,rt6,(85539491,3197912),(44988217,6202677),rt2,(245259353,1022095),rt935,rt936] [rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt405,rt405,rt405,rt224,rt224,rt224,rt405,rt224,rt224,rt224,rt3,rt224,rt224,rt937,rt937,rt935,rt936],
quote90 11937 135333703000 978254713 170456489 1530393 0 0 0 0 0 0 [rt2,rt2,rt3,rt1,rt2,rt2,rt2,(182625670,1429540),rt3,rt1,rt1,rt2,rt0,rt1,rt3,rt1,rt0,rt0,rt0,(101189163,2683431),(53634045,5181360),rt1,rt2,rt938,rt939] [rt225,rt225,rt225,rt225,rt225,rt225,rt225,rt225,rt0,rt406,rt406,rt292,rt292,rt292,rt406,rt292,rt292,rt292,rt406,rt292,(87952592,3105493),rt940,rt940,rt938,rt939],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt3,rt3,rt0,rt1,rt1,rt95,rt0,rt58,rt6,rt0,rt5,rt0,rt0,rt0,rt0,rt3,rt0,rt3,rt0,rt364,rt365,rt3,rt1,rt177,rt178] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt59,rt59,rt6,rt31,rt31,rt31,rt59,rt31,rt31,rt31,rt5,rt31,rt366,rt179,rt179,rt177,rt178],
quote90 11937 118196704225 5249516183 168048412 1557910 0 0 0 0 0 0 [rt0,rt2,rt5,rt2,rt1,(211892171,1210640),rt1,(129489646,2062077),rt3,rt1,(177306036,1473627),rt3,rt3,rt0,rt1,rt5,rt0,rt0,rt1,(80934961,3385822),(42633574,6552009),rt2,rt1,(142457287,1866677),(138066439,1932840)] [rt484,rt484,rt484,rt484,rt484,rt484,rt484,rt484,rt780,rt780,rt780,rt485,rt485,rt485,rt780,rt485,rt485,rt485,rt780,rt485,rt485,(142457358,1866676),(142457358,1866676),(142457287,1866677),(138066439,1932840)],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt2,rt2,rt0,rt2,rt2,rt304,rt2,rt113,rt1,rt3,rt0,rt2,rt1,rt2,rt0,rt0,rt3,rt1,rt0,rt698,rt699,rt2,(246216159,1016688),rt316,rt317] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt78,rt78,rt78,rt53,rt53,rt53,rt78,rt53,rt53,rt53,rt78,rt53,rt700,rt318,rt318,rt316,rt317],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt2,rt1,rt2,rt1,rt2,rt304,rt2,rt113,rt1,rt2,rt0,rt1,rt3,rt3,rt3,rt3,rt0,rt3,rt3,rt698,rt699,rt1,rt1,rt316,rt317] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt78,rt78,rt78,rt53,rt53,rt53,rt78,rt53,rt53,rt53,rt78,rt53,rt700,rt318,rt318,rt316,rt317],
quote90 11937 122988577743 4873312536 192451227 1348110 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt941,rt1,rt2,rt113,rt1,rt0,rt0,rt2,rt3,rt2,rt0,rt1,rt1,rt0,rt0,rt698,rt699,rt1,rt1,rt316,rt317] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt78,rt78,rt78,rt53,rt53,rt53,rt78,rt53,rt53,rt53,rt78,rt53,rt700,rt318,rt318,rt316,rt317]]
private theorem success : checkAll pk2_12_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨27718301114408000,46189296825345336,41545292785148848,53773963810284776,36377964826811240,50098650965385496,48305647495449688,55784008948222544⟩,⟨27718300414276312,42791116211100072,37120654750380088,48729618360145576,33517182364546340,45994210056217552,42054672780049920,51067848284662848⟩,⟨26028036013059508,34513819044224408,33802176256844676,41130788296121280,31383037662061432,39147016537208488,37225162148116384,43585165479618624⟩,⟨18741939765816300,33635449780287684,33802159973326772,40372196380467728,29583975509449648,38343360335035008,37225145864598480,42926833061787328⟩,⟨16275605883580452,31740954647879864,32433031703453944,38827777805980696,27414089179436328,36669117072623384,36100911168898816,41451377927194080⟩,⟨16275605756362388,31740954520661800,29201546412261180,37410413047142472,26148352314052824,36109098488048096,33776955708387464,40144412835661968⟩,⟨13820211308699522,28862856828643632,29201529319877208,35882736917325432,25267912944571612,33840588924779256,33424984054763008,38722752567158592⟩,⟨13820210482895398,28862856002839508,27278863742675872,35005251080436080,24313936982444808,33425777090963828,31978142207059204,37853545435588648⟩,⟨8853191363438521,28218865358447592,25356179714361004,33934434019362736,20144876228980096,32314749446758936,29807210308643892,36509153073042856⟩,⟨8853190747482869,26036816968406408,25356179098405352,32967869538054772,20144875613024444,30943495510490176,29807209692688240,35754003976591552⟩,⟨8853190302249133,26036816523172672,25356178653171616,32967869092821036,20144875167790708,30943495065256440,29807209247454504,35754003531357816⟩,⟨8593091342400605,23909302369206320,25138009043575132,32025451749869576,20144857593557748,29606505503718200,29807191673221544,35017716188641592⟩,⟨8593089274886457,23909300301692172,22380520692531896,29326391298701900,19289169137068996,29184488389203168,27765965044289488,33860802151067716⟩,⟨8593088971489605,17638532440219066,10848456552241842,22944979359146288,15010736888799130,22135299141721064,21371366955633412,26501508884117824⟩,⟨1452702024,6452255224563443,7292641182169821,13744894954031238,8655268062692771,15174575430827856,15947907792160566,22467215160295648⟩]
private theorem credit : claim92 pk2_12_12_12_0 mn introIndices startCap (flat92 56980053282352640) qs92 = true := by decide +kernel
private theorem amount : price pk2_12_12_12_0 lg 56980053282352640 ≤ 98017628296744121 := by decide +kernel
theorem cert : Cert pk2_12_12_12_0 vx1 98017628296744121 := approve _ lg mn tickets _ success 56980053282352640 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_12_12_12_0 98017628296744121 ≤ 102242124036297336 := by decide +kernel
end pk2_12_12_12_0_v
namespace pk2_12_4_4_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2341253421571,54383887836,18903080818,0],
vx42,
vx0,
![0,0,0,1163389650],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![30639418070179,901296329194,194582783662,987632514],
![36650770306798,195221888344,0,1268],
vx0,
![0,131535338386,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx43
  | some i => match i.val with
    | 1 => vx44
    | 3 => ![693339279801,59411799342,14014070183,259534836]
    | 4 => ![594651716801,55292408863,12524991525,305435323]
    | 5 => vx23
    | 7 => vx23
    | 9 => ![1389164484600,118408418862,20960836390,664290286]
    | 10 => vx23
    | 12 => ![1413776687452,118873306138,21332201705,651420038]
    | 13 => ![1294739629452,116673288390,19536075456,714398485]
    | 15 => ![1501512118800,121000258317,22934256210,612627364]
    | 16 => ![1956567858452,135393373444,29522269770,515510504]
    | 17 => vx23
    | 18 => vx45
    | 23 => vx43
    | 24 => vx43
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(224634500,1138638),rt3,rt0,rt3,rt781,rt476,rt477,rt478,rt3,rt5,(155334026,1703194),rt2,rt1,rt2,rt0,rt0,rt3,rt0,rt0,(70905385,3885945),(58823160,4710870),rt2,rt315,rt96,rt91] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt262,rt262,rt262,rt114,rt114,rt114,rt262,rt114,rt114,rt114,rt262,rt114,rt114,rt101,rt101,rt96,rt91],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt1,rt1,rt1,rt2,rt0,rt479,rt0,rt480,rt0,rt3,(182880950,1427424),rt1,rt3,rt2,rt1,rt5,rt1,rt0,rt3,(83479745,3281970),(65575045,4209917),rt2,rt2,rt486,rt487] [rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt263,rt263,rt263,rt115,rt115,rt115,rt263,rt115,rt115,rt115,rt263,rt115,rt115,rt488,rt488,rt486,rt487],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt2,rt1,rt1,rt779,rt782,rt481,rt482,rt483,rt0,rt1,rt0,rt1,rt0,rt2,rt0,rt1,rt0,rt3,rt3,(79976031,3427805),(63693702,4342326),rt1,(249261207,999482),rt489,rt490] [rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt264,rt264,rt264,rt116,rt116,rt116,rt264,rt116,rt116,rt116,rt264,rt116,rt116,rt491,rt491,rt489,rt490],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt3,rt1,rt1,rt0,rt0,rt95,rt5,rt58,rt5,rt3,rt0,rt0,rt5,rt0,rt6,rt5,rt10,rt6,rt10,rt265,rt266,rt0,rt2,rt79,rt60] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt3,rt3,rt12,rt12,rt12,rt3,rt12,rt12,rt12,rt54,rt12,rt12,rt61,rt61,rt79,rt60],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt0,rt2,rt0,rt1,rt2,rt95,rt407,rt58,rt5,rt0,rt3,rt1,rt0,rt0,rt1,rt0,rt3,rt3,rt5,rt265,rt266,rt2,rt1,rt79,rt60] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt54,rt54,rt12,rt12,rt12,rt54,rt12,rt12,rt12,rt54,rt12,rt12,rt61,rt61,rt79,rt60],
quote90 11937 118407637067 4840429991 169410302 1542348 0 0 0 0 0 0 [rt3,rt1,rt3,rt1,rt2,rt0,rt2,(129387823,2063612),rt0,rt0,rt0,rt3,rt5,rt0,rt1,rt0,(262262571,950760),rt1,rt1,(93797404,2902929),(71115179,3874485),rt1,rt1,(149805983,1766362),(144644818,1833715)] [rt117,rt117,rt117,rt117,rt117,rt117,rt117,rt117,rt0,(176388944,1481227),(176388944,1481227),rt492,rt492,rt492,(176388944,1481227),rt492,rt492,rt492,rt3,rt492,rt492,(149806053,1766361),(149806053,1766361),(149805983,1766362),(144644818,1833715)],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt15,rt0,rt5,rt0,rt3,rt95,rt0,rt58,rt0,rt10,rt3,rt6,rt0,rt1,rt3,rt1,rt0,rt5,rt3,rt265,rt266,rt1,rt2,rt79,rt60] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt6,rt54,rt12,rt12,rt12,rt6,rt12,rt12,rt12,rt3,rt12,rt12,rt61,rt61,rt79,rt60],
quote90 11937 118872510904 4633610532 172411763 1514188 0 0 0 0 0 0 [rt0,rt0,rt2,rt2,rt1,rt1,rt2,rt701,rt3,rt0,(207398323,1236033),rt3,rt2,rt5,rt1,rt0,rt0,rt2,rt5,(94671205,2872646),(71584372,3848857),rt2,rt2,rt493,rt494] [rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt0,(178032153,1467609),rt5,rt118,rt118,rt118,rt0,rt118,rt118,rt118,rt0,rt118,rt118,rt495,rt495,rt493,rt494],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt0,rt0,rt0,rt3,rt3,rt0,rt1,rt58,rt5,rt0,rt10,rt5,rt2,rt3,rt0,rt3,rt5,rt3,rt3,rt265,rt266,rt0,rt1,rt3,rt60] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt54,rt54,rt12,rt12,rt12,rt3,rt12,rt12,rt12,rt5,rt12,rt12,rt61,rt61,rt3,rt60],
quote90 11937 120999376373 4485854318 183111233 1425516 0 0 0 0 0 0 [rt5,rt3,rt5,rt1,rt0,rt5,rt1,rt697,rt3,rt0,rt3,rt3,rt15,rt1,rt5,rt0,rt6,rt6,rt15,(98440746,2763153),(73256929,3757497),rt8,rt2,rt496,rt497] [rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt3,rt0,rt5,rt119,rt119,rt119,rt3,rt119,rt119,rt119,rt0,rt119,rt119,(150961252,1753161),rt702,rt496,rt497],
quote90 11937 135392576966 974743156 238605832 1059691 0 0 0 0 0 0 [rt8,rt2,rt0,rt2,rt2,rt1,rt1,rt703,rt0,rt0,rt3,rt1,rt0,rt2,rt0,rt3,rt0,rt3,rt0,(113941955,2365027),(81931928,3345136),rt1,rt1,rt498,rt499] [rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt319,rt319,rt319,rt120,rt120,rt120,rt319,rt120,rt120,rt120,rt319,rt120,rt120,rt500,rt500,rt498,rt499],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt0,rt1,rt3,rt0,rt5,rt95,rt0,rt58,rt6,rt3,rt3,rt0,rt0,rt3,rt0,rt10,rt0,rt5,rt0,rt265,rt266,rt5,rt704,rt79,rt60] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt3,rt54,rt12,rt12,rt12,rt5,rt12,rt12,rt12,rt54,rt12,rt12,rt61,rt61,rt79,rt60],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt1,rt1,rt0,(316344610,760610),(286010200,867264),rt1,rt1,rt622,rt0,rt2,rt0,rt3,rt5,rt1,rt1,rt1,rt3,rt1,rt2,(93604256,2909623),(71011467,3880150),rt2,rt2,rt501,rt502] [rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt293,rt293,rt293,rt121,rt121,rt121,rt293,rt121,rt121,rt121,rt293,rt121,rt121,rt503,rt503,rt501,rt502],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt2,rt1,rt1,rt113,rt0,rt0,rt0,rt8,rt1,rt2,rt2,rt3,rt3,rt0,rt0,rt408,rt409,rt1,rt2,rt122,rt123] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt50,rt50,rt50,rt28,rt28,rt28,rt50,rt28,rt28,rt28,rt50,rt28,rt28,rt124,rt124,rt122,rt123],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt1,rt1,rt2,rt2,rt941,rt304,rt2,rt113,rt3,rt2,rt0,rt2,rt0,rt0,rt3,rt3,rt0,rt5,rt0,rt408,rt409,rt2,rt2,rt122,rt123] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt50,rt50,rt50,rt28,rt28,rt28,rt50,rt28,rt28,rt28,rt50,rt28,rt28,rt124,rt124,rt122,rt123],
quote90 11937 122988577743 4873312536 192451227 1348110 0 0 0 0 0 0 [rt8,rt8,rt2,rt2,rt2,rt1,rt1,rt113,rt0,rt1,rt0,rt2,rt3,rt2,rt0,rt1,rt3,rt0,rt0,rt408,rt409,rt2,rt0,rt122,rt123] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt50,rt50,rt50,rt28,rt28,rt28,rt50,rt28,rt28,rt28,rt50,rt28,rt28,rt124,rt124,rt122,rt123]]
private theorem success : checkAll pk2_12_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨27718294174357168,46189289885294504,41545285845098016,53773956870233944,36377957886760408,50098644025334664,48305640555398856,55784002008171712⟩,⟨27718293694212072,42791109491035832,37120648030315848,48729611640081336,33517175644482100,45994203336153312,42054666059985680,51067841564598608⟩,⟨18741949339321356,35355062271314872,33802169546831828,41130781586108432,31383030952048584,39147009827195640,37225155438103536,43585158769605776⟩,⟨18741932390789980,33635442405261364,33802152598300452,40372189005441408,29583968134423328,38343352960008688,37225138489572160,42926825686761008⟩,⟨16275597807131252,31740946571430664,32433023627004744,38827769729531496,27414081102987128,36669108996174184,36100903092449616,41451369850744880⟩,⟨16275597682844292,31740946447143704,29201538338743084,37410404973624376,26148344240534728,36109090414530000,33776947634869368,40144404762143872⟩,⟨13820202519920458,28862848039864568,29201520531098144,35882728128546368,25267904155792548,33840580136000192,33424975265983944,38722743778379536⟩,⟨13820201738535726,28862847258479836,27278854998316200,35005242336076408,24313928238085136,33425768346604156,31978133462699532,37853536691228976⟩,⟨8853198735885252,28218872730894328,25356187086807740,33934441391809472,20144883601426832,32314756819205672,29807217681090628,36509160445489592⟩,⟨8853196990400080,26036823211323624,25356185341322568,32967875780971988,20144881855941660,30943501753407392,29807215935605456,35754010219508768⟩,⟨8853196827396268,26036823048319812,25356185178318756,32967875617968176,20144881692937848,30943501590403580,29807215772601644,35754010056504956⟩,⟨8593097173414933,23909308200220648,25138014874589460,32025457580883904,20144863424572076,29606511334732528,29807197504235872,35017722019655920⟩,⟨8593095609157505,23909306635963220,22380527026802944,29326397632972948,19289175471340044,29184494723474216,27765971378560536,33860808485338764⟩,⟨8593095299418509,14347941979956948,16865554150005772,22944985687075188,15010743216728034,22135305469649968,21371373283562316,26501515212046728⟩,⟨7774819676,6452261546681095,7292647504287473,13744901276148890,8655274384810423,15174581752945508,15947914114278218,22467221482413300⟩]
private theorem credit : claim92 pk2_12_4_4_0 mn introIndices startCap (flat92 56980046754720560) qs92 = true := by decide +kernel
private theorem amount : price pk2_12_4_4_0 lg 56980046754720560 ≤ 102603888267506628 := by decide +kernel
theorem cert : Cert pk2_12_4_4_0 vx1 102603888267506628 := approve _ lg mn tickets _ success 56980046754720560 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_12_4_4_0 102603888267506628 ≤ 106828384007059843 := by decide +kernel
end pk2_12_4_4_0_v
namespace pk2_12_8_8_0_v
private def lg : Ledger := ⟨vx1,vx46,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![679720457806,104297495296,6496524718,0],
![0,0,11172860838,0],
vx0,
vx47,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,965694385123,11147648797,1251398354],
![29820556995439,0,172541572896,0],
vx0,
![35417738734322,203814851790,0,0],
![0,165152182872,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706973976394,147432658804,25872311412,531600714]
  | some i => match i.val with
    | 1 => vx48
    | 3 => vx49
    | 4 => vx50
    | 5 => vx6
    | 7 => vx51
    | 9 => vx52
    | 10 => vx6
    | 12 => ![2136767921755,148755285993,25650400120,682948394]
    | 13 => vx51
    | 15 => vx53
    | 16 => ![3153358730433,155025992846,30138694911,472877031]
    | 17 => vx6
    | 18 => vx54
    | 23 => ![2706973976394,149043248445,25872311412,531600714]
    | 24 => vx55
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,rt3,rt3,rt3,rt6,(119613884,2250336),(148022212,1786745),(73097359,3766214),rt0,(298092542,824784),rt3,rt2,rt0,rt1,rt1,rt0,rt0,rt1,rt0,(69437992,3969324),(36577389,7658193),rt0,rt778,rt289,rt173] [rt125,rt125,rt125,rt125,rt125,rt125,rt125,rt125,rt267,rt267,rt267,rt126,rt126,rt126,rt267,rt126,rt126,rt126,rt267,rt126,rt126,rt290,rt290,rt289,rt173],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt0,rt1,rt0,(241378531,1044024),rt3,(160918995,1639376),rt0,(98339371,2766094),rt0,rt3,rt3,rt5,rt3,rt1,rt1,rt1,rt0,rt0,rt0,(79059653,3471301),(44733687,6238729),rt2,(236956930,1069008),rt705,rt706] [rt127,rt127,rt127,rt127,rt127,rt127,rt127,rt127,rt268,rt268,rt268,rt162,rt162,rt162,rt268,rt162,rt162,rt162,rt268,rt162,(73357205,3752020),rt707,rt707,rt705,rt706],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt2,rt2,rt8,rt2,rt2,rt1,rt2,(141402258,1882575),rt0,rt1,(209157487,1226092),rt0,rt3,rt0,rt0,rt0,rt5,rt3,rt1,(95474212,2849202),(57561849,4818109),rt2,(244564550,1026021),rt708,rt709] [rt128,rt128,rt128,rt128,rt128,rt128,rt128,rt128,rt269,rt269,rt269,rt163,rt163,rt163,rt269,rt163,rt163,rt163,rt269,rt163,(94393659,2882265),rt710,rt710,rt708,rt709],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt5,rt0,rt0,rt3,rt0,rt5,rt3,rt39,rt6,rt0,rt3,rt1,rt15,rt1,rt3,rt5,rt5,rt5,rt15,rt270,rt271,rt2,rt328,rt93,rt80] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt34,rt34,rt34,rt17,rt17,rt17,rt34,rt17,rt17,rt17,rt34,rt17,rt272,rt81,rt81,rt93,rt80],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt0,rt1,rt0,rt1,rt1,rt65,rt1,rt39,rt3,rt0,rt942,rt2,rt0,rt1,rt3,rt1,rt0,rt1,rt3,rt270,rt271,rt2,rt1,rt93,rt80] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt34,rt34,rt34,rt17,rt17,rt17,rt34,rt17,rt17,rt17,rt34,rt17,rt272,rt81,rt81,rt93,rt80],
quote90 11937 147486542085 3780012657 207412012 1235955 0 0 0 0 0 0 [rt3,rt2,rt0,rt1,rt2,(247218380,1011025),rt2,(151077885,1751828),rt0,rt2,rt0,rt2,rt1,rt2,rt1,rt0,rt2,rt1,rt2,(99162333,2742222),(54784341,5068696),rt2,(246273875,1016362),rt711,rt712] [rt129,rt129,rt129,rt129,rt129,rt129,rt129,rt129,rt273,rt273,rt273,rt164,rt164,rt164,rt273,rt164,rt164,rt164,rt273,rt164,(89838921,3040119),rt713,rt713,rt711,rt712],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt10,rt0,rt5,rt0,rt5,rt65,rt5,rt39,rt0,rt10,rt5,rt6,rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt270,rt271,rt5,rt328,rt93,rt80] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt34,rt34,rt34,rt17,rt17,rt17,rt34,rt17,rt17,rt17,rt34,rt17,rt272,rt81,rt81,rt93,rt80],
quote90 11937 148754497309 3497980887 217376200 1179651 0 0 0 0 0 0 [rt1,rt1,rt2,rt1,rt3,rt2,rt2,(158335750,1668894),rt3,rt0,(223297826,1146191),rt0,rt8,rt3,rt1,rt3,rt0,rt8,rt6,(101928861,2661975),(53692396,5175645),rt2,(247556072,1009117),rt714,rt715] [rt130,rt130,rt130,rt130,rt130,rt130,rt130,rt130,rt274,rt274,rt274,rt131,rt131,rt131,rt274,rt131,rt131,rt131,rt274,rt131,rt131,rt716,rt716,rt714,rt715],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt0,rt0,rt3,rt1,rt1,rt0,rt0,rt39,rt6,rt1,rt15,rt5,rt0,rt15,rt1,rt3,rt6,rt5,rt1,rt270,rt271,rt0,rt0,rt93,rt80] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt34,rt34,rt10,rt17,rt17,rt17,rt34,rt17,rt17,rt17,rt6,rt17,rt272,rt81,rt81,rt93,rt80],
quote90 11937 148252713015 3435608548 214098910 1198170 0 0 0 0 0 0 [rt5,rt3,rt3,rt3,rt0,rt0,rt5,rt3,rt3,rt0,rt3,rt0,rt5,rt0,rt5,rt2,rt5,rt15,rt5,(101018931,2688369),(57617478,4813199),rt8,(247134349,1011500),rt717,rt718] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt275,rt275,rt275,rt165,rt165,rt165,rt275,rt165,rt165,rt165,rt275,rt165,(94484884,2879103),rt719,rt719,rt717,rt718],
quote90 1758 155025191008 6040582 202924386 1261313 0 0 0 0 0 0 [rt2,rt2,rt1,rt1,rt2,rt2,rt0,rt350,rt3,rt0,(246433367,1015461),rt0,rt3,rt0,rt0,rt2,rt3,rt1,rt3,(112489554,2399679),(73072268,3767584),rt1,rt1,rt720,rt721] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt276,rt276,rt276,rt166,rt166,rt166,rt276,rt166,rt166,rt166,rt276,rt166,(119828652,2246210),rt722,rt722,rt720,rt721],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt0,rt0,rt3,rt0,rt0,rt65,rt1,rt39,rt10,rt1,rt5,rt0,rt0,rt1,rt3,rt6,rt1,rt0,rt3,rt270,rt271,rt3,rt328,rt93,rt80] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt34,rt34,rt34,rt17,rt17,rt17,rt34,rt17,rt17,rt17,rt34,rt17,rt272,rt81,rt81,rt93,rt80],
quote90 11937 145749390969 4334771581 191009106 1360062 0 0 0 0 0 0 [rt5,rt8,rt0,rt2,(308754516,787297),(227667441,1121500),rt2,(139130089,1916812),rt1,rt2,rt1,rt1,rt3,rt2,rt2,rt2,rt0,rt1,rt5,(94608114,2874832),(54967382,5050768),rt1,rt1,rt723,rt724] [rt132,rt132,rt132,rt132,rt132,rt132,rt132,rt132,rt277,rt277,rt277,rt167,rt167,rt167,rt277,rt167,rt167,rt167,rt277,rt167,(90139084,3029716),rt725,rt725,rt723,rt724],
quote90 11937 149042435919 856641946 219256805 1169025 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt153,rt0,rt0,rt1,rt3,rt0,rt5,rt0,rt1,rt0,rt3,rt0,rt726,rt727,rt2,rt783,rt320,rt321] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt82,rt82,rt82,rt168,rt168,rt168,rt82,rt168,rt168,rt168,rt82,rt168,rt728,rt322,rt322,rt320,rt321],
quote90 0 148971665069 0 218794581 1171637 0 0 0 0 0 0 [rt8,rt2,rt2,rt1,rt2,rt2,rt1,rt327,rt1,rt1,rt0,rt0,rt3,rt0,rt1,rt2,rt0,rt1,rt0,(102322670,2650552),(64453784,4288783),rt2,(247738590,1008085),rt729,rt730] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt278,rt278,rt278,rt169,rt169,rt169,rt278,rt169,rt169,rt169,rt278,rt169,(105695502,2561772),rt731,rt731,rt729,rt730],
quote90 11937 147431854901 4020226241 219256805 1169025 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt153,rt0,rt5,(224441699,1139727),rt1,rt5,rt1,rt5,rt3,rt1,rt1,rt0,rt726,rt727,rt2,rt1,rt320,rt321] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt82,rt82,rt82,rt170,rt170,rt170,rt82,rt170,rt170,rt170,rt82,rt170,rt728,rt322,rt322,rt320,rt321]]
private theorem success : checkAll pk2_12_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨39126146226796376,57597141937733704,52953137897537216,65181808922673136,47785809939199608,61506496077773872,59713492607838056,67191854060610912⟩,⟨39126145903170824,54198961699994584,48528500239274592,60137463849040080,44925027853440848,57402055545112048,53462518268944432,62475693773557344⟩,⟨23319534257949816,43031972418422048,45210021861761048,52538633901037640,40525256206509304,49580277483157200,48633007753032768,54993011084535008⟩,⟨23319510825920320,40991538720659464,44994985112853352,51780034836872496,36841744322976704,48642979918983448,48632984321003272,54334671518192128⟩,⟨20267654897326752,38743604211238312,43024462555774432,49810274014621456,34043626825202984,46284858649414408,47098113623411632,52693754510766528⟩,⟨20267653251176056,38515860880130240,38473099377934208,47596938407794128,32478173823611804,45427896271652800,43803792431291360,50978446955464576⟩,⟨17544790422020872,35119869376139208,38473074764533240,45898979625159144,31538878396946548,42410401396770096,43393714506093688,49355209620812168⟩,⟨17544790261809904,35119869215928240,35857039061508228,44551590683820688,30372704238825104,41802856901506552,41407291434678416,48159148620198000⟩,⟨11666326207883308,33222281107442856,33240975613493500,42984599377459472,25325007838170332,40114729769762184,38590805574361376,46341557988147112⟩,⟨11666325416187188,30793440327063976,33240974821797380,41886725485598176,25325007046474212,38448281436478256,38590804782665256,45468232980813168⟩,⟨11666325133242260,30793440044119048,33240974538852452,41886725202653248,25325006763529284,38448281153533328,38590804499720328,45468232697868240⟩,⟨10658625396664870,28425295848138992,33240949331838092,40816273722977832,25291544994862968,36823469593470848,38590779292705968,44616716380606992⟩,⟨10658623086062270,28425293537536392,29477226365373284,35216297320292592,24207622714023468,36201380338769592,35863348186752528,42979563222352352⟩,⟨10658622937726874,15855842459563812,21949784905313484,28180466256136748,18788022714503592,27235038689635056,27500548671720700,33205775185126328⟩,⟨2268433000,7011263721468331,9674634980251066,16685896433286396,11172584590451788,18256702472164240,20847217302269856,27931335183982300⟩]
private theorem credit : claim92 pk2_12_8_8_0 mn introIndices startCap (flat92 68387902937357184) qs92 = true := by decide +kernel
private theorem amount : price pk2_12_8_8_0 lg 68387902937357184 ≤ 113598775894654530 := by decide +kernel
theorem cert : Cert pk2_12_8_8_0 vx1 113598775894654530 := approve _ lg mn tickets _ success 68387902937357184 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_12_8_8_0 113598775894654530 ≤ 117823271634207745 := by decide +kernel
end pk2_12_8_8_0_v
namespace pk2_13_0_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2308611988614,51278180211,22064886638,0],
![0,5716081898,0,0],
![0,109313389477,740841816,0],
![0,0,0,848515396],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1272651263496,398147156,0],
![46688016143552,0,189623825042,1335644106],
vx24,
vx0,
![20135171095349,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706973962972,147432658804,25872312038,531601806]
  | some i => match i.val with
    | 1 => ![339162335895,51041092743,8669967153,546762889]
    | 3 => vx39
    | 4 => ![1436494784802,54320831969,19386699033,319950399]
    | 5 => vx25
    | 7 => vx25
    | 9 => ![2214112568485,143871023208,22241634108,657328808]
    | 10 => vx25
    | 12 => ![2190191190738,143888715084,21130388643,665252368]
    | 13 => vx25
    | 15 => ![2342662260485,144360323724,25263680408,631362434]
    | 16 => ![3153358492710,154334225059,30138694961,482850491]
    | 17 => ![2044025258485,144073301638,19536084201,714398643]
    | 18 => ![2221590989485,143865484734,21437043928,654851622]
    | 23 => ![2706973962972,147432658804,25872312038,531601806]
    | 24 => ![2701267284624,147375235750,25817769034,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt771,rt5,rt0,rt668,rt463,rt618,rt464,rt0,rt1,(178843364,1460886),rt1,rt0,rt2,rt1,rt2,rt1,rt3,rt0,(81636706,3357184),(67725881,4075958),rt1,rt315,rt96,rt91] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt256,rt256,rt256,rt100,rt100,rt100,rt256,rt100,rt100,rt100,rt256,rt100,rt100,rt101,rt101,rt96,rt91],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt0,rt2,rt0,rt1,rt0,rt465,rt772,rt466,rt0,rt0,rt5,rt2,rt5,rt0,rt0,rt2,rt1,rt0,rt2,(91258367,2990925),(75882178,3622120),rt2,(249516585,998039),rt345,rt346] [rt35,rt35,rt35,rt35,rt35,rt35,rt35,rt35,rt257,rt257,rt257,rt158,rt158,rt158,rt257,rt158,rt158,rt158,rt257,rt158,(79012179,3473554),rt347,rt347,rt345,rt346],
quote90 11937 54320046280 8055033943 217718796 1177716 217718796 1177716 172826437 1510752 96087418 2831415 [rt0,rt1,rt2,rt1,rt2,rt1,rt1,(139547002,1910530),rt5,rt0,(234084247,1085241),rt1,rt0,rt0,rt3,rt0,rt0,rt1,rt0,(106852544,2534167),(88644981,3081497),rt2,rt2,rt669,rt670] [rt102,rt102,rt102,rt102,rt102,rt102,rt102,rt102,rt258,rt258,rt258,rt103,rt103,rt103,rt258,rt103,rt103,rt103,rt258,rt103,rt103,rt671,rt671,rt669,rt670],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt6,rt3,rt1,rt1,rt0,rt65,rt3,rt39,rt3,rt5,rt1,rt0,rt6,rt0,rt10,rt6,rt3,rt3,rt6,rt259,rt260,rt1,rt1,rt42,rt40] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt0,rt0,rt16,rt16,rt16,rt3,rt16,rt16,rt16,rt0,rt16,rt261,rt41,rt41,rt42,rt40],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt1,rt2,rt1,(296001220,832137),rt2,rt65,rt1,rt39,rt1,rt0,rt0,rt2,rt0,rt1,rt0,rt0,rt1,rt1,rt0,rt259,rt260,rt1,rt2,rt42,rt40] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt104,rt104,rt104,rt16,rt16,rt16,rt104,rt16,rt16,rt16,rt104,rt16,rt261,rt41,rt41,rt42,rt40],
quote90 11937 143870219373 3911888712 188488352 1380953 0 0 0 0 0 0 [rt3,rt2,rt0,rt1,(304679872,801623),(224662906,1138477),(278020377,895356),(137293984,1944479),rt0,rt2,rt3,rt0,rt0,rt2,rt8,rt5,rt2,rt1,rt2,(105993747,2554656),(86219391,3170165),rt2,rt2,rt943,rt944] [rt226,rt226,rt226,rt226,rt226,rt226,rt226,rt226,rt410,rt410,rt410,rt227,rt227,rt227,rt410,rt227,rt227,rt227,rt410,rt227,rt227,rt945,rt945,rt943,rt944],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt152,rt1,rt3,rt3,rt5,rt65,rt0,rt39,rt3,rt6,rt0,rt5,rt0,rt1,rt3,rt3,rt3,rt0,rt0,rt259,rt260,rt1,rt1,rt42,rt40] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt104,rt104,rt16,rt16,rt16,rt0,rt16,rt16,rt16,rt0,rt16,rt261,rt41,rt41,rt42,rt40],
quote90 11937 143887924706 3682929238 179071017 1458999 0 0 0 0 0 0 [rt0,rt1,rt2,rt2,rt3,(213438205,1201904),rt1,(130434444,2047841),rt0,rt1,(226474792,1128239),rt0,rt2,rt1,rt5,rt0,rt1,rt2,rt1,(103379052,2619910),(85763366,3188775),rt0,rt1,rt672,rt673] [rt105,rt105,rt105,rt105,rt105,rt105,rt105,rt105,rt287,rt287,rt287,rt106,rt106,rt106,rt287,rt106,rt106,rt106,rt287,rt106,rt106,rt674,rt674,rt672,rt673],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt3,rt3,rt5,rt1,rt0,rt3,rt0,rt39,rt5,rt0,rt3,rt5,rt1,rt6,rt0,rt10,rt3,rt3,rt0,rt259,rt260,rt5,rt0,rt42,rt40] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt6,rt3,rt10,rt16,rt16,rt16,rt6,rt16,rt16,rt16,rt6,rt16,rt261,rt41,rt41,rt42,rt40],
quote90 11937 144359526300 3585637990 170456489 1530393 0 0 0 0 0 0 [rt6,rt0,rt6,rt0,rt0,rt1,rt1,rt3,rt3,rt0,rt0,rt6,rt5,rt1,rt3,rt0,rt5,rt5,rt6,(113104444,2385008),(88670009,3080630),rt8,rt2,rt348,rt349] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt3,rt3,rt0,rt107,rt107,rt107,rt0,rt107,rt107,rt107,rt775,rt107,rt107,rt3,rt675,rt348,rt349],
quote90 2643 154333424249 13654496 202924386 1261313 0 0 0 0 0 0 [rt2,rt1,rt5,rt1,rt2,rt2,rt2,rt350,rt3,rt0,rt1,rt0,rt0,rt0,rt3,rt2,rt5,rt0,rt3,(124575067,2155022),(104124798,2599246),rt2,(264957804,941283),rt351,rt352] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt1,rt469,rt1,rt159,rt159,rt159,rt469,rt159,rt159,rt159,rt1,rt159,(108419755,2496776),rt353,rt353,rt351,rt352],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt1,rt0,rt1,rt3,rt3,rt65,rt3,rt39,rt10,rt1,rt10,rt2,rt0,rt5,rt5,rt5,rt1,rt3,rt5,rt259,rt260,rt3,rt776,rt42,rt40] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt104,rt0,rt3,rt16,rt16,rt16,rt3,rt16,rt16,rt16,rt0,rt16,rt261,rt41,rt41,rt42,rt40],
quote90 11937 143864684210 4397343531 181669787 1437462 0 0 0 0 0 0 [rt0,rt1,rt3,rt1,rt0,rt1,rt1,(132327376,2019318),rt8,rt2,rt1,rt2,rt3,rt8,rt1,rt2,rt1,rt0,rt3,(104100593,2599824),(86361957,3164347),rt1,rt1,rt676,rt677] [rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt303,rt303,rt303,rt109,rt109,rt109,rt0,rt109,rt109,rt109,rt303,rt109,rt109,rt678,rt678,rt676,rt677],
quote90 11937 147431854901 945412196 219256805 1169025 0 0 0 0 0 0 [rt1,rt2,rt2,rt2,rt2,(261336417,954016),rt1,rt153,rt1,rt1,rt2,rt3,rt0,rt3,rt0,rt2,rt3,rt2,rt0,rt679,rt680,rt1,rt1,rt174,rt175] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt1,rt160,rt160,rt51,rt51,rt51,rt1,rt51,rt51,rt51,rt160,rt51,rt681,rt176,rt176,rt174,rt175],
quote90 0 147374452577 0 202924386 1261313 0 0 0 0 0 0 [rt8,rt1,rt1,rt2,rt8,rt2,rt2,rt327,rt8,rt1,rt5,rt0,rt0,rt1,rt0,rt2,rt1,rt3,rt3,(114408183,2353904),(95506314,2848271),rt2,rt2,rt354,rt355] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt404,rt404,rt1,rt161,rt161,rt161,rt404,rt161,rt161,rt161,rt1,rt161,(99445774,2734001),rt356,rt356,rt354,rt355],
quote90 11937 147431854901 2908087761 202924386 1261313 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt2,rt0,rt1,rt153,rt0,rt1,rt2,rt0,rt3,rt0,rt5,rt0,rt1,rt0,rt1,rt679,rt680,rt0,rt1,rt174,rt175] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt160,rt1,rt160,rt51,rt51,rt51,rt160,rt51,rt51,rt51,rt1,rt51,rt681,rt176,rt176,rt174,rt175]]
private theorem success : checkAll pk2_13_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨35638583894484824,54109579605422160,49465575565225664,61694246590361584,44298247606888064,58018933745462320,56225930275526504,63704291728299360⟩,⟨35638583718226192,50711399515049952,45040938054329960,56649901664095448,41437465668496216,53914493360167424,49974956083999792,58988131588612712⟩,⟨19831971106644548,39544409267116784,41722458710455784,49051070749732376,36986737464670088,46098597658351936,45145444601727496,51505447933229736⟩,⟨19831965791279884,37503993686019024,41507440078212912,48292489802232064,33354199288336264,45155434884343008,45145439286362832,50847126483551688⟩,⟨16780129106424386,35256078420335948,39536936764872064,46322748223719088,30556101034300616,42797332858512048,43610587832509272,49206228719864168⟩,⟨16780128526860890,35028336155815156,34985574653619036,44109413683478968,28990649099296636,41940371547337632,40316267706976200,47490922231149424⟩,⟨14057284692780344,31632363646898696,34985569035292716,42411473895918624,28051372667706028,38922895667529584,39906208776853176,45867703891571648⟩,⟨14057284530169896,31632363484288248,32369533329868224,41064084952180688,26885198507185108,38315351169866568,37919785703038400,44671642888558000⟩,⟨8178841987445100,29734796887004664,29753491393055292,39497115157021264,21837523617732124,36627245549324000,35103321353923172,42854073767708928⟩,⟨8178841153112856,27305956063989652,29753490558723048,38399241222523848,21837522783399880,34960797173403932,35103320519590928,41980748717738848⟩,⟨8178841031846576,27305955942723372,29753490437456768,38399241101257568,21837522662133600,34960797052137652,35103320398324648,41980748596472568⟩,⟨7171160795038734,24937831246512852,29753484730211944,37328809121351688,21804080393236828,33336004991844708,35103314691079824,41129251778980856⟩,⟨7171160311192774,24937830762666892,25989763590503780,31728834545423092,20720159939153972,32713917563900088,32375885411883024,39492100447482848⟩,⟨7171160114098072,16927634292891466,10125399280393056,24693003432507944,15300559890874790,23747575866006248,24013085848091888,29718312361497520⟩,⟨4394602164,6644776210356057,8086492747337427,14731264563091318,9639755760156232,16357384004587242,17726244112891494,24443872357322508⟩]
private theorem credit : claim92 pk2_13_0_0_0 mn introIndices startCap (flat92 64900335982471312) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_0_0_0 lg 64900335982471312 ≤ 115042081978820575 := by decide +kernel
theorem cert : Cert pk2_13_0_0_0 vx1 115042081978820575 := approve _ lg mn tickets _ success 64900335982471312 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_13_0_0_0 115042081978820575 ≤ 118979555449930586 := by decide +kernel
end pk2_13_0_0_0_v
namespace pk2_13_12_8_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![753975032177,20926353985,11943503595,0],
vx0,
![0,95522673436,3544462728,0],
![0,0,0,1252933243],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,212953005367,6336373607,1046436693],
![29962420463013,753694913950,180045683642,0],
vx0,
![16403564483939,203554014805,0,0],
![19047388879894,152307953540,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx56
  | some i => match i.val with
    | 1 => ![339162325144,51041108255,8669967031,546763208]
    | 3 => ![738601132801,59411246451,13243075998,259539130]
    | 4 => ![914551609663,70570931743,17519896404,193422830]
    | 5 => vx10
    | 7 => vx10
    | 9 => ![1811201466977,132967194194,24377708463,672076890]
    | 10 => vx10
    | 12 => ![1791446335383,132825838805,23662600601,679915474]
    | 13 => vx10
    | 15 => ![1904720272977,133636699940,24762888245,637259104]
    | 16 => ![2601166805591,145707349760,29780347818,496946320]
    | 17 => vx10
    | 18 => ![1775597208000,132415068553,22778739703,686204150]
    | 23 => vx56
    | 24 => vx56
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(226607235,1127490),rt0,rt1,rt5,rt619,rt470,rt620,rt471,rt8,rt3,rt754,rt3,rt1,rt3,rt0,rt0,(176436348,1480834),rt0,rt1,rt755,rt756,rt2,rt1,rt289,rt173] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt182,rt182,rt182,rt56,rt56,rt56,rt182,rt56,rt56,rt56,rt182,rt56,rt56,rt290,rt290,rt289,rt173],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt0,rt1,rt1,rt784,rt0,rt472,rt5,rt473,rt1,rt1,(161811506,1629177),rt0,rt3,rt0,rt1,rt2,rt1,rt1,rt1,rt849,rt850,rt1,(237484632,1066026),rt946,rt665] [rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt198,rt198,rt198,rt86,rt86,rt86,rt198,rt86,rt86,rt86,rt198,rt86,rt852,rt947,rt947,rt946,rt665],
quote90 11937 70570144689 7704201388 265452915 939542 265452915 939542 188956942 1377069 154589520 1711702 [rt2,rt1,rt1,rt2,rt2,rt0,(252253620,985950),(124569660,2155126),rt2,rt1,(183856971,1419336),rt0,rt3,rt0,rt1,rt2,rt5,rt1,rt1,(83925270,3263788),(44208760,6313081),rt1,rt1,rt948,rt949] [rt228,rt228,rt228,rt228,rt228,rt228,rt228,rt228,rt368,rt368,rt368,rt229,rt229,rt229,rt368,rt229,rt229,rt229,rt368,rt229,rt229,rt950,rt950,rt948,rt949],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt10,rt3,rt1,rt1,rt0,rt0,rt0,rt57,rt6,rt0,(180536285,1446856),rt1,rt5,rt0,rt5,rt6,rt15,rt10,rt10,rt369,rt370,rt1,rt1,rt180,rt189] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt49,rt49,rt49,rt32,rt32,rt32,rt49,rt32,rt32,rt32,rt49,rt32,rt371,rt181,rt181,rt180,rt189],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt5,rt2,rt0,rt2,rt1,rt110,rt1,rt57,rt3,rt1,rt5,rt2,rt1,rt1,rt0,rt3,rt0,rt0,rt0,rt369,rt370,rt8,rt732,rt180,rt189] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt49,rt49,rt49,rt32,rt32,rt32,rt49,rt32,rt32,rt32,rt49,rt32,rt371,rt181,rt181,rt180,rt189],
quote90 11937 132966264395 4309522078 206590679 1240596 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt0,(246239418,1016557),rt2,(150479630,1758664),rt0,rt1,rt0,rt8,rt3,rt2,rt8,rt1,rt1,rt3,rt2,(93801541,2902786),(48901486,5695764),rt2,rt1,rt951,rt952] [rt230,rt230,rt230,rt230,rt230,rt230,rt230,rt230,rt372,rt372,rt372,rt231,rt231,rt231,rt372,rt231,rt231,rt231,rt372,rt231,rt231,rt953,rt953,rt951,rt952],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt5,rt0,rt5,rt0,rt3,rt110,rt5,rt57,rt1,rt3,rt0,rt5,rt3,rt0,rt0,rt0,rt3,rt3,rt0,rt369,rt370,rt0,rt732,rt180,rt189] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt49,rt6,rt15,rt32,rt32,rt32,rt49,rt32,rt32,rt32,rt49,rt32,rt371,rt181,rt181,rt180,rt189],
quote90 11937 132825033955 4103361352 200530441 1281153 0 0 0 0 0 0 [rt3,rt8,rt2,rt2,rt1,(239016104,1057373),rt1,(146065383,1812309),rt3,rt1,(201807008,1270573),rt3,rt1,rt0,rt0,rt1,rt0,rt2,rt0,(92118934,2961100),(48524884,5740500),rt2,(245946057,1018214),rt954,rt955] [rt232,rt232,rt232,rt232,rt232,rt232,rt232,rt232,rt373,rt373,rt373,rt233,rt233,rt233,rt373,rt233,rt233,rt233,rt373,rt233,rt233,rt956,rt956,rt954,rt955],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt5,rt0,rt1,rt0,rt0,rt0,rt3,rt57,rt10,rt1,rt5,rt3,rt1,rt6,rt0,rt5,rt15,rt3,rt0,rt369,rt370,rt0,rt0,rt180,rt189] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt49,rt49,rt49,rt32,rt32,rt32,rt49,rt32,rt32,rt32,rt49,rt32,rt371,rt181,rt181,rt180,rt189],
quote90 11937 133635900343 3998888042 209854913 1222151 0 0 0 0 0 0 [rt5,rt0,rt5,rt1,rt0,rt0,rt3,(152857282,1731496),rt0,rt3,rt0,rt3,rt15,rt0,rt3,rt0,rt3,rt5,rt10,(94707846,2871431),(50684291,5489858),rt2,(247145935,1011434),rt957,(138639651,1924202)] [rt234,rt234,rt234,rt234,rt234,rt234,rt234,rt234,rt5,rt5,rt504,rt294,rt294,rt294,rt504,rt294,rt294,rt294,rt504,rt294,(83115393,3296839),rt958,rt958,rt957,(138639651,1924202)],
quote90 11937 145706555742 359562428 252375752 985521 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,rt0,rt1,rt0,rt914,rt1,rt0,rt0,rt0,rt3,rt5,rt3,rt2,rt1,rt0,rt0,(106513632,2542253),(63961065,4323492),rt2,rt1,rt959,rt960] [rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt411,rt411,rt411,rt295,rt295,rt295,rt411,rt295,rt295,rt295,rt411,rt295,(104887509,2581049),rt961,rt961,rt959,rt960],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt1,rt3,rt5,rt1,rt1,rt110,rt3,rt57,rt6,rt3,rt3,rt1,rt1,rt0,rt1,rt6,rt0,rt3,rt3,rt369,rt370,rt3,rt732,rt180,rt189] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt49,rt49,rt49,rt32,rt32,rt32,rt49,rt32,rt32,rt32,rt49,rt32,rt371,rt181,rt181,rt180,rt189],
quote90 11937 132414209251 4777497389 193040091 1343230 0 0 0 0 0 0 [rt3,rt2,rt0,rt1,rt2,(230088211,1107821),rt2,(140609448,1894521),rt1,rt1,rt0,rt1,rt1,rt2,rt2,rt0,rt0,rt0,rt1,(90039260,3033176),(48222742,5776391),rt2,(244982195,1023661),rt962,rt963] [rt235,rt235,rt235,rt235,rt235,rt235,rt235,rt235,rt374,rt374,rt374,rt296,rt296,rt296,rt374,rt296,rt296,rt296,rt374,rt296,(79078786,3470392),rt964,rt964,rt962,rt963],
quote90 11937 135225714690 1618176933 201793583 1270685 0 0 0 0 0 0 [rt1,rt8,rt1,rt8,rt1,rt193,rt2,rt112,rt2,rt1,rt0,rt3,rt1,rt3,rt1,rt8,rt3,rt0,rt0,rt733,rt734,rt2,rt965,rt323,rt324] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt84,rt84,rt84,rt55,rt55,rt55,rt84,rt55,rt55,rt55,rt84,rt55,rt735,rt325,rt325,rt323,rt324],
quote90 10181 135225714690 221058815 201793583 1270685 0 0 0 0 0 0 [rt2,rt1,rt1,rt2,(326186959,726005),rt193,rt2,rt112,rt2,rt5,rt0,rt0,rt3,rt8,rt3,rt1,rt0,rt0,rt0,rt733,rt734,rt2,rt965,rt323,rt324] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt84,rt84,rt84,rt55,rt55,rt55,rt84,rt55,rt55,rt55,rt84,rt55,rt735,rt325,rt325,rt323,rt324],
quote90 11937 135225714690 3423342253 201793583 1270685 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,rt2,rt1,rt2,rt112,rt2,rt1,(202575311,1264206),rt0,rt1,rt0,rt1,rt2,rt0,rt1,rt1,rt733,rt734,rt2,rt965,rt323,rt324] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt84,rt84,rt84,rt55,rt55,rt55,rt84,rt55,rt55,rt55,rt84,rt55,rt735,rt325,rt325,rt323,rt324]]
private theorem success : checkAll pk2_13_12_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨29661500202901128,48132495913838456,43488491873641968,55717162898777888,38321163915304368,52041850053878624,50248846583942808,57727208036715664⟩,⟨29661499956487712,44734315753311472,39063854292591480,50672817902356968,35460381906757736,47937409598428944,43997872322261312,53011047826874248⟩,⟨16932763989439384,35666943318150648,35745376137557172,43073988176833760,32333142056332348,41017169299841072,39168362028828880,45528365360331120⟩,⟨16932762179014416,33727789612297672,35646173956606492,42315410734273144,29247236974539832,40118294494035376,39168360218403912,44870047415592760⟩,⟨14144775507496300,31591433905052440,33944952779951544,40569286219488568,26732234445447340,38006493041376720,37825470119829072,43338359538362008⟩,⟨14144763817308924,31591422214865064,29984905635273124,38773704066413968,25301829694129168,37277497358425224,34967958378913960,41874443812145344⟩,⟨11644490401653172,28344620647740896,29984903725093260,37138118591694440,24443591947270820,34533130640611024,34584644719223260,40323689972355376⟩,⟨11644490241573980,28344620487661704,27692351899584056,36038931188621056,23376999991723488,34017421314459324,32848291207394516,39303125003542560⟩,⟨6186602876848202,27168328423008596,25399798083585096,34729495101692116,18778661368799316,32583751529144240,30324700421777744,37726572149262808⟩,⟨6186602291995994,24804189748448176,25399797498732888,33678261050010948,18778660783947108,31028247827633444,30324699836925536,36892557848637640⟩,⟨6186601999418314,24804189455870496,25399797206155208,33678260757433268,18778660491369428,31028247535055764,30324699544347856,36892557556059960⟩,⟨5529647874201433,22499152877391060,25399795265141280,32653306186261100,18776869658415492,29511630055299720,30324697603333928,36079392242167392⟩,⟨5529640954693769,22499145957883396,22088097113810308,29246843992048288,17795587051188268,28992180381872900,27932500427880880,34686697705620792⟩,⟨5529640822757725,11787171628852834,15464714518227648,22010139050472712,12889208480654424,20865435125396892,20512526774451732,26153693063270632⟩,⟨2276100164,6305622465473103,6955933455698242,13261553645071180,8138607899434416,14511281698490810,15094539079032494,21467212878088888⟩]
private theorem credit : claim92 pk2_13_12_8_0 mn introIndices startCap (flat92 58923257194274480) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_12_8_0 lg 58923257194274480 ≤ 102206364018081016 := by decide +kernel
theorem cert : Cert pk2_13_12_8_0 vx1 102206364018081016 := approve _ lg mn tickets _ success 58923257194274480 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_13_12_8_0 102206364018081016 ≤ 106143837489191027 := by decide +kernel
end pk2_13_12_8_0_v
namespace pk2_13_13_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1548770304503,40220659880,17731615442,0],
vx0,
![0,0,613085179,0],
![0,112781341766,0,1041737277],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,52142120735,389202887,1110411934],
![30840898382601,1233814792700,194653324199,0],
![36996496956918,0,0,0],
vx24,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2079830114385,135226508722,23811651342,580764497]
  | some i => match i.val with
    | 1 => ![339162325144,51041113982,8669967154,546762984]
    | 3 => ![738601137007,59411246451,13243075954,259539130]
    | 4 => ![911882624441,70425029464,18017505574,194005345]
    | 5 => vx2
    | 7 => vx2
    | 9 => ![1812563312896,132296477532,24508522093,671536524]
    | 10 => vx2
    | 12 => ![1822173519657,132353871536,21062849073,667723452]
    | 13 => vx2
    | 15 => ![1904719785360,133046682908,24787907458,637259330]
    | 16 => ![2601166651387,145707349760,29780347158,512561797]
    | 17 => vx2
    | 18 => ![1806514076605,132260368786,20879784763,673936870]
    | 23 => ![2079830114385,135226508722,23811651342,580764497]
    | 24 => ![2079830114385,135226512572,23811651342,580764497]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt909,rt3,(171672133,1520318),rt3,rt470,rt620,rt471,rt5,rt2,rt821,rt0,rt5,rt2,(245248433,1022156),rt1,rt0,rt1,rt1,rt822,rt823,rt2,rt315,rt96,rt91] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt196,rt196,rt196,rt68,rt68,rt68,rt196,rt68,rt68,rt68,rt196,rt68,rt68,rt101,rt101,rt96,rt91],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt0,rt0,rt3,rt0,rt3,rt472,rt0,rt473,rt1,rt3,rt0,rt1,rt3,rt0,rt0,rt8,rt0,rt5,rt0,(80583892,3400149),(56006167,4955437),rt2,(250044287,995057),rt682,rt683] [rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt301,rt301,rt301,rt154,rt154,rt154,rt301,rt154,rt154,rt154,rt301,rt154,(69806100,3946398),rt684,rt684,rt682,rt683],
quote90 11937 70424243707 7707351327 250671290 991514 266632341 935396 188405497 1381639 154138371 1716857 [rt8,rt1,rt1,rt1,rt2,(208867638,1227730),rt1,(127641320,2096113),rt8,rt0,(201147400,1276040),rt0,rt3,rt0,rt3,rt2,rt2,rt3,rt3,(91817843,2971535),(59309535,4672394),rt1,rt1,(149562168,1769148),(144498036,1835926)] [rt505,rt505,rt505,rt505,rt505,rt505,rt505,rt505,rt5,(157605928,1677234),(157605928,1677234),rt506,rt506,rt506,rt3,rt506,rt506,rt506,(157605928,1677234),rt506,rt506,(149562239,1769147),(149562239,1769147),(149562168,1769148),(144498036,1835926)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt10,rt0,rt1,rt3,rt5,rt0,rt5,rt57,rt5,rt1,rt0,rt0,rt5,rt0,rt10,rt10,rt6,rt6,rt6,rt357,rt358,rt0,rt691,rt3,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt66,rt3,rt66,rt30,rt30,rt30,rt66,rt30,rt30,rt30,rt3,rt30,rt359,rt77,rt77,rt3,rt92],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt1,(315098014,764993),rt0,rt2,rt2,rt110,rt1,rt57,rt3,rt1,rt0,rt2,rt3,rt8,rt1,rt0,rt0,rt0,rt0,rt357,rt358,rt8,rt1,rt97,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt66,rt66,rt66,rt30,rt30,rt30,rt66,rt30,rt30,rt30,rt66,rt30,rt359,rt77,rt77,rt97,rt92],
quote90 11937 132295694275 4333975687 207699265 1234332 0 0 0 0 0 0 [rt1,rt0,rt1,rt2,rt1,rt966,rt1,rt685,rt0,rt2,rt3,rt2,rt0,rt2,rt2,rt1,rt1,rt1,rt8,(100831065,2693818),(64079104,4315177),rt2,rt1,rt686,rt687] [rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt360,rt360,rt360,rt214,rt214,rt214,rt360,rt214,rt214,rt214,rt360,rt214,rt214,rt688,rt688,rt686,rt687],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt3,rt5,rt5,rt0,rt3,rt110,rt3,rt57,rt3,rt3,(195261719,1324818),rt3,rt3,rt0,rt0,rt0,rt3,rt3,rt0,rt357,rt358,rt0,rt2,rt97,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt6,rt5,rt6,rt30,rt30,rt30,rt5,rt30,rt30,rt30,rt6,rt30,rt359,rt77,rt77,rt97,rt92],
quote90 11937 132353077858 4121297486 178498648 1463743 0 0 0 0 0 0 [rt0,rt2,rt8,rt2,rt1,(212755987,1205759),(263285564,947163),(130017533,2054123),rt1,rt0,(203131661,1260142),rt0,rt1,rt3,rt5,rt0,rt3,(325682161,727780),rt1,(92723599,2940144),(64262310,4302271),rt2,rt1,rt910,rt911] [rt215,rt215,rt215,rt215,rt215,rt215,rt215,rt215,rt361,rt361,rt361,rt216,rt216,rt216,rt361,rt216,rt216,rt216,rt361,rt216,rt216,rt912,rt912,rt910,rt911],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt3,rt1,rt1,rt0,rt1,rt5,rt0,rt57,rt6,rt0,rt15,rt10,rt0,rt15,rt1,rt10,rt15,rt0,rt1,rt357,rt358,rt1,rt1,rt97,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt66,rt3,rt66,rt30,rt30,rt30,rt66,rt30,rt30,rt30,rt66,rt30,rt359,rt77,rt77,rt97,rt92],
quote90 11937 133045887317 4021625026 202924386 1261313 0 0 0 0 0 0 [rt6,rt0,rt5,rt0,rt1,rt1,rt0,rt3,rt0,rt1,rt0,rt0,rt5,rt0,rt0,rt3,rt3,rt15,rt10,(101488443,2674750),(65835939,4193668),rt2,rt2,rt689,rt690] [rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt3,rt0,(174948838,1493162),rt217,rt217,rt217,(174948838,1493162),rt217,rt217,rt217,rt0,rt217,rt217,rt913,rt913,rt689,rt690],
quote90 11937 145706555742 359562428 250671290 991514 0 0 0 0 0 0 [rt1,rt1,rt3,rt2,rt2,rt1,rt2,rt914,rt2,rt0,rt3,rt0,rt1,rt0,rt0,rt2,rt1,rt3,rt3,(113235360,2381885),(79112721,3468782),rt1,rt1,rt915,rt916] [rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt71,(200236945,1283585),(118696341,2267964),rt0,rt288,rt288,rt288,rt1,rt288,rt288,rt288,(210229834,1220033),rt288,(98606114,2758356),rt917,rt917,rt915,rt916],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt1,rt0,rt1,rt1,rt1,rt110,rt0,rt57,rt6,rt5,rt10,rt0,rt1,rt3,rt0,rt5,rt0,rt0,rt0,rt357,rt358,rt1,rt691,rt97,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt66,rt66,rt3,rt30,rt30,rt30,rt66,rt30,rt30,rt30,rt66,rt30,rt359,rt77,rt77,rt97,rt92],
quote90 11937 132259574173 4782631248 176947256 1476600 0 0 0 0 0 0 [rt3,rt2,rt0,rt2,rt2,(210906852,1216207),rt2,(128887507,2072171),rt2,rt2,(202188030,1267416),rt2,rt3,rt2,rt2,rt3,rt0,rt0,rt1,(92292860,2955072),(63963785,4323300),rt2,rt2,rt918,rt919] [rt218,rt218,rt218,rt218,rt218,rt218,rt218,rt218,rt362,rt362,rt362,rt219,rt219,rt219,rt362,rt219,rt219,rt219,rt362,rt219,rt219,rt920,rt920,rt918,rt919],
quote90 11937 135225714690 1618176933 201793583 1270685 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt2,rt193,rt1,rt112,rt1,rt0,rt0,rt0,rt0,rt5,rt0,rt2,rt1,rt3,rt0,rt692,rt693,rt8,rt2,rt186,rt187] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt3,rt3,rt3,rt52,rt52,rt52,rt0,rt52,rt52,rt52,rt194,rt52,rt694,rt188,rt188,rt186,rt187],
quote90 10181 135225714690 221058815 201793583 1270685 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,rt2,rt193,rt695,rt112,rt2,rt1,rt5,rt3,rt0,rt1,rt0,rt1,rt0,rt3,rt0,rt692,rt693,rt2,rt2,rt186,rt187] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt194,rt194,rt194,rt52,rt52,rt52,rt194,rt52,rt52,rt52,rt194,rt52,rt694,rt188,rt188,rt186,rt187],
quote90 11937 135225714690 2702708722 201793583 1270685 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,rt2,rt193,rt695,rt112,rt2,rt3,(217300745,1180078),rt5,rt3,rt0,rt3,rt2,rt0,rt0,rt3,rt692,rt693,rt1,rt2,rt186,rt187] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt0,rt0,rt0,rt52,rt52,rt52,rt0,rt52,rt52,rt52,rt194,rt52,rt694,rt188,rt188,rt186,rt187]]
private theorem success : checkAll pk2_13_13_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨27965102272088636,46436097983025960,41792093942829480,54020764967965408,36624765984491872,50345452123066128,48552448653130320,56030810105903168⟩,⟨27965102016404980,43037917813228736,37367456352508752,48976419962274240,33763983966675004,46241011658346208,42301474382178584,51314649886791504⟩,⟨23862442455618792,32974578239092900,34048976969322216,41377589008598808,30597075484185276,39325350125404184,37471962860593920,43831966192096160⟩,⟨15236362029443648,32031389462726908,33949773807035720,40619010584702384,27550836824969068,38421894344464608,37471960068833144,43173647266021992⟩,⟨12448374318778172,29895032716334320,32248551591233416,38872885030770440,25035833256729212,36310091852658592,36129068931110936,41641958349643872⟩,⟨12448373488277004,29895031885833152,28288515306241200,37077313737382048,23605439365097244,35581107029393304,33271568049882040,40178053483113424⟩,⟨9948099027098920,26648229273186644,28288512350539004,35441727217140192,22747200572716568,32836739266056768,32888253344669008,38627298597801120⟩,⟨9948098865371860,26648229111459584,25995960523381936,34342539812418940,21680608615521368,32321029938257196,31151899831192400,37606733627340440⟩,⟨4490210285606175,25471935831766560,23703405492343060,33033102510450088,17082268777557288,30887358937902200,28628307830535716,36030179558020776⟩,⟨4490209781224251,23107797237676424,23703404987961136,31981868539239204,17082268273175364,29331855316861692,28628307326153792,35196165337865892⟩,⟨4490209665576071,23107797122028244,23703404872312956,31981868423591024,17082268157527184,29331855201213512,28628307210505612,35196165222217712⟩,⟨3833254500328657,20802759503518280,23703401891268500,30956912812388328,17080476284542714,27815236681426940,28628304229461156,34382998868294616⟩,⟨3833254338424813,20802759341614436,20391710497541348,27550457375779336,16099200434919310,27295793765603936,26236113811611928,32990311089351836⟩,⟨1916836012,11138939932875706,13768327899869780,20313752432114848,11192821862296560,19169048507039020,18816140156093868,24457306444912768⟩,⟨1809079804,6097773556255939,6199746422100854,12297518169276988,7406256289152560,13571081646012152,13606000902173610,19770826259033200⟩]
private theorem credit : claim92 pk2_13_13_0_0 mn introIndices startCap (flat92 57226859427109120) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_13_0_0 lg 57226859427109120 ≤ 104378187356055689 := by decide +kernel
theorem cert : Cert pk2_13_13_0_0 vx1 104378187356055689 := approve _ lg mn tickets _ success 57226859427109120 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_13_13_0_0 104378187356055689 ≤ 108166660778415756 := by decide +kernel
end pk2_13_13_0_0_v
namespace pk2_13_13_12_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![858389821530,36075768668,12952069680,0],
![0,0,467977469,0],
vx0,
![0,105328359122,0,1466105562],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,250624346941,267293517,146191221],
![30477055223699,701350147479,188281319680,685585669],
vx0,
![35077179968318,345580292871,0,1268],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx40
  | some i => match i.val with
    | 1 => ![339162332107,51041099754,8669967027,546762934]
    | 3 => ![693339279802,59411799342,14014070839,259534836]
    | 4 => ![594651716802,55292408863,12524991638,305435323]
    | 5 => vx11
    | 7 => vx11
    | 9 => ![1387678215574,118380345744,21126236339,665067500]
    | 10 => vx11
    | 12 => ![1411822016453,118836514918,21497582874,652442010]
    | 13 => vx11
    | 15 => ![1501512141878,121000169884,22934256239,612627364]
    | 16 => ![1955037902453,135334493252,29585367078,499534296]
    | 17 => vx11
    | 18 => ![1383724154518,118305673662,20878747875,667135400]
    | 23 => vx41
    | 24 => vx41
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,(181156843,1441713),rt1,rt5,rt781,rt476,rt477,rt478,rt0,(249007780,1000914),rt878,rt3,rt0,rt3,rt1,rt1,rt879,rt1,rt1,rt880,rt881,rt0,rt778,rt289,rt173] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt199,rt199,rt199,rt69,rt69,rt69,rt199,rt69,rt69,rt69,rt199,rt69,rt69,rt290,rt290,rt289,rt173],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt1,rt2,rt0,(251148897,989835),rt0,rt479,rt0,rt480,rt3,rt0,(154617890,1711377),rt2,rt0,rt1,rt0,rt3,(197341264,1307584),rt1,rt0,(70578490,3903801),(37306332,7506889),rt2,(238325411,1061276),rt922,rt923] [rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt302,rt302,rt302,rt156,rt156,rt156,rt302,rt156,rt156,rt156,rt302,rt156,(61177347,4524634),rt924,rt924,rt922,rt923],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt2,rt1,rt1,rt1,rt782,rt481,rt482,rt483,rt1,rt1,(146942226,1799097),rt2,rt3,rt2,rt3,rt1,(187544693,1388773),rt0,rt3,(67074775,4116511),(35424989,7912044),rt2,(236701552,1070451),rt925,rt926] [rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt363,rt363,rt363,rt291,rt291,rt291,rt363,rt291,rt291,rt291,rt363,rt291,(58092199,4771293),rt927,rt927,rt925,rt926],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt10,rt3,rt3,rt1,rt1,rt95,rt3,rt58,rt3,rt3,rt928,rt1,rt6,rt3,rt5,rt10,rt5,rt15,rt6,rt364,rt365,rt2,rt696,rt177,rt178] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt59,rt59,rt59,rt31,rt31,rt31,rt59,rt31,rt31,rt31,rt59,rt31,rt366,rt179,rt179,rt177,rt178],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt3,rt2,rt0,rt1,rt1,rt95,rt407,rt58,rt0,rt0,rt3,rt1,rt0,rt0,rt1,rt1,rt1,rt3,rt1,rt364,rt365,rt2,rt696,rt177,rt178] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt59,rt59,rt59,rt31,rt31,rt31,rt59,rt31,rt31,rt31,rt59,rt31,rt366,rt179,rt179,rt177,rt178],
quote90 11937 118379564233 4841453720 169229049 1544419 0 0 0 0 0 0 [rt0,rt8,rt0,rt1,rt0,(213396259,1202141),rt1,(130408811,2048227),rt0,rt0,rt3,rt0,rt0,rt0,rt1,rt3,rt1,rt0,rt2,(81285325,3371524),(42818133,6523620),rt1,(243287685,1033236),rt929,rt930] [rt220,rt220,rt220,rt220,rt220,rt220,rt220,rt220,rt367,rt367,rt367,rt221,rt221,rt221,rt367,rt221,rt221,rt221,rt367,rt221,rt221,rt931,rt931,rt929,rt930],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt10,rt5,rt5,rt0,rt3,rt95,rt3,rt58,rt1,rt6,rt928,rt15,rt3,rt3,rt1,rt0,rt5,rt0,rt0,rt364,rt365,rt3,rt1,rt177,rt178] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt5,rt6,rt31,rt31,rt31,rt59,rt31,rt31,rt31,rt5,rt31,rt366,rt179,rt179,rt177,rt178],
quote90 11937 118835590547 4635013647 172173387 1516164 0 0 0 0 0 0 [rt1,rt2,rt8,rt2,rt0,rt1,rt2,(132701074,2013687),rt0,rt0,(179987744,1451402),rt1,rt2,rt3,rt0,rt1,rt0,rt2,rt0,(82159082,3335866),(43278396,6452821),rt2,(243692643,1030947),rt932,rt933] [rt222,rt222,rt222,rt222,rt222,rt222,rt222,rt222,rt3,rt3,rt5,rt223,rt223,rt223,rt621,rt223,rt223,rt223,rt621,rt223,rt223,rt934,rt934,rt932,rt933],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt1,rt0,rt0,rt3,rt0,rt3,rt1,rt58,rt6,rt0,rt5,rt5,rt1,rt6,rt0,rt15,rt5,rt1,rt0,rt364,rt365,rt3,rt0,rt177,rt178] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt59,rt59,rt59,rt31,rt31,rt31,rt59,rt31,rt31,rt31,rt59,rt31,rt366,rt179,rt179,rt177,rt178],
quote90 11937 120999376373 4485854318 183111233 1425516 0 0 0 0 0 0 [rt15,rt1,rt6,rt0,rt1,rt3,rt0,rt697,rt3,rt1,rt3,rt5,rt5,rt2,rt152,rt1,rt6,rt10,rt6,(85539491,3197912),(44988217,6202677),rt2,(245259353,1022095),rt935,rt936] [rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt405,rt405,rt405,rt224,rt224,rt224,rt405,rt224,rt224,rt224,rt405,rt224,rt224,rt937,rt937,rt935,rt936],
quote90 11937 135333703000 978254713 238419233 1060745 0 0 0 0 0 0 [rt1,rt2,rt2,rt8,rt1,rt0,rt2,(182625670,1429540),rt0,rt3,rt0,rt2,rt3,rt8,rt3,rt0,rt3,rt0,rt1,(101189163,2683431),(53634045,5181360),rt1,rt2,rt938,rt939] [rt225,rt225,rt225,rt225,rt225,rt225,rt225,rt225,rt406,rt406,rt406,rt292,rt292,rt292,rt406,rt292,rt292,rt292,rt406,rt292,(87952592,3105493),rt940,rt940,rt938,rt939],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt3,rt95,rt1,rt58,rt3,rt0,rt3,rt1,rt0,rt0,rt3,rt6,rt0,rt0,rt3,rt364,rt365,rt0,rt696,rt177,rt178] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt59,rt59,rt59,rt31,rt31,rt31,rt59,rt31,rt31,rt31,rt59,rt31,rt366,rt179,rt179,rt177,rt178],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt1,rt8,rt1,rt2,(286010200,867264),rt967,(260984301,955254),rt622,rt3,rt8,rt0,rt1,rt0,rt0,rt2,rt0,rt1,rt3,(303529105,805669),(80703000,3395289),(42742754,6535215),rt0,rt1,(142394294,1867626),(138078103,1932664)] [rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt785,rt785,rt785,rt623,rt623,rt623,rt785,rt623,rt623,rt623,rt785,rt623,(70092345,3930355),(142394365,1867625),(142394365,1867625),(142394294,1867626),(138078103,1932664)],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt2,rt1,rt2,rt1,rt2,rt304,rt1,rt113,rt1,rt0,rt0,rt0,rt5,rt2,rt0,rt0,rt1,rt1,rt3,rt698,rt699,rt1,(246216159,1016688),rt316,rt317] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt78,rt78,rt78,rt53,rt53,rt53,rt78,rt53,rt53,rt53,rt78,rt53,rt700,rt318,rt318,rt316,rt317],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt2,rt304,(297645534,826355),rt113,rt0,rt8,rt0,rt8,rt0,rt1,rt0,rt1,rt0,rt5,rt0,rt698,rt699,rt2,(246216159,1016688),rt316,rt317] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt78,rt78,rt78,rt53,rt53,rt53,rt78,rt53,rt53,rt53,rt78,rt53,rt700,rt318,rt318,rt316,rt317],
quote90 11937 122988577743 3282310445 192451227 1348110 0 0 0 0 0 0 [rt1,rt8,rt0,rt2,rt1,rt304,rt1,rt113,rt0,rt3,(191915909,1352547),rt1,rt5,rt2,rt0,rt3,rt0,rt1,rt3,rt698,rt699,rt2,rt1,rt316,rt317] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt78,rt78,rt78,rt53,rt53,rt53,rt78,rt53,rt53,rt53,rt78,rt53,rt700,rt318,rt318,rt316,rt317]]
private theorem success : checkAll pk2_13_13_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22954301476732480,41425297187669808,36781293147473320,49009964172609248,31613965189135720,45334651327709976,43541647857774168,51020009310547016⟩,⟨22954300776606504,38027116573430264,32356655112710276,43965618722475760,28753182726876592,41230210418547736,37290673142380104,46303848646993032⟩,⟨21264036375391436,29749819406556336,29038176619176588,36366788658453184,26619038024393400,34383016899540408,32461162510448300,38821165841950544⟩,⟨13977953779400632,28871463793872016,29038173986911092,35608210394052044,24819989523033976,33579374348619344,32461159878182804,38162847075371656⟩,⟨11511634412512240,26976983176811652,27669060232385724,34063806334912472,22650117708368116,31905145601555176,31336939697830604,36687406456125872⟩,⟨11511634285294180,26976983049593592,24437574941192968,32646441576074248,21384380842984616,31345127016979896,29012984237319260,35380441364593744⟩,⟨9056254160595330,24098899680539460,24437572171773028,31118779769221252,20503955796467420,29076631776675084,28661026906658836,33958795419054412⟩,⟨9056253334791206,24098898854735336,22514906594571692,30241293932331900,19549979834340616,28661819942859660,27214185058955024,33089588287484472⟩,⟨4089250476081319,23454924471090404,20592238827003808,29170493132005548,15380935341622900,27550808559401752,25043269421286700,31745212185685668⟩,⟨4089249860125675,21272876081049232,20592238211048164,28203928650697600,15380934725667256,26179554623133000,25043268805331056,30990063089234364⟩,⟨4089249414891939,21272875635815496,20592237765814428,28203928205463864,15380934280433520,26179554177899264,25043268360097320,30990062644000628⟩,⟨3829165147919832,19145376174725560,20374082849094364,27261525555388820,15380931399076976,24842579309237432,25043265478740776,30253789994160816⟩,⟨3829163585557580,19145374612363308,17616595003203024,24562465609373016,14525243447740120,24420562699874304,23002039354960620,29096876461738840⟩,⟨2535456703710033,12874606750890200,6731384152138419,18181053669817416,10246811199470256,17371373452392204,16607441266304544,21737583194788964⟩,⟨1124273744,5844023152911182,5280042979445271,11124065008082708,6512171934611684,12423247559522786,11792213789783210,17703289414694312⟩]
private theorem credit : claim92 pk2_13_13_12_0 mn introIndices startCap (flat92 52216055181145312) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_13_12_0 lg 52216055181145312 ≤ 93253630195677989 := by decide +kernel
theorem cert : Cert pk2_13_13_12_0 vx1 93253630195677989 := approve _ lg mn tickets _ success 52216055181145312 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_13_13_12_0 93253630195677989 ≤ 97042103618038056 := by decide +kernel
end pk2_13_13_12_0_v
namespace pk2_13_13_5_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1621892371362,46536406661,16430796142,0],
vx0,
vx0,
![0,135679133063,0,1242687393],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,933338079816,0,908336038],
![68009549427185,0,197055068338,0],
vx0,
![0,194266164256,0,0],
![0,129139131286,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx8
  | some i => match i.val with
    | 1 => ![339162323400,51041105711,8669967155,546762934]
    | 3 => ![693339279802,59411799342,14014070245,259534836]
    | 4 => ![594651716802,55292408863,12524991377,305435323]
    | 5 => ![1294739629453,116673288390,19536075546,714398350]
    | 7 => vx57
    | 9 => ![1370957693798,118064623372,22986985550,673811440]
    | 10 => vx57
    | 12 => ![1413776687453,118873306138,21332201705,651420038]
    | 13 => ![1294739629453,116673288390,19536075546,714398350]
    | 15 => ![1501512127470,121000169884,22934256210,612627364]
    | 16 => ![1956567858453,135393372024,29522269594,515510505]
    | 17 => vx57
    | 18 => ![1383724172798,118305673662,20878747871,667135400]
    | 23 => vx8
    | 24 => vx8
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt3,rt0,rt921,rt6,rt476,rt477,rt478,rt0,rt2,(142590291,1864673),rt0,rt1,rt1,(228615860,1116140),rt1,rt0,rt0,rt1,(65088245,4244088),(45109551,6185491),rt8,rt315,rt96,rt91] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt451,rt451,rt451,rt201,rt201,rt201,rt451,rt201,rt201,rt201,rt451,rt201,rt201,rt101,rt101,rt96,rt91],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt5,rt2,rt5,rt1,rt0,rt479,rt3,rt480,rt1,rt0,(170137215,1534041),rt2,rt0,rt2,rt1,rt0,rt1,rt0,rt5,(77662605,3537612),(51861436,5362591),rt1,(250885066,990762),rt486,rt487] [rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt786,rt786,rt786,rt507,rt507,rt507,rt786,rt507,rt507,rt507,rt786,rt507,rt507,rt488,rt488,rt486,rt487],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt1,rt968,rt2,rt1,rt1,rt481,rt482,rt483,rt3,rt3,(162461550,1621749),rt2,rt1,rt2,rt5,rt5,rt0,rt0,rt0,(74158890,3708230),(49980094,5567638),rt2,rt1,rt489,rt490] [rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt787,rt787,rt787,rt508,rt508,rt508,rt787,rt508,rt508,rt508,rt787,rt508,rt508,rt491,rt491,rt489,rt490],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt10,rt3,rt3,rt1,rt0,rt0,rt0,rt58,rt10,rt3,(185396208,1406579),rt1,rt6,rt1,rt5,rt10,rt6,rt6,rt6,rt788,rt789,rt1,rt704,rt3,rt60] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt279,rt279,rt62,rt62,rt62,rt279,rt62,rt62,rt62,rt279,rt62,rt62,rt61,rt61,rt3,rt60],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt0,rt2,rt3,rt2,rt2,rt0,rt407,rt58,rt0,rt0,rt3,rt2,rt0,rt0,rt1,rt3,rt0,rt0,rt1,rt788,rt789,rt2,rt704,rt79,rt60] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt279,rt279,rt279,rt62,rt62,rt62,rt279,rt62,rt62,rt62,rt279,rt62,rt62,rt61,rt61,rt79,rt60],
quote90 11937 118063744983 4852970667 167189960 1567719 0 0 0 0 0 0 [rt0,rt2,rt0,rt1,rt2,rt1,rt2,(141894916,1875151),rt2,rt0,rt1,rt0,rt0,rt3,rt1,rt0,rt2,rt1,rt1,(92747673,2939310),(57054484,4862897),rt2,rt2,rt969,rt970] [rt236,rt236,rt236,rt236,rt236,rt236,rt236,rt236,rt790,rt790,rt790,rt509,rt509,rt509,rt790,rt509,rt509,rt509,rt790,rt509,rt509,rt971,rt971,rt969,rt970],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt5,rt3,rt6,rt3,rt0,rt95,rt0,rt58,rt3,rt6,rt0,rt15,rt1,rt0,rt1,rt5,rt3,rt3,rt3,rt788,rt789,rt0,rt2,rt79,rt60] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt6,rt6,rt62,rt62,rt62,rt6,rt62,rt62,rt62,rt5,rt62,rt62,rt61,rt61,rt79,rt60],
quote90 11937 118872510904 4633610532 172411763 1514188 0 0 0 0 0 0 [rt3,rt2,rt2,rt2,rt3,rt791,rt1,rt701,rt1,rt0,(194654587,1329850),rt3,(322760600,738052),rt0,rt3,rt1,rt0,rt2,rt3,(88854064,3074251),(57870764,4790840),rt2,rt2,rt493,rt494] [rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt3,rt972,rt972,rt510,rt510,rt510,rt972,rt510,rt510,rt510,rt972,rt510,rt510,rt495,rt495,rt493,rt494],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt5,rt0,rt0,rt0,rt1,rt0,rt0,rt58,rt5,rt1,rt5,rt3,rt0,rt6,rt1,rt10,rt3,rt0,rt3,rt788,rt789,rt0,rt3,rt3,rt60] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt279,rt279,rt279,rt62,rt62,rt62,rt3,rt62,rt62,rt62,rt279,rt62,rt62,rt61,rt61,rt3,rt60],
quote90 11937 120999376373 4485854318 183111233 1425516 0 0 0 0 0 0 [rt5,rt0,rt15,rt3,rt1,rt0,rt5,rt697,rt3,rt1,rt3,rt1,rt5,rt3,rt3,rt3,rt5,rt5,rt5,(92623606,2943610),(59543321,4653899),rt1,rt2,rt496,rt497] [rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,(174181580,1499521),rt0,rt3,rt511,rt511,rt511,rt0,rt511,rt511,rt511,rt3,rt511,rt511,rt702,rt702,rt496,rt497],
quote90 11937 135392576966 974743156 238605832 1059691 0 0 0 0 0 0 [rt2,rt8,rt1,rt2,rt2,rt0,rt1,rt703,rt3,rt1,rt0,rt2,rt0,rt1,rt0,rt3,rt0,rt3,rt3,(108124814,2503813),(68218319,4045288),rt2,rt2,rt498,rt499] [rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt1,(203332082,1259009),(203332082,1259009),rt512,rt512,rt512,(203332082,1259009),rt512,rt512,rt512,rt1,rt512,rt512,rt500,rt500,rt498,rt499],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt3,rt0,rt0,rt0,rt1,rt95,rt3,rt58,rt3,rt5,rt5,rt0,rt0,rt0,rt5,rt5,rt0,rt0,rt2,rt788,rt789,rt1,rt704,rt79,rt60] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt279,rt6,rt62,rt62,rt62,rt279,rt62,rt62,rt62,rt5,rt62,rt62,rt61,rt61,rt79,rt60],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt0,rt1,rt5,rt1,rt0,rt1,rt2,rt622,rt1,rt1,rt0,rt0,rt1,rt0,rt2,rt1,rt1,rt0,rt2,(87787116,3111228),(57297859,4841413),rt1,rt0,rt501,rt502] [rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt792,rt792,rt792,rt513,rt513,rt513,rt792,rt513,rt513,rt513,rt792,rt513,rt513,rt503,rt503,rt501,rt502],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt1,rt1,rt2,rt113,rt3,rt5,rt1,rt2,rt0,rt2,rt0,rt0,rt0,rt0,rt0,(94688054,2872062),(61003363,4538397),rt2,rt2,rt122,rt123] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt305,rt305,rt305,rt133,rt133,rt133,rt305,rt133,rt133,rt133,rt0,rt133,rt133,rt124,rt124,rt122,rt123],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt0,rt1,rt1,rt2,rt2,rt304,rt2,rt113,rt3,rt2,rt1,rt8,rt2,rt3,rt1,rt1,rt0,rt1,rt0,(94688054,2872062),(61003363,4538397),rt2,rt2,rt122,rt123] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt305,rt305,rt305,rt133,rt133,rt133,rt305,rt133,rt133,rt133,rt305,rt133,rt133,rt124,rt124,rt122,rt123],
quote90 11937 122988577743 2224356382 192451227 1348110 0 0 0 0 0 0 [rt1,rt1,rt1,rt2,rt2,rt304,rt2,rt113,rt0,rt5,rt3,rt2,rt0,rt2,rt0,rt3,rt0,rt3,rt2,(94688054,2872062),(61003363,4538397),rt2,rt2,rt122,rt123] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt305,rt305,rt305,rt133,rt133,rt133,rt305,rt133,rt133,rt133,rt0,rt133,rt133,rt124,rt124,rt122,rt123]]
private theorem success : checkAll pk2_13_13_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20967690924108748,39438686635046080,34794682594849600,47023353619985520,29627354636511996,43348040775086256,41555037305150448,49033398757923296⟩,⟨20967690423167612,36040506219991376,30370044759271392,41979008369036880,26766572373437644,39243600065108848,35304062788941220,44317238293554144⟩,⟨11991346081435346,28604459013428856,27051566288945816,34380178328222424,24632427694162572,32396406569309624,30474552180217428,36834555511719760⟩,⟨11991343576420066,26884853590891444,27051563783930536,33621600191071492,22833379320053412,31592764145638768,30474549675202148,36176236872391088⟩,⟨9525024169062958,24990372933362364,25682449988936452,32077196091463208,20663507464918828,29918535358105880,29350329454381236,34700796212676584⟩,⟨9525016189121178,24990364953420584,22450956845019972,30659823479901260,19397762746811608,29358508920806880,27026366141146212,33393823268420808⟩,⟨7069636021235947,22112281541180004,22450954032413584,29132161629861812,18517337657108036,27090013637315636,26674408767299344,31972177279695012⟩,⟨7069635239848235,22112280759792292,20528288499628668,28254675837388872,17563361739397646,26675201847916620,25227566964011956,31102970192541460⟩,⟨2102632531051733,21468306526060792,18605620881974216,27183875186975936,13394317396593314,25564190614372136,23056651476257072,29758594240656068⟩,⟨2102631938472685,19286258159396216,18605620289395168,26217310729044580,13394316804014266,24192936701479984,23056650883678024,29003445167581360⟩,⟨2102631783303085,19286258004226616,18605620134225568,26217310573874980,13394316648844666,24192936546310384,23056650728508424,29003445012411760⟩,⟨1842547477590471,17158758504396186,18387465178765000,25274907885059444,13394313728747626,22855961638908064,23056647808411384,28267172323831456⟩,⟨1842545810660699,17158756837466414,15629977228306142,22575847834476132,12538625672843252,22433944924977412,21015421580063712,27110258686841956⟩,⟨1538082672578118,9990041490560616,5892105600461780,16194435888576428,8260193418229281,15384755671151212,14620823485063552,19750965413547972⟩,⟨1959922804,5590383471830809,4440764427768632,10031145939676638,5618474057425816,11275909165607484,10059236525271644,15716671633453312⟩]
private theorem credit : claim92 pk2_13_13_5_0 mn introIndices startCap (flat92 50229445928275200) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_13_5_0 lg 50229445928275200 ≤ 95069877662199440 := by decide +kernel
theorem cert : Cert pk2_13_13_5_0 vx1 95069877662199440 := approve _ lg mn tickets _ success 50229445928275200 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_13_13_5_0 95069877662199440 ≤ 98676524129504139 := by decide +kernel
end pk2_13_13_5_0_v
namespace pk2_13_13_9_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![753975032177,116449027420,8632135627,0],
![0,0,6855830696,0],
vx0,
![0,0,0,1252933243],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,966647919316,6336373607,1046435426],
![29962420463012,0,180045683642,0],
vx24,
![35450953363833,203554014805,0,0],
![0,152307953540,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx58
  | some i => match i.val with
    | 1 => ![339162325144,51041099859,8669967031,546763208]
    | 3 => ![738601132802,59411246451,13243075998,259539130]
    | 4 => ![914551609663,70570931743,17519896404,193422830]
    | 5 => ![1706379804039,131726208490,19536080265,714398328]
    | 7 => vx26
    | 9 => ![1811201466978,132967194196,24377708737,672076890]
    | 10 => vx26
    | 12 => ![1791446335383,132825838806,23662600601,679915474]
    | 13 => vx26
    | 15 => ![1904720199900,133636699941,24762888245,637259104]
    | 16 => ![2601166646400,145707349760,29780347818,496947587]
    | 17 => vx26
    | 18 => ![1775597208000,132415068555,22778739703,686204150]
    | 23 => vx58
    | 24 => vx58
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt0,rt0,rt0,rt619,rt470,rt620,rt471,rt1,rt3,rt754,rt3,rt1,rt0,rt0,rt2,rt3,rt1,rt0,rt755,rt756,rt2,rt778,rt289,rt173] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt182,rt182,rt182,rt56,rt56,rt56,rt182,rt56,rt56,rt56,rt182,rt56,rt56,rt290,rt290,rt289,rt173],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt0,rt2,rt1,rt784,rt5,rt472,rt0,rt473,rt2,rt0,(161811506,1629177),rt1,rt3,rt3,rt3,rt2,rt0,rt0,rt0,rt849,rt850,rt2,(237484632,1066026),rt946,rt665] [rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt198,rt198,rt198,rt86,rt86,rt86,rt198,rt86,rt86,rt86,rt198,rt86,rt852,rt947,rt947,rt946,rt665],
quote90 11937 70570144689 7704201388 265452915 939542 265452915 939542 188956942 1377069 154589520 1711702 [rt2,(325488548,728461),rt2,rt2,rt2,(203841284,1256132),rt2,(124569660,2155126),rt2,rt0,rt0,rt1,rt3,rt0,rt0,rt1,rt1,rt0,rt5,(83925270,3263788),(44208760,6313081),rt2,(242148558,1039672),rt948,rt949] [rt228,rt228,rt228,rt228,rt228,rt228,rt228,rt228,rt368,rt368,rt368,rt229,rt229,rt229,rt368,rt229,rt229,rt229,rt368,rt229,rt229,rt950,rt950,rt948,rt949],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt6,rt0,rt1,rt0,rt0,rt0,rt0,rt57,rt6,rt5,rt0,rt0,rt6,rt0,rt5,rt6,rt10,rt5,rt6,rt369,rt370,rt8,rt732,rt180,rt173] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt49,rt49,rt49,rt32,rt32,rt32,rt49,rt32,rt32,rt32,rt49,rt32,rt371,rt181,rt181,rt180,rt173],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt2,rt110,rt973,rt57,rt2,rt3,rt0,rt1,rt1,rt2,rt3,rt0,rt3,rt0,rt3,rt369,rt370,rt1,rt732,rt180,rt189] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt49,rt49,rt49,rt32,rt32,rt32,rt49,rt32,rt32,rt32,rt49,rt32,rt371,rt181,rt181,rt180,rt189],
quote90 11937 132966264395 4309522078 206590679 1240596 0 0 0 0 0 0 [rt1,rt1,rt0,rt2,rt1,(246239418,1016557),rt2,(150479630,1758664),rt3,rt1,rt1,rt8,rt3,rt1,rt2,rt1,rt2,rt3,rt2,(93801541,2902786),(48901486,5695764),rt8,(246725892,1013808),rt951,rt952] [rt230,rt230,rt230,rt230,rt230,rt230,rt230,rt230,rt372,rt372,rt372,rt231,rt231,rt231,rt372,rt231,rt231,rt231,rt372,rt231,rt231,rt953,rt953,rt951,rt952],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt15,rt0,rt6,rt0,rt3,rt0,rt1,rt57,rt3,rt5,rt0,rt5,rt1,rt5,rt0,rt0,rt0,rt1,rt0,rt369,rt370,rt0,rt732,rt180,rt189] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt6,rt6,rt49,rt32,rt32,rt32,rt49,rt32,rt32,rt32,rt6,rt32,rt371,rt181,rt181,rt180,rt189],
quote90 11937 132825033955 4103361352 200530441 1281153 0 0 0 0 0 0 [rt0,rt2,rt2,rt1,rt1,(239016104,1057373),rt2,(146065383,1812309),rt1,rt0,(201807008,1270573),rt5,rt1,rt0,rt0,rt3,rt3,(323558337,735247),rt0,(92118934,2961100),(48524884,5740500),rt1,(245946057,1018214),rt954,rt955] [rt232,rt232,rt232,rt232,rt232,rt232,rt232,rt232,rt373,rt373,rt373,rt233,rt233,rt233,rt373,rt233,rt233,rt233,rt373,rt233,rt233,rt956,rt956,rt954,rt955],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt3,rt1,rt3,rt0,rt0,rt5,rt3,rt57,rt5,rt3,rt5,rt6,rt1,rt3,rt1,rt5,rt5,rt0,rt5,rt369,rt370,rt3,rt1,rt180,rt189] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt49,rt49,rt49,rt32,rt32,rt32,rt49,rt32,rt32,rt32,rt49,rt32,rt371,rt181,rt181,rt180,rt189],
quote90 11937 133635900343 3998888042 209854913 1222151 0 0 0 0 0 0 [rt6,rt0,rt152,rt1,rt0,rt0,rt0,rt3,rt0,rt3,rt0,rt1,rt0,rt3,rt5,rt0,rt5,rt3,rt6,(94707846,2871431),(50684291,5489858),rt8,rt0,rt957,rt173] [rt234,rt234,rt234,rt234,rt234,rt234,rt234,rt234,rt504,rt504,rt504,rt294,rt294,rt294,rt504,rt294,rt294,rt294,rt504,rt294,(83115393,3296839),rt958,rt958,rt957,rt173],
quote90 11937 145706555742 359562428 250671290 991514 0 0 0 0 0 0 [rt1,rt2,rt0,rt2,rt1,rt1,rt2,rt914,rt2,rt0,rt0,rt0,rt1,rt0,rt5,rt1,rt3,rt5,rt3,(106513632,2542253),(63961065,4323492),rt2,rt1,rt959,rt960] [rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt411,rt411,rt411,rt295,rt295,rt295,rt3,rt295,rt295,rt295,rt411,rt295,(104887509,2581049),rt961,rt961,rt959,rt960],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt5,rt0,rt1,rt3,rt3,rt110,rt0,rt57,rt0,rt3,rt10,rt0,rt1,rt0,rt0,rt5,rt1,rt3,rt3,rt369,rt370,rt3,rt1,rt180,rt189] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt49,rt49,rt49,rt32,rt32,rt32,rt49,rt32,rt32,rt32,rt49,rt32,rt371,rt181,rt181,rt180,rt189],
quote90 11937 132414209251 4777497389 193040091 1343230 0 0 0 0 0 0 [rt0,rt1,rt1,rt2,(312037478,775754),(230088211,1107821),rt1,(140609448,1894521),rt8,rt2,rt3,rt2,rt1,rt0,rt1,rt3,rt0,rt0,rt0,(90039260,3033176),(48222742,5776391),rt1,(244982195,1023661),rt962,rt963] [rt235,rt235,rt235,rt235,rt235,rt235,rt235,rt235,rt374,rt374,rt374,rt296,rt296,rt296,rt374,rt296,rt296,rt296,rt374,rt296,(79078786,3470392),rt964,rt964,rt962,rt963],
quote90 11937 135225714690 1618176933 201793583 1270685 0 0 0 0 0 0 [rt1,rt0,rt1,rt1,rt2,rt1,rt695,rt112,rt1,rt0,rt5,rt0,rt0,rt1,rt3,rt2,rt0,rt0,rt1,rt733,rt734,rt2,rt1,rt323,rt324] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt5,rt84,rt84,rt55,rt55,rt55,rt84,rt55,rt55,rt55,rt84,rt55,rt735,rt325,rt325,rt323,rt324],
quote90 10181 135225714690 221058815 201793583 1270685 0 0 0 0 0 0 [rt2,rt2,rt1,rt1,rt2,rt193,rt1,rt112,rt2,rt0,rt0,rt3,rt0,rt1,rt0,rt2,rt0,rt1,rt1,rt733,rt734,rt2,rt1,rt323,rt324] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt84,rt84,rt84,rt55,rt55,rt55,rt84,rt55,rt55,rt55,rt84,rt55,rt735,rt325,rt325,rt323,rt324],
quote90 11937 135225714690 1543336383 201793583 1270685 0 0 0 0 0 0 [rt1,rt8,rt0,rt2,rt1,rt193,rt1,rt112,rt2,rt0,(202575311,1264206),rt0,rt0,rt0,rt0,rt8,rt0,rt3,rt0,rt733,rt734,rt2,rt965,rt323,rt324] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt84,rt84,rt84,rt55,rt55,rt55,rt84,rt55,rt55,rt55,rt84,rt55,rt735,rt325,rt325,rt323,rt324]]
private theorem success : checkAll pk2_13_13_9_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25894988018148048,44365983729085376,39721979688888888,51950650714024808,34554651730551288,48275337869125544,46482334399189728,53960695851962584⟩,⟨25894987771728920,40967803568552680,35297342107832688,46906305717598176,31693869721998944,44170897413670160,40231360137502528,49244535642115456⟩,⟨21792329439094940,30904465222569064,31978863952798380,39307475992074968,28566629871573556,37250657115082280,35401849844070080,41761853175572328⟩,⟨13166250229181308,29961277662464568,31879662006773380,38548898784440048,25480725024706728,36351782544202272,35401848268570800,41103535465759656⟩,⟨10378263557656232,27824921955212380,30178440830111476,36802774269648504,22965722495607272,34239981091536648,34058958169988996,39571847588521936⟩,⟨10378251777625184,27824910175181332,26218393595589380,35007192026730232,21535317654445424,33510985318741480,31201446339230212,38107931772461600⟩,⟨7877978361962836,24578108608050564,26218391685402920,33371606552004108,20677079907580484,30766618600920696,30818132679532920,36557177932665040⟩,⟨7877978201883648,24578108447971376,23925839859893724,32272419148930728,19610487952033160,30250909274768992,29081779167704184,35536612963852224⟩,⟨2420090837151150,23401816383311544,21633286043888040,30962983061995068,15012149329102262,28817239489447192,26558188382080692,33960060109565768⟩,⟨2420090325289746,21037677781741928,21633285532026636,29911749083304704,15012148817240858,27261735860927196,26558187870219288,33126045881931396⟩,⟨2420090144464154,21037677600916336,21633285351201044,29911748902479112,15012148636415266,27261735680101604,26558187689393696,33126045701105804⟩,⟨1763136019240031,18732641022429652,21633283410179868,28886794331299696,15010357803454088,25745118200338312,26558185748372520,32312880387205984⟩,⟨1763129099572375,18732634102761996,18321585258688908,25480332136926892,14029075196066872,25225668526751500,24165988572759480,30920185850499400⟩,⟨1698221440,10571463106850460,7915440202967167,18243627195351308,9122696625533020,17098923270275484,16746014919330326,22387181208149228⟩,⟨1591163064,5844132821609766,5276960594326882,11121091824773582,6512557179673508,12423742019803668,11789516182837326,17700701022967482⟩]
private theorem credit : claim92 pk2_13_13_9_0 mn introIndices startCap (flat92 55156743137465280) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_13_9_0 lg 55156743137465280 ≤ 98439849961393549 := by decide +kernel
theorem cert : Cert pk2_13_13_9_0 vx1 98439849961393549 := approve _ lg mn tickets _ success 55156743137465280 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_13_13_9_0 98439849961393549 ≤ 102046496428698248 := by decide +kernel
end pk2_13_13_9_0_v
namespace pk2_13_1_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2308611988614,56994262108,22805728453,0],
vx0,
vx0,
![0,109313389477,0,848515396],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,190021972198,0],
![29469268087080,1272651263496,0,1335645373],
vx0,
![17218748056473,0,0,0],
![20135171095349,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx21
  | some i => match i.val with
    | 1 => ![339162335895,51041092743,8669967154,546762889]
    | 3 => vx39
    | 4 => ![1436494784801,54320831969,19386699034,319950399]
    | 5 => vx59
    | 7 => vx59
    | 9 => ![2214112568484,143871023208,22241634109,657328808]
    | 10 => ![2044025258484,144073301639,19536084202,714398643]
    | 12 => ![2190191190738,143888715084,21130388655,665252368]
    | 13 => vx59
    | 15 => ![2342662260484,144360323724,25263680204,631361167]
    | 16 => ![3153358492710,154334225060,30138694813,482850492]
    | 17 => ![2044025258484,144073301639,19536084202,714398643]
    | 18 => ![2221590989484,143865484734,21437043929,654851622]
    | 23 => vx21
    | 24 => ![2701267284624,147375235750,25817769035,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt0,(233135064,1090604),rt3,rt3,rt463,rt3,rt464,rt3,rt1,(178843364,1460886),rt1,rt1,rt1,(286740622,864696),rt0,rt1,rt0,rt0,(81636706,3357184),(67725881,4075958),rt1,rt315,rt96,rt91] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt256,rt256,rt256,rt100,rt100,rt100,rt256,rt100,rt100,rt100,rt256,rt100,rt100,rt101,rt101,rt96,rt91],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt3,rt2,rt0,(242107482,1039905),rt5,rt465,rt0,rt466,rt5,rt3,rt5,rt3,rt1,rt3,rt3,rt0,rt1,rt0,rt1,(91258367,2990925),(75882178,3622120),rt8,rt1,rt345,rt346] [rt35,rt35,rt35,rt35,rt35,rt35,rt35,rt35,rt257,rt257,rt257,rt158,rt158,rt158,rt257,rt158,rt158,rt158,rt257,rt158,(79012179,3473554),rt347,rt347,rt345,rt346],
quote90 11937 54320046280 8055033943 217718796 1177716 217718796 1177716 172826437 1510752 96087418 2831415 [rt1,rt2,rt1,rt2,rt1,(228349662,1117645),(282582738,879315),(139547002,1910530),rt0,rt1,rt1,rt0,rt1,rt0,rt3,rt5,rt0,rt1,rt1,(106852544,2534167),(88644981,3081497),rt1,rt2,rt669,rt670] [rt102,rt102,rt102,rt102,rt102,rt102,rt102,rt102,rt258,rt258,rt258,rt103,rt103,rt103,rt258,rt103,rt103,rt103,rt258,rt103,rt103,rt671,rt671,rt669,rt670],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt5,rt3,rt1,rt3,rt0,rt65,rt0,rt39,rt5,rt0,rt3,rt0,rt3,rt1,rt6,rt5,rt15,rt6,rt10,rt259,rt260,rt0,rt1,rt42,rt40] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt104,rt3,rt0,rt16,rt16,rt16,rt3,rt16,rt16,rt16,rt0,rt16,rt261,rt41,rt41,rt42,rt40],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt0,rt2,rt0,rt1,rt1,rt65,rt736,rt39,rt0,rt3,rt0,rt2,rt1,rt8,rt1,rt1,rt0,rt3,rt0,rt259,rt260,rt2,rt1,rt42,rt40] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt104,rt104,rt104,rt16,rt16,rt16,rt104,rt16,rt16,rt16,rt104,rt16,rt261,rt41,rt41,rt42,rt40],
quote90 11937 143870219373 3911888712 188488352 1380953 0 0 0 0 0 0 [rt3,rt2,rt0,rt2,(304679872,801623),(224662906,1138477),rt1,(137293984,1944479),rt0,rt1,rt0,rt2,rt3,rt2,rt2,rt3,rt2,rt1,rt2,(105993747,2554656),(86219391,3170165),rt2,rt2,rt943,rt944] [rt226,rt226,rt226,rt226,rt226,rt226,rt226,rt226,rt410,rt410,rt410,rt227,rt227,rt227,rt410,rt227,rt227,rt227,rt0,rt227,rt227,rt945,rt945,rt943,rt944],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt10,rt1,rt3,rt0,rt0,rt65,rt0,rt39,rt0,rt3,rt1,rt6,rt0,rt0,rt5,rt3,rt0,rt0,rt3,rt259,rt260,rt0,rt776,rt42,rt40] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt104,rt3,rt0,rt16,rt16,rt16,rt0,rt16,rt16,rt16,rt0,rt16,rt261,rt41,rt41,rt42,rt40],
quote90 11937 143887924706 3682929238 179071017 1458999 0 0 0 0 0 0 [rt0,rt2,rt2,rt1,rt0,(213438205,1201904),(264129809,944194),(130434444,2047841),rt0,rt0,(226474792,1128239),rt0,rt2,rt3,rt0,rt1,rt3,rt2,rt1,(103379052,2619910),(85763366,3188775),rt1,(255134133,975823),rt672,rt673] [rt105,rt105,rt105,rt105,rt105,rt105,rt105,rt105,rt287,rt287,rt287,rt106,rt106,rt106,rt287,rt106,rt106,rt106,rt287,rt106,rt106,rt674,rt674,rt672,rt673],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt1,rt3,rt0,rt6,rt1,rt5,rt0,rt39,rt10,rt0,rt6,rt3,rt3,rt5,rt0,rt6,rt10,rt0,rt0,rt259,rt260,rt3,rt3,rt42,rt40] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt10,rt6,rt16,rt16,rt16,rt5,rt16,rt16,rt16,rt6,rt16,rt261,rt41,rt41,rt42,rt40],
quote90 11937 144359526300 3585637990 214098910 1198170 0 0 0 0 0 0 [rt10,rt1,rt5,rt1,rt1,rt3,rt5,rt5,rt3,rt0,rt1,rt1,rt10,rt1,rt15,rt1,rt6,rt5,rt10,(113104444,2385008),(88670009,3080630),rt1,rt2,rt348,rt349] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt0,rt0,rt0,rt107,rt107,rt107,rt3,rt107,rt107,rt107,rt775,rt107,rt107,rt3,(151646853,1745327),rt348,rt349],
quote90 2643 154333424249 13654496 250671290 991514 0 0 0 0 0 0 [rt1,rt2,rt2,rt1,rt2,rt2,rt2,rt350,rt0,rt1,rt2,rt1,rt0,rt5,rt3,rt2,rt5,rt1,rt3,(124575067,2155022),(104124798,2599246),rt2,rt2,rt351,rt352] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt1,rt469,rt469,rt159,rt159,rt159,rt469,rt159,rt159,rt159,rt1,rt159,(108419755,2496776),rt353,rt353,rt351,rt352],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt3,rt3,rt3,rt0,rt3,rt65,rt736,rt39,rt10,rt0,rt6,rt0,rt3,rt0,rt1,rt15,rt3,rt0,rt1,rt259,rt260,rt0,rt776,rt42,rt40] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt0,rt104,rt16,rt16,rt16,rt0,rt16,rt16,rt16,rt104,rt16,rt261,rt41,rt41,rt42,rt40],
quote90 11937 143864684210 4397343531 181669787 1437462 0 0 0 0 0 0 [rt1,rt1,rt0,rt1,rt2,(216535729,1184401),rt1,(132327376,2019318),rt8,rt2,rt0,rt2,rt1,rt2,rt2,rt2,rt1,rt3,rt3,(104100593,2599824),(86361957,3164347),rt2,(255468544,974647),rt676,rt677] [rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt303,rt303,rt303,rt109,rt109,rt109,rt303,rt109,rt109,rt109,rt303,rt109,rt109,rt678,rt678,rt676,rt677],
quote90 11937 147431854901 945412196 219256805 1169025 0 0 0 0 0 0 [rt8,rt0,rt1,rt1,rt2,rt2,rt2,rt153,rt0,rt1,rt2,rt3,rt3,rt3,rt0,rt1,rt0,rt0,rt5,rt679,rt680,rt2,rt1,rt174,rt175] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt1,rt160,rt160,rt51,rt51,rt51,rt160,rt51,rt51,rt51,rt160,rt51,rt681,rt176,rt176,rt174,rt175],
quote90 0 147374452577 0 202924386 1261313 0 0 0 0 0 0 [rt1,rt2,rt0,rt1,rt2,rt1,rt2,rt327,rt2,rt3,rt0,rt0,rt0,rt3,rt1,rt0,rt3,rt0,rt3,(114408183,2353904),(95506314,2848271),rt2,rt1,rt354,rt355] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt1,rt1,rt404,rt161,rt161,rt161,rt404,rt161,rt161,rt161,rt1,rt161,(99445774,2734001),rt356,rt356,rt354,rt355],
quote90 11937 147431854901 2124575134 219256805 1169025 0 0 0 0 0 0 [rt0,rt2,rt3,rt2,rt1,rt1,rt1,rt153,rt0,rt3,rt2,rt3,rt1,rt2,rt0,rt3,rt0,rt0,rt3,rt679,rt680,rt1,rt2,rt174,rt175] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt160,rt160,rt160,rt51,rt51,rt51,rt160,rt51,rt51,rt51,rt160,rt51,rt681,rt176,rt176,rt174,rt175]]
private theorem success : checkAll pk2_13_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33828159154263952,52299154865201280,47655150825004792,59883821850140712,42487822866667192,56208509005241448,54415505535305632,61893866988078488⟩,⟨33828158978005320,48900974774829080,43230513314109088,54839476923874576,39627040928275344,52104068619946552,48164531343778920,57177706848391856⟩,⟨25878660692957980,36826801436559824,39912032542346816,47240644581623408,35176311296561116,44288171490242968,43335018433618528,49695021765120768⟩,⟨18021539622765768,35693567517504912,39697013909698800,46482063633717952,31543773119822152,43345008715828896,43335013117848720,49036700315037568⟩,⟨14969702937479844,33445652251391408,37726510595927528,44512322054774552,28745674865356068,40986906689567512,41800161663564736,47395802550919624⟩,⟨14969702357915988,33217909986870200,33175148484674140,42298987514534064,27180222930351732,40129945378392736,38505841538031296,45680496062204520⟩,⟨12246858507987042,29821937462105400,33175142850499420,40601047711125320,26240946482912728,37112469482736288,38095782592059872,44057277706778344⟩,⟨12246858344952802,29821937299071160,30559107144651132,39253658766963592,25074772321968012,36504924984649472,36109359517821312,42861216703340912⟩,⟨6368415801731441,27924370701290996,27943065207341620,37686688971307600,20027097432018468,34816819363610324,33292895168209508,41043647581995264⟩,⟨6368414967413477,25495529878290264,27943064373023656,36588815036824464,20027096597700504,33150370987704540,33292894333891544,40170322532039464⟩,⟨6368414861547789,25495529772424576,27943064267157968,36588814930958776,20027096491834816,33150370881838852,33292894228025856,40170322426173776⟩,⟨5360734624303922,23127405075778028,27943058559477120,35518382950616876,19993654222502016,31525578821109888,33292888520345008,39318825608246040⟩,⟨5360734140408042,23127404591882148,24179337419719044,29918408374638396,18909733768369240,30903491393115352,30565459241098280,37681674276698112⟩,⟨5360733943193630,10557953465030630,16651895910780230,22882577261603508,13490133719970350,21937149695101804,22202659677187444,27907886190593080⟩,⟨3781682300,6454522157807730,7262048831781930,13716567207907360,8844026340278448,15371401145080998,16106071390378078,22633446195180624⟩]
private theorem credit : claim92 pk2_13_1_0_0 mn introIndices startCap (flat92 63089911243257472) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_1_0_0 lg 63089911243257472 ≤ 113231657239296709 := by decide +kernel
theorem cert : Cert pk2_13_1_0_0 vx1 113231657239296709 := approve _ lg mn tickets _ success 63089911243257472 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_13_1_0_0 113231657239296709 ≤ 117020130661656776 := by decide +kernel
end pk2_13_1_0_0_v
namespace pk2_13_4_4_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1281597021989,54383887836,18903080818,0],
![1059656399582,0,0,0],
vx42,
![0,0,0,1163389650],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,987633781],
![0,0,194582783662,0],
![30639418070179,1228053555923,0,0],
vx0,
![36650770306798,0,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx60
  | some i => match i.val with
    | 1 => vx44
    | 3 => ![693339279801,59411799342,14014070183,259534836]
    | 4 => ![594651716801,55292408863,12524991525,305435323]
    | 5 => ![1294739629452,116673288390,19536075456,714398485]
    | 7 => vx27
    | 9 => ![1385724883278,118343455078,21343612700,666089020]
    | 10 => vx27
    | 12 => ![1413776687452,118873306138,21332201705,651420038]
    | 13 => vx27
    | 15 => ![1501512118800,121000169884,22934256210,612628145]
    | 16 => ![1956567858452,135393373444,29522269770,515510505]
    | 17 => vx27
    | 18 => vx45
    | 23 => vx60
    | 24 => vx60
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(224634500,1138638),rt0,rt0,rt3,rt781,rt476,rt477,rt478,rt0,rt3,(155334026,1703194),rt8,rt5,rt8,rt3,rt0,rt0,rt3,rt1,(70905385,3885945),(58823160,4710870),rt2,rt315,rt96,rt91] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt262,rt262,rt262,rt114,rt114,rt114,rt262,rt114,rt114,rt114,rt262,rt114,rt114,rt101,rt101,rt96,rt91],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt1,rt2,rt0,rt0,rt3,rt479,rt0,rt480,rt0,rt0,rt0,rt1,rt0,rt2,rt1,rt1,rt1,rt1,rt0,(83479745,3281970),(65575045,4209917),rt1,rt2,rt486,rt487] [rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt263,rt263,rt263,rt115,rt115,rt115,rt263,rt115,rt115,rt115,rt263,rt115,rt115,rt488,rt488,rt486,rt487],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt1,rt968,rt2,rt779,rt782,rt481,rt482,rt483,rt5,rt0,rt3,rt1,rt2,rt1,rt0,rt0,rt0,rt3,rt1,(79976031,3427805),(63693702,4342326),rt2,(249261207,999482),rt489,rt490] [rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt264,rt264,rt264,rt116,rt116,rt116,rt264,rt116,rt116,rt116,rt264,rt116,rt116,rt491,rt491,rt489,rt490],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt5,rt1,rt3,rt3,rt1,rt3,rt3,rt58,rt5,rt0,rt3,rt0,rt3,rt1,rt3,rt10,rt15,rt10,rt6,rt265,rt266,rt0,rt2,rt3,rt60] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt54,rt54,rt12,rt12,rt12,rt54,rt12,rt12,rt12,rt54,rt12,rt12,rt61,rt61,rt3,rt60],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt3,(315097937,764994),rt3,rt1,rt2,rt95,rt407,rt58,rt0,rt0,(198139943,1300964),rt1,rt1,rt5,rt0,rt1,rt1,rt1,rt1,rt265,rt266,rt1,rt1,rt79,rt60] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt54,rt54,rt12,rt12,rt12,rt54,rt12,rt12,rt12,rt54,rt12,rt12,rt61,rt61,rt79,rt60],
quote90 11937 118342669511 4842799156 168990838 1547141 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt0,(215591985,1189733),rt1,(131750644,2028008),rt0,rt0,rt0,rt0,rt3,rt0,rt1,rt0,rt2,rt3,rt2,rt15,(71049608,3878067),rt2,rt2,(150050568,1763567),(144637813,1833820)] [rt514,rt514,rt514,rt514,rt514,rt514,rt514,rt514,rt974,rt974,rt974,rt515,rt515,rt515,rt974,rt515,rt515,rt515,rt0,rt515,rt515,(150050639,1763566),(150050639,1763566),(150050568,1763567),(144637813,1833820)],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt6,rt3,rt0,rt0,rt3,rt95,rt407,rt58,rt1,rt15,rt0,rt6,rt0,rt3,rt1,rt3,rt1,rt3,rt1,rt265,rt266,rt5,rt2,rt79,rt60] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt6,rt5,rt12,rt12,rt12,rt5,rt12,rt12,rt12,rt3,rt12,rt12,rt61,rt61,rt79,rt60],
quote90 11937 118872510904 4633610532 172411763 1514188 0 0 0 0 0 0 [rt0,rt2,rt1,(323215113,736454),rt0,rt791,rt1,rt701,rt0,rt1,(207398323,1236033),rt1,rt2,rt0,rt0,rt0,rt1,rt0,rt3,(94671205,2872646),(71584372,3848857),rt2,rt2,rt493,rt494] [rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt5,(178032153,1467609),rt0,rt118,rt118,rt118,rt0,rt118,rt118,rt118,rt0,rt118,rt118,rt495,rt495,rt493,rt494],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt1,rt1,rt0,rt1,rt3,rt0,rt0,rt58,rt3,rt0,rt10,rt10,rt1,rt5,rt5,rt3,rt5,rt0,rt1,rt265,rt266,rt3,rt0,rt79,rt60] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt54,rt54,rt12,rt12,rt12,rt3,rt12,rt12,rt12,rt3,rt12,rt12,rt61,rt61,rt79,rt60],
quote90 11937 120999376373 4485854318 183111233 1425516 0 0 0 0 0 0 [rt10,rt0,rt5,rt5,rt3,rt0,rt5,rt697,rt0,rt3,rt3,rt1,rt5,rt0,rt6,rt0,rt6,rt6,rt6,(98440746,2763153),(73256929,3757497),rt2,rt2,rt496,rt497] [rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,(185120892,1408861),rt0,rt0,rt119,rt119,rt119,rt0,rt119,rt119,rt119,rt5,rt119,rt119,(149845818,1765907),rt702,rt496,rt497],
quote90 11937 135392576966 974743156 238605832 1059691 0 0 0 0 0 0 [rt2,rt8,rt1,rt2,rt8,rt2,rt2,rt703,rt0,rt5,rt0,rt2,rt1,rt1,rt1,rt3,rt3,rt3,rt1,(113941955,2365027),(81931928,3345136),rt8,rt1,rt498,rt499] [rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt319,rt319,rt1,rt120,rt120,rt120,rt1,rt120,rt120,rt120,rt319,rt120,rt120,rt500,rt500,rt498,rt499],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt1,rt3,rt0,rt3,rt1,rt95,rt0,rt58,rt6,rt0,rt152,rt0,rt6,rt5,rt1,rt5,rt0,rt0,rt3,rt265,rt266,rt3,rt704,rt79,rt60] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt54,rt3,rt12,rt12,rt12,rt5,rt12,rt12,rt12,rt54,rt12,rt12,rt61,rt61,rt79,rt60],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt0,rt8,rt0,rt2,rt2,rt1,rt1,rt622,rt1,rt2,rt0,rt0,rt0,rt3,rt2,rt5,rt0,rt1,rt8,(93604256,2909623),(71011467,3880150),rt1,rt2,rt501,rt502] [rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt293,rt293,rt293,rt121,rt121,rt121,rt0,rt121,rt121,rt121,rt293,rt121,rt121,rt503,rt503,rt501,rt502],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt2,rt1,rt1,rt113,rt3,rt3,(220178969,1163814),rt2,rt0,rt2,rt0,rt3,rt0,rt3,rt1,rt408,rt409,rt1,rt2,rt122,rt123] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt50,rt50,rt50,rt28,rt28,rt28,rt50,rt28,rt28,rt28,rt50,rt28,rt28,rt124,rt124,rt122,rt123],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,rt1,rt1,rt2,rt113,rt0,rt1,rt0,rt8,rt0,rt0,rt0,rt3,rt2,rt3,rt1,rt408,rt409,rt8,rt2,rt122,rt123] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt50,rt50,rt50,rt28,rt28,rt28,rt50,rt28,rt28,rt28,rt50,rt28,rt28,rt124,rt124,rt122,rt123],
quote90 11937 122988577743 3939905201 192451227 1348110 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,rt1,rt1,rt2,rt113,rt0,rt0,rt0,rt2,rt1,rt2,rt0,rt3,rt1,rt0,rt3,rt408,rt409,rt1,rt2,rt122,rt123] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt50,rt50,rt50,rt28,rt28,rt28,rt50,rt28,rt28,rt28,rt0,rt28,rt28,rt124,rt124,rt122,rt123]]
private theorem success : checkAll pk2_13_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨24582260945208304,43053256656145632,38409252615949144,50637923641085072,33241924657611544,46962610796185800,45169607326249992,52647968779022840⟩,⟨24582260465063208,39655076261886960,33984614801166980,45593578410932464,30381142415333232,42858170107004440,38918632830836808,47931808335449736⟩,⟨22891996073897792,31377779105062692,30666136317682964,37994748356959568,28246997722899716,36010976598046768,34089122208954712,40449125540456912⟩,⟨15605913399334660,30499423413806040,30666133606845132,37236170013986088,26447949142968004,35207333968553364,34089119498116880,39790806695305696⟩,⟨13139593745846054,28604942510145464,29297019565719544,35691765668246280,24278077041701932,33533104934888972,32964899031164448,38315365789459680⟩,⟨13139593639514690,28604942403814100,26065534295413484,34274400930294756,23012340197205128,32973086371200396,30640943591539804,37008400718814248⟩,⟨10684213208879544,25726858728823676,26065531220057252,32746738817505464,22131914844751632,30704590824959292,30288985954943088,35586754467338636⟩,⟨10684212427494804,25726857947438936,24142865687275300,31869253025035504,21177938927044216,30289779035563252,28842144151658656,34717547380188064⟩,⟨5717209183346914,25082883178356000,22220197534269416,30798451839271148,17008894048888496,29178767266667340,26671228128552332,33373170892951224⟩,⟨5717207376180090,22900833597103640,22220195727102592,29831886166752020,17008892241721672,27807512139187408,26671226321385508,32618020605288752⟩,⟨5717207213176274,22900833434099824,22220195564098776,29831886003748204,17008892078717856,27807511976183592,26671226158381692,32618020442284936⟩,⟨5457122671967440,20773333698773192,22002040373141972,28889483079436460,17008888923124612,26470536833285068,26671223002788448,31881747518208432⟩,⟨5457121107710016,20773332134515768,19244552525355460,26190423131525540,16153200969892580,26048520222026764,24629996877113104,30724833983891292⟩,⟨5457120797971016,11211967478509422,13729579648558282,19809011185627732,11874768715280554,18999330968202504,18235398782114848,23365540710599272⟩,⟨2754781908,6051873225616149,5967801106718574,12019671577552816,7244524561921271,13363448629029176,13212322913857938,19331246980965840⟩]
private theorem credit : claim92 pk2_13_4_4_0 mn introIndices startCap (flat92 53844013525571696) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_4_4_0 lg 53844013525571696 ≤ 99467855038150462 := by decide +kernel
theorem cert : Cert pk2_13_4_4_0 vx1 99467855038150462 := approve _ lg mn tickets _ success 53844013525571696 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_13_4_4_0 99467855038150462 ≤ 103405328509260473 := by decide +kernel
end pk2_13_4_4_0_v
namespace pk2_13_5_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2135350947934,53477479229,20690515713,0],
![153749324174,127629410396,0,0],
vx0,
![0,0,0,987636982],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,192696711993,0],
![30100568414997,1257852025456,0,1164513497],
![36996496956918,0,0,0],
vx0,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx61
  | some i => match i.val with
    | 1 => ![339162342396,51041099859,8669967155,546762984]
    | 3 => ![738601143836,59411246451,13243075906,259539130]
    | 4 => ![907000064678,70158119961,18927812660,195070935]
    | 5 => vx12
    | 7 => vx12
    | 9 => ![1812563312895,132296482377,24508522094,671536524]
    | 10 => vx12
    | 12 => ![1824266710980,132366370314,20885748050,666892902]
    | 13 => vx12
    | 15 => ![1904719789044,133046682908,24787908014,637259432]
    | 16 => ![2680876869977,144506813992,29242604839,518705987]
    | 17 => vx12
    | 18 => ![1773968148568,132066031728,22878798389,686850510]
    | 23 => vx61
    | 24 => vx61
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt3,rt1,rt3,rt619,rt470,rt620,rt471,rt1,rt0,(165056045,1592103),rt5,rt1,rt1,rt5,rt2,rt0,rt5,rt1,(75343201,3647702),(62504779,4426079),rt2,rt315,rt96,rt91] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt793,rt793,rt793,rt516,rt516,rt516,rt793,rt516,rt516,rt516,rt793,rt516,rt516,rt101,rt101,rt96,rt91],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt3,rt2,rt3,rt784,rt0,rt472,rt0,rt473,rt8,rt3,rt0,rt1,rt3,rt0,rt0,rt1,rt1,rt1,rt0,(86103457,3174896),(70119519,3928871),rt1,rt0,rt682,rt683] [rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt975,rt3,rt975,rt517,rt517,rt517,rt975,rt517,rt517,rt517,rt975,rt517,rt517,rt684,rt684,rt682,rt683],
quote90 11937 70157338009 7713113705 265204693 940415 265204693 940415 187396704 1390000 153313058 1726287 [rt2,rt1,rt2,rt2,rt1,(218062659,1175773),rt2,(133260500,2005257),rt2,rt0,(217931535,1176513),rt0,rt0,rt0,rt3,rt2,rt3,rt1,rt0,(99479307,2733028),(73329808,3753517),rt8,rt2,(150143834,1762502),(144488092,1836076)] [rt518,rt518,rt518,rt518,rt518,rt518,rt518,rt518,(187073916,1392675),rt0,rt0,rt519,rt519,rt519,rt0,rt519,rt519,rt519,(187073916,1392675),rt519,rt519,(150143904,1762501),(150143904,1762501),(150143834,1762502),(144488092,1836076)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt6,rt0,rt0,rt0,rt3,rt5,rt1,rt57,rt15,rt1,rt0,rt3,rt5,rt3,rt6,rt5,rt15,rt10,rt6,rt794,rt795,rt1,rt2,rt97,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt624,rt3,rt63,rt63,rt63,rt3,rt63,rt63,rt63,rt3,rt63,rt63,rt77,rt77,rt97,rt92],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt5,rt1,rt1,rt0,rt2,rt110,rt973,rt57,rt0,rt3,rt1,rt2,rt3,rt1,rt5,rt3,rt0,rt1,rt1,rt794,rt795,rt1,rt691,rt97,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt624,rt624,rt624,rt63,rt63,rt63,rt624,rt63,rt63,rt63,rt624,rt63,rt63,rt77,rt77,rt97,rt92],
quote90 11937 132295694275 4333975687 207699265 1234332 0 0 0 0 0 0 [rt0,rt1,rt3,rt1,rt1,rt1,rt2,rt685,rt3,rt2,rt5,rt2,rt1,rt2,rt2,rt0,rt2,rt0,rt8,(106350630,2546142),(78192456,3512462),rt2,rt0,rt686,rt687] [rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt796,rt796,rt796,rt520,rt520,rt520,rt796,rt520,rt520,rt520,rt796,rt520,rt520,rt688,rt688,rt686,rt687],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt6,rt0,rt6,rt0,rt3,rt110,rt0,rt57,rt3,rt5,rt0,rt3,rt0,rt5,rt0,rt3,rt5,rt1,rt0,rt794,rt795,rt3,rt691,rt97,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt5,rt5,rt63,rt63,rt63,rt3,rt63,rt63,rt63,rt5,rt63,rt63,rt77,rt77,rt97,rt92],
quote90 11937 132365576532 4120822489 176997794 1476181 0 0 0 0 0 0 [rt0,rt2,rt2,rt2,rt3,(210967090,1215867),rt1,rt976,rt0,rt1,(214310600,1196974),rt1,rt1,rt1,rt3,rt3,rt5,rt2,rt5,(97826456,2780971),(78415566,3501872),rt8,rt1,(149694976,1767631),(145031429,1827889)] [rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt797,rt797,rt797,rt521,rt521,rt521,rt797,rt521,rt521,rt521,rt797,rt521,rt521,(149695047,1767630),(149695047,1767630),(149694976,1767631),(145031429,1827889)],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt1,rt3,rt0,rt0,rt3,rt0,rt1,rt57,rt5,rt0,rt152,rt15,rt1,rt5,rt0,rt6,rt10,rt1,rt1,rt794,rt795,rt3,rt1,rt97,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt0,rt0,rt63,rt63,rt63,rt0,rt63,rt63,rt63,rt0,rt63,rt63,rt77,rt77,rt97,rt92],
quote90 11937 133045887317 4021625026 210066943 1220953 0 0 0 0 0 0 [rt3,rt0,rt6,rt0,rt5,rt3,rt0,(153011723,1729731),rt0,rt0,rt0,rt0,rt6,rt1,rt5,rt3,rt3,rt6,rt10,(107008008,2530458),(79949291,3429074),rt1,(259732875,959654),rt689,rt690] [rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt0,rt3,(201231873,1275340),rt522,rt522,rt522,rt0,rt522,rt522,rt522,(201231873,1275340),rt522,rt522,rt913,(148405393,1782366),rt689,rt690],
quote90 11937 144506028565 431168274 247818608 1007633 0 0 0 0 0 0 [rt1,rt2,rt0,rt1,rt2,rt1,rt2,rt977,rt8,rt0,rt5,rt0,rt5,rt0,rt0,rt1,rt3,rt3,rt3,(117489647,2291147),(94745633,2870335),rt2,(264590777,942574),(155034821,1706613),(146776053,1801601)] [rt67,rt67,rt67,rt67,rt67,rt67,rt67,rt67,rt1,rt0,rt1,rt523,rt523,rt523,rt1,rt523,rt523,rt523,(220942920,1159497),rt523,rt523,(155034892,1706612),(155034892,1706612),(155034821,1706613),(146776053,1801601)],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt1,rt0,rt5,rt0,rt3,rt110,rt3,rt57,rt6,rt0,rt6,rt0,rt0,rt3,rt0,rt5,rt0,rt5,rt3,rt794,rt795,rt0,rt691,rt97,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt624,rt3,rt0,rt63,rt63,rt63,rt3,rt63,rt63,rt63,rt0,rt63,rt63,rt77,rt77,rt97,rt92],
quote90 11937 132065240047 4789083108 193888048 1336202 0 0 0 0 0 0 [rt5,rt2,rt0,rt1,rt1,(231098908,1102110),rt1,(141227096,1885214),rt2,rt1,rt1,rt2,rt1,rt0,rt2,rt0,rt0,rt0,rt0,(102515986,2644945),(77456694,3547385),rt2,rt1,(150968491,1753078),(144928988,1829433)] [rt524,rt524,rt524,rt524,rt524,rt524,rt524,rt524,rt798,rt798,rt798,rt525,rt525,rt525,rt798,rt525,rt525,rt525,rt798,rt525,rt525,(150968562,1753078),(150968562,1753078),(150968491,1753078),(144928988,1829433)],
quote90 11937 135225714690 1618176933 201793583 1270685 0 0 0 0 0 0 [rt2,rt1,rt1,rt8,rt2,rt193,rt2,rt112,rt2,rt0,rt1,rt1,rt0,rt0,rt5,rt1,rt1,rt2,rt3,(104710935,2585262),(83287523,3289814),rt2,rt2,rt186,rt187] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt3,rt0,rt5,rt134,rt134,rt134,rt0,rt134,rt134,rt134,rt526,rt134,rt134,rt188,rt188,rt186,rt187],
quote90 10181 135225714690 221058815 201793583 1270685 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt2,rt193,rt1,rt112,rt2,rt0,rt0,rt0,rt1,rt2,rt0,rt2,rt0,rt1,rt3,(104710935,2585262),(83287523,3289814),rt2,rt1,rt186,rt187] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt526,rt526,rt526,rt134,rt134,rt134,rt526,rt134,rt134,rt134,rt526,rt134,rt134,rt188,rt188,rt186,rt187],
quote90 11937 135225714690 2702708722 201793583 1270685 0 0 0 0 0 0 [rt0,rt1,rt1,rt2,rt1,rt193,rt2,rt112,rt2,rt3,(229392576,1111752),rt0,rt1,rt1,rt0,rt1,rt0,rt0,rt1,(104710935,2585262),(83287523,3289814),rt1,rt2,rt186,rt187] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt0,rt526,rt0,rt134,rt134,rt134,rt3,rt134,rt134,rt134,rt526,rt134,rt134,rt188,rt188,rt186,rt187]]
private theorem success : checkAll pk2_13_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨27965104309397404,46436100020334728,41792095980138248,54020767005274176,36624768021800640,50345454160374896,48552450690439088,56030812143211936⟩,⟨27965104030802244,43037919827626000,37367458366906016,48976421976671504,33763985981072268,46241013672743472,42301476396575848,51314651901188768⟩,⟨23431934587823912,33024287719683440,34048979741921984,41377591781198576,30524512219041332,39333731364201368,37471965633193688,43831968964695928⟩,⟨15236364710767880,32031392144051140,33949776488359952,40619013266026616,27550839506293300,38421897025788840,37471962750157376,43173649947346224⟩,⟨12448376902144572,29895035299700720,32248554174599816,38872887614136840,25035835840095612,36310094436024992,36129071514477336,41641960933010272⟩,⟨12448375714119196,29895034111675344,28288517532083392,37077315963224240,23605441590939436,35581109255235496,33271570275724232,40178055708955616⟩,⟨9948101159948488,26648231406036212,28288514483388572,35441729349989760,22747202705566136,32836741398906336,32888255477518576,38627300730650688⟩,⟨9948101042276572,26648231288364296,25995962700286648,34342541989323652,21680610792426080,32321032115161908,31151902008097100,37606735804245144⟩,⟨4490212363008289,25471937909168680,23703407569745180,33033104587852208,17082270854959402,30887361015304320,28628309907937832,36030181635422896⟩,⟨4490211522961521,23107798979413700,23703406729698412,31981870280976480,17082270014912634,29331857058598968,28628309067891064,35196167079603168⟩,⟨4490211073622221,23107798530074400,23703406280359112,31981869831637180,17082269565573334,29331856609259668,28628308618551764,35196166630263868⟩,⟨3833255806691653,20802760809881276,23703403197631496,30956914118751324,17080477590905710,27815237987789936,28628305535824148,34383000174657604⟩,⟨3833254437618485,20802759440808108,20391710596735020,27550457474972992,16099200534112982,27295793864797608,26236113910805592,32990311188545508⟩,⟨3833254298272587,13287429031608590,7923036241073520,20313752525987568,11192821956169286,19169048600911744,18816140249966592,24457306538785488⟩,⟨1819453644,6097773566629779,6199746432474694,12297518179650828,7406256299526400,13571081656385992,13606000912547450,19770826269407040⟩]
private theorem credit : claim92 pk2_13_5_0_0 mn introIndices startCap (flat92 57226858628249520) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_5_0_0 lg 57226858628249520 ≤ 105281195416526497 := by decide +kernel
theorem cert : Cert pk2_13_5_0_0 vx1 105281195416526497 := approve _ lg mn tickets _ success 57226858628249520 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_13_5_0_0 105281195416526497 ≤ 109069668838886564 := by decide +kernel
end pk2_13_5_0_0_v
namespace pk2_13_5_4_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1405277622309,54383887836,18903080818,0],
vx0,
vx42,
![935975799262,0,0,1163389650],
vx0,
vx0,
vx0,
vx0,
![0,0,0,987633781],
vx0,
vx0,
vx0,
![0,904648260382,194582783662,0],
![67290188376976,0,0,0],
![0,323405295542,0,0],
vx0,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx8
  | some i => match i.val with
    | 1 => vx44
    | 3 => ![693339279802,59411799342,14014070183,259534836]
    | 4 => ![594651716802,55292408863,12524991525,305435323]
    | 5 => ![1294739629453,116673288390,19536075456,714398485]
    | 7 => vx28
    | 9 => ![1370957683650,118064544669,22986985550,673811440]
    | 10 => vx28
    | 12 => ![1413776687453,118873306138,21332201705,651420038]
    | 13 => vx28
    | 15 => ![1501512118800,121000169884,22934256210,612627364]
    | 16 => ![1956567858453,135393373444,29522269770,515510505]
    | 17 => vx28
    | 18 => vx45
    | 23 => vx8
    | 24 => vx8
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt3,rt1,rt3,rt781,rt476,rt477,rt478,rt3,rt0,(155334026,1703194),rt1,rt0,rt1,rt0,rt0,(198255280,1300009),rt0,rt5,(70905385,3885945),(58823160,4710870),rt2,rt315,rt96,rt91] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt262,rt262,rt262,rt114,rt114,rt114,rt262,rt114,rt114,rt114,rt262,rt114,rt114,rt101,rt101,rt96,rt91],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt3,(267352056,932865),rt0,rt2,rt1,rt479,rt0,rt480,rt3,rt3,rt3,rt1,rt3,rt2,rt1,rt1,rt3,rt0,rt0,(83479745,3281970),(65575045,4209917),rt1,rt2,rt486,rt487] [rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt263,rt263,rt263,rt115,rt115,rt115,rt263,rt115,rt115,rt115,rt263,rt115,rt115,rt488,rt488,rt486,rt487],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt2,rt968,rt2,rt779,rt782,rt481,rt482,rt483,rt3,rt3,rt0,rt1,rt3,rt2,rt5,rt1,rt0,rt1,rt6,(79976031,3427805),(63693702,4342326),rt2,(249261207,999482),rt489,rt490] [rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt264,rt264,rt264,rt116,rt116,rt116,rt264,rt116,rt116,rt116,rt264,rt116,rt116,rt491,rt491,rt489,rt490],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt6,rt3,rt0,rt1,rt3,rt0,rt3,rt58,rt3,rt0,rt0,rt0,rt10,rt1,rt5,rt3,rt5,rt5,rt5,rt265,rt266,rt1,rt704,rt3,rt60] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt54,rt3,rt12,rt12,rt12,rt54,rt12,rt12,rt12,rt5,rt12,rt12,rt61,rt61,rt3,rt60],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt1,rt2,rt3,rt0,rt2,rt95,rt407,rt58,rt0,rt0,rt0,rt1,rt0,rt1,rt0,rt0,rt0,rt1,rt1,rt265,rt266,rt2,rt2,rt79,rt60] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt54,rt54,rt12,rt12,rt12,rt54,rt12,rt12,rt12,rt54,rt12,rt12,rt61,rt61,rt79,rt60],
quote90 11937 118063744983 4852970667 167189960 1567719 0 0 0 0 0 0 [rt1,rt2,rt0,rt2,(314890159,765724),(229180487,1112950),rt1,(141894916,1875151),rt0,rt3,rt0,rt1,rt6,rt0,rt1,rt0,rt2,rt1,rt8,(98564814,2759554),(70768092,3893444),rt2,rt2,rt969,rt970] [rt236,rt236,rt236,rt236,rt236,rt236,rt236,rt236,rt799,rt799,rt799,rt527,rt527,rt527,rt799,rt527,rt527,rt527,rt799,rt527,rt527,rt971,rt971,rt969,rt970],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt10,rt3,rt6,rt1,rt3,rt95,rt0,rt58,rt0,rt5,rt3,rt6,rt1,rt3,rt1,rt0,rt1,rt0,rt0,rt265,rt266,rt0,rt2,rt79,rt60] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt15,rt6,rt12,rt12,rt12,rt3,rt12,rt12,rt12,rt5,rt12,rt12,rt61,rt61,rt79,rt60],
quote90 11937 118872510904 4633610532 172411763 1514188 0 0 0 0 0 0 [rt0,rt2,rt2,rt1,rt3,rt791,rt1,rt701,rt0,rt0,(207398323,1236033),rt3,rt2,rt0,rt3,rt3,rt0,rt2,rt0,(94671205,2872646),(71584372,3848857),rt2,rt2,rt493,rt494] [rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt0,rt0,(178032153,1467609),rt118,rt118,rt118,rt3,rt118,rt118,rt118,rt0,rt118,rt118,rt495,rt495,rt493,rt494],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt0,rt3,rt0,rt3,rt0,rt5,rt0,rt58,rt5,rt3,rt5,rt10,rt3,rt10,rt1,rt6,rt6,rt0,rt1,rt265,rt266,rt1,rt1,rt79,rt60] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt3,rt3,rt12,rt12,rt12,rt54,rt12,rt12,rt12,rt54,rt12,rt12,rt61,rt61,rt79,rt60],
quote90 11937 120999376373 4485854318 183111233 1425516 0 0 0 0 0 0 [rt5,rt1,rt5,rt1,rt0,rt0,rt0,rt697,rt5,rt1,rt3,rt0,rt6,rt3,rt5,rt0,rt152,rt3,rt6,(98440746,2763153),(73256929,3757497),rt1,rt2,rt496,rt497] [rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,(185120892,1408861),rt3,rt0,rt119,rt119,rt119,rt0,rt119,rt119,rt119,rt0,rt119,rt119,rt702,rt702,rt496,rt497],
quote90 11937 135392576966 974743156 238605832 1059691 0 0 0 0 0 0 [rt2,rt2,rt0,rt2,rt2,rt1,rt2,rt703,rt0,rt0,rt3,rt2,rt0,rt2,rt3,rt0,rt0,rt0,rt3,(113941955,2365027),(81931928,3345136),rt2,rt2,rt498,rt499] [rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt319,rt319,rt319,rt120,rt120,rt120,rt1,rt120,rt120,rt120,rt319,rt120,rt120,rt500,rt500,rt498,rt499],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt0,rt1,rt0,rt0,rt1,rt95,rt407,rt58,rt6,rt3,rt3,rt0,rt3,rt0,rt3,rt6,rt3,rt0,rt0,rt265,rt266,rt0,rt2,rt79,rt60] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt54,rt54,rt12,rt12,rt12,rt54,rt12,rt12,rt12,rt5,rt12,rt12,rt61,rt61,rt79,rt60],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt0,rt2,rt3,(316344610,760610),rt2,rt967,rt1,rt622,rt1,rt8,rt3,rt3,rt0,rt1,rt2,rt3,rt1,rt3,rt2,(93604256,2909623),(71011467,3880150),rt2,rt1,rt501,rt502] [rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt293,rt293,rt293,rt121,rt121,rt121,rt293,rt121,rt121,rt121,rt293,rt121,rt121,rt503,rt503,rt501,rt502],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt2,rt2,rt1,rt0,rt941,rt304,rt1,rt113,rt0,rt0,rt1,rt1,rt0,rt2,rt0,rt1,rt0,rt0,rt5,rt408,rt409,rt2,(258775814,963019),rt122,rt123] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt50,rt50,rt50,rt28,rt28,rt28,rt50,rt28,rt28,rt28,rt50,rt28,rt28,rt124,rt124,rt122,rt123],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt2,rt1,rt8,rt2,rt2,rt304,rt2,rt113,rt0,rt1,rt3,rt2,rt0,rt3,rt3,rt1,rt0,rt5,rt0,rt408,rt409,rt1,rt2,rt122,rt123] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt50,rt50,rt50,rt28,rt28,rt28,rt50,rt28,rt28,rt28,rt50,rt28,rt28,rt124,rt124,rt122,rt123],
quote90 11937 122988577743 3282310445 192451227 1348110 0 0 0 0 0 0 [rt3,rt2,rt0,rt1,rt1,rt1,rt2,rt113,rt0,rt0,rt1,rt2,rt1,rt2,rt1,rt0,rt5,rt3,rt0,rt408,rt409,rt2,rt2,rt122,rt123] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt50,rt50,rt50,rt28,rt28,rt28,rt50,rt28,rt28,rt28,rt0,rt28,rt28,rt124,rt124,rt122,rt123]]
private theorem success : checkAll pk2_13_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22954305492996472,41425301203933800,36781297163737312,49009968188873240,31613969205399712,45334655343973968,43541651874038160,51020013326811008⟩,⟨22954305012845664,38027120809669424,32356659348949436,43965622958714920,28753186963115752,41230214654786896,37290677378619264,46303852883232192⟩,⟨13977960657953248,30591073589946772,29038180865463708,36366792904740304,26619042270680520,34383021145827528,32461166756735420,38821170088237664⟩,⟨13977957947109056,28871467961580440,29038178154619516,35608214561760468,24819993690742400,33579378516327768,32461164045891228,38162851243080080⟩,⟨11511638293613472,26976987057912884,27669064113486956,34063810216013704,22650121589469348,31905149482656408,31336943578931836,36687410337227104⟩,⟨11511636172998468,26976984937297880,24437576828897256,32646443463778536,21384382730688904,31345128904684184,29012986125023548,35380443252298032⟩,⟨9056255742356730,24098901262300860,24437573753534428,31118781350982652,20503957378228820,29076633358436484,28661028488420236,33958797000815812⟩,⟨9056254960969010,24098900480913140,22514908220749496,30241295558509704,19549981460518420,28661821569037464,27214186685132828,33089589913662276⟩,⟨4089251716814403,23454925711823488,20592240067736892,29170494372738632,15380936582355984,27550809800134836,25043270662019784,31745213426418752⟩,⟨4089251132896691,21272877353820248,20592239483819180,28203929923468616,15380935998438272,26179555895904016,25043270078102072,30990064362005380⟩,⟨4089250969891043,21272877190814600,20592239320813532,28203929760462968,15380935835432624,26179555732898368,25043269915096424,30990064198999732⟩,⟨3829166428674996,19145377455480724,20374084129849528,27261526836143984,15380932679832140,24842580589992596,25043266759495940,30253791274915980⟩,⟨3829164864417564,19145375891223292,17616596282063008,24562466888233000,14525244726600104,24420563978734288,23002040633820604,29096877740598824⟩,⟨2535457976225917,12874608023406084,6731385424654303,18181054942333300,10246812471986140,17371374724908088,16607442538820428,21737584467304848⟩,⟨2396789628,5844024425427066,5280044251961155,11124066280598592,6512173207127568,12423248832038670,11792215062299094,17703290687210196⟩]
private theorem credit : claim92 pk2_13_5_4_0 mn introIndices startCap (flat92 52216058073359864) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_5_4_0 lg 52216058073359864 ≤ 97839899585945585 := by decide +kernel
theorem cert : Cert pk2_13_5_4_0 vx1 97839899585945585 := approve _ lg mn tickets _ success 52216058073359864 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_13_5_4_0 97839899585945585 ≤ 101628373008305652 := by decide +kernel
end pk2_13_5_4_0_v
namespace pk2_13_8_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1523900824038,35132670010,14564898344,0],
vx0,
![0,104694180942,5903174345,0],
![0,0,0,943914744],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,27067211276,192359627962,0],
![67607898403477,1117111817405,0,1240246026],
vx0,
vx0,
![0,154953035447,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx29
  | some i => match i.val with
    | 1 => ![339162325881,51041126941,8669967154,546762889]
    | 3 => ![767009090207,58285707578,12759173074,270022592]
    | 4 => ![1437094413823,54016007586,19447693366,324504299]
    | 5 => vx3
    | 7 => vx3
    | 9 => ![2200961652906,144683740463,23705125274,661684732]
    | 10 => vx3
    | 12 => ![2171285159858,144480360298,22729981199,671514828]
    | 13 => vx3
    | 15 => ![2342662260485,145655122045,25263680409,620333964]
    | 16 => ![3153358506610,154334227884,30138694949,482850491]
    | 17 => vx3
    | 18 => ![2198087483754,144568671256,22880653749,662636870]
    | 23 => vx29
    | 24 => ![2701267297840,147375235750,25817768966,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt0,rt3,(180149816,1450059),rt668,rt463,rt618,rt464,rt3,rt3,(166793592,1572248),rt0,rt1,rt1,rt3,rt3,rt0,rt5,rt1,(76136340,3610056),(52766464,5266335),rt2,rt1,rt96,rt91] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt375,rt375,rt375,rt237,rt237,rt237,rt375,rt237,rt237,rt237,rt375,rt237,rt237,rt101,rt101,rt96,rt91],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt5,(257727323,966705),rt5,rt1,rt5,rt465,rt772,rt466,rt5,rt0,rt0,rt0,rt3,rt0,rt0,rt2,rt0,rt1,rt3,(85758001,3188994),(60922762,4544774),rt2,(249516585,998039),rt345,rt346] [rt35,rt35,rt35,rt35,rt35,rt35,rt35,rt35,rt376,rt376,rt376,rt297,rt297,rt297,rt376,rt297,rt297,rt297,rt376,rt297,(75934144,3619653),rt347,rt347,rt345,rt346],
quote90 11937 54015223549 8061614933 216278745 1185853 216278745 1185853 171511913 1521646 94698056 2871715 [rt1,rt1,rt2,rt2,rt1,(228965772,1114163),rt1,(139923513,1904857),rt1,rt0,(222348881,1151553),rt0,rt3,rt0,rt0,rt3,rt0,rt0,rt1,(101495695,2674540),(73696998,3733460),rt2,rt2,(150476026,1758706),(145567714,1819808)] [rt528,rt528,rt528,rt528,rt528,rt528,rt528,rt528,rt800,rt800,rt800,rt625,rt625,rt625,rt800,rt625,rt625,rt625,rt800,rt625,(91855955,2970214),(150476097,1758705),(150476097,1758705),(150476026,1758706),(145567714,1819808)],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt10,rt1,rt0,rt0,rt5,rt5,rt1,rt39,rt6,rt0,rt0,rt0,rt3,rt3,rt3,rt6,rt10,rt6,rt6,rt377,rt378,rt0,rt2,rt3,rt40] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt98,rt3,rt98,rt33,rt33,rt33,rt98,rt33,rt33,rt33,rt98,rt33,rt379,rt41,rt41,rt3,rt40],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt0,rt2,rt5,rt2,rt2,rt65,rt736,rt39,rt5,rt0,rt5,rt1,rt3,rt2,rt3,rt1,rt0,rt0,rt0,rt377,rt378,rt2,rt1,rt42,rt40] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt98,rt98,rt98,rt33,rt33,rt33,rt98,rt33,rt33,rt33,rt98,rt33,rt379,rt41,rt41,rt42,rt40],
quote90 11937 144682931812 3882251614 200890821 1278166 0 0 0 0 0 0 [rt1,rt2,rt3,rt2,rt2,(239445647,1054946),rt2,(146327881,1808354),rt3,rt2,rt3,rt1,rt1,rt1,rt1,rt3,rt2,rt1,rt2,rt10,(71009273,3880270),rt1,rt2,rt978,rt979] [rt238,rt238,rt238,rt238,rt238,rt238,rt238,rt238,rt380,rt380,rt380,rt239,rt239,rt239,rt380,rt239,rt239,rt239,rt380,rt239,rt239,rt980,rt980,rt978,rt979],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt3,rt1,rt152,rt0,rt0,rt65,rt1,rt39,rt0,rt3,rt1,rt3,rt0,rt3,rt0,rt3,rt1,rt3,rt0,rt377,rt378,rt0,rt2,rt42,rt40] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt98,rt3,rt33,rt33,rt33,rt98,rt33,rt33,rt33,rt98,rt33,rt379,rt41,rt41,rt42,rt40],
quote90 11937 144479554386 3660445050 192626884 1346654 0 0 0 0 0 0 [rt1,rt8,rt2,rt2,rt1,(229595702,1110604),rt2,(140308470,1899056),rt0,rt3,(222670340,1149736),rt1,rt2,rt3,rt3,rt3,rt3,rt0,rt0,(101642432,2670283),(70443532,3911172),rt2,(256878508,969690),rt981,rt982] [rt240,rt240,rt240,rt240,rt240,rt240,rt240,rt240,rt381,rt381,rt381,rt241,rt241,rt241,rt381,rt241,rt241,rt241,rt381,rt241,rt241,rt983,rt983,rt981,rt982],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt3,rt1,rt0,rt0,rt3,rt3,rt3,rt39,rt6,rt3,rt6,rt15,rt0,rt0,rt3,rt15,rt3,rt3,rt0,rt377,rt378,rt0,rt0,rt42,rt40] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt15,rt5,rt33,rt33,rt33,rt6,rt33,rt33,rt33,rt10,rt33,rt379,rt41,rt41,rt42,rt40],
quote90 11937 145654025786 3535752626 214098910 1198170 0 0 0 0 0 0 [rt10,rt5,rt6,rt1,rt1,rt3,rt0,rt774,rt0,rt1,rt5,rt1,rt3,rt3,rt3,rt0,rt6,rt6,rt3,(107604077,2516237),(73710592,3732717),rt1,rt2,rt348,rt349] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt412,rt412,rt412,rt242,rt242,rt242,rt412,rt242,rt242,rt242,rt412,rt242,rt242,rt675,rt675,rt348,rt349],
quote90 2643 154333424249 13654496 250671290 991514 0 0 0 0 0 0 [rt2,rt2,rt3,rt2,rt2,rt2,rt1,rt350,rt0,rt3,rt2,rt1,rt3,rt1,rt3,rt2,rt1,rt0,rt0,(119074701,2260695),(89165382,3063462),rt1,rt1,rt351,rt352] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt382,rt382,rt382,rt298,rt298,rt298,rt382,rt298,rt298,rt298,rt382,rt298,(111135752,2431978),rt353,rt353,rt351,rt352],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt5,rt0,rt1,rt1,rt3,rt65,rt1,rt39,rt6,rt0,rt6,rt0,rt1,rt5,rt3,rt3,rt0,rt5,rt0,rt377,rt378,rt3,rt2,rt42,rt40] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt98,rt5,rt98,rt33,rt33,rt33,rt3,rt33,rt33,rt33,rt98,rt33,rt379,rt41,rt41,rt42,rt40],
quote90 11937 144567882405 4373997468 193903774 1336072 0 0 0 0 0 0 [rt1,rt2,rt5,rt2,rt1,(231117653,1102004),rt2,(141238551,1885041),rt2,rt1,rt0,rt0,rt0,rt2,rt1,rt2,rt3,rt0,rt0,(101996957,2660000),(70954481,3883263),rt2,rt2,rt984,rt985] [rt243,rt243,rt243,rt243,rt243,rt243,rt243,rt243,rt383,rt383,rt383,rt299,rt299,rt299,rt383,rt299,rt299,rt299,rt383,rt299,(88437681,3088682),rt986,rt986,rt984,rt985],
quote90 11937 147431854901 945412196 219256805 1169025 0 0 0 0 0 0 [rt2,rt1,rt8,rt0,rt1,rt2,rt2,rt153,rt3,rt3,rt1,rt1,rt0,rt3,rt0,rt1,rt3,rt0,rt0,rt987,rt988,rt2,rt1,rt174,rt175] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt190,rt190,rt190,rt94,rt94,rt94,rt190,rt94,rt94,rt94,rt190,rt94,rt989,rt176,rt176,rt174,rt175],
quote90 0 147374452577 0 218794581 1171637 0 0 0 0 0 0 [rt2,rt2,rt8,rt2,rt8,rt1,(322722066,738188),rt327,rt8,rt1,rt1,rt0,rt3,rt0,rt1,rt1,rt1,rt3,rt0,(108907816,2485132),(80546897,3401659),rt2,rt2,rt354,rt355] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt413,rt413,rt413,rt300,rt300,rt300,rt413,rt300,rt300,rt300,rt413,rt300,(100393672,2706506),rt356,rt356,rt354,rt355],
quote90 11937 147431854901 2908087761 202924386 1261313 0 0 0 0 0 0 [rt2,rt1,rt2,rt1,rt8,rt2,rt2,rt153,rt1,rt1,(238867922,1058210),rt1,rt0,rt2,rt1,rt0,rt0,rt0,rt3,rt987,rt988,rt2,rt2,rt174,rt175] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt190,rt0,rt190,rt94,rt94,rt94,rt190,rt94,rt94,rt94,rt190,rt94,rt989,rt176,rt176,rt174,rt175]]
private theorem success : checkAll pk2_13_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨35638577681575272,54109573392512600,49465569352316112,61694240377452024,44298241393978504,58018927532552768,56225924062616952,63704285515389808⟩,⟨35638577382157848,50711393178981600,45040931718261616,56649895328027104,41437459332427872,53914487024099080,49974949747931448,58988125252544368⟩,⟨27672289530916468,38639160654707808,41722453001843624,49051065041120208,36995645911636560,46097562722383320,45145438893115328,51505442224617568⟩,⟨19831961162578516,37503989057317656,41507435449511544,48292485173530704,33354194659634900,45155430255641640,45145434657661472,50847121854850320⟩,⟨16780125623950950,35256074937862504,39536933282398632,46322744741245648,30556097551827180,42797329376038600,43610584350035832,49206225237390728⟩,⟨16780125519156190,35028333148110444,34985571645914340,44109410675774264,28990646091591936,41940368539632912,40316264699271496,47490919223444712⟩,⟨14057282825320298,31632361779438632,34985567167832668,42411472028458576,28051370800245976,38922893800069520,39906206909393120,45867702024111592⟩,⟨14057282672271602,31632361626389936,32369531471969928,41064083094282384,26885196649286804,38315349311968248,37919783845140056,44671641030659704⟩,⟨8178841437451325,29734796337010872,29753490843061516,39497114607027488,21837523067738352,36627244999330192,35103320803929356,42854073217715136⟩,⟨8178840603119017,27305955513995804,29753490008729208,38399240672530000,21837522233406044,34960796623410080,35103319969597048,41980748167744992⟩,⟨8178840473343593,27305955384220380,29753489878953784,38399240542754576,21837522103630620,34960796493634656,35103319839821624,41980748037969568⟩,⟨7171161406367571,24937831857841688,29753485341540792,37328809732680536,21804081004565664,33336005603173548,35103315302408632,41129252390309688⟩,⟨7171160296109419,24937830747583536,25989763575420440,31728834530339704,20720159924070620,32713917548816740,32375885396799648,39492100432399488⟩,⟨7171160103025123,12368379624862158,18462322070611732,24693003421434984,15300559879801842,23747575854933304,24013085837018936,29718312350424568⟩,⟨4388687680,6644776204441573,8086492741422943,14731264557176834,9639755754241748,16357383998672758,17726244106977010,24443872351408024⟩]
private theorem credit : claim92 pk2_13_8_0_0 mn introIndices startCap (flat92 64900337214693808) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_8_0_0 lg 64900337214693808 ≤ 114074833056831297 := by decide +kernel
theorem cert : Cert pk2_13_8_0_0 vx1 114074833056831297 := approve _ lg mn tickets _ success 64900337214693808 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_13_8_0_0 114074833056831297 ≤ 118012306527941308 := by decide +kernel
end pk2_13_8_0_0_v
namespace pk2_13_8_8_0_v
private def lg : Ledger := ⟨vx1,vx46,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![679720457806,104297495296,17669385556,0],
vx0,
vx0,
vx47,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,965694385123,11147648797,124368312],
![29820556995439,0,172541572896,1127030043],
vx0,
![16087863752558,203814851790,0,0],
![19329874981764,165152182872,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706973976394,147432658804,25872311369,531600714]
  | some i => match i.val with
    | 1 => vx48
    | 3 => vx49
    | 4 => vx50
    | 5 => vx6
    | 7 => vx6
    | 9 => vx52
    | 10 => vx6
    | 12 => ![2136767921755,148755285993,25650400082,682948394]
    | 13 => vx51
    | 15 => vx53
    | 16 => ![3153358730433,155025992846,30138694911,472877030]
    | 17 => vx6
    | 18 => vx54
    | 23 => ![2706973976394,149043248445,25872311380,531600714]
    | 24 => vx55
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,(190996409,1360167),rt0,rt3,rt3,(119613884,2250336),(148022212,1786745),(73097359,3766214),rt1,rt2,(152119376,1739927),rt1,rt3,rt1,(243893898,1029810),rt0,rt3,rt0,rt3,(69437992,3969324),(36577389,7658193),rt1,rt1,rt289,rt173] [rt125,rt125,rt125,rt125,rt125,rt125,rt125,rt125,rt267,rt267,rt267,rt126,rt126,rt126,rt267,rt126,rt126,rt126,rt267,rt126,rt126,rt290,rt290,rt289,rt173],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt0,rt2,rt0,(241378531,1044024),rt1,(160918995,1639376),(199137286,1292699),(98339371,2766094),rt2,rt5,rt3,rt0,rt1,rt0,rt0,rt2,rt1,rt1,rt5,(79059653,3471301),(44733687,6238729),rt2,(236956930,1069008),rt705,rt706] [rt127,rt127,rt127,rt127,rt127,rt127,rt127,rt127,rt268,rt268,rt268,rt162,rt162,rt162,rt268,rt162,rt162,rt162,rt268,rt162,(73357205,3752020),rt707,rt707,rt705,rt706],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt1,rt2,rt8,rt2,rt2,(231385536,1100490),rt1,(141402258,1882575),rt0,rt0,rt1,rt3,rt0,rt3,rt1,rt1,rt3,rt1,rt3,(95474212,2849202),(57561849,4818109),rt2,(244564550,1026021),rt708,rt709] [rt128,rt128,rt128,rt128,rt128,rt128,rt128,rt128,rt269,rt269,rt269,rt163,rt163,rt163,rt269,rt163,rt163,rt163,rt269,rt163,(94393659,2882265),rt710,rt710,rt708,rt709],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt3,rt0,rt0,rt5,rt5,rt0,rt1,rt39,rt6,rt1,rt942,rt5,rt6,rt0,rt6,rt5,rt5,rt152,rt10,rt270,rt271,rt1,rt328,rt93,rt80] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt34,rt34,rt34,rt17,rt17,rt17,rt34,rt17,rt17,rt17,rt34,rt17,rt272,rt81,rt81,rt93,rt80],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt3,rt1,rt1,rt2,rt2,rt65,rt0,rt39,rt3,rt0,rt0,rt2,rt0,rt1,rt0,rt5,rt0,rt0,rt3,rt270,rt271,rt2,rt328,rt93,rt80] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt34,rt34,rt34,rt17,rt17,rt17,rt34,rt17,rt17,rt17,rt34,rt17,rt272,rt81,rt81,rt93,rt80],
quote90 11937 147486542085 3780012657 207412012 1235955 0 0 0 0 0 0 [rt1,rt2,rt0,rt2,rt2,rt1,(305932776,797218),(151077885,1751828),rt3,rt2,rt1,rt2,rt3,rt1,rt1,rt1,rt2,rt3,rt2,(99162333,2742222),(54784341,5068696),rt2,(246273875,1016362),rt711,rt712] [rt129,rt129,rt129,rt129,rt129,rt129,rt129,rt129,rt273,rt273,rt273,rt164,rt164,rt164,rt273,rt164,rt164,rt164,rt273,rt164,(89838921,3040119),rt713,rt713,rt711,rt712],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt3,rt0,rt5,rt5,rt0,rt65,rt1,rt39,rt1,rt10,rt942,rt5,rt1,rt1,rt1,rt0,rt3,rt0,rt1,rt270,rt271,rt3,rt328,rt93,rt80] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt34,rt34,rt34,rt17,rt17,rt17,rt34,rt17,rt17,rt17,rt34,rt17,rt272,rt81,rt81,rt93,rt80],
quote90 11937 148754497309 3497980887 217376200 1179651 0 0 0 0 0 0 [rt1,rt1,rt2,rt2,rt0,rt1,rt2,(158335750,1668894),rt1,rt0,(223297826,1146191),rt0,rt8,rt1,rt0,rt1,rt0,rt8,rt1,(101928861,2661975),(53692396,5175645),rt2,rt1,rt714,rt715] [rt130,rt130,rt130,rt130,rt130,rt130,rt130,rt130,rt274,rt274,rt274,rt131,rt131,rt131,rt274,rt131,rt131,rt131,rt274,rt131,rt131,rt716,rt716,rt714,rt715],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt0,rt5,rt1,rt0,rt0,rt65,rt3,rt39,rt3,rt0,rt5,rt3,rt5,rt5,rt0,rt10,rt5,rt0,rt3,rt270,rt271,rt3,rt1,rt93,rt80] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt34,rt34,rt17,rt17,rt17,rt6,rt17,rt17,rt17,rt6,rt17,rt272,rt81,rt81,rt93,rt80],
quote90 11937 148252713015 3435608548 214098910 1198170 0 0 0 0 0 0 [rt3,rt0,rt6,rt0,rt0,rt1,rt5,rt774,rt5,rt0,rt3,rt3,rt6,rt0,rt10,rt3,rt10,rt0,rt10,(101018931,2688369),(57617478,4813199),rt2,(247134349,1011500),rt717,rt718] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt275,rt275,rt275,rt165,rt165,rt165,rt275,rt165,rt165,rt165,rt275,rt165,(94484884,2879103),rt719,rt719,rt717,rt718],
quote90 1758 155025191008 6040582 250671290 991514 0 0 0 0 0 0 [rt2,rt2,rt3,rt2,rt1,rt1,rt2,rt350,rt1,rt1,rt1,rt1,rt5,rt0,rt3,rt2,rt1,rt0,rt0,(112489554,2399679),(73072268,3767584),rt2,rt1,rt720,rt721] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt276,rt276,rt276,rt166,rt166,rt166,rt276,rt166,rt166,rt166,rt276,rt166,(119828652,2246210),rt722,rt722,rt720,rt721],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt0,rt1,rt2,rt5,rt0,rt65,rt3,rt39,rt3,rt3,rt5,rt0,rt5,rt0,rt1,rt3,rt1,rt0,rt5,rt270,rt271,rt1,rt328,rt93,rt80] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt34,rt34,rt34,rt17,rt17,rt17,rt34,rt17,rt17,rt17,rt34,rt17,rt272,rt81,rt81,rt93,rt80],
quote90 11937 145749390969 4334771581 191009106 1360062 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt1,(227667441,1121500),rt2,(139130089,1916812),rt2,rt2,rt1,rt2,rt1,rt2,rt1,rt1,rt3,rt0,rt0,(94608114,2874832),(54967382,5050768),rt2,(244163141,1028289),rt723,rt724] [rt132,rt132,rt132,rt132,rt132,rt132,rt132,rt132,rt277,rt277,rt277,rt167,rt167,rt167,rt277,rt167,rt167,rt167,rt277,rt167,(90139084,3029716),rt725,rt725,rt723,rt724],
quote90 11937 149042435919 856641946 219256805 1169025 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt153,rt5,rt3,(224441699,1139727),rt0,rt0,rt3,rt0,rt2,rt1,rt0,rt0,rt726,rt727,rt2,rt783,rt320,rt321] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt82,rt82,rt82,rt168,rt168,rt168,rt82,rt168,rt168,rt168,rt82,rt168,rt728,rt322,rt322,rt320,rt321],
quote90 0 148971665069 0 218794581 1171637 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt1,rt1,rt1,rt327,rt2,rt0,rt1,rt5,rt0,rt1,rt3,rt2,rt0,rt1,rt1,(102322670,2650552),(64453784,4288783),rt2,(247738590,1008085),rt729,rt730] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt278,rt278,rt278,rt169,rt169,rt169,rt278,rt169,rt169,rt169,rt278,rt169,(105695502,2561772),rt731,rt731,rt729,rt730],
quote90 11937 147431854901 2908087761 219256805 1169025 0 0 0 0 0 0 [rt2,rt2,rt0,rt2,rt1,rt2,rt1,rt153,rt0,rt1,rt0,rt1,rt0,rt1,rt0,rt1,rt0,rt0,rt0,rt726,rt727,rt1,rt783,rt320,rt321] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt82,rt82,rt82,rt170,rt170,rt170,rt82,rt170,rt170,rt170,rt82,rt170,rt728,rt322,rt322,rt320,rt321]]
private theorem success : checkAll pk2_13_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨35638681083634472,54109676794571800,49465672754375312,61694343779511224,44298344796037704,58019030934611968,56226027464676152,63704388917449008⟩,⟨35638680760008920,50711496556832672,45041035096112688,56649998705878176,41437562710278944,53914590401950152,49975053125782520,58988228630395440⟩,⟨19832069114787968,39544507275260200,41722556718599216,49051168757875800,37037791063347392,46092812339995360,45145542609870920,51505545941373160⟩,⟨19832045682758472,37504073577497608,41507519969691496,48292569693710656,33354279179814852,45155514775821592,45145519177841424,50847206375030272⟩,⟨16780189731657582,35256139045569136,39536997390105264,46322808848952280,30556161659533812,42797393483745232,43610648457742464,49206289345097360⟩,⟨16780188085506886,35028395714461140,34985634212265036,44109473242124960,28990708657942632,41940431105983608,40316327265622192,47490981789795408⟩,⟨14057325256351700,31632404210470040,34985609598864076,42411514459489984,28051413231277384,38922936231100928,39906249340424528,45867744455143000⟩,⟨14057325097482740,31632404051601080,32369573897181068,41064125519493528,26885239074497948,38315391737179392,37919826270351240,44671683455870848⟩,⟨8178861043556161,29734815943115704,29753510449166348,39497134213132320,21837542673843188,36627264605435032,35103340410034228,42854092823819976⟩,⟨8178860251860045,27305975162736824,29753509657470232,38399260321271024,21837541882147072,34960816272151104,35103339618338112,41980767816486032⟩,⟨8178859968915121,27305974879791900,29753509374525308,38399260038326104,21837541599202148,34960815989206180,35103339335393188,41980767533541112⟩,⟨7171160232337742,24937830683811844,29753484167510948,37328808558650688,21804079830535836,33336004429143700,35103314128378828,41129251216279864⟩,⟨7171157921735142,24937828373209244,25989761201046144,31728832155965436,20720157549696340,32713915174442448,32375883022425388,39492098058025216⟩,⟨4998404511835114,17515583553752056,10136662083233104,24693001095640012,15300557554006866,23747573529138316,24013083511223964,29718310024629588⟩,⟨1861512976,6644773677266869,8086490214248239,14731262030002130,9639753227067044,16357381471498054,17726241579802306,24443869824233320⟩]
private theorem credit : claim92 pk2_13_8_8_0 mn introIndices startCap (flat92 64900437794195280) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_8_8_0 lg 64900437794195280 ≤ 110111310751630330 := by decide +kernel
theorem cert : Cert pk2_13_8_8_0 vx1 110111310751630330 := approve _ lg mn tickets _ success 64900437794195280 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_13_8_8_0 110111310751630330 ≤ 114048784222740341 := by decide +kernel
end pk2_13_8_8_0_v
namespace pk2_13_9_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1523900824038,35132670010,20468072689,0],
![0,104694180942,0,0],
vx0,
![0,0,0,943914744],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1144179028681,4072065196,0],
![47472727308128,0,188287562766,1240244758],
vx0,
vx24,
![20135171095349,154953035447,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx29
  | some i => match i.val with
    | 1 => ![339162325881,51041092743,8669967154,546762889]
    | 3 => ![767009090207,58285707578,12759173074,270022592]
    | 4 => ![1439923156079,52578385776,19735360689,354778694]
    | 5 => vx3
    | 7 => vx3
    | 9 => ![2200961652906,144683740463,23705125274,661684732]
    | 10 => vx3
    | 12 => ![2171285159858,144480360298,22729981199,671514828]
    | 13 => vx3
    | 15 => ![2342662260485,145655122045,25263680409,631362434]
    | 16 => ![3153358506610,154334227884,30138694949,482850491]
    | 17 => ![2044025258485,144073288906,19536084202,714398587]
    | 18 => ![2198087483754,144568671256,22880653749,662636870]
    | 23 => vx29
    | 24 => ![2701267297840,147375235750,25817768932,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt771,rt1,rt5,rt668,rt463,rt618,rt464,rt0,rt0,(166793592,1572248),rt0,rt0,rt3,rt1,rt0,rt3,rt0,rt0,(76136340,3610056),(52766464,5266335),rt2,rt315,rt96,rt91] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt375,rt375,rt375,rt237,rt237,rt237,rt375,rt237,rt237,rt237,rt375,rt237,rt237,rt101,rt101,rt96,rt91],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt1,rt2,rt3,(242107482,1039905),rt3,rt465,rt772,rt466,rt0,rt3,rt0,rt0,rt0,rt1,rt1,rt2,rt0,rt0,rt5,(85758001,3188994),(60922762,4544774),rt2,rt1,rt345,rt346] [rt35,rt35,rt35,rt35,rt35,rt35,rt35,rt35,rt376,rt376,rt376,rt297,rt297,rt297,rt376,rt297,rt297,rt297,rt376,rt297,(75934144,3619653),rt347,rt347,rt345,rt346],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt8,rt1,rt8,rt1,rt2,rt1,rt1,(141699238,1878100),rt3,rt5,(223831703,1143174),rt3,rt3,rt3,rt0,rt0,rt3,rt1,rt1,(102172560,2654906),(73750924,3730514),rt1,rt2,(150659839,1756605),(145573475,1819721)] [rt529,rt529,rt529,rt529,rt529,rt529,rt529,rt529,rt801,rt801,rt801,rt626,rt626,rt626,rt801,rt626,rt626,rt626,rt801,rt626,(91923168,2967885),(150659910,1756604),(150659910,1756604),(150659839,1756605),(145573475,1819721)],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt3,rt1,rt3,rt0,rt0,rt3,rt0,rt39,rt3,rt0,rt0,rt0,rt10,rt0,rt5,rt15,rt3,rt5,rt6,rt377,rt378,rt0,rt2,rt42,rt40] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt98,rt98,rt3,rt33,rt33,rt33,rt3,rt33,rt33,rt33,rt3,rt33,rt379,rt41,rt41,rt42,rt40],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt3,rt2,rt1,(296001220,832137),(267617546,931932),rt65,rt1,rt39,rt3,rt0,rt1,rt2,rt0,rt2,rt0,rt0,rt0,rt3,rt5,rt377,rt378,rt8,rt2,rt42,rt40] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt98,rt98,rt98,rt33,rt33,rt33,rt98,rt33,rt33,rt33,rt98,rt33,rt379,rt41,rt41,rt42,rt40],
quote90 11937 144682931812 3882251614 200890821 1278166 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt2,rt1,(296314019,831037),(146327881,1808354),rt0,rt2,rt1,rt1,rt0,rt2,rt2,rt1,rt2,rt1,rt2,rt10,(71009273,3880270),rt1,rt0,rt978,rt979] [rt238,rt238,rt238,rt238,rt238,rt238,rt238,rt238,rt380,rt380,rt380,rt239,rt239,rt239,rt380,rt239,rt239,rt239,rt380,rt239,rt239,rt980,rt980,rt978,rt979],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt3,rt1,rt5,rt3,rt0,rt65,rt1,rt39,rt0,rt6,rt1,rt10,rt0,rt1,rt1,rt0,rt0,rt0,rt0,rt377,rt378,rt1,rt2,rt42,rt40] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt98,rt98,rt3,rt33,rt33,rt33,rt3,rt33,rt33,rt33,rt3,rt33,rt379,rt41,rt41,rt42,rt40],
quote90 11937 144479554386 3660445050 192626884 1346654 0 0 0 0 0 0 [rt1,rt2,rt2,rt1,rt5,rt1,rt2,(140308470,1899056),rt1,rt0,(222670340,1149736),rt0,rt1,rt0,rt0,rt3,rt1,rt8,rt3,(101642432,2670283),(70443532,3911172),rt8,(256878508,969690),rt981,rt982] [rt240,rt240,rt240,rt240,rt240,rt240,rt240,rt240,rt381,rt381,rt381,rt241,rt241,rt241,rt381,rt241,rt241,rt241,rt381,rt241,rt241,rt983,rt983,rt981,rt982],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt1,rt0,rt0,rt1,rt1,rt65,rt5,rt39,rt5,rt0,rt3,rt15,rt0,rt6,rt1,rt6,rt3,rt0,rt0,rt377,rt378,rt0,rt3,rt42,rt40] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt15,rt6,rt33,rt33,rt33,rt10,rt33,rt33,rt33,rt5,rt33,rt379,rt41,rt41,rt42,rt40],
quote90 11937 145654025786 3535752626 202924386 1261313 0 0 0 0 0 0 [rt15,rt0,rt15,rt1,rt3,rt0,rt1,rt3,rt3,rt3,rt3,rt3,rt6,rt0,rt3,rt3,rt15,rt6,rt5,(107604077,2516237),(73710592,3732717),rt1,(259641539,959975),rt348,rt349] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt412,rt412,rt412,rt242,rt242,rt242,rt412,rt242,rt242,rt242,rt3,rt242,rt242,rt675,rt3,rt348,rt349],
quote90 2643 154333424249 13654496 255412597 974844 0 0 0 0 0 0 [rt1,rt8,rt0,rt1,rt2,rt2,rt1,rt350,rt1,rt3,rt2,rt1,rt0,rt0,rt0,rt1,rt3,rt1,rt1,(119074701,2260695),(89165382,3063462),rt2,rt2,rt351,rt352] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt382,rt382,rt382,rt298,rt298,rt298,rt382,rt298,rt298,rt298,rt382,rt298,(111135752,2431978),rt353,rt353,rt351,rt352],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt1,rt0,rt1,rt1,rt0,rt65,rt0,rt39,rt5,rt0,rt5,rt3,rt1,rt0,rt1,rt3,rt5,rt0,rt0,rt377,rt378,rt3,rt776,rt42,rt40] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt3,rt98,rt33,rt33,rt33,rt98,rt33,rt33,rt33,rt3,rt33,rt379,rt41,rt41,rt42,rt40],
quote90 11937 144567882405 4373997468 193903774 1336072 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt2,(231117653,1102004),rt1,(141238551,1885041),rt1,rt2,rt1,rt2,rt1,rt1,rt2,rt2,rt0,rt3,rt0,(101996957,2660000),(70954481,3883263),rt2,rt2,rt984,rt985] [rt243,rt243,rt243,rt243,rt243,rt243,rt243,rt243,rt383,rt383,rt383,rt299,rt299,rt299,rt383,rt299,rt299,rt299,rt383,rt299,(88437681,3088682),rt986,rt986,rt984,rt985],
quote90 11937 147431854901 945412196 219256805 1169025 0 0 0 0 0 0 [rt2,rt8,rt2,rt2,rt1,rt2,rt2,rt153,rt1,rt3,(238867922,1058210),rt0,rt3,rt0,rt3,rt2,rt3,rt1,rt1,rt987,rt988,rt2,rt1,rt174,rt175] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt190,rt190,rt190,rt94,rt94,rt94,rt190,rt94,rt94,rt94,rt190,rt94,rt989,rt176,rt176,rt174,rt175],
quote90 0 147374452577 0 202924386 1261313 0 0 0 0 0 0 [rt1,rt1,rt1,rt2,rt8,(260785483,955953),(322722066,738188),rt327,rt2,rt0,rt1,rt3,rt1,rt2,rt0,rt2,rt0,rt0,rt0,(108907816,2485132),(80546897,3401659),rt2,rt2,rt354,rt355] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt413,rt0,rt413,rt300,rt300,rt300,rt413,rt300,rt300,rt300,rt413,rt300,(100393672,2706506),rt356,rt356,rt354,rt355],
quote90 11937 147431854901 2124575134 219256805 1169025 0 0 0 0 0 0 [rt1,rt2,rt5,rt8,rt1,(261336417,954016),rt0,rt153,rt1,rt0,(238867922,1058210),rt1,rt0,rt0,rt0,rt1,rt0,rt3,rt3,rt987,rt988,rt2,rt2,rt174,rt175] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt190,rt190,rt190,rt94,rt94,rt94,rt190,rt94,rt94,rt94,rt0,rt94,rt989,rt176,rt176,rt174,rt175]]
private theorem success : checkAll pk2_13_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33828151257107724,52299146968045040,47655142927848560,59883813952984488,42487814969510960,56208501108085208,54415497638149408,61893859090922256⟩,⟨33828150957690300,48900966754514056,43230505293794064,54839468903559552,39627032907960320,52104060599631520,48164523323463904,57177698828076832⟩,⟨18021539283668152,37733977444140376,39912026887479400,47240638926755992,35227261232227588,44282282508875536,43335012778751096,49695016110253344⟩,⟨18021535048214296,35693562942953432,39697009335147320,46482059059166488,31543768545270684,43345004141277424,43335008543297240,49036695740486096⟩,⟨14969699509586730,33445648823498296,37726507168034416,44512318626881432,28745671437462960,40986903261674384,41800158235671616,47395799123026512⟩,⟨14969699404791962,33217907033746224,33175145531550112,42298984561410040,27180219977227708,40129942425268696,38505838584907264,45680493109080488⟩,⟨12246856710956076,29821935665074408,33175141053468440,40601045914094352,26240944685881748,37112467685705296,38095780795028888,44057275909747368⟩,⟨12246856557907372,29821935512025704,30559105357605692,39253656979918160,25074770534922568,36504923197604016,36109357730775880,42861214916295472⟩,⟨6368415323087094,27924370222646644,27943064728697284,37686688492663264,20027096953374120,34816818884965964,33292894689565164,41043647103350912⟩,⟨6368414488754786,25495529399631568,27943063894364976,36588814558165768,20027096119041812,33150370509045844,33292893855232856,40170322053380776⟩,⟨6368414358979402,25495529269856184,27943063764589592,36588814428390384,20027095989266428,33150370379270460,33292893725457472,40170321923605392⟩,⟨5360735252166784,23127405703640888,27943059187339992,35518383578479736,19993654850364876,31525579448972744,33292889148207872,39318826236108904⟩,⟨5360734141908636,23127404593382740,24179337421219644,29918408376138968,18909733769869832,30903491394615940,30565459242598888,37681674278198704⟩,⟨3378897665492822,15119907445239142,9300955361705696,22882577267234204,13490133725601058,21937149700732512,22202659682818156,27907886196223788⟩,⟨3773660516,6454522149785946,7262048823760146,13716567199885576,8844026332256664,15371401137059214,16106071382356294,22633446187158840⟩]
private theorem credit : claim92 pk2_13_9_0_0 mn introIndices startCap (flat92 63089903165098192) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_9_0_0 lg 63089903165098192 ≤ 112264399007235681 := by decide +kernel
theorem cert : Cert pk2_13_9_0_0 vx1 112264399007235681 := approve _ lg mn tickets _ success 63089903165098192 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_13_9_0_0 112264399007235681 ≤ 116052872429595748 := by decide +kernel
end pk2_13_9_0_0_v
namespace pk2_13_9_8_0_v
private def lg : Ledger := ⟨vx1,vx46,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![679720457806,104297495296,6496524718,0],
![0,0,11172860838,0],
vx0,
vx47,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,965694385123,11147648797,1251398354],
![29820556995439,0,172541572896,0],
vx0,
![16087863752558,368967034661,0,0],
![19329874981764,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706973976394,147432658804,25872311412,531600714]
  | some i => match i.val with
    | 1 => vx48
    | 3 => vx49
    | 4 => vx50
    | 5 => ![2044025245433,144073273968,19536084374,714398786]
    | 7 => vx62
    | 9 => vx52
    | 10 => vx62
    | 12 => ![2136767921755,148755285993,25650400082,682948394]
    | 13 => ![2044025245433,144073273968,19536084311,714398490]
    | 15 => vx53
    | 16 => ![3153358730433,155025992846,30138694911,472877031]
    | 17 => vx62
    | 18 => vx54
    | 23 => ![2706973976394,149043248445,25872311412,531600714]
    | 24 => vx55
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,(190996409,1360167),rt3,rt3,rt3,(119613884,2250336),(148022212,1786745),(73097359,3766214),rt0,rt2,(152119376,1739927),rt2,rt1,rt0,(243893898,1029810),rt0,rt0,rt1,rt5,(69437992,3969324),(36577389,7658193),rt2,rt778,rt289,rt173] [rt125,rt125,rt125,rt125,rt125,rt125,rt125,rt125,rt267,rt267,rt267,rt126,rt126,rt126,rt267,rt126,rt126,rt126,rt267,rt126,rt126,rt290,rt290,rt289,rt173],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt1,rt1,rt0,rt1,rt0,(160918995,1639376),rt0,(98339371,2766094),rt3,rt1,rt5,rt3,rt1,rt3,rt0,rt2,rt0,rt5,rt0,(79059653,3471301),(44733687,6238729),rt1,(236956930,1069008),rt705,rt706] [rt127,rt127,rt127,rt127,rt127,rt127,rt127,rt127,rt268,rt268,rt268,rt162,rt162,rt162,rt268,rt162,rt162,rt162,rt268,rt162,(73357205,3752020),rt707,rt707,rt705,rt706],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt1,rt2,rt1,rt2,rt1,(231385536,1100490),rt2,(141402258,1882575),rt0,rt0,rt1,rt1,rt1,rt3,rt1,rt1,rt0,rt0,rt0,(95474212,2849202),(57561849,4818109),rt8,(244564550,1026021),rt708,rt709] [rt128,rt128,rt128,rt128,rt128,rt128,rt128,rt128,rt269,rt269,rt269,rt163,rt163,rt163,rt269,rt163,rt163,rt163,rt269,rt163,(94393659,2882265),rt710,rt710,rt708,rt709],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt10,rt0,rt5,rt3,rt1,rt0,rt1,rt39,rt5,rt0,rt0,rt0,rt5,rt0,rt5,rt6,rt3,rt5,rt3,rt270,rt271,rt2,rt328,(137443648,1942224),rt80] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt34,rt34,rt34,rt17,rt17,rt17,rt34,rt17,rt17,rt17,rt34,rt17,rt272,rt81,rt81,(137443648,1942224),rt80],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt0,(315098077,764993),rt0,rt2,rt2,rt65,rt736,rt39,rt0,rt1,rt3,rt8,rt5,rt2,rt1,rt0,rt1,rt3,rt0,rt270,rt271,rt1,rt328,rt93,rt80] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt34,rt34,rt34,rt17,rt17,rt17,rt34,rt17,rt17,rt17,rt34,rt17,rt272,rt81,rt81,rt93,rt80],
quote90 11937 147486542085 3780012657 207412012 1235955 0 0 0 0 0 0 [rt1,rt2,rt0,rt2,rt2,(247218380,1011025),rt2,(151077885,1751828),rt3,rt2,rt0,rt2,rt1,rt1,rt2,rt0,rt1,rt0,rt1,(99162333,2742222),(54784341,5068696),rt8,(246273875,1016362),rt711,rt712] [rt129,rt129,rt129,rt129,rt129,rt129,rt129,rt129,rt273,rt273,rt273,rt164,rt164,rt164,rt273,rt164,rt164,rt164,rt273,rt164,(89838921,3040119),rt713,rt713,rt711,rt712],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt6,rt3,rt6,rt0,rt3,rt65,rt3,rt39,rt1,rt3,rt942,rt6,rt0,rt0,rt1,rt3,rt1,rt2,rt0,rt270,rt271,rt0,rt328,rt93,rt80] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt34,rt34,rt34,rt17,rt17,rt17,rt34,rt17,rt17,rt17,rt34,rt17,rt272,rt81,rt81,rt93,rt80],
quote90 11937 148754497309 3497980887 217376200 1179651 0 0 0 0 0 0 [rt0,rt0,rt2,rt1,rt1,rt2,rt1,(158335750,1668894),rt3,rt1,rt0,rt3,rt8,rt0,rt2,rt1,rt0,rt2,rt0,(101928861,2661975),(53692396,5175645),rt1,rt1,rt714,rt715] [rt130,rt130,rt130,rt130,rt130,rt130,rt130,rt130,rt274,rt274,rt274,rt131,rt131,rt131,rt274,rt131,rt131,rt131,rt274,rt131,rt131,rt716,rt716,rt714,rt715],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt1,rt5,rt0,rt0,rt5,rt65,rt1,rt39,rt3,rt0,rt6,rt5,rt1,rt10,rt0,rt10,rt5,rt0,rt3,rt270,rt271,rt1,rt3,rt93,rt80] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt34,rt6,rt6,rt17,rt17,rt17,rt34,rt17,rt17,rt17,rt34,rt17,rt272,rt81,rt81,rt93,rt80],
quote90 11937 148252713015 3435608548 214098910 1198170 0 0 0 0 0 0 [rt10,rt0,rt5,rt1,rt3,rt0,rt0,rt774,rt1,rt0,rt5,rt1,rt6,rt1,rt6,rt0,rt3,rt3,rt15,(101018931,2688369),(57617478,4813199),rt2,rt1,rt717,rt718] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt275,rt275,rt275,rt165,rt165,rt165,rt275,rt165,rt165,rt165,rt275,rt165,(94484884,2879103),rt719,rt719,rt717,rt718],
quote90 1758 155025191008 6040582 250671290 991514 0 0 0 0 0 0 [rt2,rt2,rt0,rt2,rt1,rt2,rt1,rt350,rt0,rt0,(246433367,1015461),rt1,rt0,rt1,rt3,rt1,rt1,rt3,rt3,(112489554,2399679),(73072268,3767584),rt8,rt2,rt720,rt721] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt276,rt276,rt276,rt166,rt166,rt166,rt276,rt166,rt166,rt166,rt276,rt166,(119828652,2246210),rt722,rt722,rt720,rt721],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt0,rt3,rt0,rt3,rt0,rt65,rt5,rt39,rt6,rt0,rt6,rt1,rt0,rt1,rt5,rt6,rt3,rt0,rt3,rt270,rt271,rt1,rt328,rt93,rt80] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt34,rt34,rt34,rt17,rt17,rt17,rt34,rt17,rt17,rt17,rt34,rt17,rt272,rt81,rt81,rt93,rt80],
quote90 11937 145749390969 4334771581 191009106 1360062 0 0 0 0 0 0 [rt1,rt2,rt3,rt1,rt1,rt1,rt2,(139130089,1916812),rt8,rt2,rt1,rt1,rt1,rt1,rt2,rt2,rt1,rt5,rt0,(94608114,2874832),(54967382,5050768),rt1,(244163141,1028289),rt723,rt724] [rt132,rt132,rt132,rt132,rt132,rt132,rt132,rt132,rt277,rt277,rt277,rt167,rt167,rt167,rt277,rt167,rt167,rt167,rt277,rt167,(90139084,3029716),rt725,rt725,rt723,rt724],
quote90 11937 149042435919 856641946 219256805 1169025 0 0 0 0 0 0 [rt1,rt2,rt8,rt2,rt2,rt2,rt2,rt153,rt1,rt5,rt1,rt0,rt5,rt5,rt1,rt1,rt1,rt0,rt1,rt726,rt727,rt2,rt783,rt320,rt321] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt82,rt82,rt82,rt168,rt168,rt168,rt82,rt168,rt168,rt168,rt82,rt168,rt728,rt322,rt322,rt320,rt321],
quote90 0 148971665069 0 218794581 1171637 0 0 0 0 0 0 [rt2,rt8,rt2,rt1,rt2,rt1,rt1,rt327,rt2,rt0,rt3,rt3,rt2,rt3,rt3,rt1,rt1,rt1,rt3,(102322670,2650552),(64453784,4288783),rt2,(247738590,1008085),rt729,rt730] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt278,rt278,rt278,rt169,rt169,rt169,rt278,rt169,rt169,rt169,rt278,rt169,(105695502,2561772),rt731,rt731,rt729,rt730],
quote90 11937 147431854901 2124575134 202924386 1261313 0 0 0 0 0 0 [rt0,rt8,rt3,rt8,rt1,rt1,rt1,rt153,rt5,rt0,(224441699,1139727),rt2,rt3,rt0,rt1,rt0,rt5,rt0,rt5,rt726,rt727,rt2,rt783,rt320,rt321] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt82,rt82,rt82,rt170,rt170,rt170,rt82,rt170,rt170,rt170,rt82,rt170,rt728,rt322,rt322,rt320,rt321]]
private theorem success : checkAll pk2_13_9_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33828145916742620,52299141627679952,47655137587483464,59883808612619376,42487809629145856,56208495767720120,54415492297784304,61893853750557160⟩,⟨33828145593117068,48900961389940824,43230499929220840,54839463538986328,39627027543387096,52104055235058304,48164517958890672,57177693463503600⟩,⟨25752639257163980,36841339111782240,39912021116604384,47240633155880984,35227255461352588,44282276738000528,43335007007876096,49695010339378336⟩,⟨18021530043249704,35693557937988844,39697004330182728,46482054054201896,31543763540306084,43344999136312824,43335003538332656,49036690735521504⟩,⟨14969695868615504,33445645182527064,37726503527063192,44512314985910208,28745667796491728,40986899620703160,41800154594700384,47395795482055280⟩,⟨14969694222464808,33217901851419040,33175140349222960,42298979379082888,27180214794900552,40129937242941536,38505833402580120,45680487926753328⟩,⟨12246852881155510,29821931835273848,33175137223667880,40601042084293784,26240940856081184,37112463855904736,38095776965228336,44057272079946800⟩,⟨12246852722286550,29821931676404888,30559101521984876,39253653144297336,25074766699301752,36504919361983200,36109353895155040,42861211080674648⟩,⟨6368413063340230,27924367962899784,27943062468950420,37686686232916400,20027094693627256,34816816625219108,33292892429818292,41043644843604048⟩,⟨6368412271644110,25495527182520896,27943061677254300,36588812341055104,20027093901931136,33150368291935176,33292891638122172,40170319836270096⟩,⟨6368411988699178,25495526899575964,27943061394309368,36588812058110168,20027093618986204,33150368008990244,33292891355177240,40170319553325160⟩,⟨5360734294924058,23127404746398172,27943058230097272,35518382621237020,19993653893122152,31525578491730028,33292888190965144,39318825278866176⟩,⟨5360731984321458,23127402435795572,24179335263632472,29918406218551780,18909731612282656,30903489237028772,30565457085011704,37681672120611528⟩,⟨1779782116,12023775982566286,16651893803572662,22882575154395924,13490131612762774,21937147587894232,22202657569979872,27907884083385504⟩,⟨1668743152,6454520044868582,7262046718842782,13716565094968212,8844024227339300,15371399032141850,16106069277438930,22633444082241476⟩]
private theorem credit : claim92 pk2_13_9_8_0 mn introIndices startCap (flat92 63089902627303424) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_9_8_0 lg 63089902627303424 ≤ 108300775584595413 := by decide +kernel
theorem cert : Cert pk2_13_9_8_0 vx1 108300775584595413 := approve _ lg mn tickets _ success 63089902627303424 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_13_9_8_0 108300775584595413 ≤ 112089249006955480 := by decide +kernel
end pk2_13_9_8_0_v
namespace pk2_16_16_16_0_v
private def lg : Ledger := ⟨vx1,![1297430615240,155453906910,3219931837,646892395],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![5639240378631,88591872711,40969150237,0],
vx0,
![0,0,2352622152,0],
![0,109024326344,0,501882359],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,491742987227,286433181,2737450521],
![3455516560599,0,121301748051,0],
![0,93765290071,22368604378,0],
![32017891965978,464703868139,0,0],
![23136688578750,191130570590,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![4030791126132,168025977260,29283777674,465743168]
  | some i => match i.val with
    | 1 => ![339162344146,51041095206,8669966994,546762889]
    | 3 => ![807376612809,56765299641,12071549587,286428045]
    | 4 => ![1471964133802,52578385776,19235937787,354778694]
    | 5 => vx63
    | 7 => ![2981228574282,165167383862,21658692557,641556946]
    | 9 => ![3258447458694,187720154750,23748346474,584079722]
    | 10 => vx63
    | 12 => ![3275778403746,192777525530,23878985949,581075730]
    | 13 => vx63
    | 15 => ![3233268963042,201183520910,27404919101,588443782]
    | 16 => ![4596820644042,216517490318,33836894474,404457408]
    | 17 => ![2981228574282,165167383862,21658692557,641556946]
    | 18 => ![3350315206434,169823417354,24440838373,568156214]
    | 23 => ![4030791126132,205662775118,29283777674,465742958]
    | 24 => ![4021734930042,204324388898,29217983497,466734420]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt0,rt1,rt0,(162875283,1617022),(120099926,2240999),(148623689,1779872),(73394385,3749989),rt2,rt2,rt2,rt0,rt0,rt1,rt2,rt3,rt1,rt0,rt0,(129909768,2055747),(138703547,1923240),(196480095,1314721),(121356921,2216849),rt195,rt151] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt615,rt0,rt615,rt202,rt202,rt202,rt615,rt202,rt202,rt202,rt1,rt202,rt202,rt64,rt64,rt195,rt151],
quote90 11937 56764515659 8132172223 236696988 1070477 182902212 1427248 154763391 1709715 106827818 2534757 [rt0,(246636743,1014311),rt0,(231689058,1098775),rt0,(154459346,1713189),rt5,(94391808,2882329),rt3,rt0,rt2,rt1,rt0,rt0,rt5,rt2,rt3,rt1,rt5,(137913492,1935144),(147629395,1791234),(205052622,1249287),(126651785,2115124),(128657842,2076583),(135140823,1976924)] [rt203,rt203,rt203,rt203,rt203,rt203,rt203,rt203,rt899,rt899,rt1,rt204,rt204,rt204,rt1,rt204,rt204,rt204,rt0,rt204,rt204,(115144625,2336334),(117900076,2283262),(128657842,2076583),(135140823,1976924)],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt2,rt8,rt2,rt2,rt1,rt0,rt2,(138616427,1924552),rt0,rt0,rt2,rt3,rt1,rt0,rt1,rt1,rt1,rt2,rt2,(154770876,1709629),(160298821,1646463),(217220541,1180531),(134167362,1991592),(130636311,2044799),(136494362,1956528)] [rt205,rt205,rt205,rt205,rt205,rt205,rt205,rt205,rt2,rt1,rt2,rt206,rt206,rt206,rt2,rt206,rt206,rt206,rt1,rt206,rt206,(119722509,2248250),(124896323,2148850),(130636311,2044799),(136494362,1956528)],
quote90 11937 165166312335 3297673611 183548171 1421895 0 0 0 0 0 0 [rt5,rt0,rt0,rt0,rt3,rt5,rt1,rt340,rt6,rt3,rt3,rt3,rt6,rt3,rt6,rt10,rt6,rt3,rt6,rt341,rt400,rt0,rt802,rt384,rt385] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt3,rt0,rt3,rt26,rt26,rt26,rt0,rt26,rt26,rt26,rt0,rt26,rt5,rt64,rt803,rt384,rt385],
quote90 11937 165166312335 3653975928 183548171 1421895 0 0 0 0 0 0 [rt1,rt2,rt1,rt8,rt2,rt900,rt2,rt340,rt3,rt3,rt2,rt1,rt0,rt8,rt1,rt1,rt2,rt1,rt3,rt341,rt400,(221099004,1158615),rt802,rt384,rt385] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt401,rt401,rt401,rt26,rt26,rt26,rt2,rt26,rt26,rt26,rt401,rt26,rt26,rt64,rt803,rt384,rt385],
quote90 11937 187719344133 2312847348 201257103 1275131 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,rt2,(239882226,1052479),(296854285,829137),(146594679,1804334),rt0,rt2,rt2,rt1,rt0,rt2,rt2,rt3,rt2,rt5,rt1,(157811998,1674879),(169621926,1539929),(226174600,1129935),(139697882,1908257),(132092215,2022861),(137490396,1941520)] [rt207,rt207,rt207,rt207,rt207,rt207,rt207,rt207,rt2,rt402,rt402,rt208,rt208,rt208,rt402,rt208,rt208,rt208,rt402,rt208,rt208,(119276349,2256821),(130044680,2053714),(132092215,2022861),(137490396,1941520)],
quote90 11937 165166312335 3802813274 183548171 1421895 0 0 0 0 0 0 [rt6,rt0,rt0,rt1,rt0,rt1,rt0,rt340,rt0,rt10,rt1,rt5,rt1,rt3,rt5,rt0,rt0,rt0,rt0,rt341,rt400,rt0,rt802,rt384,rt385] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt2,rt2,rt2,rt26,rt26,rt26,rt2,rt26,rt26,rt26,rt1,rt26,rt26,rt64,rt803,rt384,rt385],
quote90 11937 192776721696 1824968176 202364216 1265956 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,rt3,(241201815,1045022),rt2,(147401095,1793842),rt0,rt0,rt3,rt5,rt1,rt5,rt0,rt5,rt1,rt2,rt3,(158119385,1671367),(169952316,1536154),(226491912,1128142),(139893871,1905303),(132143809,2022084),(137525693,1940988)] [rt209,rt209,rt209,rt209,rt209,rt209,rt209,rt209,rt459,rt2,rt459,rt210,rt210,rt210,rt459,rt210,rt210,rt210,rt459,rt210,rt210,(120631848,2230779),(130227127,2050965),(132143809,2022084),(137525693,1940988)],
quote90 11937 165166312335 3943184222 183548171 1421895 0 0 0 0 0 0 [rt0,rt0,rt3,rt1,rt1,rt1,rt5,rt340,rt6,rt0,rt0,rt15,rt0,rt6,rt3,rt15,rt3,rt0,rt1,rt341,rt400,rt3,rt802,rt384,rt385] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt0,rt1,rt5,rt26,rt26,rt26,rt0,rt26,rt26,rt26,rt3,rt26,rt26,rt64,rt803,rt384,rt385],
quote90 11937 201182647904 1395878846 202924386 1261313 0 0 0 0 0 0 [rt3,rt1,rt3,rt1,rt5,rt0,rt5,(169166111,1545138),rt0,rt0,rt5,rt0,rt10,rt0,rt3,rt1,rt10,rt5,rt10,(166415697,1576566),(169141931,1545414),(225713605,1132540),(139413146,1912547),(132017259,2023991),(137439116,1942292)] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt1,rt1,rt3,rt530,rt530,rt530,rt0,rt530,rt530,rt530,rt2,rt530,rt530,(122884841,2187495),(129779620,2057708),(132017259,2023991),(137439116,1942292)],
quote90 0 216516666535 0 250671290 991514 0 0 0 0 0 0 [rt2,rt2,rt3,rt8,rt2,rt2,rt1,(208869667,1227719),rt0,rt1,rt0,rt0,rt0,rt1,rt1,rt3,rt1,rt8,rt3,(181549758,1438457),(195136129,1325859),(250678848,991487),(154833054,1708919),(136076535,1962824),(140216207,1900446)] [rt531,rt531,rt531,rt531,rt531,rt531,rt531,rt531,rt2,rt2,rt2,rt532,rt532,rt532,rt2,rt532,rt532,rt532,rt8,rt532,rt532,(126994729,2108535),(141287767,1884300),(136076535,1962824),(140216207,1900446)],
quote90 11937 165166312335 3730628123 183548171 1421895 0 0 0 0 0 0 [rt3,rt3,rt1,rt0,rt0,rt0,rt2,rt340,rt6,rt1,rt0,rt3,rt3,rt5,rt3,rt10,rt1,rt2,rt0,rt341,rt400,rt0,rt802,rt384,rt385] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt2,rt401,rt2,rt26,rt26,rt26,rt2,rt26,rt26,rt26,rt1,rt26,rt26,rt64,rt803,rt384,rt385],
quote90 11937 169822567447 3535546139 207125677 1237573 0 0 0 0 0 0 [rt3,rt1,rt1,rt2,rt1,(246877092,1012953),rt2,(150869320,1754212),rt1,rt2,rt2,rt1,rt1,rt1,rt1,rt1,rt2,rt3,rt5,(159441390,1656260),(171373256,1522795),(227856605,1120431),(140736780,1892602),(132365704,2018740),(137677499,1938700)] [rt211,rt211,rt211,rt211,rt211,rt211,rt211,rt211,rt617,rt617,rt617,rt212,rt212,rt212,rt2,rt212,rt212,rt212,rt617,rt212,rt212,(114386508,2354421),(131011791,2039141),(132365704,2018740),(137677499,1938700)],
quote90 0 205661902788 0 248167535 1005662 0 0 0 0 0 0 [rt2,rt2,rt8,rt2,rt2,rt2,rt2,rt901,rt0,rt0,rt0,rt1,rt3,rt0,rt0,rt3,rt1,rt1,rt1,rt902,rt903,(240315426,1050031),(148432034,1782062),rt990,rt991] [rt70,rt70,rt70,rt70,rt70,rt70,rt70,rt70,rt2,rt2,rt2,rt284,rt284,rt284,rt1,rt284,rt284,rt284,rt906,rt284,rt907,(124085389,2164430),(138175298,1931199),rt990,rt991],
quote90 0 204323563169 0 202924386 1261313 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt2,rt1,rt1,(180357871,1448335),rt3,rt0,rt2,rt1,rt0,rt3,rt1,rt3,rt0,rt3,rt0,(170681732,1528526),(184172928,1416717),(240149615,1050968),(148329620,1783232),(134364512,1988621),(139044953,1918095)] [rt213,rt213,rt213,rt213,rt213,rt213,rt213,rt213,rt403,rt403,rt403,rt285,rt285,rt285,rt2,rt285,rt285,rt285,rt403,rt285,(148015552,1786821),(123726682,2171321),(138079961,1932636),(134364512,1988621),(139044953,1918095)],
quote90 11937 168025147989 3301506898 248167535 1005662 0 0 0 0 0 0 [rt8,rt2,rt2,rt2,rt2,rt2,rt2,rt901,rt0,rt3,rt8,rt0,rt1,rt0,rt3,rt3,rt0,rt2,rt2,rt902,rt903,(240315426,1050031),(148432034,1782062),rt990,rt991] [rt70,rt70,rt70,rt70,rt70,rt70,rt70,rt70,(286383818,865951),rt2,rt1,rt286,rt286,rt286,rt1,rt286,rt286,rt286,rt1,rt286,rt907,(113840125,2367456),(138175298,1931199),rt990,rt991]]
private theorem success : checkAll pk2_16_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨52655790612404552,71126786323341888,66482782283145392,78711453308281312,61315454324807784,75036140463382048,73243136993446240,80721498446219104⟩,⟨52655790432533240,67728606229357000,62058144768637008,73667108378402496,58454672382803272,70931700074474480,66992162798306848,76005338302919776⟩,⟨28712838947465236,50704591914072496,58739666453442016,66068278492718608,46262251518344704,60994877100619096,62162652344713712,68522655676215952⟩,⟨28712816198512140,48428229822961816,57884073659464104,65309680111629864,46262228769391608,59469898370342864,62162629595760616,67864316792949472⟩,⟨24952084818930564,45732614835147072,55232116955155576,62688313228623608,42742042906379712,56578668138872336,60157420786489840,65921675095553984⟩,⟨24952081937241620,44800891074646896,49176107646221640,59297170668239344,40720453878389728,55346159199941896,55822270205761000,63512627623177648⟩,⟨21591463305312100,41107030522460904,49176083772072952,57413630581473016,39507478316460416,51738366570610016,55311003057801584,61722376425731800⟩,⟨21591463115293284,41107030332442088,45728006023709152,55375305384077680,38014476875512576,50852421709912104,52701599254164616,60049452535510664⟩,⟨14668880500367966,37705616292944680,42279901401460288,53093271727974576,32070646787503832,48475212857366848,49090046314272872,57563057267321280⟩,⟨14668878731195174,35109925983763248,42279899632287496,51874862034687496,32070645018331040,46626809277505256,49090044545100080,56608350038650072⟩,⟨14668878490374366,35109925742942440,42279899391466688,51874861793866688,32070644777510232,46626809036684448,49090044304279272,56608349797829264⟩,⟨12659002178801202,32579104913468580,42279874888501256,50686889564889832,31816645163824588,44824592768297440,49090019801313840,55677487471852872⟩,⟨12658996132161762,32579098866829140,37343056723578480,42785078390061248,30397554451627864,43917513547226232,45554224555227592,53409425179686984⟩,⟨12658995903021370,17284248962240168,27469432257871400,34103564204546500,23302130894701032,32798662408649704,34682706673936948,40922750657183384⟩,⟨4465988272,7569235216033848,12107874321105326,19677105071150900,14368761744496432,22020455611931316,26476631599613484,34128325467048368⟩]
private theorem credit : claim92 pk2_16_16_16_0 mn introIndices startCap (flat92 81917543238584576) qs92 = true := by decide +kernel
private theorem amount : price pk2_16_16_16_0 lg 81917543238584576 ≤ 142064806520446143 := by decide +kernel
theorem cert : Cert pk2_16_16_16_0 vx1 142064806520446143 := approve _ lg mn tickets _ success 81917543238584576 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_16_16_16_0 142064806520446143 ≤ 146288959357047358 := by decide +kernel
end pk2_16_16_16_0_v
namespace pk2_20_0_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3915744119334,80410444474,37425280004,0],
vx0,
![0,130135985564,0,0],
vx64,
![0,0,0,2261725821],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,132999153616,0],
![0,637269704183,0,0],
![12218915528760,0,0,0],
![0,591142780861,2896670244,0],
![29799712010230,0,34592794137,0],
vx65] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706974110946,147432658804,25872311360,531600859]
  | some i => match i.val with
    | 1 => ![339162340583,51041092743,8669966979,546762889]
    | 3 => ![767009209253,58285714048,12759172987,270022592]
    | 4 => ![1435012263923,55074262434,19235937777,308694356]
    | 5 => vx13
    | 7 => vx13
    | 9 => ![2213592190226,144073347755,22299536792,657501020]
    | 10 => vx13
    | 12 => ![2192286636485,159651316751,20953113065,664558322]
    | 13 => vx13
    | 15 => ![2342662260485,144360431739,25263679947,620333964]
    | 16 => ![3218055534766,174689412403,29702233821,459437332]
    | 17 => vx13
    | 18 => ![2224462909646,150172436607,21260643008,653900162]
    | 23 => ![2706974110946,168106427179,25872311835,531600859]
    | 24 => ![2701267335956,168012740067,25817768932,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(237797777,1064257),rt771,rt0,(180149816,1450059),rt668,rt463,rt618,rt464,rt3,rt5,rt2,rt0,rt3,rt3,rt0,rt0,rt1,rt1,rt0,(243516401,1031943),(98363599,2765391),rt2,rt992,rt386,rt387] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt1,rt414,rt1,rt135,rt135,rt135,rt414,rt135,rt135,rt135,rt414,rt135,rt135,rt83,rt83,rt386,rt387],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt0,rt2,rt0,rt1,rt0,rt465,rt3,rt466,rt0,rt0,rt1,rt1,rt3,rt0,rt3,rt1,rt0,rt0,rt1,(248843286,1001843),(106519896,2542104),rt2,(201367476,1274216),rt993,rt994] [rt35,rt35,rt35,rt35,rt35,rt35,rt35,rt35,rt533,rt533,rt533,rt136,rt136,rt136,rt1,rt136,rt136,rt136,rt1,rt136,rt136,(119107591,2260063),(119362670,2255163),rt993,rt994],
quote90 11937 55073474271 8038767761 221278160 1157603 221278160 1157603 176075538 1483825 99521492 2731804 [rt2,rt2,rt2,rt2,(307614506,791305),(226826829,1126250),rt0,(138616381,1924553),rt0,rt1,rt2,rt3,rt3,rt1,rt1,rt0,rt3,rt1,rt0,(246481944,1015186),(119254437,2257242),rt2,rt1,rt995,rt996] [rt137,rt137,rt137,rt137,rt137,rt137,rt137,rt137,rt2,rt2,rt2,rt138,rt138,rt138,rt2,rt138,rt138,rt138,rt0,rt138,rt138,(123246099,2180554),(123840503,2169134),rt995,rt996],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt5,rt3,rt1,rt1,rt3,rt3,rt5,rt39,rt15,rt0,rt1,rt0,rt3,rt0,rt5,rt6,rt6,rt5,rt3,rt5,rt280,rt3,rt1,rt191,rt192] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt3,rt1,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt1,rt13,rt13,rt83,rt388,rt191,rt192],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt5,rt2,rt1,rt2,rt2,rt65,rt1,rt39,rt3,rt0,rt1,rt2,rt3,rt1,rt5,rt0,rt0,rt0,rt0,rt389,rt280,rt2,rt804,rt191,rt192] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt2,rt2,rt13,rt13,rt13,(252041328,986697),rt13,rt13,rt13,rt1,rt13,rt13,rt83,rt388,rt191,rt192],
quote90 11937 144072471852 3904513193 188979054 1376886 0 0 0 0 0 0 [rt1,rt1,rt0,rt2,(305473063,798834),rt1,(278744164,892811),(137651410,1939093),rt3,rt2,rt3,rt8,rt1,rt1,rt1,rt1,rt2,rt0,rt2,rt389,(116847190,2303490),rt2,(207493686,1235494),rt997,rt998] [rt244,rt244,rt244,rt244,rt244,rt244,rt244,rt244,rt2,rt2,rt2,rt245,rt245,rt245,(259212393,961484),rt245,rt245,rt245,rt2,rt245,rt245,rt83,(122994045,2185397),rt997,rt998],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt0,rt1,rt6,rt0,rt5,rt65,rt5,rt39,rt1,rt6,rt5,rt6,rt0,rt0,rt1,rt0,rt0,rt0,rt1,rt0,rt280,rt3,rt804,rt191,rt192] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt0,rt3,rt13,rt13,rt13,rt1,rt13,rt13,rt13,rt2,rt13,rt13,rt83,rt388,rt191,rt192],
quote90 11937 159650447667 3083893146 177568679 1471450 0 0 0 0 0 0 [rt1,rt1,rt2,rt2,rt3,(211647539,1212022),(261913860,951986),(129340148,2064330),rt0,rt0,(300919511,814844),rt1,rt2,rt0,rt3,rt1,rt0,rt8,rt1,(238051704,1062822),(116441027,2311294),rt2,(207252748,1236855),rt999,rt1000] [rt139,rt139,rt139,rt139,rt139,rt139,rt139,rt139,rt1001,rt1,rt2,rt140,rt140,rt140,rt2,rt140,rt140,rt140,rt1001,rt140,rt140,(122285876,2199002),(122851226,2188140),rt999,rt1000],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt3,rt1,rt0,rt3,rt5,rt0,rt5,rt39,rt6,rt3,rt6,rt5,rt1,rt5,rt3,rt5,rt6,rt1,rt3,rt1,rt280,rt3,rt3,rt386,rt192] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt5,rt5,rt13,rt13,rt13,rt10,rt13,rt13,rt13,rt6,rt13,rt13,rt83,rt388,rt386,rt192],
quote90 11937 144359526300 3585637990 214098910 1198170 0 0 0 0 0 0 [rt5,rt0,rt6,rt0,rt0,rt2,rt1,rt774,rt0,rt5,rt2,rt5,rt5,rt0,rt5,rt1,rt6,rt0,rt6,rt3,(119307727,2256218),(309143852,785928),rt0,(143720143,1847648),(144069892,1842378)] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt0,rt3,rt1,rt534,rt534,rt534,rt0,rt534,rt534,rt534,rt0,rt534,rt534,(116601394,2308213),(123859241,2168774),(143720143,1847648),(144069892,1842378)],
quote90 0 174688544377 0 202924386 1261313 0 0 0 0 0 0 [rt2,rt2,rt3,rt1,rt1,rt2,rt2,(183347068,1423561),rt0,rt1,rt1,rt3,rt5,rt5,rt3,rt2,rt3,rt3,rt0,rt1,(135995874,1964040),rt2,(218852796,1171308),(146326179,1808379),(145852770,1815513)] [rt535,rt535,rt535,rt535,rt535,rt535,rt535,rt535,rt1,rt2,rt2,rt536,rt536,rt536,rt1,rt536,rt536,rt536,rt2,rt536,rt536,(127876368,2091597),(129727276,2058497),(146326179,1808379),(145852770,1815513)],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt3,rt0,rt0,rt5,rt0,rt65,rt1,rt39,rt6,rt3,rt6,rt0,rt5,rt0,rt0,rt6,rt3,rt0,rt5,rt389,rt280,rt3,rt1,rt191,rt192] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt5,rt1,rt13,rt13,rt13,rt3,rt13,rt13,rt13,rt0,rt13,rt13,rt83,rt388,rt191,rt192],
quote90 11937 150171569602 4187955988 180174870 1449851 0 0 0 0 0 0 [rt3,rt2,rt5,rt2,rt1,(214753908,1194469),rt1,(131238485,2035725),rt1,rt1,rt3,rt1,rt5,rt8,rt2,rt2,rt1,rt3,rt3,rt1,(117054425,2299509),rt1,rt1,rt1002,rt1003] [rt141,rt141,rt141,rt141,rt141,rt141,rt141,rt141,rt2,rt2,rt2,rt142,rt142,rt142,rt2,rt142,rt142,rt142,rt2,rt142,rt142,(118762052,2266702),(123066915,2183997),rt1002,rt1003],
quote90 1463 168105627221 3862650 219256805 1169025 0 0 0 0 0 0 [rt1,rt2,rt1,rt1,rt1,rt2,rt2,rt153,rt1,rt3,rt1,rt0,rt5,rt1,rt0,rt2,rt0,rt3,rt0,(244268698,1027692),rt737,rt1,(213073161,1203966),rt537,rt538] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt2,rt2,rt1,rt47,rt47,rt47,rt1004,rt47,rt47,rt47,rt2,rt47,rt47,(125429134,2138613),rt1005,rt537,rt538],
quote90 0 168011879094 0 202924386 1261313 0 0 0 0 0 0 [rt1,rt8,rt2,rt1,rt2,(260785483,955953),rt1,rt327,rt2,rt3,rt1,rt1,rt1,rt0,rt0,rt2,rt3,rt0,rt3,(244199766,1028082),(126144032,2124879),rt2,(213008627,1204331),rt1006,rt1007] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt1,rt1,rt2,rt143,rt143,rt143,rt1,rt143,rt143,rt143,rt2,rt143,rt143,(125394282,2139283),(126263083,2122591),rt1006,rt1007],
quote90 11937 147431854901 4020226241 219256805 1169025 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,rt1,rt1,rt2,rt153,rt0,rt0,rt1,rt0,rt0,rt3,rt0,rt0,rt1,rt0,rt3,(229067517,1113588),rt737,(310105355,782547),rt1,rt537,rt538] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt2,rt2,rt1004,rt47,rt47,rt47,rt0,rt47,rt47,rt47,rt1004,rt47,rt47,(117743549,2286269),rt1005,rt537,rt538]]
private theorem success : checkAll pk2_20_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨39126071604491800,57597067315429128,52953063275232640,65181734300368560,47785735316895032,61506421455469296,59713417985533480,67191779438306336⟩,⟨39126070654257160,54198886451080920,48528424990360928,60137388600126416,44924952604527184,57401980296198392,53462443020030768,62475618524643680⟩,⟨23319458201195296,43031896361667528,45209945805006536,52538557844283128,40452191509669680,49588628686216808,48632931696278248,54992935027780488⟩,⟨23319449983927336,40991477878666480,44994924270860368,51779973994879520,36841683480983720,48642919076990456,48632923479010288,54334610676199144⟩,⟨20267610202068336,38743559515979896,43024417860516024,49810229319363032,34043582129944564,46284813954155992,47098068928153208,52693709815508104⟩,⟨20267609354697280,38515816983651552,38473055481455424,47596894511315352,32478129927133024,45427852375174016,43803748534812584,50978403058985808⟩,⟨17544762512009460,35119841466127812,38473046854521832,45898951715147736,31538850486935144,42410373486758704,43393686596082288,49355181710800768⟩,⟨17544761821819628,35119840775937980,35857010621517956,44551562243830416,30372675798834840,41802828461516296,41407262994688128,48159120180207728⟩,⟨11666315939715420,33222270839274984,33240965345325612,42984589109291584,25324997570002448,40114719501594312,38590795306193488,46341547719979248⟩,⟨11666315105408068,30793430016284864,33240964511018260,41886715174819056,25324996735695096,38448271125699144,38590794471886136,45468222670034064⟩,⟨11666314933924596,30793429844801392,33240964339534788,41886715003335584,25324996564211624,38448270954215672,38590794300402664,45468222498550592⟩,⟨10658631545641630,28425301997115740,33240955480814836,40816279871954584,25291551143839728,36823475742447600,38590785441682712,44616722529583752⟩,⟨10658624204319662,28425294655793772,29477227483630664,35216298438549976,24207623832280860,36201381457026976,35863349305009904,42979564340609736⟩,⟨10658623742974770,15855843264811820,21949785710561372,28180467061384636,18788023519751488,27235039494882944,27500549476968584,33205775990374220⟩,⟨3060758856,7011264513794187,9674635772576922,16685897225612252,11172585382777644,18256703264490096,20847218094595712,27931335976308156⟩]
private theorem credit : claim92 pk2_20_0_0_0 mn introIndices startCap (flat92 68387823601989976) qs92 = true := by decide +kernel
private theorem amount : price pk2_20_0_0_0 lg 68387823601989976 ≤ 122655782803405235 := by decide +kernel
theorem cert : Cert pk2_20_0_0_0 vx1 122655782803405235 := approve _ lg mn tickets _ success 68387823601989976 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_20_0_0_0 122655782803405235 ≤ 126879935640006450 := by decide +kernel
end pk2_20_0_0_0_v
namespace pk2_20_16_16_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3915744119334,210546430038,37425280004,0],
vx0,
![0,0,295789645,0],
vx64,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,2383102156],
vx0,
![0,0,53883529342,0],
vx0,
![5571588893452,499906596727,73305362092,0],
![0,53129334033,22368604378,0],
![32017891965978,675376554284,0,0],
vx35] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706974110946,147432679010,25872311360,531600871]
  | some i => match i.val with
    | 1 => ![339162344147,51041092743,8669966979,546762889]
    | 3 => ![767009209253,60771826172,12759172987,270022592]
    | 4 => ![1435012263923,55074259608,19235937777,308694356]
    | 5 => ![2044025178686,144073299311,19536084092,714398328]
    | 7 => vx30
    | 9 => ![2199178803485,149676051335,23903555685,662275496]
    | 10 => vx30
    | 12 => ![2192286636485,164708321231,20953113064,664558322]
    | 13 => vx30
    | 15 => ![2342678463485,172640268407,24280231074,620329444]
    | 16 => ![3153358533278,186607019171,30138694798,452860732]
    | 17 => vx30
    | 18 => ![2224462909646,150172436627,21260643008,653900162]
    | 23 => ![2706974110946,176435885783,25872311834,531600859]
    | 24 => ![2701267335956,168299922575,25817768932,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt771,rt0,rt3,rt3,rt463,rt618,rt464,rt3,rt8,rt0,rt2,rt0,rt2,rt1,rt0,rt3,rt1,rt1,(243516401,1031943),(98363599,2765391),(196480095,1314721),(121356921,2216849),rt195,rt151] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt414,rt414,rt0,rt135,rt135,rt135,rt1,rt135,rt135,rt135,rt414,rt135,rt135,rt64,rt64,rt195,rt151],
quote90 11937 60771030373 8054146537 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt3,rt2,rt0,rt1,rt3,rt465,rt5,rt466,rt1,rt1,rt0,rt0,rt2,rt1,rt3,rt1,rt0,rt1,rt0,rt2,(106519896,2542104),rt1,(126195284,2123894),(128537669,2078892),(135058608,1978163)] [rt35,rt35,rt35,rt35,rt35,rt35,rt35,rt35,rt533,rt0,rt533,rt136,rt136,rt136,rt1,rt136,rt136,rt136,rt1,rt136,rt136,(115584001,2327759),(117475119,2291427),(128537669,2078892),(135058608,1978163)],
quote90 11937 55073474271 8038767761 221278160 1157603 221278160 1157603 176075538 1483825 99521492 2731804 [rt2,rt1,rt1,rt0,rt2,(226826829,1126250),rt2,(138616381,1924553),rt1,rt3,rt2,rt0,rt3,rt3,rt1,rt1,rt3,rt0,rt0,rt0,(119254437,2257242),(216543990,1184354),(133749487,1997889),(130526306,2046457),(136419103,1957662)] [rt137,rt137,rt137,rt137,rt137,rt137,rt137,rt137,(264552600,942708),rt1,rt1,rt138,rt138,rt138,rt1,rt138,rt138,rt138,rt1,rt138,rt138,(119722509,2248250),(124507323,2156323),(130526306,2046457),(136419103,1957662)],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt3,rt1,rt5,rt3,rt1,rt65,rt0,rt39,rt5,rt3,rt0,rt1,rt0,rt3,rt15,rt152,rt3,rt6,rt6,rt0,rt280,rt3,rt805,rt539,rt151] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt0,rt0,rt13,rt13,rt13,rt1,rt13,rt13,rt13,rt1,rt13,rt13,rt64,rt806,rt539,rt151],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt1,rt65,rt736,rt39,rt0,rt3,rt3,rt2,rt0,rt2,rt0,rt0,rt0,rt0,rt5,rt389,rt280,rt1,rt805,rt539,rt540] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt1,rt2,rt13,rt13,rt13,rt1,rt13,rt13,rt13,(252041328,986697),rt13,rt13,rt64,rt806,rt539,rt540],
quote90 11937 149675242145 3700197565 202572435 1264230 0 0 0 0 0 0 [rt1,rt2,rt0,rt1,(327445925,721579),(241449996,1043620),(298794400,822316),(147552761,1792109),rt1,rt2,rt0,rt2,rt1,rt1,rt2,rt1,rt1,rt0,rt1,(230717053,1104267),(116572416,2308769),(213968134,1198909),(132158496,2021862),(130107479,2052768),(136132570,1961980)] [rt541,rt541,rt541,rt541,rt541,rt541,rt541,rt541,rt2,(258602836,963627),rt2,rt542,rt542,rt542,(258602836,963627),rt542,rt542,rt542,rt2,rt542,rt542,(114674232,2347556),(123026270,2184777),(130107479,2052768),(136132570,1961980)],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt5,rt1,rt5,rt3,rt1,rt65,rt1,rt39,rt3,rt10,rt3,rt10,rt5,rt0,rt1,rt5,rt0,rt5,rt0,rt1,rt280,rt0,rt805,rt539,rt540] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt3,rt3,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt2,rt13,rt13,rt64,rt806,rt539,rt540],
quote90 11937 164707531451 2891704642 177568679 1471450 0 0 0 0 0 0 [rt5,rt2,rt2,rt2,rt1,(211647539,1212022),(261913860,951986),(129340148,2064330),rt3,rt1,(302444200,809483),rt5,rt2,rt5,rt5,rt3,rt0,rt1,rt0,rt1,(116441027,2311294),(213841946,1199622),(132080556,2023037),(130086961,2053077),(136118533,1962191)] [rt139,rt139,rt139,rt139,rt139,rt139,rt139,rt139,rt2,rt1001,rt1,rt140,rt140,rt140,rt2,rt140,rt140,rt140,rt2,rt140,rt140,(118762286,2266697),(122953716,2186171),(130086961,2053077),(136118533,1962191)],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt3,rt5,rt5,rt3,rt0,rt3,rt3,rt39,rt15,rt1,rt5,rt5,rt1,rt5,rt3,rt10,rt3,rt1,rt0,rt389,rt280,rt0,rt805,rt5,rt540] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt6,rt15,rt5,rt13,rt13,rt13,rt6,rt13,rt13,rt13,rt6,rt13,rt13,rt64,rt806,rt5,rt540],
quote90 11937 172639478427 2495830144 205764596 1245264 0 0 0 0 0 0 [rt6,rt5,rt6,rt0,rt3,rt3,rt0,rt5,rt0,rt3,rt3,rt3,rt5,rt1,rt3,rt0,rt3,rt0,rt6,rt5,(119308036,2256212),(216595468,1184063),(133781282,1997410),(130534676,2046331),(136424830,1957576)] [rt543,rt543,rt543,rt543,rt543,rt543,rt543,rt543,rt0,rt3,rt1,rt544,rt544,rt544,rt1,rt544,rt544,rt544,rt0,rt544,rt544,(120888240,2225853),(124536921,2155755),(130534676,2046331),(136424830,1957576)],
quote90 0 186606227920 0 250671290 991514 0 0 0 0 0 0 [rt1,rt1,rt1,rt2,rt2,rt2,rt1,rt350,rt3,rt3,rt1,rt3,rt1,rt1,rt3,rt2,rt0,rt3,rt1,rt2,(134762516,1982624),(231438197,1100193),(142948969,1859268),(132948061,2009965),(138075909,1932697)] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt1,rt2,rt1,rt246,rt246,rt246,rt2,rt246,rt246,rt246,rt2,rt246,rt246,(124631667,2153934),(133071116,2008111),(132948061,2009965),(138075909,1932697)],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt0,rt5,rt1,rt0,rt1,rt65,rt3,rt39,rt6,rt0,rt15,rt1,rt5,rt3,rt5,rt5,rt1,rt3,rt5,rt389,rt280,rt0,rt805,rt539,rt540] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt1,rt0,rt13,rt13,rt13,rt1,rt13,rt13,rt13,rt1,rt13,rt13,rt64,rt806,rt539,rt540],
quote90 11937 150171569602 4187955988 180174870 1449851 0 0 0 0 0 0 [rt1,rt8,rt0,rt2,rt2,rt1,rt2,(131238485,2035725),rt2,rt2,rt1,rt2,rt3,rt2,rt2,rt1,rt0,rt0,rt3,(231081997,1102205),(117054425,2299509),(214431063,1196293),(132444427,2017554),(130182750,2051634),(136184065,1961204)] [rt141,rt141,rt141,rt141,rt141,rt141,rt141,rt141,rt2,rt2,(259672120,959867),rt142,rt142,rt142,rt2,rt142,rt142,rt142,rt1,rt142,rt142,(114825107,2343957),(123292443,2179664),(130182750,2051634),(136184065,1961204)],
quote90 0 176435045206 0 219256805 1169025 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,rt2,rt2,rt2,rt153,rt0,rt0,rt8,rt3,rt0,rt5,rt3,rt1,rt5,rt1,rt0,rt1,rt737,rt1,(137900969,1935333),rt1008,rt1009] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt1,rt2,rt0,rt47,rt47,rt47,rt2,rt47,rt47,rt47,rt2,rt47,rt47,(121905544,2206309),(128371935,2082076),rt1008,rt1009],
quote90 0 168299119955 0 218794581 1171637 0 0 0 0 0 0 [rt1,rt2,rt1,rt1,rt2,rt2,rt2,rt327,rt2,rt0,rt3,rt1,rt0,rt0,rt3,rt2,rt0,rt0,rt0,(244410971,1026888),(126144032,2124879),rt1,(137836434,1936305),(131602191,2030245),(137155153,1946571)] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt2,rt2,rt1,rt143,rt143,rt143,rt2,rt143,rt143,rt143,(279836394,888971),rt143,rt143,(119724918,2248203),(128311860,2083230),(131602191,2030245),(137155153,1946571)],
quote90 11937 147431854901 4020226241 219256805 1169025 0 0 0 0 0 0 [rt2,rt1,rt8,rt2,rt2,rt2,rt1,rt153,rt1,rt5,rt2,rt3,rt1,rt3,rt0,rt3,rt5,rt0,rt0,(229067517,1113588),rt737,(223265351,1146374),(137900969,1935333),rt1008,rt1009] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt2,rt2,rt1004,rt47,rt47,rt47,rt2,rt47,rt47,rt47,rt2,rt47,rt47,(113992282,2363826),(128371935,2082076),rt1008,rt1009]]
private theorem success : checkAll pk2_20_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨39126055707873344,57597051418810672,52953047378614184,65181718403750104,47785719420276576,61506405558850840,59713402088915024,67191763541687880⟩,⟨39126054757638704,54198870554462464,48528409093742472,60137372703507960,44924936707908728,57401964399579936,53462427123412312,62475602628025224⟩,⟨23319442468880480,43031880629352712,45209930072691720,52538542111968312,40452175777354864,49588612953901992,48632915963963432,54992919295465672⟩,⟨23319438409777112,40991466304516256,44994912696710144,51779962420729296,36841671906833496,48642907502840232,48632911904860064,54334599102048920⟩,⟨20267602509638944,38743551823550504,43024410168086632,49810221626933640,34043574437515172,46284806261726600,47098061235723816,52693702123078712⟩,⟨20267598628473536,38515806257427808,38473044755231680,47596883785091608,32478119200909280,45427841648950272,43803737808588840,50978392332762064⟩,⟨17544755616059020,35119834570177372,38473039958571392,45898944819197296,31538843590984704,42410366590808264,43393679700131848,49355174814850328⟩,⟨17544754925904508,35119833880022860,35857003725602836,44551555347915296,30372668902919720,41802821565601176,41407256098773008,48159113284292608⟩,⟨11666313392279068,33222268291838632,33240962797889260,42984586561855240,25324995022566096,40114716954157960,38590792758757136,46341545172542896⟩,⟨11666312664174636,30793427575051432,33240962069784828,41886712733585624,25324994294461664,38448268684465712,38590792030652704,45468220228800632⟩,⟨11666312531391068,30793427442267864,33240961937001260,41886712600802056,25324994161678096,38448268551682144,38590791897869136,45468220096017064⟩,⟨10658633072304054,28425303523778164,33240957007477260,40816281398617008,25291552670502152,36823477269110024,38590786968345136,44616724056246176⟩,⟨10658625729382246,28425296180856356,29477229008693248,35216299963612560,24207625357343444,36201382982089560,35863350830072488,42979565865672320⟩,⟨4709902140,21151260353629076,17596051912795710,28180468586566916,18788025044933768,27235041020065224,27500551002150864,33205777515556500⟩,⟨4415723064,7011265868758395,9674637127541130,16685898580576460,11172586737741852,18256704619454304,20847219449559920,27931337331272364⟩]
private theorem credit : claim92 pk2_20_16_16_0 mn introIndices startCap (flat92 68387807769790816) qs92 = true := by decide +kernel
private theorem amount : price pk2_20_16_16_0 lg 68387807769790816 ≤ 119109273077196236 := by decide +kernel
theorem cert : Cert pk2_20_16_16_0 vx1 119109273077196236 := approve _ lg mn tickets _ success 68387807769790816 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_20_16_16_0 119109273077196236 ≤ 123333425913797451 := by decide +kernel
end pk2_20_16_16_0_v
namespace pk2_20_20_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3139029892991,227275514166,43702682424,0],
![678186704520,0,0,0],
vx0,
![0,0,0,906287514],
vx0,
vx0,
![0,566468128941,0,0],
vx0,
![0,0,121766835420,0],
vx0,
vx0,
vx0,
vx0,
![9280402061029,0,0,2199833982],
![0,22852869302,30962751827,0],
![30506618134902,622362402673,0,0],
![22856032845580,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2079830228298,135226608199,23811651213,580764270]
  | some i => match i.val with
    | 1 => ![339162325373,51041099859,8669967031,546762984]
    | 3 => ![738601145643,59411246451,13243075859,259539130]
    | 4 => ![919784436352,67937137689,16544308683,204205064]
    | 5 => vx31
    | 7 => ![1706379934428,131726255109,19536080128,714398328]
    | 9 => ![1812563249999,132296495457,24508521650,671536524]
    | 10 => vx31
    | 12 => ![1824266755476,149746156233,20885748050,666892902]
    | 13 => vx31
    | 15 => ![1904734250178,153641823345,23914570196,637254584]
    | 16 => ![2680876869978,166621567233,29242604634,466363102]
    | 17 => vx31
    | 18 => ![1809221468208,139617829083,20713496718,672862692]
    | 23 => ![2079830228298,155654554143,23811651213,580764076]
    | 24 => ![2079830228298,155654554143,23811651213,580764076]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt0,rt1,rt3,rt619,rt470,rt620,rt471,rt0,rt2,rt3,rt2,rt0,rt2,rt0,rt3,rt1,rt0,rt2,(249215420,999740),(91636171,2977831),rt1,rt890,rt434,rt334] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt1,rt545,rt545,rt144,rt144,rt144,rt545,rt144,rt144,rt144,rt1,rt144,rt144,rt64,rt64,rt434,rt334],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt0,(256507578,970994),rt0,rt784,rt5,rt472,rt0,rt473,rt2,rt3,rt1,rt1,rt5,rt0,rt0,rt2,rt0,rt1,rt5,rt1,(99250911,2739653),rt2,(163824895,1606171),(133944585,1994949),(138186066,1931037)] [rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt5,rt1,rt1,rt145,rt145,rt145,rt5,rt145,rt145,rt145,rt2,rt145,rt145,(115893204,2321818),(116174339,2316417),(133944585,1994949),(138186066,1931037)],
quote90 11937 67936353420 7761063796 250671290 991514 250671290 991514 190038077 1368109 146409758 1807120 [rt1,rt1,rt2,rt1,rt2,(193986867,1335383),(240058779,1051481),(118547516,2270824),rt1,rt3,(324264851,732763),rt0,rt1,rt3,rt1,rt1,rt0,rt3,rt0,rt1,(102704914,2639465),rt2,(165873830,1582758),(134483966,1986821),(138555074,1925477)] [rt546,rt546,rt546,rt546,rt546,rt546,rt546,rt546,rt0,rt0,rt0,rt547,rt547,rt547,rt5,rt547,rt547,rt547,rt2,rt547,rt547,(117627315,2288503),(117627315,2288503),(134483966,1986821),(138555074,1925477)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt6,rt0,rt0,rt0,rt0,rt0,rt1,rt57,rt5,rt3,rt0,rt0,rt3,rt0,rt3,rt152,rt5,rt6,rt5,rt3,rt281,rt0,rt807,rt390,rt334] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt1,rt0,rt14,rt14,rt14,rt1,rt14,rt14,rt14,rt3,rt14,rt14,rt64,rt808,rt390,rt334],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt1,rt1,rt1,rt2,rt1,rt110,rt973,rt57,rt0,rt0,rt0,rt2,rt0,rt2,rt5,rt3,rt5,rt0,rt0,rt2,rt281,rt2,rt807,rt390,rt548] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,(279817445,889038),rt2,rt14,rt14,rt14,rt2,rt14,rt14,rt14,rt1,rt14,rt14,rt64,rt808,rt390,rt548],
quote90 11937 132295694275 4333975687 207699265 1234332 0 0 0 0 0 0 [rt1,rt2,rt0,rt1,rt1,rt966,rt2,rt685,rt3,rt8,rt3,rt2,rt1,rt0,rt2,rt0,rt2,rt1,rt1,rt1,(107323848,2522923),rt1,(168613808,1551449),(135205262,1975953),(139048538,1918041)] [rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt2,rt2,rt2,rt146,rt146,rt146,(285196546,870125),rt146,rt146,rt146,rt2,rt146,rt146,(113192049,2382918),(119570336,2251173),(135205262,1975953),(139048538,1918041)],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt5,rt0,rt6,rt0,rt1,rt110,rt1,rt57,rt5,rt3,rt1,rt6,rt5,rt1,rt0,rt5,rt0,rt0,rt0,rt2,rt281,rt0,rt807,rt390,rt548] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt6,rt5,rt3,rt14,rt14,rt14,rt10,rt14,rt14,rt14,rt10,rt14,rt14,rt64,rt808,rt390,rt548],
quote90 11937 149745265671 3460327904 176997794 1476181 0 0 0 0 0 0 [rt0,rt1,rt1,rt1,rt0,rt1,rt2,rt976,rt0,rt0,rt8,rt0,rt1,rt1,rt3,rt0,rt1,rt2,rt0,rt1,(107546958,2517600),rt1,(168746158,1549937),(135240103,1975428),(139072374,1917682)] [rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt2,rt1,rt1,rt147,rt147,rt147,rt1,rt147,rt147,rt147,rt2,rt147,rt147,(119076766,2260656),(119664191,2249370),(135240103,1975428),(139072374,1917682)],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt1,rt5,rt0,rt3,rt0,rt0,rt0,rt57,rt6,rt0,rt6,rt10,rt1,rt10,rt5,rt6,rt10,rt3,rt1,rt3,rt281,rt2,rt807,rt390,rt548] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt3,rt1,rt14,rt14,rt14,rt1,rt14,rt14,rt14,rt5,rt14,rt14,rt64,rt808,rt390,rt548],
quote90 11937 153641030477 3227962134 202665778 1263456 0 0 0 0 0 0 [rt5,rt1,rt6,rt3,rt1,rt0,rt0,(147620752,1791332),rt1,rt3,rt0,rt1,rt6,rt3,rt10,rt1,rt10,rt6,rt5,rt0,(109080959,2481001),(274677814,907108),(169656136,1539538),(135479654,1971818),(139236259,1915213)] [rt549,rt549,rt549,rt549,rt549,rt549,rt549,rt549,rt3,rt0,rt0,rt550,rt550,rt550,rt1,rt550,rt550,rt550,rt0,rt550,rt550,(120309490,2236972),(120309490,2236972),(135479654,1971818),(139236259,1915213)],
quote90 0 166620729719 0 247818608 1007633 0 0 0 0 0 0 [rt2,rt2,rt3,rt1,rt2,rt2,rt1,rt977,rt2,rt0,rt0,rt0,rt1,rt5,rt0,rt2,rt5,rt3,rt0,rt8,(123877025,2168433),rt2,(178433248,1464285),(137790221,1937002),(140816998,1891393)] [rt67,rt67,rt67,rt67,rt67,rt67,rt67,rt67,rt0,rt1,rt0,rt148,rt148,rt148,rt3,rt148,rt148,rt148,rt1,rt148,rt148,(124416611,2158066),(126533667,2117393),(137790221,1937002),(140816998,1891393)],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt0,rt110,rt3,rt57,rt15,rt0,rt10,rt0,rt3,rt0,rt0,rt0,rt0,rt0,rt2,rt2,rt281,rt3,rt807,rt390,rt548] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt0,rt0,rt14,rt14,rt14,rt0,rt14,rt14,rt14,rt1,rt14,rt14,rt64,rt808,rt390,rt548],
quote90 11937 139617024667 4538365119 175538037 1488279 0 0 0 0 0 0 [rt1,rt1,rt5,rt1,(283746487,875223),(209227178,1225698),rt2,(127861039,2091891),rt2,rt8,rt0,rt2,rt1,rt2,rt8,rt5,rt0,rt0,rt3,rt2,(107260141,2524443),rt2,(168576016,1551881),(135195314,1976103),(139041732,1918144)] [rt149,rt149,rt149,rt149,rt149,rt149,rt149,rt149,rt2,rt2,rt0,rt150,rt150,rt150,rt2,rt150,rt150,rt150,rt1,rt150,rt150,(115871923,2322227),(119543537,2251688),(135195314,1976103),(139041732,1918144)],
quote90 11937 155653704604 492249242 201793583 1270685 0 0 0 0 0 0 [rt2,rt2,rt2,rt1,rt1,rt193,rt2,rt112,rt2,rt5,rt3,rt1,rt1,rt0,rt0,rt2,rt0,rt5,rt1,rt2,rt415,rt2,(171636231,1520616),rt738,rt739] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt1,rt6,rt1,rt29,rt29,rt29,rt1,rt29,rt29,rt29,rt1,rt29,rt29,rt1010,(121713649,2209996),rt738,rt739],
quote90 0 155653704604 0 201793583 1270685 0 0 0 0 0 0 [rt2,rt1,rt1,rt1,rt2,rt193,rt695,rt112,rt2,rt1,rt3,rt0,rt1,rt1,rt3,rt2,rt3,rt1,rt3,rt1,rt415,rt1,(171636231,1520616),rt738,rt739] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt1,rt1,(298735901,822522),rt29,rt29,rt29,rt1,rt29,rt29,rt29,rt2,rt29,rt29,rt1010,(121713649,2209996),rt738,rt739],
quote90 11937 135225714690 4446228486 201793583 1270685 0 0 0 0 0 0 [rt2,rt1,rt8,rt1,rt2,rt193,rt695,rt112,rt2,rt3,rt2,rt1,rt5,rt3,rt0,rt1,rt0,rt2,rt5,(305736556,797908),rt415,rt2,(171636231,1520616),rt738,rt739] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt0,rt3,rt5,rt29,rt29,rt29,rt0,rt29,rt29,rt29,rt2,rt29,rt29,(114327303,2355833),(121713649,2209996),rt738,rt739]]
private theorem success : checkAll pk2_20_20_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨32929303270744380,51400298981681712,46756294941485216,58984965966621136,41588966983147616,55309653121721880,53516649651786064,60995011104558912⟩,⟨32929302997588044,48002118794411800,42331657333691816,53940620943457304,38728184947858064,51205212639529280,47265675363361648,56278850867974576⟩,⟨20200566845629960,38934746174341232,39013178993747752,46341791033024344,35678714826985676,44275992850839280,42436164885019448,48796168216521696⟩,⟨20200560979845592,36995588413128848,38913972757437664,45583209535104328,32515035775371008,43386093294866552,42436159019235080,48137846216423936⟩,⟨17412569970711610,34859228368267756,37212747243166856,43837080682703872,30000028908662648,41274287504592024,41093264583044376,46606154001577312⟩,⟨17412568316157410,34859226713713556,33252710134121608,42041508565262448,28569634192977648,40545301857273704,38235762877762440,45142248310993832⟩,⟨14912290654894274,31612420900982000,33252703978334360,40405918844935544,27711392200511920,37800930893852128,37852444972464360,43591490225596488⟩,⟨14912290404268314,31612420650356040,30960152062278392,39306731351315392,26644800154417824,37285221477153656,36116091370088848,42570925166236888⟩,⟨9454398291266928,30436123837427316,28667593498003816,37997290516110840,22046456783218040,35851546943562964,33592495836196472,40994367563681528⟩,⟨9454397677301640,28071985133753816,28667592884038528,36946056435316592,22046456169252752,34296043212939088,33592495222231184,40160353233943280⟩,⟨9454397237087720,28071984693539896,28667592443824608,36946055995102672,22046455729038832,34296042772725168,33592494782017264,40160352793729360⟩,⟨8797438710058241,25766943713247868,28667586100998088,35921097022117916,22044660494272300,32779420891156528,33592488439190744,39347183078024200⟩,⟨8797435895085897,25766940898275524,25355892054202440,32514638932440408,21063381991580396,32259975322265028,31200295368273012,37954492646012920⟩,⟨8797435554371893,15054966360466986,18732509249841816,25277933782086884,16157003212268592,24133229857011060,23780321506065900,29421487794884800⟩,⟨8760071952,6706012250472068,8412599756402461,15118603246802576,9549359468387040,16322416568470612,17961950464717550,24735007564801120⟩]
private theorem credit : claim92 pk2_20_20_0_0 mn introIndices startCap (flat92 62191057157033552) qs92 = true := by decide +kernel
private theorem amount : price pk2_20_20_0_0 lg 62191057157033552 ≤ 110233067021438792 := by decide +kernel
theorem cert : Cert pk2_20_20_0_0 vx1 110233067021438792 := approve _ lg mn tickets _ success 62191057157033552 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_20_20_0_0 110233067021438792 ≤ 114457219858040007 := by decide +kernel
end pk2_20_20_0_0_v
namespace pk2_20_20_16_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3139029892991,227275514166,43702682424,0],
![678186704520,0,0,0],
vx0,
![0,0,0,906287514],
vx0,
vx0,
vx0,
![0,495524571180,0,0],
![0,0,121766805714,0],
vx0,
vx0,
vx0,
vx0,
![5924482831782,0,0,2210743558],
![0,38346817246,9950833732,0],
![32017891965978,519198161791,12417770647,0],
![23136688578750,158613850699,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2079830228299,135226536596,23811651166,580764309]
  | some i => match i.val with
    | 1 => ![339162344147,51041099859,8669967031,546762984]
    | 3 => ![738601145643,59411246451,13243075859,259539130]
    | 4 => ![922716312803,66476953476,15997687129,212441747]
    | 5 => vx32
    | 7 => ![1706379934429,131726246467,19536080128,714398328]
    | 9 => ![1812563249999,132296514198,24508521650,671536524]
    | 10 => vx32
    | 12 => ![1824266740111,152897409702,20885748050,666892902]
    | 13 => vx32
    | 15 => ![1904738930979,160102353654,23640615144,637253002]
    | 16 => ![2680876869979,173457616398,29242604634,466363102]
    | 17 => vx32
    | 18 => ![1809221468209,139617819666,20713496718,672862692]
    | 23 => ![2079830228299,160510074582,23811651166,580764076]
    | 24 => ![2079830228299,160510074582,23811651166,580764076]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,rt909,rt0,(171672133,1520318),rt619,rt470,rt5,rt471,rt0,rt2,rt1,rt1,rt1,rt2,rt0,rt0,rt0,rt0,rt2,(249215420,999740),(91636171,2977831),(196480095,1314721),(121356921,2216849),rt195,rt151] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt1,rt545,rt1,rt144,rt144,rt144,rt545,rt144,rt144,rt144,rt1,rt144,rt144,rt64,rt64,rt195,rt151],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt3,rt1,rt3,rt1,rt0,rt472,rt0,rt473,rt2,rt0,rt3,rt3,rt1,rt0,rt1,rt1,rt1,rt5,rt0,rt1,(99250911,2739653),rt1,(125874028,2130066),rt627,rt628] [rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt0,rt3,rt0,rt145,rt145,rt145,rt3,rt145,rt145,rt145,rt2,rt145,rt145,(115893204,2321818),(117176063,2297172),rt627,rt628],
quote90 11937 66476168124 7792588561 242389146 1038313 242389146 1038313 190643838 1363089 141572399 1880011 [rt8,rt2,rt2,rt2,rt2,(188465438,1381143),(233226010,1090090),rt6,rt1,rt0,rt2,rt0,rt3,rt3,rt3,rt2,rt0,rt3,rt0,rt1,(102760806,2637843),(207164372,1237355),(127956118,2090065),(129001207,2069986),(135375731,1973384)] [rt551,rt551,rt551,rt551,rt551,rt551,rt551,rt551,rt0,rt3,rt0,rt552,rt552,rt552,rt1,rt552,rt552,rt552,rt2,rt552,rt552,(117653339,2288003),(119114279,2259935),(129001207,2069986),(135375731,1973384)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt3,rt0,rt0,rt5,rt0,rt0,rt1,rt57,rt3,rt3,rt1,rt0,rt3,rt1,rt5,rt6,rt10,rt6,rt5,rt3,rt281,rt3,rt809,rt391,rt392] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt0,rt0,rt14,rt14,rt14,rt5,rt14,rt14,rt14,rt0,rt14,rt14,rt64,rt810,rt391,rt392],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt1,rt1,rt0,rt2,rt2,rt110,rt973,rt57,rt1,rt0,rt0,rt2,rt1,rt2,rt0,rt1,rt0,rt2,rt1,rt2,rt281,(209602680,1223577),rt809,rt391,rt392] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,(279817445,889038),rt1,rt14,rt14,rt14,rt2,rt14,rt14,rt14,rt1,rt14,rt14,rt64,rt810,rt391,rt392],
quote90 11937 132295694275 4333975687 207699265 1234332 0 0 0 0 0 0 [rt0,rt1,rt1,rt2,rt2,rt966,rt1,rt685,rt1,rt2,rt1,rt8,rt5,rt2,rt2,rt3,rt2,rt0,rt1,rt1,(107323848,2522923),rt1,(130662941,2044398),(129713775,2058700),(135863223,1966038)] [rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt1,(285196546,870125),(285196546,870125),rt146,rt146,rt146,rt2,rt146,rt146,rt146,rt2,rt146,rt146,(113144445,2384054),(121634059,2211525),(129713775,2058700),(135863223,1966038)],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt3,rt0,rt6,rt0,rt0,rt110,rt5,rt57,rt5,rt6,rt3,rt10,rt3,rt0,rt3,rt3,rt3,rt2,rt3,rt2,rt281,rt0,rt809,rt391,rt392] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt5,rt0,rt14,rt14,rt14,rt10,rt14,rt14,rt14,rt6,rt14,rt14,rt64,rt810,rt391,rt392],
quote90 11937 152896569602 3340566315 176997794 1476181 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,rt3,rt1,rt2,rt976,rt1,rt1,rt1,rt1,rt1,rt0,rt3,rt1,rt1,rt2,rt0,rt1,(107546958,2517600),(211761069,1211380),(130795292,2042404),(129748616,2058175),(135887059,1965679)] [rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt2,rt2,rt2,rt147,rt147,rt147,rt1,rt147,rt147,rt147,(285789427,868041),rt147,rt147,(118905973,2263937),(121757264,2209158),(129748616,2058175),(135887059,1965679)],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt0,rt1,rt2,rt5,rt0,rt0,rt3,rt57,rt3,rt3,rt5,rt5,rt5,rt5,rt1,rt3,rt5,rt0,rt5,rt0,rt281,rt1,rt809,rt391,rt392] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt3,rt0,rt14,rt14,rt14,rt3,rt14,rt14,rt14,rt0,rt14,rt14,rt64,rt810,rt391,rt392],
quote90 11937 160101485081 2978999403 200344120 1282697 0 0 0 0 0 0 [rt3,rt3,rt3,rt0,rt3,rt0,rt0,(145929667,1814354),rt0,rt0,rt1,rt0,rt5,rt0,rt15,rt3,rt10,rt6,rt5,rt5,(109081045,2480999),(213234430,1203055),(131705321,2028691),(129988181,2054565),(136050954,1963210)] [rt553,rt553,rt553,rt553,rt553,rt553,rt553,rt553,rt0,rt0,rt0,rt554,rt554,rt554,rt0,rt554,rt554,rt554,rt0,rt554,rt554,(120837065,2226837),(122604410,2192882),(129988181,2054565),(136050954,1963210)],
quote90 0 173456791771 0 247818608 1007633 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,rt2,rt2,rt2,rt977,rt0,rt3,rt0,rt0,rt0,rt3,rt0,rt2,rt1,rt0,rt0,rt8,(123877025,2168433),(227444727,1122758),(140482382,1896436),(132298734,2019749),(137631683,1939391)] [rt67,rt67,rt67,rt67,rt67,rt67,rt67,rt67,rt67,rt0,rt3,rt148,rt148,rt148,rt0,rt148,rt148,rt148,rt8,rt148,rt148,(124416611,2158066),(130774971,2042710),(132298734,2019749),(137631683,1939391)],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,rt3,rt110,rt3,rt57,rt6,rt0,rt3,rt5,rt0,rt1,rt3,rt6,rt0,rt1,rt1,rt1,rt281,rt0,rt809,rt391,rt392] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt1,rt0,rt14,rt14,rt14,rt1,rt14,rt14,rt14,rt3,rt14,rt14,rt64,rt810,rt391,rt392],
quote90 11937 139617024667 4538365119 175538037 1488279 0 0 0 0 0 0 [rt0,rt2,rt5,rt2,rt1,(209227178,1225698),rt1,(127861039,2091891),rt2,rt2,rt6,rt2,rt0,rt8,rt2,rt1,rt0,rt0,rt0,rt1,(107260141,2524443),rt1,(130625150,2044967),(129703827,2058850),(135856417,1966141)] [rt149,rt149,rt149,rt149,rt149,rt149,rt149,rt149,rt2,rt1,rt1,rt150,rt150,rt150,rt2,rt150,rt150,rt150,rt2,rt150,rt150,(115346732,2332317),(121598879,2212201),(129703827,2058850),(135856417,1966141)],
quote90 11184 160509241511 225667823 201793583 1270685 0 0 0 0 0 0 [rt8,rt8,rt2,rt1,rt2,rt1,rt1,rt112,rt2,rt3,rt3,rt1,rt0,rt1,rt0,rt1,rt3,rt3,rt1,rt2,rt415,rt1,(133685365,1998855),rt740,rt741] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt1,rt1,rt3,rt29,rt29,rt29,rt3,rt29,rt29,rt29,rt1,rt29,rt29,rt1010,(124447632,2157470),rt740,rt741],
quote90 0 160509241511 0 201793583 1270685 0 0 0 0 0 0 [rt8,rt2,rt2,rt1,rt2,rt1,rt2,rt112,rt1,rt0,rt3,rt5,rt1,rt2,rt1,rt2,rt0,rt0,rt3,rt2,rt415,(216440175,1184941),(133685365,1998855),rt740,rt741] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt2,rt1,rt2,rt29,rt29,rt29,rt2,rt29,rt29,rt29,rt0,rt29,rt29,rt1010,(124447632,2157470),rt740,rt741],
quote90 11937 135225714690 4446228486 201793583 1270685 0 0 0 0 0 0 [rt8,rt1,rt2,rt2,rt2,rt0,rt2,rt112,rt2,rt1,rt2,rt5,rt3,rt1,rt0,rt2,rt0,rt0,rt0,rt1,rt415,(216440175,1184941),(133685365,1998855),rt740,rt741] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt0,rt0,rt1,rt29,rt29,rt29,rt3,rt29,rt29,rt29,rt1,rt29,rt29,(114035119,2362804),(124447632,2157470),rt740,rt741]]
private theorem success : checkAll pk2_20_20_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨32929301304308652,51400297015245984,46756292975049488,58984964000185408,41588965016711888,55309651155286152,53516647685350336,60995009138123184⟩,⟨32929301031152324,48002116827976080,42331655367256096,53940618977021584,38728182981422344,51205210673093560,47265673396925928,56278848901538856⟩,⟨20200564888174200,38934744216885472,39013177036291992,46341789075568584,35722287348951380,44270959789105888,42436162927563688,48796166259065936⟩,⟨20200559673627312,36995587106910568,38913971451219384,45583208228886048,32515034469152728,43386091988648272,42436157713016800,48137844910205656⟩,⟨17412569356952538,34859227754508684,37212746629407784,43837080068944800,30000028294903576,41274286890832952,41093263969285304,46606153387818240⟩,⟨17412566320699370,34859224718255516,33252708138663568,42041506569804408,28569632197519608,40545299861815664,38235760882304400,45142246315535792⟩,⟨14912289342718010,31612419588805740,33252702666158096,40405917532759280,27711390888335656,37800929581675856,37852443660288096,43591488913420224⟩,⟨14912284804870530,31612415050958260,30960146462880608,39306725751917608,26644794555020040,37285215877755872,36116085770691048,42570919566839104⟩,⟨9454393467594280,30436119013754668,28667588674331168,37997285692438192,22046451959545392,35851542119890312,33592491012523812,40994362740008888⟩,⟨9454391632675872,28071979089128048,28667586839412760,36946050390690824,22046450124626984,34296037168313320,33592489177605404,40160347189317520⟩,⟨9454391192460120,28071978648912296,28667586399197008,36946049950475072,22046449684411232,34296036728097568,33592488737389652,40160346749101768⟩,⟨8797433366358743,25766938369548364,28667580757298584,35921091678418412,22044655150572800,32779415547457024,33592483095491228,39347177734324704⟩,⟨8797431304665267,25766936307854888,25355887463781804,32514634342019788,21063377401159764,32259970731844392,31200290777852372,37954488055592288⟩,⟨8797430969575215,15054961775670314,18732504665045136,25277929197290196,16156998627471914,24133225272214376,23780316921269220,29421483210088116⟩,⟨4176600816,6706007667000932,8412595172931325,15118598663331440,9549354884915904,16322411984999476,17961945881246414,24735002981329984⟩]
private theorem credit : claim92 pk2_20_20_16_0 mn introIndices startCap (flat92 62191055529937872) qs92 = true := by decide +kernel
private theorem amount : price pk2_20_20_16_0 lg 62191055529937872 ≤ 109053486350415797 := by decide +kernel
theorem cert : Cert pk2_20_20_16_0 vx1 109053486350415797 := approve _ lg mn tickets _ success 62191055529937872 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_20_20_16_0 109053486350415797 ≤ 113277639187017012 := by decide +kernel
end pk2_20_20_16_0_v
namespace pk2_20_20_4_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3010180305105,254903258336,45419999263,0],
![832233298642,0,0,0],
![0,0,4851371944,0],
![0,0,41177194909,1050521350],
![0,0,0,2017996380],
![0,15783897890,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,74119588503,0],
![9500481209319,538109403666,0,0],
![0,13537634548,30962751827,0],
![30506618134902,475533952648,0,0],
![22856032845581,141090767994,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1578100225172,122989399246,23811646493,580764216]
  | some i => match i.val with
    | 1 => ![339162323400,51041149013,8669967027,546762934]
    | 3 => ![693339279800,59411799342,14014070169,259534836]
    | 4 => ![594651716800,55292408863,12524991364,305435323]
    | 5 => vx33
    | 7 => ![1294739629451,116673524754,19536075437,714398328]
    | 9 => ![1389164622482,125918921498,20960835729,664290286]
    | 10 => vx33
    | 12 => ![1413776687451,129977101196,21332201082,651420038]
    | 13 => vx33
    | 15 => ![1501516914451,127559824536,22656095748,612625330]
    | 16 => ![1956567858451,146118770114,29522269548,462149157]
    | 17 => vx33
    | 18 => ![1383724224122,118305687716,20878747728,667135400]
    | 23 => ![1578100225172,136527033794,23811646412,580764076]
    | 24 => ![1578100225172,136527033794,23811646412,580764076]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt3,rt0,rt921,rt781,rt476,rt477,rt478,rt1,rt1,rt1,rt2,rt0,rt2,rt0,rt1,rt5,rt3,rt0,(237805261,1064215),(87440671,3123235),rt1,rt890,rt434,rt334] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt2,rt2,rt2,rt247,rt247,rt247,rt1,rt247,rt247,rt247,rt1,rt247,rt247,rt64,rt64,rt434,rt334],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt0,(267352056,932865),rt2,rt2,rt1,rt479,rt1,rt480,rt3,rt5,rt5,rt8,rt0,rt2,rt3,rt0,rt1,rt0,rt0,rt2,(94192556,2889234),(264408179,943216),(163313045,1612020),(133809841,1996979),(138093883,1932426)] [rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt2,rt2,rt1,rt248,rt248,rt248,rt2,rt248,rt248,rt248,rt2,rt248,rt248,(115811367,2323391),(115811367,2323391),(133809841,1996979),(138093883,1932426)],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt2,rt968,rt2,rt1,rt1,rt481,rt482,rt483,rt1,rt3,rt1,rt1,rt0,rt2,rt1,rt6,rt1,rt0,rt1,rt2,(92311214,2954436),rt2,(162197021,1624772),(133516049,2001406),(137892890,1935455)] [rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt1,rt1,rt2,rt249,rt249,rt249,rt1,rt249,rt249,rt249,rt2,rt249,rt249,(115019954,2339308),(115019954,2339308),(133516049,2001406),(137892890,1935455)],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt3,rt3,rt0,rt1,rt0,rt95,rt1,rt58,rt6,rt0,rt0,rt3,rt5,rt1,rt6,rt10,rt3,rt6,rt3,rt0,rt393,rt3,rt811,rt394,rt395] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt0,rt0,rt25,rt25,rt25,rt1,rt25,rt25,rt25,rt3,rt25,rt25,rt64,rt812,rt394,rt395],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt5,rt1,rt3,rt1,rt2,rt95,rt407,rt58,rt3,rt0,rt3,rt2,rt5,rt3,rt0,rt3,rt5,rt1,rt0,rt2,rt393,rt2,rt811,rt394,rt395] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt2,(308882440,786847),rt25,rt25,rt25,rt1,rt25,rt25,rt25,rt1,rt25,rt25,rt64,rt812,rt394,rt395],
quote90 11937 125918026711 4566549411 169410302 1542348 0 0 0 0 0 0 [rt1,rt1,rt0,rt2,rt1,(211725552,1211581),rt1,(129387823,2063612),rt0,rt1,rt5,rt0,rt1,rt1,rt2,rt0,rt0,rt3,rt2,rt2,(99732691,2725678),rt2,(166599484,1574466),(134674994,1983943),(138685763,1923508)] [rt117,rt117,rt117,rt117,rt117,rt117,rt117,rt117,rt2,rt1,rt2,rt250,rt250,rt250,rt2,rt250,rt250,rt250,rt1,rt250,rt250,(116300338,2313997),(118141904,2278616),(134674994,1983943),(138685763,1923508)],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt3,rt0,rt10,rt3,rt1,rt95,rt1,rt58,rt3,rt5,rt0,rt10,rt3,rt0,rt0,rt1,rt1,rt0,rt0,rt2,rt393,rt3,rt811,rt394,rt395] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt6,rt25,rt25,rt25,rt10,rt25,rt25,rt25,rt6,rt25,rt25,rt64,rt812,rt394,rt395],
quote90 11937 129976239250 4211626434 172411763 1514188 0 0 0 0 0 0 [rt3,rt1,rt8,rt1,rt0,rt791,rt2,rt701,rt1,rt1,rt8,rt1,rt2,rt0,rt0,rt1,rt5,rt1,rt1,rt3,(100201884,2712069),rt2,(166877812,1571286),(134748263,1982839),(138735890,1922752)] [rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt0,rt3,rt0,rt251,rt251,rt251,rt1,rt251,rt251,rt251,rt1,rt251,rt251,(117584464,2289326),(118339277,2274824),(134748263,1982839),(138735890,1922752)],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt3,rt0,rt1,rt1,rt1,rt3,rt3,rt58,rt6,rt1,rt6,rt6,rt0,rt15,rt1,rt5,rt3,rt0,rt5,rt0,rt393,rt3,rt811,rt394,rt395] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt0,rt1,rt25,rt25,rt25,rt3,rt25,rt25,rt25,rt0,rt25,rt25,rt64,rt812,rt394,rt395],
quote90 11937 127559043057 4233068309 183111794 1425511 0 0 0 0 0 0 [rt5,rt0,rt3,rt5,rt0,rt1,rt1,(139852391,1905928),rt1,rt0,rt3,rt3,rt6,rt5,rt5,rt5,rt6,rt5,rt6,rt0,(101874529,2663551),rt1,(167870035,1559948),(135009465,1978903),(138914587,1920060)] [rt252,rt252,rt252,rt252,rt252,rt252,rt252,rt252,rt0,rt3,rt0,rt253,rt253,rt253,rt0,rt253,rt253,rt253,rt5,rt253,rt253,(116819599,2304020),(119042899,2261306),(135009465,1978903),(138914587,1920060)],
quote90 11937 146117933426 335025668 202924386 1261313 0 0 0 0 0 0 [rt2,rt2,rt3,rt2,rt1,rt2,rt2,rt703,rt0,rt1,rt3,rt2,rt0,rt2,rt3,rt0,rt0,rt1,rt0,rt1,(110549439,2445966),rt2,(173016042,1509180),(136364146,1958490),(139841371,1906094)] [rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt2,rt8,rt2,rt254,rt254,rt254,rt2,rt254,rt254,rt254,rt1,rt254,rt254,(122692124,2191197),(122692124,2191197),(136364146,1958490),(139841371,1906094)],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt0,rt0,rt0,rt3,rt1,rt95,rt1,rt58,rt3,rt3,rt5,rt5,rt1,rt0,rt1,rt10,rt0,rt0,rt3,rt0,rt393,rt3,rt811,rt394,rt395] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt1,rt3,rt25,rt25,rt25,rt0,rt25,rt25,rt25,rt0,rt25,rt25,rt64,rt812,rt394,rt395],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt0,rt8,rt0,rt2,rt2,rt967,(260984301,955254),rt622,rt3,rt1,rt0,rt0,rt0,rt3,rt1,rt0,rt1,rt3,rt2,rt2,(99628979,2728687),rt2,(166537962,1575169),(134658798,1984187),(138674683,1923674)] [rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt2,rt1,rt2,rt255,rt255,rt255,rt2,rt255,rt255,rt255,rt1,rt255,rt255,(113603567,2373100),(118098276,2279454),(134658798,1984187),(138674683,1923674)],
quote90 11937 136526212290 1546497523 192451227 1348110 0 0 0 0 0 0 [rt1,rt1,rt2,rt2,rt0,rt304,rt2,rt113,rt1,rt0,rt0,rt1,rt0,rt8,rt0,rt5,rt1,rt1,rt3,rt2,rt742,rt1,(168736088,1550052),rt743,rt744] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt1,rt2,rt1,rt48,rt48,rt48,rt1,rt48,rt48,rt48,rt1,rt48,rt48,rt813,rt813,rt743,rt744],
quote90 8517 136526212290 154698487 192451227 1348110 0 0 0 0 0 0 [rt1,rt2,rt2,rt2,rt2,rt304,rt2,rt113,rt0,rt8,rt1,rt2,rt0,rt0,rt0,rt5,rt3,rt3,rt0,rt2,rt742,rt1,(168736088,1550052),rt743,rt744] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt1,rt2,rt1,rt48,rt48,rt48,rt2,rt48,rt48,rt48,rt8,rt48,rt48,rt813,rt813,rt743,rt744],
quote90 11937 122988577743 4873312536 192451227 1348110 0 0 0 0 0 0 [rt2,rt2,rt2,rt1,rt941,rt1,rt1,rt113,rt1,rt5,rt0,rt8,rt3,rt2,rt3,rt0,rt0,rt0,rt0,rt1,rt742,rt2,(168736088,1550052),rt743,rt744] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt2,rt2,rt8,rt48,rt48,rt48,rt8,rt48,rt48,rt48,rt8,rt48,rt48,(115373383,2331805),rt813,rt743,rt744]]
private theorem success : checkAll pk2_20_20_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨27718337685770476,46189333396707800,41545329356511312,53774000381647232,36378001398173712,50098687536747976,48305684066812160,55784045519585008⟩,⟨27718337210325684,42791153007149440,37120691546429456,48729655156194936,33517219160595736,45994246852266920,42054709576099288,51067885080712216⟩,⟨26028072833478116,34513855864643016,33802213077263276,41130825116539880,31383074482480056,39147053357627096,37225198968534992,43585202300037232⟩,⟨18741972657862764,33635482672334148,33802192865373228,40372229272514184,29584008401496112,38343393227081472,37225178756644944,42926865953833792⟩,⟨16275634566683636,31740983330983048,32433060386557124,38827806489083872,27414117862539512,36669145755726568,36100939852002000,41451406610297264⟩,⟨16275625309146644,31740974073446056,29201565965045436,37410432599926720,26148371866837080,36109118040832352,33776975261171720,40144432388446224⟩,⟨13820226749620442,28862872269564552,29201544760798128,35882752358246352,25267928385492532,33840604365700176,33424999495683928,38722768008079520⟩,⟨13820222884235670,28862868404179780,27278876144016144,35005263481776352,24313949383785080,33425789492304100,31978154608399476,37853557836928920⟩,⟨8853199094541861,28218873089550932,25356187445464344,33934441750466076,20144883960083436,32314757177862276,29807218039747232,36509160804146192⟩,⟨8853198347943821,26036824568867360,25356186698866304,32967877138515724,20144883213485396,30943503110951128,29807217293149192,35754011577052504⟩,⟨8853198194825949,26036824415749488,25356186545748432,32967876985397852,20144883060367524,30943502957833256,29807217140031320,35754011423934632⟩,⟨8593095007103353,23909306033909068,25138012708277880,32025455414572324,20144861258260496,29606509168420948,29807195337924292,35017719853344340⟩,⟨8593091969753789,23909302996559504,22380523387399228,29326393993569232,19289171831936328,29184491084070500,27765967739156820,33860804845935048⟩,⟨8593091563437889,14347938243976322,16865550414025152,22944981951094572,15010739480747414,22135301733669348,21371369547581696,26501511476066108⟩,⟨4019114572,6452257790975991,7292643748582369,13744897520443786,8655270629105319,15174577997240404,15947910358573114,22467217726708196⟩]
private theorem credit : claim92 pk2_20_20_4_0 mn introIndices startCap (flat92 56980102216083520) qs92 = true := by decide +kernel
private theorem amount : price pk2_20_20_4_0 lg 56980102216083520 ≤ 100761705349603964 := by decide +kernel
theorem cert : Cert pk2_20_20_4_0 vx1 100761705349603964 := approve _ lg mn tickets _ success 56980102216083520 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_20_20_4_0 100761705349603964 ≤ 104985858186205179 := by decide +kernel
end pk2_20_20_4_0_v
namespace pk2_20_4_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3817216597511,99562642368,37115651411,0],
![0,0,6587031013,0],
vx0,
![0,127712871798,0,906287514],
vx0,
vx0,
vx0,
vx0,
vx0,
![0,105936170034,0,0],
![0,0,127281278252,0],
vx0,
vx0,
![12571809467090,526951508602,0,2089391538],
![0,426700878750,0,0],
![29799712010230,0,37489464380,0],
![22461283544191,152094843530,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2079830228299,135226567510,23811651213,580764664]
  | some i => match i.val with
    | 1 => ![339162325373,51041099859,8669967031,546762984]
    | 3 => ![738601170143,59411246451,13243075859,259539130]
    | 4 => ![925984408802,64849354028,15388393828,221622771]
    | 5 => vx14
    | 7 => vx14
    | 9 => ![1812563279359,132296578814,24508521709,671536524]
    | 10 => vx14
    | 12 => ![1824266748719,146775642002,20885748050,666892902]
    | 13 => vx14
    | 15 => ![1904733781699,148226568282,23945085866,637254584]
    | 16 => ![2680876869978,162221638150,29242604103,466363102]
    | 17 => vx14
    | 18 => ![1809221468209,139617817098,20713496718,672862692]
    | 23 => ![2079830228299,151383930118,23811651213,580764076]
    | 24 => ![2079830228299,151383930118,23811651166,580764076]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt909,rt3,rt5,rt619,rt470,rt620,rt471,rt0,rt1,rt0,rt2,rt3,rt8,rt2,rt0,rt0,rt3,rt1,rt0,(91636171,2977831),rt2,rt992,rt386,rt387] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt1,rt545,rt1,rt144,rt144,rt144,rt545,rt144,rt144,rt144,rt545,rt144,rt144,rt83,rt83,rt386,rt387],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt0,rt2,rt5,rt784,rt1,rt472,(198793368,1295549),rt473,rt2,rt0,rt1,rt0,rt1,rt3,rt0,rt2,rt0,rt1,rt0,rt2,(99250911,2739653),rt2,(201046221,1276879),(141638614,1879013),(142645846,1863836)] [rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt0,rt0,rt1,rt145,rt145,rt145,rt1,rt145,rt145,rt145,rt1,rt145,rt145,(119172243,2258821),(119172243,2258821),(141638614,1879013),(142645846,1863836)],
quote90 11937 64848568100 7827727738 233157429 1090478 233157429 1090478 191319050 1357493 136180423 1961259 [rt2,rt2,rt2,rt2,(247243671,1010882),(182310960,1432148),(225609843,1133126),(111412239,2425381),rt1,rt1,rt2,rt1,rt0,rt0,rt5,rt1,rt0,rt1,rt1,rt1,(102823107,2636036),rt2,rt0,(142196452,1870607),(143027482,1858085)] [rt555,rt555,rt555,rt555,rt555,rt555,rt555,rt555,rt0,rt3,rt0,rt556,rt556,rt556,rt0,rt556,rt556,rt556,rt1,rt556,rt556,(120428330,2234689),(120428330,2234689),(142196452,1870607),(143027482,1858085)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt15,rt0,rt5,rt1,rt0,rt3,rt0,rt57,rt5,rt0,rt0,rt3,rt15,rt1,rt5,rt5,rt5,rt152,rt6,rt3,rt281,rt0,rt1011,rt396,rt397] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt3,rt3,rt14,rt14,rt14,rt3,rt14,rt14,rt14,rt0,rt14,rt14,rt83,rt814,rt396,rt397],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt3,rt2,rt5,rt2,rt1,rt110,rt1,rt57,rt0,rt5,rt2,rt8,rt0,rt2,rt0,rt0,rt5,rt1,rt5,rt1,rt281,rt2,rt1011,rt396,rt397] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt1,rt2,rt14,rt14,rt14,rt2,rt14,rt14,rt14,(279817445,889038),rt14,rt14,rt83,rt814,rt396,rt397],
quote90 11937 132295694275 4333975687 207699265 1234332 0 0 0 0 0 0 [rt0,rt8,rt6,rt2,rt2,rt966,rt1,rt685,rt0,rt1,rt1,rt8,rt0,rt2,rt0,rt0,rt2,rt1,rt2,(291879916,846627),(107323848,2522923),(308834798,787014),(205835134,1244866),(142899291,1860017),(143508318,1850840)] [rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt2,rt2,rt0,rt146,rt146,rt146,rt2,rt146,rt146,rt146,rt2,rt146,rt146,(116706685,2306190),(122010921,2204284),(142899291,1860017),(143508318,1850840)],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt6,rt5,rt10,rt5,rt0,rt110,rt0,rt57,rt0,rt5,rt3,rt5,rt3,rt0,rt1,rt0,rt3,rt1,rt3,(286374760,865983),rt281,rt0,rt1011,rt396,rt397] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt10,rt10,rt14,rt14,rt14,rt6,rt14,rt14,rt14,rt3,rt14,rt14,rt83,rt814,rt396,rt397],
quote90 11937 146774807913 3573216647 176997794 1476181 0 0 0 0 0 0 [rt6,rt2,rt2,rt2,rt1,rt1,rt1,rt976,rt3,rt3,rt2,rt0,rt1,rt1,rt0,rt0,rt1,rt1,rt5,(292486690,844493),(107546958,2517600),rt2,(205967484,1244118),(142934132,1859492),(143532154,1850481)] [rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt1,(285789427,868041),(285789427,868041),rt147,rt147,rt147,rt2,rt147,rt147,rt147,rt2,rt147,rt147,(122089373,2202777),(122089373,2202777),(142934132,1859492),(143532154,1850481)],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt1,rt0,rt5,rt0,rt0,rt0,rt0,rt57,rt5,rt0,rt6,rt3,rt0,rt6,rt0,rt5,rt5,rt5,rt1,rt5,rt281,rt3,rt3,rt396,rt397] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt3,rt0,rt14,rt14,rt14,rt3,rt14,rt14,rt14,rt0,rt14,rt14,rt83,rt814,rt396,rt397],
quote90 11937 148225749891 3436647610 202924386 1261313 0 0 0 0 0 0 [rt5,rt3,rt5,rt1,rt0,rt0,rt5,(147809120,1789180),rt3,rt0,rt3,rt0,rt3,rt3,rt6,rt3,rt10,rt5,rt10,rt1,(109080949,2481002),rt1,(206877456,1238976),(143173682,1855882),(143696038,1848011)] [rt557,rt557,rt557,rt557,rt557,rt557,rt557,rt557,rt1,rt3,rt0,rt558,rt558,rt558,rt3,rt558,rt558,rt558,rt3,rt558,rt558,(122628768,2192414),(122628768,2192414),(143173682,1855882),(143696038,1848011)],
quote90 0 162220782860 0 247818608 1007633 0 0 0 0 0 0 [rt1,rt1,rt0,rt1,rt1,(295379778,834321),rt1,rt977,rt8,rt3,rt0,rt0,rt1,rt2,rt5,rt2,rt0,rt3,rt0,rt8,(123877025,2168433),rt2,(215654574,1189380),(145484250,1821066),(145276778,1824192)] [rt67,rt67,rt67,rt67,rt67,rt67,rt67,rt67,rt3,rt0,rt0,rt148,rt148,rt148,rt3,rt148,rt148,rt148,rt2,rt148,rt148,(127831496,2092459),(127831496,2092459),(145484250,1821066),(145276778,1824192)],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt3,rt3,rt1,rt3,rt0,rt110,rt0,rt57,rt0,rt1,rt15,rt1,rt0,rt1,rt0,rt10,rt0,rt0,rt1,rt2,rt281,rt1,rt1011,rt396,rt397] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt0,rt1,rt14,rt14,rt14,rt5,rt14,rt14,rt14,rt3,rt14,rt14,rt83,rt814,rt396,rt397],
quote90 11937 139617024667 4538365119 175538037 1488279 0 0 0 0 0 0 [rt5,rt2,rt0,rt1,rt1,(209227178,1225698),(258918663,962516),(127861039,2091891),rt2,rt2,rt1,rt2,rt1,rt2,rt2,rt0,rt1,rt0,rt1,rt0,(107260141,2524443),rt2,(205797342,1245079),(142889343,1860167),(143501512,1850942)] [rt149,rt149,rt149,rt149,rt149,rt149,rt149,rt149,rt2,rt2,rt2,rt150,rt150,rt150,rt2,rt150,rt150,rt150,rt2,rt150,rt150,(119428429,2253899),(121988519,2204715),(142889343,1860167),(143501512,1850942)],
quote90 11937 151383002937 727637123 201793583 1270685 0 0 0 0 0 0 [rt2,rt2,rt8,rt2,rt2,rt193,rt2,rt112,rt1,rt3,rt0,rt0,rt0,rt1,rt0,rt1,rt3,rt3,rt3,rt2,rt415,rt2,rt0,rt745,rt746] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt1,rt3,rt1,rt29,rt29,rt29,rt5,rt29,rt29,rt29,rt1,rt29,rt29,rt815,rt815,rt745,rt746],
quote90 0 151383002937 0 201793583 1270685 0 0 0 0 0 0 [rt2,rt8,rt0,rt2,rt2,rt1,rt2,rt112,rt2,rt3,rt5,rt0,rt0,rt0,rt1,rt1,rt1,rt3,rt0,rt2,rt415,rt0,(208857557,1227787),rt745,rt746] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt2,rt2,rt2,rt29,rt29,rt29,rt2,rt29,rt29,rt29,rt1,rt29,rt29,rt815,rt815,rt745,rt746],
quote90 11937 135225714690 4446228486 201793583 1270685 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt1,rt193,rt2,rt112,rt2,rt1,rt2,rt2,rt1,rt0,rt3,rt2,rt0,rt3,rt0,rt2,rt415,rt1,(208857557,1227787),rt745,rt746] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt0,rt1,rt3,rt29,rt29,rt29,rt3,rt29,rt29,rt29,rt2,rt29,rt29,(117795936,2285263),rt815,rt745,rt746]]
private theorem success : checkAll pk2_20_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨32929349408062956,51400345119000288,46756341078803792,58985012103939712,41589013120466192,55309699259040456,53516695789104640,60995057241877488⟩,⟨32929348994962628,48002164791786384,42331703331066400,53940666940831888,38728230945232648,51205258636903864,47265721360736232,56278896865349160⟩,⟨28826690366904900,37938826150379024,39013224880608352,46341836919884944,35770905620542656,44265399697592064,42436210771880048,48796214103382288⟩,⟨20200598987644136,36995626420927392,38914010765236216,45583247542902880,32515073783169552,43386131302665096,42436197027033632,48137884224222480⟩,⟨17412599607150812,34859258004706952,37212776879606056,43837110319143080,30000058545101852,41274317141031232,41093294219483584,46606183638016520⟩,⟨17412591623172052,34859250020728192,33252733441136252,42041531872277096,28569657499992296,40545325164288344,38235786184777080,45142271618008472⟩,⟨14912305695156684,31612435941244416,33252719018596772,40405933885197960,27711407240774332,37800945934114528,37852460012726768,43591505265858896⟩,⟨14912305464720628,31612435710808360,30960167122730704,39306746411767712,26644815214870140,37285236537605968,36116106430541168,42570940226689208⟩,⟨9454403966542070,30436129512702460,28667599173278960,37997296191385984,22046462458493184,35851552618838100,33592501511471620,40994373238956672⟩,⟨9454403646279946,28071991102732124,28667598853016836,36946062404294904,22046462138231060,34296049181917392,33592501191209496,40160359202921592⟩,⟨9454403229707738,28071990686159916,28667598436444628,36946061987722696,22046461721658852,34296048765345184,33592500774637288,40160358786349384⟩,⟨8797436222424081,25766941225613704,28667583613363924,35921094534483756,22044658006638140,32779418403522364,33592485951556584,39347180590390040⟩,⟨8797434366150057,25766939369339680,25355890525266592,32514637403504552,21063380462644560,32259973793329180,31200293839337172,37954491117077072⟩,⟨8797434025434101,15054964831529250,18732507720904020,25277932253149088,16157001683330800,24133228328073264,23780319977128112,29421486265947004⟩,⟨7232459704,6706010722859820,8412598228790213,15118601719190328,9549357940774792,16322415040858364,17961948937105302,24735006037188872⟩]
private theorem credit : claim92 pk2_20_4_0_0 mn introIndices startCap (flat92 62191103294352128) qs92 = true := by decide +kernel
private theorem amount : price pk2_20_4_0_0 lg 62191103294352128 ≤ 112354848382607968 := by decide +kernel
theorem cert : Cert pk2_20_4_0_0 vx1 112354848382607968 := approve _ lg mn tickets _ success 62191103294352128 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_20_4_0_0 112354848382607968 ≤ 116579001219209183 := by decide +kernel
end pk2_20_4_0_0_v
namespace pk2_20_4_4_0_v
private def lg : Ledger := ⟨vx1,![405211970650,72710841571,2561760545,719101610],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2754691122965,298192484192,41564974883,0],
![1087722480782,0,0,0],
![0,0,16412423599,0],
![0,0,0,1050521350],
![0,0,113105198969,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,577023625394,0,0],
![12791888615381,0,0,1913684225],
![0,9923916691,37489464380,0],
![29799712010230,553818888804,0,0],
vx65] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1578100225172,122989406982,23811646412,580764426]
  | some i => match i.val with
    | 1 => ![339162323400,51041092863,8669967027,546762934]
    | 3 => ![693339279801,59411799342,14014070169,259534836]
    | 4 => ![594651716801,55292408863,12524991485,305435323]
    | 5 => vx15
    | 7 => vx15
    | 9 => ![1389164622482,125918808970,20960835729,664290286]
    | 10 => vx15
    | 12 => ![1413776687451,128743658086,21332201082,651420038]
    | 13 => vx15
    | 15 => ![1501516914451,127559896062,22656095748,612625330]
    | 16 => ![1956567859432,138531034546,29522269548,462149157]
    | 17 => vx15
    | 18 => ![1383724224122,118305724702,20878747706,667135400]
    | 23 => ![1578100225172,131706717154,23811646412,580764076]
    | 24 => ![1578100225172,131706717154,23811646412,580764076]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt3,rt0,rt921,rt3,rt476,rt477,rt478,rt0,rt8,rt1,rt1,rt2,rt5,rt2,rt5,rt1,rt0,rt2,(237805261,1064215),(87440671,3123235),rt2,rt992,rt386,rt387] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt1,rt1,(306235003,796155),rt247,rt247,rt247,rt2,rt247,rt247,rt247,rt1,rt247,rt247,rt83,rt83,rt386,rt387],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt5,rt1,rt0,rt2,rt0,rt479,rt1,rt480,rt0,rt0,rt5,rt1,rt0,rt8,rt3,rt1,rt0,rt1,rt1,rt2,(94192556,2889234),rt2,(200534371,1281120),(141503870,1881043),(142553663,1865225)] [rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt1,rt1,rt2,rt248,rt248,rt248,rt2,rt248,rt248,rt248,rt2,rt248,rt248,(118868838,2264650),(118868838,2264650),(141503870,1881043),(142553663,1865225)],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt0,rt1,rt2,rt779,rt782,rt481,rt482,rt483,rt1,rt0,rt0,rt8,rt2,rt2,rt1,rt3,rt1,rt1,rt3,rt1,(92311214,2954436),(294106310,838799),(199418347,1290370),(141210078,1885470),(142352670,1868253)] [rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt2,rt2,(323292633,736182),rt249,rt249,rt249,rt1,rt249,rt249,rt249,rt2,rt249,rt249,(118207304,2277360),(118207304,2277360),(141210078,1885470),(142352670,1868253)],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt6,rt0,rt1,rt5,rt0,rt95,rt3,rt58,rt5,rt1,rt1,rt3,rt5,rt0,rt6,rt6,rt6,rt3,rt5,rt0,rt393,rt5,rt1012,rt398,rt399] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt0,rt3,rt25,rt25,rt25,rt3,rt25,rt25,rt25,rt5,rt25,rt25,rt83,rt816,rt398,rt399],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt0,rt2,rt6,rt2,rt2,rt95,rt407,rt58,rt0,rt0,rt0,rt1,rt1,rt3,rt0,rt1,rt3,rt1,rt3,rt1,rt393,rt2,rt1012,rt398,rt399] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt1,rt2,rt25,rt25,rt25,rt8,rt25,rt25,rt25,rt2,rt25,rt25,rt83,rt816,rt398,rt399],
quote90 11937 125918026711 4566549411 169410302 1542348 0 0 0 0 0 0 [rt1,rt1,rt3,(317588367,756237),rt2,(211725552,1211581),rt2,(129387823,2063612),rt3,rt3,rt1,rt0,rt3,rt3,rt2,rt0,rt1,rt0,rt1,(271234865,919213),(99732691,2725678),rt2,(203820810,1256248),(142369023,1868007),(143145543,1856306)] [rt117,rt117,rt117,rt117,rt117,rt117,rt117,rt117,rt1,rt2,rt1,rt250,rt250,rt250,rt1,rt250,rt250,rt250,rt1,rt250,rt250,(119931755,2244229),(120816909,2227224),(142369023,1868007),(143145543,1856306)],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt6,rt0,rt10,rt5,rt1,rt95,rt1,rt58,rt0,rt6,rt3,rt6,rt0,rt0,rt1,rt0,rt0,rt0,rt1,rt1,rt393,rt3,rt1012,rt398,rt399] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt0,rt15,rt25,rt25,rt25,rt5,rt25,rt25,rt25,rt5,rt25,rt25,rt83,rt816,rt398,rt399],
quote90 11937 128742831096 4258500656 172411763 1514188 0 0 0 0 0 0 [rt1,rt2,rt2,rt0,rt3,rt791,rt2,rt701,rt0,rt0,rt2,rt5,rt2,rt0,rt1,rt1,rt1,rt8,rt0,rt2,(100201884,2712069),rt1,(204099138,1254675),(142442292,1866903),(143195670,1855551)] [rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt0,rt1,rt5,rt251,rt251,rt251,rt3,rt251,rt251,rt251,rt1,rt251,rt251,(120981891,2224054),(120981891,2224054),(142442292,1866903),(143195670,1855551)],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt0,rt0,rt1,rt1,rt0,rt0,rt1,rt58,rt10,rt0,rt6,rt6,rt1,rt5,rt3,rt6,rt6,rt0,rt3,rt0,rt393,rt3,rt0,rt398,rt399] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt5,rt0,rt25,rt25,rt25,rt3,rt25,rt25,rt25,rt3,rt25,rt25,rt83,rt816,rt398,rt399],
quote90 11937 127559043057 4233068309 183111794 1425511 0 0 0 0 0 0 [rt5,rt0,rt3,rt5,rt3,rt1,rt3,(139852391,1905928),rt0,rt1,rt0,rt0,rt5,rt3,rt6,rt3,rt5,rt6,rt5,rt1,(101874529,2663551),rt2,(205091361,1249068),(142703494,1862967),(143374367,1852858)] [rt252,rt252,rt252,rt252,rt252,rt252,rt252,rt252,rt0,rt0,rt0,rt253,rt253,rt253,rt1,rt253,rt253,rt253,rt3,rt253,rt253,(120541812,2232509),(121570041,2212755),(142703494,1862967),(143374367,1852858)],
quote90 11937 138530181043 787599707 238605832 1059691 0 0 0 0 0 0 [rt1,rt2,rt1,rt8,rt2,rt1,rt1,rt703,rt3,rt0,rt0,rt8,rt0,rt1,rt3,rt5,rt3,rt3,rt0,rt1,(110549439,2445966),rt1,(210237368,1219990),(144058175,1842554),(144301151,1838893)] [rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt1,rt2,rt2,rt254,rt254,rt254,rt1,rt254,rt254,rt254,rt2,rt254,rt254,(124620391,2154151),(124620391,2154151),(144058175,1842554),(144301151,1838893)],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt5,rt1,rt5,rt0,rt1,rt95,rt0,rt58,rt10,rt5,rt5,rt3,rt0,rt1,rt1,rt15,rt0,rt0,rt3,rt3,rt393,rt1,rt1012,rt398,rt399] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt0,rt0,rt25,rt25,rt25,rt0,rt25,rt25,rt25,rt3,rt25,rt25,rt83,rt816,rt398,rt399],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt2,rt967,rt1,rt622,rt0,rt2,rt1,rt3,rt1,rt0,rt0,rt3,rt0,rt5,rt8,rt2,(99628979,2728687),rt2,rt1,(142352827,1868251),(143134463,1856473)] [rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt2,rt2,rt1,rt255,rt255,rt255,rt1,rt255,rt255,rt255,rt1,rt255,rt255,(117101527,2298604),(120780441,2227924),(142352827,1868251),(143134463,1856473)],
quote90 11937 131705834376 1812181861 192451227 1348110 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,rt2,rt1,rt2,rt113,rt3,rt0,rt5,rt2,rt0,rt2,rt0,rt5,rt0,rt5,rt1,rt2,rt742,rt1,(205957414,1244175),rt747,rt748] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt1,rt2,rt8,rt48,rt48,rt48,rt2,rt48,rt48,rt48,rt0,rt48,rt48,rt817,rt817,rt747,rt748],
quote90 11937 131705834376 443807187 192451227 1348110 0 0 0 0 0 0 [rt1,rt1,rt2,rt2,rt1,rt304,rt2,rt113,rt0,rt8,rt1,rt2,rt1,rt0,rt3,rt3,rt3,rt1,rt0,(281030364,884773),rt742,rt2,rt1,rt747,rt748] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt1,rt2,rt2,rt48,rt48,rt48,rt2,rt48,rt48,rt48,rt2,rt48,rt48,rt817,rt817,rt747,rt748],
quote90 11937 122988577743 4873312536 192451227 1348110 0 0 0 0 0 0 [rt8,rt2,rt1,rt8,rt2,rt1,rt2,rt113,rt3,rt5,rt1,rt2,rt0,rt2,rt0,rt5,rt0,rt5,rt1,rt2,rt742,rt2,rt1,rt747,rt748] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt2,rt2,rt1,rt48,rt48,rt48,rt2,rt48,rt48,rt48,rt2,rt48,rt48,(118842717,2265152),rt817,rt747,rt748]]
private theorem success : checkAll pk2_20_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨27718269263242152,46189264974179488,41545260933983000,53773931959118928,36377932975645392,50098619114219648,48305615644283840,55783977097056696⟩,⟨27718268787791648,42791084584615408,37120623123895424,48729586733660912,33517150738061676,45994178429732888,42054641153565256,51067816658178184⟩,⟨18741924436457732,35355037368451248,33802144643968204,41130756683244808,31383006049184960,39146984924332016,37225130535239912,43585133866742152⟩,⟨18741915706413996,33635425720885380,33802135913924468,40372172321065424,29583951450047344,38343336275632704,37225121805196176,42926809002385024⟩,⟨16275589855653508,31740938619952920,32433015675527000,38827761778053752,27414073151509384,36669101044696440,36100895140971872,41451361899267136⟩,⟨16275588894355844,31740937658655256,29201529550254636,37410396185135928,26148335452046280,36109081626041552,33776938846380920,40144395973655424⟩,⟨13820202381641666,28862847901585776,29201520392819352,35882727990267576,25267904017513756,33840579997721400,33424975127705152,38722743640100736⟩,⟨13820201622261790,28862847142205900,27278854882042264,35005242219802472,24313928121811200,33425768230330220,31978133346425596,37853536574955040⟩,⟨8853191509217708,28218865504226784,25356179860140196,33934434165141928,20144876374759288,32314749592538128,29807210454423084,36509153218822048⟩,⟨8853190023418108,26036816244341652,25356178374340596,32967868813990016,20144874888959688,30943494786425420,29807208968623484,35754003252526796⟩,⟨8853189868499120,26036816089422664,25356178219421608,32967868659071028,20144874734040700,30943494631506432,29807208813704496,35754003097607808⟩,⟨8593099038715841,23909310065521556,25138016739890368,32025459446184812,20144865289872984,29606513200033436,29807199369536780,35017723884956828⟩,⟨8593093050692269,23909304077497984,22380524468337708,29326395074507712,19289172912874808,29184492165008980,27765968820095300,33860805926873528⟩,⟨8593092644376373,14347939324914812,16865551494963636,22944983032033052,15010740561685898,22135302814607832,21371370628520180,26501512557004592⟩,⟨5100053056,6452258871914475,7292644829520853,13744898601382270,8655271710043803,15174579078178888,15947911439511598,22467218807646680⟩]
private theorem credit : claim92 pk2_20_4_4_0 mn introIndices startCap (flat92 56980021273789696) qs92 = true := by decide +kernel
private theorem amount : price pk2_20_4_4_0 lg 56980021273789696 ≤ 102744022507637370 := by decide +kernel
theorem cert : Cert pk2_20_4_4_0 vx1 102744022507637370 := approve _ lg mn tickets _ success 56980021273789696 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_20_4_4_0 102744022507637370 ≤ 106968175344238585 := by decide +kernel
end pk2_20_4_4_0_v
namespace pk2_21_0_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3915744119334,210546430038,37425280004,0],
vx0,
![0,0,295789645,0],
vx64,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,2261725821],
vx0,
![0,0,132703363972,0],
![0,637269704183,0,0],
![12218915528761,0,0,0],
![0,23019948069,1781493088,0],
![29799712010230,568122832792,35707971293,0],
vx65] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706974110945,147432778898,25872311360,531600859]
  | some i => match i.val with
    | 1 => ![339162340583,51041092743,8669966979,546762889]
    | 3 => ![767009209252,58285707578,12759172987,270022592]
    | 4 => ![1435012263922,55074259608,19235937777,308694356]
    | 5 => vx34
    | 7 => vx34
    | 9 => ![2213592190225,144073347755,22299536792,657501020]
    | 10 => vx34
    | 12 => ![2192286636484,168576581801,20953113064,664558322]
    | 13 => ![2044025195385,144073347755,19536084092,714398328]
    | 15 => ![2342709611935,162122463887,22390802338,620320856]
    | 16 => ![3153358555645,175439613247,30138695516,452860732]
    | 17 => vx34
    | 18 => ![2224462909645,150172436607,21260643008,653900162]
    | 23 => ![2706974110945,168106427179,25872311834,531600859]
    | 24 => ![2701267335955,168012740067,25817768932,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(237797777,1064257),rt3,rt0,rt3,rt668,rt463,rt618,rt464,rt3,rt3,rt2,rt3,rt1,rt0,rt0,rt0,rt0,rt5,rt1,(243516401,1031943),(98363599,2765391),rt2,rt992,rt386,rt387] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt1,rt414,rt414,rt135,rt135,rt135,rt414,rt135,rt135,rt135,rt1,rt135,rt135,rt83,rt83,rt386,rt387],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt1,rt2,rt1,rt1,rt1,rt465,rt772,rt466,rt5,rt1,rt3,rt1,rt0,rt1,rt3,rt1,rt2,rt0,rt0,rt1,(106519896,2542104),rt1,(201367476,1274216),rt993,rt994] [rt35,rt35,rt35,rt35,rt35,rt35,rt35,rt35,rt533,rt1,rt1,rt136,rt136,rt136,rt533,rt136,rt136,rt136,rt533,rt136,rt136,(119107591,2260063),(119362670,2255163),rt993,rt994],
quote90 11937 55073474271 8038767761 221278160 1157603 221278160 1157603 176075538 1483825 99521492 2731804 [rt2,rt8,rt1,rt1,rt2,(226826829,1126250),rt2,(138616381,1924553),rt5,rt0,rt2,rt1,rt0,rt0,rt5,rt0,rt3,rt0,rt3,rt1,(119254437,2257242),rt1,(208921679,1227425),rt995,rt996] [rt137,rt137,rt137,rt137,rt137,rt137,rt137,rt137,rt2,rt2,rt2,rt138,rt138,rt138,rt2,rt138,rt138,rt138,rt2,rt138,rt138,(123246099,2180554),(123840503,2169134),rt995,rt996],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt15,rt5,rt3,rt3,rt0,rt3,rt1,rt39,rt15,rt3,rt0,rt5,rt5,rt1,rt3,rt5,rt6,rt0,rt3,rt3,rt280,rt0,rt804,rt191,rt192] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt0,rt0,rt13,rt13,rt13,rt5,rt13,rt13,rt13,rt1,rt13,rt13,rt83,rt388,rt191,rt192],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt0,rt1,rt3,rt2,rt2,rt65,rt736,rt39,rt0,rt3,rt1,rt2,rt1,rt2,rt3,rt1,rt3,rt3,rt0,rt389,rt280,rt1,rt804,rt191,rt192] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt0,rt2,rt13,rt13,rt13,(252041328,986697),rt13,rt13,rt13,rt1,rt13,rt13,rt83,rt388,rt191,rt192],
quote90 11937 144072471852 3904513193 188979054 1376886 0 0 0 0 0 0 [rt0,rt0,rt0,rt2,rt2,(225247784,1135172),rt2,(137651410,1939093),rt0,rt2,rt1,rt2,rt3,rt1,rt2,rt0,rt2,rt0,rt2,rt389,(116847190,2303490),rt2,rt1,rt997,rt998] [rt244,rt244,rt244,rt244,rt244,rt244,rt244,rt244,rt1,rt1,(259212393,961484),rt245,rt245,rt245,rt2,rt245,rt245,rt245,(259212393,961484),rt245,rt245,rt83,(122994045,2185397),rt997,rt998],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt6,rt0,rt6,rt3,rt1,rt65,rt3,rt39,rt1,rt10,rt1,rt6,rt3,rt3,rt2,rt0,rt3,rt1,rt3,rt3,rt280,rt3,rt804,rt191,rt192] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt1,rt0,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt0,rt13,rt13,rt83,rt388,rt191,rt192],
quote90 11937 168575788629 2744696090 177568679 1471450 0 0 0 0 0 0 [rt5,rt2,rt2,rt1,rt1,rt1,rt2,(129340148,2064330),rt0,rt3,rt2,rt0,rt1,rt0,rt1,rt1,rt1,rt2,rt1,(244614402,1025739),(116441027,2311294),(302334109,809870),(207252748,1236855),rt999,rt1000] [rt139,rt139,rt139,rt139,rt139,rt139,rt139,rt139,rt2,rt1,rt1001,rt140,rt140,rt140,rt2,rt140,rt140,rt140,rt2,rt140,rt140,(122285876,2199002),(122851226,2188140),rt999,rt1000],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt5,rt0,rt5,rt1,rt3,rt0,rt0,rt39,rt0,rt1,rt10,rt5,rt0,rt10,rt3,rt5,rt10,rt3,rt0,rt389,rt280,rt0,rt3,rt191,rt387] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt10,rt5,rt13,rt13,rt13,rt10,rt13,rt13,rt13,rt15,rt13,rt13,rt83,rt388,rt191,rt387],
quote90 11937 162121566703 2901152708 189752491 1370476 0 0 0 0 0 0 [rt5,rt1,rt6,rt0,rt0,rt3,rt1,rt5,rt0,rt1,rt0,rt1,rt10,rt3,rt5,rt0,rt3,rt15,rt6,rt0,(119308632,2256201),rt2,rt1,(143720285,1847646),(144069988,1842376)] [rt559,rt559,rt559,rt559,rt559,rt559,rt559,rt559,rt0,rt1,rt1,rt560,rt560,rt560,rt3,rt560,rt560,rt560,rt0,rt560,rt560,(123204527,2181353),(123859559,2168768),(143720285,1847646),(144069988,1842376)],
quote90 0 175438739585 0 202924386 1261313 0 0 0 0 0 0 [rt2,rt1,rt5,rt2,rt1,rt2,rt2,rt350,rt0,rt0,rt1,rt0,rt0,rt1,rt0,rt2,rt5,rt0,rt0,(249660649,997224),(134762516,1982624),rt2,(218121161,1175442),(146133577,1811282),(145721004,1817498)] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt0,rt1,rt2,rt246,rt246,rt246,rt1,rt246,rt246,rt246,rt2,rt246,rt246,(128155257,2086239),(129293592,2065032),(146133577,1811282),(145721004,1817498)],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt0,rt1,rt3,rt0,rt1,rt65,rt1,rt39,rt6,rt0,rt10,rt0,rt1,rt1,rt0,rt6,rt3,rt1,rt3,rt389,rt280,rt1,rt1,rt191,rt192] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt0,rt3,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt0,rt13,rt13,rt83,rt388,rt191,rt192],
quote90 11937 150171569602 4187955988 180174870 1449851 0 0 0 0 0 0 [rt0,rt1,rt3,rt2,rt2,(214753908,1194469),rt2,(131238485,2035725),rt2,rt1,rt0,rt2,rt1,rt8,rt2,rt1,rt0,rt3,rt1,(231081997,1102205),(117054425,2299509),rt2,rt1,rt1002,rt1003] [rt141,rt141,rt141,rt141,rt141,rt141,rt141,rt141,(259672120,959867),rt2,rt2,rt142,rt142,rt142,rt1,rt142,rt142,rt142,rt2,rt142,rt142,(118762052,2266702),(123066915,2183997),rt1002,rt1003],
quote90 1463 168105627221 3862650 219256805 1169025 0 0 0 0 0 0 [rt8,rt2,rt8,rt2,rt2,rt2,rt1,rt153,rt0,rt1,rt8,rt5,rt1,rt1,rt0,rt1,rt1,rt0,rt0,(244268698,1027692),rt737,(310105355,782547),(213073161,1203966),rt537,rt538] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt2,rt2,rt2,rt47,rt47,rt47,rt2,rt47,rt47,rt47,rt1,rt47,rt47,(125429134,2138613),rt1005,rt537,rt538],
quote90 0 168011879094 0 218794581 1171637 0 0 0 0 0 0 [rt0,rt2,rt2,rt2,rt1,rt1,rt2,rt327,rt2,rt1,rt3,rt3,rt3,rt0,rt0,rt2,rt0,rt1,rt3,rt1,(126144032,2124879),rt2,rt1,rt1006,rt1007] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt2,rt2,rt2,rt143,rt143,rt143,rt2,rt143,rt143,rt143,rt1,rt143,rt143,(125394282,2139283),(126263083,2122591),rt1006,rt1007],
quote90 11937 147431854901 2908087761 202924386 1261313 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,rt2,rt2,(323403846,735791),rt153,rt0,rt1,rt0,rt0,rt1,rt0,rt1,rt3,rt0,rt5,rt3,(229067517,1113588),rt737,rt2,rt1,rt537,rt538] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt1,rt2,rt2,rt47,rt47,rt47,rt2,rt47,rt47,rt47,rt2,rt47,rt47,(117743549,2286269),rt1005,rt537,rt538]]
private theorem success : checkAll pk2_21_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨35638612606628112,54109608317565448,49465604277368952,61694275302504872,44298276319031352,58018962457605608,56225958987669792,63704320440442648⟩,⟨35638611656399192,50711427453222952,45040965992502960,56649929602268448,41437493606669216,53914521298340424,49974984022172792,58988159526785712⟩,⟨19831999367646604,39544437528118840,41722486971457848,49051099010734440,36964732676120984,46101169852668104,45145472862729552,51505476194231792⟩,⟨19831991150384996,37504019045124136,41507465437318024,48292515161337184,33354224647441372,45155460243448112,45145464645467944,50847151842656800⟩,⟨16780151368532960,35256100682444520,39536959026980640,46322770485827656,30556123296409188,42797355120620616,43610610094617840,49206250981972744⟩,⟨16780150521164752,35028358150119016,34985596647922904,44109435677782832,28990671093600496,41940393541641488,40316289701280048,47490944225453272⟩,⟨14057303678483518,31632382632601868,34985588020995896,42411492881621800,28051391653409200,38922914653232752,39906227762556336,45867722877274816⟩,⟨14057302121608294,31632381075726644,32369550921306620,41064102543619088,26885216098623508,38315368761304960,37919803294476824,44671660479996400⟩,⟨8178856663346790,29734811562906352,29753506068956980,39497129832922960,21837538293633816,36627260225225680,35103336029824880,42854088443610608⟩,⟨8178856267243174,27305971178119964,29753505672853364,38399256336654160,21837537897530200,34960812287534244,35103335633721264,41980763831869168⟩,⟨8178856044044354,27305970954921144,29753505449654544,38399256113455344,21837537674331380,34960812064335424,35103335410522444,41980763608670352⟩,⟨7171172655768632,24937843107242744,29753496590941840,37328820982081592,21804092253966732,33336016852574600,35103326551809740,41129263639710760⟩,⟨7171165314452468,24937835765926580,25989768593763476,31728839548682804,20720164942413672,32713922567159776,32375890415142728,39492105450742544⟩,⟨9247803272,17515590629751222,12635870329247726,24693008171639092,15300564630005938,23747580605137392,24013090587223044,29718317100628672⟩,⟨9123842688,6644780939596581,8086497476577951,14731269292331842,9639760489396756,16357388733827766,17726248842132018,24443877086563032⟩]
private theorem credit : claim92 pk2_21_0_0_0 mn introIndices startCap (flat92 64900364604126288) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_0_0_0 lg 64900364604126288 ≤ 119168323805584159 := by decide +kernel
theorem cert : Cert pk2_21_0_0_0 vx1 119168323805584159 := approve _ lg mn tickets _ success 64900364604126288 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_21_0_0_0 119168323805584159 ≤ 123105479149342170 := by decide +kernel
end pk2_21_0_0_0_v

end
end Band78A1.Early80

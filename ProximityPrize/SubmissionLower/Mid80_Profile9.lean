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
def pk2_29_29_25_0 : Profile := ⟨HS358, ML662, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_29_29_25_0_seedTab (i : ℕ) : Mass := ML389.getD i (fun _ => 0)
private theorem pk2_29_29_25_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_25_0.cutWeight 0) i k = pk2_29_29_25_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_25_0.cutWeight 0) pk2_29_29_25_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_25_0_seedLimit_eq : pk2_29_29_25_0.seedLimit = 6080837495 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_25_0.cutWeight 0) pk2_29_29_25_0.history pk2_29_29_25_0_seedTab pk2_29_29_25_0_seedRun]; decide +kernel
private def pk2_29_29_25_0_pointTab (i : ℕ) : Mass := ML390.getD i (fun _ => 0)
private theorem pk2_29_29_25_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_25_0.cutWeight 2) i k = pk2_29_29_25_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_25_0.cutWeight 2) pk2_29_29_25_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_25_0_pointLimit_eq : pk2_29_29_25_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_25_0.cutWeight 2) (fun _ => pk2_29_29_25_0.initialMass) pk2_29_29_25_0_pointTab pk2_29_29_25_0_pointRun]; decide +kernel
theorem pk2_29_29_25_0_valid : pk2_29_29_25_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_25_0 W53 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_25_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_25_0
section Prof_pk2_29_29_28_0
def pk2_29_29_28_0 : Profile := ⟨HS175, ML391, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_29_29_28_0_seedTab (i : ℕ) : Mass := ML392.getD i (fun _ => 0)
private theorem pk2_29_29_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_28_0.cutWeight 0) i k = pk2_29_29_28_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_28_0.cutWeight 0) pk2_29_29_28_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_28_0_seedLimit_eq : pk2_29_29_28_0.seedLimit = 5234077575 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_28_0.cutWeight 0) pk2_29_29_28_0.history pk2_29_29_28_0_seedTab pk2_29_29_28_0_seedRun]; decide +kernel
private def pk2_29_29_28_0_pointTab (i : ℕ) : Mass := ML393.getD i (fun _ => 0)
private theorem pk2_29_29_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_28_0.cutWeight 2) i k = pk2_29_29_28_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_28_0.cutWeight 2) pk2_29_29_28_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_28_0_pointLimit_eq : pk2_29_29_28_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_28_0.cutWeight 2) (fun _ => pk2_29_29_28_0.initialMass) pk2_29_29_28_0_pointTab pk2_29_29_28_0_pointRun]; decide +kernel
theorem pk2_29_29_28_0_valid : pk2_29_29_28_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_28_0 W49 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_28_0
section Prof_pk2_29_29_29_0
def pk2_29_29_29_0 : Profile := ⟨HS359, ML663, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_29_29_29_0_seedTab (i : ℕ) : Mass := ML392.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 0) i k = pk2_29_29_29_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_29_0_seedLimit_eq : pk2_29_29_29_0.seedLimit = 5201117655 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0.history pk2_29_29_29_0_seedTab pk2_29_29_29_0_seedRun]; decide +kernel
private def pk2_29_29_29_0_pointTab (i : ℕ) : Mass := ML393.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 2) i k = pk2_29_29_29_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_29_0.cutWeight 2) pk2_29_29_29_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_29_0_pointLimit_eq : pk2_29_29_29_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0.cutWeight 2) (fun _ => pk2_29_29_29_0.initialMass) pk2_29_29_29_0_pointTab pk2_29_29_29_0_pointRun]; decide +kernel
theorem pk2_29_29_29_0_valid : pk2_29_29_29_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_29_0 W50 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_29_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_29_0
section Prof_pk2_29_29_4_0
def pk2_29_29_4_0 : Profile := ⟨HS176, ML394, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_29_29_4_0_seedTab (i : ℕ) : Mass := ML376.getD i (fun _ => 0)
private theorem pk2_29_29_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_4_0.cutWeight 0) i k = pk2_29_29_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_4_0.cutWeight 0) pk2_29_29_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_4_0_seedLimit_eq : pk2_29_29_4_0.seedLimit = 5260537608 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_4_0.cutWeight 0) pk2_29_29_4_0.history pk2_29_29_4_0_seedTab pk2_29_29_4_0_seedRun]; decide +kernel
private def pk2_29_29_4_0_pointTab (i : ℕ) : Mass := ML377.getD i (fun _ => 0)
private theorem pk2_29_29_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_4_0.cutWeight 2) i k = pk2_29_29_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_4_0.cutWeight 2) pk2_29_29_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_4_0_pointLimit_eq : pk2_29_29_4_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_4_0.cutWeight 2) (fun _ => pk2_29_29_4_0.initialMass) pk2_29_29_4_0_pointTab pk2_29_29_4_0_pointRun]; decide +kernel
theorem pk2_29_29_4_0_valid : pk2_29_29_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_4_0 W49 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_4_0
section Prof_pk2_29_29_5_0
def pk2_29_29_5_0 : Profile := ⟨HS360, ML664, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_29_29_5_0_seedTab (i : ℕ) : Mass := ML376.getD i (fun _ => 0)
private theorem pk2_29_29_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_5_0.cutWeight 0) i k = pk2_29_29_5_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_5_0.cutWeight 0) pk2_29_29_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_5_0_seedLimit_eq : pk2_29_29_5_0.seedLimit = 5227577688 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_5_0.cutWeight 0) pk2_29_29_5_0.history pk2_29_29_5_0_seedTab pk2_29_29_5_0_seedRun]; decide +kernel
private def pk2_29_29_5_0_pointTab (i : ℕ) : Mass := ML377.getD i (fun _ => 0)
private theorem pk2_29_29_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_5_0.cutWeight 2) i k = pk2_29_29_5_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_5_0.cutWeight 2) pk2_29_29_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_5_0_pointLimit_eq : pk2_29_29_5_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_5_0.cutWeight 2) (fun _ => pk2_29_29_5_0.initialMass) pk2_29_29_5_0_pointTab pk2_29_29_5_0_pointRun]; decide +kernel
theorem pk2_29_29_5_0_valid : pk2_29_29_5_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_5_0 W50 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_5_0
section Prof_pk2_29_29_8_0
def pk2_29_29_8_0 : Profile := ⟨HS177, ML395, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_29_29_8_0_seedTab (i : ℕ) : Mass := ML396.getD i (fun _ => 0)
private theorem pk2_29_29_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_8_0.cutWeight 0) i k = pk2_29_29_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_8_0.cutWeight 0) pk2_29_29_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_8_0_seedLimit_eq : pk2_29_29_8_0.seedLimit = 6184141134 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_8_0.cutWeight 0) pk2_29_29_8_0.history pk2_29_29_8_0_seedTab pk2_29_29_8_0_seedRun]; decide +kernel
private def pk2_29_29_8_0_pointTab (i : ℕ) : Mass := ML397.getD i (fun _ => 0)
private theorem pk2_29_29_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_8_0.cutWeight 2) i k = pk2_29_29_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_8_0.cutWeight 2) pk2_29_29_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_8_0_pointLimit_eq : pk2_29_29_8_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_8_0.cutWeight 2) (fun _ => pk2_29_29_8_0.initialMass) pk2_29_29_8_0_pointTab pk2_29_29_8_0_pointRun]; decide +kernel
theorem pk2_29_29_8_0_valid : pk2_29_29_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_8_0 W57 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_8_0
section Prof_pk2_29_29_9_0
def pk2_29_29_9_0 : Profile := ⟨HS361, ML665, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_29_29_9_0_seedTab (i : ℕ) : Mass := ML396.getD i (fun _ => 0)
private theorem pk2_29_29_9_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_9_0.cutWeight 0) i k = pk2_29_29_9_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_9_0.cutWeight 0) pk2_29_29_9_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_9_0_seedLimit_eq : pk2_29_29_9_0.seedLimit = 6085261374 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_9_0.cutWeight 0) pk2_29_29_9_0.history pk2_29_29_9_0_seedTab pk2_29_29_9_0_seedRun]; decide +kernel
private def pk2_29_29_9_0_pointTab (i : ℕ) : Mass := ML397.getD i (fun _ => 0)
private theorem pk2_29_29_9_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_9_0.cutWeight 2) i k = pk2_29_29_9_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_9_0.cutWeight 2) pk2_29_29_9_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_9_0_pointLimit_eq : pk2_29_29_9_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_9_0.cutWeight 2) (fun _ => pk2_29_29_9_0.initialMass) pk2_29_29_9_0_pointTab pk2_29_29_9_0_pointRun]; decide +kernel
theorem pk2_29_29_9_0_valid : pk2_29_29_9_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_9_0 W57 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_9_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_9_0
section Prof_pk2_29_4_0_0
def pk2_29_4_0_0 : Profile := ⟨HS178, ML398, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_29_4_0_0_seedTab (i : ℕ) : Mass := ML399.getD i (fun _ => 0)
private theorem pk2_29_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_0_0.cutWeight 0) i k = pk2_29_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_4_0_0.cutWeight 0) pk2_29_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_4_0_0_seedLimit_eq : pk2_29_4_0_0.seedLimit = 6302059619 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_0_0.cutWeight 0) pk2_29_4_0_0.history pk2_29_4_0_0_seedTab pk2_29_4_0_0_seedRun]; decide +kernel
private def pk2_29_4_0_0_pointTab (i : ℕ) : Mass := ML400.getD i (fun _ => 0)
private theorem pk2_29_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_0_0.cutWeight 2) i k = pk2_29_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_4_0_0.cutWeight 2) pk2_29_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_4_0_0_pointLimit_eq : pk2_29_4_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_0_0.cutWeight 2) (fun _ => pk2_29_4_0_0.initialMass) pk2_29_4_0_0_pointTab pk2_29_4_0_0_pointRun]; decide +kernel
theorem pk2_29_4_0_0_valid : pk2_29_4_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_4_0_0 W53 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_4_0_0
section Prof_pk2_29_4_4_0
def pk2_29_4_4_0 : Profile := ⟨HS362, ML666, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_29_4_4_0_seedTab (i : ℕ) : Mass := ML667.getD i (fun _ => 0)
private theorem pk2_29_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_4_0.cutWeight 0) i k = pk2_29_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_4_4_0.cutWeight 0) pk2_29_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_4_4_0_seedLimit_eq : pk2_29_4_4_0.seedLimit = 5312143611 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_4_0.cutWeight 0) pk2_29_4_4_0.history pk2_29_4_4_0_seedTab pk2_29_4_4_0_seedRun]; decide +kernel
private def pk2_29_4_4_0_pointTab (i : ℕ) : Mass := ML668.getD i (fun _ => 0)
private theorem pk2_29_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_4_0.cutWeight 2) i k = pk2_29_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_4_4_0.cutWeight 2) pk2_29_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_4_4_0_pointLimit_eq : pk2_29_4_4_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_4_0.cutWeight 2) (fun _ => pk2_29_4_4_0.initialMass) pk2_29_4_4_0_pointTab pk2_29_4_4_0_pointRun]; decide +kernel
theorem pk2_29_4_4_0_valid : pk2_29_4_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_4_4_0 W46 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_4_4_0
section Prof_pk2_29_5_0_0
def pk2_29_5_0_0 : Profile := ⟨HS179, ML401, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_29_5_0_0_seedTab (i : ℕ) : Mass := ML399.getD i (fun _ => 0)
private theorem pk2_29_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_0_0.cutWeight 0) i k = pk2_29_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_5_0_0.cutWeight 0) pk2_29_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_5_0_0_seedLimit_eq : pk2_29_5_0_0.seedLimit = 6221031539 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_0_0.cutWeight 0) pk2_29_5_0_0.history pk2_29_5_0_0_seedTab pk2_29_5_0_0_seedRun]; decide +kernel
private def pk2_29_5_0_0_pointTab (i : ℕ) : Mass := ML400.getD i (fun _ => 0)
private theorem pk2_29_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_0_0.cutWeight 2) i k = pk2_29_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_5_0_0.cutWeight 2) pk2_29_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_5_0_0_pointLimit_eq : pk2_29_5_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_0_0.cutWeight 2) (fun _ => pk2_29_5_0_0.initialMass) pk2_29_5_0_0_pointTab pk2_29_5_0_0_pointRun]; decide +kernel
theorem pk2_29_5_0_0_valid : pk2_29_5_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_5_0_0 W53 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_5_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_5_0_0
section Prof_pk2_29_5_4_0
def pk2_29_5_4_0 : Profile := ⟨HS363, ML669, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_29_5_4_0_seedTab (i : ℕ) : Mass := ML667.getD i (fun _ => 0)
private theorem pk2_29_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_4_0.cutWeight 0) i k = pk2_29_5_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_5_4_0.cutWeight 0) pk2_29_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_5_4_0_seedLimit_eq : pk2_29_5_4_0.seedLimit = 5285134251 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_4_0.cutWeight 0) pk2_29_5_4_0.history pk2_29_5_4_0_seedTab pk2_29_5_4_0_seedRun]; decide +kernel
private def pk2_29_5_4_0_pointTab (i : ℕ) : Mass := ML668.getD i (fun _ => 0)
private theorem pk2_29_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_4_0.cutWeight 2) i k = pk2_29_5_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_5_4_0.cutWeight 2) pk2_29_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_5_4_0_pointLimit_eq : pk2_29_5_4_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_4_0.cutWeight 2) (fun _ => pk2_29_5_4_0.initialMass) pk2_29_5_4_0_pointTab pk2_29_5_4_0_pointRun]; decide +kernel
theorem pk2_29_5_4_0_valid : pk2_29_5_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_5_4_0 W46 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_5_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_5_4_0
section Prof_pk2_29_8_0_0
def pk2_29_8_0_0 : Profile := ⟨HS180, ML402, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_29_8_0_0_seedTab (i : ℕ) : Mass := ML351.getD i (fun _ => 0)
private theorem pk2_29_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_0_0.cutWeight 0) i k = pk2_29_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_8_0_0.cutWeight 0) pk2_29_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_8_0_0_seedLimit_eq : pk2_29_8_0_0.seedLimit = 6948245517 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_0_0.cutWeight 0) pk2_29_8_0_0.history pk2_29_8_0_0_seedTab pk2_29_8_0_0_seedRun]; decide +kernel
private def pk2_29_8_0_0_pointTab (i : ℕ) : Mass := ML352.getD i (fun _ => 0)
private theorem pk2_29_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_0_0.cutWeight 2) i k = pk2_29_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_8_0_0.cutWeight 2) pk2_29_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_8_0_0_pointLimit_eq : pk2_29_8_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_0_0.cutWeight 2) (fun _ => pk2_29_8_0_0.initialMass) pk2_29_8_0_0_pointTab pk2_29_8_0_0_pointRun]; decide +kernel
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
def pk2_29_8_8_0 : Profile := ⟨HS364, ML670, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_29_8_8_0_seedTab (i : ℕ) : Mass := ML351.getD i (fun _ => 0)
private theorem pk2_29_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_8_0.cutWeight 0) i k = pk2_29_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_8_8_0.cutWeight 0) pk2_29_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_8_8_0_seedLimit_eq : pk2_29_8_8_0.seedLimit = 6929937654 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_8_0.cutWeight 0) pk2_29_8_8_0.history pk2_29_8_8_0_seedTab pk2_29_8_8_0_seedRun]; decide +kernel
private def pk2_29_8_8_0_pointTab (i : ℕ) : Mass := ML352.getD i (fun _ => 0)
private theorem pk2_29_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_8_0.cutWeight 2) i k = pk2_29_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_8_8_0.cutWeight 2) pk2_29_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_8_8_0_pointLimit_eq : pk2_29_8_8_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_8_0.cutWeight 2) (fun _ => pk2_29_8_8_0.initialMass) pk2_29_8_8_0_pointTab pk2_29_8_8_0_pointRun]; decide +kernel
theorem pk2_29_8_8_0_valid : pk2_29_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_8_8_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_8_8_0
section Prof_pk2_29_9_0_0
def pk2_29_9_0_0 : Profile := ⟨HS181, ML403, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_29_9_0_0_seedTab (i : ℕ) : Mass := ML351.getD i (fun _ => 0)
private theorem pk2_29_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_0_0.cutWeight 0) i k = pk2_29_9_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_9_0_0.cutWeight 0) pk2_29_9_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_9_0_0_seedLimit_eq : pk2_29_9_0_0.seedLimit = 6867217437 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_0_0.cutWeight 0) pk2_29_9_0_0.history pk2_29_9_0_0_seedTab pk2_29_9_0_0_seedRun]; decide +kernel
private def pk2_29_9_0_0_pointTab (i : ℕ) : Mass := ML352.getD i (fun _ => 0)
private theorem pk2_29_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_0_0.cutWeight 2) i k = pk2_29_9_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_9_0_0.cutWeight 2) pk2_29_9_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_9_0_0_pointLimit_eq : pk2_29_9_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_0_0.cutWeight 2) (fun _ => pk2_29_9_0_0.initialMass) pk2_29_9_0_0_pointTab pk2_29_9_0_0_pointRun]; decide +kernel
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
def pk2_29_9_1_0 : Profile := ⟨HS365, ML671, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_29_9_1_0_seedTab (i : ℕ) : Mass := ML351.getD i (fun _ => 0)
private theorem pk2_29_9_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_1_0.cutWeight 0) i k = pk2_29_9_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_9_1_0.cutWeight 0) pk2_29_9_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_9_1_0_seedLimit_eq : pk2_29_9_1_0.seedLimit = 6768337677 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_1_0.cutWeight 0) pk2_29_9_1_0.history pk2_29_9_1_0_seedTab pk2_29_9_1_0_seedRun]; decide +kernel
private def pk2_29_9_1_0_pointTab (i : ℕ) : Mass := ML352.getD i (fun _ => 0)
private theorem pk2_29_9_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_1_0.cutWeight 2) i k = pk2_29_9_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_9_1_0.cutWeight 2) pk2_29_9_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_9_1_0_pointLimit_eq : pk2_29_9_1_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_1_0.cutWeight 2) (fun _ => pk2_29_9_1_0.initialMass) pk2_29_9_1_0_pointTab pk2_29_9_1_0_pointRun]; decide +kernel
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
def pk2_29_9_8_0 : Profile := ⟨HS182, ML404, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_29_9_8_0_seedTab (i : ℕ) : Mass := ML351.getD i (fun _ => 0)
private theorem pk2_29_9_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_8_0.cutWeight 0) i k = pk2_29_9_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_9_8_0.cutWeight 0) pk2_29_9_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_9_8_0_seedLimit_eq : pk2_29_9_8_0.seedLimit = 6848909574 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_8_0.cutWeight 0) pk2_29_9_8_0.history pk2_29_9_8_0_seedTab pk2_29_9_8_0_seedRun]; decide +kernel
private def pk2_29_9_8_0_pointTab (i : ℕ) : Mass := ML352.getD i (fun _ => 0)
private theorem pk2_29_9_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_8_0.cutWeight 2) i k = pk2_29_9_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_9_8_0.cutWeight 2) pk2_29_9_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_9_8_0_pointLimit_eq : pk2_29_9_8_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_8_0.cutWeight 2) (fun _ => pk2_29_9_8_0.initialMass) pk2_29_9_8_0_pointTab pk2_29_9_8_0_pointRun]; decide +kernel
theorem pk2_29_9_8_0_valid : pk2_29_9_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_9_8_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_9_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_9_8_0
section Prof_pk2_4_0_0_0
def pk2_4_0_0_0 : Profile := ⟨HS366, ML672, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk2_4_0_0_0_seedTab (i : ℕ) : Mass := ML673.getD i (fun _ => 0)
private theorem pk2_4_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_0_0_0.cutWeight 0) i k = pk2_4_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_4_0_0_0.cutWeight 0) pk2_4_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_4_0_0_0_seedLimit_eq : pk2_4_0_0_0.seedLimit = 7310050938 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_4_0_0_0.cutWeight 0) pk2_4_0_0_0.history pk2_4_0_0_0_seedTab pk2_4_0_0_0_seedRun]; decide +kernel
private def pk2_4_0_0_0_pointTab (i : ℕ) : Mass := ML674.getD i (fun _ => 0)
private theorem pk2_4_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_0_0_0.cutWeight 2) i k = pk2_4_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_4_0_0_0.cutWeight 2) pk2_4_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_4_0_0_0_pointLimit_eq : pk2_4_0_0_0.pointLimit = 1520395450344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_4_0_0_0.cutWeight 2) (fun _ => pk2_4_0_0_0.initialMass) pk2_4_0_0_0_pointTab pk2_4_0_0_0_pointRun]; decide +kernel
theorem pk2_4_0_0_0_valid : pk2_4_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_4_0_0_0 W74 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_4_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_4_0_0_0
section Prof_pk2_4_4_0_0
def pk2_4_4_0_0 : Profile := ⟨HS183, ML405, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk2_4_4_0_0_seedTab (i : ℕ) : Mass := ML10.getD i (fun _ => 0)
private theorem pk2_4_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_4_0_0.cutWeight 0) i k = pk2_4_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_4_4_0_0.cutWeight 0) pk2_4_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_4_4_0_0_seedLimit_eq : pk2_4_4_0_0.seedLimit = 6551885042 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_4_4_0_0.cutWeight 0) pk2_4_4_0_0.history pk2_4_4_0_0_seedTab pk2_4_4_0_0_seedRun]; decide +kernel
private def pk2_4_4_0_0_pointTab (i : ℕ) : Mass := ML11.getD i (fun _ => 0)
private theorem pk2_4_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_4_0_0.cutWeight 2) i k = pk2_4_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_4_4_0_0.cutWeight 2) pk2_4_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_4_4_0_0_pointLimit_eq : pk2_4_4_0_0.pointLimit = 1520395450344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_4_4_0_0.cutWeight 2) (fun _ => pk2_4_4_0_0.initialMass) pk2_4_4_0_0_pointTab pk2_4_4_0_0_pointRun]; decide +kernel
theorem pk2_4_4_0_0_valid : pk2_4_4_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_4_4_0_0 W58 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_4_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_4_4_0_0
section Prof_pk2_5_0_0_0
def pk2_5_0_0_0 : Profile := ⟨HS367, ML675, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk2_5_0_0_0_seedTab (i : ℕ) : Mass := ML673.getD i (fun _ => 0)
private theorem pk2_5_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_0_0_0.cutWeight 0) i k = pk2_5_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_5_0_0_0.cutWeight 0) pk2_5_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_5_0_0_0_seedLimit_eq : pk2_5_0_0_0.seedLimit = 7153964658 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_5_0_0_0.cutWeight 0) pk2_5_0_0_0.history pk2_5_0_0_0_seedTab pk2_5_0_0_0_seedRun]; decide +kernel
private def pk2_5_0_0_0_pointTab (i : ℕ) : Mass := ML674.getD i (fun _ => 0)
private theorem pk2_5_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_0_0_0.cutWeight 2) i k = pk2_5_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_5_0_0_0.cutWeight 2) pk2_5_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_5_0_0_0_pointLimit_eq : pk2_5_0_0_0.pointLimit = 1397749831776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_5_0_0_0.cutWeight 2) (fun _ => pk2_5_0_0_0.initialMass) pk2_5_0_0_0_pointTab pk2_5_0_0_0_pointRun]; decide +kernel
theorem pk2_5_0_0_0_valid : pk2_5_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_5_0_0_0 W74 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_5_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_5_0_0_0
section Prof_pk2_5_4_0_0
def pk2_5_4_0_0 : Profile := ⟨HS5, ML13, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk2_5_4_0_0_seedTab (i : ℕ) : Mass := ML10.getD i (fun _ => 0)
private theorem pk2_5_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_4_0_0.cutWeight 0) i k = pk2_5_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_5_4_0_0.cutWeight 0) pk2_5_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_5_4_0_0_seedLimit_eq : pk2_5_4_0_0.seedLimit = 6479504162 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_5_4_0_0.cutWeight 0) pk2_5_4_0_0.history pk2_5_4_0_0_seedTab pk2_5_4_0_0_seedRun]; decide +kernel
private def pk2_5_4_0_0_pointTab (i : ℕ) : Mass := ML11.getD i (fun _ => 0)
private theorem pk2_5_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_4_0_0.cutWeight 2) i k = pk2_5_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_5_4_0_0.cutWeight 2) pk2_5_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_5_4_0_0_pointLimit_eq : pk2_5_4_0_0.pointLimit = 1397749831776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_5_4_0_0.cutWeight 2) (fun _ => pk2_5_4_0_0.initialMass) pk2_5_4_0_0_pointTab pk2_5_4_0_0_pointRun]; decide +kernel
theorem pk2_5_4_0_0_valid : pk2_5_4_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_5_4_0_0 W2 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_5_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_5_4_0_0
section Prof_pk2_5_5_0_0
def pk2_5_5_0_0 : Profile := ⟨HS3, ML9, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk2_5_5_0_0_seedTab (i : ℕ) : Mass := ML10.getD i (fun _ => 0)
private theorem pk2_5_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_5_0_0.cutWeight 0) i k = pk2_5_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_5_5_0_0.cutWeight 0) pk2_5_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_5_5_0_0_seedLimit_eq : pk2_5_5_0_0.seedLimit = 6398476082 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_5_5_0_0.cutWeight 0) pk2_5_5_0_0.history pk2_5_5_0_0_seedTab pk2_5_5_0_0_seedRun]; decide +kernel
private def pk2_5_5_0_0_pointTab (i : ℕ) : Mass := ML11.getD i (fun _ => 0)
private theorem pk2_5_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_5_0_0.cutWeight 2) i k = pk2_5_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_5_5_0_0.cutWeight 2) pk2_5_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_5_5_0_0_pointLimit_eq : pk2_5_5_0_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_5_5_0_0.cutWeight 2) (fun _ => pk2_5_5_0_0.initialMass) pk2_5_5_0_0_pointTab pk2_5_5_0_0_pointRun]; decide +kernel
theorem pk2_5_5_0_0_valid : pk2_5_5_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_5_5_0_0 W2 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_5_5_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_5_5_0_0
section Prof_pk2_8_8_8_0
def pk2_8_8_8_0 : Profile := ⟨HS184, ML406, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk2_8_8_8_0_seedTab (i : ℕ) : Mass := ML407.getD i (fun _ => 0)
private theorem pk2_8_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_8_8_8_0.cutWeight 0) i k = pk2_8_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_8_8_8_0.cutWeight 0) pk2_8_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_8_8_8_0_seedLimit_eq : pk2_8_8_8_0.seedLimit = (3715618761676 / 441 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_8_8_8_0.cutWeight 0) pk2_8_8_8_0.history pk2_8_8_8_0_seedTab pk2_8_8_8_0_seedRun]; decide +kernel
private def pk2_8_8_8_0_pointTab (i : ℕ) : Mass := ML408.getD i (fun _ => 0)
private theorem pk2_8_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_8_8_8_0.cutWeight 2) i k = pk2_8_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_8_8_8_0.cutWeight 2) pk2_8_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_8_8_8_0_pointLimit_eq : pk2_8_8_8_0.pointLimit = 1520395450344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_8_8_8_0.cutWeight 2) (fun _ => pk2_8_8_8_0.initialMass) pk2_8_8_8_0_pointTab pk2_8_8_8_0_pointRun]; decide +kernel
theorem pk2_8_8_8_0_valid : pk2_8_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_8_8_8_0 W59 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_8_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_8_8_8_0
section Prof_p_1_1_1_0_0
def p_1_1_1_0_0 : Profile := ⟨HS368, ML676, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def p_1_1_1_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem p_1_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_1_1_0_0.cutWeight 0) i k = p_1_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_1_1_1_0_0.cutWeight 0) p_1_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_1_1_1_0_0_seedLimit_eq : p_1_1_1_0_0.seedLimit = 2414742140 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_1_1_1_0_0.cutWeight 0) p_1_1_1_0_0.history p_1_1_1_0_0_seedTab p_1_1_1_0_0_seedRun]; decide +kernel
private def p_1_1_1_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem p_1_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_1_1_0_0.cutWeight 2) i k = p_1_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_1_1_1_0_0.cutWeight 2) p_1_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_1_1_1_0_0_pointLimit_eq : p_1_1_1_0_0.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_1_1_1_0_0.cutWeight 2) (fun _ => p_1_1_1_0_0.initialMass) p_1_1_1_0_0_pointTab p_1_1_1_0_0_pointRun]; decide +kernel
theorem p_1_1_1_0_0_valid : p_1_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_1_1_1_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_1_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_1_1_1_0_0
section Prof_p_8_8_8_0_0
def p_8_8_8_0_0 : Profile := ⟨HS185, ML409, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def p_8_8_8_0_0_seedTab (i : ℕ) : Mass := ML203.getD i (fun _ => 0)
private theorem p_8_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_8_8_8_0_0.cutWeight 0) i k = p_8_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_8_8_8_0_0.cutWeight 0) p_8_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_8_8_8_0_0_seedLimit_eq : p_8_8_8_0_0.seedLimit = (48647108890 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_8_8_8_0_0.cutWeight 0) p_8_8_8_0_0.history p_8_8_8_0_0_seedTab p_8_8_8_0_0_seedRun]; decide +kernel
private def p_8_8_8_0_0_pointTab (i : ℕ) : Mass := ML204.getD i (fun _ => 0)
private theorem p_8_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_8_8_8_0_0.cutWeight 2) i k = p_8_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_8_8_8_0_0.cutWeight 2) p_8_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_8_8_8_0_0_pointLimit_eq : p_8_8_8_0_0.pointLimit = 1520395450344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_8_8_8_0_0.cutWeight 2) (fun _ => p_8_8_8_0_0.initialMass) p_8_8_8_0_0_pointTab p_8_8_8_0_0_pointRun]; decide +kernel
theorem p_8_8_8_0_0_valid : p_8_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_8_8_8_0_0 W27 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_8_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_8_8_8_0_0
section Prof_p_7_1_1_0_0
def p_7_1_1_0_0 : Profile := ⟨HS369, ML677, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def p_7_1_1_0_0_seedTab (i : ℕ) : Mass := ML678.getD i (fun _ => 0)
private theorem p_7_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_7_1_1_0_0.cutWeight 0) i k = p_7_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_7_1_1_0_0.cutWeight 0) p_7_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_7_1_1_0_0_seedLimit_eq : p_7_1_1_0_0.seedLimit = 1894457250 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_7_1_1_0_0.cutWeight 0) p_7_1_1_0_0.history p_7_1_1_0_0_seedTab p_7_1_1_0_0_seedRun]; decide +kernel
private def p_7_1_1_0_0_pointTab (i : ℕ) : Mass := ML679.getD i (fun _ => 0)
private theorem p_7_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_7_1_1_0_0.cutWeight 2) i k = p_7_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_7_1_1_0_0.cutWeight 2) p_7_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_7_1_1_0_0_pointLimit_eq : p_7_1_1_0_0.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_7_1_1_0_0.cutWeight 2) (fun _ => p_7_1_1_0_0.initialMass) p_7_1_1_0_0_pointTab p_7_1_1_0_0_pointRun]; decide +kernel
theorem p_7_1_1_0_0_valid : p_7_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_7_1_1_0_0 W75 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_7_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_7_1_1_0_0
section Prof_pk2_13_13_1_0
def pk2_13_13_1_0 : Profile := ⟨HS186, ML410, [], [], ![0, 0, 0, 0], 0, 0, 322, 8616⟩
private def pk2_13_13_1_0_seedTab (i : ℕ) : Mass := ML279.getD i (fun _ => 0)
private theorem pk2_13_13_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_1_0.cutWeight 0) i k = pk2_13_13_1_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_1_0.cutWeight 0) pk2_13_13_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_1_0_seedLimit_eq : pk2_13_13_1_0.seedLimit = 6182218725 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_1_0.cutWeight 0) pk2_13_13_1_0.history pk2_13_13_1_0_seedTab pk2_13_13_1_0_seedRun]; decide +kernel
private def pk2_13_13_1_0_pointTab (i : ℕ) : Mass := ML280.getD i (fun _ => 0)
private theorem pk2_13_13_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_1_0.cutWeight 2) i k = pk2_13_13_1_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_1_0.cutWeight 2) pk2_13_13_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_1_0_pointLimit_eq : pk2_13_13_1_0.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_1_0.cutWeight 2) (fun _ => pk2_13_13_1_0.initialMass) pk2_13_13_1_0_pointTab pk2_13_13_1_0_pointRun]; decide +kernel
theorem pk2_13_13_1_0_valid : pk2_13_13_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_1_0 W34 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_1_0
section Prof_p_15_13_1_0_0
def p_15_13_1_0_0 : Profile := ⟨HS370, ML680, [], [], ![0, 0, 0, 0], 0, 0, 322, 8616⟩
private def p_15_13_1_0_0_seedTab (i : ℕ) : Mass := ML681.getD i (fun _ => 0)
private theorem p_15_13_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_13_1_0_0.cutWeight 0) i k = p_15_13_1_0_0_seedTab i k := running_eq_table_fast 25 (p_15_13_1_0_0.cutWeight 0) p_15_13_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_13_1_0_0_seedLimit_eq : p_15_13_1_0_0.seedLimit = 1750055923 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_13_1_0_0.cutWeight 0) p_15_13_1_0_0.history p_15_13_1_0_0_seedTab p_15_13_1_0_0_seedRun]; decide +kernel
private def p_15_13_1_0_0_pointTab (i : ℕ) : Mass := ML682.getD i (fun _ => 0)
private theorem p_15_13_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_13_1_0_0.cutWeight 2) i k = p_15_13_1_0_0_pointTab i k := running_eq_table_fast 25 (p_15_13_1_0_0.cutWeight 2) p_15_13_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_13_1_0_0_pointLimit_eq : p_15_13_1_0_0.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_13_1_0_0.cutWeight 2) (fun _ => p_15_13_1_0_0.initialMass) p_15_13_1_0_0_pointTab p_15_13_1_0_0_pointRun]; decide +kernel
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
def pk1_12_12_12_0 : Profile := ⟨HS187, ML411, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk1_12_12_12_0_seedTab (i : ℕ) : Mass := ML203.getD i (fun _ => 0)
private theorem pk1_12_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_12_12_12_0.cutWeight 0) i k = pk1_12_12_12_0_seedTab i k := running_eq_table_fast 25 (pk1_12_12_12_0.cutWeight 0) pk1_12_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_12_12_12_0_seedLimit_eq : pk1_12_12_12_0.seedLimit = 2308632862 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_12_12_12_0.cutWeight 0) pk1_12_12_12_0.history pk1_12_12_12_0_seedTab pk1_12_12_12_0_seedRun]; decide +kernel
private def pk1_12_12_12_0_pointTab (i : ℕ) : Mass := ML204.getD i (fun _ => 0)
private theorem pk1_12_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_12_12_12_0.cutWeight 2) i k = pk1_12_12_12_0_pointTab i k := running_eq_table_fast 25 (pk1_12_12_12_0.cutWeight 2) pk1_12_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_12_12_12_0_pointLimit_eq : pk1_12_12_12_0.pointLimit = 1578461231304 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_12_12_12_0.cutWeight 2) (fun _ => pk1_12_12_12_0.initialMass) pk1_12_12_12_0_pointTab pk1_12_12_12_0_pointRun]; decide +kernel
theorem pk1_12_12_12_0_valid : pk1_12_12_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_12_12_12_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_12_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_12_12_12_0
section Prof_pk1_14_12_12_0
def pk1_14_12_12_0 : Profile := ⟨HS371, ML683, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk1_14_12_12_0_seedTab (i : ℕ) : Mass := ML52.getD i (fun _ => 0)
private theorem pk1_14_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_12_12_0.cutWeight 0) i k = pk1_14_12_12_0_seedTab i k := running_eq_table_fast 25 (pk1_14_12_12_0.cutWeight 0) pk1_14_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_12_12_0_seedLimit_eq : pk1_14_12_12_0.seedLimit = 1798782840 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_12_12_0.cutWeight 0) pk1_14_12_12_0.history pk1_14_12_12_0_seedTab pk1_14_12_12_0_seedRun]; decide +kernel
private def pk1_14_12_12_0_pointTab (i : ℕ) : Mass := ML53.getD i (fun _ => 0)
private theorem pk1_14_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_12_12_0.cutWeight 2) i k = pk1_14_12_12_0_pointTab i k := running_eq_table_fast 25 (pk1_14_12_12_0.cutWeight 2) pk1_14_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_12_12_0_pointLimit_eq : pk1_14_12_12_0.pointLimit = 1452081137904 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_12_12_0.cutWeight 2) (fun _ => pk1_14_12_12_0.initialMass) pk1_14_12_12_0_pointTab pk1_14_12_12_0_pointRun]; decide +kernel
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
def pk2_13_13_13_0 : Profile := ⟨HS188, ML412, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk2_13_13_13_0_seedTab (i : ℕ) : Mass := ML413.getD i (fun _ => 0)
private theorem pk2_13_13_13_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_13_0.cutWeight 0) i k = pk2_13_13_13_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_13_0.cutWeight 0) pk2_13_13_13_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_13_0_seedLimit_eq : pk2_13_13_13_0.seedLimit = 5278411552 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_13_0.cutWeight 0) pk2_13_13_13_0.history pk2_13_13_13_0_seedTab pk2_13_13_13_0_seedRun]; decide +kernel
private def pk2_13_13_13_0_pointTab (i : ℕ) : Mass := ML414.getD i (fun _ => 0)
private theorem pk2_13_13_13_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_13_0.cutWeight 2) i k = pk2_13_13_13_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_13_0.cutWeight 2) pk2_13_13_13_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_13_0_pointLimit_eq : pk2_13_13_13_0.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_13_0.cutWeight 2) (fun _ => pk2_13_13_13_0.initialMass) pk2_13_13_13_0_pointTab pk2_13_13_13_0_pointRun]; decide +kernel
theorem pk2_13_13_13_0_valid : pk2_13_13_13_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_13_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_13_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_13_0
section Prof_pk2_5_5_1_0
def pk2_5_5_1_0 : Profile := ⟨HS372, ML684, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk2_5_5_1_0_seedTab (i : ℕ) : Mass := ML10.getD i (fun _ => 0)
private theorem pk2_5_5_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_5_1_0.cutWeight 0) i k = pk2_5_5_1_0_seedTab i k := running_eq_table_fast 25 (pk2_5_5_1_0.cutWeight 0) pk2_5_5_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_5_5_1_0_seedLimit_eq : pk2_5_5_1_0.seedLimit = 6299596322 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_5_5_1_0.cutWeight 0) pk2_5_5_1_0.history pk2_5_5_1_0_seedTab pk2_5_5_1_0_seedRun]; decide +kernel
private def pk2_5_5_1_0_pointTab (i : ℕ) : Mass := ML11.getD i (fun _ => 0)
private theorem pk2_5_5_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_5_1_0.cutWeight 2) i k = pk2_5_5_1_0_pointTab i k := running_eq_table_fast 25 (pk2_5_5_1_0.cutWeight 2) pk2_5_5_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_5_5_1_0_pointLimit_eq : pk2_5_5_1_0.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_5_5_1_0.cutWeight 2) (fun _ => pk2_5_5_1_0.initialMass) pk2_5_5_1_0_pointTab pk2_5_5_1_0_pointRun]; decide +kernel
theorem pk2_5_5_1_0_valid : pk2_5_5_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_5_5_1_0 W2 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_5_5_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_5_5_1_0
section Prof_pk2_5_5_5_0
def pk2_5_5_5_0 : Profile := ⟨HS189, ML415, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk2_5_5_5_0_seedTab (i : ℕ) : Mass := ML416.getD i (fun _ => 0)
private theorem pk2_5_5_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_5_5_0.cutWeight 0) i k = pk2_5_5_5_0_seedTab i k := running_eq_table_fast 25 (pk2_5_5_5_0.cutWeight 0) pk2_5_5_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_5_5_5_0_seedLimit_eq : pk2_5_5_5_0.seedLimit = 5401566888 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_5_5_5_0.cutWeight 0) pk2_5_5_5_0.history pk2_5_5_5_0_seedTab pk2_5_5_5_0_seedRun]; decide +kernel
private def pk2_5_5_5_0_pointTab (i : ℕ) : Mass := ML417.getD i (fun _ => 0)
private theorem pk2_5_5_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_5_5_0.cutWeight 2) i k = pk2_5_5_5_0_pointTab i k := running_eq_table_fast 25 (pk2_5_5_5_0.cutWeight 2) pk2_5_5_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_5_5_5_0_pointLimit_eq : pk2_5_5_5_0.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_5_5_5_0.cutWeight 2) (fun _ => pk2_5_5_5_0.initialMass) pk2_5_5_5_0_pointTab pk2_5_5_5_0_pointRun]; decide +kernel
theorem pk2_5_5_5_0_valid : pk2_5_5_5_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_5_5_5_0 W60 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_5_5_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_5_5_5_0
section Prof_pk1_14_14_14_0
def pk1_14_14_14_0 : Profile := ⟨HS373, ML685, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk1_14_14_14_0_seedTab (i : ℕ) : Mass := ML26.getD i (fun _ => 0)
private theorem pk1_14_14_14_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_14_0.cutWeight 0) i k = pk1_14_14_14_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_14_0.cutWeight 0) pk1_14_14_14_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_14_0_seedLimit_eq : pk1_14_14_14_0.seedLimit = 1483495976 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_14_0.cutWeight 0) pk1_14_14_14_0.history pk1_14_14_14_0_seedTab pk1_14_14_14_0_seedRun]; decide +kernel
private def pk1_14_14_14_0_pointTab (i : ℕ) : Mass := ML27.getD i (fun _ => 0)
private theorem pk1_14_14_14_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_14_0.cutWeight 2) i k = pk1_14_14_14_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_14_0.cutWeight 2) pk1_14_14_14_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_14_0_pointLimit_eq : pk1_14_14_14_0.pointLimit = 1295779703472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_14_0.cutWeight 2) (fun _ => pk1_14_14_14_0.initialMass) pk1_14_14_14_0_pointTab pk1_14_14_14_0_pointRun]; decide +kernel
theorem pk1_14_14_14_0_valid : pk1_14_14_14_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_14_14_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_14_14_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_14_14_0
section Prof_p_8_0_0_0_0
def p_8_0_0_0_0 : Profile := ⟨HS6, ML14, [], [], ![0, 0, 0, 0], 0, 0, 311, 8616⟩
private def p_8_0_0_0_0_seedTab (i : ℕ) : Mass := ML15.getD i (fun _ => 0)
private theorem p_8_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_8_0_0_0_0.cutWeight 0) i k = p_8_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_8_0_0_0_0.cutWeight 0) p_8_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_8_0_0_0_0_seedLimit_eq : p_8_0_0_0_0.seedLimit = 2356136691 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_8_0_0_0_0.cutWeight 0) p_8_0_0_0_0.history p_8_0_0_0_0_seedTab p_8_0_0_0_0_seedRun]; decide +kernel
private def p_8_0_0_0_0_pointTab (i : ℕ) : Mass := ML16.getD i (fun _ => 0)
private theorem p_8_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_8_0_0_0_0.cutWeight 2) i k = p_8_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_8_0_0_0_0.cutWeight 2) p_8_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_8_0_0_0_0_pointLimit_eq : p_8_0_0_0_0.pointLimit = 1520395450344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_8_0_0_0_0.cutWeight 2) (fun _ => p_8_0_0_0_0.initialMass) p_8_0_0_0_0_pointTab p_8_0_0_0_0_pointRun]; decide +kernel
theorem p_8_0_0_0_0_valid : p_8_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_8_0_0_0_0 W3 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_8_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_8_0_0_0_0
section Prof_p_4_4_4_0_0
def p_4_4_4_0_0 : Profile := ⟨HS7, ML17, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def p_4_4_4_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem p_4_4_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_4_4_4_0_0.cutWeight 0) i k = p_4_4_4_0_0_seedTab i k := running_eq_table_fast 25 (p_4_4_4_0_0.cutWeight 0) p_4_4_4_0_0_seedTab (by decide) (by decide +kernel)
theorem p_4_4_4_0_0_seedLimit_eq : p_4_4_4_0_0.seedLimit = 2374419338 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_4_4_4_0_0.cutWeight 0) p_4_4_4_0_0.history p_4_4_4_0_0_seedTab p_4_4_4_0_0_seedRun]; decide +kernel
private def p_4_4_4_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem p_4_4_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_4_4_4_0_0.cutWeight 2) i k = p_4_4_4_0_0_pointTab i k := running_eq_table_fast 25 (p_4_4_4_0_0.cutWeight 2) p_4_4_4_0_0_pointTab (by decide) (by decide +kernel)
theorem p_4_4_4_0_0_pointLimit_eq : p_4_4_4_0_0.pointLimit = 1520395450344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_4_4_4_0_0.cutWeight 2) (fun _ => p_4_4_4_0_0.initialMass) p_4_4_4_0_0_pointTab p_4_4_4_0_0_pointRun]; decide +kernel
theorem p_4_4_4_0_0_valid : p_4_4_4_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_4_4_4_0_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_4_4_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_4_4_4_0_0
section Prof_p_1_1_0_0_0
def p_1_1_0_0_0 : Profile := ⟨HS8, ML18, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def p_1_1_0_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem p_1_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_1_0_0_0.cutWeight 0) i k = p_1_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_1_1_0_0_0.cutWeight 0) p_1_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_1_1_0_0_0_seedLimit_eq : p_1_1_0_0_0.seedLimit = 2440707460 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_1_1_0_0_0.cutWeight 0) p_1_1_0_0_0.history p_1_1_0_0_0_seedTab p_1_1_0_0_0_seedRun]; decide +kernel
private def p_1_1_0_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem p_1_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_1_0_0_0.cutWeight 2) i k = p_1_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_1_1_0_0_0.cutWeight 2) p_1_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_1_1_0_0_0_pointLimit_eq : p_1_1_0_0_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_1_1_0_0_0.cutWeight 2) (fun _ => p_1_1_0_0_0.initialMass) p_1_1_0_0_0_pointTab p_1_1_0_0_0_pointRun]; decide +kernel
theorem p_1_1_0_0_0_valid : p_1_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_1_1_0_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_1_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_1_1_0_0_0
section Prof_p_2_2_0_0_0
def p_2_2_0_0_0 : Profile := ⟨HS9, ML19, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def p_2_2_0_0_0_seedTab (i : ℕ) : Mass := ML20.getD i (fun _ => 0)
private theorem p_2_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_2_2_0_0_0.cutWeight 0) i k = p_2_2_0_0_0_seedTab i k := running_eq_table_fast 25 (p_2_2_0_0_0.cutWeight 0) p_2_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_2_2_0_0_0_seedLimit_eq : p_2_2_0_0_0.seedLimit = 1919862794 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_2_2_0_0_0.cutWeight 0) p_2_2_0_0_0.history p_2_2_0_0_0_seedTab p_2_2_0_0_0_seedRun]; decide +kernel
private def p_2_2_0_0_0_pointTab (i : ℕ) : Mass := ML21.getD i (fun _ => 0)
private theorem p_2_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_2_2_0_0_0.cutWeight 2) i k = p_2_2_0_0_0_pointTab i k := running_eq_table_fast 25 (p_2_2_0_0_0.cutWeight 2) p_2_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_2_2_0_0_0_pointLimit_eq : p_2_2_0_0_0.pointLimit = 1520395450344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_2_2_0_0_0.cutWeight 2) (fun _ => p_2_2_0_0_0.initialMass) p_2_2_0_0_0_pointTab p_2_2_0_0_0_pointRun]; decide +kernel
theorem p_2_2_0_0_0_valid : p_2_2_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_2_2_0_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_2_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_2_2_0_0_0
section Prof_p_8_8_0_0_0
def p_8_8_0_0_0 : Profile := ⟨HS191, ML421, [], [], ![0, 0, 0, 0], 0, 0, 322, 8616⟩
private def p_8_8_0_0_0_seedTab (i : ℕ) : Mass := ML203.getD i (fun _ => 0)
private theorem p_8_8_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_8_8_0_0_0.cutWeight 0) i k = p_8_8_0_0_0_seedTab i k := running_eq_table_fast 25 (p_8_8_0_0_0.cutWeight 0) p_8_8_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_8_8_0_0_0_seedLimit_eq : p_8_8_0_0_0.seedLimit = (49212987043 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_8_8_0_0_0.cutWeight 0) p_8_8_0_0_0.history p_8_8_0_0_0_seedTab p_8_8_0_0_0_seedRun]; decide +kernel
private def p_8_8_0_0_0_pointTab (i : ℕ) : Mass := ML204.getD i (fun _ => 0)
private theorem p_8_8_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_8_8_0_0_0.cutWeight 2) i k = p_8_8_0_0_0_pointTab i k := running_eq_table_fast 25 (p_8_8_0_0_0.cutWeight 2) p_8_8_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_8_8_0_0_0_pointLimit_eq : p_8_8_0_0_0.pointLimit = 1520395450344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_8_8_0_0_0.cutWeight 2) (fun _ => p_8_8_0_0_0.initialMass) p_8_8_0_0_0_pointTab p_8_8_0_0_0_pointRun]; decide +kernel
theorem p_8_8_0_0_0_valid : p_8_8_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_8_8_0_0_0 W61 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_8_8_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_8_8_0_0_0
section Prof_pk2_8_8_0_0
def pk2_8_8_0_0 : Profile := ⟨HS192, ML422, [], [], ![0, 0, 0, 0], 0, 0, 322, 8616⟩
private def pk2_8_8_0_0_seedTab (i : ℕ) : Mass := ML407.getD i (fun _ => 0)
private theorem pk2_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_8_8_0_0.cutWeight 0) i k = pk2_8_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_8_8_0_0.cutWeight 0) pk2_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_8_8_0_0_seedLimit_eq : pk2_8_8_0_0.seedLimit = (3725937566569 / 441 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_8_8_0_0.cutWeight 0) pk2_8_8_0_0.history pk2_8_8_0_0_seedTab pk2_8_8_0_0_seedRun]; decide +kernel
private def pk2_8_8_0_0_pointTab (i : ℕ) : Mass := ML408.getD i (fun _ => 0)
private theorem pk2_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_8_8_0_0.cutWeight 2) i k = pk2_8_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_8_8_0_0.cutWeight 2) pk2_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_8_8_0_0_pointLimit_eq : pk2_8_8_0_0.pointLimit = 1520395450344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_8_8_0_0.cutWeight 2) (fun _ => pk2_8_8_0_0.initialMass) pk2_8_8_0_0_pointTab pk2_8_8_0_0_pointRun]; decide +kernel
theorem pk2_8_8_0_0_valid : pk2_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_8_8_0_0 W62 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_8_8_0_0
section Prof_p_4_4_0_0_0
def p_4_4_0_0_0 : Profile := ⟨HS193, ML423, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def p_4_4_0_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem p_4_4_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_4_4_0_0_0.cutWeight 0) i k = p_4_4_0_0_0_seedTab i k := running_eq_table_fast 25 (p_4_4_0_0_0.cutWeight 0) p_4_4_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_4_4_0_0_0_seedLimit_eq : p_4_4_0_0_0.seedLimit = 2408199032 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_4_4_0_0_0.cutWeight 0) p_4_4_0_0_0.history p_4_4_0_0_0_seedTab p_4_4_0_0_0_seedRun]; decide +kernel
private def p_4_4_0_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem p_4_4_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_4_4_0_0_0.cutWeight 2) i k = p_4_4_0_0_0_pointTab i k := running_eq_table_fast 25 (p_4_4_0_0_0.cutWeight 2) p_4_4_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_4_4_0_0_0_pointLimit_eq : p_4_4_0_0_0.pointLimit = 1520395450344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_4_4_0_0_0.cutWeight 2) (fun _ => p_4_4_0_0_0.initialMass) p_4_4_0_0_0_pointTab p_4_4_0_0_0_pointRun]; decide +kernel
theorem p_4_4_0_0_0_valid : p_4_4_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_4_4_0_0_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_4_4_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_4_4_0_0_0
section Prof_p_2_2_2_0_0
def p_2_2_2_0_0 : Profile := ⟨HS194, ML424, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def p_2_2_2_0_0_seedTab (i : ℕ) : Mass := ML425.getD i (fun _ => 0)
private theorem p_2_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_2_2_2_0_0.cutWeight 0) i k = p_2_2_2_0_0_seedTab i k := running_eq_table_fast 25 (p_2_2_2_0_0.cutWeight 0) p_2_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_2_2_2_0_0_seedLimit_eq : p_2_2_2_0_0.seedLimit = 1795595436 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_2_2_2_0_0.cutWeight 0) p_2_2_2_0_0.history p_2_2_2_0_0_seedTab p_2_2_2_0_0_seedRun]; decide +kernel
private def p_2_2_2_0_0_pointTab (i : ℕ) : Mass := ML426.getD i (fun _ => 0)
private theorem p_2_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_2_2_2_0_0.cutWeight 2) i k = p_2_2_2_0_0_pointTab i k := running_eq_table_fast 25 (p_2_2_2_0_0.cutWeight 2) p_2_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_2_2_2_0_0_pointLimit_eq : p_2_2_2_0_0.pointLimit = 1520395450344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_2_2_2_0_0.cutWeight 2) (fun _ => p_2_2_2_0_0.initialMass) p_2_2_2_0_0_pointTab p_2_2_2_0_0_pointRun]; decide +kernel
theorem p_2_2_2_0_0_valid : p_2_2_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_2_2_2_0_0 W63 (by decide +kernel)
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

private def quote90 (z x y q t a b c d f n : Nat) (v w : List (Nat × Nat)) : Ticket :=
  ⟨z,x,y,q,t,a,b,c,d,f,n,v.map Prod.fst,v.map Prod.snd,w.map Prod.fst,w.map Prod.snd⟩
private def vx0:Vec:=![0,0,0,0]
private def vx1:Vec:=![5000000000000,1490000000000,0,0]
private def vx2:Vec:=![650488125176,98710238837,2660397319,707385268]
private def vx3:Vec:=![1294739629453,116673288390,19536075447,714398459]
private def vx4:Vec:=![2044025258484,144073288906,19536084092,714398587]
private def vx5:Vec:=![22142733992091,0,0,0]
private def vx6:Vec:=![1706379934429,131726208490,19536080265,714398328]
private def vx7:Vec:=![1706379934429,131726208490,19536080110,714398328]
private def vx8:Vec:=![405211970651,72710841571,2561760545,719101610]
private def vx9:Vec:=![1578100225174,122989405741,23811646811,580764674]
private def vx10:Vec:=![935473581459,110172410125,694643326,393372705]
private def vx11:Vec:=![1294739629452,116673524755,19536075545,714398350]
private def vx12:Vec:=![1294739629452,116673288390,19536075546,714398350]
private def vx13:Vec:=![1706379934427,131726359664,19536080110,714398421]
private def vx14:Vec:=![904854541683,116042192301,3219924375,646892395]
private def vx15:Vec:=![2044025245433,144073273968,19536084108,714398490]
private def vx16:Vec:=![2044025258484,144073328498,19536084092,714398587]
private def vx17:Vec:=![2079830228299,135226508722,23811651473,580765276]
private def vx18:Vec:=![1706379934429,131726208490,19536080285,714398328]
private def vx19:Vec:=![2981228529211,165167337995,21658692953,641556946]
private def vx20:Vec:=![1706379840978,131726217913,19536080458,714398446]
private def vx21:Vec:=![1294739629451,116673469542,19536076039,714398328]
private def vx22:Vec:=![1294739629452,116673356402,19536075348,714398328]
private def vx23:Vec:=![1706379934429,131726208490,19536080265,714399217]
private def vx24:Vec:=![22461283544191,0,0,0]
private def vx25:Vec:=![1294739629452,116673410065,19536075456,714398485]
private def vx26:Vec:=![2706974110945,147432674022,25872311401,531600894]
private def vx27:Vec:=![2044025245432,144073304069,19536084108,714398490]
private def vx28:Vec:=![2044025258485,144073299126,19536084092,714398328]
private def vx29:Vec:=![0,0,5870058136,0]
private def vx30:Vec:=![2094334839955,131217734240,15954821628,562667710]
private def vx31:Vec:=![2200798892261,130226917016,16169011174,534984794]
private def vx32:Vec:=![1696653596542,113546455565,16169005062,534984794]
private def vx33:Vec:=![2094334871260,131217734240,15954822350,562667710]
private def vx34:Vec:=![2094334871261,131217734240,15954822349,562667710]
private def vx35:Vec:=![2981228499305,165167125578,21658693156,641556946]
private def vx36:Vec:=![23136688578751,0,0,0]
private def vx37:Vec:=![2079830228299,135226589618,23811651826,580765432]
private def vx38:Vec:=![738601132802,59411246451,13243075954,259539130]
private def vx39:Vec:=![1578100225172,122989399247,23811646520,580764468]
private def vx40:Vec:=![1413776687452,118873306138,21332201082,651420038]
private def vx41:Vec:=![1578100225173,122989399245,23811646521,580764468]
private def vx42:Vec:=![22909134300221,0,0,0]
private def vx43:Vec:=![2079830228299,135226508722,23811651240,580764909]
private def vx44:Vec:=![2079830228299,135226508722,23811651240,580764910]
private def vx45:Vec:=![2079830228297,135226626009,23811651375,580765281]
private def vx46:Vec:=![1578100225172,122989444657,23811646512,580764800]
private def vx47:Vec:=![1294739629451,116673410065,19536075456,714398485]
private def vx48:Vec:=![2079830228298,135226626009,23811651375,580765281]
private def vx49:Vec:=![1706379934428,131726359664,19536080110,714398421]
private def vx50:Vec:=![1578100225173,122989444657,23811646512,580764800]
private def vx51:Vec:=![767009209252,58285707578,12759173074,270022592]
private def vx52:Vec:=![738601221803,59411246451,13243075859,259539130]
private def vx53:Vec:=![1812563249999,132296477532,24508521650,671536524]
private def vx54:Vec:=![2044025258485,144073299125,19536084092,714398328]
private def vx55:Vec:=![2079830228299,135226508722,23811651472,580765276]
private def vx56:Vec:=![2079830228297,135226508722,23811651473,580765276]
private def vx57:Vec:=![1706379934427,131726227071,19536080285,714398328]
private def vx58:Vec:=![836164218609,35806620218,5866155715,104051359]
private def vx59:Vec:=![2079830114385,135226512572,23811651342,580764497]
private def vx60:Vec:=![1578100225173,122989368746,23811646412,580764378]
private def vx61:Vec:=![2094334906201,131217734240,15954821715,562667710]
private def rt0:Nat×Nat:=(170456489,1530393)
private def rt1:Nat×Nat:=(202924386,1261313)
private def rt2:Nat×Nat:=(250671290,991514)
private def rt3:Nat×Nat:=(146945252,1799051)
private def rt4:Nat×Nat:=(86442744,3161050)
private def rt5:Nat×Nat:=(129133709,2067441)
private def rt6:Nat×Nat:=(115173309,2335649)
private def rt7:Nat×Nat:=(105361200,2569748)
private def rt8:Nat×Nat:=(327800896,720331)
private def rt9:Nat×Nat:=(103936890,2603729)
private def rt10:Nat×Nat:=(84626878,3235155)
private def rt11:Nat×Nat:=(94698056,2871715)
private def rt12:Nat×Nat:=(114479148,2352211)
private def rt13:Nat×Nat:=(71187020,3870561)
private def rt14:Nat×Nat:=(66983923,4122169)
private def rt15:Nat×Nat:=(81309175,3370551)
private def rt16:Nat×Nat:=(52610033,5281656)
private def rt17:Nat×Nat:=(50134267,5549324)
private def rt18:Nat×Nat:=(90348501,3022458)
private def rt19:Nat×Nat:=(132073982,2023136)
private def rt20:Nat×Nat:=(90837000,3005528)
private def rt21:Nat×Nat:=(113434046,2377145)
private def rt22:Nat×Nat:=(101301026,2680186)
private def rt23:Nat×Nat:=(66755472,4136398)
private def rt24:Nat×Nat:=(105315254,2570844)
private def rt25:Nat×Nat:=(70369262,3915229)
private def rt26:Nat×Nat:=(69301710,3977812)
private def rt27:Nat×Nat:=(79310016,3459417)
private def rt28:Nat×Nat:=(72174219,3816638)
private def rt29:Nat×Nat:=(91309471,2989154)
private def rt30:Nat×Nat:=(95834784,2838743)
private def rt31:Nat×Nat:=(49697842,5601166)
private def rt32:Nat×Nat:=(75620807,3634526)
private def rt33:Nat×Nat:=(124638034,2153812)
private def rt34:Nat×Nat:=(73344316,3752724)
private def rt35:Nat×Nat:=(79877205,3432495)
private def rt36:Nat×Nat:=(75674108,3631996)
private def rt37:Nat×Nat:=(143752787,1847156)
private def rt38:Nat×Nat:=(145001048,1828347)
private def rt39:Nat×Nat:=(91821845,2971396)
private def rt40:Nat×Nat:=(133356951,2003804)
private def rt41:Nat×Nat:=(114237810,2357968)
private def rt42:Nat×Nat:=(120593035,2231525)
private def rt43:Nat×Nat:=(94204032,2888837)
private def rt44:Nat×Nat:=(50105167,5552780)
private def rt45:Nat×Nat:=(76034605,3614885)
private def rt46:Nat×Nat:=(92414726,2950849)
private def rt47:Nat×Nat:=(129391965,2063549)
private def rt48:Nat×Nat:=(91652552,2977264)
private def rt49:Nat×Nat:=(86722981,3149613)
private def rt50:Nat×Nat:=(77798909,3531142)
private def rt51:Nat×Nat:=(144791334,1831507)
private def rt52:Nat×Nat:=(120100814,2240982)
private def rt53:Nat×Nat:=(162671243,1619353)
private def rt54:Nat×Nat:=(86967603,3139630)
private def rt55:Nat×Nat:=(150889197,1753984)
private def rt56:Nat×Nat:=(115188429,2335359)
private def rt57:Nat×Nat:=(143556490,1850114)
private def rt58:Nat×Nat:=(108498910,2494888)
private def rt59:Nat×Nat:=(94187686,2889403)
private def rt60:Nat×Nat:=(143331600,1853503)
private def rt61:Nat×Nat:=(143481641,1851242)
private def rt62:Nat×Nat:=(120593006,2231525)
private def rt63:Nat×Nat:=(94390203,2882385)
private def rt64:Nat×Nat:=(130629444,2044903)
private def rt65:Nat×Nat:=(70703865,3896952)
private def rt66:Nat×Nat:=(99072233,2744836)
private def rt67:Nat×Nat:=(143589300,1849620)
private def rt68:Nat×Nat:=(73645886,3736252)
private def rt69:Nat×Nat:=(145722995,1817468)
private def rt70:Nat×Nat:=(143023999,1858138)
private def rt71:Nat×Nat:=(146029534,1812849)
private def rt72:Nat×Nat:=(88734308,3078401)
private def rt73:Nat×Nat:=(78706189,3488078)
private def rt74:Nat×Nat:=(82832645,3308378)
private def rt75:Nat×Nat:=(86204472,3170774)
private def rt76:Nat×Nat:=(153464873,1724553)
private def rt77:Nat×Nat:=(197334081,1307643)
private def rt78:Nat×Nat:=(105176274,2574160)
private def rt79:Nat×Nat:=(120593060,2231524)
private def rt80:Nat×Nat:=(76993370,3569377)
private def rt81:Nat×Nat:=(131771359,2027696)
private def rt82:Nat×Nat:=(92383772,2951922)
private def rt83:Nat×Nat:=(96490363,2819727)
private def rt84:Nat×Nat:=(101466493,2675387)
private def rt85:Nat×Nat:=(79765678,3437789)
private def rt86:Nat×Nat:=(86253712,3168764)
private def rt87:Nat×Nat:=(86433020,3161447)
private def rt88:Nat×Nat:=(99557120,2730771)
private def rt89:Nat×Nat:=(86202511,3170854)
private def rt90:Nat×Nat:=(129574098,2060805)
private def rt91:Nat×Nat:=(146985449,1798592)
private def rt92:Nat×Nat:=(143461670,1851543)
private def rt93:Nat×Nat:=(121016055,2223398)
private def rt94:Nat×Nat:=(178925601,1460205)
private def rt95:Nat×Nat:=(145551925,1820046)
private def rt96:Nat×Nat:=(138307928,1929201)
private def rt97:Nat×Nat:=(99365923,2736317)
private def rt98:Nat×Nat:=(159145382,1659643)
private def rt99:Nat×Nat:=(178063838,1467347)
private def rt100:Nat×Nat:=(139838535,1906137)
private def rt101:Nat×Nat:=(60967165,4541261)
private def rt102:Nat×Nat:=(197334033,1307644)
private def rt103:Nat×Nat:=(189003151,1376686)
private def rt104:Nat×Nat:=(142831105,1861044)
private def rt105:Nat×Nat:=(136295091,1959531)
private def rt106:Nat×Nat:=(63935249,4325310)
private def rt107:Nat×Nat:=(64830953,4262213)
private def rt108:Nat×Nat:=(170084695,1534641)
private def rt109:Nat×Nat:=(197334121,1307643)
private def rt110:Nat×Nat:=(54508736,5095690)
private def rt111:Nat×Nat:=(91752854,2973787)
private def rt112:Nat×Nat:=(80191833,3417561)
private def rt113:Nat×Nat:=(90752092,3008471)
private def rt114:Nat×Nat:=(79574257,3446875)
private def rt115:Nat×Nat:=(96490384,2819726)
private def rt116:Nat×Nat:=(89949199,3036297)
private def rt117:Nat×Nat:=(107007885,2530461)
private def rt118:Nat×Nat:=(92647763,2942772)
private def rt119:Nat×Nat:=(70215956,3923603)
private def rt120:Nat×Nat:=(94259699,2886907)
private def rt121:Nat×Nat:=(70970726,3882376)
private def rt122:Nat×Nat:=(130527287,2046442)
private def rt123:Nat×Nat:=(146985420,1798592)
private def rt124:Nat×Nat:=(92746993,2939333)
private def rt125:Nat×Nat:=(65768133,4197891)
private def rt126:Nat×Nat:=(93295698,2920317)
private def rt127:Nat×Nat:=(88627355,3082108)
private def rt128:Nat×Nat:=(91824627,2971300)
private def rt129:Nat×Nat:=(87800835,3110753)
private def rt130:Nat×Nat:=(91872899,2969627)
private def rt131:Nat×Nat:=(92958109,2932017)
private def rt132:Nat×Nat:=(79052565,3471637)
private def rt133:Nat×Nat:=(146834752,1800716)
private def rt134:Nat×Nat:=(144683778,1833128)
private def rt135:Nat×Nat:=(122764142,2189813)
private def rt136:Nat×Nat:=(101309885,2679929)
private def rt137:Nat×Nat:=(145734218,1817299)
private def rt138:Nat×Nat:=(105776182,2559847)
private def rt139:Nat×Nat:=(83047550,3299608)
private def rt140:Nat×Nat:=(71870486,3833229)
private def rt141:Nat×Nat:=(240521668,1048865)
private def rt142:Nat×Nat:=(136775965,1952285)
private def rt143:Nat×Nat:=(63803673,4334579)
private def rt144:Nat×Nat:=(81810614,3350087)
private def rt145:Nat×Nat:=(92008701,2964921)
private def rt146:Nat×Nat:=(77777790,3532144)
private def rt147:Nat×Nat:=(57940582,4784677)
private def rt148:Nat×Nat:=(87409312,3124322)
private def rt149:Nat×Nat:=(69859223,3943089)
private def rt150:Nat×Nat:=(74079527,3712565)
private def rt151:Nat×Nat:=(102859197,2634989)
private def rt152:Nat×Nat:=(88107081,3100139)
private def rt153:Nat×Nat:=(94076827,2893245)
private def rt154:Nat×Nat:=(85683555,3192032)
private def rt155:Nat×Nat:=(64988846,4251091)
private def rt156:Nat×Nat:=(128902404,2071885)
private def rt157:Nat×Nat:=(135308137,1974403)
private def rt158:Nat×Nat:=(99960914,2719058)
private def rt159:Nat×Nat:=(138493452,1926405)
private def rt160:Nat×Nat:=(117384674,2293164)
private def rt161:Nat×Nat:=(138235699,1930289)
private def rt162:Nat×Nat:=(109598986,2468642)
private def rt163:Nat×Nat:=(142583185,1864780)
private def rt164:Nat×Nat:=(143292059,1854098)
private def rt165:Nat×Nat:=(120366180,2235883)
private def rt166:Nat×Nat:=(134121957,1992276)
private def rt167:Nat×Nat:=(138415562,1927579)
private def rt168:Nat×Nat:=(117228844,2296158)
private def rt169:Nat×Nat:=(143224833,1855111)
private def rt170:Nat×Nat:=(145970915,1813733)
private def rt171:Nat×Nat:=(144960945,1828951)
private def rt172:Nat×Nat:=(143394127,1852560)
private def rt173:Nat×Nat:=(105299610,2571217)
private def rt174:Nat×Nat:=(144618621,1834109)
private def rt175:Nat×Nat:=(130654359,2044527)
private def rt176:Nat×Nat:=(134393891,1988179)
private def rt177:Nat×Nat:=(133859052,1996238)
private def rt178:Nat×Nat:=(140449490,1896931)
private def rt179:Nat×Nat:=(196912154,1311140)
private def rt180:Nat×Nat:=(142087920,1872243)
private def rt181:Nat×Nat:=(142953232,1859204)
private def rt182:Nat×Nat:=(245057255,1023236)
private def rt183:Nat×Nat:=(79282660,3460715)
private def rt184:Nat×Nat:=(72496396,3799040)
private def rt185:Nat×Nat:=(100247854,2710735)
private def rt186:Nat×Nat:=(73774608,3729220)
private def rt187:Nat×Nat:=(92001008,2965187)
private def rt188:Nat×Nat:=(240521619,1048866)
private def rt189:Nat×Nat:=(56224555,4936159)
private def rt190:Nat×Nat:=(64640106,4275657)
private def rt191:Nat×Nat:=(62295200,4440843)
private def rt192:Nat×Nat:=(92068130,2962861)
private def rt193:Nat×Nat:=(71303730,3864186)
private def rt194:Nat×Nat:=(72130133,3819046)
private def rt195:Nat×Nat:=(100247839,2710736)
private def rt196:Nat×Nat:=(74214810,3705175)
private def rt197:Nat×Nat:=(85027329,3218813)
private def rt198:Nat×Nat:=(141832325,1876094)
private def rt199:Nat×Nat:=(65082986,4244459)
private def rt200:Nat×Nat:=(73011820,3770886)
private def rt201:Nat×Nat:=(177993698,1467928)
private def rt202:Nat×Nat:=(81417751,3366120)
private def rt203:Nat×Nat:=(81650064,3356639)
private def rt204:Nat×Nat:=(83247052,3291466)
private def rt205:Nat×Nat:=(98653716,2756976)
private def rt206:Nat×Nat:=(81351416,3368827)
private def rt207:Nat×Nat:=(61249507,4518925)
private def rt208:Nat×Nat:=(68279895,4041453)
private def rt209:Nat×Nat:=(66320951,4163461)
private def rt210:Nat×Nat:=(74048550,3714257)
private def rt211:Nat×Nat:=(74537096,3687571)
private def rt212:Nat×Nat:=(100247866,2710735)
private def rt213:Nat×Nat:=(76278652,3603301)
private def rt214:Nat×Nat:=(85311469,3207217)
private def rt215:Nat×Nat:=(73940560,3720156)
private def rt216:Nat×Nat:=(79295297,3460116)
private def rt217:Nat×Nat:=(52397154,5304672)
private def rt218:Nat×Nat:=(59981979,4619198)
private def rt219:Nat×Nat:=(70490985,3908580)
private def rt220:Nat×Nat:=(92787235,2937939)
private def rt221:Nat×Nat:=(90364877,3021891)
private def rt222:Nat×Nat:=(88048278,3102177)
private def rt223:Nat×Nat:=(93193291,2923866)
private def rt224:Nat×Nat:=(99161704,2742241)
private def rt225:Nat×Nat:=(85607594,3195132)
private def rt226:Nat×Nat:=(98954016,2748265)
private def rt227:Nat×Nat:=(95842052,2838532)
private def rt228:Nat×Nat:=(93635813,2908530)
private def rt229:Nat×Nat:=(93915375,2898841)
private def rt230:Nat×Nat:=(92712781,2940519)
private def rt231:Nat×Nat:=(93580979,2910430)
private def rt232:Nat×Nat:=(99073252,2744806)
private def rt233:Nat×Nat:=(95885249,2837279)
private def rt234:Nat×Nat:=(108305539,2499501)
private def rt235:Nat×Nat:=(94073536,2893359)
private def rt236:Nat×Nat:=(94073953,2893345)
private def rt237:Nat×Nat:=(101379061,2677923)
private def rt238:Nat×Nat:=(96491069,2819706)
private def rt239:Nat×Nat:=(87665853,3115431)
private def rt240:Nat×Nat:=(80009040,3426238)
private def rt241:Nat×Nat:=(129282974,2065192)
private def rt242:Nat×Nat:=(135122309,1977203)
private def rt243:Nat×Nat:=(137592614,1939979)
private def rt244:Nat×Nat:=(147101209,1797269)
private def rt245:Nat×Nat:=(60315086,4592846)
private def rt246:Nat×Nat:=(164901219,1593872)
private def rt247:Nat×Nat:=(100247837,2710736)
private def rt248:Nat×Nat:=(70274059,3920430)
private def rt249:Nat×Nat:=(147800298,1789281)
private def rt250:Nat×Nat:=(147800369,1789280)
private def rt251:Nat×Nat:=(88329557,3092429)
private def rt252:Nat×Nat:=(108564552,2493322)
private def rt253:Nat×Nat:=(82409475,3325647)
private def rt254:Nat×Nat:=(46903210,5944064)
private def rt255:Nat×Nat:=(76914930,3573100)
private def rt256:Nat×Nat:=(129948144,2055169)
private def rt257:Nat×Nat:=(128947382,2071021)
private def rt258:Nat×Nat:=(128144489,2086446)
private def rt259:Nat×Nat:=(124065515,2164811)
private def rt260:Nat×Nat:=(77543771,3543252)
private def rt261:Nat×Nat:=(41046386,6810686)
private def rt262:Nat×Nat:=(67310530,4101827)
private def rt263:Nat×Nat:=(117056486,2299469)
private def rt264:Nat×Nat:=(135150317,1976781)
private def rt265:Nat×Nat:=(94127381,2891493)
private def rt266:Nat×Nat:=(68017499,4057796)
private def rt267:Nat×Nat:=(84777026,3229028)
private def rt268:Nat×Nat:=(157742151,1675677)
private def rt269:Nat×Nat:=(156271080,1692487)
private def rt270:Nat×Nat:=(157404562,1679535)
private def rt271:Nat×Nat:=(178684263,1462205)
private def rt272:Nat×Nat:=(145081581,1827133)
private def rt273:Nat×Nat:=(108294469,2499766)
private def rt274:Nat×Nat:=(96885000,2808280)
private def rt275:Nat×Nat:=(169966649,1535990)
private def rt276:Nat×Nat:=(149957806,1764627)
private def rt277:Nat×Nat:=(187837330,1386348)
private def rt278:Nat×Nat:=(197803404,1303754)
private def rt279:Nat×Nat:=(159705574,1653241)
private def rt280:Nat×Nat:=(68293373,4040614)
private def rt281:Nat×Nat:=(85658493,3193055)
private def rt282:Nat×Nat:=(87262262,3129418)
private def rt283:Nat×Nat:=(97170829,2799989)
private def rt284:Nat×Nat:=(81724463,3353603)
private def rt285:Nat×Nat:=(88499318,3086546)
private def rt286:Nat×Nat:=(88388459,3090388)
private def rt287:Nat×Nat:=(85534646,3198109)
private def rt288:Nat×Nat:=(88258770,3094882)
private def rt289:Nat×Nat:=(118679244,2268293)
private def rt290:Nat×Nat:=(125730622,2132821)
private def rt291:Nat×Nat:=(161159753,1636625)
private def rt292:Nat×Nat:=(149683767,1767759)
private def rt293:Nat×Nat:=(109551984,2469764)
private def rt294:Nat×Nat:=(69610023,3958610)
private def rt295:Nat×Nat:=(72555376,3795818)
private def rt296:Nat×Nat:=(124337544,2159585)
private def rt297:Nat×Nat:=(117670776,2287668)
private def rt298:Nat×Nat:=(134685674,1983782)
private def rt299:Nat×Nat:=(129745966,2058215)
private def rt300:Nat×Nat:=(135885246,1965707)
private def rt301:Nat×Nat:=(135237453,1975468)
private def rt302:Nat×Nat:=(139070561,1917709)
private def rt303:Nat×Nat:=(119657049,2249507)
private def rt304:Nat×Nat:=(134970809,1979486)
private def rt305:Nat×Nat:=(138996290,1918828)
private def rt306:Nat×Nat:=(112593824,2397191)
private def rt307:Nat×Nat:=(143694942,1848028)
private def rt308:Nat×Nat:=(144052650,1842638)
private def rt309:Nat×Nat:=(122869534,2187789)
private def rt310:Nat×Nat:=(142931482,1859532)
private def rt311:Nat×Nat:=(143530341,1850508)
private def rt312:Nat×Nat:=(121150444,2220816)
private def rt313:Nat×Nat:=(144804696,1831306)
private def rt314:Nat×Nat:=(144811871,1831197)
private def rt315:Nat×Nat:=(125460007,2138020)
private def rt316:Nat×Nat:=(144145121,1841244)
private def rt317:Nat×Nat:=(112418916,2401364)
private def rt318:Nat×Nat:=(136230064,1960511)
private def rt319:Nat×Nat:=(136230135,1960510)
private def rt320:Nat×Nat:=(71771340,3838644)
private def rt321:Nat×Nat:=(94654907,2873211)
private def rt322:Nat×Nat:=(147564445,1791976)
private def rt323:Nat×Nat:=(134697339,1983606)
private def rt324:Nat×Nat:=(94169884,2890020)
private def rt325:Nat×Nat:=(183819675,1419645)
private def rt326:Nat×Nat:=(138662244,1923862)
private def rt327:Nat×Nat:=(104380347,2593149)
private def rt328:Nat×Nat:=(101091662,2686259)
private def rt329:Nat×Nat:=(163518685,1609670)
private def rt330:Nat×Nat:=(254005691,979790)
private def rt331:Nat×Nat:=(258668255,963397)
private def rt332:Nat×Nat:=(194497841,1331149)
private def rt333:Nat×Nat:=(155210426,1704607)
private def rt334:Nat×Nat:=(114448063,2352952)
private def rt335:Nat×Nat:=(141629508,1879150)
private def rt336:Nat×Nat:=(69940469,3938651)
private def rt337:Nat×Nat:=(160641081,1642552)
private def rt338:Nat×Nat:=(98169535,2771020)
private def rt339:Nat×Nat:=(117477950,2291372)
private def rt340:Nat×Nat:=(135646964,1969297)
private def rt341:Nat×Nat:=(101712264,2668258)
private def rt342:Nat×Nat:=(107381001,2521559)
private def rt343:Nat×Nat:=(149311051,1772018)
private def rt344:Nat×Nat:=(122400480,2196800)
private def rt345:Nat×Nat:=(146046954,1812587)
private def rt346:Nat×Nat:=(139458110,1911870)
private def rt347:Nat×Nat:=(84627887,3235114)
private def rt348:Nat×Nat:=(55601490,4991160)
private def rt349:Nat×Nat:=(165531666,1586668)
private def rt350:Nat×Nat:=(131725357,2028389)
private def rt351:Nat×Nat:=(141685221,1878311)
private def rt352:Nat×Nat:=(94650767,2873354)
private def rt353:Nat×Nat:=(76168217,3608543)
private def rt354:Nat×Nat:=(183965680,1418435)
private def rt355:Nat×Nat:=(183203506,1424751)
private def rt356:Nat×Nat:=(133339793,2004062)
private def rt357:Nat×Nat:=(156986267,1684314)
private def rt358:Nat×Nat:=(150397423,1759604)
private def rt359:Nat×Nat:=(90445027,3019113)
private def rt360:Nat×Nat:=(69315098,3976978)
private def rt361:Nat×Nat:=(118802407,2265927)
private def rt362:Nat×Nat:=(119250989,2257308)
private def rt363:Nat×Nat:=(176025723,1484238)
private def rt364:Nat×Nat:=(81142838,3377339)
private def rt365:Nat×Nat:=(99236670,2740066)
private def rt366:Nat×Nat:=(87542235,3119715)
private def rt367:Nat×Nat:=(51924385,5355785)
private def rt368:Nat×Nat:=(85148980,3213848)
private def rt369:Nat×Nat:=(121532919,2213468)
private def rt370:Nat×Nat:=(119110562,2260006)
private def rt371:Nat×Nat:=(127817917,2092720)
private def rt372:Nat×Nat:=(162102636,1625851)
private def rt373:Nat×Nat:=(121938976,2205667)
private def rt374:Nat×Nat:=(142983495,1858748)
private def rt375:Nat×Nat:=(163608157,1608647)
private def rt376:Nat×Nat:=(113614634,2372836)
private def rt377:Nat×Nat:=(145007593,1828248)
private def rt378:Nat×Nat:=(55343022,5013976)
private def rt379:Nat×Nat:=(133695581,1998701)
private def rt380:Nat×Nat:=(142077437,1872401)
private def rt381:Nat×Nat:=(139341378,1913629)
private def rt382:Nat×Nat:=(142077508,1872400)
private def rt383:Nat×Nat:=(156503456,1689831)
private def rt384:Nat×Nat:=(167462783,1564601)
private def rt385:Nat×Nat:=(134598454,1985096)
private def rt386:Nat×Nat:=(138424631,1927442)
private def rt387:Nat×Nat:=(139046737,1918068)
private def rt388:Nat×Nat:=(145470540,1821272)
private def rt389:Nat×Nat:=(142647101,1863817)
private def rt390:Nat×Nat:=(143589371,1849618)
private def rt391:Nat×Nat:=(148832640,1777484)
private def rt392:Nat×Nat:=(138324327,1928954)
private def rt393:Nat×Nat:=(80404011,3407490)
private def rt394:Nat×Nat:=(141536357,1880554)
private def rt395:Nat×Nat:=(137896872,1935395)
private def rt396:Nat×Nat:=(141536428,1880553)
private def rt397:Nat×Nat:=(144452507,1836613)
private def rt398:Nat×Nat:=(142284602,1869279)
private def rt399:Nat×Nat:=(145638732,1818738)
private def rt400:Nat×Nat:=(145273773,1824237)
private def rt401:Nat×Nat:=(144484006,1836138)
private def rt402:Nat×Nat:=(64632574,4276188)
private def rt403:Nat×Nat:=(142353341,1868243)
private def rt404:Nat×Nat:=(91009327,2999556)
private def rt405:Nat×Nat:=(146070165,1812237)
private def rt406:Nat×Nat:=(149831412,1766072)
private def rt407:Nat×Nat:=(92469642,2948946)
private def rt408:Nat×Nat:=(54022516,5143312)
private def rt409:Nat×Nat:=(88589631,3083416)
private def rt410:Nat×Nat:=(151569741,1746208)
private def rt411:Nat×Nat:=(87603938,3117577)
private def rt412:Nat×Nat:=(46448258,6003191)
private def rt413:Nat×Nat:=(76168871,3608512)
private def rt414:Nat×Nat:=(154552567,1712124)
private def rt415:Nat×Nat:=(199995652,1285585)
private def rt416:Nat×Nat:=(201179068,1275778)
private def rt417:Nat×Nat:=(218208617,1174948)
private def rt418:Nat×Nat:=(121917924,2206071)
private def rt419:Nat×Nat:=(164337136,1600318)
private def rt420:Nat×Nat:=(252243963,985984)
private def rt421:Nat×Nat:=(74761624,3675307)
private def rt422:Nat×Nat:=(141136486,1886579)
private def rt423:Nat×Nat:=(131316644,2034548)
private def rt424:Nat×Nat:=(187204187,1391595)
private def rt425:Nat×Nat:=(129397669,2063463)
private def rt426:Nat×Nat:=(113451731,2376723)
private def rt427:Nat×Nat:=(69331600,3975951)
private def rt428:Nat×Nat:=(167432572,1564947)
private def rt429:Nat×Nat:=(102319891,2650633)
private def rt430:Nat×Nat:=(152391372,1736819)
private def rt431:Nat×Nat:=(188584353,1380157)
private def rt432:Nat×Nat:=(93128046,2926127)
private def rt433:Nat×Nat:=(71416064,3858050)
private def rt434:Nat×Nat:=(92018351,2964586)
private def rt435:Nat×Nat:=(71546478,3850927)
private def rt436:Nat×Nat:=(79250811,3462227)
private def rt437:Nat×Nat:=(72476742,3800113)
private def rt438:Nat×Nat:=(115561720,2328187)
private def rt439:Nat×Nat:=(161920216,1627935)
private def rt440:Nat×Nat:=(79243706,3462564)
private def rt441:Nat×Nat:=(76489162,3593309)
private def rt442:Nat×Nat:=(176388944,1481227)
private def rt443:Nat×Nat:=(76509377,3592350)
private def rt444:Nat×Nat:=(99243394,2739871)
private def rt445:Nat×Nat:=(204156773,1254349)
private def rt446:Nat×Nat:=(99030515,2746046)
private def rt447:Nat×Nat:=(136095548,1962538)
private def rt448:Nat×Nat:=(139765763,1907234)
private def rt449:Nat×Nat:=(121672797,2210780)
private def rt450:Nat×Nat:=(98948825,2748415)
private def rt451:Nat×Nat:=(147944506,1787633)
private def rt452:Nat×Nat:=(146311146,1808606)
private def rt453:Nat×Nat:=(146340567,1808163)
private def rt454:Nat×Nat:=(144778424,1831701)
private def rt455:Nat×Nat:=(141613819,1879387)
private def rt456:Nat×Nat:=(79547741,3448133)
private def rt457:Nat×Nat:=(82541580,3320256)
private def rt458:Nat×Nat:=(146039101,1812705)
private def rt459:Nat×Nat:=(143495925,1851027)
private def rt460:Nat×Nat:=(146073942,1812180)
private def rt461:Nat×Nat:=(145031429,1827889)
private def rt462:Nat×Nat:=(143547941,1850243)
private def rt463:Nat×Nat:=(87665640,3115438)
private def rt464:Nat×Nat:=(148624060,1779868)
private def rt465:Nat×Nat:=(146776053,1801601)
private def rt466:Nat×Nat:=(147355096,1794368)
private def rt467:Nat×Nat:=(146029153,1812855)
private def rt468:Nat×Nat:=(145000787,1828351)
private def rt469:Nat×Nat:=(143481073,1851250)
private def rt470:Nat×Nat:=(79531299,3448914)
private def rt471:Nat×Nat:=(82536608,3320459)
private def rt472:Nat×Nat:=(82465232,3323372)
private def rt473:Nat×Nat:=(96490607,2819720)
private def rt474:Nat×Nat:=(87665714,3115436)
private def rt475:Nat×Nat:=(82272379,3331242)
private def rt476:Nat×Nat:=(70394272,3913863)
private def rt477:Nat×Nat:=(92225368,2957411)
private def rt478:Nat×Nat:=(119154725,2259158)
private def rt479:Nat×Nat:=(103836563,2606639)
private def rt480:Nat×Nat:=(103098748,2628041)
private def rt481:Nat×Nat:=(112745657,2393568)
private def rt482:Nat×Nat:=(148385094,1782598)
private def rt483:Nat×Nat:=(107628802,2515647)
private def rt484:Nat×Nat:=(137093702,1947497)
private def rt485:Nat×Nat:=(152895165,1731063)
private def rt486:Nat×Nat:=(134196819,1991148)
private def rt487:Nat×Nat:=(145734655,1817293)
private def rt488:Nat×Nat:=(105783082,2559683)
private def rt489:Nat×Nat:=(147560294,1792023)
private def rt490:Nat×Nat:=(182137383,1433587)
private def rt491:Nat×Nat:=(94597081,2875215)
private def rt492:Nat×Nat:=(140393160,1897780)
private def rt493:Nat×Nat:=(140393231,1897779)
private def rt494:Nat×Nat:=(109613929,2468286)
private def rt495:Nat×Nat:=(111047341,2434087)
private def rt496:Nat×Nat:=(115487980,2329604)
private def rt497:Nat×Nat:=(85614433,3194853)
private def rt498:Nat×Nat:=(83100497,3297447)
private def rt499:Nat×Nat:=(89989808,3034889)
private def rt500:Nat×Nat:=(90532946,3016066)
private def rt501:Nat×Nat:=(94603654,2874987)
private def rt502:Nat×Nat:=(107567062,2517120)
private def rt503:Nat×Nat:=(91566624,2980242)
private def rt504:Nat×Nat:=(96143374,2829792)
private def rt505:Nat×Nat:=(90461684,3018536)
private def rt506:Nat×Nat:=(90945546,3001766)
private def rt507:Nat×Nat:=(128592742,2077834)
private def rt508:Nat×Nat:=(79081761,3470251)
private def rt509:Nat×Nat:=(73892607,3722775)
private def rt510:Nat×Nat:=(148832569,1777485)
private def rt511:Nat×Nat:=(79868210,3432922)
private def rt512:Nat×Nat:=(92308687,2954524)
private def rt513:Nat×Nat:=(80096559,3422084)
private def rt514:Nat×Nat:=(82057930,3339994)
private def rt515:Nat×Nat:=(91515402,2982017)
private def rt516:Nat×Nat:=(79724477,3439745)
private def rt517:Nat×Nat:=(77100767,3564279)
private def rt518:Nat×Nat:=(77725370,3534632)
private def rt519:Nat×Nat:=(83517501,3280429)
private def rt520:Nat×Nat:=(102468457,2646323)
private def rt521:Nat×Nat:=(61077616,4532523)
private def rt522:Nat×Nat:=(140577924,1894996)
private def rt523:Nat×Nat:=(85450987,3201523)
private def rt524:Nat×Nat:=(139186547,1915962)
private def rt525:Nat×Nat:=(140577995,1894995)
private def rt526:Nat×Nat:=(80057792,3423924)
private def rt527:Nat×Nat:=(82492211,3322271)
private def rt528:Nat×Nat:=(67266618,4104562)
private def rt529:Nat×Nat:=(140859512,1890753)
private def rt530:Nat×Nat:=(126512996,2117790)
private def rt531:Nat×Nat:=(140859583,1890752)
private def rt532:Nat×Nat:=(75744337,3628662)
private def rt533:Nat×Nat:=(76118800,3610889)
private def rt534:Nat×Nat:=(73774600,3729221)
private def rt535:Nat×Nat:=(92104604,2961597)
private def rt536:Nat×Nat:=(79307324,3459545)
private def rt537:Nat×Nat:=(82468870,3323224)
private def rt538:Nat×Nat:=(75700394,3630748)
private def rt539:Nat×Nat:=(74188402,3706618)
private def rt540:Nat×Nat:=(145227730,1824931)
private def rt541:Nat×Nat:=(80152873,3419411)
private def rt542:Nat×Nat:=(80529953,3402351)
private def rt543:Nat×Nat:=(81874148,3347494)
private def rt544:Nat×Nat:=(88846045,3074529)
private def rt545:Nat×Nat:=(80069522,3423367)
private def rt546:Nat×Nat:=(66005292,4183121)
private def rt547:Nat×Nat:=(66029459,4181615)
private def rt548:Nat×Nat:=(68184991,4047364)
private def rt549:Nat×Nat:=(103829844,2606834)
private def rt550:Nat×Nat:=(144281992,1839182)
private def rt551:Nat×Nat:=(113092662,2385290)
private def rt552:Nat×Nat:=(126315884,2121577)
private def rt553:Nat×Nat:=(122899560,2187212)
private def rt554:Nat×Nat:=(123956992,2166896)
private def rt555:Nat×Nat:=(127250782,2103616)
private def rt556:Nat×Nat:=(149132228,1774061)
private def rt557:Nat×Nat:=(149132299,1774060)
private def rt558:Nat×Nat:=(145925439,1814418)
private def rt559:Nat×Nat:=(77423473,3548962)
private def rt560:Nat×Nat:=(87629685,3116684)
private def rt561:Nat×Nat:=(84844688,3226266)
private def rt562:Nat×Nat:=(84928637,3222840)
private def rt563:Nat×Nat:=(88351367,3091673)
private def rt564:Nat×Nat:=(101643555,2670251)
private def rt565:Nat×Nat:=(86579001,3155489)
private def rt566:Nat×Nat:=(88347989,3091790)
private def rt567:Nat×Nat:=(88270273,3094484)
private def rt568:Nat×Nat:=(89786467,3041937)
private def rt569:Nat×Nat:=(136871022,1950853)
private def rt570:Nat×Nat:=(134261194,1990178)
private def rt571:Nat×Nat:=(135883716,1965730)
private def rt572:Nat×Nat:=(106019928,2554032)
private def rt573:Nat×Nat:=(109267541,2476550)
private def rt574:Nat×Nat:=(109634004,2467807)
private def rt575:Nat×Nat:=(111125950,2432212)
private def rt576:Nat×Nat:=(120714714,2229187)
private def rt577:Nat×Nat:=(110144880,2455618)
private def rt578:Nat×Nat:=(111252672,2429188)
private def rt579:Nat×Nat:=(113036302,2386634)
private def rt580:Nat×Nat:=(93957286,2897388)
private def rt581:Nat×Nat:=(105045112,2577289)
private def rt582:Nat×Nat:=(120873641,2226134)
private def rt583:Nat×Nat:=(116770763,2304959)
private def rt584:Nat×Nat:=(117957755,2282154)
private def rt585:Nat×Nat:=(121992737,2204634)
private def rt586:Nat×Nat:=(81484335,3363402)
private def rt587:Nat×Nat:=(67661283,4079982)
private def rt588:Nat×Nat:=(92609514,2944098)
private def rt589:Nat×Nat:=(89670342,3045961)
private def rt590:Nat×Nat:=(108877579,2485854)
private def rt591:Nat×Nat:=(104445375,2591598)
private def rt592:Nat×Nat:=(119798592,2246788)
private def rt593:Nat×Nat:=(104895112,2580868)
private def rt594:Nat×Nat:=(120131016,2240401)
private def rt595:Nat×Nat:=(112660892,2395591)
private def rt596:Nat×Nat:=(125871117,2130122)
private def rt597:Nat×Nat:=(145640426,1818713)
private def rt598:Nat×Nat:=(107730129,2513230)
private def rt599:Nat×Nat:=(80795300,3391522)
private def rt600:Nat×Nat:=(91001512,2999827)
private def rt601:Nat×Nat:=(84835880,3226626)
private def rt602:Nat×Nat:=(88290156,3093794)
private def rt603:Nat×Nat:=(88354405,3091568)
private def rt604:Nat×Nat:=(91723222,2974814)
private def rt605:Nat×Nat:=(105516465,2566044)
private def rt606:Nat×Nat:=(89694300,3045131)
private def rt607:Nat×Nat:=(91719816,2974932)
private def rt608:Nat×Nat:=(91642100,2977626)
private def rt609:Nat×Nat:=(93158294,2925079)
private def rt610:Nat×Nat:=(102315042,2650773)
private def rt611:Nat×Nat:=(100180803,2712680)
private def rt612:Nat×Nat:=(103456907,2617652)
private def rt613:Nat×Nat:=(104265264,2595895)
private def rt614:Nat×Nat:=(104098334,2599878)
private def rt615:Nat×Nat:=(104320740,2594571)
private def rt616:Nat×Nat:=(106673119,2538448)
private def rt617:Nat×Nat:=(116351851,2313007)
private def rt618:Nat×Nat:=(105043519,2577327)
private def rt619:Nat×Nat:=(106182130,2550162)
private def rt620:Nat×Nat:=(106319712,2546880)
private def rt621:Nat×Nat:=(103991388,2602429)
private def rt622:Nat×Nat:=(107742787,2512928)
private def rt623:Nat×Nat:=(240961661,1046379)
private def rt624:Nat×Nat:=(243334655,1032970)
private def rt625:Nat×Nat:=(169876883,1537016)
private def rt626:Nat×Nat:=(157557896,1677783)
private def rt627:Nat×Nat:=(167092840,1568829)
private def rt628:Nat×Nat:=(151287119,1749437)
private def rt629:Nat×Nat:=(88658036,3081045)
private def rt630:Nat×Nat:=(186041274,1401233)
private def rt631:Nat×Nat:=(159368892,1657089)
private def rt632:Nat×Nat:=(82871882,3306777)
private def rt633:Nat×Nat:=(197767665,1304050)
private def rt634:Nat×Nat:=(82472616,3323071)
private def rt635:Nat×Nat:=(236302449,1072707)
private def rt636:Nat×Nat:=(93629165,2908760)
private def rt637:Nat×Nat:=(108190930,2502236)
private def rt638:Nat×Nat:=(115963591,2320466)
private def rt639:Nat×Nat:=(121621941,2211757)
private def rt640:Nat×Nat:=(117707380,2286964)
private def rt641:Nat×Nat:=(129454218,2062611)
private def rt642:Nat×Nat:=(110732831,2441591)
private def rt643:Nat×Nat:=(120813394,2227291)
private def rt644:Nat×Nat:=(120679666,2229861)
private def rt645:Nat×Nat:=(108221089,2501516)
private def rt646:Nat×Nat:=(151042049,1752238)
private def rt647:Nat×Nat:=(128282290,2083798)
private def rt648:Nat×Nat:=(94591962,2875392)
private def rt649:Nat×Nat:=(134744782,1982891)
private def rt650:Nat×Nat:=(135460110,1972113)
private def rt651:Nat×Nat:=(288686360,857855)
private def rt652:Nat×Nat:=(113548435,2374416)
private def rt653:Nat×Nat:=(122925039,2186722)
private def rt654:Nat×Nat:=(109610463,2468368)
private def rt655:Nat×Nat:=(97815051,2781302)
private def rt656:Nat×Nat:=(65432745,4219820)
private def rt657:Nat×Nat:=(72934658,3775101)
private def rt658:Nat×Nat:=(74978129,3665031)
private def rt659:Nat×Nat:=(73709836,3732758)
private def rt660:Nat×Nat:=(78195295,3512327)
private def rt661:Nat×Nat:=(85223532,3210806)
private def rt662:Nat×Nat:=(76711356,3582763)
private def rt663:Nat×Nat:=(75350967,3647334)
private def rt664:Nat×Nat:=(73999504,3716936)
private def rt665:Nat×Nat:=(64768198,4266634)
private def rt666:Nat×Nat:=(78183618,3512882)
private def rt667:Nat×Nat:=(83756869,3270660)
private def rt668:Nat×Nat:=(77295449,3555039)
private def rt669:Nat×Nat:=(78976309,3475256)
private def rt670:Nat×Nat:=(75157030,3656539)
private def rt671:Nat×Nat:=(85167510,3213092)
private def rt672:Nat×Nat:=(60830082,4552105)
private def rt673:Nat×Nat:=(65663914,4204382)
private def rt674:Nat×Nat:=(82315638,3329477)
private def rt675:Nat×Nat:=(71563763,3849983)
private def rt676:Nat×Nat:=(74474706,3690979)
private def rt677:Nat×Nat:=(70661450,3899269)
private def rt678:Nat×Nat:=(80192143,3417547)
private def rt679:Nat×Nat:=(56692851,4894820)
private def rt680:Nat×Nat:=(65821821,4194548)
private def rt681:Nat×Nat:=(70961990,3882853)
private def rt682:Nat×Nat:=(79914290,3430735)
private def rt683:Nat×Nat:=(65378504,4223641)
private def rt684:Nat×Nat:=(69402724,3971521)
private def rt685:Nat×Nat:=(64616544,4277317)
private def rt686:Nat×Nat:=(69482410,3966558)
private def rt687:Nat×Nat:=(137710599,1938202)
private def rt688:Nat×Nat:=(124754056,2151583)
private def rt689:Nat×Nat:=(102898363,2633853)
private def rt690:Nat×Nat:=(131043831,2038658)
private def rt691:Nat×Nat:=(117933859,2282613)
private def rt692:Nat×Nat:=(140309221,1899045)
private def rt693:Nat×Nat:=(118969752,2262712)
private def rt694:Nat×Nat:=(128932186,2071312)
private def rt695:Nat×Nat:=(128798458,2073882)
private def rt696:Nat×Nat:=(116842810,2303575)
private def rt697:Nat×Nat:=(104306788,2594904)
private def rt698:Nat×Nat:=(104721276,2585015)
private def rt699:Nat×Nat:=(127263974,2103362)
private def rt700:Nat×Nat:=(134187230,1991293)
private def rt701:Nat×Nat:=(94167109,2890116)
private def rt702:Nat×Nat:=(130509426,2046711)
private def rt703:Nat×Nat:=(136407555,1957836)
private def rt704:Nat×Nat:=(153859238,1720046)
private def rt705:Nat×Nat:=(127070966,2107070)
private def rt706:Nat×Nat:=(58004129,4779067)
private def rt707:Nat×Nat:=(30554447,9195399)
private def rt708:Nat×Nat:=(228587097,1116303)
private def rt709:Nat×Nat:=(179040753,1459250)
private def rt710:Nat×Nat:=(110585423,2445108)
private def rt711:Nat×Nat:=(102904715,2633669)
private def rt712:Nat×Nat:=(102943909,2632532)
private def rt713:Nat×Nat:=(326186894,726006)
private def rt714:Nat×Nat:=(132755461,2012867)
private def rt715:Nat×Nat:=(94688054,2872062)
private def rt716:Nat×Nat:=(61003363,4538397)
private def rt717:Nat×Nat:=(168736088,1550052)
private def rt718:Nat×Nat:=(158775781,1663866)
private def rt719:Nat×Nat:=(244200956,1028075)
private def rt720:Nat×Nat:=(203060420,1260544)
private def rt721:Nat×Nat:=(128924319,2071464)
private def rt722:Nat×Nat:=(180509850,1447075)
private def rt723:Nat×Nat:=(127861039,2091891)
private def rt724:Nat×Nat:=(104710935,2585262)
private def rt725:Nat×Nat:=(83287523,3289814)
private def rt726:Nat×Nat:=(100505194,2703271)
private def rt727:Nat×Nat:=(74716971,3677746)
private def rt728:Nat×Nat:=(115653350,2326427)
private def rt729:Nat×Nat:=(141723185,1877739)
private def rt730:Nat×Nat:=(142703703,1862964)
private def rt731:Nat×Nat:=(118521340,2271327)
private def rt732:Nat×Nat:=(143313511,1853775)
private def rt733:Nat×Nat:=(143791700,1846570)
private def rt734:Nat×Nat:=(122102292,2202529)
private def rt735:Nat×Nat:=(143209956,1855336)
private def rt736:Nat×Nat:=(143720855,1847637)
private def rt737:Nat×Nat:=(121869118,2207009)
private def rt738:Nat×Nat:=(143720143,1847648)
private def rt739:Nat×Nat:=(144069892,1842378)
private def rt740:Nat×Nat:=(123017911,2184938)
private def rt741:Nat×Nat:=(146133577,1811282)
private def rt742:Nat×Nat:=(145721004,1817498)
private def rt743:Nat×Nat:=(143289747,1854133)
private def rt744:Nat×Nat:=(143775442,1846815)
private def rt745:Nat×Nat:=(122048782,2203557)
private def rt746:Nat×Nat:=(109036151,2482070)
private def rt747:Nat×Nat:=(80655687,3397219)
private def rt748:Nat×Nat:=(100529267,2702572)
private def rt749:Nat×Nat:=(144787707,1831562)
private def rt750:Nat×Nat:=(144800248,1831373)
private def rt751:Nat×Nat:=(125421753,2138755)
private def rt752:Nat×Nat:=(226597402,1127546)
private def rt753:Nat×Nat:=(250044287,995057)
private def rt754:Nat×Nat:=(141887982,1875256)
private def rt755:Nat×Nat:=(201318939,1274618)
private def rt756:Nat×Nat:=(99965821,2718916)
private def rt757:Nat×Nat:=(92161645,2959620)
private def rt758:Nat×Nat:=(283510130,876054)
private def rt759:Nat×Nat:=(96846183,2809406)
private def rt760:Nat×Nat:=(157781719,1675225)
private def rt761:Nat×Nat:=(171199773,1524233)
private def rt762:Nat×Nat:=(254508723,978022)
private def rt763:Nat×Nat:=(137589325,1940029)
private def rt764:Nat×Nat:=(53031188,5240407)
private def rt765:Nat×Nat:=(72291641,3810224)
private def rt766:Nat×Nat:=(100386976,2706700)
private def rt767:Nat×Nat:=(92118244,2961124)
private def rt768:Nat×Nat:=(94010764,2895535)
private def rt769:Nat×Nat:=(99873699,2721588)
private def rt770:Nat×Nat:=(96545623,2818124)
private def rt771:Nat×Nat:=(182215017,1432943)
private def rt772:Nat×Nat:=(119866620,2245481)
private def rt773:Nat×Nat:=(108794361,2487839)
private def rt774:Nat×Nat:=(75540385,3638343)
private def rt775:Nat×Nat:=(82017762,3341633)
private def rt776:Nat×Nat:=(90830069,3005768)
private def rt777:Nat×Nat:=(92728057,2939990)
private def rt778:Nat×Nat:=(106953087,2531768)
private def rt779:Nat×Nat:=(152253529,1738394)
private def rt780:Nat×Nat:=(96340231,2824082)
private def rt781:Nat×Nat:=(112333616,2403399)
private def rt782:Nat×Nat:=(92479033,2948620)
private def rt783:Nat×Nat:=(148827737,1777540)
private def rt784:Nat×Nat:=(151564563,1746267)
private def rt785:Nat×Nat:=(151564634,1746266)
private def rt786:Nat×Nat:=(73995556,3717152)
private def rt787:Nat×Nat:=(90432185,3019558)
private def rt788:Nat×Nat:=(91839565,2970782)
private def rt789:Nat×Nat:=(104890622,2580975)
private def rt790:Nat×Nat:=(147591656,1791665)
private def rt791:Nat×Nat:=(93748304,2904631)
private def rt792:Nat×Nat:=(109751548,2465002)
private def rt793:Nat×Nat:=(90334100,3022957)
private def rt794:Nat×Nat:=(67096854,4115136)
private def rt795:Nat×Nat:=(96214683,2827723)
private def rt796:Nat×Nat:=(48210443,5777852)
private def rt797:Nat×Nat:=(79058617,3471350)
private def rt798:Nat×Nat:=(92156202,2959809)
private def rt799:Nat×Nat:=(95370342,2852215)
private def rt800:Nat×Nat:=(138518888,1926022)
private def rt801:Nat×Nat:=(132411168,2018055)
private def rt802:Nat×Nat:=(121854508,2207289)
private def rt803:Nat×Nat:=(149523924,1769585)
private def rt804:Nat×Nat:=(69308500,3977389)
private def rt805:Nat×Nat:=(79525021,3449212)
private def rt806:Nat×Nat:=(94043987,2894383)
private def rt807:Nat×Nat:=(94685295,2872158)
private def rt808:Nat×Nat:=(101518031,2673892)
private def rt809:Nat×Nat:=(139165457,1916279)
private def rt810:Nat×Nat:=(117492768,2291088)
private def rt811:Nat×Nat:=(106952758,2531776)
private def rt812:Nat×Nat:=(133296020,2004722)
private def rt813:Nat×Nat:=(144268351,1839387)
private def rt814:Nat×Nat:=(138473981,1926699)
private def rt815:Nat×Nat:=(144268422,1839386)
private def rt816:Nat×Nat:=(146071292,1812220)
private def rt817:Nat×Nat:=(145029616,1827916)
private def rt818:Nat×Nat:=(143543983,1850302)
private def rt819:Nat×Nat:=(79677264,3441986)
private def rt820:Nat×Nat:=(67906497,4064709)
private def rt821:Nat×Nat:=(140909150,1890005)
private def rt822:Nat×Nat:=(82535905,3320488)
private def rt823:Nat×Nat:=(140909221,1890004)
private def rt824:Nat×Nat:=(92749576,2939244)
private def rt825:Nat×Nat:=(92815013,2936976)
private def rt826:Nat×Nat:=(107263263,2524368)
private def rt827:Nat×Nat:=(132091597,2022870)
private def rt828:Nat×Nat:=(91914032,2968201)
private def rt829:Nat×Nat:=(98651406,2757043)
private def rt830:Nat×Nat:=(102959645,2632076)
private def rt831:Nat×Nat:=(89749653,3043213)
private def rt832:Nat×Nat:=(103257412,2623439)
private def rt833:Nat×Nat:=(150340719,1760252)
private def rt834:Nat×Nat:=(104269056,2595804)
private def rt835:Nat×Nat:=(150340790,1760251)
private def rt836:Nat×Nat:=(92262260,2956133)
private def rt837:Nat×Nat:=(94461010,2879931)
private def rt838:Nat×Nat:=(96427250,2821557)
private def rt839:Nat×Nat:=(146961637,1798864)
private def rt840:Nat×Nat:=(144873209,1830273)
private def rt841:Nat×Nat:=(83645822,3275192)
private def rt842:Nat×Nat:=(91863169,2969964)
private def rt843:Nat×Nat:=(92089325,2962126)
private def rt844:Nat×Nat:=(101310127,2679922)
private def rt845:Nat×Nat:=(137119156,1947114)
private def rt846:Nat×Nat:=(96535391,2818421)
private def rt847:Nat×Nat:=(92335073,2953609)
private def rt848:Nat×Nat:=(96706131,2813468)
private def rt849:Nat×Nat:=(75789804,3626504)
private def rt850:Nat×Nat:=(89391685,3055619)
private def rt851:Nat×Nat:=(90926529,3002425)
private def rt852:Nat×Nat:=(97175202,2799862)
private def rt853:Nat×Nat:=(128588155,2077922)
private def rt854:Nat×Nat:=(93066219,2928270)
private def rt855:Nat×Nat:=(97705948,2784467)
private def rt856:Nat×Nat:=(86172450,3172080)
private def rt857:Nat×Nat:=(92238892,2956943)
private def rt858:Nat×Nat:=(94300793,2885483)
private def rt859:Nat×Nat:=(96477977,2820086)
private def rt860:Nat×Nat:=(165037024,1592320)
private def rt861:Nat×Nat:=(149831341,1766072)
private def rt862:Nat×Nat:=(92061555,2963089)
private def rt863:Nat×Nat:=(92234641,2957090)
private def rt864:Nat×Nat:=(101310203,2679920)
private def rt865:Nat×Nat:=(138469067,1926773)
private def rt866:Nat×Nat:=(95844307,2838467)
private def rt867:Nat×Nat:=(80134167,3420299)
private def rt868:Nat×Nat:=(68342922,4037528)
private def rt869:Nat×Nat:=(90908757,3003041)
private def rt870:Nat×Nat:=(91215251,2992419)
private def rt871:Nat×Nat:=(104211675,2597173)
private def rt872:Nat×Nat:=(115098436,2337435)
private def rt873:Nat×Nat:=(90233038,3026460)
private def rt874:Nat×Nat:=(96940903,2806658)
private def rt875:Nat×Nat:=(102259176,2652394)
private def rt876:Nat×Nat:=(89395644,3055481)
private def rt877:Nat×Nat:=(110121382,2456179)
private def rt878:Nat×Nat:=(109262353,2476674)
private def rt879:Nat×Nat:=(170177637,1533579)
private def rt880:Nat×Nat:=(140396548,1897729)
private def rt881:Nat×Nat:=(206667791,1240161)
private def rt882:Nat×Nat:=(244200896,1028075)
private def rt883:Nat×Nat:=(131680201,2029069)
private def rt884:Nat×Nat:=(182236180,1432768)
private def rt885:Nat×Nat:=(203332082,1259009)
private def rt886:Nat×Nat:=(165086410,1591756)
private def rt887:Nat×Nat:=(164720989,1595931)
private def rt888:Nat×Nat:=(117446101,2291984)
private def rt889:Nat×Nat:=(226607235,1127490)
private def rt890:Nat×Nat:=(214271395,1197196)
private def rt891:Nat×Nat:=(204383490,1253068)
private def rt892:Nat×Nat:=(120099851,2241000)
private def rt893:Nat×Nat:=(73394339,3749992)
private def rt894:Nat×Nat:=(242107482,1039905)
private def rt895:Nat×Nat:=(161404962,1633823)
private def rt896:Nat×Nat:=(98636351,2757479)
private def rt897:Nat×Nat:=(163689847,1607714)
private def rt898:Nat×Nat:=(238867922,1058210)
private def rt899:Nat×Nat:=(127776199,2093521)
private def rt900:Nat×Nat:=(127694509,2095091)
private def rt901:Nat×Nat:=(256579578,970741)
private def rt902:Nat×Nat:=(91636171,2977831)
private def rt903:Nat×Nat:=(232497599,1094206)
private def rt904:Nat×Nat:=(97323629,2795557)
private def rt905:Nat×Nat:=(72802861,3782300)
private def rt906:Nat×Nat:=(119386861,2254698)
private def rt907:Nat×Nat:=(130765920,2042846)
private def rt908:Nat×Nat:=(130028105,2053964)
private def rt909:Nat×Nat:=(139675015,1908601)
private def rt910:Nat×Nat:=(175314452,1490132)
private def rt911:Nat×Nat:=(134558159,1985704)
private def rt912:Nat×Nat:=(156212332,1693158)
private def rt913:Nat×Nat:=(64221906,4305117)
private def rt914:Nat×Nat:=(189105001,1375842)
private def rt915:Nat×Nat:=(110410407,2449283)
private def rt916:Nat×Nat:=(89131202,3064646)
private def rt917:Nat×Nat:=(62054866,4457773)
private def rt918:Nat×Nat:=(77345199,3552677)
private def rt919:Nat×Nat:=(170280320,1532406)
private def rt920:Nat×Nat:=(170767162,1527818)
private def rt921:Nat×Nat:=(169973878,1535908)
private def rt922:Nat×Nat:=(60438235,4583104)
private def rt923:Nat×Nat:=(75330231,3648318)
private def rt924:Nat×Nat:=(45047463,6194285)
private def rt925:Nat×Nat:=(73871756,3723914)
private def rt926:Nat×Nat:=(149414647,1770834)
private def rt927:Nat×Nat:=(97932610,2777892)
private def rt928:Nat×Nat:=(206069991,1243538)
private def rt929:Nat×Nat:=(103067080,2628959)
private def rt930:Nat×Nat:=(135083425,1977789)
private def rt931:Nat×Nat:=(108563446,2493348)
private def rt932:Nat×Nat:=(227785012,1120835)
private def rt933:Nat×Nat:=(110240122,2453346)
private def rt934:Nat×Nat:=(125291372,2141260)
private def rt935:Nat×Nat:=(147300431,1794993)
private def rt936:Nat×Nat:=(162075464,1626161)
private def rt937:Nat×Nat:=(162525202,1621022)
private def rt938:Nat×Nat:=(170290981,1532284)
private def rt939:Nat×Nat:=(165360218,1588627)
private def rt940:Nat×Nat:=(186913063,1394008)
private def rt941:Nat×Nat:=(107262580,2524384)
private def rt942:Nat×Nat:=(183829251,1419565)
private def rt943:Nat×Nat:=(297645594,826355)
private def rt944:Nat×Nat:=(202575311,1264206)
private def rt945:Nat×Nat:=(162182690,1624936)
private def rt946:Nat×Nat:=(70578490,3903801)
private def rt947:Nat×Nat:=(37306332,7506889)
private def rt948:Nat×Nat:=(128318354,2083105)
private def rt949:Nat×Nat:=(134908568,1980423)
private def rt950:Nat×Nat:=(61177347,4524634)
private def rt951:Nat×Nat:=(97895601,2778966)
private def rt952:Nat×Nat:=(128024562,2088750)
private def rt953:Nat×Nat:=(134707575,1983452)
private def rt954:Nat×Nat:=(96856695,2809101)
private def rt955:Nat×Nat:=(173852708,1502247)
private def rt956:Nat×Nat:=(129179082,2066757)
private def rt957:Nat×Nat:=(135497421,1971550)
private def rt958:Nat×Nat:=(100939300,2690679)
private def rt959:Nat×Nat:=(129250957,2065674)
private def rt960:Nat×Nat:=(135546594,1970809)
private def rt961:Nat×Nat:=(101193464,2683306)
private def rt962:Nat×Nat:=(129517965,2061651)
private def rt963:Nat×Nat:=(135729263,1968057)
private def rt964:Nat×Nat:=(102137655,2655919)
private def rt965:Nat×Nat:=(130868104,2041306)
private def rt966:Nat×Nat:=(136652940,1954139)
private def rt967:Nat×Nat:=(129150244,2067192)
private def rt968:Nat×Nat:=(135477692,1971848)
private def rt969:Nat×Nat:=(100837322,2693637)
private def rt970:Nat×Nat:=(137372545,1943296)
private def rt971:Nat×Nat:=(112971090,2388190)
private def rt972:Nat×Nat:=(133809841,1996979)
private def rt973:Nat×Nat:=(138093883,1932426)
private def rt974:Nat×Nat:=(115811367,2323391)
private def rt975:Nat×Nat:=(133516049,2001406)
private def rt976:Nat×Nat:=(137892890,1935455)
private def rt977:Nat×Nat:=(115019954,2339308)
private def rt978:Nat×Nat:=(134644724,1984399)
private def rt979:Nat×Nat:=(138665055,1923820)
private def rt980:Nat×Nat:=(118060363,2280183)
private def rt981:Nat×Nat:=(134748263,1982839)
private def rt982:Nat×Nat:=(138735890,1922752)
private def rt983:Nat×Nat:=(118339277,2274824)
private def rt984:Nat×Nat:=(135009451,1978903)
private def rt985:Nat×Nat:=(138914577,1920060)
private def rt986:Nat×Nat:=(174172538,1499596)
private def rt987:Nat×Nat:=(119042862,2261307)
private def rt988:Nat×Nat:=(136364146,1958490)
private def rt989:Nat×Nat:=(139841371,1906094)
private def rt990:Nat×Nat:=(122692124,2191197)
private def rt991:Nat×Nat:=(210896380,1216266)
private def rt992:Nat×Nat:=(128881107,2072294)
private def rt993:Nat×Nat:=(103851265,2606213)
private def rt994:Nat×Nat:=(132914481,2010471)
private def rt995:Nat×Nat:=(137589486,1940027)
private def rt996:Nat×Nat:=(107054514,2529349)
private def rt997:Nat×Nat:=(134171104,1991536)
private def rt998:Nat×Nat:=(138449185,1927072)
private def rt999:Nat×Nat:=(110439590,2448587)
private def rt1000:Nat×Nat:=(134112294,1992422)
private def rt1001:Nat×Nat:=(138408950,1927679)
private def rt1002:Nat×Nat:=(110281167,2452367)
private def rt1003:Nat×Nat:=(134449509,1987341)
private def rt1004:Nat×Nat:=(138639651,1924202)
private def rt1005:Nat×Nat:=(111189552,2430694)
private def rt1006:Nat×Nat:=(136522821,1956099)
private def rt1007:Nat×Nat:=(140058075,1902829)
private def rt1008:Nat×Nat:=(116774617,2304885)
private def rt1009:Nat×Nat:=(134065111,1993133)
private def rt1010:Nat×Nat:=(138376671,1928165)
private def rt1011:Nat×Nat:=(110154067,2455399)
private def rt1012:Nat×Nat:=(182747759,1428528)
private def rt1013:Nat×Nat:=(171672133,1520318)
private def rt1014:Nat×Nat:=(194955189,1327358)
private def rt1015:Nat×Nat:=(141638614,1879013)
private def rt1016:Nat×Nat:=(142645846,1863836)
private def rt1017:Nat×Nat:=(118239283,2276745)
private def rt1018:Nat×Nat:=(142899291,1860017)
private def rt1019:Nat×Nat:=(143508318,1850840)
private def rt1020:Nat×Nat:=(121077961,2222208)
private def rt1021:Nat×Nat:=(210967090,1215867)
private def rt1022:Nat×Nat:=(142934132,1859492)
private def rt1023:Nat×Nat:=(143532154,1850481)
private def rt1024:Nat×Nat:=(121156413,2220701)
private def rt1025:Nat×Nat:=(143173640,1855883)
private def rt1026:Nat×Nat:=(143696010,1848012)
private def rt1027:Nat×Nat:=(121695715,2210340)
private def rt1028:Nat×Nat:=(145484250,1821066)
private def rt1029:Nat×Nat:=(145276778,1824192)
private def rt1030:Nat×Nat:=(126898536,2110383)
private def rt1031:Nat×Nat:=(142889343,1860167)
private def rt1032:Nat×Nat:=(143501512,1850942)
private def rt1033:Nat×Nat:=(121055559,2222639)
private def rt1034:Nat×Nat:=(141503870,1881043)
private def rt1035:Nat×Nat:=(142553663,1865225)
private def rt1036:Nat×Nat:=(117935878,2282574)
private def rt1037:Nat×Nat:=(141210078,1885470)
private def rt1038:Nat×Nat:=(142352670,1868253)
private def rt1039:Nat×Nat:=(117274344,2295284)
private def rt1040:Nat×Nat:=(142369023,1868007)
private def rt1041:Nat×Nat:=(143145543,1856306)
private def rt1042:Nat×Nat:=(119883949,2245148)
private def rt1043:Nat×Nat:=(142442292,1866903)
private def rt1044:Nat×Nat:=(143195670,1855551)
private def rt1045:Nat×Nat:=(120048931,2241978)
private def rt1046:Nat×Nat:=(142703481,1862967)
private def rt1047:Nat×Nat:=(143374358,1852858)
private def rt1048:Nat×Nat:=(120637054,2230679)
private def rt1049:Nat×Nat:=(144058175,1842554)
private def rt1050:Nat×Nat:=(144301151,1838893)
private def rt1051:Nat×Nat:=(123687431,2172075)
private def rt1052:Nat×Nat:=(142352827,1868251)
private def rt1053:Nat×Nat:=(143134463,1856473)
private def rt1054:Nat×Nat:=(155948589,1696172)
private def rt1055:Nat×Nat:=(211653819,1211986)
private def rt1056:Nat×Nat:=(111832397,2415357)
private def rt1057:Nat×Nat:=(132999052,2009197)
private def rt1058:Nat×Nat:=(137647343,1939155)
private def rt1059:Nat×Nat:=(114700387,2346932)
private def rt1060:Nat×Nat:=(134568571,1985547)
private def rt1061:Nat×Nat:=(138721105,1922975)
private def rt1062:Nat×Nat:=(118234487,2276838)
private def rt1063:Nat×Nat:=(134398051,1988116)
private def rt1064:Nat×Nat:=(138604447,1924733)
private def rt1065:Nat×Nat:=(117850528,2284214)
private def rt1066:Nat×Nat:=(135010996,1978880)
private def rt1067:Nat×Nat:=(139023784,1918414)
private def rt1068:Nat×Nat:=(119230701,2257698)
private def rt1069:Nat×Nat:=(137424429,1942514)
private def rt1070:Nat×Nat:=(140674897,1893535)
private def rt1071:Nat×Nat:=(124665051,2153293)
private def rt1072:Nat×Nat:=(134597154,1985116)
private def rt1073:Nat×Nat:=(138740660,1922680)
private def rt1074:Nat×Nat:=(118298850,2275601)
private def rt1075:Nat×Nat:=(224441699,1139727)
private def rt1076:Nat×Nat:=(102451005,2646830)
private def rt1077:Nat×Nat:=(64562574,4281119)
private def rt1078:Nat×Nat:=(105873902,2557516)
private def rt1079:Nat×Nat:=(136078559,1962794)
private def rt1080:Nat×Nat:=(139754140,1907409)
private def rt1081:Nat×Nat:=(121634543,2211515)
private def rt1082:Nat×Nat:=(143726442,1847553)
private def rt1083:Nat×Nat:=(144074200,1842313)
private def rt1084:Nat×Nat:=(123032093,2184666)
private def rt1085:Nat×Nat:=(144862995,1830427)
private def rt1086:Nat×Nat:=(144202978,1840372)
private def rt1087:Nat×Nat:=(141740076,1877484)
private def rt1088:Nat×Nat:=(146851632,1800462)
private def rt1089:Nat×Nat:=(145563473,1819872)
private def rt1090:Nat×Nat:=(144708979,1832748)
private def rt1091:Nat×Nat:=(146477263,1806103)
private def rt1092:Nat×Nat:=(145307355,1823731)
private def rt1093:Nat×Nat:=(144150071,1841170)
private def rt1094:Nat×Nat:=(146412287,1807082)
private def rt1095:Nat×Nat:=(145262903,1824401)
private def rt1096:Nat×Nat:=(144053066,1842631)
private def rt1097:Nat×Nat:=(146860025,1800335)
private def rt1098:Nat×Nat:=(145569216,1819786)
private def rt1099:Nat×Nat:=(144721510,1832559)
private def rt1100:Nat×Nat:=(149273387,1772448)
private def rt1101:Nat×Nat:=(147220279,1795908)
private def rt1102:Nat×Nat:=(148324498,1783291)
private def rt1103:Nat×Nat:=(146508076,1805639)
private def rt1104:Nat×Nat:=(145328435,1823414)
private def rt1105:Nat×Nat:=(144196073,1840477)
private def rt1106:Nat×Nat:=(126252822,2122789)
private def rt1107:Nat×Nat:=(147927517,1787827)
private def rt1108:Nat×Nat:=(146299523,1808781)
private def rt1109:Nat×Nat:=(146315204,1808545)
private def rt1110:Nat×Nat:=(249215420,999740)
private def rt1111:Nat×Nat:=(243508968,1031985)
private def rt1112:Nat×Nat:=(99250911,2739653)
private def rt1113:Nat×Nat:=(107323848,2522923)
private def rt1114:Nat×Nat:=(107546958,2517600)
private def rt1115:Nat×Nat:=(145195285,1825420)
private def rt1116:Nat×Nat:=(123877025,2168433)
private def rt1117:Nat×Nat:=(107260141,2524443)
private def rt1118:Nat×Nat:=(146313492,1808571)
private def rt1119:Nat×Nat:=(145195313,1825420)
private def rt1120:Nat×Nat:=(143905572,1844854)
private def rt1121:Nat×Nat:=(142981483,1858778)
private def rt1122:Nat×Nat:=(139112698,1917074)
private def rt1123:Nat×Nat:=(142981554,1858777)
private def rt1124:Nat×Nat:=(242477030,1037816)
private def rt1125:Nat×Nat:=(180764007,1444969)
private def rt1126:Nat×Nat:=(146949696,1799000)
private def rt1127:Nat×Nat:=(141478980,1881419)
private def rt1128:Nat×Nat:=(146949766,1798999)
private def rt1129:Nat×Nat:=(183619750,1421302)
private def rt1130:Nat×Nat:=(67426639,4094596)
private def rt1131:Nat×Nat:=(144971337,1828795)
private def rt1132:Nat×Nat:=(144277099,1839256)
private def rt1133:Nat×Nat:=(82777428,3310631)
private def rt1134:Nat×Nat:=(141901825,1875047)
private def rt1135:Nat×Nat:=(277114210,898542)
private def rt1136:Nat×Nat:=(146621848,1803924)
private def rt1137:Nat×Nat:=(145406270,1822241)
private def rt1138:Nat×Nat:=(100599951,2700522)
private def rt1139:Nat×Nat:=(144365927,1837917)
private def rt1140:Nat×Nat:=(147101848,1797262)
private def rt1141:Nat×Nat:=(248675046,1002794)
private def rt1142:Nat×Nat:=(149770386,1766769)
private def rt1143:Nat×Nat:=(149066484,1774812)
private def rt1144:Nat×Nat:=(247008273,1012212)
private def rt1145:Nat×Nat:=(141725091,1877710)
private def rt1146:Nat×Nat:=(139157801,1916395)
private def rt1147:Nat×Nat:=(153905019,1719523)
private def rt1148:Nat×Nat:=(141725162,1877709)
private def rt1149:Nat×Nat:=(143869703,1845394)
private def rt1150:Nat×Nat:=(81940271,3344796)
private def rt1151:Nat×Nat:=(144912567,1829680)
private def rt1152:Nat×Nat:=(146511414,1805588)
private def rt1153:Nat×Nat:=(146511485,1805587)
private def rt1154:Nat×Nat:=(147437366,1793428)
private def rt1155:Nat×Nat:=(76516556,3592009)
private def rt1156:Nat×Nat:=(169737023,1538614)
private def rt1157:Nat×Nat:=(147437436,1793427)
private def rt1158:Nat×Nat:=(203733637,1256740)
private def rt1159:Nat×Nat:=(163323276,1611903)
private def rt1160:Nat×Nat:=(119209443,2258107)
private def rt1161:Nat×Nat:=(74014482,3716118)
private def rt1162:Nat×Nat:=(75051392,3661553)
private def rt1163:Nat×Nat:=(240398457,1049562)
private def rt1164:Nat×Nat:=(139644827,1909056)
private def rt1165:Nat×Nat:=(137497303,1941416)
private def rt1166:Nat×Nat:=(139644897,1909055)
private def rt1167:Nat×Nat:=(137765818,1937370)
private def rt1168:Nat×Nat:=(187292156,1390866)
private def rt1169:Nat×Nat:=(67392631,4096714)
private def rt1170:Nat×Nat:=(193832839,1336660)
private def rt1171:Nat×Nat:=(129221867,2066112)
private def rt1172:Nat×Nat:=(145779946,1816610)
private def rt1173:Nat×Nat:=(82562368,3319408)
private def rt1174:Nat×Nat:=(145780017,1816609)
private def rt1175:Nat×Nat:=(139034427,1918254)
private def rt1176:Nat×Nat:=(115343122,2332387)
private def rt1177:Nat×Nat:=(249729191,996837)
private def rt1178:Nat×Nat:=(148199020,1784725)
private def rt1179:Nat×Nat:=(148199091,1784724)
private def rt1180:Nat×Nat:=(150811911,1754868)
private def rt1181:Nat×Nat:=(153336409,1726021)
private def rt1182:Nat×Nat:=(153336480,1726020)
private def rt1183:Nat×Nat:=(149568080,1769081)
private def rt1184:Nat×Nat:=(149568151,1769080)
private def rt1185:Nat×Nat:=(144978488,1828687)
private def rt1186:Nat×Nat:=(141912501,1874886)
private def rt1187:Nat×Nat:=(147086108,1797442)
private def rt1188:Nat×Nat:=(145723887,1817455)
private def rt1189:Nat×Nat:=(145059037,1827473)
private def rt1190:Nat×Nat:=(147380717,1794075)
private def rt1191:Nat×Nat:=(145498868,1820846)
private def rt1192:Nat×Nat:=(197044134,1310046)
private def rt1193:Nat×Nat:=(154703599,1710398)
private def rt1194:Nat×Nat:=(148207767,1784625)
private def rt1195:Nat×Nat:=(154703670,1710397)
private def rt1196:Nat×Nat:=(118351361,2274592)

namespace pk2_29_29_25_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![753975032177,18860854284,15487966323,0],
vx0,
vx0,
![0,97588173137,0,1252933243],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,212953005367,6336373607,135000519],
![7201496633964,363054607978,118393718876,2073497912],
![0,8246367469,3923060967,0],
![33804119729130,738255906847,43696972744,0],
vx36] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx37
  | some i => match i.val with
    | 1 => ![339162325144,51041108255,8669967031,546763208]
    | 3 => vx38
    | 4 => ![914551630373,70570931743,17519895973,193422830]
    | 5 => ![1706379840978,131726208490,19536080265,714399217]
    | 7 => vx23
    | 9 => ![1811201466978,132967047845,24377708495,672076890]
    | 10 => vx23
    | 12 => ![1791446454649,132825838805,23662600601,679915474]
    | 13 => vx23
    | 15 => ![1904720345299,133636699940,24762888245,637259104]
    | 16 => ![2601166650349,147772900382,29780347421,458260324]
    | 17 => vx23
    | 18 => ![1775597232511,132414995728,22778739056,686204150]
    | 23 => vx37
    | 24 => vx37
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt0,rt3,rt0,rt333,rt334,rt335,rt336,rt1,rt0,(138238780,1930243),rt1,rt3,rt1,(221639058,1155564),rt0,(176436348,1480834),rt0,rt1,(63101908,4384015),(33239771,8441152),(163776082,1606729),(101157122,2684361),rt699,rt700] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt251,rt251,rt251,rt110,rt110,rt110,rt251,rt110,rt110,rt110,rt251,rt110,rt110,rt701,rt701,rt699,rt700],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt0,rt1,rt0,rt623,rt3,rt337,rt0,rt338,rt1,rt5,(161811506,1629177),rt1,rt3,rt1,rt0,rt2,rt1,rt5,rt0,(73862164,3724438),(40854511,6842634),(171089400,1525148),(105674230,2562280),(128453098,2080517),(135000751,1979034)] [rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt252,rt252,rt252,rt143,rt143,rt143,rt252,rt143,rt143,rt143,rt252,rt143,(66995881,4121424),(98372082,2765145),(98372082,2765145),(128453098,2080517),(135000751,1979034)],
quote90 11937 70570144689 7704201388 250671290 991514 265452915 939542 188956942 1377069 154589520 1711702 [rt2,rt2,rt8,rt2,rt2,(203841284,1256132),rt1,(124569660,2155126),rt2,rt3,(183856971,1419336),rt0,rt0,rt3,rt3,rt2,rt3,rt0,rt3,(83925270,3263788),(44208760,6313081),(174310874,1498449),(107663990,2514808),(128976901,2070453),(135359102,1973635)] [rt183,rt183,rt183,rt183,rt183,rt183,rt183,rt183,rt339,rt339,rt339,rt184,rt184,rt184,rt339,rt184,rt184,rt184,rt339,rt184,rt184,(100224348,2711417),(100224348,2711417),(128976901,2070453),(135359102,1973635)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt3,rt3,rt1,rt1,rt3,rt77,rt3,rt42,rt5,rt1,rt0,rt0,rt6,rt1,rt9,rt5,rt0,rt11,rt3,rt253,rt254,(176898667,1477003),rt878,rt5,rt340] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt33,rt13,rt13,rt13,rt33,rt13,rt13,rt13,rt33,rt13,rt255,rt341,rt341,rt5,rt340],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt1,rt2,rt0,rt2,rt1,rt77,rt1,rt42,rt3,rt3,(180536285,1446856),rt2,rt0,rt2,rt3,rt1,rt3,rt3,rt0,rt253,rt254,(176898667,1477003),rt878,rt425,rt340] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt33,rt13,rt13,rt13,rt33,rt13,rt13,rt13,rt33,rt13,rt255,rt341,rt341,rt425,rt340],
quote90 11937 132966264395 4309522078 206590679 1240596 0 0 0 0 0 0 [rt5,rt2,rt0,rt2,rt2,rt1,rt2,(150479630,1758664),rt0,rt8,rt0,rt2,rt1,rt2,rt2,rt0,(262274139,950719),rt3,rt2,(93801541,2902786),(48901486,5695764),(178817843,1461098),(110447742,2448392),(129709721,2058761),(135860450,1966080)] [rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt256,rt256,rt256,rt112,rt112,rt112,rt256,rt112,rt112,rt112,rt256,rt112,rt112,(102815742,2636250),(102815742,2636250),(129709721,2058761),(135860450,1966080)],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt9,rt0,rt5,rt1,rt0,rt77,rt1,rt42,rt0,rt6,rt0,rt11,rt3,rt5,rt1,rt0,rt0,rt3,rt1,rt253,rt254,rt3,rt878,rt425,rt340] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt6,rt33,rt33,rt13,rt13,rt13,rt33,rt13,rt13,rt13,rt33,rt13,rt255,rt341,rt341,rt425,rt340],
quote90 11937 132825033955 4103361352 200530441 1281153 0 0 0 0 0 0 [rt5,rt8,rt2,rt2,rt0,(239016104,1057373),rt2,(146065383,1812309),rt0,rt0,(201807008,1270573),rt1,rt2,rt1,rt1,rt1,rt1,rt2,rt1,(92118934,2961100),(48524884,5740500),(178456149,1464095),(110224340,2453722),(129650911,2059647),(135820215,1966686)] [rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt257,rt257,rt257,rt114,rt114,rt114,rt257,rt114,rt114,rt114,rt257,rt114,rt114,(102607776,2642282),(102607776,2642282),(129650911,2059647),(135820215,1966686)],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt0,rt1,rt1,rt2,rt3,rt77,rt1,rt42,rt5,rt0,rt6,rt11,rt0,rt5,rt1,rt5,rt5,rt1,rt5,rt253,rt254,rt3,rt878,rt425,rt340] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt33,rt13,rt13,rt13,rt33,rt13,rt13,rt13,rt33,rt13,rt255,rt341,rt341,rt425,rt340],
quote90 11937 133635900343 3998888042 209854913 1222151 0 0 0 0 0 0 [rt11,rt3,rt6,rt0,rt0,rt0,rt3,(152857282,1731496),rt3,rt2,rt1,rt0,rt5,rt0,rt5,rt0,rt5,rt5,rt9,(94707846,2871431),(50684291,5489858),(180530078,1446907),(111505313,2423161),(129988126,2054566),(136050916,1963210)] [rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt298,rt5,rt298,rt144,rt144,rt144,rt298,rt144,rt144,rt144,rt298,rt144,(83115393,3296839),(103800233,2607693),(103800233,2607693),(129988126,2054566),(136050916,1963210)],
quote90 11039 147772055442 237939421 250671290 991514 0 0 0 0 0 0 [rt1,rt1,rt0,rt1,rt2,rt1,rt2,rt942,rt1,rt1,rt3,rt1,rt3,rt0,rt0,rt1,rt3,rt0,rt3,(106513632,2542253),(63961065,4323492),(193281304,1341231),(119381171,2254807),(132061438,2023325),(137469340,1941837)] [rt81,rt81,rt81,rt81,rt81,rt81,rt81,rt81,rt3,rt275,rt275,rt145,rt145,rt145,rt275,rt145,rt145,rt145,rt275,rt145,(104887509,2581049),(108625118,2491877),(111131866,2432070),(132061438,2023325),(137469340,1941837)],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt1,rt1,rt0,rt1,rt1,rt77,rt1,rt42,rt5,rt0,rt9,rt1,rt0,rt0,rt1,rt6,rt3,rt0,rt0,rt253,rt254,rt0,rt878,rt425,rt340] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt33,rt13,rt13,rt13,rt33,rt13,rt13,rt13,rt33,rt13,rt255,rt341,rt341,rt425,rt340],
quote90 11937 132414209251 4777497389 193040091 1343230 0 0 0 0 0 0 [rt3,rt2,rt3,rt2,rt2,(230088211,1107821),rt1,(140609448,1894521),rt2,rt1,rt0,rt2,rt3,rt2,rt1,rt3,rt3,rt3,rt0,(90039260,3033176),(48222742,5776391),(178165967,1466500),(110045108,2457999),(129603728,2060358),(135787936,1967173)] [rt116,rt116,rt116,rt116,rt116,rt116,rt116,rt116,rt258,rt258,rt258,rt146,rt146,rt146,rt258,rt146,rt146,rt146,rt258,rt146,(79078786,3470392),(102440929,2647122),(102440929,2647122),(129603728,2060358),(135787936,1967173)],
quote90 11937 135225714690 1618176933 201793583 1270685 0 0 0 0 0 0 [rt1,rt1,rt2,rt1,rt1,rt141,rt943,rt91,rt2,rt0,rt0,rt3,rt0,rt1,rt0,rt2,rt0,rt3,rt0,rt407,rt408,(183736162,1420337),(113485567,2375916),rt702,rt703] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt57,rt57,rt57,rt35,rt35,rt35,rt57,rt35,rt35,rt35,rt57,rt35,rt409,(104811255,2582869),(105643651,2563009),rt702,rt703],
quote90 10181 135225714690 221058815 201793583 1270685 0 0 0 0 0 0 [rt2,rt1,rt2,rt1,rt2,rt141,rt2,rt91,rt2,rt1,rt0,rt1,rt3,rt2,rt0,rt2,rt1,rt1,rt0,rt407,rt408,(183736162,1420337),(113485567,2375916),rt702,rt703] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt57,rt57,rt57,rt35,rt35,rt35,rt57,rt35,rt35,rt35,rt57,rt35,rt409,(104811255,2582869),(105643651,2563009),rt702,rt703],
quote90 11937 135225714690 1543336383 201793583 1270685 0 0 0 0 0 0 [rt2,rt2,rt1,rt1,rt1,rt1,rt2,rt91,rt1,rt0,rt944,rt0,rt5,rt1,rt1,rt0,rt3,rt0,rt1,rt407,rt408,(183736162,1420337),(113485567,2375916),rt702,rt703] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt57,rt57,rt57,rt35,rt35,rt35,rt57,rt35,rt35,rt35,rt57,rt35,rt409,(104811255,2582869),(105643651,2563009),rt702,rt703]]
private theorem success : checkAll pk2_29_29_25_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25894988491326808,44365984202264136,39721980162067648,51950651187203576,34554652203730044,48275338342304296,46482334872368488,53960696325141344⟩,⟨25894988259662108,40967804056485856,35297342595765876,46906306205531360,31693870209932132,44170897901603328,40231360625435696,49244536130048640⟩,⟨13166252295399930,31900431624111196,31978864443517720,39307476482794312,28566630362292904,37250657605801616,35401850334789424,41761853666291664⟩,⟨13166248930320962,29961276363604224,31879660707913032,38548897485579696,25480723725846384,36351781245341928,35401846969710456,41103534166899312⟩,⟨10378259986855300,27824918384411448,30178437259310544,36802770698847576,22965718924806340,34239977520735716,34058954599188064,39571844017721008⟩,⟨10378259075913876,27824917473470024,26218400893878076,35007199325018924,21535324952734116,33510992617030172,31201453637518912,38107939070750296⟩,⟨7877983313455465,24578113559543192,26218396636895552,33371611503496732,20677084859073112,30766623552413316,30818137631025552,36557182884157680⟩,⟨7877982797009461,24578113043097188,23925844455019536,32272423744056536,19610492547158968,30250913869894804,29081783762830036,35536617558978036⟩,⟨2420092624358099,23401818170518496,21633287831094988,30962984849202012,15012151116309212,28817241276654136,26558190169287676,33960061896772712⟩,⟨2420091967256227,21037679423708412,21633287173993116,29911750725271180,15012150459207340,27261737502893680,26558189512185804,33126047523897876⟩,⟨2420091824969499,21037679281421684,21633287031706388,29911750582984452,15012150316920612,27261737360606952,26558189369899076,33126047381611148⟩,⟨1763135472139404,18732640475329024,21633282863079240,28886793784199064,15010357256353462,25745117653237684,26558185201271928,32312879840105364⟩,⟨1763134468538700,18732639471728320,18321590627655228,25480337505893224,14029080565033198,25225673895717824,24165993941725828,30920191219465716⟩,⟨1763134054446648,8020664860541753,11698207749916564,18243632282161636,9122701712343346,17098928357085808,16746020006140658,22387186294959556⟩,⟨6615777084,5844137846223786,5276965618940902,11121096849387602,6512562204287528,12423747044417688,11789521207451346,17700706047581502⟩]
private theorem credit : claim92 pk2_29_29_25_0 mn introIndices startCap (flat92 55156745482700160) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_25_0 lg 55156745482700160 ≤ 95003805507943399 := by decide +kernel
theorem cert : Cert pk2_29_29_25_0 vx1 95003805507943399 := approve _ lg mn tickets _ success 55156745482700160 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_29_25_0 95003805507943399 ≤ 98610162404696098 := by decide +kernel
end pk2_29_29_25_0_v
namespace pk2_29_29_28_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![858389821530,36075768668,12952069680,0],
vx0,
![0,105328359122,467977469,0],
![0,0,0,1466105562],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,557522554213,267293517,146191221],
![7342357999136,0,123546988055,1928637649],
![0,332749395,497693027,0],
![33804119729130,739699483684,50204707544,0],
vx36] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx9
  | some i => match i.val with
    | 1 => ![339162332107,51041092863,8669967027,546762934]
    | 3 => ![693339279802,59411799342,14014070269,259534836]
    | 4 => ![594651716802,55292408863,12524991394,305435323]
    | 5 => vx3
    | 7 => vx3
    | 9 => ![1387678259926,118380345744,21126235757,669985324]
    | 10 => vx3
    | 12 => ![1411822016453,118836372446,21497582523,658446579]
    | 13 => vx3
    | 15 => ![1501512495453,121000168540,22919300516,615585924]
    | 16 => ![1955037902453,135334493252,29585367329,462496920]
    | 17 => vx3
    | 18 => ![1377991248154,118197380104,20950723077,674614594]
    | 23 => vx9
    | 24 => vx9
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(224634500,1138638),rt0,rt0,rt879,rt704,rt426,rt880,rt427,rt1,rt5,rt705,rt1,rt3,rt2,rt3,rt5,rt945,rt1,rt0,rt706,rt707,(163776082,1606729),(101157122,2684361),rt699,rt700] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt117,rt117,rt117,rt44,rt44,rt44,rt117,rt44,rt44,rt44,rt117,rt44,rt44,rt701,rt701,rt699,rt700],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt1,rt2,rt3,rt2,rt3,rt428,rt1,rt429,rt3,rt0,rt3,rt2,rt1,rt2,rt0,rt5,rt3,rt3,rt1,rt946,rt947,(170260701,1532630),(105162380,2574491),rt948,rt949] [rt34,rt34,rt34,rt34,rt34,rt34,rt34,rt34,rt175,rt175,rt175,rt101,rt101,rt101,rt175,rt101,rt101,rt101,rt175,rt101,rt950,rt951,rt951,rt948,rt949],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt1,rt624,rt1,rt708,rt881,rt430,rt431,rt432,rt2,rt0,(146942226,1799097),rt1,rt3,rt1,rt0,rt5,rt0,rt0,rt1,(67074775,4116511),(35424989,7912044),(168453829,1553277),(104046356,2601118),rt952,rt953] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt259,rt259,rt259,rt147,rt147,rt147,rt259,rt147,rt147,rt147,rt259,rt147,(58092199,4771293),rt954,rt954,rt952,rt953],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt6,rt0,rt3,rt0,rt3,rt3,rt0,rt62,rt6,rt3,rt3,rt2,rt5,rt0,rt5,rt11,rt6,rt6,rt11,rt260,rt261,rt955,rt342,rt156,rt157] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt37,rt37,rt37,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt37,rt14,rt262,rt158,rt158,rt156,rt157],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt1,rt102,rt882,rt62,rt3,rt0,rt625,rt2,rt1,rt1,rt1,rt1,rt3,rt1,rt0,rt260,rt261,rt955,rt342,rt156,rt157] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt37,rt37,rt37,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt37,rt14,rt262,rt158,rt158,rt156,rt157],
quote90 11937 118379564233 4841453720 169229049 1544419 0 0 0 0 0 0 [rt1,rt0,rt0,rt2,rt2,(213396259,1202141),rt1,(130408811,2048227),rt1,rt3,(178073586,1467266),rt3,rt1,rt3,rt2,rt3,(227278139,1123699),rt0,rt0,(81285325,3371524),(42818133,6523620),(175554322,1488144),(108432012,2496484),rt956,rt957] [rt118,rt118,rt118,rt118,rt118,rt118,rt118,rt118,rt276,rt276,rt276,rt119,rt119,rt119,rt276,rt119,rt119,rt119,rt3,rt119,rt119,rt958,rt958,rt956,rt957],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt6,rt5,rt5,rt5,rt3,rt102,rt3,rt62,rt3,rt5,rt625,rt5,rt1,rt1,rt0,rt3,rt3,rt3,rt1,rt260,rt261,rt0,rt342,rt156,rt157] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt37,rt6,rt37,rt14,rt14,rt14,rt6,rt14,rt14,rt14,rt5,rt14,rt262,rt158,rt158,rt156,rt157],
quote90 11937 118835590547 4635013647 172173387 1516164 0 0 0 0 0 0 [rt0,rt1,rt1,rt1,rt5,(217147235,1180945),rt2,(132701074,2013687),rt0,rt0,(179987744,1451402),rt0,rt2,rt0,rt0,rt0,rt3,(288575385,858245),rt1,(82159082,3335866),(43278396,6452821),(175996367,1484481),(108705043,2489970),rt959,rt960] [rt120,rt120,rt120,rt120,rt120,rt120,rt120,rt120,rt410,rt410,rt3,rt121,rt121,rt121,rt410,rt121,rt121,rt121,rt410,rt121,rt121,rt961,rt961,rt959,rt960],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt5,rt1,rt0,rt3,rt1,rt0,rt0,rt62,rt11,rt0,rt6,rt5,rt3,rt6,rt5,rt54,rt6,rt0,rt3,rt260,rt261,rt3,rt342,rt156,rt157] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt37,rt37,rt37,rt14,rt14,rt14,rt5,rt14,rt14,rt14,rt37,rt14,rt262,rt158,rt158,rt156,rt157],
quote90 11937 120999382439 4485854084 183111263 1425516 0 0 0 0 0 0 [rt6,rt5,rt3,rt1,rt1,rt1,rt0,(141477112,1881447),rt0,rt3,rt3,rt3,rt5,rt3,rt3,rt3,rt9,rt3,rt9,(85504301,3199348),(44988221,6202676),(177638510,1470871),(109719321,2465771),rt962,rt963] [rt185,rt185,rt185,rt185,rt185,rt185,rt185,rt185,rt626,rt3,rt626,rt186,rt186,rt186,rt626,rt186,rt186,rt186,rt626,rt186,rt186,rt964,rt964,rt962,rt963],
quote90 11937 135333703000 978254713 202924386 1261313 0 0 0 0 0 0 [rt8,rt2,rt1,rt2,rt8,rt0,rt2,(182625670,1429540),rt1,rt0,rt3,rt8,rt1,rt2,rt5,rt3,rt1,rt0,rt0,(101189163,2683431),(53634045,5181360),(185942098,1402055),(114848074,2343409),rt965,rt966] [rt122,rt122,rt122,rt122,rt122,rt122,rt122,rt122,rt277,rt0,rt277,rt148,rt148,rt148,rt277,rt148,rt148,rt148,rt277,rt148,(87952592,3105493),(106593993,2540336),(106912008,2532748),rt965,rt966],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt3,rt3,rt1,rt3,rt0,rt102,rt3,rt62,rt3,rt1,rt6,rt0,rt1,rt3,rt5,rt9,rt3,rt5,rt0,rt260,rt261,rt0,rt342,rt156,rt157] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt37,rt37,rt37,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt37,rt14,rt262,rt158,rt158,rt156,rt157],
quote90 11937 118196593380 5249519863 168047697 1557918 0 0 0 0 0 0 [rt3,rt1,rt1,rt1,rt2,(211623404,1212158),rt2,(129325399,2064552),rt1,rt2,rt0,rt1,rt1,rt3,rt1,rt0,rt0,rt1,rt1,(80872354,3388377),(42633462,6552027),(175376962,1489614),(108322464,2499098),rt967,rt968] [rt187,rt187,rt187,rt187,rt187,rt187,rt187,rt187,rt343,rt343,rt343,rt149,rt149,rt149,rt343,rt149,rt149,rt149,rt343,rt149,(69913121,3940145),rt969,rt969,rt967,rt968],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,rt2,rt188,rt0,rt123,rt0,rt0,rt3,rt2,rt0,rt2,rt5,rt0,rt0,rt0,rt1,rt411,rt412,rt709,rt710,rt299,rt300] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt53,rt53,rt53,rt36,rt36,rt36,rt53,rt36,rt36,rt36,rt53,rt36,rt413,rt711,rt712,rt299,rt300],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt1,rt2,rt2,rt2,rt713,rt0,rt2,rt123,rt1,rt2,(191915909,1352547),rt1,rt1,rt0,rt5,rt0,rt3,rt0,rt0,rt411,rt412,rt709,rt710,rt299,rt300] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt53,rt53,rt53,rt36,rt36,rt36,rt53,rt36,rt36,rt36,rt53,rt36,rt413,rt711,rt712,rt299,rt300],
quote90 11937 122988577743 3282310445 192451227 1348110 0 0 0 0 0 0 [rt5,rt1,rt0,rt1,rt2,rt188,rt2,rt123,rt1,rt1,rt0,rt1,rt0,rt1,rt0,rt5,rt3,rt5,rt1,rt411,rt412,rt709,rt710,rt299,rt300] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt53,rt53,rt53,rt36,rt36,rt36,rt53,rt36,rt36,rt36,rt53,rt36,rt413,rt711,rt712,rt299,rt300]]
private theorem success : checkAll pk2_29_29_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22954308685002544,41425304395939872,36781300355743384,49009971380879312,31613972397405784,45334658535980040,43541655066044232,51020016518817080⟩,⟨22954308176013528,38027123972837288,32356662512117300,43965626121882784,28753190126283616,41230217817954760,37290680541787128,46303856046400056⟩,⟨21264043796494940,29749826827659840,29038184040280092,36366796079556688,26619045445496904,34383024320643912,32461169931551804,38821173263054048⟩,⟨13977961170418560,28871471184889944,29038181377929020,35608217785069972,24819996914051904,33579381739637272,32461167269200732,38162854466389584⟩,⟨11511641776182008,26976990540481420,27669067596055492,34063813698582240,22650125072037884,31905152965224944,31336947061500372,36687413819795640⟩,⟨11511641526746204,26976990291045616,24437582182644992,32646448817526272,21384388084436640,31345134258431920,29012991478771284,35380448606045768⟩,⟨9056261364270434,24098906884214564,24437579375448132,31118786972896356,20503963000142524,29076638980350188,28661034110333940,33958802622729516⟩,⟨9056260550862226,24098906070806356,22514913810642712,30241301148402920,19549987050411636,28661827158930680,27214192275026044,33089595503555492⟩,⟨4089257615689887,23454931610698972,20592245966612376,29170500271614116,15380942481231468,27550815699010320,25043276560895268,31745219325294236⟩,⟨4089255459781415,21272881680704972,20592243810703904,28203934250353340,15380940325322996,26179560222788740,25043274404986796,30990068688890104⟩,⟨4089255003372407,21272881224295964,20592243354294896,28203933793944332,15380939868913988,26179559766379732,25043273948577788,30990068232481096⟩,⟨3829170722268120,19145381749073848,20374088423442652,27261531129737108,15380936973425264,24842584883585720,25043271053089064,30253795568509104⟩,⟨3829167194236436,19145378221042164,17616598611881880,24562469218051872,14525247056418976,24420566308553160,23002042963639476,29096880070417696⟩,⟨2535460161705568,12874610208885800,6731387610134018,18181057127813024,10246814657465856,17371376910387802,16607444724300144,21737586652784560⟩,⟨4292956838,5844026321594276,5280046148128365,11124068176765802,6512175103294778,12423250728205880,11792216958466304,17703292583377406⟩]
private theorem credit : claim92 pk2_29_29_28_0 mn introIndices startCap (flat92 52216060852929112) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_28_0 lg 52216060852929112 ≤ 89828016786899304 := by decide +kernel
theorem cert : Cert pk2_29_29_28_0 vx1 89828016786899304 := approve _ lg mn tickets _ success 52216060852929112 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_29_28_0 89828016786899304 ≤ 93616184943507371 := by decide +kernel
end pk2_29_29_28_0_v
namespace pk2_29_29_29_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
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
![0,557522554213,267293517,146191221],
![7342357999136,0,123546988055,1928637649],
![0,332749395,50702400571,0],
![33804119729130,739699483684,0,0],
vx36] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx9
  | some i => match i.val with
    | 1 => ![339162332107,51041092863,8669967027,546762934]
    | 3 => ![693339279802,59411799342,14014070269,259534836]
    | 4 => ![594651716802,55292408863,12524991394,305435323]
    | 5 => vx3
    | 7 => vx3
    | 9 => ![1387678259926,118380345744,21126235754,669985324]
    | 10 => vx3
    | 12 => ![1411822016453,118836372446,21497582523,658446579]
    | 13 => vx3
    | 15 => ![1501512495453,121000168540,22919300516,615585924]
    | 16 => ![1955037902453,135334493252,29585367078,462496920]
    | 17 => vx3
    | 18 => ![1377991248154,118197380104,20950723077,674614594]
    | 23 => vx9
    | 24 => vx9
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(224634500,1138638),rt0,rt3,rt879,rt704,rt426,rt880,rt427,rt3,rt0,rt705,rt2,rt0,rt1,rt0,rt3,rt945,rt0,rt3,rt706,rt707,(163776082,1606729),(101157122,2684361),rt699,rt700] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt117,rt117,rt117,rt44,rt44,rt44,rt117,rt44,rt44,rt44,rt117,rt44,rt44,rt701,rt701,rt699,rt700],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt0,rt2,rt0,rt2,rt0,rt428,rt0,rt429,rt3,rt0,(154617890,1711377),rt2,rt1,rt2,rt0,rt1,rt0,(247899752,1007175),rt1,rt946,rt947,(170260701,1532630),(105162380,2574491),rt948,rt949] [rt34,rt34,rt34,rt34,rt34,rt34,rt34,rt34,rt175,rt175,rt175,rt101,rt101,rt101,rt175,rt101,rt101,rt101,rt175,rt101,rt950,rt951,rt951,rt948,rt949],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt2,rt624,rt1,rt708,rt881,rt430,rt431,rt432,rt3,rt3,(146942226,1799097),rt2,rt0,rt1,rt0,rt3,rt3,rt0,rt3,(67074775,4116511),(35424989,7912044),(168453829,1553277),(104046356,2601118),rt952,rt953] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt259,rt259,rt259,rt147,rt147,rt147,rt259,rt147,rt147,rt147,rt259,rt147,(58092199,4771293),rt954,rt954,rt952,rt953],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt5,rt1,rt0,rt0,rt5,rt0,rt1,rt62,rt5,rt0,rt3,rt0,rt6,rt0,rt5,rt11,rt5,rt5,rt3,rt260,rt261,rt955,rt342,rt156,rt157] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt37,rt37,rt37,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt37,rt14,rt262,rt158,rt158,rt156,rt157],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt5,rt2,rt2,rt0,(267617427,931932),rt102,rt1,rt62,rt3,rt0,rt625,rt2,rt5,rt0,rt0,rt0,rt0,rt3,rt0,rt260,rt261,rt955,rt342,rt156,rt157] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt37,rt37,rt37,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt37,rt14,rt262,rt158,rt158,rt156,rt157],
quote90 11937 118379564233 4841453720 169229049 1544419 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt2,rt1,rt2,(130408811,2048227),rt3,rt3,rt0,rt0,rt5,rt1,rt1,rt3,(227278139,1123699),rt3,rt1,(81285325,3371524),(42818133,6523620),(175554322,1488144),(108432012,2496484),rt956,rt957] [rt118,rt118,rt118,rt118,rt118,rt118,rt118,rt118,rt276,rt276,rt276,rt119,rt119,rt119,rt276,rt119,rt119,rt119,rt276,rt119,rt119,rt958,rt958,rt956,rt957],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt3,rt0,rt5,rt3,rt0,rt102,rt0,rt62,rt1,rt3,rt625,rt6,rt3,rt3,rt3,rt5,rt0,rt0,rt1,rt260,rt261,rt3,rt342,rt156,rt157] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt37,rt9,rt5,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt5,rt14,rt262,rt158,rt158,rt156,rt157],
quote90 11937 118835590547 4635013647 172173387 1516164 0 0 0 0 0 0 [rt1,rt2,rt2,rt2,rt0,(217147235,1180945),rt1,(132701074,2013687),rt0,rt0,rt0,rt5,rt2,rt0,rt3,rt1,rt0,rt2,rt0,(82159082,3335866),(43278396,6452821),(175996367,1484481),(108705043,2489970),rt959,rt960] [rt120,rt120,rt120,rt120,rt120,rt120,rt120,rt120,rt5,rt3,rt410,rt121,rt121,rt121,rt5,rt121,rt121,rt121,rt410,rt121,rt121,rt961,rt961,rt959,rt960],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt5,rt5,rt0,rt0,rt0,rt102,rt1,rt62,rt6,rt1,rt9,rt6,rt5,rt3,rt1,rt3,rt3,rt0,rt3,rt260,rt261,rt3,rt342,rt156,rt157] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt37,rt37,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt37,rt14,rt262,rt158,rt158,rt156,rt157],
quote90 11937 120999382439 4485854084 183111263 1425516 0 0 0 0 0 0 [rt3,rt0,rt3,rt0,rt1,rt0,rt5,(141477112,1881447),rt3,rt0,rt0,rt1,rt3,rt1,rt5,rt2,rt11,rt3,rt11,(85504301,3199348),(44988221,6202676),(177638510,1470871),(109719321,2465771),rt962,rt963] [rt185,rt185,rt185,rt185,rt185,rt185,rt185,rt185,rt626,rt3,rt3,rt186,rt186,rt186,rt626,rt186,rt186,rt186,rt626,rt186,rt186,rt964,rt964,rt962,rt963],
quote90 11937 135333703000 978254713 238419233 1060745 0 0 0 0 0 0 [rt1,rt0,rt1,rt2,rt1,rt2,rt8,(182625670,1429540),rt0,rt3,rt0,rt1,rt3,rt2,rt3,rt0,rt3,rt3,rt0,(101189163,2683431),(53634045,5181360),(185942098,1402055),(114848074,2343409),rt965,rt966] [rt122,rt122,rt122,rt122,rt122,rt122,rt122,rt122,rt277,rt277,rt277,rt148,rt148,rt148,rt277,rt148,rt148,rt148,rt277,rt148,(87952592,3105493),(106593993,2540336),(106912008,2532748),rt965,rt966],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt0,rt1,rt3,rt0,rt0,rt102,rt1,rt62,rt3,rt0,rt9,rt3,rt5,rt1,rt3,rt6,rt1,rt0,rt0,rt260,rt261,rt0,rt342,rt156,rt157] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt37,rt37,rt37,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt37,rt14,rt262,rt158,rt158,rt156,rt157],
quote90 11937 118196593380 5249519863 168047697 1557918 0 0 0 0 0 0 [rt1,rt2,rt5,rt2,rt1,(211623404,1212158),rt1,(129325399,2064552),rt1,rt2,rt3,rt0,rt0,rt3,rt2,rt0,rt1,rt5,rt1,(80872354,3388377),(42633462,6552027),(175376962,1489614),(108322464,2499098),rt967,rt968] [rt187,rt187,rt187,rt187,rt187,rt187,rt187,rt187,rt343,rt343,rt343,rt149,rt149,rt149,rt343,rt149,rt149,rt149,rt343,rt149,(69913121,3940145),rt969,rt969,rt967,rt968],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt1,rt2,rt2,rt2,rt713,rt188,rt1,rt123,rt5,rt1,(191915909,1352547),rt1,rt0,rt2,rt0,rt1,rt5,rt0,rt1,rt411,rt412,rt709,rt710,rt299,rt300] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt53,rt53,rt53,rt36,rt36,rt36,rt53,rt36,rt36,rt36,rt53,rt36,rt413,rt711,rt712,rt299,rt300],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt713,rt1,rt2,rt123,rt3,rt1,rt0,rt0,rt5,rt0,rt5,rt0,rt1,rt1,rt0,rt411,rt412,rt709,rt710,rt299,rt300] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt53,rt53,rt53,rt36,rt36,rt36,rt53,rt36,rt36,rt36,rt53,rt36,rt413,rt711,rt712,rt299,rt300],
quote90 11937 122988577743 2224356382 192451227 1348110 0 0 0 0 0 0 [rt0,rt1,rt3,rt2,rt2,rt188,(297645534,826355),rt123,rt5,rt1,rt0,rt2,rt3,rt2,rt0,rt0,rt0,rt1,rt3,rt411,rt412,rt709,rt710,rt299,rt300] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt53,rt53,rt53,rt36,rt36,rt36,rt53,rt36,rt36,rt36,rt53,rt36,rt413,rt711,rt712,rt299,rt300]]
private theorem success : checkAll pk2_29_29_29_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20967689091400116,39438684802337440,34794680762140956,47023351787276880,29627352803803356,43348038942377616,41555035472441792,49033396925214640⟩,⟨20967688582411100,36040504379234848,30370042918514876,41979006528280352,26766570532681168,39243598224352336,35304060948184704,44317236452797632⟩,⟨11991344239167188,28604457171160716,27051564446677660,34380176485954252,24632425851894456,32396404727041480,30474550337949388,36834553669451608⟩,⟨11991341576816124,26884851591287520,27051561784326596,33621598191467544,22833377320449472,31592762146034848,30474547675598324,36176234872787160⟩,⟨9525022182579582,24990370946879000,25682448002453072,32077194104979820,20663505478435460,29918533371622516,29350327467897960,34700794226193220⟩,⟨9525021933227986,24990370697527404,22450962589126776,30659829224008056,19397768490918424,29358514664913700,27026371885253104,33393829012527552⟩,⟨7069641770752220,22112287290696348,22450959781929920,29132167379378148,18517343406624308,27090019386831980,26674414516815764,31972183029211312⟩,⟨7069640957344020,22112286477288148,20528294217124508,28254681554884720,17563367456893430,26675207565412480,25227572681507864,31102975910037288⟩,⟨2102638022171682,21468312017180768,18605626373094168,27183880678095900,13394322887713264,25564196105492116,23056656967377084,29758599731776032⟩,⟨2102635866263214,19286262087186768,18605624217185700,26217314656835124,13394320731804796,24192940629270536,23056654811468616,29003449095371908⟩,⟨2102635421029482,19286261641953036,18605623771951968,26217314211601392,13394320286571064,24192940184036804,23056654366234884,29003448650138176⟩,⟨1842551139925201,17158762166730918,18387468841099732,25274911547394168,13394317391082340,22855965301242800,23056651470746160,28267175986166184⟩,⟨1842547611893517,17158758638699234,15629979029538960,22575849635708964,12538627474076050,22433946726210236,21015423381296564,27110260488074776⟩,⟨1842547157813421,7597393838351813,10115006008400686,16194437545470104,8260195075122941,15384757328044882,14620825141957230,19750967070441648⟩,⟨3636295798,5590385148203803,4440766104141626,10031147616049630,5618475733798810,11275910841980478,10059238201644638,15716673309826306⟩]
private theorem credit : claim92 pk2_29_29_29_0 mn introIndices startCap (flat92 50229441259326688) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_29_0 lg 50229441259326688 ≤ 87841397193296880 := by decide +kernel
theorem cert : Cert pk2_29_29_29_0 vx1 87841397193296880 := approve _ lg mn tickets _ success 50229441259326688 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_29_29_0 87841397193296880 ≤ 91447754090049579 := by decide +kernel
end pk2_29_29_29_0_v
namespace pk2_29_29_4_0_v
private def lg : Ledger := ⟨vx1,![405211970650,72710841571,2561760545,719101610],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1174100839771,46243939965,16430796143,0],
vx0,
![447791531592,135971599758,0,0],
![0,0,0,1242687393],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,640118654716,0,1697033715],
![11721002441703,0,149137358475,0],
vx0,
![30506618134902,475533952648,30962751827,0],
![22856032845580,141090767994,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx39
  | some i => match i.val with
    | 1 => ![339162323400,51041105712,8669967150,546762934]
    | 3 => ![693339279802,59411799342,14014070244,259534836]
    | 4 => ![594651716802,55292408863,12524991376,305435323]
    | 5 => vx11
    | 7 => vx11
    | 9 => ![1378996702452,118216373120,22092385632,669607614]
    | 10 => vx11
    | 12 => vx40
    | 13 => vx11
    | 15 => ![1501512164383,121048412675,22932212720,612627364]
    | 16 => ![1956567858452,135393372024,29522269593,489509318]
    | 17 => vx11
    | 18 => ![1383724224122,118305673662,20878747870,667135400]
    | 23 => vx39
    | 24 => vx39
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,(181156843,1441713),rt3,rt3,rt704,rt426,rt880,rt427,rt0,rt1,(142590291,1864673),rt0,rt1,rt0,(228615860,1116140),rt1,(181990250,1434806),rt3,(244801041,1024684),(65088245,4244088),(45109551,6185491),rt1,(159307787,1657787),rt714,rt970] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt344,rt344,rt344,rt189,rt189,rt189,rt344,rt189,rt189,rt189,rt344,rt189,rt189,rt971,rt971,rt714,rt970],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt0,rt1,rt0,rt2,rt0,rt428,rt1,rt429,rt0,rt0,(170137215,1534041),rt1,rt0,rt1,rt0,rt0,rt3,rt0,rt0,(77662605,3537612),(51861436,5362591),rt2,(163313045,1612020),rt972,rt973] [rt34,rt34,rt34,rt34,rt34,rt34,rt34,rt34,rt345,rt345,rt345,rt190,rt190,rt190,rt345,rt190,rt190,rt190,rt345,rt190,rt190,rt974,rt974,rt972,rt973],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt2,rt624,rt2,rt708,rt1,rt430,rt431,rt432,rt1,rt3,(162461550,1621749),rt2,rt0,rt2,rt0,rt0,rt0,rt1,rt5,(74158890,3708230),(49980094,5567638),rt2,(162197021,1624772),rt975,rt976] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt346,rt346,rt346,rt191,rt191,rt191,rt346,rt191,rt191,rt191,rt346,rt191,rt191,rt977,rt977,rt975,rt976],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt6,rt0,rt5,rt1,rt0,rt102,rt5,rt62,rt9,rt3,rt3,rt1,rt6,rt1,rt6,rt9,rt9,rt3,rt5,rt347,rt348,rt3,rt349,rt176,rt159] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt98,rt98,rt3,rt26,rt26,rt26,rt3,rt26,rt26,rt26,rt98,rt26,rt26,rt160,rt160,rt176,rt159],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt0,rt2,rt3,(296001089,832137),rt2,rt102,rt882,rt62,rt0,rt3,rt3,rt2,rt0,rt1,rt0,rt1,rt3,rt2,rt0,rt347,rt348,rt2,rt349,rt176,rt159] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt98,rt98,rt98,rt26,rt26,rt26,rt98,rt26,rt26,rt26,rt98,rt26,rt26,rt160,rt160,rt176,rt159],
quote90 11937 118215582560 4847433622 168170300 1556517 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,rt2,(223155349,1146996),rt1,(136372699,1958361),rt0,rt3,rt0,rt0,rt0,rt3,rt1,rt0,rt1,rt0,rt1,(90642734,3012261),(57207732,4849369),rt1,(166484498,1575780),rt978,rt979] [rt192,rt192,rt192,rt192,rt192,rt192,rt192,rt192,rt0,rt0,rt0,rt193,rt193,rt193,rt0,rt193,rt193,rt193,rt3,rt193,rt193,rt980,rt980,rt978,rt979],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt3,rt3,rt3,rt1,rt3,rt102,rt3,rt62,rt0,rt5,rt0,rt6,rt3,rt1,rt3,rt1,(236624117,1070889),rt3,rt1,rt347,rt348,rt0,rt349,rt176,rt159] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt6,rt5,rt26,rt26,rt26,rt5,rt26,rt26,rt26,rt5,rt26,rt26,rt160,rt160,rt176,rt159],
quote90 11937 118872510904 4633610532 172411763 1514188 0 0 0 0 0 0 [rt1,rt2,rt2,rt2,rt3,(215476716,1190385),rt1,rt883,rt3,rt3,(194654587,1329850),rt0,rt2,rt1,rt3,rt1,rt3,rt1,rt0,(88854064,3074251),(57870764,4790840),rt1,(166877812,1571286),rt981,rt982] [rt63,rt63,rt63,rt63,rt63,rt63,rt63,rt63,rt627,rt3,rt627,rt194,rt194,rt194,rt627,rt194,rt194,rt194,rt627,rt194,rt194,rt983,rt983,rt981,rt982],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt5,rt0,rt0,rt0,rt0,rt5,rt0,rt62,rt5,rt2,rt5,rt6,rt1,rt6,rt1,rt5,rt0,rt3,rt0,rt347,rt348,rt3,rt349,rt176,rt159] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt98,rt5,rt98,rt26,rt26,rt26,rt98,rt26,rt26,rt26,rt3,rt26,rt26,rt160,rt160,rt176,rt159],
quote90 11937 121047567149 4483997218 183111237 1425516 0 0 0 0 0 0 [rt9,rt0,rt5,rt1,rt0,rt0,rt1,(141556816,1880246),rt0,rt0,rt0,rt5,rt11,rt5,rt5,rt0,rt5,rt9,rt3,(92618798,2943776),(59543321,4653899),rt1,(167869983,1559948),rt984,rt985] [rt195,rt195,rt195,rt195,rt195,rt195,rt195,rt195,rt0,rt986,rt986,rt196,rt196,rt196,rt986,rt196,rt196,rt196,rt986,rt196,rt196,rt987,rt987,rt984,rt985],
quote90 11937 135392576966 974743156 202924386 1261313 0 0 0 0 0 0 [rt1,rt8,rt1,rt2,rt2,rt2,rt2,rt884,rt0,rt0,rt5,rt8,rt0,rt2,rt1,rt1,rt1,rt1,rt1,(108124814,2503813),(68218319,4045288),rt2,(173016042,1509180),rt988,rt989] [rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt1,rt0,rt885,rt197,rt197,rt197,rt885,rt197,rt197,rt197,rt885,rt197,rt197,rt990,rt990,rt988,rt989],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt0,rt1,rt1,rt2,rt3,rt102,rt1,rt62,rt5,rt0,rt6,rt5,rt0,rt1,rt1,rt5,rt0,rt1,rt5,rt347,rt348,rt3,rt349,rt176,rt159] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt98,rt3,rt3,rt26,rt26,rt26,rt98,rt26,rt26,rt26,rt98,rt26,rt26,rt160,rt160,rt176,rt159],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt3,rt1,rt0,rt2,rt2,rt991,rt1,rt992,rt3,rt8,(192317199,1349221),rt0,rt0,rt0,rt2,rt0,rt0,rt0,rt1,(87787116,3111228),(57297859,4841413),rt1,(166537962,1575169),(134658798,1984187),(138674683,1923674)] [rt82,rt82,rt82,rt82,rt82,rt82,rt82,rt82,rt886,rt886,rt886,rt433,rt433,rt433,rt886,rt433,rt433,rt433,rt886,rt433,rt433,(118098276,2279454),(118098276,2279454),(134658798,1984187),(138674683,1923674)],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt1,rt1,rt2,rt1,rt2,rt1,rt2,rt123,rt3,rt1,rt3,rt8,rt3,rt2,rt0,rt5,rt3,rt0,rt3,rt715,rt716,rt1,rt717,rt301,rt302] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt99,rt99,rt99,rt45,rt45,rt45,rt99,rt45,rt45,rt45,rt99,rt45,rt45,rt303,rt303,rt301,rt302],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt8,rt8,rt2,rt8,rt713,rt188,rt2,rt123,rt0,rt2,rt3,rt8,rt0,rt0,rt1,rt0,rt3,rt0,rt0,rt715,rt716,rt2,rt717,rt301,rt302] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt99,rt99,rt99,rt45,rt45,rt45,rt99,rt45,rt45,rt45,rt99,rt45,rt45,rt303,rt303,rt301,rt302],
quote90 11937 122988577743 3282310445 192451227 1348110 0 0 0 0 0 0 [rt3,rt2,rt3,rt2,rt2,rt188,rt1,rt123,rt0,rt5,rt0,rt2,rt3,rt2,rt3,rt3,rt3,rt3,rt0,rt715,rt716,rt2,rt717,rt301,rt302] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt99,rt99,rt99,rt45,rt45,rt45,rt99,rt45,rt45,rt45,rt99,rt45,rt45,rt303,rt303,rt301,rt302]]
private theorem success : checkAll pk2_29_29_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22954400312378004,41425396023315328,36781391983118848,49010063008254768,31614064024781240,45334750163355504,43541746693419680,51020108146192544⟩,⟨22954399811772184,38027215608595944,32356754147875952,43965717757641440,28753281762042208,41230309453713416,37290772177545784,46303947682158712⟩,⟨13978055470128834,30591168402122352,29038275677639308,36366887716915904,26619137082856056,34383115958003112,32461261568911052,38821264900413256⟩,⟨13978035153462410,28871545167933788,29038255360972884,35608291768113840,24820070897095756,33579455722681112,32461241252244628,38162928449433440⟩,⟨11511696983500758,26977045747800156,27669122803374240,34063868905900992,22650180279356632,31905208172543672,31337002268819148,36687469027114384⟩,⟨11511696160322722,26977044924622120,24437636816221508,32646503451102788,21384442718013152,31345188892008416,29013046112347820,35380503239622268⟩,⟨9056297485615504,24098943005559636,24437615496793216,31118823094241432,20503999121487592,29076675101695252,28661070231679040,33958838744074592⟩,⟨9056296726232632,24098942246176764,22514949986013132,30241337323773332,19550023225782044,28661863334301080,27214228450396476,33089631678925892⟩,⟨4089272801024907,23454946796033992,20592261151947412,29170515456949144,15380957666566488,27550830884345340,25043291746230316,31745234510629256⟩,⟨4089271491928887,21272897712852444,20592259842851392,28203950282500816,15380956357470468,26179576254936212,25043290437134296,30990084721037580⟩,⟨4089271336805643,21272897557729200,20592259687728148,28203950127377572,15380956202347224,26179576099812968,25043290282011052,30990084565914336⟩,⟨3829168039272614,19145379066078336,20374085740447144,27261528446741604,15380934290429752,24842582200590208,25043268370093580,30253792885513600⟩,⟨3829166075074522,19145377101880244,17616597492719966,24562468098889988,14525245937257058,24420565189391240,23002041844477576,29096878951255780⟩,⟨3694675952,10631048810122728,12101624506418286,18181056043487712,10246813573140544,17371375826062484,16607443639974838,21737585568459252⟩,⟨3525633876,5844025554271314,5280045380805403,11124067409442840,6512174335971816,12423249960882918,11792216191143342,17703291816054444⟩]
private theorem credit : claim92 pk2_29_29_4_0 mn introIndices startCap (flat92 52216155311732256) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_4_0 lg 52216155311732256 ≤ 92200058765163365 := by decide +kernel
theorem cert : Cert pk2_29_29_4_0 vx1 92200058765163365 := approve _ lg mn tickets _ success 52216155311732256 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_29_4_0 92200058765163365 ≤ 95988226921771432 := by decide +kernel
end pk2_29_29_4_0_v
namespace pk2_29_29_5_0_v
private def lg : Ledger := ⟨vx1,![405211970650,72710841571,2561760545,719101610],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1621892371362,46243939965,16430796142,0],
![0,292466696,0,0],
![0,135679133063,0,0],
![0,0,0,1242687393],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,67848463149,0,0],
![11721002441703,572270191568,149137358476,1697033715],
vx0,
![30506618134902,616624720642,30962751827,0],
![22856032845581,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx41
  | some i => match i.val with
    | 1 => ![339162323400,51041121340,8669967151,546762934]
    | 3 => ![693339279802,59411799342,14014070245,259534836]
    | 4 => ![594651716802,55292408863,12524991377,305435323]
    | 5 => vx12
    | 7 => vx12
    | 9 => ![1378996702452,118216373120,22092385648,669607614]
    | 10 => vx12
    | 12 => vx40
    | 13 => vx12
    | 15 => ![1501512164384,121048412673,22932212721,612627364]
    | 16 => ![1956567858452,135393372024,29522269594,489509318]
    | 17 => vx12
    | 18 => ![1389212939452,118202364993,20796162721,669997464]
    | 23 => vx41
    | 24 => vx41
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt0,rt5,rt879,rt3,rt426,rt880,rt427,rt1,rt2,rt5,rt1,(236431767,1071976),rt0,(228615860,1116140),rt3,rt0,rt0,(244801041,1024684),(65088245,4244088),(45109551,6185491),rt2,(159307787,1657787),rt714,rt970] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt344,rt344,rt344,rt189,rt189,rt189,rt344,rt189,rt189,rt189,rt344,rt189,rt189,rt971,rt971,rt714,rt970],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt0,(267352056,932865),rt1,rt2,rt3,rt428,rt5,rt429,rt0,rt3,(170137215,1534041),rt2,rt0,rt1,rt5,rt0,rt3,rt0,rt1,(77662605,3537612),(51861436,5362591),(264408179,943216),(163313045,1612020),rt972,rt973] [rt34,rt34,rt34,rt34,rt34,rt34,rt34,rt34,rt345,rt345,rt345,rt190,rt190,rt190,rt345,rt190,rt190,rt190,rt345,rt190,rt190,rt974,rt974,rt972,rt973],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt1,rt624,rt2,rt1,rt881,rt430,rt431,rt432,rt0,rt0,rt3,rt2,rt0,rt1,rt1,rt0,rt1,rt5,rt3,(74158890,3708230),(49980094,5567638),rt1,(162197021,1624772),rt975,rt976] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt346,rt346,rt346,rt191,rt191,rt191,rt346,rt191,rt191,rt191,rt346,rt191,rt191,rt977,rt977,rt975,rt976],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt3,rt3,rt3,rt0,rt1,rt102,rt3,rt62,rt9,rt0,(185396208,1406579),rt0,rt6,rt3,rt3,rt6,rt9,rt5,rt6,rt347,rt348,rt3,rt349,rt176,rt159] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt98,rt98,rt3,rt26,rt26,rt26,rt98,rt26,rt26,rt26,rt5,rt26,rt26,rt160,rt160,rt176,rt159],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt0,(315097937,764994),rt5,rt2,rt2,rt102,rt882,rt62,rt0,rt5,rt0,rt2,rt0,rt1,rt0,rt0,rt1,rt3,rt1,rt347,rt348,rt2,rt349,rt176,rt159] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt98,rt98,rt98,rt26,rt26,rt26,rt98,rt26,rt26,rt26,rt98,rt26,rt26,rt160,rt160,rt176,rt159],
quote90 11937 118215582560 4847433622 168170300 1556517 0 0 0 0 0 0 [rt5,rt1,rt0,rt2,rt1,rt1,(276154775,901915),(136372699,1958361),rt5,rt0,rt3,rt1,rt3,rt1,rt2,rt3,(253441948,981772),rt3,rt2,(90642734,3012261),(57207732,4849369),rt2,(166484498,1575780),rt978,rt979] [rt192,rt192,rt192,rt192,rt192,rt192,rt192,rt192,rt0,rt0,rt0,rt193,rt193,rt193,rt0,rt193,rt193,rt193,rt5,rt193,rt193,rt980,rt980,rt978,rt979],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt6,rt1,rt3,rt1,rt1,rt102,rt0,rt62,rt3,rt6,rt3,rt3,rt0,rt0,rt0,rt3,rt0,rt3,rt0,rt347,rt348,rt1,rt349,rt176,rt159] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt54,rt9,rt26,rt26,rt26,rt6,rt26,rt26,rt26,rt6,rt26,rt26,rt160,rt160,rt176,rt159],
quote90 11937 118872510904 4633610532 172411763 1514188 0 0 0 0 0 0 [rt1,rt8,rt1,rt2,rt0,(215476716,1190385),(266652467,935325),rt883,rt3,rt0,(194654587,1329850),rt5,rt2,rt0,rt0,rt0,rt5,rt2,rt0,(88854064,3074251),(57870764,4790840),rt2,(166877812,1571286),rt981,rt982] [rt63,rt63,rt63,rt63,rt63,rt63,rt63,rt63,rt627,rt627,rt3,rt194,rt194,rt194,rt627,rt194,rt194,rt194,rt3,rt194,rt194,rt983,rt983,rt981,rt982],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt0,rt1,rt0,rt5,rt5,rt3,rt5,rt62,rt6,rt3,rt3,rt9,rt0,rt5,rt1,rt6,rt6,rt1,rt1,rt347,rt348,rt0,rt349,rt714,rt159] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt98,rt98,rt26,rt26,rt26,rt98,rt26,rt26,rt26,rt3,rt26,rt26,rt160,rt160,rt714,rt159],
quote90 11937 121047567149 4483997218 170456489 1530393 0 0 0 0 0 0 [rt5,rt1,rt5,rt0,rt0,rt1,rt3,(141556816,1880246),rt1,rt3,rt3,rt5,rt3,rt1,rt6,rt0,rt5,rt5,rt6,(92618798,2943776),(59543321,4653899),rt1,(167869983,1559948),rt984,rt985] [rt195,rt195,rt195,rt195,rt195,rt195,rt195,rt195,rt0,rt0,rt3,rt196,rt196,rt196,rt5,rt196,rt196,rt196,rt0,rt196,rt196,rt987,rt987,rt984,rt985],
quote90 11937 135392576966 974743156 238605832 1059691 0 0 0 0 0 0 [rt2,rt2,rt5,rt1,rt1,rt2,rt2,rt884,rt0,rt3,rt3,rt2,rt1,rt8,rt2,rt3,rt1,rt1,rt0,(108124814,2503813),(68218319,4045288),rt2,(173016042,1509180),rt988,rt989] [rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt1,rt885,rt885,rt197,rt197,rt197,rt0,rt197,rt197,rt197,rt1,rt197,rt197,rt990,rt990,rt988,rt989],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt1,rt0,rt1,rt3,rt1,rt102,rt0,rt62,rt6,rt1,rt6,rt5,rt3,rt0,rt0,rt5,rt0,rt3,rt0,rt347,rt348,rt1,rt349,rt176,rt159] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt98,rt3,rt98,rt26,rt26,rt26,rt98,rt26,rt26,rt26,rt98,rt26,rt26,rt160,rt160,rt176,rt159],
quote90 11937 118201499779 5249356971 169416186 1542280 0 0 0 0 0 0 [rt3,rt2,rt5,rt2,rt2,(210062187,1220980),rt2,(128371322,2082088),rt5,rt1,rt0,rt3,rt3,rt0,rt1,rt0,rt3,rt1,rt2,(87592798,3117963),(57402491,4832177),rt1,(166600030,1574460),(134675137,1983941),(138685862,1923506)] [rt434,rt434,rt434,rt434,rt434,rt434,rt434,rt434,rt887,rt887,rt887,rt435,rt435,rt435,rt887,rt435,rt435,rt435,rt887,rt435,rt435,(118142291,2278609),(118142291,2278609),(134675137,1983941),(138685862,1923506)],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt713,rt188,rt1,rt123,rt2,rt3,rt0,rt8,rt1,rt2,rt1,rt1,rt1,rt1,rt0,rt715,rt716,rt1,rt717,rt301,rt302] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt99,rt99,rt99,rt45,rt45,rt45,rt99,rt45,rt45,rt45,rt99,rt45,rt45,rt303,rt303,rt301,rt302],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt2,rt1,rt2,rt123,rt3,rt0,rt1,rt1,rt1,rt3,rt0,rt0,rt0,rt3,rt0,rt715,rt716,rt2,rt717,rt301,rt302] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt99,rt99,rt99,rt45,rt45,rt45,rt99,rt45,rt45,rt45,rt99,rt45,rt45,rt303,rt303,rt301,rt302],
quote90 11937 122988577743 2224356382 192451227 1348110 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt2,rt188,rt2,rt123,rt1,rt5,rt0,rt1,rt3,rt2,rt3,rt5,rt1,rt1,rt0,rt715,rt716,rt2,rt717,rt301,rt302] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt99,rt0,rt99,rt45,rt45,rt45,rt99,rt45,rt45,rt45,rt99,rt45,rt45,rt303,rt303,rt301,rt302]]
private theorem success : checkAll pk2_29_29_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20967691656141448,39438687367078776,34794683326882288,47023354352018208,29627355368544684,43348041507118944,41555038037183128,49033399489955976⟩,⟨20967691155200300,36040506952024064,30370045491304068,41979009101069552,26766573105470324,39243600797141536,35304063520973896,44317239025586832⟩,⟨11991346813468026,28604459745461540,27051567020978496,34380179060255104,24632428426195252,32396407301342304,30474552912250188,36834556243752448⟩,⟨11991344308459114,26884854322930492,27051564515969584,33621600923110540,22833380052092460,31592764877677816,30474550407241276,36176237604430144⟩,⟨9525025077594926,24990373841894336,25682450897468420,32077196999995172,20663508373450804,29918536266637848,29350330362913276,34700797121208564⟩,⟨9525024253967734,24990373018267144,22450964909866528,30659831544747812,19397770811658172,29358516985653436,27026374205992848,33393831333267292⟩,⟨7069644267328735,22112289787272864,22450962278506444,29132169875954664,18517345903200824,27090021883408484,26674417013392276,31972185525787828⟩,⟨7069643507945867,22112289027889996,20528296767726364,28254684105486572,17563370007495278,26675210116014316,25227575232109712,31102978460639124⟩,⟨2102640799156112,21468314794165192,18605629150078608,27183883455080340,13394325664697688,25564198882476540,23056659744361520,29758602508760440⟩,⟨2102639489775596,19286265710699144,18605627840698092,26217318280347516,13394324355317172,24192944252782912,23056658434981004,29003452718884268⟩,⟨2102639334607828,19286265555531376,18605627685530324,26217318125179748,13394324200149404,24192944097615144,23056658279813236,29003452563716500⟩,⟨1842555207805053,17158766234610790,18387472908979584,25274915615274052,13394321458962208,22855969369122664,23056655538626040,28267180054046044⟩,⟨1842546947011269,17158757973817006,15629978364656712,22575848970826756,12538626809193818,22433946061328000,21015422716414336,27110259823192540⟩,⟨3183381122,9990042517287042,6661146885149865,16194436915302820,8260194444955648,15384756697877594,14620824511789942,19750966440274360⟩,⟨3014310412,5590384526218417,4440765482156240,10031146994064244,5618475111813424,11275910219995092,10059237579659252,15716672687840920⟩]
private theorem credit : claim92 pk2_29_29_5_0 mn introIndices startCap (flat92 50229450141077896) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_5_0 lg 50229450141077896 ≤ 90213353594517442 := by decide +kernel
theorem cert : Cert pk2_29_29_5_0 vx1 90213353594517442 := approve _ lg mn tickets _ success 50229450141077896 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_29_5_0 90213353594517442 ≤ 93819710491270141 := by decide +kernel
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
![753975032177,116449027420,15487966323,0],
vx0,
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
![0,674057863388,6336373607,135000519],
![11206419688512,0,131147715485,1782912365],
![0,0,41848101497,0],
![31297819838112,648452024272,0,0],
vx42] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx43
  | some i => match i.val with
    | 1 => ![339162358799,51041099859,8669967031,546763208]
    | 3 => vx38
    | 4 => ![913922993802,70536561415,17637112096,193560012]
    | 5 => ![1706379840978,131726208490,19536080265,714398328]
    | 7 => vx6
    | 9 => ![1811201466978,132967047846,24377708440,672076890]
    | 10 => vx6
    | 12 => ![1791446454649,132825838806,23662600601,679915474]
    | 13 => vx6
    | 15 => ![1904720345299,133636699941,24762888245,637259104]
    | 16 => ![2601166668589,145707436530,29780347100,458260324]
    | 17 => vx6
    | 18 => ![1775597250775,132414995729,22778739056,686204150]
    | 23 => vx43
    | 24 => vx43
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt3,rt0,rt3,rt333,rt334,rt335,rt336,rt1,rt2,(138238780,1930243),rt2,rt0,rt1,(221639058,1155564),rt5,rt3,rt0,rt1,(63101908,4384015),(33239771,8441152),(237102148,1068188),(146447337,1806554),rt350,rt142] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt251,rt251,rt251,rt110,rt110,rt110,rt251,rt110,rt110,rt110,rt251,rt110,rt110,rt993,rt993,rt350,rt142],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt3,(256507578,970994),rt0,rt623,rt0,rt337,rt3,rt338,rt2,rt0,(161811506,1629177),rt3,rt2,rt1,rt0,rt2,rt0,rt0,rt0,(73862164,3724438),(40854511,6842634),(244415466,1026863),(150964444,1753125),rt994,rt995] [rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt252,rt252,rt252,rt143,rt143,rt143,rt252,rt143,rt143,rt143,rt252,rt143,(66995881,4121424),rt996,rt996,rt994,rt995],
quote90 11937 70535776451 7704943384 267228917 933298 267228917 933298 188827044 1378146 154483248 1712916 [rt2,rt2,rt2,rt2,rt1,(205025285,1249442),rt2,(125293216,2141225),rt8,rt0,(184461177,1414328),rt3,rt3,rt2,rt1,rt1,rt3,rt0,rt1,(84201073,3252532),(44196775,6314778),(247625429,1008725),(152947094,1730469),(133436412,2002606),(137946557,1934646)] [rt436,rt436,rt436,rt436,rt436,rt436,rt436,rt436,rt888,rt888,rt888,rt437,rt437,rt437,rt888,rt437,rt437,rt437,rt888,rt437,rt437,(108460486,2495805),(108460486,2495805),(133436412,2002606),(137946557,1934646)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt9,rt0,rt0,rt3,rt0,rt0,rt0,rt42,rt54,rt1,(180536285,1446856),rt3,rt5,rt0,rt5,rt3,rt11,rt6,rt6,rt253,rt254,(250224733,994037),rt414,rt350,rt161] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt33,rt13,rt13,rt13,rt33,rt13,rt13,rt13,rt33,rt13,rt255,rt162,rt162,rt350,rt161],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt2,rt77,rt1,rt42,rt0,rt0,rt0,rt2,rt0,rt2,rt5,rt3,rt0,rt0,rt3,rt253,rt254,(250224733,994037),rt414,rt177,rt161] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt33,rt13,rt13,rt13,rt33,rt13,rt13,rt13,rt33,rt13,rt255,rt162,rt162,rt177,rt161],
quote90 11937 132966264395 4309522078 206590679 1240596 0 0 0 0 0 0 [rt1,rt2,rt3,rt1,rt2,rt1,rt2,(150479630,1758664),rt5,rt1,rt3,rt2,rt3,rt2,rt2,rt1,rt2,rt1,rt2,(93801541,2902786),(48901486,5695764),rt0,(155737956,1698579),rt997,rt998] [rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt256,rt256,rt256,rt112,rt112,rt112,rt256,rt112,rt112,rt112,rt256,rt112,rt112,rt999,rt999,rt997,rt998],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt9,rt1,rt5,rt0,rt0,rt0,rt1,rt42,rt0,rt6,rt3,rt6,rt3,rt0,rt1,rt1,rt3,rt0,rt0,rt253,rt254,rt0,rt3,rt177,rt161] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt9,rt33,rt13,rt13,rt13,rt9,rt13,rt13,rt13,rt33,rt13,rt255,rt162,rt162,rt177,rt161],
quote90 11937 132825033955 4103361352 200530441 1281153 0 0 0 0 0 0 [rt3,rt8,rt0,rt1,rt1,(239016104,1057373),rt2,(146065383,1812309),rt3,rt0,rt0,rt0,rt2,rt0,rt0,rt1,rt0,rt1,rt5,(92118934,2961100),(48524884,5740500),rt1,(155514554,1701131),rt1000,rt1001] [rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt257,rt257,rt257,rt114,rt114,rt114,rt257,rt114,rt114,rt114,rt257,rt114,rt114,rt1002,rt1002,rt1000,rt1001],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt1,rt1,rt1,rt5,rt0,rt77,rt3,rt42,rt9,rt0,rt3,rt0,rt3,rt9,rt0,rt5,rt5,rt0,rt0,rt253,rt254,rt3,rt414,rt177,rt161] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt33,rt13,rt13,rt13,rt33,rt13,rt13,rt13,rt33,rt13,rt255,rt162,rt162,rt177,rt161],
quote90 11937 133635900343 3998888042 202924386 1261313 0 0 0 0 0 0 [rt11,rt0,rt5,rt0,rt5,rt1,rt0,(152857282,1731496),rt0,rt3,rt5,rt1,rt6,rt3,rt5,rt1,rt54,rt6,rt6,(94707846,2871431),(50684291,5489858),rt2,(156795527,1686494),rt1003,rt1004] [rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt298,rt298,rt5,rt144,rt144,rt144,rt298,rt144,rt144,rt144,rt298,rt144,(83115393,3296839),rt1005,rt1005,rt1003,rt1004],
quote90 11937 145706555742 359562428 202924386 1261313 0 0 0 0 0 0 [rt2,rt2,rt0,rt1,rt0,rt1,rt1,rt942,rt1,rt1,rt3,rt3,rt0,rt5,rt1,rt2,rt1,rt3,rt1,(106513632,2542253),(63961065,4323492),(266607370,935483),(164671385,1596498),rt1006,rt1007] [rt81,rt81,rt81,rt81,rt81,rt81,rt81,rt81,rt275,rt275,rt275,rt145,rt145,rt145,rt275,rt145,rt145,rt145,rt275,rt145,(104887509,2581049),rt1008,rt1008,rt1006,rt1007],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt1,rt77,rt3,rt42,rt3,rt3,rt11,rt1,rt0,rt0,rt3,rt5,rt5,rt0,rt1,rt253,rt254,rt1,rt414,rt177,rt161] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt33,rt13,rt13,rt13,rt33,rt13,rt13,rt13,rt33,rt13,rt255,rt162,rt162,rt177,rt161],
quote90 11937 132414209251 4777497389 193040091 1343230 0 0 0 0 0 0 [rt1,rt2,rt0,rt8,(312037478,775754),(230088211,1107821),rt2,(140609448,1894521),rt2,rt1,(197251021,1308331),rt2,rt0,rt1,rt2,rt0,rt0,rt0,rt2,(90039260,3033176),(48222742,5776391),rt2,(155335322,1703179),rt1009,rt1010] [rt116,rt116,rt116,rt116,rt116,rt116,rt116,rt116,rt258,rt258,rt258,rt146,rt146,rt146,rt258,rt146,rt146,rt146,rt258,rt146,(79078786,3470392),rt1011,rt1011,rt1009,rt1010],
quote90 11937 135225714690 1618176933 201793583 1270685 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt1,rt141,rt943,rt91,rt1,rt0,rt3,rt0,rt5,rt0,rt1,rt2,rt0,rt1,rt0,rt407,rt408,rt1,rt718,rt304,rt305] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt57,rt57,rt57,rt35,rt35,rt35,rt57,rt35,rt35,rt35,rt57,rt35,rt409,rt306,rt306,rt304,rt305],
quote90 10181 135225714690 221058815 201793583 1270685 0 0 0 0 0 0 [rt2,rt8,rt2,rt2,rt2,rt1,rt1,rt91,rt2,rt1,rt944,rt1,rt3,rt2,rt0,rt2,rt0,rt0,rt0,rt407,rt408,rt1,rt718,rt304,rt305] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt57,rt57,rt57,rt35,rt35,rt35,rt57,rt35,rt35,rt35,rt57,rt35,rt409,rt306,rt306,rt304,rt305],
quote90 11937 135225714690 2702708722 201793583 1270685 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt2,rt1,rt2,rt91,rt2,rt3,rt944,rt3,rt0,rt0,rt1,rt2,rt3,rt0,rt3,rt407,rt408,rt1,rt718,rt304,rt305] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt57,rt57,rt57,rt35,rt35,rt35,rt57,rt35,rt35,rt35,rt57,rt35,rt409,rt306,rt306,rt304,rt305]]
private theorem success : checkAll pk2_29_29_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨27965101303685336,46436097014622664,41792092974426176,54020763999562096,36624765016088576,50345451154662840,48552447684727024,56030809137499872⟩,⟨27965101072020636,43037916868844400,37367455408124400,48976419017889888,33763983022290660,46241010713961872,42301473437794240,51314648942407168⟩,⟨23862442624935760,32974578408409880,34048977138639196,41377589177915792,30627399057350108,39321849158073376,37471963029910912,43831966361413152⟩,⟨15236363180090090,32031390613373344,33949774957682168,40619011735348824,27550837975615508,38421895495111056,37471961219479592,43173648416668440⟩,⟨12448375857491894,29895034255048036,32248553129947136,38872886569484168,25035834795442936,36310093391372312,36129070469824664,41641959888357600⟩,⟨12448374964480334,29895033362036476,28288516782444532,37077315213585384,23605440841300576,35581108505596636,33271569526085364,40178054959316752⟩,⟨9948100932321738,26648231178409468,28288514255761824,35441729122363012,22747202477939384,32836741171279584,32888255249891820,38627300503023952⟩,⟨9948100415875726,26648230661963456,25995962073885804,34342541362922808,21680610166025236,32321031488761064,31151901381696260,37606735177844304⟩,⟨4490212423432860,25471937969593244,23703407630169752,33033104648276784,17082270915383974,30887361075728892,28628309968362404,36030181695847472⟩,⟨4490211766317848,23107799222770024,23703406973054740,31981870524332812,17082270258268962,29331857301955296,28628309311247392,35196167322959500⟩,⟨4490211644629224,23107799101081400,23703406851366116,31981870402644188,17082270136580338,29331857180266672,28628309189558768,35196167201270876⟩,⟨3833256842632965,20802761845822580,23703404233572804,30956915154692636,17080478626847022,27815239023731240,28628306571765456,34383001210598916⟩,⟨3833255733039325,20802760736228940,20391711892155860,27550458770393836,16099201829533822,27295795160218444,26236115206226428,32990312483966344⟩,⟨2952409272168707,13528286482523592,7923037331892406,20313753616806456,11192823046988172,19169049691730632,18816141340785476,24457307629604372⟩,⟨2868384460,6097774615560595,6199747481405510,12297519228581644,7406257348457216,13571082705316808,13606001961478266,19770827318337856⟩]
private theorem credit : claim92 pk2_29_29_8_0 mn introIndices startCap (flat92 57226857031316688) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_8_0 lg 57226857031316688 ≤ 97410844041134165 := by decide +kernel
theorem cert : Cert pk2_29_29_8_0 vx1 97410844041134165 := approve _ lg mn tickets _ success 57226857031316688 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_29_8_0 97410844041134165 ≤ 101199012197742232 := by decide +kernel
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
![753975032177,20926353985,8632135627,0],
![0,0,6855830696,0],
vx0,
![0,95522673436,0,1252933243],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,212953005367,6336373607,1917912883],
![11206419688512,461104858022,131147715485,0],
![0,0,41848101497,0],
![31297819838112,648452024272,0,0],
vx42] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx44
  | some i => match i.val with
    | 1 => ![339162358799,51041108255,8669967031,546763208]
    | 3 => vx38
    | 4 => ![914551630373,70570931743,17519895973,193422830]
    | 5 => vx6
    | 7 => vx6
    | 9 => ![1811201466978,132967047845,24377708463,672076890]
    | 10 => vx6
    | 12 => ![1791446454649,132825838805,23662600601,679915474]
    | 13 => vx6
    | 15 => ![1904720345299,133636699940,24762888245,637259104]
    | 16 => ![2601166646400,145707436528,29780347100,458260324]
    | 17 => vx6
    | 18 => ![1775597250775,132414995728,22778739056,686204150]
    | 23 => vx44
    | 24 => vx44
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt1012,rt0,rt1013,rt333,rt334,rt335,rt336,rt5,rt1,(138238780,1930243),rt1,rt0,rt2,(221639058,1155564),rt3,rt5,rt0,rt1,(63101908,4384015),(33239771,8441152),(237102148,1068188),(146447337,1806554),rt350,rt142] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt251,rt251,rt251,rt110,rt110,rt110,rt251,rt110,rt110,rt110,rt251,rt110,rt110,rt993,rt993,rt350,rt142],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt3,rt2,rt3,rt623,rt0,rt337,rt0,rt338,rt2,rt3,(161811506,1629177),rt0,rt3,rt0,rt0,rt1,rt1,rt0,rt1,(73862164,3724438),(40854511,6842634),rt1,(150964444,1753125),rt994,rt995] [rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt252,rt252,rt252,rt143,rt143,rt143,rt252,rt143,rt143,rt143,rt252,rt143,(66995881,4121424),rt996,rt996,rt994,rt995],
quote90 11937 70570144689 7704201388 265452915 939542 265452915 939542 188956942 1377069 154589520 1711702 [rt2,rt2,rt1,rt1,(276442330,900904),(203841284,1256132),rt2,(124569660,2155126),rt1,rt0,(183856971,1419336),rt3,rt0,rt0,rt3,rt2,rt0,rt0,rt3,(83925270,3263788),(44208760,6313081),(247636940,1008660),(152954204,1730388),(133438284,2002578),(137947837,1934627)] [rt183,rt183,rt183,rt183,rt183,rt183,rt183,rt183,rt339,rt339,rt339,rt184,rt184,rt184,rt339,rt184,rt184,rt184,rt339,rt184,rt184,(108465527,2495684),(108465527,2495684),(133438284,2002578),(137947837,1934627)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt5,rt0,rt1,rt3,rt2,rt0,rt0,rt42,rt6,rt0,rt0,rt0,rt6,rt0,rt5,rt5,rt3,rt9,rt3,rt253,rt254,(250224733,994037),rt414,rt177,rt161] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt33,rt13,rt13,rt13,rt33,rt13,rt13,rt13,rt33,rt13,rt255,rt162,rt162,rt177,rt161],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt3,rt1,rt0,rt1,rt2,rt77,rt719,rt42,rt3,rt1,(180536285,1446856),rt2,rt0,rt1,rt3,rt1,rt3,rt0,rt0,rt253,rt254,rt1,rt414,rt177,rt161] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt33,rt13,rt13,rt13,rt33,rt13,rt13,rt13,rt33,rt13,rt255,rt162,rt162,rt177,rt161],
quote90 11937 132966264395 4309522078 206590679 1240596 0 0 0 0 0 0 [rt1,rt1,rt1,rt8,rt1,(246239418,1016557),rt2,(150479630,1758664),rt0,rt2,rt5,rt1,rt1,rt2,rt2,rt0,rt0,rt1,rt2,(93801541,2902786),(48901486,5695764),rt1,(155737956,1698579),rt997,rt998] [rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt256,rt256,rt256,rt112,rt112,rt112,rt256,rt112,rt112,rt112,rt256,rt112,rt112,rt999,rt999,rt997,rt998],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt5,rt3,rt3,rt3,rt3,rt77,rt0,rt42,rt3,rt6,rt0,rt9,rt1,rt6,rt3,rt1,rt0,rt1,rt3,rt253,rt254,rt5,rt414,rt177,rt161] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt6,rt33,rt33,rt13,rt13,rt13,rt33,rt13,rt13,rt13,rt6,rt13,rt255,rt162,rt162,rt177,rt161],
quote90 11937 132825033955 4103361352 200530441 1281153 0 0 0 0 0 0 [rt0,rt2,rt2,rt8,rt3,(239016104,1057373),rt1,(146065383,1812309),rt3,rt3,(201807008,1270573),rt1,rt2,rt1,rt5,rt0,rt1,rt1,rt3,(92118934,2961100),(48524884,5740500),rt2,(155514554,1701131),rt1000,rt1001] [rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt257,rt257,rt257,rt114,rt114,rt114,rt257,rt114,rt114,rt114,rt257,rt114,rt114,rt1002,rt1002,rt1000,rt1001],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt5,rt1,rt0,rt0,rt3,rt77,rt5,rt42,rt9,rt0,rt6,rt11,rt0,rt5,rt0,rt11,rt3,rt0,rt1,rt253,rt254,rt5,rt414,rt177,rt161] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt33,rt13,rt13,rt13,rt33,rt13,rt13,rt13,rt33,rt13,rt255,rt162,rt162,rt177,rt161],
quote90 11937 133635900343 3998888042 202924386 1261313 0 0 0 0 0 0 [rt5,rt1,rt5,rt1,rt1,rt1,rt5,(152857282,1731496),rt0,rt3,rt0,rt0,rt6,rt0,rt9,rt5,rt9,rt9,rt3,(94707846,2871431),(50684291,5489858),rt1,(156795527,1686494),rt1003,rt1004] [rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt298,rt298,rt298,rt144,rt144,rt144,rt298,rt144,rt144,rt144,rt298,rt144,(83115393,3296839),rt1005,rt1005,rt1003,rt1004],
quote90 11937 145706555742 359562428 170456489 1530393 0 0 0 0 0 0 [rt2,rt2,rt0,rt2,rt2,rt1,rt2,rt942,rt1,rt0,rt3,rt0,rt0,rt0,rt0,rt2,rt5,rt3,rt0,(106513632,2542253),(63961065,4323492),rt0,(164671385,1596498),rt1006,rt1007] [rt81,rt81,rt81,rt81,rt81,rt81,rt81,rt81,rt275,rt275,rt275,rt145,rt145,rt145,rt275,rt145,rt145,rt145,rt275,rt145,(104887509,2581049),rt1008,rt1008,rt1006,rt1007],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt0,rt1,rt0,rt0,rt0,rt77,rt0,rt42,rt11,rt3,rt3,rt0,rt0,rt0,rt1,rt3,rt0,rt0,rt3,rt253,rt254,rt1,rt414,rt177,rt161] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt33,rt13,rt13,rt13,rt33,rt13,rt13,rt13,rt33,rt13,rt255,rt162,rt162,rt177,rt161],
quote90 11937 132414209251 4777497389 193040091 1343230 0 0 0 0 0 0 [rt0,rt2,rt5,rt1,rt2,rt1,rt1,(140609448,1894521),rt1,rt2,(197251021,1308331),rt2,rt3,rt2,rt2,rt3,rt1,rt1,rt0,(90039260,3033176),(48222742,5776391),rt1,(155335322,1703179),rt1009,rt1010] [rt116,rt116,rt116,rt116,rt116,rt116,rt116,rt116,rt258,rt258,rt258,rt146,rt146,rt146,rt258,rt146,rt146,rt146,rt258,rt146,(79078786,3470392),rt1011,rt1011,rt1009,rt1010],
quote90 11937 135225714690 1618176933 201793583 1270685 0 0 0 0 0 0 [rt2,rt2,rt2,rt1,rt2,rt141,rt1,rt91,rt2,rt5,rt3,rt0,rt1,rt0,rt0,rt2,rt3,rt3,rt0,rt407,rt408,(257062228,969044),rt718,rt304,rt305] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt57,rt5,rt57,rt35,rt35,rt35,rt57,rt35,rt35,rt35,rt57,rt35,rt409,rt306,rt306,rt304,rt305],
quote90 10181 135225714690 221058815 201793583 1270685 0 0 0 0 0 0 [rt2,rt1,rt1,rt1,rt1,rt141,rt2,rt91,rt2,rt5,rt5,rt0,rt3,rt2,rt0,rt2,rt3,rt0,rt0,rt407,rt408,rt1,rt718,rt304,rt305] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt57,rt57,rt57,rt35,rt35,rt35,rt57,rt35,rt35,rt35,rt57,rt35,rt409,rt306,rt306,rt304,rt305],
quote90 11937 135225714690 1543336383 201793583 1270685 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,rt1,rt141,rt1,rt91,rt2,rt0,rt944,rt0,rt3,rt0,rt1,rt2,rt0,rt5,rt3,rt407,rt408,rt2,rt718,rt304,rt305] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt57,rt5,rt57,rt35,rt35,rt35,rt57,rt35,rt35,rt35,rt57,rt35,rt409,rt306,rt306,rt304,rt305]]
private theorem success : checkAll pk2_29_29_9_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25894976160393280,44365971871330608,39721967831134120,51950638856270048,34554639872796516,48275326011370768,46482322541434960,53960683994207816⟩,⟨25894975928728580,40967791725552336,35297330264832348,46906293874597840,31693857878998604,44170885570669808,40231348294502176,49244523799115104⟩,⟨21792317598880756,30904453382354880,31978852112584192,39307464151860784,28566618031359376,37250645274868088,35401838003855896,41761841335358136⟩,⟨13166237559686714,29961264992969976,31879649337278784,38548886114945448,25480712355212136,36351769874707680,35401835599076208,41103522796265064⟩,⟨10378250237088518,27824908634644672,30178427509543768,36802760949080800,22965709175039564,34239967770968940,34058944849421288,39571834267954232⟩,⟨10378249336621910,27824907734178064,26218391154586108,35007189585726964,21535315213442156,33510982877738212,31201443898226952,38107929331458336⟩,⟨7877975304463321,24578105550551048,26218388627903400,33371603494504588,20677076850080968,30766615543421172,30818129622033408,36557174875165536⟩,⟨7877974788017317,24578105034105044,23925836446027388,32272415735064392,19610484538166824,30250905860902660,29081775753837892,35536609549985892⟩,⟨2420086795574451,23401812341734848,21633282002311336,30962979020418364,15012145287525564,28817235447870488,26558184340504028,33960056067989064⟩,⟨2420086138472583,21037673594924768,21633281345209468,29911744896487536,15012144630423696,27261731674110036,26558183683402160,33126041695114232⟩,⟨2420086032360675,21037673488812860,21633281239097560,29911744790375628,15012144524311788,27261731567998128,26558183577290252,33126041589002324⟩,⟨1763131230364412,18732636233554032,21633278621304244,28886789542424072,15010353014578470,25745113411462692,26558180959496936,32312875598330372⟩,⟨1763130120850772,18732635124040392,18321586279967300,25480333158205300,14029076217345270,25225669548029896,24165989594037900,30920186871777788⟩,⟨2507488048,10571463916117204,7915441012233775,18243628004617908,9122697434799618,17098924079542080,16746015728596930,22387182017415828⟩,⟨2354765584,5844133585212286,5276961357929402,11121092588376102,6512557943276028,12423742783406188,11789516946439846,17700701786570002⟩]
private theorem credit : claim92 pk2_29_29_9_0 mn introIndices startCap (flat92 55156733760080752) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_9_0 lg 55156733760080752 ≤ 95340720769776170 := by decide +kernel
theorem cert : Cert pk2_29_29_9_0 vx1 95340720769776170 := approve _ lg mn tickets _ success 55156733760080752 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_29_9_0 95340720769776170 ≤ 98947077666528869 := by decide +kernel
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
![1983883878696,48578943434,20690515713,0],
![151467069238,132527946191,0,0],
vx0,
![153749324174,0,0,987636982],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,148833362563,0],
![13960746819695,692703983846,0,1855494643],
![0,0,38949546781,0],
![29938890983030,413053198081,0,0],
![22461283544191,152094843530,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx45
  | some i => match i.val with
    | 1 => ![339162342396,51041099859,8669967106,546762984]
    | 3 => ![738601170141,59411246451,13243075906,259539130]
    | 4 => ![913782732381,70528894823,17663261631,193590635]
    | 5 => vx13
    | 7 => vx13
    | 9 => ![1812563279357,132296494844,24508521750,671536524]
    | 10 => vx13
    | 12 => ![1824266748717,132366370314,20885748050,666892902]
    | 13 => vx13
    | 15 => ![1904719821077,133046682908,24787907592,637259330]
    | 16 => ![2680876869976,146064334041,29242604072,466363102]
    | 17 => vx13
    | 18 => ![1809221468207,132276538866,20713496718,672862692]
    | 23 => vx45
    | 24 => vx45
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt889,rt3,rt0,rt1013,rt333,rt334,rt335,rt336,rt2,rt3,(165056045,1592103),rt1,rt3,rt1,rt3,rt2,rt3,rt1,rt1,(75343201,3647702),(62504779,4426079),rt1,rt1014,rt178,rt198] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt351,rt351,rt351,rt199,rt199,rt199,rt351,rt199,rt199,rt199,rt351,rt199,rt199,rt438,rt438,rt178,rt198],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt0,rt2,rt1,rt623,rt3,rt337,rt0,rt338,rt2,rt1,rt3,rt0,rt1,rt0,rt3,rt1,rt1,rt3,rt0,(86103457,3174896),(70119519,3928871),rt2,(199472297,1289923),rt1015,rt1016] [rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt439,rt3,rt439,rt200,rt200,rt200,rt439,rt200,rt200,rt200,rt439,rt200,rt200,rt1017,rt1017,rt1015,rt1016],
quote90 11937 70528109332 7705108913 250671290 991514 267187907 933442 188798066 1378386 154459540 1713187 [rt1,rt8,rt2,rt1,rt2,(205289421,1247949),rt2,(125454632,2138124),rt2,rt1,(211413233,1213346),rt1,rt0,rt5,rt3,rt1,rt0,rt0,rt5,(96503894,2819334),(73459108,3746454),rt2,(201453361,1273504),(142160128,1871155),(143002631,1858460)] [rt440,rt440,rt440,rt440,rt440,rt440,rt440,rt440,rt0,rt0,rt0,rt441,rt441,rt441,rt0,rt441,rt441,rt441,(181478560,1439047),rt441,rt441,(119413579,2254185),(119413579,2254185),(142160128,1871155),(143002631,1858460)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt3,rt1,rt0,rt0,rt1,rt0,rt1,rt42,rt9,rt0,rt0,rt0,rt6,rt0,rt6,rt3,rt5,rt6,rt3,rt352,rt353,rt1,rt1,rt163,rt164] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt3,rt0,rt27,rt27,rt27,rt201,rt27,rt27,rt27,rt0,rt27,rt27,rt165,rt165,rt163,rt164],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt0,rt2,rt0,rt1,rt1,rt77,rt1,rt42,rt0,rt1,rt5,rt2,rt1,rt1,rt0,rt0,rt1,rt1,rt3,rt352,rt353,rt2,rt720,rt163,rt164] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt201,rt201,rt201,rt27,rt27,rt27,rt0,rt27,rt27,rt27,rt201,rt27,rt27,rt165,rt165,rt163,rt164],
quote90 11937 132295694275 4333975687 207699265 1234332 0 0 0 0 0 0 [rt0,rt0,rt1,rt1,rt2,rt1,rt2,rt628,rt1,rt0,rt1,rt2,rt1,rt2,rt2,rt0,rt2,rt0,rt1,(106350630,2546142),(78192456,3512462),rt2,(204261210,1253759),rt1018,rt1019] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,(192322548,1349177),rt415,rt415,rt202,rt202,rt202,rt415,rt202,rt202,rt202,rt415,rt202,rt202,rt1020,rt1020,rt1018,rt1019],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt3,rt0,rt6,rt0,rt0,rt77,rt0,rt42,rt3,rt9,rt1,rt6,rt1,rt0,rt3,rt3,rt3,rt1,rt0,rt352,rt353,rt0,rt720,rt163,rt164] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt9,rt5,rt27,rt27,rt27,rt5,rt27,rt27,rt27,rt11,rt27,rt27,rt165,rt165,rt163,rt164],
quote90 11937 132365576532 4120822489 176997794 1476181 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,rt3,rt1021,rt0,rt721,rt0,rt3,rt1,rt1,rt2,rt1,rt0,rt0,rt0,rt1,rt0,(97826456,2780971),(78415566,3501872),rt2,(204393560,1253011),rt1022,rt1023] [rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt354,rt354,rt354,rt203,rt203,rt203,rt354,rt203,rt203,rt203,rt354,rt203,rt203,rt1024,rt1024,rt1022,rt1023],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt3,rt1,rt0,rt1,rt5,rt0,rt1,rt42,rt3,rt0,rt54,rt9,rt1,rt5,rt0,rt6,rt6,rt0,rt5,rt352,rt353,rt1,rt1,rt163,rt164] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt201,rt0,rt27,rt27,rt27,rt3,rt27,rt27,rt27,rt201,rt27,rt27,rt165,rt165,rt163,rt164],
quote90 11937 133045887317 4021625026 210066943 1220953 0 0 0 0 0 0 [rt5,rt1,rt9,rt0,rt0,rt3,rt3,(153011723,1729731),rt0,rt1,rt1,rt0,rt6,rt1,rt5,rt3,rt6,rt6,rt6,(107008008,2530458),(79949291,3429074),rt1,rt1,rt1025,rt1026] [rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt3,rt0,rt0,rt204,rt204,rt204,rt3,rt204,rt204,rt204,rt3,rt204,rt204,rt1027,rt1027,rt1025,rt1026],
quote90 11937 146063494613 338272689 247818608 1007633 0 0 0 0 0 0 [rt2,rt1,rt1,rt2,rt8,rt2,rt2,rt722,rt2,rt1,rt5,rt3,rt1,rt3,rt0,rt2,rt1,rt0,rt0,(117489647,2291147),(94745633,2870335),rt2,rt1,rt1028,rt1029] [rt47,rt47,rt47,rt47,rt47,rt47,rt47,rt47,rt1,rt1,rt3,rt205,rt205,rt205,rt0,rt205,rt205,rt205,rt1,rt205,rt205,rt1030,rt1030,rt1028,rt1029],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt3,rt3,rt0,rt1,rt0,rt77,rt0,rt42,rt5,rt1,rt3,rt0,rt5,rt0,rt3,rt6,rt0,rt0,rt1,rt352,rt353,rt3,rt1,rt163,rt164] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt201,rt3,rt27,rt27,rt27,rt0,rt27,rt27,rt27,rt201,rt27,rt27,rt165,rt165,rt163,rt164],
quote90 11937 132275739844 4782094550 175538037 1488279 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,rt1,rt1,rt1,rt723,rt2,rt0,rt0,rt2,rt0,rt2,rt2,rt3,rt5,rt0,rt3,(97421159,2792728),(78128748,3515486),rt2,rt1,rt1031,rt1032] [rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt355,rt355,rt355,rt206,rt206,rt206,rt355,rt206,rt206,rt206,rt355,rt206,rt206,rt1033,rt1033,rt1031,rt1032],
quote90 11937 135225714690 1618176933 201793583 1270685 0 0 0 0 0 0 [rt2,rt1,rt2,rt8,rt1,rt141,rt2,rt91,rt1,rt0,rt0,rt1,rt0,rt3,rt3,rt2,rt0,rt1,rt3,rt724,rt725,rt0,rt1,rt307,rt308] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt0,rt3,rt179,rt49,rt49,rt49,rt179,rt49,rt49,rt49,rt179,rt49,rt49,rt309,rt309,rt307,rt308],
quote90 10181 135225714690 221058815 201793583 1270685 0 0 0 0 0 0 [rt2,rt1,rt8,rt1,rt2,rt0,rt2,rt91,rt2,rt3,rt0,rt0,rt3,rt2,rt1,rt1,rt0,rt5,rt1,rt724,rt725,rt2,rt1,rt307,rt308] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt179,rt179,rt179,rt49,rt49,rt49,rt179,rt49,rt49,rt49,rt179,rt49,rt49,rt309,rt309,rt307,rt308],
quote90 11937 135225714690 3423342253 201793583 1270685 0 0 0 0 0 0 [rt8,rt0,rt1,rt1,rt2,rt141,rt2,rt91,rt1,rt0,(229392576,1111752),rt3,rt0,rt0,rt3,rt2,rt2,rt1,rt0,rt724,rt725,rt1,rt1,rt307,rt308] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt179,rt179,rt0,rt49,rt49,rt49,rt0,rt49,rt49,rt49,rt179,rt49,rt49,rt309,rt309,rt307,rt308]]
private theorem success : checkAll pk2_29_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨29661557853801400,48132553564738728,43488549524542240,55717220549678160,38321221566204640,52041907704778896,50248904234843080,57727265687615936⟩,⟨29661557424952080,44734373221775840,39063911761055848,50672875370821336,35460439375222104,47937467066893312,43997929790725680,53011105295338616⟩,⟨25558898977833740,34671034761307864,35745433491537180,43074045530813768,32321770882227788,41018546190331824,39168419382808888,45528422714311128⟩,⟨16932807435951016,33727834869234272,35646219213543092,42315455991209744,29247282231476432,40118339750971976,39168405475340512,44870092672529360⟩,⟨14144807885909556,31591466283465696,33944985158364800,40569318597901824,26732266823860596,38006525419789976,37825502498242328,43338391916775264⟩,⟨14144806079293372,31591464476849512,29984947897257572,38773746328398416,25301871956113616,37277539620409672,34968000640898408,41874486074129792⟩,⟨11644519970281200,28344650216368932,29984933293721288,37138148160322464,24443621515898848,34533160209239052,34584674287851288,40323719540983408⟩,⟨11644519739851124,28344649985938856,27692381397861200,36038960686898200,23377029490000632,34017450812736468,32848320705671660,39303154501819704⟩,⟨6186618013610199,27168343559770588,25399813220347088,34729510238454108,18778676505561312,32583766665906232,30324715558539736,37726587286024800⟩,⟨6186617432039283,24804204888491460,25399812638776172,33678276190054232,18778675923990396,31028262967676728,30324714976968820,36892572988680928⟩,⟨6186617016850959,24804204473303136,25399812223587848,33678275774865908,18778675508802072,31028262552488404,30324714561780496,36892572573492600⟩,⟨5529649847346069,22499154850535696,25399797238285916,32653308159405736,18776871631560128,29511632028444356,30324699576478564,36079394215312016⟩,⟨5529649498192041,22499154501381668,22088105657308580,29246852535546532,17795595594686540,28992188925371172,27932508971379152,34686706249119060⟩,⟨10698489412,15551494484175216,11346224037373692,22010147365803572,12889216795985288,20865443440727752,20512535089782596,26153701378601492⟩,⟨10541959168,6305630731332107,6955941721557246,13261561910930184,8138616165293420,14511289964349814,15094547344891498,21467221143947892⟩]
private theorem credit : claim92 pk2_29_4_0_0 mn introIndices startCap (flat92 58923312123308848) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_4_0_0 lg 58923312123308848 ≤ 103725916077434681 := by decide +kernel
theorem cert : Cert pk2_29_4_0_0 vx1 103725916077434681 := approve _ lg mn tickets _ success 58923312123308848 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_4_0_0 103725916077434681 ≤ 107663071421192692 := by decide +kernel
end pk2_29_4_0_0_v
namespace pk2_29_4_4_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1252789134921,49211167554,18903080818,0],
![16729778820,0,0,0],
![0,161694191604,0,0],
![1071734507831,0,0,1163389650],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,1731429711],
vx0,
vx0,
![14153869824756,670518399485,150719434231,0],
![0,1206660058,38949546781,0],
![29938890983030,556328496381,0,0],
vx24] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx46
  | some i => match i.val with
    | 1 => ![339162341193,51041093397,8669967059,546762934]
    | 3 => ![693339279800,59411799342,14014070183,259534836]
    | 4 => ![594651716800,55292408863,12524991525,305435323]
    | 5 => vx47
    | 7 => vx47
    | 9 => ![1389164622482,119582646197,20960835850,664290286]
    | 10 => ![1294739629451,116673410065,19536075370,714398485]
    | 12 => ![1413776687451,120026385589,21332201082,651420038]
    | 13 => ![1294739441872,116673410065,19536075456,714398485]
    | 15 => ![1501512618572,121608412157,22908465245,612627138]
    | 16 => ![1956567868132,135393372024,29522269770,504485135]
    | 17 => vx47
    | 18 => ![1383724224122,118305762377,20878747784,667135400]
    | 23 => vx46
    | 24 => vx46
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt5,rt0,rt3,rt3,rt704,rt426,rt880,rt427,rt0,rt1,(155334026,1703194),rt1,(257562405,967285),rt1,(249047965,1000687),rt0,rt0,rt1,rt1,(70905385,3885945),(58823160,4710870),rt1,rt1014,rt178,rt198] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt356,rt356,rt356,rt207,rt207,rt207,rt356,rt207,rt207,rt207,rt356,rt207,rt207,rt438,rt438,rt178,rt198],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt0,rt2,rt3,rt2,rt3,rt428,rt0,rt429,rt1,rt0,rt0,rt2,rt5,rt2,rt0,rt3,rt1,rt3,rt0,(83479745,3281970),(65575045,4209917),rt2,(198960446,1294165),rt1034,rt1035] [rt34,rt34,rt34,rt34,rt34,rt34,rt34,rt34,rt357,rt357,rt357,rt208,rt208,rt208,rt357,rt208,rt208,rt208,rt357,rt208,rt208,rt1036,rt1036,rt1034,rt1035],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt1,rt624,rt1,rt708,rt881,rt430,rt431,rt432,rt0,rt3,rt3,rt1,rt5,rt2,rt5,rt0,rt1,rt0,rt0,(79976031,3427805),(63693702,4342326),rt1,(197844423,1303414),rt1037,rt1038] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt358,rt358,rt358,rt209,rt209,rt209,rt358,rt209,rt209,rt209,rt358,rt209,rt209,rt1039,rt1039,rt1037,rt1038],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt6,rt3,rt0,rt3,rt0,rt102,rt3,rt62,rt3,rt3,rt0,rt0,rt5,rt3,rt6,rt6,rt5,rt6,rt9,rt359,rt360,rt0,rt416,rt180,rt181] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt108,rt108,rt3,rt28,rt28,rt28,rt3,rt28,rt28,rt28,rt3,rt28,rt28,rt361,rt362,rt180,rt181],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt0,rt2,rt3,(296001089,832137),rt1,rt102,rt1,rt62,rt3,rt0,rt5,rt2,rt0,rt1,rt3,rt0,rt0,rt3,rt0,rt359,rt360,rt2,rt416,rt180,rt181] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt108,rt108,rt108,rt28,rt28,rt28,rt108,rt28,rt28,rt28,rt108,rt28,rt28,rt361,rt362,rt180,rt181],
quote90 11937 119581783109 4797612532 169410302 1542348 0 0 0 0 0 0 [rt1,rt2,rt0,rt2,rt2,(211725552,1211581),rt0,(129387823,2063612),rt5,rt0,rt0,rt0,rt3,rt3,rt2,rt1,rt1,rt0,rt2,(93797404,2902929),(71115179,3874485),(301079456,814282),(202246886,1266928),rt1040,rt1041] [rt124,rt124,rt124,rt124,rt124,rt124,rt124,rt124,rt442,rt442,rt442,rt210,rt210,rt210,rt442,rt210,rt210,rt210,rt0,rt210,rt210,rt1042,rt1042,rt1040,rt1041],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt9,rt1,rt5,rt5,rt1,rt102,rt0,rt62,rt0,rt5,rt3,rt5,rt1,rt0,rt5,rt1,rt1,rt3,rt0,rt359,rt360,rt5,rt416,rt180,rt181] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt9,rt5,rt28,rt28,rt28,rt6,rt28,rt28,rt28,rt6,rt28,rt28,rt361,rt362,rt180,rt181],
quote90 11937 120025574463 4589789712 172411763 1514188 0 0 0 0 0 0 [rt1,rt2,rt2,rt2,rt0,(215476716,1190385),rt2,rt883,rt2,rt1,(207398323,1236033),rt0,rt2,rt0,rt5,rt3,rt3,rt2,rt0,(94671205,2872646),(71584372,3848857),rt2,(202525214,1264621),rt1043,rt1044] [rt63,rt63,rt63,rt63,rt63,rt63,rt63,rt63,rt0,rt5,rt3,rt211,rt211,rt211,(178032153,1467609),rt211,rt211,rt211,rt0,rt211,rt211,rt1045,rt1045,rt1043,rt1044],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt0,rt1,rt3,rt1,rt3,rt3,rt3,rt62,rt54,rt0,rt3,rt6,rt0,rt11,rt0,rt6,rt6,rt0,rt3,rt359,rt360,rt3,rt3,rt180,rt198] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt108,rt108,rt108,rt28,rt28,rt28,rt3,rt28,rt28,rt28,rt3,rt28,rt28,rt361,rt362,rt180,rt198],
quote90 11937 121607588752 4462415996 183111285 1425515 0 0 0 0 0 0 [rt5,rt5,rt54,rt1,rt0,rt0,rt0,(141410226,1882455),rt0,rt1,rt3,rt0,rt3,rt1,rt6,rt3,rt5,rt6,rt6,(98380062,2764913),(73256938,3757497),rt1,(203517389,1257962),rt1046,rt1047] [rt212,rt212,rt212,rt212,rt212,rt212,rt212,rt212,rt3,(185006773,1409807),rt3,rt213,rt213,rt213,(185006773,1409807),rt213,rt213,rt213,rt3,rt213,rt213,rt1048,rt1048,rt1046,rt1047],
quote90 11937 135392576966 974743156 238605832 1059691 0 0 0 0 0 0 [rt2,rt2,rt3,rt2,rt0,rt2,rt2,rt884,rt0,rt0,rt3,rt2,rt0,rt2,rt3,rt3,rt0,rt0,rt0,(113941955,2365027),(81931928,3345136),rt2,(208663444,1228884),rt1049,rt1050] [rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt1,rt1,rt890,rt214,rt214,rt214,rt1,rt214,rt214,rt214,rt1,rt214,rt214,rt1051,rt1051,rt1049,rt1050],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,rt3,rt102,rt5,rt62,rt11,rt3,rt9,rt0,rt0,rt1,rt0,rt5,rt0,rt3,rt0,rt359,rt360,rt0,rt416,rt180,rt181] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt108,rt108,rt108,rt28,rt28,rt28,rt108,rt28,rt28,rt28,rt5,rt28,rt28,rt361,rt362,rt180,rt181],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt1,rt2,rt0,rt2,rt1,rt991,rt1,rt992,rt0,rt8,rt1,rt0,rt0,rt0,rt1,rt3,rt0,rt0,rt2,(93604256,2909623),(71011467,3880150),rt1,(202185363,1267438),rt1052,rt1053] [rt82,rt82,rt82,rt82,rt82,rt82,rt82,rt82,rt363,rt363,rt363,rt215,rt215,rt215,rt363,rt215,rt215,rt215,rt363,rt215,rt215,(119409254,2254268),(119847481,2245849),rt1052,rt1053],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt1,rt188,rt2,rt123,rt0,rt3,rt5,rt2,rt1,rt2,rt1,rt0,rt3,rt3,rt2,rt726,rt727,rt1,rt891,rt310,rt311] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt103,rt103,rt103,rt50,rt50,rt50,rt103,rt50,rt50,rt50,rt103,rt50,rt50,rt312,rt312,rt310,rt311],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt8,rt2,rt0,rt1,rt0,rt1,rt1,rt123,rt0,rt2,rt3,rt0,rt3,rt0,rt1,rt0,rt0,rt0,rt0,rt726,rt727,rt2,rt891,rt310,rt311] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt103,rt103,rt103,rt50,rt50,rt50,rt103,rt50,rt50,rt50,rt103,rt50,rt50,rt312,rt312,rt310,rt311],
quote90 11937 122988577743 3939905201 192451227 1348110 0 0 0 0 0 0 [rt0,rt8,rt2,rt1,rt1,rt188,rt1,rt123,rt1,rt1,rt1,rt2,rt1,rt2,rt0,rt3,rt3,rt3,rt1,rt726,rt727,rt2,rt891,rt310,rt311] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt103,rt103,rt103,rt50,rt50,rt50,rt103,rt50,rt50,rt50,rt103,rt50,rt50,rt312,rt312,rt310,rt311]]
private theorem success : checkAll pk2_29_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨24582319725028132,43053315435965472,38409311395768976,50637982420904896,33241983437431376,46962669576005632,45169666106069824,52648027558842672⟩,⟨24582319244888752,39655135041712512,33984673580992528,45593637190758016,30381201195158784,42858228886829992,38918691610662360,47931867115275288⟩,⟨22892054853725064,31377837884889964,30666195097510228,37994807136786832,28247056502726984,36011035377874040,34089180988781864,40449184320284176⟩,⟨15605963009983636,30499473024455020,30666183217494108,37236219624635072,26447998753616984,35207383579202344,34089169108765744,39790856305954656⟩,⟨13139633815566838,28604982579866260,29297059635440340,35691805737967100,24278117111422716,33533145004609772,32964939100885144,38315405859180464⟩,⟨13139633275695382,28604982039994804,26065573931594180,34274440566475476,23012379833385820,32973126007381096,30640983227720404,37008440354995000⟩,⟨10684243470522280,25726888990466360,26065561481699936,32746769079148168,22131945106394368,30704621086601988,30289016216585676,35586784728981344⟩,⟨10684242711142408,25726888231086488,24142895970922860,31869283308683068,21177969210691820,30289809319210816,28842174435306140,34717577663835664⟩,⟨5717230046553774,25082904041562820,22220218397476240,30798472702477972,17008914912095356,29178788129874168,26671248991759084,33373191756158112⟩,⟨5717229038610190,22900855259533712,22220217389532656,29831907829182080,17008913904151772,27807533801617480,26671247983815500,32618042267718864⟩,⟨5717228857833898,22900855078757420,22220217208756364,29831907648405788,17008913723375480,27807533620841188,26671247803039208,32618042086942572⟩,⟨5457134659312603,20773345686118316,22002052360487132,28889495066781576,17008900910469764,26470548820630192,26671234990133492,31881759505553584⟩,⟨5457125629545519,20773336656351232,19244557047190964,26190427653360976,16153205491728078,26048524743862228,24630001398948516,30724838505726772⟩,⟨5457125211259607,14502568679989068,7712492792011564,19809015598916292,11874773128569142,18999335381491072,18235403195403404,23365545123887824⟩,⟨7145524780,6051877616359021,5967805497461446,12019675968295688,7244528952664143,13363453019772048,13212327304600810,19331251371708716⟩]
private theorem credit : claim92 pk2_29_4_4_0 mn introIndices startCap (flat92 53844072208475216) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_4_4_0 lg 53844072208475216 ≤ 96196480506964972 := by decide +kernel
theorem cert : Cert pk2_29_4_4_0 vx1 96196480506964972 := approve _ lg mn tickets _ success 53844072208475216 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_4_4_0 96196480506964972 ≤ 100133635850722983 := by decide +kernel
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
![2289100272107,53477479229,20690515713,0],
vx0,
![0,127629410396,0,0],
![0,0,0,987636982],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,692703983846,148833362563,0],
![13960746819695,0,0,1855494643],
![0,413053198081,0,0],
![29938890983030,0,38949546781,0],
![22461283544191,152094843530,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx48
  | some i => match i.val with
    | 1 => ![339162342397,51041099859,8669967106,546762984]
    | 3 => ![738601170142,59411246451,13243075906,259539130]
    | 4 => ![914801211502,70584567528,17473386690,193368364]
    | 5 => vx49
    | 7 => ![1706379934428,131726359664,19536080264,714398421]
    | 9 => ![1812563279358,132296482377,24508521750,671536524]
    | 10 => vx49
    | 12 => ![1824266748718,132366370314,20885748050,666892902]
    | 13 => vx49
    | 15 => ![1904719821078,133046682908,24787907592,637259330]
    | 16 => ![2680876869977,146064334041,29242604173,466363102]
    | 17 => ![1706379934428,131726359664,19536080128,714398421]
    | 18 => ![1809221468208,132276538866,20713496718,672862692]
    | 23 => vx48
    | 24 => vx48
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt889,rt0,rt0,rt0,rt333,rt334,rt335,rt336,rt1,rt1,(165056045,1592103),rt0,rt1,rt1,rt0,rt2,rt3,rt3,rt1,(75343201,3647702),(62504779,4426079),rt1,rt1014,rt178,rt198] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt351,rt351,rt351,rt199,rt199,rt199,rt351,rt199,rt199,rt199,rt351,rt199,rt199,rt438,rt438,rt178,rt198],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt1,rt1,rt3,rt623,rt1,rt337,(198793368,1295549),rt338,rt2,rt3,rt0,rt0,rt1,rt5,rt1,rt0,rt3,rt1,rt5,(86103457,3174896),(70119519,3928871),rt2,(199472297,1289923),rt1015,rt1016] [rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt439,rt439,rt439,rt200,rt200,rt200,rt5,rt200,rt200,rt200,rt439,rt200,rt200,rt1017,rt1017,rt1015,rt1016],
quote90 11937 70583781400 7703906978 264748229 942020 264748229 942020 189008483 1376642 154631687 1711220 [rt2,rt1,rt1,rt1,rt1,(203371493,1258787),(251672253,987994),(124282565,2160641),rt2,rt1,rt1,rt1,rt3,rt0,rt0,rt2,rt5,rt0,rt0,(96057129,2832293),(73478523,3745393),rt2,(201464878,1273409),(142163160,1871109),(143004705,1858428)] [rt216,rt216,rt216,rt216,rt216,rt216,rt216,rt216,(180638406,1446010),rt0,rt3,rt443,rt443,rt443,rt5,rt443,rt443,rt443,(180638406,1446010),rt443,rt443,(119420406,2254054),(119420406,2254054),(142163160,1871109),(143004705,1858428)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt3,rt1,rt0,rt0,rt0,rt0,rt0,rt42,rt11,rt3,rt0,rt5,rt11,rt1,rt9,rt3,rt5,rt5,rt3,rt352,rt353,rt0,rt720,rt163,rt164] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt0,rt5,rt27,rt27,rt27,rt0,rt27,rt27,rt27,rt3,rt27,rt27,rt165,rt165,rt163,rt164],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt1,rt2,rt5,rt2,rt1,rt77,rt719,rt42,rt0,rt3,rt3,rt8,rt3,rt1,rt3,rt1,rt1,rt3,rt0,rt352,rt353,(298672833,822743),rt720,rt163,rt164] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt201,rt201,rt201,rt27,rt27,rt27,rt201,rt27,rt27,rt27,rt201,rt27,rt27,rt165,rt165,rt163,rt164],
quote90 11937 132295694275 4333975687 207699265 1234332 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt1,rt1,rt2,rt628,rt0,rt2,(232984691,1091454),rt1,rt0,rt8,rt1,rt5,rt2,rt5,rt2,(106350630,2546142),(78192456,3512462),rt2,(204261210,1253759),rt1018,rt1019] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt415,rt415,rt415,rt202,rt202,rt202,rt415,rt202,rt202,rt202,rt415,rt202,rt202,rt1020,rt1020,rt1018,rt1019],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt11,rt1,rt5,rt0,rt0,rt77,rt1,rt42,rt0,rt5,rt3,rt5,rt1,rt0,rt1,rt1,rt0,rt3,rt1,rt352,rt353,rt0,rt720,rt163,rt164] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt9,rt5,rt27,rt27,rt27,rt6,rt27,rt27,rt27,rt9,rt27,rt27,rt165,rt165,rt163,rt164],
quote90 11937 132365576532 4120822489 176997794 1476181 0 0 0 0 0 0 [rt0,rt2,rt2,rt2,rt3,rt1021,rt2,rt721,rt0,rt0,rt1,rt1,rt0,rt1,rt1,rt5,rt1,rt1,rt0,(97826456,2780971),(78415566,3501872),rt1,(204393560,1253011),rt1022,rt1023] [rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt354,rt354,rt354,rt203,rt203,rt203,rt354,rt203,rt203,rt203,rt354,rt203,rt203,rt1024,rt1024,rt1022,rt1023],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt0,rt5,rt0,rt0,rt3,rt3,rt3,rt42,rt3,rt0,rt6,rt3,rt5,rt5,rt0,rt6,rt9,rt3,rt5,rt352,rt353,rt1,rt1,rt163,rt164] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt201,rt0,rt27,rt27,rt27,rt0,rt27,rt27,rt27,rt3,rt27,rt27,rt165,rt165,rt163,rt164],
quote90 11937 133045887317 4021625026 210066943 1220953 0 0 0 0 0 0 [rt6,rt0,rt9,rt0,rt0,rt0,rt5,rt3,rt3,rt1,rt0,rt0,rt6,rt1,rt6,rt1,rt5,rt3,rt6,(107008008,2530458),(79949291,3429074),rt2,(205303374,1247870),rt1025,rt1026] [rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt0,rt0,rt0,rt204,rt204,rt204,(201231873,1275340),rt204,rt204,rt204,rt0,rt204,rt204,rt1027,rt1027,rt1025,rt1026],
quote90 11937 146063494613 338272689 202924386 1261313 0 0 0 0 0 0 [rt2,rt2,rt5,rt2,rt2,rt2,rt2,rt722,rt2,rt3,rt1,rt3,rt1,rt1,rt0,rt2,rt5,rt0,rt1,(117489647,2291147),(94745633,2870335),rt1,rt1,rt1028,rt1029] [rt47,rt47,rt47,rt47,rt47,rt47,rt47,rt47,rt3,rt3,rt0,rt205,rt205,rt205,rt3,rt205,rt205,rt205,(220942920,1159497),rt205,rt205,rt1030,rt1030,rt1028,rt1029],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt1,rt0,rt0,rt5,rt3,rt77,rt719,rt42,rt6,rt0,rt6,rt0,rt0,rt1,rt0,rt3,rt1,rt0,rt3,rt352,rt353,rt0,rt720,rt163,rt164] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt201,rt0,rt3,rt27,rt27,rt27,rt0,rt27,rt27,rt27,rt0,rt27,rt27,rt165,rt165,rt163,rt164],
quote90 11937 132275739844 4782094550 175538037 1488279 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,rt2,(209227178,1225698),rt2,rt723,rt8,rt2,rt0,rt1,rt3,rt1,rt2,rt1,rt3,rt1,rt0,(97421159,2792728),(78128748,3515486),rt1,(204223418,1253973),rt1031,rt1032] [rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt355,rt355,rt355,rt206,rt206,rt206,rt355,rt206,rt206,rt206,rt355,rt206,rt206,rt1033,rt1033,rt1031,rt1032],
quote90 11937 135225714690 1618176933 201793583 1270685 0 0 0 0 0 0 [rt2,rt2,rt8,rt2,rt1,rt141,rt2,rt91,rt2,rt0,rt3,rt1,rt0,rt1,rt1,rt8,rt3,rt0,rt5,rt724,rt725,rt1,(207283633,1236681),rt307,rt308] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt3,rt3,rt0,rt49,rt49,rt49,rt0,rt49,rt49,rt49,rt179,rt49,rt49,rt309,rt309,rt307,rt308],
quote90 10181 135225714690 221058815 201793583 1270685 0 0 0 0 0 0 [rt2,rt2,rt2,rt1,rt2,rt141,rt2,rt91,rt2,rt1,rt0,rt3,rt0,rt2,rt0,rt2,rt0,rt0,rt0,rt724,rt725,(305427289,798995),(207283633,1236681),rt307,rt308] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt179,rt179,rt179,rt49,rt49,rt49,rt179,rt49,rt49,rt49,rt179,rt49,rt49,rt309,rt309,rt307,rt308],
quote90 11937 135225714690 2702708722 201793583 1270685 0 0 0 0 0 0 [rt0,rt2,rt0,rt1,rt1,rt141,rt2,rt91,rt2,rt5,rt0,rt0,rt0,rt0,rt0,rt2,rt1,rt3,rt3,rt724,rt725,rt2,(207283633,1236681),rt307,rt308] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt0,rt3,rt0,rt49,rt49,rt49,rt0,rt49,rt49,rt49,rt179,rt49,rt49,rt309,rt309,rt307,rt308]]
private theorem success : checkAll pk2_29_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨27965169726538176,46436165437475504,41792161397279016,54020832422414936,36624833438941416,50345519577515680,48552516107579864,56030877560352712⟩,⟨27965169297683144,43037985094506904,37367523633786912,48976487243552400,33764051247953168,46241078939624384,42301541663456752,51314717168069672⟩,⟨23862510757560624,32974646541034744,34049045271264060,41377657310540656,30640518724540936,39320410362049728,37472031162535776,43832034494038016⟩,⟨15236419215671546,32031446648954800,33949830993263624,40619067770930280,27550894011196964,38421951530692512,37472017255061048,43173704452249896⟩,⟨12448419610605246,29895078008161388,32248596883060488,38872930322597520,25035878548556288,36310137144485664,36129114222938008,41642003641470952⟩,⟨12448418723125494,29895077120681636,28288560541089692,37077358972230544,23605484599945736,35581152264241796,33271613284730524,40178098717961912⟩,⟨9948132614106730,26648262860194460,28288545937546816,35441760804148004,22747234159724376,32836772853064576,32888286931676812,38627332184808944⟩,⟨9948132383673662,26648262629761392,25995994041683740,34342573330720744,21680642133823172,32321063456559000,31151933349494196,37606767145642240⟩,⟨4490230657426012,25471956203586396,23703425864162904,33033122882269932,17082289149377126,30887379309722044,28628328202355556,36030199929840624⟩,⟨4490230075854100,23107817532306276,23703425282590992,31981888833869056,17082288567805214,29331875611491548,28628327620783644,35196185632495752⟩,⟨4490229656167120,23107817112619296,23703424862904012,31981888414182076,17082288148118234,29331875191804568,28628327201096664,35196185212808772⟩,⟨3833262480136285,20802767483325900,23703409871076124,30956920792195952,17080484264350342,27815244661234560,28628312209268776,34383006848102236⟩,⟨3833262130978989,20802767134168604,20391718290095524,27550465168333516,16099208227473486,27295801558158108,26236121604166092,32990318881906008⟩,⟨3833261770873585,10090792576968742,13768335466343504,20313759998588568,11192829428770284,19169056073512744,18816147722567592,24457314011386488⟩,⟨9326779068,6097781073955203,6199753939800118,12297525686976252,7406263806851824,13571089163711416,13606008419872874,19770833776732464⟩]
private theorem credit : claim92 pk2_29_5_0_0 mn introIndices startCap (flat92 57226923996063696) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_5_0_0 lg 57226923996063696 ≤ 102029527950188954 := by decide +kernel
theorem cert : Cert pk2_29_5_0_0 vx1 102029527950188954 := approve _ lg mn tickets _ success 57226923996063696 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_5_0_0 102029527950188954 ≤ 105817696106797021 := by decide +kernel
end pk2_29_5_0_0_v
namespace pk2_29_5_4_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1252789134921,49211167554,18903080818,0],
![0,161694191604,0,0],
![1088464286650,0,0,0],
![0,0,0,1163389650],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,1731429711],
![14153869824756,670518399485,150719434231,0],
![0,557535156439,38949546781,0],
![29938890983030,0,0,0],
vx24] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx50
  | some i => match i.val with
    | 1 => ![339162341194,51041093397,8669967059,546762934]
    | 3 => ![693339279801,59411799342,14014070183,259534836]
    | 4 => ![594651716801,55292408863,12524991525,305435323]
    | 5 => vx25
    | 7 => vx25
    | 9 => ![1389164622483,119582646197,20960835730,664290286]
    | 10 => ![1294739629452,116673410065,19536075370,714398485]
    | 12 => ![1413776687452,120026385589,21332201082,651420038]
    | 13 => vx25
    | 15 => ![1501512618573,121608412157,22908465245,612627138]
    | 16 => ![1956567868133,135393372024,29522269770,504485135]
    | 17 => vx25
    | 18 => ![1383724224123,118305762377,20878747784,667135400]
    | 23 => vx50
    | 24 => vx50
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,rt3,rt0,rt3,rt3,rt426,rt5,rt427,rt0,rt2,rt5,rt0,rt2,rt0,(249047965,1000687),rt0,(198255280,1300009),rt3,rt2,(70905385,3885945),(58823160,4710870),rt2,rt1014,rt178,rt198] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt356,rt356,rt356,rt207,rt207,rt207,rt356,rt207,rt207,rt207,rt356,rt207,rt207,rt438,rt438,rt178,rt198],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt1,rt1,rt0,rt1,rt3,rt428,rt5,rt429,rt3,rt5,rt0,rt2,rt3,rt1,rt1,rt1,rt0,rt3,rt5,(83479745,3281970),(65575045,4209917),rt2,(198960446,1294165),rt1034,rt1035] [rt34,rt34,rt34,rt34,rt34,rt34,rt34,rt34,rt357,rt357,rt357,rt208,rt208,rt208,rt357,rt208,rt208,rt208,rt357,rt208,rt208,rt1036,rt1036,rt1034,rt1035],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt1,rt624,rt2,rt708,rt881,rt430,rt431,rt432,rt0,rt1,rt0,rt2,rt3,rt8,rt0,rt0,rt5,rt3,rt3,(79976031,3427805),(63693702,4342326),rt1,(197844423,1303414),rt1037,rt1038] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt358,rt358,rt358,rt209,rt209,rt209,rt358,rt209,rt209,rt209,rt358,rt209,rt209,rt1039,rt1039,rt1037,rt1038],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt5,rt6,rt0,rt3,rt0,rt0,rt1,rt62,rt6,rt5,(198139943,1300964),rt0,rt3,rt0,rt6,rt6,rt5,rt6,rt3,rt359,rt360,rt3,rt416,rt178,rt181] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt3,rt108,rt28,rt28,rt28,rt3,rt28,rt28,rt28,rt5,rt28,rt28,rt361,rt362,rt178,rt181],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt0,rt2,rt3,(296001089,832137),rt2,rt102,rt882,rt62,rt3,rt0,rt0,rt2,rt5,rt1,rt1,rt0,rt3,rt0,rt0,rt359,rt360,rt2,rt416,rt180,rt181] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt108,rt108,rt108,rt28,rt28,rt28,rt108,rt28,rt28,rt28,rt108,rt28,rt28,rt361,rt362,rt180,rt181],
quote90 11937 119581783109 4797612532 169410302 1542348 0 0 0 0 0 0 [rt3,rt2,rt0,rt1,rt1,(211725552,1211581),rt2,(129387823,2063612),rt3,rt3,rt0,rt1,rt1,rt0,rt1,rt5,rt2,rt0,rt2,(93797404,2902929),(71115179,3874485),rt2,(202246886,1266928),rt1040,rt1041] [rt124,rt124,rt124,rt124,rt124,rt124,rt124,rt124,rt442,rt442,rt442,rt210,rt210,rt210,rt442,rt210,rt210,rt210,rt5,rt210,rt210,rt1042,rt1042,rt1040,rt1041],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt9,rt3,rt9,rt1,rt0,rt102,rt0,rt62,rt3,rt9,(198139943,1300964),rt3,rt0,rt1,rt0,rt3,rt3,rt0,rt0,rt359,rt360,rt1,rt416,rt180,rt181] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt6,rt6,rt3,rt28,rt28,rt28,rt5,rt28,rt28,rt28,rt6,rt28,rt28,rt361,rt362,rt180,rt181],
quote90 11937 120025574463 4589789712 172411763 1514188 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,rt0,rt0,rt2,rt883,rt0,rt0,rt1,rt0,rt2,rt0,rt1,rt3,rt0,rt2,rt1,(94671205,2872646),(71584372,3848857),rt2,(202525214,1264621),rt1043,rt1044] [rt63,rt63,rt63,rt63,rt63,rt63,rt63,rt63,rt3,rt0,(178032153,1467609),rt211,rt211,rt211,rt0,rt211,rt211,rt211,rt3,rt211,rt211,rt1045,rt1045,rt1043,rt1044],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt0,rt0,rt0,rt3,rt0,rt0,rt0,rt62,rt0,rt0,rt3,rt6,rt0,rt6,rt3,rt5,rt6,rt1,rt3,rt359,rt360,rt0,rt416,rt180,rt181] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt108,rt3,rt5,rt28,rt28,rt28,rt108,rt28,rt28,rt28,rt108,rt28,rt28,rt361,rt362,rt180,rt181],
quote90 11937 121607588752 4462415996 183111285 1425515 0 0 0 0 0 0 [rt5,rt3,rt6,rt3,rt0,rt3,rt0,(141410226,1882455),rt3,rt0,rt0,rt5,rt3,rt0,rt3,rt5,rt6,rt9,rt9,(98380062,2764913),(73256938,3757497),rt2,(203517389,1257962),rt1046,rt1047] [rt212,rt212,rt212,rt212,rt212,rt212,rt212,rt212,rt0,rt0,rt0,rt213,rt213,rt213,rt0,rt213,rt213,rt213,(185006773,1409807),rt213,rt213,rt1048,rt1048,rt1046,rt1047],
quote90 11937 135392576966 974743156 202924386 1261313 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,rt1,rt2,rt1,rt884,rt1,rt0,rt0,rt1,rt1,rt2,rt3,rt1,rt0,rt0,rt3,(113941955,2365027),(81931928,3345136),rt2,(208663444,1228884),rt1049,rt1050] [rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt1,rt890,rt890,rt214,rt214,rt214,rt890,rt214,rt214,rt214,rt890,rt214,rt214,rt1051,rt1051,rt1049,rt1050],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt5,rt0,rt0,rt0,rt1,rt102,rt0,rt62,rt5,rt1,rt5,rt1,rt0,rt0,rt1,rt9,rt1,rt0,rt3,rt359,rt360,rt0,rt416,rt180,rt181] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt108,rt108,rt108,rt28,rt28,rt28,rt3,rt28,rt28,rt28,rt108,rt28,rt28,rt361,rt362,rt180,rt181],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt0,rt2,rt3,rt1,(286010200,867264),rt991,rt1,rt992,rt3,rt8,rt3,rt1,rt1,rt3,rt8,rt3,rt0,rt0,rt2,(93604256,2909623),(71011467,3880150),rt1,(202185363,1267438),rt1052,rt1053] [rt82,rt82,rt82,rt82,rt82,rt82,rt82,rt82,rt363,rt363,rt363,rt215,rt215,rt215,rt363,rt215,rt215,rt215,rt363,rt215,rt215,(119409254,2254268),(119847481,2245849),rt1052,rt1053],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt2,rt8,rt2,rt2,rt2,rt0,rt1,rt123,rt3,rt1,rt0,rt2,rt0,rt1,rt0,rt3,rt0,rt3,rt3,rt726,rt727,rt2,rt891,rt310,rt311] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt103,rt103,rt103,rt50,rt50,rt50,rt103,rt50,rt50,rt50,rt103,rt50,rt50,rt312,rt312,rt310,rt311],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt1,rt2,rt2,rt2,rt713,rt188,rt1,rt123,rt1,rt0,rt0,rt2,rt0,rt0,rt5,rt0,rt0,rt0,rt2,rt726,rt727,rt2,rt891,rt310,rt311] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt103,rt103,rt0,rt50,rt50,rt50,rt103,rt50,rt50,rt50,rt0,rt50,rt50,rt312,rt312,rt310,rt311],
quote90 11937 122988577743 3282310445 192451227 1348110 0 0 0 0 0 0 [rt0,rt1,rt5,rt1,rt0,rt1,rt2,rt123,rt1,rt3,rt0,rt2,rt1,rt2,rt0,rt1,rt1,rt0,rt0,rt726,rt727,rt1,rt0,rt310,rt311] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt103,rt103,rt103,rt50,rt50,rt50,rt103,rt50,rt50,rt50,rt103,rt50,rt50,rt312,rt312,rt310,rt311]]
private theorem success : checkAll pk2_29_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22954364846003424,41425360556940752,36781356516744272,49010027541880192,31614028558406660,45334714696980912,43541711227045104,51020072679817952⟩,⟨22954364365858324,38027180162682080,32356718701962100,43965682311727584,28753246316128348,41230274007799560,37290736731631928,46303912236244856⟩,⟨13978020010967608,30591132942961120,29038240218478080,36366852257754688,26619101623694832,34383080498841884,32461226109749780,38821229441252024⟩,⟨13978008130945120,28871518145416496,29038228338455592,35608264745596548,24820043874578464,33579428700163824,32461214229727292,38162901426916144⟩,⟨11511678936521356,26977027700820764,27669104756394852,34063850858921600,22650162232377232,31905190125564280,31336984221839720,36687450980134992⟩,⟨11511678400015420,26977027164314828,24437619055914216,32646485690795496,21384424957705856,31345171131701124,29013028352040496,35380485479314988⟩,⟨9056288594835676,24098934114779792,24437606606013376,31118814203461596,20503990230707764,29076666210915420,28661061340899176,33958829853294760⟩,⟨9056287835452816,24098933355396932,22514941095233304,30241328432993512,19550014335002228,28661854443521260,27214219559616628,33089622788146068⟩,⟨4089273910889319,23454947905898400,20592262261811816,29170516566813548,15380958776430896,27550831994209748,25043292856094700,31745235620493660⟩,⟨4089272902944707,21272899123868256,20592261253867204,28203951693516628,15380957768486284,26179577665952024,25043291848150088,30990086132053392⟩,⟨4089272722166579,21272898943090128,20592261073089076,28203951512738500,15380957587708156,26179577485173896,25043291667371960,30990085951275264⟩,⟨3829178523638055,19145389550443780,20374096224812584,27261538931107044,15380944774795200,24842592684955656,25043278854459004,30253803369879040⟩,⟨3829169493865179,19145380520670904,17616600911510622,24562471517680644,14525249356047720,24420568608181896,23002045263268220,29096882370046444⟩,⟨3829169075577327,12520864651761720,6731389945555016,18181059463234016,10246816992886852,17371379245808794,16607447059721140,21737588988205556⟩,⟨6353903658,5844028382541096,5280048209075185,11124070237712622,6512177164241598,12423252789152700,11792219019413124,17703294644324226⟩]
private theorem credit : claim92 pk2_29_5_4_0 mn introIndices startCap (flat92 52216117329468584) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_5_4_0 lg 52216117329468584 ≤ 94568525627957734 := by decide +kernel
theorem cert : Cert pk2_29_5_4_0 vx1 94568525627957734 := approve _ lg mn tickets _ success 52216117329468584 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_5_4_0 94568525627957734 ≤ 98356693784565801 := by decide +kernel
end pk2_29_5_4_0_v
namespace pk2_29_8_0_0_v
private def lg : Ledger := ⟨vx1,vx14,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1523900824038,34701126993,20468072689,0],
vx0,
vx0,
![0,105125723959,0,943914744],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,27067211276,4072065196,1870492783],
![14485249214657,701678891798,145932612523,0],
![0,570385961054,37441147594,0],
![29925221619630,0,0,0],
vx24] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx26
  | some i => match i.val with
    | 1 => ![339162338038,51041126941,8669967149,546762889]
    | 3 => vx51
    | 4 => ![1441854811354,51596681600,19931799226,385046874]
    | 5 => vx4
    | 7 => vx4
    | 9 => ![2206070157595,144718737268,23136628862,659992670]
    | 10 => vx4
    | 12 => ![2171285159858,144480360298,22729980709,671514828]
    | 13 => vx4
    | 15 => ![2342662260484,145654827270,25263679790,620333964]
    | 16 => ![3153358555645,154765865646,30138695352,452860732]
    | 17 => vx4
    | 18 => ![2198087592355,144568671256,22880653749,662636870]
    | 23 => vx26
    | 24 => ![2701267335955,147375235750,25817768932,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt0,rt0,rt0,rt3,rt892,(148623596,1779873),rt893,rt0,rt2,(166793592,1572248),rt2,rt3,rt2,rt2,rt1,rt3,rt0,rt5,(76136340,3610056),(52766464,5266335),rt0,(195109771,1326077),rt178,rt198] [rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt263,rt263,rt263,rt125,rt125,rt125,rt263,rt125,rt125,rt125,rt263,rt125,rt125,rt728,rt728,rt178,rt198],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt3,rt2,rt0,rt894,rt0,rt895,rt0,rt896,rt3,rt1,rt3,rt0,rt1,rt0,rt5,rt2,rt0,rt5,rt0,(85758001,3188994),(60922762,4544774),rt2,(199948134,1285979),rt729,rt730] [rt65,rt65,rt65,rt65,rt65,rt65,rt65,rt65,rt264,rt264,rt264,rt150,rt150,rt150,rt264,rt150,rt150,rt150,rt264,rt150,(75934144,3619653),rt731,rt731,rt729,rt730],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt1,rt1,rt2,rt1,(317146853,757790),(233855731,1086532),rt2,(142911821,1859828),rt3,rt5,(224844273,1137452),rt5,rt0,rt3,rt1,rt3,rt0,rt3,rt5,(102634768,2641499),(73787748,3728503),rt2,(207579718,1235008),(143732192,1847466),(144078134,1842254)] [rt444,rt444,rt444,rt444,rt444,rt444,rt444,rt444,rt897,rt897,rt897,rt629,rt629,rt629,rt897,rt629,rt629,rt629,rt897,rt629,(91969066,2966294),(123045041,2184417),(123045041,2184417),(143732192,1847466),(144078134,1842254)],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt9,rt1,rt3,rt3,rt3,rt109,rt1,rt79,rt3,rt3,rt3,rt1,rt6,rt3,rt6,rt9,rt3,rt5,rt5,rt265,rt266,rt3,rt1,rt104,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt55,rt3,rt3,rt15,rt15,rt15,rt55,rt15,rt15,rt15,rt55,rt15,rt267,rt93,rt93,rt104,rt92],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt1,rt2,rt3,rt2,rt1,rt109,rt1,rt79,rt0,rt3,rt0,rt2,rt3,rt2,rt0,rt0,rt0,rt3,rt3,rt265,rt266,rt1,rt1,rt104,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt55,rt55,rt55,rt15,rt15,rt15,rt55,rt15,rt15,rt15,rt55,rt15,rt267,rt93,rt93,rt104,rt92],
quote90 11937 144717940854 3880974943 196073055 1318094 0 0 0 0 0 0 [rt1,rt2,rt3,rt1,rt1,rt1,rt0,(142818645,1861232),rt0,rt8,rt0,rt8,rt3,rt2,rt1,rt3,rt1,rt0,rt2,(102599251,2642529),(71106658,3874951),(305859911,797474),rt1,rt732,rt733] [rt126,rt126,rt126,rt126,rt126,rt126,rt126,rt126,rt268,rt268,rt268,rt127,rt127,rt127,rt268,rt127,rt127,rt127,rt268,rt127,rt127,rt734,rt734,rt732,rt733],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt11,rt0,rt0,rt3,rt5,rt109,rt3,rt79,rt0,rt6,rt0,rt6,rt1,rt0,rt1,rt0,rt2,rt5,rt3,rt265,rt266,rt0,rt445,rt104,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt55,rt55,rt55,rt15,rt15,rt15,rt5,rt15,rt15,rt15,rt3,rt15,rt267,rt93,rt93,rt104,rt92],
quote90 11937 144479554386 3660445050 192626884 1346654 0 0 0 0 0 0 [rt1,rt2,rt1,rt8,rt0,(229595702,1110604),rt2,(140308470,1899056),rt0,rt1,rt1,rt0,rt2,rt0,rt1,rt0,rt0,rt1,rt0,(101642432,2670283),(70443532,3911172),rt0,rt1,rt735,rt736] [rt128,rt128,rt128,rt128,rt128,rt128,rt128,rt128,rt269,rt269,rt269,rt129,rt129,rt129,rt269,rt129,rt129,rt129,rt269,rt129,rt129,rt737,rt737,rt735,rt736],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt1,rt3,rt1,rt3,rt0,rt109,rt0,rt79,rt11,rt0,rt11,rt9,rt1,rt6,rt0,rt9,rt3,rt5,rt1,rt265,rt266,rt0,rt0,rt178,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt6,rt3,rt5,rt15,rt15,rt15,rt6,rt15,rt15,rt15,rt3,rt15,rt267,rt93,rt93,rt178,rt92],
quote90 11937 145654025786 3535752626 214098910 1198170 0 0 0 0 0 0 [rt5,rt1,rt54,rt3,rt1,rt0,rt5,rt1054,rt3,rt3,rt3,rt3,rt6,rt3,rt6,rt1,rt5,rt6,rt6,(107604077,2516237),(73710592,3732717),rt2,(207533948,1235266),rt738,rt739] [rt66,rt66,rt66,rt66,rt66,rt66,rt66,rt66,rt329,rt3,rt3,rt130,rt130,rt130,rt329,rt130,rt130,rt130,rt329,rt130,rt130,rt740,rt740,rt738,rt739],
quote90 2091 154764967266 8542533 250671290 991514 0 0 0 0 0 0 [rt0,rt2,rt0,rt1,rt2,rt1,rt2,rt630,rt3,rt0,rt2,rt0,rt0,rt0,rt0,rt2,rt1,rt1,rt0,(119074701,2260695),(89165382,3063462),rt2,(216701819,1183462),rt741,rt742] [rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt278,rt278,rt278,rt151,rt151,rt151,rt278,rt151,rt151,rt151,rt278,rt151,(111135752,2431978),(128186131,2085646),(128452262,2080533),rt741,rt742],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt1,rt0,rt3,rt0,rt3,rt109,rt0,rt79,rt5,rt5,rt5,rt5,rt1,rt0,rt3,rt11,rt0,rt0,rt0,rt265,rt266,rt1,rt445,rt104,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt55,rt55,rt55,rt15,rt15,rt15,rt55,rt15,rt15,rt15,rt3,rt15,rt267,rt93,rt93,rt104,rt92],
quote90 11937 144567882405 4373997468 193903774 1336072 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt1,(231117653,1102004),rt1,(141238551,1885041),rt1,rt1,rt1,rt2,rt0,rt1,rt1,rt2,rt0,rt1,rt3,(101996957,2660000),(70954481,3883263),rt2,(205899007,1244505),rt743,rt744] [rt131,rt131,rt131,rt131,rt131,rt131,rt131,rt131,rt270,rt270,rt270,rt152,rt152,rt152,rt270,rt152,rt152,rt152,rt270,rt152,(88437681,3088682),rt745,rt745,rt743,rt744],
quote90 11937 147431854901 945412196 219256805 1169025 0 0 0 0 0 0 [rt8,rt2,rt8,rt2,rt2,rt2,rt2,rt279,rt1,rt1,rt898,rt0,rt3,rt0,rt1,rt1,rt1,rt0,rt5,rt746,rt747,rt2,rt0,rt313,rt314] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt94,rt94,rt94,rt59,rt59,rt59,rt94,rt59,rt59,rt59,rt94,rt59,rt748,rt315,rt315,rt313,rt314],
quote90 0 147374452577 0 218794581 1171637 0 0 0 0 0 0 [rt1,rt2,rt2,rt1,rt1,rt2,rt1,rt631,rt1,rt0,rt0,rt5,rt3,rt3,rt0,rt1,rt0,rt0,rt0,(108907816,2485132),(80546897,3401659),rt2,rt1,rt749,rt750] [rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt271,rt271,rt271,rt153,rt153,rt153,rt271,rt153,rt153,rt153,rt271,rt153,(100393672,2706506),rt751,rt751,rt749,rt750],
quote90 11937 147431854901 2908087761 202924386 1261313 0 0 0 0 0 0 [rt1,rt1,rt8,rt1,rt8,rt2,rt2,rt279,rt3,rt0,rt898,rt5,rt0,rt3,rt0,rt0,rt0,rt3,rt0,rt746,rt747,rt1,rt1055,rt313,rt314] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt94,rt94,rt94,rt59,rt59,rt59,rt94,rt59,rt59,rt59,rt94,rt59,rt748,rt315,rt315,rt313,rt314]]
private theorem success : checkAll pk2_29_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨35638578163989456,54109573874926792,49465569834730296,61694240859866216,44298241876392696,58018928014966952,56225924545031136,63704285997803992⟩,⟨35638577184587000,50711392981410760,45040931520690768,56649895130456256,41437459134857024,53914486826528232,49974949550360600,58988125054973520⟩,⟨19831965441863128,39544403602335368,41722453045674368,49051065084950960,37066396094490056,46089393963469776,45145438936946080,51505442268448320⟩,⟨19831961206415624,37503989101154768,41507435493348656,48292485217367808,33354194703472008,45155430299478752,45145434701498576,50847121898687432⟩,⟨16780125667795034,35256074981706596,39536933326242712,46322744785089736,30556097595671264,42797329419882696,43610584393879912,49206225281234816⟩,⟨16780125547389946,35028333176344216,34985571674148092,44109410704008024,28990646119825692,41940368567866688,40316264727505248,47490919251678480⟩,⟨14057282853560664,31632361807679016,34985567196073036,42411472056698936,28051370828486348,38922893828309904,39906206937633488,45867702052351968⟩,⟨14057282717816808,31632361671935160,32369531517515136,41064083139827592,26885196694832020,38315349357513480,37919783890685312,44671641076204912⟩,⟨8178841483003252,29734796382562816,29753490888613444,39497114652579424,21837523113290276,36627245044882144,35103320849481316,42854073263267072⟩,⟨8178840648707648,27305955559584444,29753490054317840,38399240718118640,21837522278994672,34960796668998724,35103320015185712,41980748213333640⟩,⟨8178840442574312,27305955353451108,29753489848184504,38399240511985304,21837522072861336,34960796462865388,35103319809052376,41980748007200304⟩,⟨7171161375605542,24937831827079660,29753485310778752,37328809701918496,21804080973803632,33336005572411516,35103315271646624,41129252359547664⟩,⟨7171159635570198,24937830087044316,25989762914881204,31728833869800536,20720159263531392,32713916888277512,32375884736260444,39492099771860272⟩,⟨5020936240198171,17515585002699032,10125398392472032,24693002544586920,15300559002953764,23747574978085224,24013084960170864,29718311473576496⟩,⟨3487688668,6644775303442561,8086491840423931,14731263656177822,9639754853242736,16357383097673746,17726243205977998,24443871450409012⟩]
private theorem credit : claim92 pk2_29_8_0_0 mn introIndices startCap (flat92 64900337911810592) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_8_0_0 lg 64900337911810592 ≤ 110666252500162220 := by decide +kernel
theorem cert : Cert pk2_29_8_0_0 vx1 110666252500162220 := approve _ lg mn tickets _ success 64900337911810592 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_8_0_0 110666252500162220 ≤ 114603407843920231 := by decide +kernel
end pk2_29_8_0_0_v
namespace pk2_29_8_8_0_v
private def lg : Ledger := ⟨vx1,![899820796631,116415686661,3171813642,652093889],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![679720457806,13425196678,6496524718,0],
![0,90872298618,0,0],
![0,0,11172860838,0],
![0,0,0,1073790541],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,754543738457,11147648797,1854486703],
![14764453557400,0,152863218883,0],
![0,0,12628487353,0],
![27564707872140,580117681328,0,0],
vx42] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706973990434,147432658804,25872311412,531600714]
  | some i => match i.val with
    | 1 => ![339162330499,51041105761,8669967115,546763225]
    | 3 => ![767009209253,58285707578,12759173040,270022592]
    | 4 => ![1441854788907,51596681600,19931799226,385046874]
    | 5 => vx15
    | 7 => vx15
    | 9 => ![2194047133174,147487337062,24474625742,663975242]
    | 10 => vx15
    | 12 => ![2136767919226,148755285993,25650400082,682948394]
    | 13 => vx15
    | 15 => ![2342662247433,148253501149,25263679832,620333964]
    | 16 => ![3153358730433,155026044899,30138694911,452860732]
    | 17 => vx15
    | 18 => ![2203648593174,145750196076,22539082826,660794744]
    | 23 => ![2706973990434,149043248445,25872311412,531600714]
    | 24 => ![2701267292158,148972475668,25817769183,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(236835562,1069694),rt0,rt0,rt3,(162216129,1624554),(119613884,2250336),(148022212,1786745),(73097359,3766214),rt0,rt0,(152119376,1739927),rt1,rt5,rt1,rt1,rt0,rt0,rt0,rt5,(69437992,3969324),(36577389,7658193),rt2,(188663738,1379499),rt350,rt142] [rt217,rt217,rt217,rt217,rt217,rt217,rt217,rt217,rt364,rt364,rt364,rt218,rt218,rt218,rt364,rt218,rt218,rt218,rt364,rt218,rt218,rt1056,rt1056,rt350,rt142],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt0,rt2,rt0,rt1,rt3,(160918995,1639376),(199137286,1292699),(98339371,2766094),rt1,rt5,rt0,rt3,rt0,rt0,rt0,rt2,rt3,rt0,rt5,(79059653,3471301),(44733687,6238729),rt1,(193502101,1339401),rt1057,rt1058] [rt219,rt219,rt219,rt219,rt219,rt219,rt219,rt219,rt365,rt365,rt365,rt280,rt280,rt280,rt365,rt280,rt280,rt280,rt365,rt280,(73357205,3752020),rt1059,rt1059,rt1057,rt1058],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt1,rt2,rt2,rt2,rt2,(233369764,1089278),rt2,(142614841,1864303),rt1,rt1,(210170057,1220371),rt3,rt0,rt0,rt1,rt0,rt1,rt5,rt0,(95936420,2835795),(57598673,4814859),rt1,(201133685,1276154),(135008059,1978924),(139021774,1918444)] [rt446,rt446,rt446,rt446,rt446,rt446,rt446,rt446,rt899,rt899,rt899,rt632,rt632,rt632,rt899,rt632,rt632,rt632,rt899,rt632,(94454045,2880172),(119224088,2257825),(119224088,2257825),(135008059,1978924),(139021774,1918444)],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt5,rt5,rt1,rt5,rt1,rt0,rt3,rt79,rt6,rt0,rt0,rt0,rt6,rt1,rt6,rt6,rt11,rt9,rt11,rt366,rt367,rt2,rt633,rt166,rt167] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt56,rt56,rt56,rt32,rt32,rt32,rt56,rt32,rt32,rt32,rt56,rt32,rt368,rt168,rt168,rt166,rt167],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt3,rt1,rt1,rt2,rt2,rt109,rt1,rt79,rt0,rt1,rt3,rt8,rt3,rt2,rt1,rt6,rt1,rt0,rt0,rt366,rt367,rt1,rt0,rt166,rt167] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt56,rt56,rt56,rt32,rt32,rt32,rt56,rt32,rt32,rt32,rt56,rt32,rt368,rt168,rt168,rt166,rt167],
quote90 11937 147486542085 3780012657 207412012 1235955 0 0 0 0 0 0 [rt1,rt8,rt0,rt1,rt1,(247218380,1011025),rt2,(151077885,1751828),rt1,rt2,rt5,rt8,rt1,rt2,rt0,rt1,rt2,rt5,rt2,(99162333,2742222),(54784341,5068696),rt2,(199464207,1289990),rt1060,rt1061] [rt220,rt220,rt220,rt220,rt220,rt220,rt220,rt220,rt369,rt369,rt369,rt281,rt281,rt281,rt369,rt281,rt281,rt281,rt369,rt281,(89838921,3040119),rt1062,rt1062,rt1060,rt1061],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt11,rt0,rt6,rt5,rt3,rt109,rt0,rt79,rt0,rt5,rt0,rt5,rt2,rt0,rt3,rt1,rt3,rt0,rt1,rt366,rt367,rt5,rt0,rt166,rt167] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt56,rt56,rt56,rt32,rt32,rt32,rt56,rt32,rt32,rt32,rt56,rt32,rt368,rt168,rt168,rt166,rt167],
quote90 11937 148754497309 3497980887 217376200 1179651 0 0 0 0 0 0 [rt3,rt2,rt2,rt0,rt0,rt1,rt2,(158335750,1668894),rt0,rt3,(223297826,1146191),rt0,rt2,rt3,rt1,rt3,rt5,rt2,rt3,(101928861,2661975),(53692396,5175645),rt1,(198816459,1295358),rt1063,rt1064] [rt221,rt221,rt221,rt221,rt221,rt221,rt221,rt221,rt370,rt370,rt370,rt222,rt222,rt222,rt370,rt222,rt222,rt222,rt370,rt222,rt222,rt1065,rt1065,rt1063,rt1064],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt0,rt3,rt1,rt79,rt6,rt0,rt5,rt6,rt0,rt3,rt0,rt9,rt9,rt1,rt3,rt366,rt367,rt0,rt633,rt166,rt167] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt6,rt56,rt11,rt32,rt32,rt32,rt56,rt32,rt32,rt32,rt6,rt32,rt368,rt168,rt168,rt166,rt167],
quote90 11937 148252713015 3435608548 214098910 1198170 0 0 0 0 0 0 [rt6,rt1,rt5,rt1,rt3,rt5,rt0,rt1054,rt5,rt3,rt0,rt0,rt6,rt0,rt5,rt5,rt6,rt5,rt11,(101018931,2688369),(57617478,4813199),(325658867,727862),(201144841,1276061),rt1066,rt1067] [rt66,rt66,rt66,rt66,rt66,rt66,rt66,rt66,rt371,rt371,rt371,rt282,rt282,rt282,rt371,rt282,rt282,rt282,rt371,rt282,(94484884,2879103),rt1068,rt1068,rt1066,rt1067],
quote90 1758 155025191008 6040582 250671290 991514 0 0 0 0 0 0 [rt2,rt2,rt0,rt2,rt2,rt2,rt2,rt630,rt3,rt0,rt1,rt0,rt3,rt0,rt3,rt2,rt0,rt2,rt0,(112489554,2399679),(73072268,3767584),rt2,(210312711,1219565),rt1069,rt1070] [rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt372,rt372,rt372,rt283,rt283,rt283,rt372,rt283,rt283,rt283,rt372,rt283,(119828652,2246210),rt1071,rt1071,rt1069,rt1070],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt3,rt1,rt1,rt3,rt5,rt109,rt1,rt79,rt6,rt3,rt6,rt1,rt0,rt0,rt1,rt6,rt1,rt5,rt0,rt366,rt367,rt1,rt633,rt166,rt167] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt56,rt56,rt56,rt32,rt32,rt32,rt56,rt32,rt32,rt32,rt56,rt32,rt368,rt168,rt168,rt166,rt167],
quote90 11937 145749390969 4334771581 191009106 1360062 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,rt2,(227667441,1121500),rt1,(139130089,1916812),rt2,rt1,rt1,rt1,rt3,rt8,rt8,rt2,rt0,rt1,rt0,(94608114,2874832),(54967382,5050768),rt2,(199572788,1289090),rt1072,rt1073] [rt223,rt223,rt223,rt223,rt223,rt223,rt223,rt223,rt373,rt373,rt373,rt284,rt284,rt284,rt373,rt284,rt284,rt284,rt373,rt284,(90139084,3029716),rt1074,rt1074,rt1072,rt1073],
quote90 11937 149042435919 856641946 219256805 1169025 0 0 0 0 0 0 [rt2,rt1,rt2,rt1,rt1,rt1,rt2,rt279,rt1,rt1,rt1075,rt1,rt3,rt0,rt1,rt1,rt3,rt0,rt3,rt1076,rt1077,rt1,rt1,rt447,rt448] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt169,rt169,rt169,rt285,rt285,rt285,rt169,rt285,rt285,rt285,rt169,rt285,rt1078,rt449,rt449,rt447,rt448],
quote90 0 148971665069 0 202924386 1261313 0 0 0 0 0 0 [rt2,rt1,rt2,rt1,rt8,rt1,rt2,rt631,rt8,rt0,rt0,rt3,rt0,rt1,rt5,rt1,rt0,rt3,rt0,(102322670,2650552),(64453784,4288783),rt8,rt1,rt1079,rt1080] [rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt374,rt374,rt374,rt286,rt286,rt286,rt374,rt286,rt286,rt286,rt374,rt286,(105695502,2561772),rt1081,rt1081,rt1079,rt1080],
quote90 11937 147431854901 2908087761 219256805 1169025 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt1,rt2,rt1,rt279,rt0,rt0,rt1075,rt0,rt1,rt0,rt3,rt1,rt3,rt3,rt0,rt1076,rt1077,rt8,(205264711,1248089),rt447,rt448] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt169,rt169,rt169,rt287,rt287,rt287,rt169,rt287,rt287,rt287,rt169,rt287,rt1078,rt449,rt449,rt447,rt448]]
private theorem success : checkAll pk2_29_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨35638571719200528,54109567430137864,49465563389941368,61694234415077288,44298235431603768,58018921570178024,56225918100242208,63704279553015064⟩,⟨35638570751193512,50711386548017272,45040925087297280,56649888697062768,41437452701463536,53914480393134744,49974943116967112,58988118621580032⟩,⟨19831959135138056,39544397295610296,41722446738949296,49051058778225888,37066389787764992,46089387656744704,45145432630221008,51505435961723248⟩,⟨19831956272644008,37503984167383152,41507430559577040,48292480283596192,33354189769700392,45155425365707136,45145429767726960,50847116964915816⟩,⟨16780122193040706,35256071506952268,39536929851488384,46322741310335408,30556094120916936,42797325945128368,43610580919125584,49206221806480488⟩,⟨16780119897743594,35028327526697864,34985566024501744,44109405054361672,28990640470179340,41940362918220336,40316259077858904,47490913602032128⟩,⟨14057278654024920,31632357608143272,34985562996537296,42411467857163200,28051366628950604,38922889628774160,39906202738097752,45867697852816224⟩,⟨14057278502712608,31632357456830960,32369527302410936,41064078924723400,26885192479727820,38315345142409280,37919779675581112,44671636861100712⟩,⟨8178838927711465,29734793827270968,29753488333321600,39497112097287584,21837520557998444,36627242489590304,35103318294189480,42854070707975232⟩,⟨8178838136051213,27305953046927952,29753487541661348,38399238205462160,21837519766338192,34960794156342236,35103317502529228,41980745700677152⟩,⟨8178837853106289,27305952763983028,29753487258716424,38399237922517232,21837519483393268,34960793873397312,35103317219584304,41980745417732224⟩,⟨7171160255663286,24937830707137408,29753484190836496,37328808581976248,21804079853861384,33336004452469260,35103314151704376,41129251239605408⟩,⟨7171158006184182,24937828457658304,25989761285495188,31728832240414468,20720157634145384,32713915258891504,32375883106874428,39492098142474256⟩,⟨7171157830470798,16921471385986406,10136662136473772,24693001148880656,15300557607247520,23747573582378976,24013083564464616,29718310077870248⟩,⟨1914753644,6644773730507537,8086490267488907,14731262083242798,9639753280307712,16357381524738722,17726241633042974,24443869877473988⟩]
private theorem credit : claim92 pk2_29_8_8_0 mn introIndices startCap (flat92 64900328429761336) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_8_8_0 lg 64900328429761336 ≤ 107057098295684089 := by decide +kernel
theorem cert : Cert pk2_29_8_8_0 vx1 107057098295684089 := approve _ lg mn tickets _ success 64900328429761336 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_8_8_0 107057098295684089 ≤ 110994253639442100 := by decide +kernel
end pk2_29_8_8_0_v
namespace pk2_29_9_0_0_v
private def lg : Ledger := ⟨vx1,vx14,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1523900824038,30593682986,14564898344,0],
![0,109233167967,5903174345,0],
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
![0,728746103074,4072065196,1870492783],
![14485249214657,0,145932612523,0],
![0,715876469,416494851,0],
![29925221619630,405350755982,37024652743,0],
![22461283544191,164319328604,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706974110945,147432674021,25872311401,531600894]
  | some i => match i.val with
    | 1 => ![339162325881,51041092743,8669967149,546762889]
    | 3 => vx51
    | 4 => ![1439923268122,52578385776,19735360649,354778694]
    | 5 => vx16
    | 7 => vx16
    | 9 => ![2206070157595,144718737267,23136628862,659992670]
    | 10 => vx16
    | 12 => ![2171285159858,144480360297,22729980709,671514828]
    | 13 => vx16
    | 15 => ![2342662260484,145654827269,25263679790,620333964]
    | 16 => ![3153358555645,154765865645,30138695516,452860732]
    | 17 => vx16
    | 18 => ![2198087592355,144568671255,22880653749,662636870]
    | 23 => ![2706974110945,147432674021,25872311401,531600894]
    | 24 => ![2701267335955,147375235750,25817768966,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,rt5,rt1,rt3,rt3,rt892,(148623596,1779873),rt893,rt3,(326848076,723681),(166793592,1572248),rt2,rt0,rt1,rt2,rt0,rt3,rt0,rt0,(76136340,3610056),(52766464,5266335),rt2,rt0,rt178,rt198] [rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt263,rt263,rt263,rt125,rt125,rt125,rt263,rt125,rt125,rt125,rt263,rt125,rt125,rt728,rt728,rt178,rt198],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt1,rt1,rt0,rt894,rt1,rt895,rt0,rt896,rt0,rt3,rt0,rt0,rt5,rt3,rt3,rt1,rt0,rt1,rt1,(85758001,3188994),(60922762,4544774),rt1,(199948134,1285979),rt729,rt730] [rt65,rt65,rt65,rt65,rt65,rt65,rt65,rt65,rt264,rt264,rt264,rt150,rt150,rt150,rt264,rt150,rt150,rt150,rt264,rt150,(75934144,3619653),rt731,rt731,rt729,rt730],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt2,rt2,rt2,rt2,rt2,(231871503,1097744),rt1,(141699238,1878100),rt0,rt1,(223831703,1143174),rt0,rt1,rt3,rt1,rt0,rt3,rt1,rt2,(102172560,2654906),(73750924,3730514),rt2,(207557873,1235131),rt1082,rt1083] [rt224,rt224,rt224,rt224,rt224,rt224,rt224,rt224,rt375,rt375,rt375,rt288,rt288,rt288,rt375,rt288,rt288,rt288,rt375,rt288,(91923168,2967885),rt1084,rt1084,rt1082,rt1083],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt9,rt0,rt0,rt0,rt1,rt0,rt1,rt79,rt5,rt0,rt3,rt5,rt5,rt0,rt6,rt6,rt9,rt9,rt9,rt265,rt266,rt3,rt445,rt104,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt55,rt3,rt55,rt15,rt15,rt15,rt55,rt15,rt15,rt15,rt55,rt15,rt267,rt93,rt93,rt104,rt92],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt3,rt2,rt1,(296001220,832137),rt2,rt109,(244201005,1028075),rt79,rt3,rt5,rt1,rt2,rt0,rt8,rt0,rt1,rt1,rt3,rt0,rt265,rt266,rt2,rt1,rt104,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt55,rt55,rt55,rt15,rt15,rt15,rt55,rt15,rt15,rt15,rt55,rt15,rt267,rt93,rt93,rt104,rt92],
quote90 11937 144717940854 3880974943 196073055 1318094 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt1,(233703260,1087394),(289207814,856022),(142818645,1861232),rt0,rt8,rt1,rt8,rt0,rt1,rt1,rt0,(286872999,864231),rt5,rt1,(102599251,2642529),(71106658,3874951),rt2,(205989280,1243995),rt732,rt733] [rt126,rt126,rt126,rt126,rt126,rt126,rt126,rt126,rt268,rt268,rt268,rt127,rt127,rt127,rt268,rt127,rt127,rt127,rt268,rt127,rt127,rt734,rt734,rt732,rt733],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt11,rt0,rt6,rt1,rt0,rt109,rt0,rt79,rt1,rt9,rt0,rt9,rt0,rt3,rt0,rt1,rt3,rt1,rt5,rt265,rt266,rt3,rt445,rt104,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt55,rt5,rt55,rt15,rt15,rt15,rt55,rt15,rt15,rt15,rt55,rt15,rt267,rt93,rt93,rt104,rt92],
quote90 11937 144479554386 3660445050 192626884 1346654 0 0 0 0 0 0 [rt3,rt1,rt2,rt8,rt3,rt1,rt2,(140308470,1899056),rt0,rt0,rt1,rt1,rt2,rt1,rt2,rt0,rt0,rt2,rt3,(101642432,2670283),(70443532,3911172),rt1,rt1,rt735,rt736] [rt128,rt128,rt128,rt128,rt128,rt128,rt128,rt128,rt269,rt269,rt269,rt129,rt129,rt129,rt269,rt129,rt129,rt129,rt269,rt129,rt129,rt737,rt737,rt735,rt736],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt1,rt0,rt0,rt0,rt3,rt3,rt1,rt79,rt6,rt5,rt5,rt6,rt3,rt11,rt1,rt9,rt6,rt5,rt3,rt265,rt266,rt1,rt3,rt104,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt6,rt9,rt5,rt15,rt15,rt15,rt6,rt15,rt15,rt15,rt6,rt15,rt267,rt93,rt93,rt104,rt92],
quote90 11937 145654025786 3535752626 214098910 1198170 0 0 0 0 0 0 [rt6,rt1,rt5,rt1,rt1,rt5,rt0,rt1054,rt5,rt0,rt3,rt1,rt5,rt5,rt9,rt5,rt6,rt5,rt0,(107604077,2516237),(73710592,3732717),rt2,(207533948,1235266),rt738,rt739] [rt66,rt66,rt66,rt66,rt66,rt66,rt66,rt66,rt329,rt329,rt329,rt130,rt130,rt130,rt329,rt130,rt130,rt130,rt329,rt130,rt130,rt740,rt740,rt738,rt739],
quote90 2091 154764967266 8542533 250671290 991514 0 0 0 0 0 0 [rt2,rt2,rt3,rt2,rt2,rt2,rt1,rt630,rt1,rt5,rt2,rt0,rt0,rt3,rt0,rt2,rt5,rt0,rt0,(119074701,2260695),(89165382,3063462),rt1,(216701819,1183462),rt741,rt742] [rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt0,rt278,rt278,rt151,rt151,rt151,rt278,rt151,rt151,rt151,rt278,rt151,(111135752,2431978),(128186131,2085646),(128452262,2080533),rt741,rt742],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt0,rt0,rt0,rt3,rt1,rt109,rt1,rt79,rt0,rt0,rt6,rt5,rt1,rt3,rt0,rt5,rt0,rt0,rt3,rt265,rt266,rt0,rt1,rt104,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt55,rt55,rt3,rt15,rt15,rt15,rt5,rt15,rt15,rt15,rt55,rt15,rt267,rt93,rt93,rt104,rt92],
quote90 11937 144567882405 4373997468 193903774 1336072 0 0 0 0 0 0 [rt3,rt2,rt2,rt2,rt2,(231117653,1102004),rt2,(141238551,1885041),rt2,rt2,rt0,rt2,rt3,rt8,rt1,rt1,rt0,rt3,rt5,(101996957,2660000),(70954481,3883263),rt1,rt1,rt743,rt744] [rt131,rt131,rt131,rt131,rt131,rt131,rt131,rt131,rt270,rt270,rt270,rt152,rt152,rt152,rt270,rt152,rt152,rt152,rt270,rt152,(88437681,3088682),rt745,rt745,rt743,rt744],
quote90 11937 147431854901 945412196 219256805 1169025 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt2,rt2,rt1,rt279,rt1,rt0,rt898,rt0,rt3,rt3,rt3,rt8,rt3,rt0,rt1,rt746,rt747,rt2,rt1055,rt313,rt314] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt94,rt94,rt94,rt59,rt59,rt59,rt94,rt59,rt59,rt59,rt94,rt59,rt748,rt315,rt315,rt313,rt314],
quote90 0 147374452577 0 218794581 1171637 0 0 0 0 0 0 [rt1,rt2,rt2,rt1,rt2,rt2,(322722066,738188),rt631,rt2,rt1,rt3,rt0,rt0,rt5,rt1,rt2,rt0,rt0,rt0,(108907816,2485132),(80546897,3401659),rt2,(211589284,1212351),rt749,rt750] [rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt271,rt271,rt271,rt153,rt153,rt153,rt271,rt153,rt153,rt153,rt271,rt153,(100393672,2706506),rt751,rt751,rt749,rt750],
quote90 11937 147431854901 2124575134 219256805 1169025 0 0 0 0 0 0 [rt0,rt8,rt1,rt1,rt2,rt2,rt2,rt279,rt1,rt0,rt898,rt0,rt3,rt1,rt0,rt0,rt0,rt0,rt3,rt746,rt747,rt1,rt1055,rt313,rt314] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt94,rt94,rt94,rt59,rt59,rt59,rt94,rt59,rt59,rt59,rt94,rt59,rt748,rt315,rt315,rt313,rt314]]
private theorem success : checkAll pk2_29_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33828168880958844,52299164591896176,47655160551699688,59883831576835600,42487832593362080,56208518731936344,54415515262000528,61893876714773384⟩,⟨33828167901556388,48900983698380144,43230522237660160,54839485847425648,39627049851826416,52104077543497624,48164540267329992,57177715771942920⟩,⟨18021555598832400,37733993759304640,39912043202643648,47240655241920248,35227277547391828,44282298824039792,43335029093915360,49695032425417600⟩,⟨18021548379810968,35693576274550116,39697022666744000,46482072390763168,31543781876867356,43345017472874096,43335021874893928,49036709072082776⟩,⟨14969709668762600,33445658982674160,37726517327210288,44512328786057304,28745681596638824,40986913420850256,41800168394847480,47395809282202376⟩,⟨14969709548357520,33217917177311780,33175155675115672,42298994704975600,27180230120793264,40129952568834248,38505848728472832,45680503252646040⟩,⟨12246863724147152,29821942678265496,33175148066659528,40601052927285432,26240951699072832,37112474698896384,38095787808219984,44057282922938448⟩,⟨12246863588403288,29821942542521632,30559112388101612,39253664010414080,25074777565418496,36504930228099944,36109364761271784,42861221946791392⟩,⟨6368418799693038,27924373699252592,27943068205303224,37686691969269200,20027100429980064,34816822361571916,33292898166171100,41043650579956848⟩,⟨6368417965397426,25495532876274212,27943067371007612,36588818034808408,20027099595684452,33150373985688492,33292897331875488,40170325530023408⟩,⟨6368417742198586,25495532653075372,27943067147808772,36588817811609568,20027099372485612,33150373762489652,33292897108676648,40170325306824568⟩,⟨5360735464001874,23127405915475988,27943059399175084,35518383790314832,19993655062199968,31525579660807844,33292889360042960,39318826447943992⟩,⟨5360733724046522,23127404175520636,24179337003357532,29918407958276864,18909733352007720,30903490976753836,30565458824736768,37681673860336592⟩,⟨3258449432,12023777461233644,16651895282239976,22882576633063240,13490133091430090,21937149066561548,22202659048647188,27907885562052820⟩,⟨3133529644,6454521509655074,7262048183629274,13716566559754704,8844025692125792,15371400496928344,16106070742225422,22633445547027972⟩]
private theorem credit : claim92 pk2_29_9_0_0 mn introIndices startCap (flat92 63089920783914144) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_9_0_0 lg 63089920783914144 ≤ 108855835372283878 := by decide +kernel
theorem cert : Cert pk2_29_9_0_0 vx1 108855835372283878 := approve _ lg mn tickets _ success 63089920783914144 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_9_0_0 108855835372283878 ≤ 112644003528891945 := by decide +kernel
end pk2_29_9_0_0_v
namespace pk2_29_9_1_0_v
private def lg : Ledger := ⟨vx1,vx14,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1523900824038,34701126993,20468072689,0],
vx0,
![0,105125723959,0,0],
![0,0,0,943914744],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,728746103074,4072065196,1870492783],
![14485249214657,0,145932612523,0],
![0,570385961054,37441147594,0],
![29925221619630,0,0,0],
vx24] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx26
  | some i => match i.val with
    | 1 => ![339162338038,51041092743,8669967149,546762889]
    | 3 => vx51
    | 4 => ![1439923268122,52578385776,19735360649,354778694]
    | 5 => vx4
    | 7 => vx4
    | 9 => ![2206070157595,144718737268,23136628862,659992670]
    | 10 => vx4
    | 12 => ![2171285179213,144480360298,22729980709,671514828]
    | 13 => vx4
    | 15 => ![2342662260484,145654827270,25263679790,620333964]
    | 16 => ![3153358555645,154765865646,30138695352,452860732]
    | 17 => vx4
    | 18 => ![2198087592355,144568671256,22880653749,662636870]
    | 23 => vx26
    | 24 => ![2701267335955,147375235750,25817768932,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,(191772389,1353736),rt0,(180149816,1450059),(162875181,1617023),rt892,(148623596,1779873),rt893,rt3,rt2,rt5,rt2,rt0,rt2,rt2,rt3,rt0,rt0,rt3,(76136340,3610056),(52766464,5266335),rt2,(195109771,1326077),rt178,rt198] [rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt263,rt263,rt263,rt125,rt125,rt125,rt263,rt125,rt125,rt125,rt263,rt125,rt125,rt728,rt728,rt178,rt198],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt0,rt2,rt5,rt894,rt3,rt895,rt0,rt896,rt1,rt3,rt5,rt5,rt3,rt0,rt1,rt2,rt3,rt1,rt3,(85758001,3188994),(60922762,4544774),rt2,(199948134,1285979),rt729,rt730] [rt65,rt65,rt65,rt65,rt65,rt65,rt65,rt65,rt264,rt264,rt264,rt150,rt150,rt150,rt264,rt150,rt150,rt150,rt264,rt150,(75934144,3619653),rt731,rt731,rt729,rt730],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt2,rt2,rt2,rt2,rt2,rt1,(286941015,863992),(141699238,1878100),rt0,rt0,(223831703,1143174),rt3,rt0,rt0,rt0,rt1,rt0,rt1,rt0,(102172560,2654906),(73750924,3730514),rt1,rt0,rt1082,rt1083] [rt224,rt224,rt224,rt224,rt224,rt224,rt224,rt224,rt375,rt375,rt375,rt288,rt288,rt288,rt375,rt288,rt288,rt288,rt375,rt288,(91923168,2967885),rt1084,rt1084,rt1082,rt1083],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt3,rt1,rt0,rt3,rt0,rt0,rt1,rt79,rt6,rt0,rt1,rt3,rt6,rt1,rt3,rt5,rt6,rt5,rt5,rt265,rt266,rt1,rt445,rt104,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt55,rt55,rt3,rt15,rt15,rt15,rt3,rt15,rt15,rt15,rt3,rt15,rt267,rt93,rt93,rt104,rt92],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt1,rt2,rt1,rt1,rt0,rt109,(244201005,1028075),rt79,rt1,rt0,rt0,rt2,rt3,rt2,rt0,rt3,rt2,rt1,rt3,rt265,rt266,(300171847,817473),rt445,rt104,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt55,rt55,rt55,rt15,rt15,rt15,rt55,rt15,rt15,rt15,rt55,rt15,rt267,rt93,rt93,rt104,rt92],
quote90 11937 144717940854 3880974943 196073055 1318094 0 0 0 0 0 0 [rt1,rt2,rt0,rt8,rt2,(233703260,1087394),rt0,(142818645,1861232),rt0,rt2,rt1,rt1,rt0,rt2,rt2,rt0,rt2,rt0,rt2,(102599251,2642529),(71106658,3874951),rt2,rt1,rt732,rt733] [rt126,rt126,rt126,rt126,rt126,rt126,rt126,rt126,rt268,rt268,rt268,rt127,rt127,rt127,rt268,rt127,rt127,rt127,rt268,rt127,rt127,rt734,rt734,rt732,rt733],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt11,rt0,rt11,rt1,rt3,rt109,rt1,rt79,rt3,rt9,rt3,rt9,rt3,rt0,rt1,rt3,rt5,rt0,rt0,rt265,rt266,rt3,rt445,rt104,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt55,rt55,rt55,rt15,rt15,rt15,rt55,rt15,rt15,rt15,rt3,rt15,rt267,rt93,rt93,rt104,rt92],
quote90 11937 144479554386 3660445050 192626884 1346654 0 0 0 0 0 0 [rt3,rt8,rt2,rt1,rt0,(229595702,1110604),rt1,(140308470,1899056),rt1,rt3,(222670340,1149736),rt1,rt2,rt0,rt0,rt3,rt3,rt8,rt1,(101642432,2670283),(70443532,3911172),rt2,(205595910,1246217),rt735,rt736] [rt128,rt128,rt128,rt128,rt128,rt128,rt128,rt128,rt269,rt269,rt269,rt129,rt129,rt129,rt269,rt129,rt129,rt129,rt269,rt129,rt129,rt737,rt737,rt735,rt736],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt1,rt0,rt1,rt1,rt0,rt0,rt0,rt79,rt5,rt0,rt5,rt6,rt1,rt5,rt1,rt3,rt54,rt0,rt0,rt265,rt266,rt3,rt1,rt104,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt6,rt5,rt15,rt15,rt15,rt5,rt15,rt15,rt15,rt6,rt15,rt267,rt93,rt93,rt104,rt92],
quote90 11937 145654025786 3535752626 202924386 1261313 0 0 0 0 0 0 [rt5,rt1,rt6,rt1,rt0,rt1,rt3,rt1054,rt5,rt1,rt1,rt0,rt5,rt3,rt5,rt0,rt6,rt9,rt6,(107604077,2516237),(73710592,3732717),rt2,(207533948,1235266),rt738,rt739] [rt66,rt66,rt66,rt66,rt66,rt66,rt66,rt66,rt329,rt3,rt329,rt130,rt130,rt130,rt5,rt130,rt130,rt130,rt329,rt130,rt130,rt740,rt740,rt738,rt739],
quote90 2091 154764967266 8542533 202924386 1261313 0 0 0 0 0 0 [rt2,rt8,rt0,rt2,rt1,rt2,rt2,rt630,rt1,rt3,rt2,rt0,rt0,rt0,rt3,rt2,rt3,rt1,rt1,(119074701,2260695),(89165382,3063462),rt2,rt1,rt741,rt742] [rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt278,rt278,rt278,rt151,rt151,rt151,rt278,rt151,rt151,rt151,rt278,rt151,(111135752,2431978),(128186131,2085646),(128452262,2080533),rt741,rt742],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt3,rt5,rt3,rt0,rt1,rt109,rt1,rt79,rt5,rt0,rt5,rt3,rt1,rt2,rt0,rt5,rt0,rt0,rt0,rt265,rt266,rt0,rt445,rt104,rt92] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt5,rt55,rt15,rt15,rt15,rt3,rt15,rt15,rt15,rt55,rt15,rt267,rt93,rt93,rt104,rt92],
quote90 11937 144567882405 4373997468 193903774 1336072 0 0 0 0 0 0 [rt1,rt2,rt5,rt8,rt1,(231117653,1102004),rt0,(141238551,1885041),rt8,rt2,(223447006,1145348),rt2,rt0,rt2,rt2,rt2,rt0,rt3,rt3,(101996957,2660000),(70954481,3883263),rt2,(205899007,1244505),rt743,rt744] [rt131,rt131,rt131,rt131,rt131,rt131,rt131,rt131,rt270,rt270,rt270,rt152,rt152,rt152,rt270,rt152,rt152,rt152,rt270,rt152,(88437681,3088682),rt745,rt745,rt743,rt744],
quote90 11937 147431854901 945412196 219256805 1169025 0 0 0 0 0 0 [rt0,rt8,rt2,rt1,rt2,rt2,rt2,rt279,rt1,rt3,rt898,rt3,rt0,rt0,rt3,rt2,rt1,rt1,rt3,rt746,rt747,rt1,rt1055,rt313,rt314] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt94,rt94,rt94,rt59,rt59,rt59,rt94,rt59,rt59,rt59,rt94,rt59,rt748,rt315,rt315,rt313,rt314],
quote90 0 147374452577 0 202924386 1261313 0 0 0 0 0 0 [rt1,rt2,rt2,rt2,rt8,rt2,rt0,rt631,rt1,rt1,rt0,rt0,rt1,rt1,rt5,rt2,rt0,rt0,rt3,(108907816,2485132),(80546897,3401659),rt2,(211589284,1212351),rt749,rt750] [rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt271,rt271,rt271,rt153,rt153,rt153,rt271,rt153,rt153,rt153,rt271,rt153,(100393672,2706506),rt751,rt751,rt749,rt750],
quote90 11937 147431854901 864041411 219256805 1169025 0 0 0 0 0 0 [rt3,rt2,rt3,rt8,rt2,rt2,rt2,rt279,rt0,rt1,rt1,rt3,rt1,rt3,rt3,rt0,rt3,rt1,rt0,rt746,rt747,rt1,rt1,rt313,rt314] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt94,rt94,rt94,rt59,rt59,rt59,rt94,rt59,rt59,rt59,rt94,rt59,rt748,rt315,rt315,rt313,rt314]]
private theorem success : checkAll pk2_29_9_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨31618864210216572,50089859921153904,45445855880957416,57674526906093328,40278527922619808,53999214061194072,52206210591258256,59684572044031112⟩,⟨31618863230814116,46691679027637872,41021217566917888,52630181176683360,37417745181084144,49894772872755352,45955235596587720,54968411101200648⟩,⟨23543355924562412,34632055779180616,37702737784002752,45031349823279352,33017972128750976,42072993405398904,41125723675274472,47485727006776712⟩,⟨15812245944744022,33484273839483168,37487720231677056,44272769955696208,29334479441800408,41135715037807152,41125719439826976,46827406637015824⟩,⟨12760410406123426,31236359720034988,35517218064571112,42303029523418128,26536382333999652,38777614158211080,39590869132208312,45186510019563200⟩,⟨12760410285718338,31008617914672600,30965856412476488,40089695442336416,24970930858154084,37920653306195072,36296549465833648,43471203990006864⟩,⟨10037567591889048,27612646546007376,30965851934401412,38391756795027312,24031655566814720,34903178566638268,35886491675961872,41847986790680336⟩,⟨10037567398312452,27612646352430780,28349816198010776,37044367820323232,22865481375327652,34295634038009092,33900068571180964,40651925756700544⟩,⟨4159126163498889,25715081063058444,25733775569109084,35477399333075064,17817807793785920,32607529725377764,31083605529976976,38834357943762704⟩,⟨4159125329203273,23286240240080064,25733774734813468,34379525398614268,17817806959490304,30941081349494344,31083604695681360,37961032893829264⟩,⟨4159125123069961,23286240033946752,25733774528680156,34379525192480956,17817806753356992,30941081143361032,31083604489548048,37961032687695952⟩,⟨3151446056101190,20918116507575300,25733769991274404,33309094382414152,17784365654299284,29316290252907160,31083599952142296,37109537040043312⟩,⟨3151444316065850,20918114767539960,21970047595376864,27709118550296132,16700443944027048,28694201568773160,28356169416756112,35472384452355928⟩,⟨3151443906672706,8348663428509807,14442605874259314,20673287225082576,11280843683449424,19727859658580876,19993369640666532,25698596154072156⟩,⟨2701452940,6222352001751362,6255967440897070,12478316741195492,7872985671586849,14168191400562390,14128950411030978,20424156140006516⟩]
private theorem credit : claim92 pk2_29_9_1_0 mn introIndices startCap (flat92 60880616332909648) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_9_1_0 lg 60880616332909648 ≤ 106646530921261276 := by decide +kernel
theorem cert : Cert pk2_29_9_1_0 vx1 106646530921261276 := approve _ lg mn tickets _ success 60880616332909648 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_9_1_0 106646530921261276 ≤ 110252887818013975 := by decide +kernel
end pk2_29_9_1_0_v
namespace pk2_29_9_8_0_v
private def lg : Ledger := ⟨vx1,![899820796631,116415686661,3171813642,652093889],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![679720457806,13425196678,6496524718,0],
![0,0,11172860838,0],
vx0,
![0,90872298618,0,1073790541],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,754543738457,11147648797,1854486703],
![14764453557401,0,165491706236,0],
vx0,
![27564707872140,411492491986,0,0],
![22909134300221,168625189342,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706973990433,147432658804,25872311412,531600714]
  | some i => match i.val with
    | 1 => ![339162330499,51041105761,8669967115,546763225]
    | 3 => ![767009209252,58285707578,12759173040,270022592]
    | 4 => ![1439923268122,52578385776,19735360615,354778694]
    | 5 => vx27
    | 7 => vx27
    | 9 => ![2194047133173,147487337062,24474625742,663975242]
    | 10 => vx27
    | 12 => ![2136767919226,148755285993,25650400082,682948394]
    | 13 => ![2044025245432,144073304069,19536084092,714398490]
    | 15 => ![2342662247432,148253501149,25263679832,620333964]
    | 16 => ![3153358730432,155026044899,30138694911,452860732]
    | 17 => vx27
    | 18 => ![2203648593174,145750196076,22539082826,660794744]
    | 23 => ![2706973990433,149043248445,25872311412,531600714]
    | 24 => ![2701267292158,148972475668,25817769024,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,(190996409,1360167),rt1,rt0,(162216129,1624554),(119613884,2250336),(148022212,1786745),(73097359,3766214),rt5,rt1,(152119376,1739927),rt0,rt5,rt3,rt0,rt1,rt0,rt3,rt3,(69437992,3969324),(36577389,7658193),rt2,(188663738,1379499),rt350,rt142] [rt217,rt217,rt217,rt217,rt217,rt217,rt217,rt217,rt364,rt364,rt364,rt218,rt218,rt218,rt364,rt218,rt218,rt218,rt364,rt218,rt218,rt1056,rt1056,rt350,rt142],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt0,rt1,rt1,(241378531,1044024),rt1,(160918995,1639376),rt0,(98339371,2766094),rt1,rt0,(173197757,1507675),rt0,rt1,rt3,rt1,rt1,rt1,rt1,rt0,(79059653,3471301),(44733687,6238729),rt2,(193502101,1339401),rt1057,rt1058] [rt219,rt219,rt219,rt219,rt219,rt219,rt219,rt219,rt365,rt365,rt365,rt280,rt280,rt280,rt365,rt280,rt280,rt280,rt365,rt280,(73357205,3752020),rt1059,rt1059,rt1057,rt1058],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt8,rt1,rt2,rt2,rt2,rt1,rt1,(141402258,1882575),rt5,rt0,(209157487,1226092),rt0,rt0,rt3,rt1,rt0,rt0,rt0,rt1,(95474212,2849202),(57561849,4818109),(325605439,728050),(201111841,1276335),(135002309,1979011),(139017840,1918504)] [rt450,rt450,rt450,rt450,rt450,rt450,rt450,rt450,rt900,rt900,rt900,rt634,rt634,rt634,rt900,rt634,rt634,rt634,rt900,rt634,(94393659,2882265),(119211140,2258074),(119211140,2258074),(135002309,1979011),(139017840,1918504)],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt0,rt0,rt0,rt5,rt1,rt3,rt0,rt79,rt6,rt0,rt3,rt1,rt6,rt0,rt11,rt11,rt5,rt9,rt6,rt366,rt367,rt2,rt633,rt166,rt167] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt56,rt56,rt56,rt32,rt32,rt32,rt56,rt32,rt32,rt32,rt56,rt32,rt368,rt168,rt168,rt166,rt167],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt1,rt109,rt1,rt79,rt0,rt3,rt5,rt2,rt5,rt1,rt3,rt1,rt3,rt1,rt3,rt366,rt367,rt1,rt633,rt166,rt167] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt56,rt56,rt56,rt32,rt32,rt32,rt56,rt32,rt32,rt32,rt56,rt32,rt368,rt168,rt168,rt166,rt167],
quote90 11937 147486542085 3780012657 207412012 1235955 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,rt1,rt1,rt1,(151077885,1751828),rt3,rt2,rt1,rt2,rt0,rt2,rt2,rt0,rt2,rt0,rt2,(99162333,2742222),(54784341,5068696),rt2,(199464207,1289990),rt1060,rt1061] [rt220,rt220,rt220,rt220,rt220,rt220,rt220,rt220,rt369,rt369,rt369,rt281,rt281,rt281,rt369,rt281,rt281,rt281,rt369,rt281,(89838921,3040119),rt1062,rt1062,rt1060,rt1061],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt5,rt1,rt6,rt0,rt0,rt109,rt1,rt79,rt0,rt6,rt0,rt6,rt5,rt0,rt0,rt0,rt0,rt3,rt1,rt366,rt367,rt2,rt0,rt166,rt167] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt56,rt56,rt56,rt32,rt32,rt32,rt56,rt32,rt32,rt32,rt56,rt32,rt368,rt168,rt168,rt166,rt167],
quote90 11937 148754497309 3497980887 217376200 1179651 0 0 0 0 0 0 [rt1,rt2,rt2,rt2,rt3,(259094887,961897),rt2,(158335750,1668894),rt0,rt0,rt1,rt0,rt1,rt5,rt1,rt0,rt0,rt2,rt0,(101928861,2661975),(53692396,5175645),rt1,(198816459,1295358),rt1063,rt1064] [rt221,rt221,rt221,rt221,rt221,rt221,rt221,rt221,rt370,rt370,rt370,rt222,rt222,rt222,rt370,rt222,rt222,rt222,rt370,rt222,rt222,rt1065,rt1065,rt1063,rt1064],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt0,rt1,rt3,rt3,rt1,rt109,rt3,rt79,rt3,rt0,rt9,rt6,rt0,rt3,rt5,rt3,rt54,rt3,rt1,rt366,rt367,rt3,rt633,rt166,rt167] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt6,rt6,rt32,rt32,rt32,rt56,rt32,rt32,rt32,rt56,rt32,rt368,rt168,rt168,rt166,rt167],
quote90 11937 148252713015 3435608548 214098910 1198170 0 0 0 0 0 0 [rt9,rt1,rt6,rt1,rt0,rt0,rt1,rt3,rt1,rt0,rt0,rt1,rt5,rt3,rt6,rt3,rt6,rt11,rt9,(101018931,2688369),(57617478,4813199),rt1,(201144841,1276061),rt1066,rt1067] [rt66,rt66,rt66,rt66,rt66,rt66,rt66,rt66,rt371,rt371,rt371,rt282,rt282,rt282,rt371,rt282,rt282,rt282,rt371,rt282,(94484884,2879103),rt1068,rt1068,rt1066,rt1067],
quote90 1758 155025191008 6040582 202924386 1261313 0 0 0 0 0 0 [rt2,rt8,rt0,rt8,rt1,rt1,rt2,rt630,rt0,rt5,rt1,rt3,rt0,rt5,rt3,rt0,rt3,rt0,rt0,(112489554,2399679),(73072268,3767584),rt1,(210312711,1219565),rt1069,rt1070] [rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt372,rt372,rt372,rt283,rt283,rt283,rt372,rt283,rt283,rt283,rt372,rt283,(119828652,2246210),rt1071,rt1071,rt1069,rt1070],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt3,rt109,rt1,rt79,rt6,rt3,rt5,rt0,rt0,rt0,rt0,rt5,rt0,rt1,rt0,rt366,rt367,rt0,rt633,rt166,rt167] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt56,rt56,rt56,rt32,rt32,rt32,rt56,rt32,rt32,rt32,rt56,rt32,rt368,rt168,rt168,rt166,rt167],
quote90 11937 145749390969 4334771581 191009106 1360062 0 0 0 0 0 0 [rt0,rt1,rt0,rt1,rt2,(227667441,1121500),rt1,(139130089,1916812),rt0,rt2,rt3,rt1,rt0,rt1,rt2,rt1,rt1,rt3,rt0,(94608114,2874832),(54967382,5050768),rt2,(199572788,1289090),rt1072,rt1073] [rt223,rt223,rt223,rt223,rt223,rt223,rt223,rt223,rt373,rt373,rt373,rt284,rt284,rt284,rt373,rt284,rt284,rt284,rt373,rt284,(90139084,3029716),rt1074,rt1074,rt1072,rt1073],
quote90 11937 149042435919 856641946 219256805 1169025 0 0 0 0 0 0 [rt2,rt2,rt2,rt1,rt1,rt2,rt2,rt279,rt3,rt1,rt1075,rt1,rt3,rt1,rt0,rt8,rt1,rt0,rt0,rt1076,rt1077,rt1,(205264711,1248089),rt447,rt448] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt169,rt169,rt169,rt285,rt285,rt285,rt169,rt285,rt285,rt285,rt169,rt285,rt1078,rt449,rt449,rt447,rt448],
quote90 0 148971665069 0 218794581 1171637 0 0 0 0 0 0 [rt2,rt1,rt8,rt2,rt2,rt2,rt2,rt631,rt1,rt3,rt1,rt3,rt3,rt1,rt5,rt2,rt3,rt0,rt0,(102322670,2650552),(64453784,4288783),rt1,(205200176,1248453),rt1079,rt1080] [rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt374,rt374,rt374,rt286,rt286,rt286,rt374,rt286,rt286,rt286,rt374,rt286,(105695502,2561772),rt1081,rt1081,rt1079,rt1080],
quote90 11937 147431854901 2124575134 219256805 1169025 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,rt2,rt1,rt2,rt279,rt3,rt0,rt1075,rt5,rt1,rt0,rt0,rt0,rt1,rt0,rt5,rt1076,rt1077,rt1,rt1,rt447,rt448] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt169,rt169,rt169,rt287,rt287,rt287,rt169,rt287,rt287,rt287,rt169,rt287,rt1078,rt449,rt449,rt447,rt448]]
private theorem success : checkAll pk2_29_9_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33828158845661576,52299154556598904,47655150516402416,59883821541538336,42487822558064816,56208508696639072,54415505226703256,61893866679476112⟩,⟨33828157877660272,48900973674484032,43230512213764040,54839475823529528,39627039827930296,52104067519601504,48164530243433872,57177705748046808⟩,⟨18021545577959568,37733983738431792,39912033181770808,47240645221047400,35227267526518988,44282288803166952,43335019073042512,49695022404544760⟩,⟨18021540447120720,35693568341859852,39697014734053744,46482064458072904,31543773944177104,43345009540183840,43335013942203664,49036701139392520⟩,⟨14969703955591452,33445653269503012,37726511614039136,44512323072886152,28745675883467676,40986907707679104,41800162681676320,47395803569031232⟩,⟨14969701660299940,33217909289254196,33175147787058092,42298986816918016,27180222232735684,40129944680776672,38505840840415248,45680495364588464⟩,⟨12246858036622188,29821936990740536,33175142379134564,40601047239760464,26240946011547872,37112469011371424,38095782120695016,44057277235413488⟩,⟨12246857885309876,29821936839428224,30559106685008204,39253658307320664,25074771862325084,36504924525006536,36109359058178384,42861216243697976⟩,⟨6368415614975750,27924370514535340,27943065020585964,37686688784551952,20027097245262796,34816819176854656,33292894981453852,41043647395239584⟩,⟨6368414823318746,25495529734195568,27943064228928960,36588814892729768,20027096453605792,33150370843609840,33292894189796848,40170322387944760⟩,⟨6368414540374530,25495529451251352,27943063945984744,36588814609785552,20027096170661576,33150370560665624,33292893906852632,40170322105000544⟩,⟨5360734501506943,23127404952981060,27943058436680152,35518382827819908,19993654099705036,31525578698312912,33292888397548040,39318825485449064⟩,⟨5360732252027839,23127402703501956,24179335531338852,29918406486258148,18909731879989036,30903489504735156,30565457352718088,37681672388317920⟩,⟨3356365513569033,15119905572731416,9312218628905758,22882575394726256,13490131853093110,21937147828224568,22202657810310208,27907884323715840⟩,⟨1709821264,6454520085946694,7262046759920894,13716565136046324,8844024268417412,15371399073219964,16106069318517042,22633444123319592⟩]
private theorem credit : claim92 pk2_29_9_8_0 mn introIndices startCap (flat92 63089915556222384) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_9_8_0 lg 63089915556222384 ≤ 105246685422145463 := by decide +kernel
theorem cert : Cert pk2_29_9_8_0 vx1 105246685422145463 := approve _ lg mn tickets _ success 63089915556222384 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_9_8_0 105246685422145463 ≤ 109034853578753530 := by decide +kernel
end pk2_29_9_8_0_v
namespace pk2_4_0_0_0_v
private def lg : Ledger := ⟨vx1,vx14,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3915744119334,210546430038,91604598991,0],
vx0,
vx0,
![0,0,0,784691784],
vx0,
vx0,
vx0,
![0,0,0,1513488603],
vx0,
vx0,
vx0,
vx0,
![0,0,121223101660,0],
![26303909617180,861925610550,0,0],
vx0,
![16769411498910,366486874493,0,0],
vx5] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706974110946,147432830220,25872311360,531601829]
  | some i => match i.val with
    | 1 => ![339162340583,51041092743,8669967154,546762889]
    | 3 => ![767009209253,58285714048,12759172987,270022592]
    | 4 => ![1435012263923,55074262434,19235937777,308694356]
    | 5 => vx28
    | 7 => ![2044025258485,144073299126,19536084202,714398328]
    | 9 => ![2214112568485,143871023208,22241634014,657328808]
    | 10 => vx28
    | 12 => ![2192286636485,143887163438,20953112448,664558322]
    | 13 => vx28
    | 15 => ![2342686319485,144360431582,23805139290,620327184]
    | 16 => ![3153358538486,154334224888,30138694962,492677149]
    | 17 => vx28
    | 18 => ![2224462913486,143863347079,21260643008,653900162]
    | 23 => ![2706974110946,147432830220,25872311360,531601829]
    | 24 => ![2701267388486,147377863392,25817768954,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,rt5,rt3,rt0,(162875181,1617023),rt892,rt3,rt893,rt0,rt1,rt0,rt2,rt3,rt2,rt1,rt1,rt3,rt0,rt1,(243516401,1031943),(98363599,2765391),(355004007,669093),rt182,rt67,rt60] [rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt417,rt417,rt1,rt132,rt132,rt132,rt417,rt132,rt132,rt132,rt417,rt132,rt132,rt100,rt100,rt67,rt60],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt3,rt2,rt1,rt894,rt3,rt895,rt0,rt896,rt1,rt3,rt1,rt1,rt0,rt2,rt1,rt1,rt1,rt0,rt1,(248843286,1001843),(106519896,2542104),rt8,(249516585,998039),rt1085,rt1086] [rt65,rt65,rt65,rt65,rt65,rt65,rt65,rt65,rt635,rt635,rt1,rt225,rt225,rt225,rt1,rt225,rt225,rt225,rt635,rt225,rt225,rt1087,rt1087,rt1085,rt1086],
quote90 11937 55073474271 8038767761 221278160 1157603 221278160 1157603 176075538 1483825 99521492 2731804 [rt0,rt2,rt1,rt1,(307614506,791305),(226826829,1126250),rt2,(138616381,1924553),rt0,rt1,rt2,rt2,rt0,rt0,rt1,rt0,rt3,rt5,rt1,(246481944,1015186),(119254437,2257242),rt2,rt901,rt1088,rt1089] [rt226,rt226,rt226,rt226,rt226,rt226,rt226,rt226,rt1,(264552600,942708),rt1,rt227,rt227,rt227,rt2,rt227,rt227,rt227,rt1,rt227,rt227,rt1090,rt1090,rt1088,rt1089],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt5,rt0,rt0,rt0,rt0,rt5,rt1,rt79,rt6,rt0,rt0,rt3,rt3,rt0,rt3,rt6,rt3,rt9,rt3,rt1,rt376,rt1,rt1,rt170,rt171] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt0,rt0,rt29,rt29,rt29,rt1,rt29,rt29,rt29,rt0,rt29,rt29,rt172,rt172,rt170,rt171],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt3,rt2,rt0,rt2,rt2,rt109,(244201005,1028075),rt79,rt0,rt2,rt1,rt2,rt0,rt2,rt1,rt1,rt0,rt5,rt3,rt752,rt376,rt8,(253395524,981936),rt170,rt171] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,(252041328,986697),rt1,rt29,rt29,rt29,rt2,rt29,rt29,rt29,rt1,rt29,rt29,rt172,rt172,rt170,rt171],
quote90 11937 143870219373 3911888712 188488352 1380953 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,rt2,rt0,rt2,(137293984,1944479),rt0,rt1,rt3,rt2,rt3,rt2,rt8,rt3,rt1,rt5,rt1,(226448689,1128386),(116857109,2303300),rt2,(256345960,971562),rt1091,rt1092] [rt228,rt228,rt228,rt228,rt228,rt228,rt228,rt228,rt1,rt2,rt1,rt229,rt229,rt229,rt1,rt229,rt229,rt229,rt1,rt229,rt229,rt1093,rt1093,rt1091,rt1092],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt6,rt0,rt11,rt0,rt1,rt109,rt0,rt79,rt2,rt3,rt3,rt11,rt0,rt1,rt0,rt1,rt1,rt3,rt5,rt3,rt376,rt1,rt2,rt170,rt171] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt1,rt3,rt29,rt29,rt29,rt3,rt29,rt29,rt29,rt1,rt29,rt29,rt172,rt172,rt170,rt171],
quote90 11937 143886373889 3682988175 177568679 1471450 0 0 0 0 0 0 [rt3,rt8,rt2,rt2,rt0,rt1,(261913860,951986),(129340148,2064330),rt3,rt0,rt1,rt1,rt1,rt0,rt1,rt1,rt3,rt8,rt1,rt1,(116441027,2311294),rt1,(254940811,976502),rt1094,rt1095] [rt230,rt230,rt230,rt230,rt230,rt230,rt230,rt230,rt2,rt1,rt1,rt231,rt231,rt231,rt2,rt231,rt231,rt231,rt2,rt231,rt231,rt1096,rt1096,rt1094,rt1095],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt1,rt1,rt1,rt3,rt3,rt0,rt0,rt79,rt6,rt0,rt6,rt0,rt1,rt6,rt0,rt54,rt3,rt5,rt0,rt752,rt376,rt5,rt0,rt170,rt171] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt0,rt11,rt29,rt29,rt29,rt6,rt29,rt29,rt29,rt6,rt29,rt29,rt172,rt172,rt170,rt171],
quote90 11937 144359644682 3585633428 201738398 1271142 0 0 0 0 0 0 [rt9,rt1,rt6,rt3,rt3,(240455891,1049237),rt0,rt3,rt1,rt3,rt3,rt1,rt9,rt0,rt5,rt3,rt3,rt3,rt6,rt0,(119308186,2256210),rt8,rt2,rt1097,rt1098] [rt232,rt232,rt232,rt232,rt232,rt232,rt232,rt232,rt0,rt0,rt0,rt233,rt233,rt233,rt0,rt233,rt233,rt233,rt3,rt233,rt233,rt1099,rt1099,rt1097,rt1098],
quote90 2643 154333424249 13654496 250671290 991514 0 0 0 0 0 0 [rt1,rt2,rt0,rt1,rt2,(304431199,802497),rt2,rt630,rt1,rt1,rt8,rt3,rt1,rt0,rt3,rt1,rt0,rt5,rt3,(234142160,1084913),(134762516,1982624),rt8,(264957804,941283),rt1100,rt1101] [rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt2,rt2,rt1,rt234,rt234,rt234,rt2,rt234,rt234,rt234,(298955535,821749),rt234,rt234,rt1102,rt1102,rt1100,rt1101],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt1,rt3,rt0,rt0,rt3,rt109,rt0,rt79,rt9,rt0,rt6,rt1,rt0,rt3,rt0,rt5,rt2,rt1,rt0,rt752,rt376,rt2,rt2,rt170,rt171] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt5,rt0,rt29,rt29,rt29,rt5,rt29,rt29,rt29,rt0,rt29,rt29,rt172,rt172,rt170,rt171],
quote90 11937 143862558521 4397414103 180174870 1449851 0 0 0 0 0 0 [rt1,rt2,rt1,rt1,rt1,(214753908,1194469),rt2,(131238485,2035725),rt1,rt2,rt0,rt2,rt1,rt1,rt1,rt1,rt0,rt1,rt1,(226443056,1128418),(117054425,2299509),rt1,(255276177,975323),rt1103,rt1104] [rt235,rt235,rt235,rt235,rt235,rt235,rt235,rt235,rt0,rt2,rt1,rt236,rt236,rt236,rt1,rt236,rt236,rt236,rt2,rt236,rt236,rt1105,rt1105,rt1103,rt1104],
quote90 11937 147431854901 945412196 219256805 1169025 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt2,rt2,rt2,rt279,rt0,rt0,rt2,rt3,rt0,rt0,rt5,rt2,rt0,rt1,rt1,rt1,rt1106,rt8,(260305259,957641),rt451,rt452] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt2,rt2,rt2,rt84,rt84,rt84,rt2,rt84,rt84,rt84,rt2,rt84,rt84,rt453,rt453,rt451,rt452],
quote90 0 147376927943 0 218794581 1171637 0 0 0 0 0 0 [rt2,rt1,rt2,rt8,rt8,rt2,rt2,rt631,rt8,rt3,rt1,rt3,rt1,rt5,rt1,rt1,rt0,rt3,rt0,rt1,(126144032,2124879),rt8,(260245780,957850),rt1107,rt1108] [rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt1,rt2,rt2,rt237,rt237,rt237,(279836394,888971),rt237,rt237,rt237,rt2,rt237,rt237,rt1109,rt1109,rt1107,rt1108],
quote90 11937 147431854901 4020226241 219256805 1169025 0 0 0 0 0 0 [rt1,rt2,rt2,rt2,rt8,rt2,rt1,rt279,rt3,rt1,rt2,rt3,rt0,rt3,rt3,rt3,rt0,rt0,rt1,(229067517,1113588),rt1106,rt8,(260305259,957641),rt451,rt452] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt1,rt2,rt2,rt84,rt84,rt84,rt1,rt84,rt84,rt84,rt2,rt84,rt84,rt453,rt453,rt451,rt452]]
private theorem success : checkAll pk2_4_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨39126059263075048,57597054974012376,52953050933815888,65181721958951808,47785722975478280,61506409114052544,59713405644116728,67191767096889584⟩,⟨39126058312840408,54198874109664168,48528412648944176,60137376258709664,44924940263110432,57401967954781640,53462430678614016,62475606183226928⟩,⟨31218064439812060,42119909447246920,45209932567830144,52538544607106736,40452178272493328,49588615449040416,48632918459101864,54992921790604104⟩,⟨23319440411335132,40991468306074272,44994914698268160,51779964422287304,36841673908391512,48642909504398256,48632913906418080,54334601103606936⟩,⟨20267604486722152,38743553800633712,43024412145169832,49810223604016856,34043576414598384,46284808238809808,47098063212807032,52693704100161928⟩,⟨20267603907458512,38515811536412776,38473050034216656,47596889064076576,32478124479894260,45427846927935256,43803743087573816,50978397611747040⟩,⟨17544760909671202,35119839863789560,38473045252183576,45898950112809480,31538848884596892,42410371884420448,43393684993744032,49355180108462512⟩,⟨17544760241271346,35119839195389704,35857009040969680,44551560663282136,30372674218286560,41802826880968024,41407261414139856,48159118599659456⟩,⟨11666318724252068,33222273623811624,33240968129862256,42984591893828232,25325000354539092,40114722286130960,38590798090730136,46341550504515888⟩,⟨11666318050387196,30793432961263988,33240967455997384,41886718119798184,25324999680674220,38448274070678264,38590797416865264,45468225615013184⟩,⟨11666317896882108,30793432807758900,33240967302492296,41886717966293096,25324999527169132,38448273917173176,38590797263360176,45468225461508096⟩,⟨10658638452800066,28425308904274180,33240962387973272,40816286779113016,25291558050998164,36823482649606032,38590792348841152,44616729436742192⟩,⟨10658638158177634,28425308609651748,29477241437488636,35216312392407960,24207637786138832,36201395410884952,35863363258867872,42979578294467704⟩,⟨10658637753690226,15855857275527100,21949799721276828,28180481072100096,18788037530466944,27235053505598400,27500563487684040,33205790001089676⟩,⟨17048791048,7011278501826379,9674649760609114,16685911213644444,11172599370809836,18256717252522288,20847232082627904,27931349964340348⟩]
private theorem credit : claim92 pk2_4_0_0_0 mn introIndices startCap (flat92 68387811436804168) qs92 = true := by decide +kernel
private theorem amount : price pk2_4_0_0_0 lg 68387811436804168 ≤ 131389336248918760 := by decide +kernel
theorem cert : Cert pk2_4_0_0_0 vx1 131389336248918760 := approve _ lg mn tickets _ success 68387811436804168 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_4_0_0_0 131389336248918760 ≤ 135613831988471975 := by decide +kernel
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
![3139029892991,88334325718,35938234844,0],
![678186704520,993250245617,1177416567,0],
vx0,
![0,0,0,906287514],
![0,0,331374162,0],
vx0,
vx0,
vx0,
vx0,
![0,0,175940202134,0],
vx0,
vx0,
vx0,
![26656803555510,0,0,1381799651],
vx0,
![16769411498910,357374343747,0,0],
vx5] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx17
  | some i => match i.val with
    | 1 => ![339162325373,51041099859,8669967154,546762984]
    | 3 => vx52
    | 4 => ![919784436353,67937137689,16544308683,204205064]
    | 5 => vx7
    | 7 => vx18
    | 9 => vx53
    | 10 => vx18
    | 12 => ![1824266796979,132366370314,20885748395,666892902]
    | 13 => vx7
    | 15 => ![1904719821979,133046822781,24787907592,637259330]
    | 16 => ![2680876869978,144506813992,29242604147,520105876]
    | 17 => vx18
    | 18 => ![1809221496979,132276538866,20713496718,672862692]
    | 23 => vx17
    | 24 => vx17
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt3,rt1,rt0,rt333,rt334,rt335,rt336,rt2,rt1,rt1,rt3,rt3,rt3,rt0,rt1,rt1,rt3,rt2,rt1110,rt902,rt0,rt182,rt67,rt60] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt0,rt1,rt1,rt68,rt68,rt68,rt1,rt68,rt68,rt68,rt1111,rt68,rt68,rt100,rt100,rt67,rt60],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt0,rt2,rt3,rt623,rt1,rt337,rt0,rt338,rt2,rt0,rt5,rt0,rt3,rt1,rt1,rt2,rt3,rt3,rt3,rt1,rt1112,rt2,rt753,rt454,rt316] [rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt3,rt5,rt3,rt85,rt85,rt85,rt0,rt85,rt85,rt85,(263743963,945551),rt85,rt85,rt455,rt455,rt454,rt316],
quote90 11937 67936353420 7761063796 250671290 991514 250671290 991514 190038077 1368109 146409758 1807120 [rt1,rt2,rt1,rt1,rt1,(193986867,1335383),(240058779,1051481),(118547516,2270824),rt2,rt1,rt1,rt5,rt1,rt1,rt1,rt1,rt0,rt3,rt0,rt2,(102704914,2639465),rt8,(253644323,981061),(145317805,1823574),(144514129,1835684)] [rt456,rt456,rt456,rt456,rt456,rt456,rt456,rt456,rt0,rt0,rt3,rt457,rt457,rt457,rt2,rt457,rt457,rt457,rt1,rt457,rt457,(142419077,1867253),(142419077,1867253),(145317805,1823574),(144514129,1835684)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt5,rt0,rt1,rt0,rt2,rt5,rt3,rt42,rt3,rt0,rt0,rt0,rt3,rt1,rt11,rt6,rt6,rt3,rt5,rt0,rt173,rt3,rt1,rt69,rt51] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt0,rt1,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt0,rt10,rt10,rt70,rt70,rt69,rt51],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,rt2,rt77,rt719,rt42,rt0,rt5,rt3,rt2,rt0,rt2,rt0,rt0,rt3,rt0,rt5,rt1,rt173,rt2,rt330,rt69,rt51] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt2,rt1,rt10,rt10,rt10,(252137547,986358),rt10,rt10,rt10,rt2,rt10,rt10,rt70,rt70,rt69,rt51],
quote90 11937 132295694275 4333975687 207699265 1234332 0 0 0 0 0 0 [rt1,rt2,rt0,rt1,rt8,rt1,(306356474,795728),rt628,rt0,rt2,rt0,rt1,rt0,rt1,rt2,rt0,rt1,rt0,rt1,rt2,rt1113,rt2,rt1,rt458,rt377] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt0,rt2,rt2,rt86,rt86,rt86,rt0,rt86,rt86,rt86,rt1,rt86,rt86,rt459,rt459,rt458,rt377],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt6,rt3,rt6,rt1,rt1,rt77,rt3,rt42,rt1,rt5,rt1,rt6,rt1,rt5,rt0,rt3,rt0,rt5,rt1,rt2,rt173,rt2,rt330,rt69,rt51] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt6,rt5,rt9,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt70,rt70,rt69,rt51],
quote90 11937 132365576532 4120822489 176997794 1476181 0 0 0 0 0 0 [rt0,rt2,rt2,rt2,rt1,rt1021,rt2,rt721,rt0,rt0,(298976248,821677),rt0,rt8,rt5,rt0,rt0,rt1,rt1,rt0,rt2,rt1114,rt2,(255477521,974615),rt460,rt461] [rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt2,rt1,rt1,rt87,rt87,rt87,rt1,rt87,rt87,rt87,rt2,rt87,rt87,rt462,rt462,rt460,rt461],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt1,rt0,rt3,rt5,rt0,rt0,rt0,rt42,rt6,rt1,rt6,rt6,rt5,rt9,rt5,rt5,rt6,rt0,rt0,rt0,rt173,rt3,rt1,rt69,rt51] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt1,rt1,rt10,rt10,rt10,rt0,rt10,rt10,rt10,rt3,rt10,rt10,rt70,rt70,rt69,rt51],
quote90 11937 133045887317 4021625026 210066943 1220953 0 0 0 0 0 0 [rt5,rt3,rt6,rt0,rt0,rt1,rt3,(153011723,1729731),rt3,rt0,rt1,rt6,rt5,rt0,rt5,rt1,rt6,rt9,rt54,rt3,(109080683,2481008),rt2,rt2,(146313450,1808571),rt1115] [rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt0,rt1,rt1,rt463,rt463,rt463,rt2,rt463,rt463,rt463,rt0,rt463,rt463,(143905510,1844855),(143905510,1844855),(146313450,1808571),rt1115],
quote90 11937 144506028565 431168274 247818608 1007633 0 0 0 0 0 0 [rt1,rt2,rt1,rt1,rt2,rt2,rt1,rt722,rt8,rt0,rt5,rt1,rt0,rt5,rt0,rt2,rt0,rt0,rt3,rt2,rt1116,rt2,(264590777,942574),rt464,rt465] [rt47,rt47,rt47,rt47,rt47,rt47,rt47,rt47,rt1,rt5,rt1,rt88,rt88,rt88,rt0,rt88,rt88,rt88,rt1,rt88,rt88,rt466,rt466,rt464,rt465],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt3,rt3,rt0,rt3,rt0,rt77,rt0,rt42,rt0,rt0,rt11,rt1,rt3,rt0,rt1,rt5,rt0,rt5,rt0,rt1,rt173,rt3,rt330,rt69,rt51] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt3,rt0,rt10,rt10,rt10,rt2,rt10,rt10,rt10,rt0,rt10,rt10,rt70,rt70,rt69,rt51],
quote90 11937 132275739844 4782094550 175538037 1488279 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt2,rt1,rt2,rt723,rt2,rt1,rt1,rt1,rt5,rt2,rt1,rt3,rt1,rt3,rt0,(291706655,847236),rt1117,rt2,rt2,rt467,rt468] [rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt2,rt1,rt2,rt89,rt89,rt89,rt2,rt89,rt89,rt89,rt2,rt89,rt89,rt469,rt469,rt467,rt468],
quote90 11937 135225714690 1618176933 201793583 1270685 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt2,rt141,rt2,rt91,rt2,rt1,rt0,rt3,rt3,rt1,rt3,rt2,rt0,rt0,rt0,(305736556,797908),rt317,rt1,rt331,rt133,rt95] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt0,rt5,rt0,rt18,rt18,rt18,rt0,rt18,rt18,rt18,(298735901,822522),rt18,rt18,rt134,rt134,rt133,rt95],
quote90 10181 135225714690 221058815 201793583 1270685 0 0 0 0 0 0 [rt1,rt1,rt2,rt2,rt1,rt1,rt2,rt91,rt2,rt0,rt1,rt5,rt0,rt2,rt5,rt1,rt0,rt1,rt3,rt2,rt317,rt8,rt331,rt133,rt95] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt2,rt2,rt2,rt18,rt18,rt18,rt2,rt18,rt18,rt18,rt2,rt18,rt18,rt134,rt134,rt133,rt95],
quote90 11937 135225714690 4446228486 201793583 1270685 0 0 0 0 0 0 [rt2,rt2,rt2,rt1,rt1,rt141,rt1,rt91,rt1,rt0,rt1,rt0,rt0,rt2,rt0,rt2,rt2,rt0,rt0,rt1,rt317,rt2,rt331,rt133,rt95] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt0,rt0,rt3,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt2,rt18,rt18,rt134,rt134,rt133,rt95]]
private theorem success : checkAll pk2_4_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨32929279731361200,51400275442298520,46756271402102040,58984942427237968,41588943443764440,55309629582338688,53516626112402880,60994987565175736⟩,⟨32929279023178952,48002094820002712,42331633359282720,53940596969048208,38728160973448976,51205188665120176,47265651388952552,56278826893565488⟩,⟨20200542871219152,38934722199930424,39013155019336944,46341767058613544,35678690852574872,44275968876428472,42436140910608648,48796144242110896⟩,⟨20200540518543040,36995567951826304,38913952296135112,45583189073801776,32515015314068464,43386072833564008,42436138557932536,48137825755121392⟩,⟨17412553188799668,34859211586355816,37212730461254912,43837063900791936,30000012126750712,41274270722680088,41093247801132432,46606137219665376⟩,⟨17412552855784028,34859211253340176,33252694673748212,42041493104889072,28569618732604268,40545286396900328,38235747417389064,45142232850620448⟩,⟨14912278816287794,31612409062375524,33252692139727868,40405907006329064,27711380361905448,37800919055245648,37852433133857880,43591478386990016⟩,⟨14912278429466842,31612408675554572,30960140087476928,39306719376513920,26644788179616360,37285209502352192,36116079395287384,42570913191435424⟩,⟨9454390501120052,30436116047280448,28667585707856948,37997282725963968,22046448993071164,35851539153416088,33592488046049600,40994359773534664⟩,⟨9454388081416184,28071975537868368,28667583288153080,36946046839431136,22046446573367296,34296033617053644,33592485626345732,40160343638057824⟩,⟨9454387662884972,28071975119337156,28667582869621868,36946046420899928,22046446154836084,34296033198522432,33592485207814520,40160343219526616⟩,⟨8797432853645684,25766937856835312,28667580244585532,35921091165705352,22044654637859744,32779415034743972,33592482582778184,39347177221611640⟩,⟨8797432410493532,25766937413683160,25355888569610072,32514635447848056,21063378506988032,32259971837672660,31200291883680648,37954489161420552⟩,⟨8797432038655580,15054962844750784,18732505734125504,25277930266370572,16156999696552278,24133226341294744,23780317990349592,29421484279168488⟩,⟨5237020104,6706008727420220,8412596233350613,15118599723750728,9549355945335192,16322413045418764,17961946941665702,24735004041749272⟩]
private theorem credit : claim92 pk2_4_4_0_0 mn introIndices startCap (flat92 62191033741515552) qs92 = true := by decide +kernel
private theorem amount : price pk2_4_4_0_0 lg 62191033741515552 ≤ 120532403132605363 := by decide +kernel
theorem cert : Cert pk2_4_4_0_0 vx1 120532403132605363 := approve _ lg mn tickets _ success 62191033741515552 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_4_4_0_0 120532403132605363 ≤ 124756898872158578 := by decide +kernel
end pk2_4_4_0_0_v
namespace pk2_5_0_0_0_v
private def lg : Ledger := ⟨vx1,vx14,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3915744119334,80612696954,37425280004,0],
vx0,
![0,782615969,0,0],
![0,129151117116,0,784691784],
vx0,
vx0,
![0,0,0,1513488603],
vx0,
vx0,
vx0,
vx0,
![0,0,54179318987,0],
![0,861925610550,121223101660,0],
![26303909617180,0,0,0],
vx0,
![16769411498910,366486874493,0,0],
vx5] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706974110946,147432830219,25872311587,531601829]
  | some i => match i.val with
    | 1 => ![339162340583,51041092743,8669967154,546762889]
    | 3 => ![767009209253,58285714047,12759172987,270022592]
    | 4 => ![1435012263923,55074259608,19235937777,308694356]
    | 5 => vx54
    | 7 => ![2044025258485,144073299125,19536084202,714398328]
    | 9 => ![2214112568485,143871023208,22241633854,657328808]
    | 10 => vx54
    | 12 => ![2192286636485,148580563801,20953112440,664558322]
    | 13 => vx54
    | 15 => ![2342686319485,144360431582,23805139282,620327184]
    | 16 => ![3153358538486,154334224888,30138694962,492677149]
    | 17 => ![2044025258485,144073299125,19536084202,714398328]
    | 18 => ![2224462913486,143863347078,21260643018,653900162]
    | 23 => ![2706974110946,147432830219,25872311360,531601829]
    | 24 => ![2701267388486,147377863391,25817768954,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt5,(191772389,1353736),rt3,rt0,(162875181,1617023),rt892,rt3,rt893,rt5,rt1,rt0,rt1,rt0,rt2,rt2,rt1,rt0,rt1,rt0,(243516401,1031943),(98363599,2765391),rt8,rt182,rt67,rt60] [rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt417,rt1,rt417,rt132,rt132,rt132,rt417,rt132,rt132,rt132,rt417,rt132,rt132,rt100,rt100,rt67,rt60],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt1,rt2,rt0,rt894,rt1,rt895,rt5,rt896,rt1,rt3,rt3,rt0,rt1,rt1,rt0,rt2,rt2,rt3,rt0,(248843286,1001843),(106519896,2542104),rt2,(249516585,998039),rt1085,rt1086] [rt65,rt65,rt65,rt65,rt65,rt65,rt65,rt65,rt635,rt635,rt1,rt225,rt225,rt225,rt635,rt225,rt225,rt225,rt635,rt225,rt225,rt1087,rt1087,rt1085,rt1086],
quote90 11937 55073474271 8038767761 221278160 1157603 221278160 1157603 176075538 1483825 99521492 2731804 [rt2,rt2,rt2,rt2,rt1,(226826829,1126250),rt1,(138616381,1924553),rt0,rt3,rt2,rt3,rt3,rt0,rt0,rt1,rt3,rt3,rt0,rt1,(119254437,2257242),rt8,rt901,rt1088,rt1089] [rt226,rt226,rt226,rt226,rt226,rt226,rt226,rt226,rt2,rt2,rt2,rt227,rt227,rt227,rt2,rt227,rt227,rt227,rt2,rt227,rt227,rt1090,rt1090,rt1088,rt1089],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt6,rt3,rt3,rt1,rt0,rt0,rt0,rt79,rt6,rt0,rt1,rt3,rt6,rt0,rt5,rt5,rt5,rt6,rt5,rt3,rt376,rt0,rt2,rt170,rt171] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt1,rt0,rt29,rt29,rt29,rt1,rt29,rt29,rt29,rt1,rt29,rt29,rt172,rt172,rt170,rt171],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt3,(315098077,764993),rt0,rt2,rt1,rt109,rt1,rt79,rt0,rt1,rt0,rt2,rt1,rt1,rt3,rt0,rt0,rt0,rt0,rt752,rt376,(367083301,646341),(253395524,981936),rt170,rt171] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt2,(252041328,986697),rt29,rt29,rt29,rt2,rt29,rt29,rt29,rt1,rt29,rt29,rt172,rt172,rt170,rt171],
quote90 11937 143870219373 3911888712 188488352 1380953 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt1,(224662906,1138477),rt1,(137293984,1944479),rt1,rt2,rt3,rt1,rt5,rt1,rt1,rt0,rt1,rt1,rt2,(226448689,1128386),(116857109,2303300),rt2,rt2,rt1091,rt1092] [rt228,rt228,rt228,rt228,rt228,rt228,rt228,rt228,rt2,rt2,rt1,rt229,rt229,rt229,rt1,rt229,rt229,rt229,(259234397,961406),rt229,rt229,rt1093,rt1093,rt1091,rt1092],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt3,rt5,rt6,rt3,rt3,rt109,rt3,rt79,rt0,rt9,rt3,rt5,rt5,rt3,rt1,rt0,rt1,rt0,rt1,rt0,rt376,rt1,rt2,rt170,rt171] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt0,rt1,rt29,rt29,rt29,rt3,rt29,rt29,rt29,rt3,rt29,rt29,rt172,rt172,rt170,rt171],
quote90 11937 148579764093 3504621416 177568679 1471450 0 0 0 0 0 0 [rt0,rt8,rt1,rt2,rt0,rt1,rt1,(129340148,2064330),rt1,rt3,rt2,rt0,rt0,rt0,rt0,rt0,rt1,rt2,rt5,(229911561,1108819),(116441027,2311294),rt8,(254940811,976502),rt1094,rt1095] [rt230,rt230,rt230,rt230,rt230,rt230,rt230,rt230,rt1,rt2,(258311365,964652),rt231,rt231,rt231,rt1,rt231,rt231,rt231,rt2,rt231,rt231,rt1096,rt1096,rt1094,rt1095],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt1,rt0,rt3,rt0,rt1,rt109,rt3,rt79,rt54,rt1,rt6,rt6,rt0,rt6,rt3,rt3,rt6,rt3,rt1,rt752,rt376,rt1,rt0,rt170,rt171] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt6,rt6,rt54,rt29,rt29,rt29,rt3,rt29,rt29,rt29,rt6,rt29,rt29,rt172,rt172,rt170,rt171],
quote90 11937 144359644682 3585633428 201738398 1271142 0 0 0 0 0 0 [rt5,rt0,rt9,rt3,rt0,rt0,rt0,rt3,rt0,rt0,rt0,rt5,rt5,rt0,rt9,rt1,rt11,rt6,rt5,rt0,(119308186,2256210),rt2,rt2,rt1097,rt1098] [rt232,rt232,rt232,rt232,rt232,rt232,rt232,rt232,rt0,rt0,rt3,rt233,rt233,rt233,rt0,rt233,rt233,rt233,rt0,rt233,rt233,rt1099,rt1099,rt1097,rt1098],
quote90 2643 154333424249 13654496 250671290 991514 0 0 0 0 0 0 [rt8,rt2,rt1,rt2,rt2,rt2,rt1,rt630,rt1,rt3,rt2,rt5,rt0,rt5,rt1,rt1,rt0,rt0,rt3,(234142160,1084913),(134762516,1982624),rt8,(264957804,941283),rt1100,rt1101] [rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt2,rt1,rt1,rt234,rt234,rt234,rt2,rt234,rt234,rt234,rt2,rt234,rt234,rt1102,rt1102,rt1100,rt1101],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt3,rt109,rt0,rt79,rt11,rt0,rt11,rt0,rt1,rt0,rt0,rt6,rt3,rt1,rt5,rt752,rt376,rt0,(253395524,981936),rt170,rt171] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt0,rt0,rt29,rt29,rt29,rt0,rt29,rt29,rt29,rt0,rt29,rt29,rt172,rt172,rt170,rt171],
quote90 11937 143862558521 4397414103 180174870 1449851 0 0 0 0 0 0 [rt0,rt1,rt1,(322130902,740266),rt0,(214753908,1194469),rt1,(131238485,2035725),rt1,rt2,rt3,rt2,rt5,rt1,rt2,rt1,rt0,rt0,rt1,(226443056,1128418),(117054425,2299509),rt1,(255276177,975323),rt1103,rt1104] [rt235,rt235,rt235,rt235,rt235,rt235,rt235,rt235,rt1,rt1,rt1,rt236,rt236,rt236,rt2,rt236,rt236,rt236,rt1,rt236,rt236,rt1105,rt1105,rt1103,rt1104],
quote90 11937 147431854901 945412196 219256805 1169025 0 0 0 0 0 0 [rt2,rt1,rt8,rt2,rt2,rt2,rt2,rt279,rt3,rt1,rt2,rt0,rt1,rt3,rt0,rt8,rt5,rt1,rt0,(229067517,1113588),rt1106,rt8,(260305259,957641),rt451,rt452] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt2,rt0,rt2,rt84,rt84,rt84,rt1,rt84,rt84,rt84,rt0,rt84,rt84,rt453,rt453,rt451,rt452],
quote90 0 147376927943 0 218794581 1171637 0 0 0 0 0 0 [rt0,rt2,rt1,rt1,rt1,rt2,rt2,rt631,rt2,rt1,rt1,rt0,rt5,rt3,rt0,rt2,rt0,rt0,rt1,(229027130,1113817),(126144032,2124879),rt8,(260245780,957850),rt1107,rt1108] [rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt1,rt2,rt1,rt237,rt237,rt237,rt1,rt237,rt237,rt237,rt1,rt237,rt237,rt1109,rt1109,rt1107,rt1108],
quote90 11937 147431854901 2908087761 219256805 1169025 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt1,rt2,rt2,rt279,rt1,rt0,rt1,rt1,rt0,rt2,rt0,rt0,rt0,rt3,rt5,(229067517,1113588),rt1106,(377093139,627487),rt2,rt451,rt452] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt1,rt1,rt1,rt84,rt84,rt84,rt2,rt84,rt84,rt84,rt1,rt84,rt84,rt453,rt453,rt451,rt452]]
private theorem success : checkAll pk2_5_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨35638590346626808,54109586057564144,49465582017367648,61694253042503568,44298254059030048,58018940197604304,56225936727668488,63704298180441344⟩,⟨35638589396392176,50711405193215936,45040943732495944,56649907342261432,41437471346662200,53914499038333408,49974961762165776,58988137266778696⟩,⟨19831977107633900,39544415268106136,41722464711445136,49051076750721728,36964710416108328,46101147592655408,45145450602716848,51505453934219088⟩,⟨19831972555025468,37504000449764608,41507446841958496,48292496565977648,33354206052081848,45155441648088592,45145446050108416,50847133247297272⟩,⟨16780136630492618,35256085944404180,39536944288940296,46322755747787320,30556108558368848,42797340382580280,43610595356577504,49206236243932400⟩,⟨16780136051739386,35028343680693656,34985582178497536,44109421208357464,28990656624175132,41940379072216128,40316275231854696,47490929756027904⟩,⟨14057293054031140,31632372008149496,34985577396543520,42411482257169416,28051381028956828,38922904028780384,39906217138103976,45867712252822448⟩,⟨14057292385913812,31632371340032168,32369541185612144,41064092807924600,26885206362929028,38315359025610488,37919793558782320,44671650744301920⟩,⟨8178850868984300,29734805768543860,29753500274594492,39497124038560464,21837532499271324,36627254430863200,35103330235462372,42854082649248128⟩,⟨8178850195119864,27305965105996656,29753499600730056,38399250264530856,21837531825406888,34960806215410936,35103329561597936,41980757759745856⟩,⟨8178850041614776,27305964952491568,29753499447224968,38399250111025768,21837531671901800,34960806061905848,35103329408092848,41980757606240768⟩,⟨7171170557777238,24937841009251348,29753494492950448,37328818884090192,21804090155975332,33336014754583208,35103324453818328,41129261541719360⟩,⟨7171170262622914,24937840714097024,25989773541933920,31728844496853224,20720169890584112,32713927515330224,32375895363313164,39492110398912992⟩,⟨7171169858135522,12368389379972612,18462331825722128,24693013176545384,15300569634912240,23747585610043696,24013095592129340,29718322105534972⟩,⟨14106065304,6644785921819197,8086502458800567,14731274274554458,9639765471619372,16357393716050382,17726253824354634,24443882068785648⟩]
private theorem credit : claim92 pk2_5_0_0_0 mn introIndices startCap (flat92 64900342520355928) qs92 = true := by decide +kernel
private theorem amount : price pk2_5_0_0_0 lg 64900342520355928 ≤ 127901867332482481 := by decide +kernel
theorem cert : Cert pk2_5_0_0_0 vx1 127901867332482481 := approve _ lg mn tickets _ success 64900342520355928 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_5_0_0_0 127901867332482481 ≤ 131839340803592492 := by decide +kernel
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
![3241871499306,88884652291,37115651411,0],
![0,992699891228,15147365289,0],
vx0,
![575345098205,0,0,906287514],
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,42323192338,0],
vx0,
vx0,
vx0,
![26656803555510,0,112930960534,1381799651],
vx29,
![16769411498910,357374371562,0,0],
vx5] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx55
  | some i => match i.val with
    | 1 => ![339162325373,51041099859,8669967153,546762984]
    | 3 => vx52
    | 4 => ![919459821803,68098779639,16604819573,203293267]
    | 5 => vx7
    | 7 => ![1706379934429,131726209451,19536080284,714398328]
    | 9 => vx53
    | 10 => vx7
    | 12 => ![1824266796979,132366370314,20885748050,666892902]
    | 13 => vx7
    | 15 => ![1904733781699,133046970069,23945085866,637254584]
    | 16 => ![2680876869978,144506813992,29242604146,520105876]
    | 17 => ![1706379934429,131726208490,19536080284,714398328]
    | 18 => ![1809221496979,132276538866,20713496718,672862692]
    | 23 => vx55
    | 24 => vx55
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt889,rt1012,rt5,rt0,rt333,rt334,rt335,rt336,rt2,rt1,rt8,rt1,rt0,rt3,rt0,rt1,rt1,rt3,rt0,rt1110,rt902,rt2,rt182,rt67,rt60] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt3,rt0,rt3,rt68,rt68,rt68,rt0,rt68,rt68,rt68,rt1111,rt68,rt68,rt100,rt100,rt67,rt60],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt0,rt2,rt3,rt1,rt3,rt337,rt3,rt338,rt1,rt1,rt0,rt1,rt1,rt3,rt1,rt1,rt0,rt1,rt0,rt1,rt1112,rt0,rt753,rt454,rt316] [rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt1,rt1,rt0,rt85,rt85,rt85,rt3,rt85,rt85,rt85,(263743963,945551),rt85,rt85,rt455,rt455,rt454,rt316],
quote90 11937 68097995710 7757574009 251588122 988290 251588122 988290 189971020 1368665 146945252 1799051 [rt2,rt1,rt1,rt1,rt2,(194598089,1330318),rt1,(118921040,2263647),rt1,rt0,rt8,rt3,rt5,rt1,rt3,rt2,rt0,rt0,rt0,rt2,(102698727,2639644),rt2,(253710311,980829),(145316838,1823589),(144513468,1835694)] [rt470,rt470,rt470,rt470,rt470,rt470,rt470,rt470,rt1,rt1,rt3,rt471,rt471,rt471,rt0,rt471,rt471,rt471,rt2,rt471,rt471,(142417635,1867275),(142417635,1867275),(145316838,1823589),(144513468,1835694)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt3,rt1,rt3,rt0,rt0,rt0,rt1,rt42,rt5,rt1,rt3,rt1,rt6,rt0,rt6,rt3,rt5,rt5,rt9,rt0,rt173,rt0,rt2,rt69,rt51] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt5,rt0,rt10,rt10,rt10,rt0,rt10,rt10,rt10,rt0,rt10,rt10,rt70,rt70,rt69,rt51],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt0,rt2,rt0,rt1,rt1,rt77,rt1,rt42,rt1,rt3,rt1,rt1,rt0,rt2,rt0,rt0,rt3,rt0,rt5,rt1,rt173,rt2,rt330,rt69,rt51] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt2,rt2,rt10,rt10,rt10,rt1,rt10,rt10,rt10,rt2,rt10,rt10,rt70,rt70,rt69,rt51],
quote90 11937 132295694275 4333975687 207699265 1234332 0 0 0 0 0 0 [rt1,rt1,rt1,rt2,rt0,(247560763,1009090),rt2,rt628,rt0,rt2,rt5,rt1,rt1,rt2,rt1,rt0,rt1,rt3,rt1,rt1,rt1113,rt1,rt2,rt458,rt377] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt1,rt2,rt2,rt86,rt86,rt86,rt2,rt86,rt86,rt86,rt1,rt86,rt86,rt459,rt459,rt458,rt377],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt6,rt3,rt6,rt0,rt0,rt77,rt3,rt42,rt5,rt5,rt0,rt9,rt0,rt3,rt0,rt0,rt3,rt0,rt0,rt2,rt173,rt0,rt2,rt69,rt51] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt5,rt9,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt5,rt10,rt10,rt70,rt70,rt69,rt51],
quote90 11937 132365576532 4120822489 176997794 1476181 0 0 0 0 0 0 [rt5,rt1,rt2,rt2,rt0,rt1,rt1,rt721,rt1,rt0,rt1,rt0,rt1,rt3,rt0,rt0,rt0,rt0,rt1,rt1,rt1114,rt2,rt1,rt460,rt461] [rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt0,rt2,rt2,rt87,rt87,rt87,rt2,rt87,rt87,rt87,rt1,rt87,rt87,rt462,rt462,rt460,rt461],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt0,rt1,rt3,rt1,rt0,rt77,rt1,rt42,rt6,rt3,rt6,rt5,rt3,rt3,rt3,rt5,rt9,rt3,rt1,rt0,rt173,rt3,rt0,rt69,rt51] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt5,rt0,rt10,rt10,rt10,rt0,rt10,rt10,rt10,rt3,rt10,rt10,rt70,rt70,rt69,rt51],
quote90 11937 133046049218 4021618787 202924386 1261313 0 0 0 0 0 0 [rt9,rt1,rt6,rt0,rt0,rt1,rt1,(147809120,1789180),rt1,rt0,rt2,rt1,rt6,rt0,rt6,rt3,rt3,rt3,rt5,rt0,(109080949,2481002),rt2,rt2,rt1118,rt1119] [rt238,rt238,rt238,rt238,rt238,rt238,rt238,rt238,rt0,rt0,rt1,rt239,rt239,rt239,rt3,rt239,rt239,rt239,rt5,rt239,rt239,rt1120,rt1120,rt1118,rt1119],
quote90 11937 144506028565 431168274 247818608 1007633 0 0 0 0 0 0 [rt1,rt8,rt0,rt2,rt8,rt1,rt2,rt722,rt1,rt1,rt0,rt3,rt3,rt1,rt3,rt8,rt3,rt0,rt0,rt1,rt1116,rt1,(264590777,942574),rt464,rt465] [rt47,rt47,rt47,rt47,rt47,rt47,rt47,rt47,rt5,rt0,rt0,rt88,rt88,rt88,rt0,rt88,rt88,rt88,rt2,rt88,rt88,rt466,rt466,rt464,rt465],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt1,rt5,rt0,rt3,rt3,rt77,rt0,rt42,rt9,rt3,rt0,rt3,rt1,rt0,rt0,rt5,rt3,rt0,rt1,rt0,rt173,rt3,rt330,rt69,rt51] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt1,rt0,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt1,rt10,rt10,rt70,rt70,rt69,rt51],
quote90 11937 132275739844 4782094550 175538037 1488279 0 0 0 0 0 0 [rt3,rt8,rt1,rt1,(283746487,875223),rt1,rt2,rt723,rt2,rt2,rt0,rt2,rt5,rt2,rt2,rt3,rt0,rt0,rt0,rt2,rt1117,rt1,rt2,rt467,rt468] [rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt2,rt1,rt1,rt89,rt89,rt89,(285027253,870720),rt89,rt89,rt89,rt2,rt89,rt89,rt469,rt469,rt467,rt468],
quote90 11937 135225714690 1618176933 201793583 1270685 0 0 0 0 0 0 [rt1,rt8,rt1,rt2,rt2,rt1,rt2,rt91,rt2,rt1,rt0,rt5,rt0,rt5,rt1,rt2,rt0,rt1,rt0,rt2,rt317,rt1,rt331,rt133,rt95] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt1,rt3,rt0,rt18,rt18,rt18,rt2,rt18,rt18,rt18,rt1,rt18,rt18,rt134,rt134,rt133,rt95],
quote90 10181 135225714690 221058815 201793583 1270685 0 0 0 0 0 0 [rt2,rt2,rt2,rt8,rt2,rt141,rt2,rt91,rt1,rt3,rt0,rt0,rt5,rt2,rt0,rt2,rt0,rt1,rt0,rt2,rt317,rt2,rt331,rt133,rt95] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt2,rt1,rt1,rt18,rt18,rt18,rt2,rt18,rt18,rt18,rt2,rt18,rt18,rt134,rt134,rt133,rt95],
quote90 11937 135225714690 3423342253 201793583 1270685 0 0 0 0 0 0 [rt2,rt0,rt1,rt2,rt2,rt141,rt1,rt91,rt2,rt1,rt2,rt0,rt1,rt2,rt0,rt2,rt3,rt1,rt1,rt1,rt317,rt1,rt331,rt133,rt95] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt2,rt0,rt0,rt18,rt18,rt18,rt3,rt18,rt18,rt18,rt2,rt18,rt18,rt134,rt134,rt133,rt95]]
private theorem success : checkAll pk2_5_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨29661488324226120,48132484035163448,43488479994966960,55717151020102880,38321152036629360,52041838175203616,50248834705267800,57727196158040656⟩,⟨29661487616043868,44734303412867632,39063841952147632,50672805561913120,35460369566313892,47937397257985104,43997859981817472,53011035486430400⟩,⟨16932751562553608,35666930891264872,35745363710671396,43073975749947984,32406075855668784,41008734510240792,39168349601943104,45528352933445344⟩,⟨16932749209877480,33727776643160736,35646160987469556,42315397765136208,29247224005402896,40118281524898440,39168347249266976,44870034446455824⟩,⟨14144761803488356,31591420201044496,33944939075943600,40569272515480624,26732220741439396,38006479337368776,37825456415821128,43338345834354064⟩,⟨14144761470472716,31591419868028856,29984903288436916,38773701719577760,25301827347292960,37277495011589016,34967956032077752,41874441465309136⟩,⟨11644487495180832,28344617741268564,29984900818620920,37138115685222096,24443589040798480,34533127734138684,34584641812750920,40323687065883040⟩,⟨11644487120543900,28344617366631632,27692348778553976,36038928067590976,23376996870693408,34017418193429244,32848288086364436,39303121882512480⟩,⟨6186599192197107,27168324738357496,25399794398933996,34729491417041016,18778657684148220,32583747844493140,30324696737126644,37726568464611712⟩,⟨6186598871934987,24804186328387164,25399794078671876,33678257629949936,18778657363886100,31028244407572432,30324696416864524,36892554428576624⟩,⟨6186598453448287,24804185909900464,25399793660185176,33678257211463236,18778656945399400,31028243989085732,30324695998377824,36892554010089928⟩,⟨5529643644571145,22499148647760772,25399791035510992,32653301956630812,18776865428785204,29511625825669432,30324693373703640,36079388012537096⟩,⟨5529643201418993,22499148204608620,22088099360535532,29246846238773484,17795589297913492,28992182628598124,27932502674606104,34686699952346012⟩,⟨5529642829700752,15497989211334284,8679225187043386,22010141057415728,12889210487597452,20865437132339916,20512528781394760,26153695070213656⟩,⟨4156958412,6305624346331351,6955935336556490,13261555525929428,8138609780292664,14511283579349058,15094540959890742,21467214758947136⟩]
private theorem credit : claim92 pk2_5_4_0_0 mn introIndices startCap (flat92 58923242333373440) qs92 = true := by decide +kernel
private theorem amount : price pk2_5_4_0_0 lg 58923242333373440 ≤ 117264611724489838 := by decide +kernel
theorem cert : Cert pk2_5_4_0_0 vx1 117264611724489838 := approve _ lg mn tickets _ success 58923242333373440 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_5_4_0_0 117264611724489838 ≤ 121202085195599849 := by decide +kernel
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
![3139029892991,113607414380,37115651411,0],
![102841606316,0,0,0],
![575345098205,0,15147365289,0],
![0,113668099786,0,906287514],
vx0,
vx0,
vx0,
![0,854309047529,0,0],
vx0,
vx0,
vx0,
![0,0,161124211007,0],
vx0,
![26656803555511,0,0,1381799651],
vx0,
![16769411498910,206831852890,0,0],
![22142733992091,150542500497,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx56
  | some i => match i.val with
    | 1 => ![339162325144,51041099859,8669967154,546762984]
    | 3 => ![738601221801,59411246451,13243075859,259539130]
    | 4 => ![914801211501,70584567528,17473386660,193368364]
    | 5 => vx57
    | 7 => vx57
    | 9 => ![1812563249998,132296483814,24508521650,671536524]
    | 10 => ![1706379934427,131726227071,19536080110,714398328]
    | 12 => ![1824266796977,132366370314,20885748050,666892902]
    | 13 => ![1706379934427,131726227071,19536080110,714398328]
    | 15 => ![1904724712127,133046949097,24495808862,695024361]
    | 16 => ![2680876869976,144506813992,29242604147,520105876]
    | 17 => vx57
    | 18 => ![1809221496977,132276538866,20713496718,672862692]
    | 23 => vx56
    | 24 => vx56
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt889,rt1012,rt0,rt3,rt333,rt334,rt335,rt336,rt2,rt0,rt8,rt3,rt0,rt1,rt1,rt2,rt0,rt0,rt0,rt1,rt902,rt2,rt182,rt67,rt60] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,(209153005,1226118),rt1,rt3,rt68,rt68,rt68,rt3,rt68,rt68,rt68,rt1,rt68,rt68,rt100,rt100,rt67,rt60],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt1,rt2,rt3,rt623,rt3,rt337,rt0,rt338,rt8,rt1,rt0,rt0,rt0,rt1,rt0,rt2,rt1,rt1,rt3,rt1,rt1112,rt1,rt753,rt454,rt316] [rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt0,rt0,rt3,rt85,rt85,rt85,rt2,rt85,rt85,rt85,(263743963,945551),rt85,rt85,rt455,rt455,rt454,rt316],
quote90 11937 70583781400 7703906978 264748229 942020 264748229 942020 189008483 1376642 154631687 1711220 [rt8,rt2,rt2,rt0,rt2,(203371493,1258787),rt2,(124282565,2160641),rt1,rt0,rt2,rt1,rt0,rt1,rt0,rt2,rt1,rt3,rt0,rt1,(102609916,2642220),rt1,(254657494,977499),(145302970,1823797),(144503980,1835837)] [rt216,rt216,rt216,rt216,rt216,rt216,rt216,rt216,rt1,rt0,rt3,rt472,rt472,rt472,rt3,rt472,rt472,rt472,rt2,rt472,rt472,(142396929,1867587),(142396929,1867587),(145302970,1823797),(144503980,1835837)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt3,rt3,rt0,rt1,rt3,rt3,rt3,rt42,rt9,rt3,rt0,rt1,rt6,rt5,rt6,rt5,rt5,rt5,rt9,rt1,rt173,rt1,rt330,rt69,rt51] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt0,rt0,rt10,rt10,rt10,rt5,rt10,rt10,rt10,rt1,rt10,rt10,rt70,rt70,rt69,rt51],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt3,rt2,rt0,rt1,(267617493,931932),rt77,rt1,rt42,rt1,rt0,rt0,rt2,rt3,rt1,rt1,rt1,rt0,rt5,rt0,rt2,rt173,rt1,rt330,rt69,rt51] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt2,rt1,rt10,rt10,rt10,rt1,rt10,rt10,rt10,rt2,rt10,rt10,rt70,rt70,rt69,rt51],
quote90 11937 132295694275 4333975687 207699265 1234332 0 0 0 0 0 0 [rt1,rt2,rt0,rt2,rt2,(247560763,1009090),rt2,rt628,rt0,rt8,rt0,rt2,rt1,rt0,rt2,rt0,rt1,rt0,rt1,(291879916,846627),rt1113,rt0,rt1,rt458,rt377] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt1,rt2,(285196546,870125),rt86,rt86,rt86,rt2,rt86,rt86,rt86,(285196546,870125),rt86,rt86,rt459,rt459,rt458,rt377],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt5,rt0,rt3,rt3,rt1,rt77,rt1,rt42,rt0,rt5,rt3,rt5,rt0,rt0,rt3,rt0,rt1,rt5,rt0,rt2,rt173,rt3,rt1,rt69,rt51] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt6,rt9,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt5,rt10,rt10,rt70,rt70,rt69,rt51],
quote90 11937 132365576532 4120822489 176997794 1476181 0 0 0 0 0 0 [rt1,rt1,rt2,rt2,rt1,rt1021,rt1,rt721,rt0,rt0,rt2,rt3,rt2,rt3,rt1,rt1,rt2,rt2,rt0,rt1,rt1114,rt1,rt2,rt460,rt461] [rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt2,rt2,rt2,rt87,rt87,rt87,rt0,rt87,rt87,rt87,rt1,rt87,rt87,rt462,rt462,rt460,rt461],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt0,rt1,rt1,rt1,rt3,rt0,rt0,rt42,rt6,rt1,rt0,rt6,rt0,rt6,rt0,rt6,rt5,rt0,rt0,rt1,rt173,rt1,rt3,rt69,rt60] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt0,rt3,rt10,rt10,rt10,rt1,rt10,rt10,rt10,rt5,rt10,rt10,rt70,rt70,rt69,rt60],
quote90 11937 133045943427 4021622864 207591530 1234941 0 0 0 0 0 0 [rt3,rt3,rt3,rt5,rt3,rt1,rt0,(151208645,1750334),rt1,rt0,rt0,rt0,rt3,rt0,rt6,rt3,rt3,rt6,rt5,rt0,(109080775,2481006),rt1,rt1,(146313465,1808571),(145195295,1825420)] [rt473,rt473,rt473,rt473,rt473,rt473,rt473,rt473,rt1,rt3,rt3,rt474,rt474,rt474,rt0,rt474,rt474,rt474,rt5,rt474,rt474,rt100,(143905531,1844855),(146313465,1808571),(145195295,1825420)],
quote90 11937 144506028565 431168274 202924386 1261313 0 0 0 0 0 0 [rt1,rt2,rt0,rt2,rt2,(295379778,834321),rt1,rt722,rt1,rt0,rt0,rt3,rt0,rt1,rt1,rt1,rt0,rt1,rt3,rt2,rt1116,rt1,(264590777,942574),rt464,rt465] [rt47,rt47,rt47,rt47,rt47,rt47,rt47,rt47,rt0,rt0,rt3,rt88,rt88,rt88,rt0,rt88,rt88,rt88,rt2,rt88,rt88,rt466,rt466,rt464,rt465],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt0,rt1,rt0,rt5,rt1,rt77,rt1,rt42,rt6,rt1,rt3,rt5,rt0,rt0,rt0,rt9,rt1,rt0,rt0,rt2,rt173,rt1,rt330,rt69,rt51] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt1,rt0,rt10,rt10,rt10,rt1,rt10,rt10,rt10,rt0,rt10,rt10,rt70,rt70,rt69,rt51],
quote90 11937 132275739844 4782094550 175538037 1488279 0 0 0 0 0 0 [rt1,rt2,rt0,rt2,(283746487,875223),(209227178,1225698),rt2,rt723,rt1,rt8,rt3,rt1,rt0,rt1,rt8,rt0,rt0,rt1,rt3,rt1,rt1117,rt2,rt1,rt467,rt468] [rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt2,rt2,rt2,rt89,rt89,rt89,rt1,rt89,rt89,rt89,rt1,rt89,rt89,rt469,rt469,rt467,rt468],
quote90 11937 135225714690 1618176933 201793583 1270685 0 0 0 0 0 0 [rt1,rt2,rt2,rt2,(326186959,726005),rt141,rt2,rt91,rt2,rt3,rt0,rt3,rt3,rt3,rt1,rt2,rt3,rt1,rt0,rt2,rt317,rt2,rt331,rt133,rt95] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt3,rt1,rt5,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt2,rt18,rt18,rt134,rt134,rt133,rt95],
quote90 10181 135225714690 221058815 201793583 1270685 0 0 0 0 0 0 [rt8,rt8,rt2,rt2,rt1,rt141,rt1,rt91,rt2,rt1,rt5,rt0,rt0,rt0,rt5,rt2,rt0,rt1,rt0,(305736556,797908),rt317,rt1,rt331,rt133,rt95] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt1,rt1,rt1,rt18,rt18,rt18,(298735901,822522),rt18,rt18,rt18,rt2,rt18,rt18,rt134,rt134,rt133,rt95],
quote90 11937 135225714690 2702708722 201793583 1270685 0 0 0 0 0 0 [rt0,rt8,rt5,rt1,rt2,rt0,rt1,rt91,rt1,rt1,rt2,rt1,rt1,rt0,rt1,rt2,rt2,rt0,rt0,rt2,rt317,rt2,rt331,rt133,rt95] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt0,rt0,rt0,rt18,rt18,rt18,rt1,rt18,rt18,rt18,(298735901,822522),rt18,rt18,rt134,rt134,rt133,rt95]]
private theorem success : checkAll pk2_5_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨27965113200027612,46436108910964936,41792104870768456,54020775895904384,36624776912430848,50345463051005104,48552459581069296,56030821033842144⟩,⟨27965112491856780,43037928288680536,37367466827960552,48976430437726040,33763994442126804,46241022133798008,42301484857630384,51314660362243304⟩,⟨15236376319989226,33970555648700504,34048988468107024,41377600507383616,30640461921383888,39320353558892688,37471974359378728,43831977690880968⟩,⟨15236372508272234,32031399941555500,33949784285864312,40619021063530976,27550847303797660,38421904823293200,37471970547661736,43173657744850584⟩,⟨12448383689684428,29895042087240576,32248560962139672,38872894401676696,25035842627635468,36310101223564848,36129078302017192,41641967720550128⟩,⟨12448382893527644,29895041291083792,28288524711491840,37077323142632688,23605448770347884,35581116434643944,33271577455132680,40178062888364064⟩,⟨9948107449123612,26648237695211336,28288520772563696,35441735639164884,22747208994741260,32836747688081460,32888261766693700,38627307019825816⟩,⟨9948107074492660,26648237320580384,25995968732502736,34342548021539740,21680616824642168,32321038147377996,31151908040313200,37606741836461240⟩,⟨4490217478272999,25471943024433384,23703412685009884,33033109703116916,17082275970224112,30887366130569024,28628315023202540,36030186750687600⟩,⟨4490213667202623,23107801123654796,23703408873939508,31981872425217580,17082272159153736,29331859202840064,28628311212132164,35196169223844264⟩,⟨4490213248675075,23107800705127248,23703408455411960,31981872006690032,17082271740626188,29331858784312516,28628310793604616,35196168805316716⟩,⟨3833256932382521,20802761935572144,23703404323322364,30956915244442200,17080478716596578,27815239113480804,28628306661515020,34383001300348480⟩,⟨3833256489236901,20802761492426524,20391712648353440,27550459526591436,16099202585731398,27295795916416024,26236115962424016,32990313240163924⟩,⟨2952410000480047,13528287210834874,7923038060203778,20313754345117836,11192823775299544,19169050420042004,18816142069096852,24457308357915752⟩,⟨3596696572,6097775343872707,6199748209717622,12297519956893756,7406258076769328,13571083433628920,13606002689790378,19770828046649968⟩]
private theorem credit : claim92 pk2_5_5_0_0 mn introIndices startCap (flat92 57226867206042784) qs92 = true := by decide +kernel
private theorem amount : price pk2_5_5_0_0 lg 57226867206042784 ≤ 115568236597133593 := by decide +kernel
theorem cert : Cert pk2_5_5_0_0 vx1 115568236597133593 := approve _ lg mn tickets _ success 57226867206042784 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_5_5_0_0 115568236597133593 ≤ 119356710019493660 := by decide +kernel
end pk2_5_5_0_0_v
namespace pk2_8_8_8_0_v
private def lg : Ledger := ⟨vx1,![1382448424409,149318783889,3837587259,586396785],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![837718457296,10057103055,30156444930,0],
vx0,
![0,90997697105,0,0],
![0,0,0,765005155],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,54658245620,20190340885,0],
![45402342725845,897488703259,150346047817,1584693823],
vx0,
![0,199971378404,0,0],
![19195327376648,185785787639,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![4030791111211,168025949338,29283778083,465743143]
  | some i => match i.val with
    | 1 => ![339162335075,51041087759,8669967047,546762869]
    | 3 => ![807376620075,56765299641,12071549810,298137281]
    | 4 => ![1486498354443,51596681600,19235937874,385046874]
    | 5 => vx19
    | 7 => vx19
    | 9 => ![3230147853211,175760661472,26897674433,589101442]
    | 10 => vx19
    | 12 => ![3207196058211,182168415430,29681582600,593938294]
    | 13 => vx19
    | 15 => ![3507291940432,177735398879,27755618510,540947653]
    | 16 => ![4615963548740,191080534243,33535063228,417165543]
    | 17 => vx19
    | 18 => ![3348116986211,170497070252,24324140586,568537250]
    | 23 => ![4030791111211,181252785413,29283778083,465743143]
    | 24 => ![4021734797668,181101371757,29217984123,466734420]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,(201734693,1271173),rt0,rt3,rt0,(126338870,2121135),rt3,(77207073,3559234),rt2,rt2,(219917484,1165292),rt2,rt0,rt2,rt8,rt5,rt0,rt3,rt1,(100385834,2706733),(48790017,5709005),rt2,rt903,rt318,rt142] [rt378,rt378,rt378,rt378,rt378,rt378,rt378,rt378,rt475,rt475,rt475,rt240,rt240,rt240,rt475,rt240,rt240,rt240,rt475,rt240,rt240,rt319,rt319,rt318,rt142],
quote90 11937 56764515659 8132172223 236696988 1070477 182902212 1427248 154763391 1709715 106827818 2534757 [rt5,(256598927,970673),rt5,(241047473,1045894),rt1,(160698289,1641898),rt0,(98204496,2770006),rt1,rt1,(237451415,1066214),rt1,rt1,rt3,rt0,rt2,rt1,rt0,rt1,(108389557,2497497),(57715865,4804513),rt2,(236207068,1073245),(138403599,1927759),(137729558,1937916)] [rt476,rt476,rt476,rt476,rt476,rt476,rt476,rt476,rt904,rt904,rt904,rt636,rt636,rt636,rt904,rt636,rt636,rt636,rt904,rt636,(94646225,2873512),(138403670,1927758),(138403670,1927758),(138403599,1927759),(137729558,1937916)],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt1,rt8,rt2,rt2,(316075642,761556),rt1,(288419017,858795),(142429115,1867102),rt1,rt0,rt1,rt0,rt2,rt3,rt0,rt1,rt0,rt8,rt3,(125246942,2142114),(70662368,3899219),rt2,rt1,rt1121,rt1122] [rt477,rt477,rt477,rt477,rt477,rt477,rt477,rt477,rt478,rt478,rt478,rt637,rt637,rt637,rt478,rt637,rt637,rt637,rt478,rt637,(115876741,2322135),rt1123,rt1123,rt1121,rt1122],
quote90 11937 165166312335 3297673611 183548171 1421895 0 0 0 0 0 0 [rt6,rt3,rt1,rt5,rt0,rt0,rt1,rt379,rt9,rt5,rt0,rt1,rt5,rt1,rt3,rt3,rt9,rt5,rt9,rt418,rt905,rt1,rt1124,rt380,rt381] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt135,rt135,rt135,rt24,rt24,rt24,rt135,rt24,rt24,rt24,rt135,rt24,rt906,rt382,rt382,rt380,rt381],
quote90 11937 165166312335 3653975928 183548171 1421895 0 0 0 0 0 0 [rt0,rt1,rt3,rt2,rt2,(218774610,1171750),rt1,rt379,rt5,rt3,rt2,rt8,rt1,rt2,rt0,rt1,rt2,rt1,rt0,rt418,rt905,rt2,rt1124,rt380,rt381] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt135,rt135,rt135,rt24,rt24,rt24,rt135,rt24,rt24,rt24,rt135,rt24,rt906,rt382,rt382,rt380,rt381],
quote90 11937 175759869970 2748972219 227946321 1119924 0 0 0 0 0 0 [rt3,rt1,rt0,rt2,rt1,rt2,rt2,(166034974,1580917),rt0,rt8,(294093360,838844),rt2,rt1,rt2,rt1,rt0,rt1,rt0,rt2,(134244940,1990423),(77548159,3543044),rt1,rt1,(145425029,1821958),(139848342,1905989)] [rt479,rt479,rt479,rt479,rt479,rt479,rt479,rt479,rt907,rt907,rt907,rt638,rt638,rt638,rt907,rt638,rt638,rt638,rt907,rt638,(127168508,2105196),(145425100,1821957),(145425100,1821957),(145425029,1821958),(139848342,1905989)],
quote90 11937 165166312335 3802813274 183548171 1421895 0 0 0 0 0 0 [rt5,rt0,rt3,rt5,rt0,rt1,rt1,rt379,rt5,rt9,rt0,rt6,rt0,rt1,rt0,rt0,rt3,rt1,rt5,rt418,rt905,rt1,rt1124,rt380,rt381] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt135,rt135,rt135,rt24,rt24,rt24,rt135,rt24,rt24,rt24,rt135,rt24,rt906,rt382,rt382,rt380,rt381],
quote90 11937 182167633840 2228154046 251538765 988464 0 0 0 0 0 0 [rt1,rt2,rt2,rt2,rt3,rt2,rt0,(183219594,1424618),rt3,rt1,rt0,rt0,rt2,rt3,rt0,rt0,rt0,rt2,rt1,(140795312,1891720),(77110612,3563812),rt1,rt2,(147203884,1796096),(139801597,1906694)] [rt480,rt480,rt480,rt480,rt480,rt480,rt480,rt480,rt908,rt908,rt908,rt639,rt639,rt639,rt908,rt639,rt639,rt639,rt908,rt639,(126450991,2118981),(147203955,1796095),(147203955,1796095),(147203884,1796096),(139801597,1906694)],
quote90 11937 165166312335 3943184222 183548171 1421895 0 0 0 0 0 0 [rt0,rt3,rt0,rt0,rt1,rt5,rt0,rt379,rt6,rt0,rt1,rt5,rt1,rt6,rt3,rt6,rt0,rt0,rt0,rt418,rt905,rt5,rt0,rt380,rt381] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt135,rt135,rt6,rt24,rt24,rt24,rt135,rt24,rt24,rt24,rt135,rt24,rt906,rt382,rt382,rt380,rt381],
quote90 11937 177734612932 2299481948 235217034 1078840 0 0 0 0 0 0 [rt6,rt5,rt6,rt0,rt5,rt0,rt3,rt5,rt3,rt3,rt2,rt0,rt6,rt1,rt11,rt0,rt6,rt3,rt6,(136263632,1960005),(82831522,3308424),rt1,(249125804,1000247),(145973236,1813698),(140412790,1897484)] [rt481,rt481,rt481,rt481,rt481,rt481,rt481,rt481,rt909,rt909,rt909,rt640,rt640,rt640,rt909,rt640,rt640,rt640,rt909,rt640,(135832511,1966501),(145973307,1813697),(143759541,1847054),(145973236,1813698),(140412790,1897484)],
quote90 0 191079731218 0 250671290 991514 0 0 0 0 0 0 [rt8,rt1,rt0,rt2,rt2,rt2,rt1,(207006508,1238247),rt0,rt0,rt3,rt1,rt2,rt0,rt0,rt0,rt3,rt0,rt0,(149862324,1765718),(103966790,2603016),rt1,rt2,(149666172,1767960),(142670777,1863460)] [rt482,rt482,rt482,rt482,rt482,rt482,rt482,rt482,rt910,rt910,rt910,rt641,rt641,rt641,rt910,rt641,rt641,rt641,rt910,rt641,(170491496,1530103),(149666243,1767959),(149666243,1767959),(149666172,1767960),(142670777,1863460)],
quote90 11937 165166312335 3730628123 183548171 1421895 0 0 0 0 0 0 [rt3,rt3,rt0,rt1,rt0,rt1,rt0,rt379,rt3,rt3,rt3,rt0,rt0,rt1,rt0,rt6,rt3,rt1,rt3,rt418,rt905,rt0,rt1124,rt380,rt381] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt135,rt135,rt135,rt24,rt24,rt24,rt135,rt24,rt24,rt24,rt135,rt24,rt906,rt382,rt382,rt380,rt381],
quote90 11937 170496264022 3513179525 206136713 1243161 0 0 0 0 0 0 [rt1,rt2,rt5,rt1,rt2,(245698327,1019614),rt0,(150148964,1762443),rt8,rt1,rt1,rt5,rt1,rt2,rt8,rt2,rt0,rt0,rt0,(128189566,2085580),(79797072,3436299),rt2,rt1,(143780598,1846737),(140088605,1902369)] [rt483,rt483,rt483,rt483,rt483,rt483,rt483,rt483,rt911,rt911,rt911,rt642,rt642,rt642,rt911,rt642,rt642,rt642,rt911,rt642,(130856422,2041482),(143780669,1846736),(143780669,1846736),(143780598,1846737),(140088605,1902369)],
quote90 0 181251999933 0 248167535 1005662 0 0 0 0 0 0 [rt8,rt2,rt1,rt2,rt2,(295795671,832859),rt2,rt1125,rt0,rt0,rt3,rt1,rt3,rt1,rt1,rt3,rt0,rt0,rt0,(139859300,1905824),(92811299,2937105),rt2,rt1,rt1126,rt1127] [rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt383,rt383,rt383,rt643,rt643,rt643,rt383,rt643,rt643,rt643,rt383,rt643,(152197996,1739029),rt1128,rt1128,rt1126,rt1127],
quote90 0 181100560833 0 202924386 1261313 0 0 0 0 0 0 [rt1,rt1,rt2,rt2,rt2,rt1,rt2,(180357871,1448335),rt0,rt3,rt1,rt1,rt5,rt3,rt3,rt3,rt0,rt0,rt5,(139704491,1908157),(92638653,2943088),rt8,rt2,(146907655,1799618),(141460535,1881696)] [rt241,rt241,rt241,rt241,rt241,rt241,rt241,rt241,rt912,rt912,rt912,rt644,rt644,rt644,rt912,rt644,rt644,rt644,rt912,rt644,(151914881,1742264),(146907726,1799617),(146907726,1799617),(146907655,1799618),(141460535,1881696)],
quote90 11937 168025147989 3301506898 248167535 1005662 0 0 0 0 0 0 [rt1,rt1,rt2,rt2,rt1,rt2,rt2,rt1125,rt3,rt3,rt2,rt1,rt1,rt1,rt0,rt0,rt0,rt2,rt0,(139859300,1905824),(92811299,2937105),rt8,rt2,rt1126,rt1127] [rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt383,rt383,rt383,rt645,rt645,rt645,rt383,rt645,rt645,rt645,rt383,rt645,(152197996,1739029),rt1128,rt1128,rt1126,rt1127]]
private theorem success : checkAll pk2_8_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨52655764440719880,71126760151657216,66482756111460720,78711427136596640,61315428153123112,75036114291697376,73243110821761568,80721472274534416⟩,⟨52655764144567032,67728579941390792,62058118480670800,73667082090436288,58454646094837064,70931673786508264,66992136510340640,76005312014953568⟩,⟨38658307692707064,49556260084745328,58739640297622856,66068252336899432,46262225362525552,60994850944799944,62162626188894560,68522629520396800⟩,⟨28712793639563816,48428207264013488,57884051100515784,65309657552681528,46262206210443288,59469875811394544,62162607036812296,67864294234001152⟩,⟨24952066107748324,45732596123964840,55232098243973344,62688294517441360,42742024195197480,56578649427690104,60157402075307608,65921656384371744⟩,⟨24952064977130076,44800874114535376,49176090686110096,59297153708127808,40720436918278192,55346142239830360,55822253245649456,63512610663066104⟩,⟨21591450109460496,41107017326609320,49176070576221352,57413617385621432,39507465120608824,51738353374758416,55310989861949992,61722363229880208⟩,⟨21591448737429648,41107015954578472,45727991645845400,55375291006214064,38014462497648944,50852407332048488,52701584876300984,60049438157647040⟩,⟨14668870362523260,37705606155100008,42279891263615472,53093261590129880,32070636649659128,48475202719522144,49090036176428144,57563047129476576⟩,⟨14668869710590260,35109916963158360,42279890611682472,51874853014082584,32070635997726128,46626800256900360,49090035524495144,56608341018045152⟩,⟨14668869583237100,35109916835805200,42279890484329312,51874852886729424,32070635870372968,46626800129547200,49090035397141984,56608340890691992⟩,⟨12658997174836944,32579099909504344,42279869884536888,50686884560925560,31816640159860332,44824587764333208,49090014797349560,55677482467888616⟩,⟨12658993735310744,32579096469978144,37343054326727368,42785075993210296,30397552054776840,43917511150375240,45554222158376560,53409422782835968⟩,⟨12658993486308992,17284246545527412,27469429841158968,34103561787834128,23302128477988652,32798659991937336,34682704257224536,40922748240471008⟩,⟨2665665136,7569233415710712,12107872520782190,19677103270827764,14368759944173296,22020453811608180,26476629799290348,34128323666725232⟩]
private theorem credit : claim92 pk2_8_8_8_0 mn introIndices startCap (flat92 81917515185395424) qs92 = true := by decide +kernel
private theorem amount : price pk2_8_8_8_0 lg 81917515185395424 ≤ 133185865022678352 := by decide +kernel
theorem cert : Cert pk2_8_8_8_0 vx1 133185865022678352 := approve _ lg mn tickets _ success 81917515185395424 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_8_8_8_0 133185865022678352 ≤ 137410360762231567 := by decide +kernel
end pk2_8_8_8_0_v
namespace p_1_1_1_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![836164218609,34199834857,5873841432,90210435],
vx0,
![5689969825942,197585332080,43151801881,0],
vx0,
vx0,
![0,0,0,342506813],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,850930004039,808057732,1901814920],
![23662900652188,0,159649222520,0],
![0,3464880925,5870058136,0],
![16769411498910,203836599054,0,0],
![22142733992091,148942264127,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2454321341260,130998301595,18031607102,562668683]
  | some i => match i.val with
    | 1 => ![339162336180,51041092931,8669967171,546762873]
    | 3 => ![803402571802,56914981751,12139245382,289906737]
    | 4 => ![1486498368800,51596681600,19235937748,385046874]
    | 5 => ![2094334906201,131217741005,15954821628,562668683]
    | 7 => ![2094334906201,131217741005,15954821715,562668683]
    | 9 => ![2232892453261,132618907563,22492025930,548147048]
    | 10 => ![2094334906201,131217741005,15954821628,562668683]
    | 12 => ![2293299129149,133325548443,17454598477,541815058]
    | 13 => ![2094334906201,131217741005,16578821825,562668683]
    | 15 => ![2454535936499,135211560798,20667996725,524916188]
    | 16 => ![3350924657260,145094005689,24618835825,443055733]
    | 17 => ![2094334906201,131217741005,15954821715,562668683]
    | 18 => ![2346389428261,133583462490,17620796569,537564587]
    | 23 => ![2454321341260,134463023616,18031607221,531374243]
    | 24 => ![2454321341260,134463023616,18031607221,531374243]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,rt646,rt1129,rt754,rt647,rt648,(190480601,1364442),(94064465,2893674),rt8,rt1,rt1,rt2,rt1,rt2,rt2,rt1,rt1,rt0,rt0,(137388786,1943051),(148710727,1778877),(345730614,686560),rt182,rt67,rt60] [rt16,rt16,rt16,rt16,rt16,rt16,rt1130,rt1130,rt1,(321973333,740820),rt1,rt289,rt289,rt289,rt2,rt289,rt289,rt289,rt2,rt289,(119515396,2252229),rt100,rt100,rt67,rt60],
quote90 11937 56914198522 8129257193 238024358 1062977 183927906 1418748 155631287 1699798 107426896 2520464 [rt0,(206998152,1238294),rt3,(194452805,1331522),rt0,(129635177,2059885),(233846580,1086584),(115479764,2329762),rt1,rt0,rt2,rt0,rt1,rt1,rt0,rt2,rt0,rt1,rt5,(145551793,1820048),(157560814,1677749),rt2,(248840546,1001859),rt1131,rt1132] [rt320,rt320,rt320,rt320,rt320,rt320,rt1133,rt1133,rt2,rt1,rt2,rt290,rt290,rt290,rt2,rt290,rt290,rt290,rt2,rt290,(126628007,2115581),rt1134,rt1134,rt1131,rt1132],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt2,rt2,rt0,rt1,rt0,rt755,rt5,(159286507,1658030),rt0,rt3,rt2,rt1,rt2,rt0,rt0,rt3,rt1,rt2,rt1,(162249893,1624168),(170583078,1529344),rt2,rt901,(147004905,1798369),(145668333,1818292)] [rt756,rt756,rt756,rt756,rt756,rt756,(104736277,2584657),(104736277,2584657),rt1,rt2,rt2,rt484,rt484,rt484,rt2,rt484,rt484,rt484,rt1,rt484,rt484,(144937806,1829300),(144937806,1829300),(147004905,1798369),(145668333,1818292)],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt6,rt0,rt9,rt5,rt11,rt291,rt1,rt649,rt11,rt0,rt0,rt3,rt5,rt3,rt6,rt6,rt11,rt5,rt5,rt485,rt3,rt0,rt1,rt71,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,rt43,rt43,rt1,rt5,rt1,rt19,rt19,rt19,rt0,rt19,rt19,rt19,rt1,rt19,rt19,rt61,rt61,rt71,rt38],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt0,rt5,rt0,rt1,rt0,rt291,rt3,rt649,rt0,rt1,rt1,rt2,rt1,rt8,rt0,rt0,rt2,rt0,rt1,rt485,rt419,rt8,rt420,rt71,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,rt43,rt43,rt2,rt8,rt2,rt19,rt19,rt19,rt1135,rt19,rt19,rt19,rt1135,rt19,rt19,rt61,rt61,rt71,rt38],
quote90 11937 132618113034 4322218076 190610318 1363367 0 0 0 0 0 0 [rt3,rt1,rt0,rt2,rt0,rt3,rt0,(175097895,1491927),rt0,rt2,rt2,rt2,rt0,rt1,rt2,rt0,rt1,rt3,rt8,(168276822,1555300),(166978541,1570135),rt2,(259372866,960920),(146442018,1806634),(145283242,1824095)] [rt757,rt757,rt757,rt757,rt757,rt757,(98658112,2756848),(98658112,2756848),rt2,rt2,(281568291,882882),rt486,rt486,rt486,(281568291,882882),rt486,rt486,rt486,(281568291,882882),rt486,rt486,(144097453,1841963),(144097453,1841963),(146442018,1806634),(145283242,1824095)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt3,rt1,rt0,rt1,rt1,rt291,rt5,rt5,rt1,rt3,rt3,rt6,rt0,rt1,rt3,rt0,rt2,rt0,rt1,rt485,rt419,rt0,rt2,rt71,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,rt43,rt43,rt2,rt2,rt1,rt19,rt19,rt19,rt2,rt19,rt19,rt19,rt1,rt19,rt19,rt61,rt61,rt71,rt38],
quote90 11937 133324717193 4084371479 147920254 1787910 0 0 0 0 0 0 [rt1,rt1,rt1,rt0,rt1,(176309012,1481890),rt0,(144002663,1843391),rt0,rt5,rt5,rt0,rt2,rt5,rt0,rt3,rt3,rt8,rt3,(156424051,1690739),(168130111,1556976),rt2,(253879488,980234),rt1136,rt1137] [rt321,rt321,rt321,rt321,rt321,rt321,rt1138,rt1138,rt2,rt1,rt758,rt242,rt242,rt242,rt758,rt242,rt242,rt242,rt758,rt242,rt242,rt1139,rt1139,rt1136,rt1137],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt3,rt0,rt5,rt6,rt5,rt384,rt6,(138596634,1924851),rt5,rt0,rt5,rt3,rt0,rt5,rt0,rt3,rt1,rt1,rt3,(154363401,1714285),rt419,rt3,rt1,rt71,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,rt43,rt43,rt3,rt0,rt1,rt19,rt19,rt19,rt0,rt19,rt19,rt19,rt1,rt19,rt19,rt61,rt61,rt71,rt38],
quote90 11937 135210775164 3938198019 170456489 1530393 0 0 0 0 0 0 [rt6,rt5,rt5,rt6,rt3,rt3,rt0,rt3,rt1,rt3,rt1,rt3,rt6,rt0,rt5,rt0,rt6,rt5,rt3,(163984989,1604341),rt0,rt1,rt2,rt1140,rt487] [rt136,rt136,rt136,rt136,rt136,rt136,rt488,rt488,rt0,rt3,rt0,rt243,rt243,rt243,rt1,rt243,rt243,rt243,rt1,rt243,rt243,(145082535,1827119),(145082535,1827119),rt1140,rt487],
quote90 11937 145093166008 396148264 202924386 1261313 0 0 0 0 0 0 [rt1,rt2,rt0,rt0,rt1,rt1141,rt0,(188226350,1383124),rt0,rt0,rt1,rt1,rt2,rt3,rt0,rt1,rt0,rt1,rt0,(173281081,1506984),(188292255,1382578),(369828916,641169),(261692179,952765),rt1142,rt489] [rt96,rt96,rt96,rt96,rt96,rt96,rt385,rt385,rt8,rt0,rt2,rt292,rt292,rt292,rt2,rt292,rt292,rt292,(317508632,756518),rt292,(151326160,1748991),rt1143,rt1143,rt1142,rt489],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt1,rt0,rt0,rt3,rt5,rt3,rt1,rt649,rt9,rt0,rt0,rt0,rt0,rt1,rt0,rt6,rt3,rt1,rt5,rt485,rt419,rt5,rt420,rt71,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,rt43,rt43,rt0,rt1,rt2,rt19,rt19,rt19,rt1,rt19,rt19,rt19,rt2,rt19,rt19,rt61,rt61,rt71,rt38],
quote90 11937 133582625554 4738706162 149328712 1771816 0 0 0 0 0 0 [rt1,rt2,rt3,rt0,rt5,(177987781,1467977),rt1,(145028577,1827932),rt2,rt8,rt1,rt3,rt0,rt2,rt2,rt2,rt1,rt0,rt0,(156815106,1686270),(169142202,1545411),rt2,(254060729,979597),(146779897,1801543),(145514397,1820612)] [rt759,rt759,rt759,rt759,rt759,rt759,(102306594,2651018),(102306594,2651018),rt2,rt1,(285216773,870054),rt650,rt650,rt650,(285216773,870054),rt650,rt650,rt650,(285216773,870054),rt650,(135935703,1964946),(144601884,1834362),(144601884,1834362),(146779897,1801543),(145514397,1820612)],
quote90 11937 134462225379 1660258105 152810159 1732034 0 0 0 0 0 0 [rt2,rt1,rt0,rt3,rt1,rt490,rt1,rt322,rt3,rt1,rt1,rt0,rt5,rt0,rt0,rt0,rt1,rt8,rt1,rt760,rt761,rt8,rt762,rt244,rt137] [rt22,rt22,rt22,rt22,rt22,rt22,rt138,rt138,rt1,rt8,rt2,rt105,rt105,rt105,rt1,rt105,rt105,rt105,rt651,rt105,rt763,rt272,rt272,rt244,rt137],
quote90 11158 134462225379 265519207 152810159 1732034 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,rt1144,rt490,rt2,rt322,rt0,rt0,rt2,rt0,rt0,rt0,rt3,rt1,rt0,rt3,rt3,rt760,rt761,rt8,rt762,rt244,rt137] [rt22,rt22,rt22,rt22,rt22,rt22,rt138,rt138,rt2,rt1,rt651,rt105,rt105,rt105,rt651,rt105,rt105,rt105,rt651,rt105,rt763,rt272,rt272,rt244,rt137],
quote90 11937 130997344454 1778653247 152810159 1732034 0 0 0 0 0 0 [rt1,rt1,rt5,rt0,rt1,rt490,rt1,rt322,rt0,rt0,rt2,rt0,rt2,rt3,rt5,rt1,rt0,rt2,rt2,rt760,rt761,(359422552,660770),rt762,rt244,rt137] [rt22,rt22,rt22,rt22,rt22,rt22,rt138,rt138,rt2,rt2,rt2,rt19,rt19,rt19,rt2,rt19,rt19,rt19,rt2,rt19,rt763,rt61,rt272,rt244,rt137]]
private theorem success : checkAll p_1_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26938736238021348,45409731948958680,40765727908762192,52994398933898120,35598399950424588,49319086088998840,47526082619063032,55004444071835888⟩,⟨26938735484836268,42011551281660024,36341089820940040,47950053430705528,32737617435106292,45214645126777496,41275107850609872,50288283355222800⟩,⟨13250110857203802,30382430189554740,33022611629197208,40351223668473808,27680136670185024,37312944183440592,36445597520468912,42805600851971152⟩,⟨13250106535899466,28609080533849164,33022607307892872,39592643715033824,25813771450592416,36315859786202784,36445593199164576,42147280396353424⟩,⟨10315945651580850,26503481302856216,31225102641421400,37656781129045352,23062609260049264,34130525896452624,35044982137536508,40511924256808728⟩,⟨9830582594055962,26016859821814900,27043266952352696,35426116872706932,21614120467986352,33263811992443348,32011544598371900,38802739904894872⟩,⟨7662866834716697,23004610759250536,27043262306613368,33866075134166256,20707689831944680,30473415067234648,31629364749092632,37256377732242456⟩,⟨7662866644989865,23004610569523704,24620712682899452,32508391897574960,19620621059115520,29851014518509140,29793868318737068,36083497600071760⟩,⟨2001723278836030,20731906982097848,22198157722439616,30953402043757340,14729194594439894,28154228525318348,27112293532755416,34298713427477804⟩,⟨2001723100325894,18621463569417364,22198157543929480,29966895462845204,14729194415929758,26641548467272612,27112293354245280,33488975796041200⟩,⟨2001722882967326,18621463352058796,22198157326570912,29966895245486636,14729194198571190,26641548249914044,27112293136886712,33488975578682632⟩,⟨919380274199472,16563776643021458,22198152770849660,29005046947423440,14614106206332770,25166680811645580,27112288581165460,32699477006358076⟩,⟨919374337179316,16563770706001302,18651684751054472,26776924501266112,13599676126191630,24529422713986600,24556839841133532,31109745105240192⟩,⟨919374099542616,7281127319288523,11558760347867710,18133626618947028,8527555172950002,16096192345172980,16727888609659128,22300212536251424⟩,⟨9216421714,5189040426075382,5614780605685295,10803811815338962,6498706756608742,11738514971670154,12113478145872322,17353286360933736⟩]
private theorem credit : claim92 p_1_1_1_0_0 mn introIndices startCap (flat92 56200488302835096) qs92 = true := by decide +kernel
private theorem amount : price p_1_1_1_0_0 lg 56200488302835096 ≤ 127439813708704381 := by decide +kernel
theorem cert : Cert p_1_1_1_0_0 vx1 127439813708704381 := approve _ lg mn tickets _ success 56200488302835096 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_1_1_1_0_0 127439813708704381 ≤ 131037388064522082 := by decide +kernel
end p_1_1_1_0_0_v
namespace p_8_8_8_0_0_v
private def lg : Ledger := ⟨vx1,![945677330624,109439184760,769608959,386030275],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx58,
vx0,
![438325332472,101577135100,29994160140,0],
vx0,
vx0,
![0,0,0,702604733],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,945672223961,10663300127,47470646],
![29027424592401,0,157237195951,1616016411],
![35570245510092,0,0,0],
![0,355902935802,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2548210814615,128838154280,18721401542,458201395]
  | some i => match i.val with
    | 1 => ![339162332019,51041107484,8669967048,546762981]
    | 3 => ![805804793802,56824507411,12098327938,292190407]
    | 4 => ![1486498352979,51596681600,19235937754,385046874]
    | 5 => vx30
    | 7 => vx30
    | 9 => ![2231840931518,133067312960,22529753922,527080882]
    | 10 => vx30
    | 12 => ![2277692824815,134477526112,18775008847,515406040]
    | 13 => ![2094334839955,131217734240,16578821642,562667710]
    | 15 => ![2419740003600,138893120241,20959803622,484443474]
    | 16 => ![3350924524775,147315152898,24618836427,369337372]
    | 17 => vx30
    | 18 => ![2339107487426,133063880874,18068064596,501626882]
    | 23 => ![2454321294987,133006373309,18039293162,477073918]
    | 24 => ![2454321294987,133006373309,18039293162,477073918]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,(152251172,1738421),rt0,(143023825,1858140),(129309216,2064796),(95349190,2852828),rt3,(94479773,2879280),rt1,rt2,(233504559,1088516),rt1,rt0,rt1,rt1,rt2,rt1,rt1,rt3,(106587934,2540480),(48790017,5709005),rt2,rt903,rt318,rt142] [rt764,rt764,rt764,rt764,rt764,rt764,(67724338,4076054),(67724338,4076054),(105635182,2563211),(105635182,2563211),rt475,rt240,rt240,rt240,rt475,rt240,rt240,rt240,rt475,rt240,rt240,rt319,rt319,rt318,rt142],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt0,(207547311,1235191),rt1,(194968682,1327247),rt0,(129979095,2054702),(234176107,1084722),(115642493,2326635),rt0,rt3,rt2,rt1,rt0,rt0,rt0,rt1,rt0,rt1,rt0,(114654665,2348023),(57685897,4807159),rt1,rt1,(138420710,1927501),(137726357,1937964)] [rt765,rt765,rt765,rt765,rt765,rt765,(82894075,3305871),(82894075,3305871),(124895634,2148863),(124895634,2148863),(97273095,2797022),rt491,rt491,rt491,(97273095,2797022),rt491,rt491,rt491,(97273095,2797022),rt491,rt491,(138420781,1927500),(138420781,1927500),(138420710,1927501),(137726357,1937964)],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt8,rt2,rt0,rt0,rt1,(202076168,1268343),rt0,(159701815,1653284),rt3,rt0,(287968326,860380),rt3,rt2,rt0,rt5,rt0,rt0,rt0,rt0,(131449042,2032553),(70662368,3899219),rt1,rt1,rt1121,rt1122] [rt766,rt766,rt766,rt766,rt766,rt766,(105064288,2576832),(105064288,2576832),(152990969,1729968),(152990969,1729968),rt478,rt652,rt652,rt652,rt478,rt652,rt652,rt652,rt478,rt652,(115876741,2322135),rt1123,rt1123,rt1121,rt1122],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt6,rt0,rt3,rt3,rt9,rt291,rt3,rt323,rt5,rt0,rt0,rt0,rt5,rt5,rt9,rt6,rt6,rt6,rt3,rt418,rt913,rt2,rt1,rt492,rt386] [rt4,rt4,rt4,rt4,rt4,rt4,rt43,rt43,rt387,rt387,rt273,rt24,rt24,rt24,rt273,rt24,rt24,rt24,rt273,rt24,rt24,rt493,rt493,rt492,rt386],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt0,rt1,rt0,rt0,rt1,rt291,rt0,rt323,rt1,rt0,rt2,rt8,rt0,rt2,rt0,rt0,rt0,rt5,rt0,rt418,rt913,rt2,rt1,rt492,rt386] [rt4,rt4,rt4,rt4,rt4,rt4,rt43,rt43,rt387,rt387,rt273,rt24,rt24,rt24,rt273,rt24,rt24,rt24,rt273,rt24,rt24,rt493,rt493,rt492,rt386],
quote90 11937 133066504050 4305866649 190930042 1360717 0 0 0 0 0 0 [rt0,rt1,rt1,rt0,rt1,rt0,rt0,(175283337,1490390),rt0,rt2,rt2,rt8,rt1,rt2,rt2,rt1,rt2,rt0,rt2,(137388352,1943057),(66843266,4130930),rt2,(246772602,1013544),(144594395,1834474),(138704684,1923222)] [rt767,rt767,rt767,rt767,rt767,rt767,(98624310,2757828),(98624310,2757828),(144722237,1832548),(144722237,1832548),(112714747,2394306),rt494,rt494,rt494,(112714747,2394306),rt494,rt494,rt494,(112714747,2394306),rt494,rt494,(144594466,1834473),(144594466,1834473),(144594395,1834474),(138704684,1923222)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt3,rt0,rt0,rt3,rt0,rt291,rt1,rt323,rt0,rt5,rt5,rt3,rt3,rt0,rt3,rt0,rt0,rt0,rt3,rt418,rt913,rt1,(239602556,1054059),rt492,rt386] [rt4,rt4,rt4,rt4,rt4,rt4,rt43,rt43,rt387,rt387,rt273,rt24,rt24,rt24,rt273,rt24,rt24,rt24,rt273,rt24,rt24,rt493,rt493,rt492,rt386],
quote90 11937 134476731276 4040590543 159110168 1660045 0 0 0 0 0 0 [rt1,rt2,rt0,rt3,rt3,(189646486,1371355),rt1,(152105898,1740081),rt0,rt0,rt3,rt3,rt2,rt5,rt3,rt0,rt1,rt2,rt1,(128553657,2078585),(67717369,4076489),rt2,(242678005,1036681),(142195197,1870626),(138798069,1921815)] [rt768,rt768,rt768,rt768,rt768,rt768,(100098270,2715074),(100098270,2715074),(146614757,1804031),(146614757,1804031),(114188708,2359140),rt495,rt495,rt495,(114188708,2359140),rt495,rt495,rt495,(114188708,2359140),rt495,rt495,(142195267,1870625),(142195267,1870625),(142195197,1870626),(138798069,1921815)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt1,rt0,rt9,rt11,rt9,rt384,rt5,(138549191,1925565),rt9,rt0,rt0,rt9,rt0,rt5,rt3,rt5,rt3,rt1,rt3,(123386159,2177863),rt913,rt1,rt0,(140791882,1891772),rt386] [rt4,rt4,rt4,rt4,rt4,rt4,rt43,rt43,rt387,rt387,rt273,rt24,rt24,rt24,rt273,rt24,rt24,rt24,rt273,rt24,rt24,(140791953,1891771),(140791953,1891771),(140791882,1891772),rt386],
quote90 11937 138892312518 3796324785 177625378 1470980 0 0 0 0 0 0 [rt5,rt5,rt9,rt6,rt0,rt1,rt3,(165592285,1585975),rt1,rt0,rt0,rt1,rt3,rt1,rt11,rt0,rt3,rt9,rt9,(133694351,1998720),(70425299,3912168),rt2,(245060551,1023218),(143591232,1849590),(139087371,1917456)] [rt769,rt769,rt769,rt769,rt769,rt769,(104664529,2586369),(104664529,2586369),(152477692,1735833),(152477692,1735833),(118754967,2266838),rt496,rt496,rt496,(118754967,2266838),rt496,rt496,rt496,(118754967,2266838),rt496,rt496,(143591302,1849589),(143591302,1849589),(143591232,1849590),(139087371,1917456)],
quote90 11625 147314363613 263854241 208634130 1229050 0 0 0 0 0 0 [rt2,rt1,rt0,rt1,rt2,rt0,rt0,(188178907,1383517),rt3,rt1,rt1,rt0,rt8,rt0,rt1,rt0,rt2,rt0,rt0,(142303840,1868989),(88177025,3097715),rt1,rt1,(145929272,1814360),(140983877,1888879)] [rt96,rt96,rt96,rt96,rt96,rt96,rt385,rt385,rt0,(190911922,1360867),(148688891,1779127),rt653,rt653,rt653,(148688891,1779127),rt653,rt653,rt653,(148688891,1779127),rt653,(144598413,1834414),(145929343,1814359),(145929343,1814359),(145929272,1814360),(140983877,1888879)],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt1,rt3,rt3,rt5,rt9,rt291,rt0,rt323,rt6,rt0,rt5,rt1,rt1,rt0,rt0,rt6,rt3,rt1,rt0,rt418,rt913,rt1,rt1,rt492,rt386] [rt4,rt4,rt4,rt4,rt4,rt4,rt43,rt43,rt387,rt387,rt273,rt24,rt24,rt24,rt273,rt24,rt24,rt24,rt273,rt24,rt24,rt493,rt493,rt492,rt386],
quote90 11937 133063094473 4755954508 153119121 1728504 0 0 0 0 0 0 [rt1,rt1,rt3,rt0,rt3,(182505641,1430535),rt2,(147742049,1789946),rt2,rt2,rt2,rt0,rt3,rt2,rt8,rt2,rt0,rt0,rt0,(126890260,2110542),(68888152,4003569),rt2,rt0,(141743475,1877433),(138923150,1919931)] [rt770,rt770,rt770,rt770,rt770,rt770,(102072508,2657808),(102072508,2657808),(149149616,1773862),(149149616,1773862),(116162945,2316636),rt654,rt654,rt654,(116162945,2316636),rt654,rt654,rt654,(116162945,2316636),rt654,(112967266,2388281),(141743546,1877432),(141743546,1877432),(141743475,1877433),(138923150,1919931)],
quote90 11937 133005561046 1740544942 152875292 1731290 0 0 0 0 0 0 [rt2,rt2,rt0,rt0,rt1,rt771,rt1,rt322,rt0,rt0,rt5,rt0,rt3,rt0,rt3,rt3,rt1,rt3,rt1,(126822562,2111843),(71084543,3876159),rt1,rt0,rt1145,rt1146] [rt22,rt22,rt22,rt22,rt22,rt22,rt138,rt138,rt1147,rt1147,rt772,rt293,rt293,rt293,rt772,rt293,rt293,rt293,rt772,rt293,(116569051,2308834),rt1148,rt1148,rt1145,rt1146],
quote90 11937 133005561046 359128455 152875292 1731290 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt1,rt771,rt2,rt322,rt0,rt1,(277832997,896015),rt0,rt0,rt2,rt1,rt3,rt5,rt0,rt1,(126822562,2111843),(71084543,3876159),rt8,rt1,rt1145,rt1146] [rt22,rt22,rt22,rt22,rt22,rt22,rt138,rt138,rt1147,rt1147,rt772,rt293,rt293,rt293,rt772,rt293,rt293,rt293,rt772,rt293,(116569051,2308834),rt1148,rt1148,rt1145,rt1146],
quote90 11937 128837357178 4669186324 158655872 1665236 0 0 0 0 0 0 [rt2,rt2,rt0,rt1,rt0,rt914,rt1,(151774991,1743863),rt1,rt0,rt1,rt1,rt1,rt3,rt0,rt3,rt1,rt1,rt0,(128427523,2081008),(72874415,3778391),rt1,(242619546,1037011),(142160943,1871142),(139349022,1913513)] [rt78,rt78,rt78,rt78,rt78,rt78,rt773,rt773,(157780267,1675242),(157780267,1675242),(122884798,2187495),rt24,rt24,rt24,(122884798,2187495),rt24,rt24,rt24,(122884798,2187495),rt24,(119504199,2252444),(142161014,1871141),(142161014,1871141),(142160943,1871142),(139349022,1913513)]]
private theorem success : checkAll p_8_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33180845452900672,51651841163838008,47007837123641512,59236508148777432,41840509165303912,55561195303878176,53768191833942352,61246553286715208⟩,⟨33180843972313224,48253659769136976,42583198308416992,54192161918182480,38979725922583240,51456753614254456,47517216338086832,56530391842699760⟩,⟨19492219366075148,36624538698426088,39264720138068552,46593332177345152,33922245179056372,43555052692311944,42687706029340256,49047709360842496⟩,⟨19492217677435716,34851191675385416,39264718449429120,45834754856570072,32055882592128664,42557970927739040,42687704340700824,48389391537889680⟩,⟨16558059601820742,32745595253096108,37467216591661296,43898895079285240,29304723210289156,40372639846692528,41287096087776392,46754038207048624⟩,⟨16072697845610526,32258975073369640,33285382203907340,41668232124261568,27856235719540984,39505927243998000,38253659849926536,45044855156449512⟩,⟨13904984951970400,29246728876504248,33285380423867076,40108193251419952,26949807949198380,36715533184488360,37871482866346336,43498495849496160⟩,⟨13904984786966640,29246728711500488,30862830824876228,38750510039551728,25862739201092284,36093132660485928,36035986460713928,42325615742048528⟩,⟨8243844934921028,26974028638182820,28440279378524588,37195523699842320,20971316250524868,34396350181403332,33354415188840456,40540835083562784⟩,⟨8243844734973368,24863585204064820,28440279178576928,36209017097492656,20971316050577208,32883670101920072,33354414988892796,39731097430688672⟩,⟨8243844547976420,24863585017067872,28440278991579980,36209016910495712,20971315863580260,32883669914923124,33354414801895848,39731097243691720⟩,⟨7161504696534166,22805901065356140,28440277193184332,35247171369758112,20856230628667448,31408805233980264,33354413003500200,38941601428692776⟩,⟨7161503339835678,22805899708657652,24893813753710820,33016457240253260,19841805128847976,30771551716642952,30798968843789924,37351874107896552⟩,⟨7161503165680754,16114521904712212,13058913863888682,24374835704698040,14769684239088134,22338321411311108,22970017675797268,28541973610234712⟩,⟨1946691896,5743972134585920,8663397485543648,14407367673437670,9134920767986360,14931610421597632,17798316306838112,23595005960449384⟩]
private theorem credit : claim92 p_8_8_8_0_0 mn introIndices startCap (flat92 62442601160012912) qs92 = true := by decide +kernel
private theorem amount : price p_8_8_8_0_0 lg 62442601160012912 ≤ 112379276052059221 := by decide +kernel
theorem cert : Cert p_8_8_8_0_0 vx1 112379276052059221 := approve _ lg mn tickets _ success 62442601160012912 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_8_8_8_0_0 112379276052059221 ≤ 116594699680125438 := by decide +kernel
end p_8_8_8_0_0_v
namespace p_7_1_1_0_0_v
private def lg : Ledger := ⟨vx1,![643487892871,80859221157,694637776,393372705],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![324814427259,31120599831,3131697744,194125389],
vx0,
![2660699901538,31360509722,24961431196,0],
![1191596439350,827417755,0,0],
![0,178963647477,11869307219,0],
![0,0,8768040,757782535],
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,1402304282],
vx0,
![0,0,175381783052,0],
![0,855959921369,0,0],
![26303909617180,0,0,0],
![0,1818014526,0,0],
![16769411498910,206684955512,0,0],
![22142733992091,132223848892,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1758905164673,113495368654,16762258280,564615380]
  | some i => match i.val with
    | 1 => ![339162340582,51041107850,8669967153,546763034]
    | 3 => ![767455446802,64229052569,12751569916,270204070]
    | 4 => ![603370988662,54961502398,11187855120,351848656]
    | 5 => ![1614577593901,113686544529,15386827374,562668520]
    | 7 => ![1614577598205,113674027558,15573434266,562668520]
    | 9 => ![1696524139673,114462761650,16838084320,554079800]
    | 10 => ![1614577593901,113686544529,15386827374,562668520]
    | 12 => ![1731974728973,114804003898,16526379536,550364490]
    | 13 => ![1614577596639,113674027558,16578821642,562668520]
    | 15 => ![1997669964672,115543327846,20089520354,542314130]
    | 16 => ![2843791606672,128693956586,27101147403,440476450]
    | 17 => ![1614577596639,113674027558,15954821667,562668520]
    | 18 => ![1799442964673,113635316842,17239917388,563089505]
    | 23 => ![2098167364673,118328621686,19995402650,511984430]
    | 24 => ![1727323489673,114759125266,16461286744,550851205]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187292045,1390867),rt3,rt0,(141887898,1875257),(128282213,2083800),(94591906,2875394),(156203735,1693256),(77137618,3562530),rt3,rt5,rt1,rt0,rt1,rt0,rt0,rt0,rt3,rt0,rt1,(240974344,1046307),(98363599,2765391),rt8,rt182,rt67,rt60] [rt16,rt16,rt16,rt16,rt16,rt16,(55293268,5018850),(55293268,5018850),rt0,rt0,rt1,rt132,rt132,rt132,rt1,rt132,rt132,rt132,rt417,rt132,rt132,rt100,rt100,rt67,rt60],
quote90 11937 64228256772 7986818078 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt0,(216874259,1182488),rt0,(203730361,1256759),rt0,(135820214,1966686),(207223767,1237019),(102332696,2650261),rt5,rt0,rt5,rt0,rt3,rt0,rt1,rt2,rt1,rt1,rt0,rt2,(106528405,2541901),(361452037,656948),(249508294,998085),(144864323,1830407),(144203887,1840359)] [rt774,rt774,rt774,rt774,rt774,rt774,(73353457,3752225),(73353457,3752225),rt0,rt0,(236321326,1072600),rt497,rt497,rt497,(236321326,1072600),rt497,rt497,rt497,rt1,rt497,rt497,(141742060,1877454),(141742060,1877454),(144864323,1830407),(144203887,1840359)],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [(237649808,1065093),(191653059,1354725),rt5,rt3,rt3,(120025119,2242436),rt0,(92680137,2941651),rt0,rt0,rt1,rt0,rt0,rt0,rt1,rt1,rt3,rt3,rt0,(243856971,1030019),(103400363,2619292),rt2,(247803043,1007721),(144375846,1837768),rt1149] [rt23,rt23,rt23,rt23,rt23,rt23,(66434366,4156397),(66434366,4156397),rt1,rt0,(229382114,1111811),rt498,rt498,rt498,(229382114,1111811),rt498,rt498,rt498,rt0,rt498,rt498,(141012795,1888443),(141012795,1888443),(144375846,1837768),rt1149],
quote90 11937 113685742759 5125785772 130396771 2048409 0 0 0 0 0 0 [rt6,rt0,rt3,rt9,rt3,(155422436,1702184),rt3,rt11,rt0,rt1,rt1,rt0,rt6,rt0,rt9,rt6,rt9,rt3,rt5,rt0,rt915,rt2,rt1,rt388,rt174] [rt4,rt4,rt4,rt4,rt4,rt4,rt1150,rt1150,rt3,rt0,rt3,rt72,rt72,rt72,rt3,rt72,rt72,rt72,rt0,rt72,rt72,rt389,rt389,rt388,rt174],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt3,rt0,rt0,rt3,rt0,(115463726,2330070),rt3,rt0,rt1,rt1,rt0,rt1,rt0,rt0,rt0,rt1,rt0,(227572678,1122035),rt915,rt8,(251828061,987447),rt388,rt174] [rt4,rt4,rt4,rt4,rt4,rt4,rt775,rt775,rt3,rt1,(244933111,1023938),rt72,rt72,rt72,rt1,rt72,rt72,rt72,(244933111,1023938),rt72,rt72,rt389,rt389,rt388,rt174],
quote90 11937 114461849454 4984320608 142695559 1863087 0 0 0 0 0 0 [rt1,rt1,rt3,rt3,rt3,(170081597,1534677),rt0,(123270207,2180091),rt2,rt2,rt3,rt2,rt3,rt2,rt1,rt0,rt2,rt0,rt2,(228152627,1118758),(111972601,2412012),rt8,(253207178,982598),(145714494,1817597),(144785518,1831595)] [rt776,rt776,rt776,rt776,rt776,rt776,(85483314,3200204),(85483314,3200204),rt2,rt1,(248398663,1004355),rt499,rt499,rt499,rt1,rt499,rt499,rt499,(248398663,1004355),rt499,rt499,(143011308,1858329),(143011308,1858329),(145714494,1817597),(144785518,1831595)],
quote90 11937 113685742759 5477802941 130396771 2048409 0 0 0 0 0 0 [rt9,rt3,rt1,rt0,rt1,rt5,rt0,(114311831,2356202),rt0,rt11,rt1,rt9,rt3,rt2,rt5,rt0,rt0,rt0,rt0,rt1,rt915,rt3,rt2,rt388,rt174] [rt4,rt4,rt4,rt4,rt4,rt4,rt1150,rt1150,rt3,rt0,rt1,rt72,rt72,rt72,rt1,rt72,rt72,rt72,rt0,rt72,rt72,rt389,rt389,rt388,rt174],
quote90 11937 114803062846 4788265106 140053993 1902891 0 0 0 0 0 0 [rt3,rt0,rt0,rt0,rt0,(166933065,1570654),rt3,(121346104,2217057),rt1,rt0,rt1,rt5,rt8,rt3,rt0,rt0,rt0,rt2,rt1,(228403517,1117340),(112648417,2395888),rt2,(252867260,983793),(145820030,1816006),(144857719,1830507)] [rt777,rt777,rt777,rt777,rt777,rt777,(86982537,3139113),(86982537,3139113),rt2,rt2,(249897886,995884),rt500,rt500,rt500,(249897886,995884),rt500,rt500,rt500,rt1,rt500,rt500,(143168866,1855955),(143168866,1855955),(145820030,1816006),(144857719,1830507)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt1,rt6,rt6,rt5,rt0,rt384,rt6,rt6,rt3,rt5,rt3,rt9,rt0,rt6,rt0,rt6,rt5,rt0,rt1,(227572678,1122035),rt915,rt0,rt0,rt388,rt174] [rt4,rt4,rt4,rt4,rt4,rt4,rt775,rt775,rt5,rt6,rt6,rt72,rt72,rt72,rt6,rt72,rt72,rt72,rt3,rt72,rt72,rt389,rt389,rt388,rt174],
quote90 11937 115542372047 4696147677 170250102 1532751 0 0 0 0 0 0 [rt11,rt6,rt9,rt6,rt1,rt1,rt5,rt5,rt0,rt1,rt3,rt1,rt9,rt3,rt9,rt3,rt5,rt5,rt9,rt0,(117713522,2286846),rt2,rt2,(146611001,1804088),(145398850,1822353)] [rt778,rt778,rt778,rt778,rt778,rt778,(98218903,2769588),(98218903,2769588),rt1,rt0,rt3,rt501,rt501,rt501,rt1,rt501,rt501,rt501,rt5,rt501,rt501,(143510249,1850811),(144349733,1838161),(146611001,1804088),(145398850,1822353)],
quote90 11937 128693171916 1374331420 229670667 1110180 0 0 0 0 0 0 [rt8,rt2,rt3,rt3,rt0,rt3,rt1,(186622447,1396416),rt1,rt3,rt2,rt1,rt0,rt0,rt3,rt8,rt2,rt0,rt0,(238616750,1059629),(133843643,1996470),(383023821,616316),(264399177,943247),(149129895,1774088),(147122112,1797030)] [rt779,rt779,rt779,rt779,rt779,rt779,(133773544,1997526),(133773544,1997526),rt3,rt3,rt2,rt502,rt502,rt502,rt1,rt502,rt502,rt502,(296780209,829398),rt502,rt502,(148110274,1785739),(148110274,1785739),(149129895,1774088),(147122112,1797030)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt1,rt5,rt3,rt5,rt5,rt291,rt1,(117817969,2284840),rt6,rt1,rt11,rt0,rt1,rt1,rt1,rt11,rt1,rt1,rt3,rt1,rt915,rt0,(252243969,985984),rt388,rt174] [rt4,rt4,rt4,rt4,rt4,rt4,rt775,rt775,rt6,rt1,rt3,rt72,rt72,rt72,rt1,rt72,rt72,rt72,rt3,rt72,rt72,rt389,rt389,rt388,rt174],
quote90 11937 113634431700 5400982870 146100923 1811774 0 0 0 0 0 0 [rt1,rt1,rt0,rt2,rt3,rt0,rt0,(125750658,2132436),rt1,rt2,rt5,rt2,rt0,rt2,rt2,rt1,rt0,rt0,rt1,rt1,(113934604,2365202),rt2,(253645382,981057),(146020882,1812980),(144995129,1828436)] [rt780,rt780,rt780,rt780,rt780,rt780,(89835797,3040227),(89835797,3040227),rt0,rt2,rt2,rt503,rt503,rt503,rt2,rt503,rt503,rt503,rt0,rt503,rt503,(142629240,1864086),(143468725,1851436),(146020882,1812980),(144995129,1828436)],
quote90 11937 118327678438 2549544484 169452494 1541865 0 0 0 0 0 0 [rt8,rt3,rt2,rt0,rt1,rt5,rt3,(142759827,1862118),rt3,rt0,rt1,rt0,rt0,rt3,rt1,rt8,rt1,rt0,rt0,(230995125,1102696),(119629366,2250039),rt8,(256650273,970492),(146910181,1799580),(145603529,1819269)] [rt781,rt781,rt781,rt781,rt781,rt781,(102332197,2650276),(102332197,2650276),rt3,rt1,rt2,rt504,rt504,rt504,rt2,rt504,rt504,rt504,rt2,rt504,rt504,(144796389,1831431),(144796389,1831431),(146910181,1799580),(145603529,1819269)],
quote90 11937 114758294094 1547959508 139502359 1911203 0 0 0 0 0 0 [rt1,(265504571,939361),rt2,(249413381,998622),(225497034,1133764),(166275561,1578168),rt0,(120944296,2224776),rt2,rt1,rt3,rt0,rt1,rt0,rt5,rt1,rt0,rt3,rt3,(228370599,1117526),(112559747,2398004),(366215195,647976),(252796275,984042),(145806183,1816215),(144848246,1830649)] [rt782,rt782,rt782,rt782,rt782,rt782,(86694516,3150775),(86694516,3150775),rt6,rt3,rt1,rt505,rt505,rt505,(249701181,996995),rt505,rt505,rt505,rt0,rt505,rt505,(143148194,1856266),(143148194,1856266),(145806183,1816215),(144848246,1830649)],
quote90 11937 113494373924 2752726924 142052965 1872770 0 0 0 0 0 0 [rt5,rt3,rt0,rt0,rt1,rt3,rt0,(122802146,2189083),rt3,rt1,rt1,rt1,rt0,rt3,rt1,rt0,rt0,rt1,rt3,(227441254,1122778),(113161809,2383640),rt8,rt2,(145900201,1814798),rt1151] [rt324,rt324,rt324,rt324,rt324,rt324,(88026248,3102941),(88026248,3102941),rt0,rt0,rt1,rt506,rt506,rt506,rt2,rt506,rt506,rt506,rt2,rt506,rt506,(142564567,1865061),(143288557,1854151),(145900201,1814798),rt1151]]
private theorem success : checkAll p_7_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20216619196133692,38687614907071024,34043610866874536,46272281892010464,28876282908536932,42596969047111184,40803965577175376,48282327029948224⟩,⟨20216618859611460,35289434656435216,29618973195715232,41227936805480720,26015500809881484,38492528501552688,34552991225385064,43566166729998000⟩,⟨18220443593004296,25810761554234476,26300494823527584,33629106862804184,23985292016067092,31645335103891384,29723480714799284,36083484046301528⟩,⟨11091294830014736,25025093754558444,26300491514575376,32870527921716324,21393415149817988,30852450141988940,29723477405847076,35425164603035932⟩,⟨8478296089984421,23223904161338444,24917824695673352,31236422222126852,19407738571273448,28996523980414352,28521354110779796,33934175199097700⟩,⟨7019815485390174,23223902698012168,21629917511209304,29633917146642896,18165755007800692,28340542992193092,26122639536331460,32570197316422040⟩,⟨6189792001208478,20208340294942412,21629913939188036,28144380010179952,17055153853436558,25967126235917400,25777041962377716,31122163307278884⟩,⟨6189791732318766,20208340026052700,19699898428050880,27152374776885548,16149706763527840,25487227138613104,24271230075552072,30200666018837036⟩,⟨916198371492793,18208392959126796,17196903206958134,23417611611881768,12128116582521386,24141014647558668,22013335944143164,28765814098061428⟩,⟨916196352444857,16259974648514464,17196901187910198,22716684702138212,12128114563473450,22687800081577552,22013333925095240,28004969470121292⟩,⟨916195627228657,16259973923298264,17196900462693998,22716683976922012,12128113838257250,22687799356361356,22013333199879040,28004968744905096⟩,⟨332711688261077,14360255389552688,17196887813223706,22033269559023488,12058513928980362,21380397071316272,22013320550408748,27263134551764908⟩,⟨332701083496437,14360244784788048,14386181187631960,20754423259347048,11189925380458740,20860375971606184,19912101855324012,25873168112043140⟩,⟨332700865274873,8617083558428975,8764788927756187,14335114739125566,6847035443452254,13587491664968314,13359854199396278,18226040303183044⟩,⟨11322317638,4709706591150415,4444172960436058,9153868229268834,5109879410800731,9866777198747234,9554041048919150,14310938836865654⟩]
private theorem credit : claim92 p_7_1_1_0_0 mn introIndices startCap (flat92 49478375538090352) qs92 = true := by decide +kernel
private theorem amount : price p_7_1_1_0_0 lg 49478375538090352 ≤ 109917397460339320 := by decide +kernel
theorem cert : Cert p_7_1_1_0_0 vx1 109917397460339320 := approve _ lg mn tickets _ success 49478375538090352 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_7_1_1_0_0 109917397460339320 ≤ 113514971816157021 := by decide +kernel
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
![1548770304503,40220659880,18344700621,0],
vx0,
![0,112781341766,0,0],
![0,0,0,1041737277],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,52142120735,195042527086,0],
![30840898382601,898891487310,0,1110411934],
![36996496956918,0,0,0],
![0,334923305391,0,1268],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx59
  | some i => match i.val with
    | 1 => ![339162325144,51041113982,8669967154,546762984]
    | 3 => ![738601137007,59411246451,13243075954,259539130]
    | 4 => ![910585878417,70354138665,18259271950,194288297]
    | 5 => vx20
    | 7 => vx20
    | 9 => ![1812563312896,132296555829,24508522093,671536524]
    | 10 => vx20
    | 12 => ![1822173519657,132353871536,21062849073,667723452]
    | 13 => vx20
    | 15 => ![1904719785360,133046682908,24787907592,637260700]
    | 16 => ![2601166651387,145707349760,29780347100,512561797]
    | 17 => vx20
    | 18 => ![1806514076605,132260368786,20879784763,673936870]
    | 23 => vx59
    | 24 => vx59
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,rt1012,rt5,rt1013,rt333,rt334,rt335,rt336,rt1,rt2,(152964215,1730274),rt1,rt3,rt2,rt0,rt5,(195230653,1325075),rt3,rt2,(69823636,3945305),(48391427,5756353),rt8,rt182,rt67,rt60] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt507,rt507,rt507,rt245,rt245,rt245,rt507,rt245,rt245,rt245,rt507,rt245,rt245,rt390,rt390,rt67,rt60],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt0,rt2,rt0,rt1,rt0,rt337,rt0,rt338,rt1,rt0,rt0,rt0,rt0,rt0,rt0,rt2,rt1,rt0,rt0,(80583892,3400149),(56006167,4955437),rt1,rt753,rt1152,rt316] [rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt783,rt783,rt3,rt294,rt294,rt294,rt5,rt294,rt294,rt294,rt783,rt294,(69806100,3946398),rt1153,rt1153,rt1152,rt316],
quote90 11937 70353356679 7708881747 266253175 936729 250671290 991514 188137574 1383860 153919178 1719361 [rt8,rt1,rt8,rt1,rt1,rt1,rt2,rt5,rt2,rt0,(202393622,1265712),rt3,rt0,rt1,rt0,rt1,rt0,rt5,rt0,(92386706,2951820),(59284815,4674349),rt2,rt2,(149716651,1767383),(144495395,1835966)] [rt508,rt508,rt508,rt508,rt508,rt508,rt508,rt508,rt3,(157540237,1677984),rt3,rt509,rt509,rt509,rt3,rt509,rt509,rt509,(157540237,1677984),rt509,rt509,(149716722,1767382),(149716722,1767382),(149716651,1767383),(144495395,1835966)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt11,rt1,rt0,rt0,rt0,rt3,rt1,rt42,rt6,rt1,rt3,rt1,rt3,rt0,rt5,rt5,rt6,rt6,rt3,rt916,rt917,rt0,rt2,rt3,rt51] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt246,rt3,rt246,rt80,rt80,rt80,rt246,rt80,rt80,rt80,rt3,rt80,rt918,rt391,rt391,rt3,rt51],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,rt1,rt77,rt719,rt42,rt0,rt0,rt3,rt8,rt5,rt8,rt1,rt5,rt1,rt3,rt0,rt916,rt917,rt1,rt2,rt510,rt51] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt246,rt246,rt246,rt80,rt80,rt80,rt246,rt80,rt80,rt80,rt246,rt80,rt918,rt391,rt391,rt510,rt51],
quote90 11937 132295694275 4333975687 207699265 1234332 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt1,rt1,rt1,rt628,rt1,rt2,rt0,rt8,rt5,rt2,rt2,rt3,rt1,rt3,rt1,(100831065,2693818),(64079104,4315177),rt2,(259428201,960725),(152009848,1741179),rt377] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt919,rt919,rt919,rt511,rt511,rt511,rt919,rt511,rt511,rt511,rt919,rt511,rt511,(152009919,1741178),(152009919,1741178),(152009848,1741179),rt377],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt6,rt0,rt9,rt0,rt0,rt77,rt5,rt42,rt3,rt5,rt0,rt5,rt0,rt1,rt0,rt1,rt0,rt1,rt0,rt916,rt917,rt0,rt2,rt510,rt51] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt5,rt6,rt80,rt80,rt80,rt3,rt80,rt80,rt80,rt5,rt80,rt918,rt391,rt391,rt510,rt51],
quote90 11937 132353077858 4121297486 178498648 1463743 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt0,(212755987,1205759),rt2,(130017533,2054123),rt1,rt3,(203131661,1260142),rt3,rt2,rt1,rt0,rt1,rt5,rt2,rt1,(92723599,2940144),(64262310,4302271),rt1,rt1,(149808140,1766337),(145027166,1827953)] [rt512,rt512,rt512,rt512,rt512,rt512,rt512,rt512,rt920,rt920,rt920,rt513,rt513,rt513,rt920,rt513,rt513,rt513,rt920,rt513,rt513,(149808211,1766337),(149808211,1766337),(149808140,1766337),(145027166,1827953)],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt1,rt0,rt0,rt5,rt3,rt77,rt719,rt42,rt6,rt0,rt6,rt6,rt0,rt5,rt0,rt3,rt5,rt0,rt3,rt916,rt917,rt0,rt0,rt510,rt51] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt246,rt246,rt3,rt80,rt80,rt80,rt246,rt80,rt80,rt80,rt246,rt80,rt918,rt391,rt391,rt510,rt51],
quote90 11937 133045887317 4021625026 210066943 1220953 0 0 0 0 0 0 [rt6,rt1,rt5,rt0,rt1,rt0,rt1,rt3,rt1,rt0,rt0,rt5,rt9,rt3,rt6,rt1,rt6,rt5,rt5,(101488443,2674750),(65835939,4193668),rt1,rt2,(152188369,1739139),rt1115] [rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt83,(174948838,1493162),rt0,rt0,rt514,rt514,rt514,rt3,rt514,rt514,rt514,rt0,rt514,rt514,(152188440,1739138),(148405464,1782366),(152188369,1739139),rt1115],
quote90 11937 145706555742 359562428 250671290 991514 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,rt1,rt2,rt2,rt942,rt2,rt0,rt3,rt1,rt0,rt1,rt1,rt8,rt3,rt0,rt5,(113235360,2381885),(79112721,3468782),rt1,rt2,(155378426,1702687),(146613710,1804047)] [rt81,rt81,rt81,rt81,rt81,rt81,rt81,rt81,rt3,rt3,rt0,rt655,rt655,rt655,rt0,rt655,rt655,rt655,rt1,rt655,(98606114,2758356),(155378497,1702686),(155378497,1702686),(155378426,1702687),(146613710,1804047)],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt1,rt0,rt0,rt3,rt0,rt77,rt0,rt42,rt3,rt1,rt6,rt3,rt0,rt0,rt0,rt6,rt0,rt0,rt0,rt916,rt917,rt1,rt330,rt510,rt51] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt246,rt246,rt246,rt80,rt80,rt80,rt3,rt80,rt80,rt80,rt246,rt80,rt918,rt391,rt391,rt510,rt51],
quote90 11937 132259574173 4782631248 176947256 1476600 0 0 0 0 0 0 [rt0,rt2,rt0,rt1,rt1,(210906852,1216207),rt2,(128887507,2072171),rt2,rt1,rt5,rt2,rt0,rt2,rt2,rt0,rt1,rt3,rt3,(92292860,2955072),(63963785,4323300),rt2,rt2,(149691166,1767674),(144995273,1828434)] [rt515,rt515,rt515,rt515,rt515,rt515,rt515,rt515,rt921,rt921,rt921,rt516,rt516,rt516,rt921,rt516,rt516,rt516,rt921,rt516,rt516,(149691237,1767673),(149691237,1767673),(149691166,1767674),(144995273,1828434)],
quote90 11937 135225714690 1618176933 201793583 1270685 0 0 0 0 0 0 [rt2,rt2,rt2,rt1,rt1,rt141,rt943,rt91,rt8,rt0,rt3,rt3,rt0,rt0,rt0,rt2,rt1,rt1,rt3,(99191370,2741380),(69174172,3985755),rt1,rt1,rt784,rt95] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt325,rt325,rt325,rt154,rt154,rt154,rt0,rt154,rt154,rt154,rt325,rt154,(86218704,3170193),rt785,rt785,rt784,rt95],
quote90 10181 135225714690 221058815 201793583 1270685 0 0 0 0 0 0 [rt0,rt2,rt2,rt2,rt2,rt1,rt2,rt91,rt2,rt1,rt3,rt0,rt0,rt2,rt0,rt2,rt0,rt1,rt1,(99191370,2741380),(69174172,3985755),rt8,rt0,rt784,rt95] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt325,rt325,rt325,rt154,rt154,rt154,rt325,rt154,rt154,rt154,rt325,rt154,(86218704,3170193),rt785,rt785,rt784,rt95],
quote90 11937 135225714690 1543336383 201793583 1270685 0 0 0 0 0 0 [rt0,rt2,rt3,rt8,rt2,rt141,rt2,rt91,rt1,rt3,(217300745,1180078),rt0,rt1,rt3,rt2,rt2,rt0,rt1,rt0,(99191370,2741380),(69174172,3985755),rt8,rt0,rt784,rt95] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt0,rt325,rt0,rt154,rt154,rt154,rt325,rt154,rt154,rt154,rt325,rt154,(86218704,3170193),rt785,rt785,rt784,rt95]]
private theorem success : checkAll pk2_13_13_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25894983787831512,44365979498768840,39721975458572352,51950646483708280,34554647500234748,48275333638809000,46482330168873192,53960691621646048⟩,⟨25894983532147852,40967799328971600,35297337868251620,46906301478017104,31693865482417876,44170893174089072,40231355897921440,49244531402534384⟩,⟨13166247580260306,31900426908971572,31978859728378096,39307471767654688,28507685553260304,37257458106982320,35401845619649800,41761848951152040⟩,⟨13166244788499530,29961272221782792,31879656566091600,38548893343758264,25480719584024952,36351777103520496,35401842827889024,41103530025077880⟩,⟨10378257077834062,27824915475390216,30178434350289312,36802767789826344,22965716015785108,34239974611714484,34058951690166832,39571841108699776⟩,⟨10378250474808278,27824908872364432,26218392292772476,35007190723913332,21535316351628524,33510984015924580,31201445036413320,38107930469644704⟩,⟨7877976013630197,24578106259717924,26218389337070276,33371604203671464,20677077559247844,30766616252588048,30818130331200284,36557175584332408⟩,⟨7877975851903137,24578106097990864,23925837509913208,32272416798950212,19610485602052644,30250906924788480,29081776817723672,35536610613871712⟩,⟨2420087272137445,23401812818297844,21633282478874332,30962979496981360,15012145764088560,28817235924433484,26558184817066988,33960056544552060⟩,⟨2420084580471625,21037672036923812,21633279787208512,29911743338486580,15012143072422740,27261730116109080,26558182125401168,33126040137113272⟩,⟨2420084470858809,21037671927310996,21633279677595696,29911743228873764,15012142962809924,27261730006496264,26558182015788352,33126040027500456⟩,⟨1763129305611398,18732634308801024,21633276696551236,28886787617671064,15010351089825456,25745111486709684,26558179034743892,32312873673577352⟩,⟨1763129143707554,18732634146897180,18321585302824088,25480332181062060,14029075240202052,25225668570886684,24165988616894664,30920185894634572⟩,⟨1763129009682602,8020659815777816,11698202705152520,18243627237397584,9122696667579300,17098923312321766,16746014961376608,22387181250195508⟩,⟨1632511520,5844132862958222,5276960635675338,11121091866122038,6512557221021964,12423742061152124,11789516224185782,17700701064315938⟩]
private theorem credit : claim92 pk2_13_13_1_0 mn introIndices startCap (flat92 55156740942852000) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_13_1_0 lg 55156740942852000 ≤ 102308068871805149 := by decide +kernel
theorem cert : Cert pk2_13_13_1_0 vx1 102308068871805149 := approve _ lg mn tickets _ success 55156740942852000 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_13_13_1_0 102308068871805149 ≤ 105914715339109848 := by decide +kernel
end pk2_13_13_1_0_v
namespace p_15_13_1_0_0_v
private def lg : Ledger := ⟨vx1,![643487892871,80859221157,694637776,393372705],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1774789834,18259439633,1905934316,321119109],
vx0,
![1553995746974,17397776929,12920447286,0],
![0,136736850771,0,0],
![0,0,5484078563,0],
![0,0,0,998427620],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,50601072729,1677036665,0],
![30976832424217,1215963775020,193365490421,918016153],
vx0,
![17395258297479,0,0,0],
![19465304617824,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1758905114120,113495160880,16762258315,553441764]
  | some i => match i.val with
    | 1 => ![339162328535,51041113981,8669967153,546763037]
    | 3 => ![738601137007,59411246451,13243075953,268281161]
    | 4 => ![603370894801,54961492473,11187855177,363234245]
    | 5 => ![1614577607144,114110972634,15386828014,569159059]
    | 7 => ![1614577607144,113901682626,15573434376,567025964]
    | 9 => ![1689092385240,113552445876,17623160009,543604174]
    | 10 => ![1614577607144,114110972634,15386828014,569159059]
    | 12 => ![1715379427098,113530871908,17930464974,540092314]
    | 13 => ![1614577607144,113673906740,16578821881,562667710]
    | 15 => ![1959147086672,115440401605,20780193614,507529359]
    | 16 => ![2756717175672,130870384971,30104063257,400987289]
    | 17 => ![1614577607144,113673906740,15954821725,562669004]
    | 18 => ![1751030856472,113680238071,18161668479,537450594]
    | 23 => ![2049939447536,116495557409,21619561019,497939039]
    | 24 => ![1687260346766,113553942678,17431569798,545793609]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187292045,1390867),(151041960,1752239),rt0,(141887898,1875257),(128282213,2083800),(94591906,2875394),rt5,(69571177,3961029),rt8,rt3,(152964215,1730274),rt3,rt3,rt1,rt0,rt2,(195230653,1325075),rt3,rt0,(69823636,3945305),(48391427,5756353),rt2,rt182,rt67,rt60] [rt16,rt16,rt16,rt16,rt16,rt16,(49869553,5580769),(49869553,5580769),(135904312,1965419),(135904312,1965419),rt507,rt245,rt245,rt245,rt507,rt245,rt245,rt245,rt507,rt245,rt245,rt390,rt390,rt67,rt60],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt1,rt1,rt0,(211177425,1214678),(190927540,1360738),(140784924,1891877),rt0,(97800244,2781732),rt2,rt0,rt0,rt1,rt1,rt0,rt0,rt1,rt0,rt0,rt0,(80583892,3400149),(56006167,4955437),rt1,rt753,rt1152,rt316] [rt786,rt786,rt786,rt786,rt786,rt786,(70104548,3929689),(70104548,3929689),(157289835,1680846),(157289835,1680846),rt783,rt294,rt294,rt294,rt783,rt294,rt294,rt294,rt783,rt294,(69806100,3946398),rt1153,rt1153,rt1152,rt316],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [(237649808,1065093),(191653059,1354725),rt5,rt3,(162773832,1618181),(120025119,2242436),rt3,(85113696,3215288),rt2,rt0,(165943020,1581967),rt0,rt0,rt3,rt3,rt2,rt5,rt0,rt0,(75748078,3628485),(53428191,5201523),rt8,rt1,(145198174,1825377),rt1149] [rt23,rt23,rt23,rt23,rt23,rt23,(61010651,4537821),(61010651,4537821),rt3,(150049751,1763577),(141977165,1873912),rt656,rt656,rt656,(141977165,1873912),rt656,rt656,rt656,(141977165,1873912),rt656,(66592910,4146522),(145198245,1825375),(145198245,1825375),(145198174,1825377),rt1149],
quote90 11937 114110173577 5110713927 130396771 2048409 0 0 0 0 0 0 [rt3,rt9,rt9,rt5,rt9,(155422436,1702184),rt0,(106745390,2536724),rt54,rt3,(184006599,1418096),rt1,rt6,rt0,rt6,rt6,rt9,rt5,rt6,(83993571,3261001),rt922,rt1,rt2,rt1154,rt174] [rt4,rt4,rt4,rt4,rt4,rt4,rt1155,rt1155,rt3,rt1156,rt3,rt295,rt295,rt295,(157952511,1673273),rt295,rt295,rt295,(157952511,1673273),rt295,rt923,rt1157,rt1157,rt1154,rt174],
quote90 11937 113900867967 5366894594 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt5,rt0,rt0,(157307355,1680645),rt3,(107897285,2509242),rt3,rt0,(184968491,1410124),rt2,rt0,rt2,rt1,rt0,rt1,rt0,rt1,(84432646,3243082),rt922,rt2,(251828061,987447),(147556603,1792065),rt174] [rt4,rt4,(85842809,3185533),rt4,rt4,rt4,(77342251,3552817),(77342251,3552817),rt1156,rt1156,(158778206,1663838),rt657,rt657,rt657,(158778206,1663838),rt657,rt657,rt657,(158778206,1663838),rt657,rt923,(147556674,1792064),(147556674,1792064),(147556603,1792065),rt174],
quote90 11937 113551654746 5017512581 149348740 1771587 0 0 0 0 0 0 [rt0,rt1,rt3,rt0,rt0,(178011652,1467779),rt0,(120549911,2232353),rt0,rt2,rt3,rt8,rt0,rt1,rt2,rt1,(249563250,997775),rt3,rt2,(89255530,3060337),(61858755,4471588),rt1,rt1,(148866332,1777099),(144770382,1831823)] [rt787,rt787,rt787,rt787,rt787,rt787,(85656897,3193120),(85656897,3193120),(173726464,1503293),rt0,(164380085,1599827),rt517,rt517,rt517,(164380085,1599827),rt517,rt517,rt517,(164380085,1599827),rt517,rt517,(148866403,1777098),(148866403,1777098),(148866332,1777099),(144770382,1831823)],
quote90 11937 114110173577 5463993513 130396771 2048409 0 0 0 0 0 0 [rt5,rt0,rt1,rt1,rt0,rt6,rt0,(106745390,2536724),rt0,rt5,(184006599,1418096),rt6,rt0,rt3,rt0,rt1,rt3,rt0,rt0,(83993571,3261001),rt922,rt0,(251624564,988162),rt1154,rt174] [rt4,rt4,rt4,rt4,rt4,rt4,rt1155,rt1155,rt1156,rt3,rt9,rt295,rt295,rt295,rt11,rt295,rt295,rt295,rt11,rt295,rt923,rt1157,rt1157,rt1154,rt174],
quote90 11937 113530086433 4836643073 151953016 1741828 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt0,rt3,rt5,(122446853,2195909),rt3,rt6,(197118130,1309433),rt5,rt2,rt0,rt1,rt3,rt5,rt2,rt1,(89978599,3035278),(62359880,4436286),rt2,rt2,(149062693,1774855),(144823920,1831016)] [rt788,rt788,rt788,rt788,rt788,rt788,(86988560,3138904),(86988560,3138904),(175133843,1491629),(175133843,1491629),(165711749,1584610),rt518,rt518,rt518,(165711749,1584610),rt518,rt518,rt518,(165711749,1584610),rt518,rt518,(149062764,1774855),(149062764,1774855),(149062693,1774855),(144823920,1831016)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt3,rt6,rt3,rt3,rt6,rt384,rt9,(114103380,2361176),rt5,rt3,rt5,rt3,rt0,rt9,rt0,rt5,rt5,rt1,rt3,(86798264,3146541),rt922,rt5,rt3,(148199023,1784724),rt174] [rt4,rt4,rt4,rt4,rt4,rt4,(81790867,3350893),(81790867,3350893),rt54,rt6,(160605274,1642961),rt658,rt658,rt658,(160605274,1642961),rt658,rt658,rt658,(160605274,1642961),rt658,rt923,(148199094,1784724),(148199094,1784724),(148199023,1784724),rt174],
quote90 11937 115439610411 4700107742 176103259 1483595 0 0 0 0 0 0 [rt5,rt9,rt9,rt5,rt3,rt0,rt0,rt6,rt0,rt3,rt1,rt3,rt11,rt3,rt5,rt0,rt11,rt3,rt6,(96683843,2814115),(67006968,4120734),rt2,rt2,(150883606,1754048),(145320392,1823535)] [rt789,rt789,rt789,rt789,rt789,rt789,(99337478,2737142),(99337478,2737142),rt3,rt5,(178060667,1467373),rt519,rt519,rt519,(178060667,1467373),rt519,rt519,rt519,rt0,rt519,rt519,(150883606,1754048),(150883676,1754047),(150883606,1754048),(145320392,1823535)],
quote90 11937 130869587133 1244518403 202924386 1261313 0 0 0 0 0 0 [rt2,rt5,rt1,rt5,rt2,rt3,rt3,(197592525,1305501),rt1,rt1,rt1,rt0,rt3,rt1,rt3,rt2,rt3,rt0,rt3,(118622361,2269386),(82211519,3333726),rt1,rt1,(156841350,1685970),(146944771,1799058)] [rt790,rt790,rt790,rt790,rt790,rt790,(138554551,1925485),(138554551,1925485),(230885935,1103313),rt1,rt1,rt520,rt520,rt520,rt0,rt520,rt520,rt520,(218464412,1173502),rt520,rt520,(156841421,1685970),(156841421,1685970),(156841350,1685970),(146944771,1799058)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt6,rt1,rt5,rt3,rt6,rt3,(110251528,2453074),rt9,rt0,rt9,rt1,rt3,rt0,rt1,rt3,rt5,rt5,rt0,(85330028,3206460),rt922,rt3,(252243969,985984),(147800301,1789281),rt174] [rt4,rt4,rt4,rt4,rt4,rt4,(79029805,3472717),(79029805,3472717),rt3,rt5,(160465760,1644555),rt659,rt659,rt659,(160465760,1644555),rt659,rt659,rt659,(160465760,1644555),rt659,rt923,(147800372,1789280),(147800372,1789280),(147800301,1789281),rt174],
quote90 11937 113679437535 5399488683 153912368 1719439 0 0 0 0 0 0 [rt3,rt3,rt3,rt2,rt0,rt0,rt1,(123874035,2168490),rt2,rt2,rt0,rt2,rt3,rt1,rt2,rt1,rt1,rt3,rt0,(90522607,3016424),(63039525,4388409),rt2,rt2,(149210427,1773167),(144896530,1829922)] [rt791,rt791,rt791,rt791,rt791,rt791,(88794611,3076312),(88794611,3076312),(177042583,1475810),(177042583,1475810),(167517800,1563973),rt660,rt660,rt660,(167517800,1563973),rt660,rt660,rt660,(167517800,1563973),rt660,(78572479,3494424),(149210497,1773167),(149210497,1773167),(149210427,1773167),(144896530,1829922)],
quote90 11937 116494771041 2650568677 183216542 1424643 0 0 0 0 0 0 [rt1,rt0,rt1,rt0,rt1,rt0,rt1,(145219051,1825062),rt2,rt5,rt3,rt5,rt3,rt0,rt0,rt8,rt0,rt2,rt0,(98658825,2756827),(68737798,4012934),rt1,rt2,(151419943,1747920),(145505305,1820749)] [rt792,rt792,rt792,rt792,rt792,rt792,rt9,rt9,(193045827,1343182),(193045827,1343182),(182660079,1429255),rt661,rt661,rt661,rt3,rt661,rt661,rt661,(182660079,1429255),rt661,(85674807,3192389),(151420013,1747919),(151420013,1747919),(151419943,1747920),(145505305,1820749)],
quote90 11937 113553157912 1626475558 147725096 1790140 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt1,rt0,rt1,(119367257,2255075),rt8,rt0,rt0,rt0,rt0,rt2,rt0,rt1,rt0,rt0,rt1,(88804730,3075961),(61823830,4474048),rt1,rt2,(148743910,1778498),(144766651,1831879)] [rt793,rt793,rt793,rt793,rt793,rt793,(85564089,3196908),(85564089,3196908),(173628379,1504106),(173628379,1504106),(164287277,1600887),rt662,rt662,rt662,(164287277,1600887),rt662,rt662,rt662,(164287277,1600887),rt662,(77057236,3566346),(148743981,1778497),(148743981,1778497),(148743910,1778498),(144766651,1831879)],
quote90 11937 113494373924 2752726924 142052965 1872770 0 0 0 0 0 0 [rt0,rt3,rt1,rt1,rt0,(169315678,1543429),rt1,(115235705,2334450),rt1,rt3,(191096449,1359338),rt0,rt0,rt0,rt3,rt1,rt1,rt0,rt3,(87229879,3130541),(63189637,4377835),rt8,rt1,(148316235,1783385),rt1151] [rt324,rt324,rt324,rt324,rt324,rt324,(82602533,3317769),(82602533,3317769),rt0,rt0,(164038489,1603730),rt663,rt663,rt663,(164038489,1603730),rt663,rt663,rt663,(164038489,1603730),rt663,(78759578,3485544),(148316306,1783384),(148316306,1783384),(148316235,1783385),rt1151]]
private theorem success : checkAll p_15_13_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20220511089335532,38691506800272856,34047502760076372,46276173785212296,28880174801738768,42600860940313024,40807857470377216,48286218923150064⟩,⟨20220510833987200,35293326630810952,29622865170090972,41231828779856464,26019392784257224,38496420475928432,34556883199760804,43570058704373728⟩,⟨11051855938329094,26640737001633524,26304386953900352,33632998993176956,23989184146439868,31649227234264148,29727372845172056,36087376176674296⟩,⟨11051852212906518,25027147341588208,26304383228477776,32874419635618728,21382983172477584,30856341855891340,29727369119749480,35429056316938328⟩,⟨8456001455963494,23226620585970736,24917785965345300,31239676021072160,19385443937252516,28998062482339004,28524442232726104,33937861203190196⟩,⟨6992955927329264,23226620423076596,21625428900574800,29637064771157804,18143461674211860,28342216649403020,26120368148218784,32573442600106720⟩,⟨6146846308535264,20205553261860536,21625424863006784,28146106076059764,17038064271062276,25964339202835520,25774599553139696,31124343625827772⟩,⟨6146846120319640,20205553073644912,19690602355482216,27153536786069236,16130462585969400,25484440186205312,24266538279732540,30202192376515712⟩,⟨917737391230202,18352933926379376,16940035767983762,23212699842245276,12129655602258784,24143762470902868,22007819669155248,28766482743710480⟩,⟨917736546977810,16388403895067924,16940034923731370,22505919947371868,12129654758006392,22790059444268044,22007818824902856,28004942398099752⟩,⟨917735594375778,16388402942465892,16940033971129338,22505918994769836,12129653805404360,22790058491666012,22007817872300824,28004941445497724⟩,⟨332693246754601,14472983193513910,16940030179559942,21816805628844952,12058495487473886,21470195072273744,22007814080731428,27262436640103948⟩,⟨332690895633837,14472980842393146,14172138339638288,20592832871835680,11189915192596140,20951880730133736,19892002806702596,25874525300084876⟩,⟨332690684374167,8683659022496512,8636359150776837,14251905635478330,6847025262551548,13646543864362720,13301244190190940,18203051594724232⟩,⟨1180858716,4694191214038674,4444162818977136,9138352852157092,5109869269341809,9851261821635494,9554030907460228,14295423459753914⟩]
private theorem credit : claim92 p_15_13_1_0_0 mn introIndices startCap (flat92 49482268597140944) qs92 = true := by decide +kernel
private theorem amount : price p_15_13_1_0_0 lg 49482268597140944 ≤ 95545671528962494 := by decide +kernel
theorem cert : Cert p_15_13_1_0_0 vx1 95545671528962494 := approve _ lg mn tickets _ success 49482268597140944 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_15_13_1_0_0 95545671528962494 ≤ 99143245884780195 := by decide +kernel
end p_15_13_1_0_0_v
namespace pk1_12_12_12_0_v
private def lg : Ledger := ⟨vx1,![935473581459,110172410125,694643326,397836335],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,3142927804,188560450],
vx0,
![328128210722,119825986623,12144236565,0],
vx0,
vx0,
![0,0,0,1598810387],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,969672425955,18863827768,146191221],
![65554235192017,0,169684785429,561470161],
![0,0,0,1268],
![0,200889986438,0,0],
![0,148570516065,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3622665667862,137372625980,26615283031,314987474]
  | some i => match i.val with
    | 1 => ![339162332107,51041092931,8669967046,546762901]
    | 3 => ![690149252802,59262243525,14068412538,334658683]
    | 4 => ![1395615795131,52578385776,20425981093,354778694]
    | 5 => vx31
    | 7 => vx31
    | 9 => ![2232760537261,129952972748,24101302674,526846812]
    | 10 => vx31
    | 12 => ![2310632681310,130560781590,25299036504,507695080]
    | 13 => ![2200798892261,130226917016,16578822074,534984794]
    | 15 => ![2294344703261,129425395888,23179208412,511166080]
    | 16 => ![3356035649150,134258185726,25921247719,342832726]
    | 17 => vx31
    | 18 => ![2200798892261,130226917016,22742229050,534984794]
    | 23 => ![3208057896261,132577295348,23569212411,359214600]
    | 24 => ![2952291086261,130490247580,21690127519,392898252]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,rt646,rt1129,rt754,rt647,rt648,rt3,(77206974,3559238),rt3,(249007780,1000914),rt705,rt3,(210698870,1217382),rt3,rt1158,rt3,rt3,rt0,(218157244,1175238),rt706,rt707,rt2,rt903,rt318,rt142] [rt16,rt16,rt16,rt16,rt16,rt16,rt378,rt378,(66153380,4173897),(66153380,4173897),rt117,rt44,rt44,rt44,rt117,rt44,rt44,rt44,rt117,rt44,rt44,rt319,rt319,rt318,rt142],
quote90 11937 59261460183 8083544969 230510697 1105433 201797961 1270648 142592774 1864636 116658050 2307124 [rt3,rt1,rt2,rt1,rt0,(149121709,1774181),(223824743,1143213),(110530708,2446413),rt1,rt3,rt3,rt2,rt3,rt2,rt3,rt3,(197698776,1304621),rt0,rt1,(70706353,3896817),(37245516,7519512),rt1,(238384671,1060941),(139679550,1908533),(137490806,1941514)] [rt794,rt794,rt794,rt794,rt794,rt794,(79229947,3463217),(79229947,3463217),(80640201,3397851),(80640201,3397851),(130441368,2047737),rt521,rt521,rt521,(130441368,2047737),rt521,rt521,rt521,(130441368,2047737),rt521,rt521,(139679621,1908532),(139679621,1908532),(139679550,1908533),(137490806,1941514)],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt2,rt2,rt0,rt1,rt0,rt1,rt3,(149774961,1766717),rt0,rt0,rt0,rt2,rt1,rt2,rt0,rt1,(239524888,1054498),rt1,rt0,(85665339,3192776),(50694249,5488781),rt1,(245317680,1021765),(143741894,1847320),(138927601,1919863)] [rt795,rt795,rt795,rt795,rt795,rt795,(107360783,2522042),(107360783,2522042),(109758030,2464848),(109758030,2464848),(161096343,1637349),rt664,rt664,rt664,(161096343,1637349),rt664,rt664,rt664,(161096343,1637349),rt664,(83131723,3296173),(143741965,1847319),(143741965,1847319),(143741894,1847320),(138927601,1919863)],
quote90 11937 130226130031 4538424688 137025441 1948526 0 0 0 0 0 0 [rt3,rt3,rt6,rt9,rt5,rt1159,rt1,rt1160,rt5,rt1,(162145194,1625364),rt3,rt9,rt0,rt9,rt6,rt3,rt3,rt54,rt1161,rt796,rt2,rt1,rt522,rt326] [rt20,rt20,rt20,rt20,rt20,rt20,rt523,rt523,rt327,rt327,rt524,rt106,rt106,rt106,rt524,rt106,rt106,rt106,rt5,rt106,rt797,rt525,rt525,rt522,rt326],
quote90 11937 130226130031 4821422952 137025441 1948526 0 0 0 0 0 0 [rt3,rt2,rt1,rt1,rt0,rt1159,rt5,rt1160,rt1,rt3,(162145194,1625364),rt2,rt2,rt2,rt3,rt3,rt0,rt3,rt1,rt1161,rt796,rt1,(239917883,1052277),rt522,rt326] [rt20,rt20,rt20,rt20,rt20,rt20,rt523,rt523,rt327,rt327,rt524,rt106,rt106,rt106,rt524,rt106,rt106,rt106,rt524,rt106,rt797,rt525,rt525,rt522,rt326],
quote90 11937 129952168748 4419436783 204248251 1253832 0 0 0 0 0 0 [rt1,rt1,rt3,rt3,rt0,rt0,rt1,(168174206,1556472),rt1,rt5,rt1,rt5,rt1,rt1,rt1,rt0,rt2,rt1,rt2,(92678698,2941700),(48819747,5705473),rt2,rt1,(145646481,1818621),(138727339,1922881)] [rt798,rt798,rt798,rt798,rt798,rt798,(120230486,2238490),(120230486,2238490),(105699549,2561675),(105699549,2561675),(170976678,1526082),rt526,rt526,rt526,(170976678,1526082),rt526,rt526,rt526,rt3,rt526,rt526,(145646551,1818620),(145646551,1818620),(145646481,1818621),(138727339,1922881)],
quote90 11937 130226130031 4939639164 137025441 1948526 0 0 0 0 0 0 [rt3,rt0,rt1,rt5,rt5,rt1159,rt3,rt1160,rt1,rt5,(162145194,1625364),rt5,rt1,rt1,rt0,rt0,rt3,rt0,rt5,rt1161,rt796,rt0,rt0,rt522,rt326] [rt20,rt20,rt20,rt20,rt20,rt20,rt523,rt523,rt327,rt327,rt9,rt106,rt106,rt106,rt6,rt106,rt106,rt106,rt9,rt106,rt797,rt525,rt525,rt522,rt326],
quote90 11937 130559914298 4189444552 214398539 1196477 0 0 0 0 0 0 [rt3,rt2,rt0,rt2,rt1,(255545756,974375),rt5,(175567625,1488034),rt0,rt3,(209207181,1225811),rt1,rt8,rt3,rt0,rt0,rt1,rt1,rt3,(95496895,2848544),(50304271,5530944),rt2,rt1,(146411806,1807089),(138885938,1920491)] [rt799,rt799,rt799,rt799,rt799,rt799,(121412316,2215785),(121412316,2215785),(108913689,2484992),(108913689,2484992),rt5,rt527,rt527,rt527,rt3,rt527,rt527,rt527,rt0,rt527,rt527,(146411877,1807088),(146411877,1807088),(146411806,1807089),(138885938,1920491)],
quote90 11937 130226130031 5051130818 140498418 1896194 0 0 0 0 0 0 [rt5,rt1,rt5,rt5,rt11,rt3,rt6,(121739142,2209506),rt11,rt5,rt11,rt9,rt5,rt3,rt0,rt5,rt3,rt0,rt0,(74978744,3665001),rt796,rt1,rt3,(140839784,1891050),rt326] [rt20,rt20,rt20,rt20,rt20,rt20,(87264311,3129347),(87264311,3129347),rt327,rt327,(140999871,1888638),rt665,rt665,rt665,(140999871,1888638),rt665,rt665,rt665,(140999871,1888638),rt665,rt797,(140839855,1891049),(140839855,1891049),(140839784,1891050),rt326],
quote90 11937 129424296780 4161188126 196433899 1315103 0 0 0 0 0 0 [rt9,rt1,rt5,rt9,rt0,rt0,rt5,(162482270,1621513),rt0,rt0,rt5,rt3,rt11,rt3,rt6,rt0,rt3,rt9,rt6,(90509066,3016894),(49993760,5566014),rt2,rt1,(145057283,1827500),(138852765,1920991)] [rt11,rt11,rt11,rt11,rt11,rt11,(116469562,2310745),(116469562,2310745),(108241403,2501032),(108241403,2501032),(170205122,1533265),rt666,rt666,rt666,(170205122,1533265),rt666,rt666,rt666,(170205122,1533265),rt666,(81983016,3343051),(145057354,1827498),(145057354,1827498),(145057283,1827500),(138852765,1920991)],
quote90 11937 134257393763 1042451539 219671519 1166681 0 0 0 0 0 0 [rt8,rt1,rt0,rt1,rt1,rt2,rt0,(179408438,1456203),rt0,rt3,rt3,rt2,rt1,rt8,rt1,rt0,rt0,rt0,rt0,(96960923,2806077),(70233411,3922650),rt2,(250552820,992183),(146809385,1801098),(141015068,1888409)] [rt800,rt800,rt800,rt800,rt800,rt800,(128602479,2077647),(128602479,2077647),(152062235,1740580),(152062235,1740580),(182338039,1431924),rt667,rt667,rt667,(182338039,1431924),rt667,rt667,rt667,(182338039,1431924),rt667,rt6,(146809456,1801097),(146809456,1801097),(146809385,1801098),(141015068,1888409)],
quote90 11937 130226130031 4882305065 137025441 1948526 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt6,rt1159,rt1,rt1160,rt6,rt2,rt6,rt0,rt0,rt3,rt0,rt5,rt0,rt1,rt1,rt1161,rt796,rt3,(239917883,1052277),rt522,rt326] [rt20,rt20,rt20,rt20,rt20,rt20,rt523,rt523,rt327,rt327,rt524,rt106,rt106,rt106,rt524,rt106,rt106,rt106,rt524,rt106,rt797,rt525,rt525,rt522,rt326],
quote90 11937 130226130031 4850141254 192730684 1345794 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt0,(229719423,1109905),rt2,(159784867,1652335),rt1,rt2,rt0,rt0,rt2,rt0,rt2,rt3,rt0,rt1,rt1,(89480879,3052527),rt796,rt2,rt1,(144778063,1831707),rt326] [rt20,rt20,rt20,rt20,rt20,rt20,(114536025,2350854),(114536025,2350854),rt327,rt327,(168271585,1555359),rt668,rt668,rt668,(168271585,1555359),rt668,rt668,rt668,(168271585,1555359),rt668,rt797,(144778134,1831706),(144778134,1831706),(144778063,1831707),rt326],
quote90 11937 132576502572 1764193320 199739017 1287712 0 0 0 0 0 0 [rt1,rt2,rt1,rt5,rt2,(238072790,1062703),rt0,(164889702,1594003),rt3,rt0,rt3,rt2,rt3,rt0,rt1,rt3,rt3,rt3,rt1,(91426722,2985090),(67412421,4095481),rt1,(247987896,1006677),(145306487,1823744),(140713688,1892950)] [rt801,rt801,rt801,rt801,rt801,rt801,(118195243,2277592),(118195243,2277592),(145954515,1813980),(145954515,1813980),(171930803,1518174),rt669,rt669,rt669,(171930803,1518174),rt669,rt669,rt669,(171930803,1518174),rt669,(110547267,2446018),(145306558,1823743),(145306558,1823743),(145306487,1823744),(140713688,1892950)],
quote90 11937 130489463648 523055180 183814564 1419687 0 0 0 0 0 0 [rt1,rt2,rt1,rt1,rt1,(219092129,1169955),rt1,(153290409,1726546),rt5,rt2,(190604557,1363414),rt2,rt0,rt2,rt3,rt3,rt0,rt5,rt0,(87005345,3138322),(62536587,4423838),rt8,rt1,(144105794,1841837),(140192778,1900799)] [rt802,rt802,rt802,rt802,rt802,rt802,(109880705,2461921),(109880705,2461921),(135397855,1973051),(135397855,1973051),(163616265,1608555),rt670,rt670,rt670,(163616265,1608555),rt670,rt670,rt670,(163616265,1608555),rt670,(102551558,2643913),(144105864,1841836),(144105864,1841836),(144105794,1841837),(140192778,1900799)],
quote90 11937 137371834963 4782992581 225553174 1133447 0 0 0 0 0 0 [rt2,rt2,rt0,rt1,rt1,rt1,rt1,(183692607,1420698),rt3,rt0,rt5,rt2,rt3,rt0,rt1,rt0,rt0,rt3,rt1,(98593947,2758709),(75316338,3648978),rt2,rt2,(147252858,1795536),(141558103,1880226)] [rt803,rt803,rt803,rt803,rt803,rt803,(131673431,2029171),(131673431,2029171),(163067271,1614828),(163067271,1614828),(185408991,1406473),rt671,rt671,rt671,(185408991,1406473),rt671,rt671,rt671,(185408991,1406473),rt671,(123508623,2175510),(147252929,1795535),(147252929,1795535),(147252858,1795536),(141558103,1880226)]]
private theorem success : checkAll pk1_12_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨43242638057177800,61713633768115120,57069629727918640,69298300753054568,51902301769581048,65622987908155288,63829984438219488,71308345890992336⟩,⟨43242636498033560,58315452294857320,52644990834137328,64253954443902808,49041518448303584,61518546139974784,57579008863807168,66592184368420088⟩,⟨28927976395883680,46003492033417832,49326512645277584,56655124684554184,41940556355111504,53522310680705584,52749498536549280,59109501868051520⟩,⟨28927975348261944,44236025332086416,49326511597655848,55896548004796800,41940555307489768,52323496466048672,52749497488927544,58451184686116400⟩,⟨25931461578372984,42065836088031872,47472098098790632,53899736004614208,39125031087782328,50113590137409280,51325941197203112,56786664436438016⟩,⟨25815789911799196,41453033232695320,43163968152426360,51532953379017008,37625759183068712,49199069989517480,48235553307968688,55006695393972600⟩,⟨23218119979507124,38542962180099904,43163967045199456,49975495379846096,36717298901128768,46391265992949424,47845430265700064,53456509355711360⟩,⟨23218113325272604,38542955525865384,40670729507753400,48546422075643304,35592360670092448,45737234020977440,45972434050632408,52237770180674240⟩,⟨17597709240363364,36079418259854160,38177497537214024,46920332700856656,30661500440535712,43967599455488616,43230747733651536,50388192352986336⟩,⟨17597708955372052,33996971888159656,38177497252222712,45935224228412656,30661500155544400,42468320408249088,43230747448660224,49581719434830544⟩,⟨17597708830962564,33996971763750168,38177497127813224,45935224104003168,30661500031134912,42468320283839600,43230747324250736,49581719310421056⟩,⟨16292200358068716,31966585701882308,38177496000480968,44974742493904536,30492315000472592,41006522363315336,43230746196918480,48795407365753424⟩,⟨16292199521444204,31966584865257796,34529945890121080,37413032734303720,29440453819966316,40336896588806896,40620434412434576,47149811361800616⟩,⟨16292199226582944,25549173179632276,19196449722630272,31959252184664824,24181151805696212,31745072194135540,32517662909208252,37405420641731456⟩,⟨2762993304,6888949665771223,11235579653066346,18124526555844264,14226217246741430,21190112786103800,25461794136814472,32425689676176840⟩]
private theorem credit : claim92 pk1_12_12_12_0 mn introIndices startCap (flat92 72504390077138720) qs92 = true := by decide +kernel
private theorem amount : price pk1_12_12_12_0 lg 72504390077138720 ≤ 116667940476814761 := by decide +kernel
theorem cert : Cert pk1_12_12_12_0 vx1 116667940476814761 := approve _ lg mn tickets _ success 72504390077138720 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_12_12_12_0 116667940476814761 ≤ 121030996031922753 := by decide +kernel
end pk1_12_12_12_0_v
namespace pk1_14_12_12_0_v
private def lg : Ledger := ⟨vx1,![597245532740,84294032014,253951401,441017534],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1975168618,2695565974,235108990],
vx0,
![666356259441,12029377120,3654761374,0],
![0,0,6620418057,0],
![0,122048560288,2757110889,0],
![0,0,0,1509080648],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,962717789064,9729504781,146191221],
![30369992028702,0,178819108416,597930665],
![16164690637875,0,0,0],
![0,205420943803,0,0],
![19019552525440,134767076190,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2489703096055,121687284374,23726710542,356842122]
  | some i => match i.val with
    | 1 => ![339162332107,51041099034,8669966981,546762990]
    | 3 => ![697298703802,59597417939,13946625598,266958518]
    | 4 => ![888122907802,69126195855,19462919193,199191141]
    | 5 => vx32
    | 7 => vx32
    | 9 => ![1756553686857,119846714346,23816607024,515200984]
    | 10 => vx32
    | 12 => ![1768532068542,122207575470,21722626219,511244934]
    | 13 => ![1696653596542,113546236616,16578821874,534986072]
    | 15 => ![1896153804151,120893817570,21054895548,475953586]
    | 16 => ![2599332546542,128648870770,24771470202,341099787]
    | 17 => vx32
    | 18 => ![1768770321523,114798227930,19481547774,511166080]
    | 23 => ![2194530051542,120616075288,20913732139,407814474]
    | 24 => ![1997663632602,117524175656,19037610344,450656938]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt5,rt0,rt5,(122245414,2199779),(90140528,3029666),(145243508,1824693),(71725160,3841167),rt3,rt1,rt705,rt1,rt1,rt5,rt1158,rt0,rt945,rt3,rt0,rt706,rt707,rt2,rt1,rt318,rt142] [rt17,rt17,rt17,rt17,rt17,rt17,(51413580,5411011),(51413580,5411011),(85810263,3186861),(85810263,3186861),rt117,rt44,rt44,rt44,rt117,rt44,rt44,rt44,rt117,rt44,rt44,rt319,rt319,rt318,rt142],
quote90 11937 59596633285 8077017572 232898678 1091940 203888492 1255865 144069967 1842377 117866572 2283906 [rt0,rt1,rt1,rt1,(194528400,1330895),(143440104,1851868),rt1,(104297123,2595135),rt0,rt0,(154270234,1715350),rt2,rt1,rt1,rt0,rt1,rt3,rt1,rt3,(70419795,3912469),(37381813,7491222),rt2,(238251861,1061691),(139601731,1909705),(137505367,1941294)] [rt804,rt804,rt804,rt804,rt804,rt804,rt421,rt421,(104984496,2578735),(104984496,2578735),(130918709,2040544),rt672,rt672,rt672,(130918709,2040544),rt672,rt672,rt672,(130918709,2040544),rt672,(61301126,4514842),(139601801,1909704),(139601801,1909704),(139601731,1909705),(137505367,1941294)],
quote90 11937 69125411264 7735392554 259685035 959822 250671290 991514 183496450 1422323 150122180 1762749 [rt1,rt0,rt0,rt0,rt5,(199160246,1292509),rt0,(138348321,1928592),rt0,rt0,rt0,rt2,rt0,rt1,rt0,rt1,rt1,rt3,rt0,(83399311,3285252),(41019608,6815145),rt8,rt1,(143126519,1856593),(137894011,1935438)] [rt805,rt805,rt805,rt805,rt805,rt805,(99170006,2742000),(99170006,2742000),(115201017,2335117),(115201017,2335117),(143659007,1848569),rt528,rt528,rt528,(143659007,1848569),rt528,rt528,rt528,(143659007,1848569),rt528,rt528,(143126590,1856592),(143126590,1856592),(143126519,1856593),(137894011,1935438)],
quote90 11937 113545450892 5130767637 137025394 1948526 0 0 0 0 0 0 [rt0,rt11,rt6,rt6,rt11,(163323220,1611903),rt1,rt54,rt3,rt1,(164416773,1599408),rt2,rt54,rt0,rt5,rt5,rt9,rt9,rt5,rt1162,rt924,rt2,rt1163,rt529,rt392] [rt20,rt20,rt20,rt20,rt20,rt20,rt393,rt393,rt530,rt530,rt422,rt107,rt107,rt107,rt422,rt107,rt107,rt107,rt422,rt107,rt925,rt531,rt531,rt529,rt392],
quote90 11937 113545450892 5378770050 137025394 1948526 0 0 0 0 0 0 [rt0,rt5,rt1,rt3,rt0,(163323220,1611903),rt3,(116447916,2311161),rt3,rt5,rt3,rt1,rt0,rt3,rt0,rt1,rt0,rt5,rt0,rt1162,rt924,rt8,rt1163,rt529,rt392] [rt20,rt20,rt20,rt20,rt20,rt20,rt393,rt393,rt530,rt530,rt422,rt107,rt107,rt107,rt422,rt107,rt107,rt107,rt422,rt107,rt925,rt531,rt531,rt529,rt392],
quote90 11937 119845885448 4787981540 201835578 1270337 0 0 0 0 0 0 [rt1,rt0,rt3,rt3,rt1,rt1,rt0,(163655334,1608108),rt0,rt3,rt0,rt3,rt3,rt1,rt2,rt5,rt2,rt0,rt1,(93045748,2928979),(46189374,6036837),rt2,(248738262,1002437),(145746159,1817119),(138446323,1927115)] [rt806,rt806,rt806,rt806,rt806,rt806,(102483446,2645889),(102483446,2645889),rt5,rt5,(161764579,1629714),rt532,rt532,rt532,(161764579,1629714),rt532,rt532,rt532,(161764579,1629714),rt532,rt532,(145746230,1817118),(145746230,1817118),(145746159,1817119),(138446323,1927115)],
quote90 11937 113545450892 5482367526 137025394 1948526 0 0 0 0 0 0 [rt6,rt0,rt0,rt1,rt1,rt5,rt0,(116447916,2311161),rt3,rt6,rt3,rt9,rt0,rt3,rt1,rt0,rt3,rt1,rt0,rt1162,rt924,rt1,rt1163,rt529,rt392] [rt20,rt20,rt20,rt20,rt20,rt20,rt393,rt393,rt530,rt530,rt6,rt107,rt107,rt107,rt9,rt107,rt107,rt107,rt5,rt107,rt925,rt531,rt531,rt529,rt392],
quote90 11937 122206781477 4506895512 184089981 1417404 0 0 0 0 0 0 [rt3,rt1,rt0,rt0,rt0,rt5,rt1,(150729529,1755809),rt1,rt0,(193043686,1343200),rt1,rt1,rt0,rt3,rt1,rt1,rt2,rt0,(88118736,3099735),(46417725,6007159),rt1,(246454750,1015340),(144408152,1837281),(138470719,1926748)] [rt807,rt807,rt807,rt807,rt807,rt807,(108045030,2505717),(108045030,2505717),(130361292,2048943),(130361292,2048943),(162564308,1620575),rt533,rt533,rt533,(162564308,1620575),rt533,rt533,rt533,rt5,rt533,rt533,(144408223,1837280),(144408223,1837280),(144408152,1837281),(138470719,1926748)],
quote90 11937 113545450892 5580072009 140498418 1896194 0 0 0 0 0 0 [rt0,rt5,rt5,rt6,rt0,rt384,rt9,rt11,rt5,rt3,rt5,rt6,rt0,rt3,rt0,rt6,rt54,rt1,rt0,(76015666,3615784),rt924,rt1,(240845367,1047036),(138134466,1931815),rt392] [rt20,rt20,rt20,rt20,rt20,rt20,rt393,rt393,rt11,rt6,(142949835,1859255),rt673,rt673,rt673,(142949835,1859255),rt673,rt673,rt673,(142949835,1859255),rt673,rt925,(141121447,1886806),(141121447,1886806),(138134466,1931815),rt392],
quote90 11937 120893028141 4489952597 178431246 1464302 0 0 0 0 0 0 [rt6,rt5,rt5,rt5,rt3,rt3,rt3,rt6,rt0,rt0,(189601775,1371725),rt0,rt3,rt3,rt6,rt0,rt5,rt3,rt3,(86547605,3156770),(48850656,5701802),rt1,(245726582,1019454),(143981487,1843710),(138730641,1922831)] [rt808,rt808,rt808,rt808,rt808,rt808,(105090470,2576207),(105090470,2576207),(137194027,1945985),(137194027,1945985),(162755471,1618391),rt421,rt421,rt421,rt3,rt421,rt421,rt421,(162755471,1618391),rt421,(80108479,3421518),(143981558,1843709),(143981558,1843709),(143981487,1843710),(138730641,1922831)],
quote90 11937 128648087405 1377020501 202924386 1261313 0 0 0 0 0 0 [rt2,rt0,rt5,rt3,rt5,rt3,rt0,(169549554,1540756),rt1,rt3,rt3,rt0,rt5,rt2,rt0,rt3,rt0,rt3,rt0,(95292486,2854473),(62255769,4443620),rt1,(249779553,996553),(146356295,1807926),(140162777,1901251)] [rt809,rt809,rt809,rt809,rt809,rt809,(121535491,2213418),(121535491,2213418),(174841453,1494052),(174841453,1494052),(179200492,1457926),rt674,rt674,rt674,(179200492,1457926),rt674,rt674,rt674,(179200492,1457926),rt674,(102091054,2657270),(146356366,1807925),(146356366,1807925),(146356295,1807926),(140162777,1901251)],
quote90 11937 113545450892 5432123420 137025394 1948526 0 0 0 0 0 0 [rt1,rt6,rt5,rt5,rt11,rt3,rt0,(116447916,2311161),rt54,rt0,rt5,rt2,rt1,rt0,rt1,rt6,rt3,rt1,rt0,rt1162,rt924,rt0,rt1163,rt529,rt392] [rt20,rt20,rt20,rt20,rt20,rt20,rt393,rt393,rt530,rt530,rt422,rt107,rt107,rt107,rt422,rt107,rt107,rt107,rt422,rt107,rt925,rt531,rt531,rt529,rt392],
quote90 11937 114797443716 5362371065 165097792 1591626 0 0 0 0 0 0 [rt1,rt1,rt1,rt2,rt5,(196783249,1312208),rt0,(136895712,1950481),rt3,rt8,(181491736,1438938),rt0,rt0,rt0,rt1,rt0,rt3,rt5,rt2,(82845610,3307849),(46422268,6006569),rt8,(244010826,1029149),(142976153,1858859),(138471204,1926741)] [rt11,rt11,rt11,rt11,rt11,rt11,rt54,rt54,(130374052,2048751),(130374052,2048751),(155793756,1697941),rt675,rt675,rt675,(155793756,1697941),rt675,rt675,rt675,(155793756,1697941),rt675,(76126252,3610535),(142976224,1858858),(142976224,1858858),(142976153,1858859),(138471204,1926741)],
quote90 11937 120615289759 2423458415 177234943 1474216 0 0 0 0 0 0 [rt2,rt0,rt1,rt6,rt0,rt3,rt3,(145736353,1817267),rt0,rt1,rt3,rt2,rt0,rt1,rt0,rt3,rt0,rt3,rt1,(86215454,3170326),(54538778,5092747),rt2,(245572641,1020324),(143891287,1845069),(139338332,1913674)] [rt810,rt810,rt810,rt810,rt810,rt810,(104465851,2591109),(104465851,2591109),(153168764,1727936),(153168764,1727936),(162130852,1625528),rt676,rt676,rt676,(162130852,1625528),rt676,rt676,rt676,(162130852,1625528),rt676,(89436231,3054075),(143891357,1845068),(143891357,1845068),(143891287,1845069),(139338332,1913674)],
quote90 11937 117523387396 1367810405 161335606 1634615 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,rt2,(192299027,1349371),rt3,(134155354,1991773),rt0,rt2,(179203396,1457902),rt2,rt3,rt1,rt3,rt0,rt5,rt0,rt0,(81801050,3350477),(50785798,5478883),rt2,(243526707,1031885),(142692487,1863133),(138937382,1919716)] [rt811,rt811,rt811,rt811,rt811,rt811,(96164427,2829181),(96164427,2829181),(142628754,1864093),(142628754,1864093),(153829429,1720387),rt677,rt677,rt677,(153829429,1720387),rt677,rt677,rt677,(153829429,1720387),rt677,(83281851,3290046),(142692558,1863132),(142692558,1863132),(142692487,1863133),(138937382,1919716)],
quote90 11937 121686488544 4493635924 201073747 1276650 0 0 0 0 0 0 [rt2,rt1,rt3,rt5,rt3,(239663680,1053714),rt5,(163100420,1614449),rt1,rt1,rt3,rt2,rt0,rt0,rt0,rt0,rt0,rt3,rt1,(92834228,2936310),(60165840,4604653),rt2,rt1,(145688717,1817985),(139939499,1904616)] [rt812,rt812,rt812,rt812,rt812,rt812,(106874919,2533633),(106874919,2533633),(168972016,1547356),(168972016,1547356),(174577662,1496238),rt678,rt678,rt678,(174577662,1496238),rt678,rt678,rt678,(174577662,1496238),rt678,(98663852,2756682),(145688788,1817984),(145688788,1817984),(145688717,1817985),(139939499,1904616)]]
private theorem success : checkAll pk1_14_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨30082099267198860,48553094978136184,43909090937939696,56137761963075632,38741762979602096,52462449118176344,50669445648240544,58147807101013392⟩,⟨30082098614958924,45154914411782672,39484452951062696,51093416560828184,35880980565228948,48358008256900152,44418470980732528,53431646485345448⟩,⟨20230827392765624,35984730860782452,36165974696695080,43494586735971672,32626318780799156,41483119645228712,39588960587966776,45948963919469016⟩,⟨20230809749037760,34354046015979164,36165957052967216,42735993460108168,31035197990673348,40566345420796736,39588942944238912,45290630141427768⟩,⟨17619861507671362,32504384236837280,34717288526576844,41050917018109392,28995641967409516,38660437499733672,38364533920237160,43781312193358736⟩,⟨16339232699254812,32504380028632912,31297798914591376,39341606253650600,27702935434234904,37960881784382000,35900643093413184,42369005001795400⟩,⟨15225135710655718,29496049350042468,31297780407163224,37844646021689008,26578863830195708,35547579114113384,35546559649152584,40909803274021752⟩,⟨15225135286372934,29496048925759684,29288699395817004,36801071013450400,25632719395951260,35043284542824688,33997522426526584,39952987011725424⟩,⟨10196574886005882,27960936963542704,27279614381274060,35570651723872028,21667770907995784,33643739777695148,31682015381294748,38466047419504064⟩,⟨10196574758419770,25959318573698924,27279614253687948,34636450205570656,21667770780409672,32294334707044324,31682015253708636,37701649315781688⟩,⟨10196574564488258,25959318379767412,27279614059756436,34636450011639144,21667770586478160,32294334513112812,31682015059777124,37701649121850176⟩,⟨9416071481929452,24007721560764880,27279595046455132,33725584642390456,21547171811231824,30978645680323404,31681996046475820,36956342081816024⟩,⟨9416070982056608,24007721060892036,24302340619161340,29680265778812784,20648571286966212,30462280430853636,29571338355180756,35674568585192104⟩,⟨9416070594038308,15859373930867728,18347832376301148,23700501455119916,16155570776984070,23080050267608200,22940471634446444,27770125684836056⟩,⟨3264330304,6107064059197220,7692737616710085,13799798411577002,9777071097969456,15950946309367826,17469805450349236,23643680661747612⟩]
private theorem credit : claim92 pk1_14_12_12_0 mn introIndices startCap (flat92 59343853074041536) qs92 = true := by decide +kernel
private theorem amount : price pk1_14_12_12_0 lg 59343853074041536 ≤ 100973956769559784 := by decide +kernel
theorem cert : Cert pk1_14_12_12_0 vx1 100973956769559784 := approve _ lg mn tickets _ success 59343853074041536 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_14_12_12_0 100973956769559784 ≤ 105041250425325076 := by decide +kernel
end pk1_14_12_12_0_v
namespace pk2_13_13_13_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![858389821531,36075768668,12952069680,0],
![0,0,467977469,0],
![0,105328359122,0,0],
![0,0,0,1466105562],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,250624346941,188548613197,831778157],
![30477055223699,701350147479,0,0],
vx0,
![16409964830566,208020807436,0,0],
![18667215137753,137559485435,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1578100148451,122989368746,23811646802,580764076]
  | some i => match i.val with
    | 1 => ![339162332106,51041099754,8669967027,546762934]
    | 3 => ![693339279800,59411799342,14014070839,259534836]
    | 4 => ![594651716800,55292408863,12524991638,305435323]
    | 5 => vx21
    | 7 => vx21
    | 9 => ![1387678215573,118380345744,21126236339,665067500]
    | 10 => vx21
    | 12 => ![1411822016451,118836514918,21497582874,652442010]
    | 13 => vx21
    | 15 => ![1501512141877,121000169884,22934256239,612627364]
    | 16 => ![1955037902451,135334493252,29585366912,499534297]
    | 17 => vx21
    | 18 => ![1379542776213,118226693076,20950723359,669321950]
    | 23 => ![1578100148451,122989368746,23811646802,580764076]
    | 24 => ![1578100148451,122989368746,23811646649,580764076]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,(181156843,1441713),rt0,rt879,rt704,rt426,rt5,rt427,rt1,(249007780,1000914),rt705,rt0,(210698870,1217382),rt5,rt1158,rt0,rt3,rt0,rt1,rt706,rt707,rt2,rt903,rt318,rt142] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt117,rt117,rt117,rt44,rt44,rt44,rt117,rt44,rt44,rt44,rt117,rt44,rt44,rt319,rt319,rt318,rt142],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt0,(267352056,932865),rt3,rt0,rt1,rt428,rt0,rt429,rt0,rt5,(154617890,1711377),rt2,rt0,rt2,rt1,rt5,rt3,rt0,rt3,rt946,rt947,rt1,(238325411,1061276),rt1164,rt1165] [rt34,rt34,rt34,rt34,rt34,rt34,rt34,rt34,rt175,rt175,rt175,rt101,rt101,rt101,rt175,rt101,rt101,rt101,rt175,rt101,rt950,rt1166,rt1166,rt1164,rt1165],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt1,rt624,rt1,rt708,rt1,rt430,rt431,rt432,rt3,rt0,(146942226,1799097),rt1,rt3,rt1,rt1,rt1,(187544693,1388773),rt3,rt0,(67074775,4116511),(35424989,7912044),rt2,(236701552,1070451),(138693338,1923393),(137296310,1944444)] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt259,rt259,rt259,rt147,rt147,rt147,rt259,rt147,rt147,rt147,rt259,rt147,(58092199,4771293),(138693409,1923392),(138693409,1923392),(138693338,1923393),(137296310,1944444)],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt5,rt0,rt3,rt1,rt0,rt0,rt1,rt62,rt9,rt0,rt625,rt3,rt5,rt0,rt11,rt9,rt6,rt3,rt6,rt260,rt261,rt1,rt1,rt394,rt395] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt37,rt37,rt37,rt14,rt14,rt14,rt5,rt14,rt14,rt14,rt37,rt14,rt262,rt396,rt396,rt394,rt395],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt1,rt102,rt1,rt62,rt3,rt3,rt625,rt2,rt1,rt0,rt5,rt5,rt0,rt3,rt0,rt260,rt261,rt1,(241553595,1043034),rt394,rt395] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt37,rt37,rt37,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt37,rt14,rt262,rt396,rt396,rt394,rt395],
quote90 11937 118379564233 4841453720 169229049 1544419 0 0 0 0 0 0 [rt0,rt2,rt0,rt1,rt2,(213396259,1202141),rt2,(130408811,2048227),rt0,rt3,rt0,rt3,rt5,rt1,rt2,rt3,(227278139,1123699),rt3,rt2,(81285325,3371524),(42818133,6523620),rt2,rt1,(142552434,1865243),(138086156,1932543)] [rt118,rt118,rt118,rt118,rt118,rt118,rt118,rt118,rt276,rt276,rt276,rt119,rt119,rt119,rt276,rt119,rt119,rt119,rt276,rt119,rt119,(142552504,1865242),(142552504,1865242),(142552434,1865243),(138086156,1932543)],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt6,rt1,rt6,rt1,rt3,rt102,rt0,rt62,rt1,rt5,rt625,rt5,rt0,rt2,rt1,rt0,rt3,rt0,rt0,rt260,rt261,rt0,(241553595,1043034),rt394,rt395] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt9,rt5,rt9,rt14,rt14,rt14,rt11,rt14,rt14,rt14,rt37,rt14,rt262,rt396,rt396,rt394,rt395],
quote90 11937 118835590547 4635013647 172173387 1516164 0 0 0 0 0 0 [rt0,rt2,rt8,rt2,rt5,(217147235,1180945),rt2,(132701074,2013687),rt3,rt0,(179987744,1451402),rt1,rt2,rt0,rt3,rt0,rt3,rt2,rt0,(82159082,3335866),(43278396,6452821),rt2,(243692643,1030947),(142789716,1861668),(138135329,1931802)] [rt120,rt120,rt120,rt120,rt120,rt120,rt120,rt120,rt410,rt410,rt3,rt121,rt121,rt121,rt410,rt121,rt121,rt121,rt3,rt121,rt121,(142789787,1861667),(142789787,1861667),(142789716,1861668),(138135329,1931802)],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt0,rt0,rt3,rt3,rt0,rt0,rt3,rt62,rt6,rt0,rt5,rt11,rt1,rt6,rt0,rt3,rt9,rt0,rt0,rt260,rt261,rt5,rt5,rt394,rt395] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt37,rt37,rt37,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt37,rt14,rt262,rt396,rt396,rt394,rt395],
quote90 11937 120999376373 4485854318 183111233 1425516 0 0 0 0 0 0 [rt6,rt1,rt5,rt0,rt0,rt0,rt3,(141569430,1880056),rt1,rt3,rt0,rt0,rt6,rt2,rt3,rt5,rt54,rt5,rt9,(85539491,3197912),(44988217,6202677),rt2,(245259353,1022095),(143707718,1847835),(138317997,1929049)] [rt247,rt247,rt247,rt247,rt247,rt247,rt247,rt247,(157557880,1677783),rt5,(157557880,1677783),rt534,rt534,rt534,rt3,rt534,rt534,rt534,(157557880,1677783),rt534,rt534,(143707789,1847834),(143707789,1847834),(143707718,1847835),(138317997,1929049)],
quote90 11937 135333703000 978254713 238419233 1060745 0 0 0 0 0 0 [rt2,rt2,rt5,rt2,rt2,rt2,rt2,(182625670,1429540),rt1,rt0,rt1,rt2,rt0,rt2,rt1,rt3,rt1,rt1,rt0,(101189163,2683431),(53634045,5181360),rt8,(252512473,985040),(147957629,1787483),(139241675,1915131)] [rt122,rt122,rt122,rt122,rt122,rt122,rt122,rt122,rt277,rt277,rt277,rt148,rt148,rt148,rt277,rt148,rt148,rt148,rt277,rt148,(87952592,3105493),(147957700,1787482),(147957700,1787482),(147957629,1787483),(139241675,1915131)],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt3,rt3,rt1,rt0,rt0,rt102,rt1,rt62,rt5,rt1,rt11,rt1,rt1,rt1,rt0,rt0,rt0,rt1,rt1,rt260,rt261,rt0,(241553595,1043034),rt394,rt395] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt37,rt37,rt37,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt37,rt14,rt262,rt396,rt396,rt394,rt395],
quote90 11937 118225901120 5248546851 168236922 1555755 0 0 0 0 0 0 [rt3,rt8,rt1,rt1,rt2,rt1,rt0,(129325399,2064552),rt0,rt8,rt5,rt0,rt5,rt0,rt1,rt0,rt0,rt3,rt2,(80872354,3388377),(42663042,6547477),rt2,rt0,(142440285,1866933),(138069587,1932792)] [rt535,rt535,rt535,rt535,rt535,rt535,rt535,rt535,rt926,rt926,rt926,rt149,rt149,rt149,rt926,rt149,rt149,rt149,rt926,rt149,(69961628,3937495),(142440356,1866932),(142440356,1866932),(142440285,1866933),(138069587,1932792)],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt1,rt2,rt1,rt8,rt1,rt1,rt1,rt123,rt0,rt3,rt3,rt2,rt3,rt2,rt0,rt0,rt1,rt1,rt3,rt411,rt412,rt2,(246216159,1016688),rt813,rt814] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt53,rt53,rt53,rt36,rt36,rt36,rt53,rt36,rt36,rt36,rt53,rt36,rt413,rt815,rt815,rt813,rt814],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt1,rt8,rt1,rt1,rt1,rt188,rt2,rt123,rt3,rt1,rt0,rt2,rt1,rt0,rt1,rt3,rt0,rt3,rt5,rt411,rt412,rt2,rt1,rt813,rt814] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt53,rt53,rt53,rt36,rt36,rt36,rt53,rt36,rt36,rt36,rt53,rt36,rt413,rt815,rt815,rt813,rt814],
quote90 11937 122988577743 2224356382 192451227 1348110 0 0 0 0 0 0 [rt1,rt2,rt0,rt8,rt2,rt188,rt2,rt123,rt1,rt1,(191915909,1352547),rt1,rt0,rt1,rt0,rt3,rt0,rt1,rt3,rt411,rt412,rt8,(246216159,1016688),rt813,rt814] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt53,rt53,rt53,rt36,rt36,rt36,rt53,rt36,rt36,rt36,rt53,rt36,rt413,rt815,rt815,rt813,rt814]]
private theorem success : checkAll pk2_13_13_13_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20967755978819180,39438751689756512,34794747649560024,47023418674695952,29627419691222420,43348105829796672,41555102359860864,49033463812633712⟩,⟨20967755278704628,36040571075528384,30370109614808408,41979073224573888,26766637228974656,39243664920645872,35304127644478236,44317303149091152⟩,⟨19277490877492972,27763273908657872,27051631121278144,34380243160554748,24632492526494896,32396471401641948,30474617012549860,36834620344052080⟩,⟨11991394630262474,26884904644733856,27051614837772952,33621651244913908,22833430373895820,31592815199481180,30474600729044668,36176287926233504⟩,⟨9525060748040572,24990409512339980,25682486567914064,32077232670440820,20663544043896448,29918571937083496,29350366033358944,34700832791654208⟩,⟨9525060620825628,24990409385125036,22451001276724420,30659867911605704,19397807178516064,29358553352511332,27026410572850736,33393867700125204⟩,⟨7069666173175957,22112311693120068,22450984184353648,29132191781801880,18517367809048044,27090043789255700,26674438919239476,31972207431635044⟩,⟨7069665347377817,22112310867321928,20528318607158300,28254705944918512,17563391846927228,26675231955446260,25227597071541644,31103000300071068⟩,⟨2102646227934372,21468320222943452,18605634578856860,27183888883858596,13394331093475948,25564204311254800,23056665173139768,29758607937538716⟩,⟨2102645611979724,19286271832903272,18605633962902212,26217324402551644,13394330477521300,24192950374987040,23056664557185120,29003458841088412⟩,⟨2102645174140480,19286271395064028,18605633525062968,26217323964712400,13394330039682056,24192949937147796,23056664119345876,29003458403249168⟩,⟨1842546214306441,17158757241112162,18387463915480972,25274906621775424,13394312465463580,22855960375624040,23056646545127400,28267171060547424⟩,⟨1842544808243197,17158755835048918,15629976225888640,22575846832058644,12538624670425730,22433943922559916,21015420577646244,27110257684424456⟩,⟨1842544504850245,7597391185388627,10115003355437510,16194434892506932,8260192422159765,15384754675081706,14620822488994054,19750964417478472⟩,⟨1020126626,5590382532034631,4440763487972454,10031144999880458,5618473117629638,11275908225811306,10059235585475466,15716670693657134⟩]
private theorem credit : claim92 pk2_13_13_13_0 mn introIndices startCap (flat92 50229509683213936) qs92 = true := by decide +kernel
private theorem amount : price pk2_13_13_13_0 lg 50229509683213936 ≤ 91267084697609841 := by decide +kernel
theorem cert : Cert pk2_13_13_13_0 vx1 91267084697609841 := approve _ lg mn tickets _ success 50229509683213936 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_13_13_13_0 91267084697609841 ≤ 94873731164914540 := by decide +kernel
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
![3241871499306,113503345341,37115651411,0],
![575345098205,0,6587031013,0],
![0,967987173386,0,0],
![0,0,0,906287514],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,163814487147,0],
vx0,
vx0,
![26656803555510,0,0,1381799651],
vx29,
![16769411498910,357468396354,0,0],
vx5] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2079830228299,135226508722,23811651213,580765276]
  | some i => match i.val with
    | 1 => ![339162325373,51041099859,8669967154,546762984]
    | 3 => vx52
    | 4 => ![915038571803,70457887370,17429122999,193874152]
    | 5 => vx7
    | 7 => vx18
    | 9 => vx53
    | 10 => vx7
    | 12 => ![1824266796979,132366522025,20885748050,666892902]
    | 13 => vx7
    | 15 => ![1904733781699,133140994861,23945085866,637254584]
    | 16 => ![2680876869978,144506813992,29242604072,520105876]
    | 17 => vx18
    | 18 => ![1809221496979,132276538866,20713496720,672862692]
    | 23 => vx17
    | 24 => vx17
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt889,rt3,rt0,rt1013,rt333,rt334,rt335,rt336,rt2,rt1,rt2,rt1,rt0,rt1,rt3,rt0,rt3,rt0,rt0,rt1110,rt902,rt2,rt182,rt67,rt60] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt0,rt0,rt1,rt68,rt68,rt68,rt3,rt68,rt68,rt68,rt1111,rt68,rt68,rt100,rt100,rt67,rt60],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt3,(256507578,970994),rt1,rt1,rt0,rt337,(198793368,1295549),rt338,rt2,rt0,rt5,rt0,rt1,rt5,rt3,rt1,rt0,rt0,rt1,rt1,rt1112,rt8,rt753,rt454,rt316] [rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt1,rt1,rt0,rt85,rt85,rt85,rt1,rt85,rt85,rt85,rt2,rt85,rt85,rt455,rt455,rt454,rt316],
quote90 11937 70457101651 7706641938 264077568 944378 264077568 944378 189057536 1376236 154239973 1715696 [rt2,rt1,rt2,rt2,rt1,rt1,(251118958,989940),(124009333,2165891),rt1,rt0,rt0,rt1,rt3,rt0,rt1,rt1,rt3,rt3,rt3,rt1,(102614442,2642089),rt2,(254609224,977668),(145303676,1823787),(144504464,1835830)] [rt536,rt536,rt536,rt536,rt536,rt536,rt536,rt536,rt0,rt1,rt3,rt537,rt537,rt537,rt1,rt537,rt537,rt537,rt2,rt537,rt537,(142397985,1867571),(142397985,1867571),(145303676,1823787),(144504464,1835830)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt3,rt5,rt3,rt0,rt3,rt77,rt3,rt42,rt6,rt1,rt0,rt3,rt6,rt0,rt9,rt3,rt3,rt6,rt5,rt1,rt173,rt0,rt2,rt69,rt51] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt0,rt0,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt0,rt10,rt10,rt70,rt70,rt69,rt51],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt1,rt77,rt1,rt42,rt1,rt0,rt1,rt8,rt0,rt2,rt0,rt0,rt0,rt0,rt1,rt1,rt173,rt2,rt330,rt69,rt51] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt1,rt2,rt10,rt10,rt10,(279817445,889038),rt10,rt10,rt10,rt2,rt10,rt10,rt70,rt70,rt69,rt51],
quote90 11937 132295694275 4333975687 207699265 1234332 0 0 0 0 0 0 [rt0,rt2,rt3,rt2,rt2,(247560763,1009090),rt2,rt628,rt0,rt2,rt0,rt2,rt0,rt2,rt1,rt1,rt1,rt1,rt2,rt2,rt1113,rt1,rt2,rt458,rt377] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt1,rt0,rt2,rt86,rt86,rt86,rt2,rt86,rt86,rt86,rt2,rt86,rt86,rt459,rt459,rt458,rt377],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt5,rt1,rt5,rt5,rt1,rt77,rt0,rt42,rt0,rt3,rt0,rt5,rt3,rt1,rt0,rt1,rt1,rt3,rt0,rt2,rt173,rt0,rt1,rt69,rt51] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt6,rt6,rt11,rt10,rt10,rt10,rt5,rt10,rt10,rt10,rt5,rt10,rt10,rt70,rt70,rt69,rt51],
quote90 11937 132365576532 4120822489 176997794 1476181 0 0 0 0 0 0 [rt0,rt0,rt1,rt2,rt0,rt1,rt2,rt721,rt3,rt5,rt1,rt0,rt8,rt1,rt1,rt3,rt0,rt2,rt1,rt1,rt1114,rt8,rt2,rt460,rt461] [rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt2,rt2,rt2,rt87,rt87,rt87,rt1,rt87,rt87,rt87,rt2,rt87,rt87,rt462,rt462,rt460,rt461],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt3,rt1,rt1,rt3,rt0,rt5,rt0,rt42,rt5,rt0,rt11,rt3,rt3,rt3,rt5,rt9,rt3,rt0,rt2,rt1,rt173,rt0,rt0,rt69,rt51] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt3,rt0,rt10,rt10,rt10,rt5,rt10,rt10,rt10,rt3,rt10,rt10,rt70,rt70,rt69,rt51],
quote90 11937 133140074010 4017995409 202924386 1261313 0 0 0 0 0 0 [rt5,rt0,rt54,rt1,rt1,rt5,rt0,(147809120,1789180),rt5,rt1,rt1,rt3,rt3,rt0,rt6,rt0,rt3,rt9,rt5,rt3,(109080949,2481002),rt2,rt1,rt1118,rt1119] [rt238,rt238,rt238,rt238,rt238,rt238,rt238,rt238,rt3,rt1,rt3,rt239,rt239,rt239,rt0,rt239,rt239,rt239,rt0,rt239,rt239,rt1120,rt1120,rt1118,rt1119],
quote90 11937 144506028565 431168274 247818608 1007633 0 0 0 0 0 0 [rt2,rt2,rt3,rt2,rt1,rt2,rt2,rt722,rt1,rt0,rt0,rt0,rt1,rt0,rt5,rt8,rt3,rt1,rt0,rt2,rt1116,rt8,rt2,rt464,rt465] [rt47,rt47,rt47,rt47,rt47,rt47,rt47,rt47,rt1,rt1,rt0,rt88,rt88,rt88,rt5,rt88,rt88,rt88,rt2,rt88,rt88,rt466,rt466,rt464,rt465],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt0,rt1,rt1,rt0,rt0,rt77,rt0,rt42,rt9,rt0,rt9,rt1,rt0,rt0,rt1,rt3,rt0,rt1,rt3,rt1,rt173,rt3,rt330,rt69,rt51] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt0,rt0,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt0,rt10,rt10,rt70,rt70,rt69,rt51],
quote90 11937 132275739844 4782094550 175538037 1488279 0 0 0 0 0 0 [rt1,rt1,rt5,rt2,rt2,rt1,rt2,rt723,rt1,rt2,rt5,rt1,rt0,rt2,rt2,rt1,rt0,rt1,rt5,rt2,rt1117,rt2,rt1,rt467,rt468] [rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt1,(285027253,870720),(285027253,870720),rt89,rt89,rt89,rt2,rt89,rt89,rt89,rt0,rt89,rt89,rt469,rt469,rt467,rt468],
quote90 11937 135225714690 1618176933 201793583 1270685 0 0 0 0 0 0 [rt2,rt2,rt2,rt1,rt2,rt141,rt1,rt91,rt1,rt3,rt0,rt1,rt1,rt1,rt1,rt1,rt1,rt3,rt0,rt2,rt317,rt1,rt331,rt133,rt95] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt1,rt3,rt1,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt2,rt18,rt18,rt134,rt134,rt133,rt95],
quote90 10181 135225714690 221058815 170456489 1530393 0 0 0 0 0 0 [rt2,rt8,rt1,rt2,rt1,rt141,rt943,rt91,rt2,rt0,rt1,rt0,rt1,rt1,rt3,rt2,rt5,rt5,rt1,rt1,rt317,rt2,rt331,rt133,rt95] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt2,rt2,rt2,rt18,rt18,rt18,rt2,rt18,rt18,rt18,rt1,rt18,rt18,rt134,rt134,rt133,rt95],
quote90 11937 135225714690 1543336383 201793583 1270685 0 0 0 0 0 0 [rt0,rt8,rt3,rt2,rt2,rt141,rt2,rt91,rt2,rt3,rt1,rt1,rt0,rt0,rt3,rt1,rt2,rt3,rt3,rt1,rt317,rt8,rt2,rt133,rt95] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt1,rt0,rt0,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt2,rt18,rt18,rt134,rt134,rt133,rt95]]
private theorem success : checkAll pk2_5_5_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25894975722918352,44365971433855680,39721967393659192,51950638418795112,34554639435321592,48275325573895848,46482322103960032,53960683556732888⟩,⟨25894975014736104,40967790811559864,35297329350839872,46906292960605360,31693856965006128,44170884656677344,40231347380509712,49244522885122640⟩,⟨13166238939111628,31900418267822900,31978851087229420,39307463126506008,28573853058721100,37249808775716304,35401836978501120,41761840310003368⟩,⟨13166236586435508,29961264019718768,31879648364027580,38548885141694248,25480711381960928,36351768901456472,35401834625825000,41103521823013856⟩,⟨10378249256692136,27824907654248284,30178426529147380,36802759968684408,22965708194643176,34239966790572552,34058943869024900,39571833287557840⟩,⟨10378248923676488,27824907321232636,26218390741640684,35007189172781536,21535314800496728,33510982464792784,31201443485281516,38107928918512904⟩,⟨7877974948384600,24578105194472328,26218388271824684,33371603138425872,20677076494002248,30766615187342452,30818129265954684,36557174519086808⟩,⟨7877974573747672,24578104819835400,23925836231757748,32272415520794752,19610484323897180,30250905646633016,29081775539568208,35536609335716252⟩,⟨2420086645400875,23401812191561264,21633281852137760,30962978870244788,15012145137351988,28817235297696908,26558184190330412,33960055917815484⟩,⟨2420086325138751,21037673781590928,21633281531875636,29911745083153704,15012144817089864,27261731860776196,26558183870068288,33126041881780392⟩,⟨2420085909946755,21037673366398932,21633281116683640,29911744667961708,15012144401897868,27261731445584200,26558183454876292,33126041466588396⟩,⟨1763131100707465,18732636103897092,21633278491647308,28886789412767136,15010352884921524,25745113281805752,26558180829839960,32312875468673424⟩,⟨1763130657448933,18732635660638560,18321586816565468,25480333694803452,14029076753943432,25225670084628064,24165990130636040,30920187408375956⟩,⟨1763130285610989,10571464424825220,7033877886234400,18243628513325972,9122697943507688,17098924588250152,16746016237304998,22387182526123896⟩,⟨2856900262,5844134087346964,5276961860064080,11121093090510780,6512558445410706,12423743285540866,11789517448574524,17700702288704680⟩]
private theorem credit : claim92 pk2_5_5_1_0 mn introIndices startCap (flat92 55156729733072704) qs92 = true := by decide +kernel
private theorem amount : price pk2_5_5_1_0 lg 55156729733072704 ≤ 113498099124152227 := by decide +kernel
theorem cert : Cert pk2_5_5_1_0 vx1 113498099124152227 := approve _ lg mn tickets _ success 55156729733072704 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_5_5_1_0 113498099124152227 ≤ 117104745591456926 := by decide +kernel
end pk2_5_5_1_0_v
namespace pk2_5_5_5_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3331701760708,270687156226,57977398481,0],
![510711843039,0,0,0],
vx0,
![0,0,0,1042644997],
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,1272320693],
![0,0,155508465999,0],
vx0,
![0,823760516640,0,0],
![26876882703800,0,0,0],
![0,344511242215,0,0],
![16769411498910,0,0,0],
vx5] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx60
  | some i => match i.val with
    | 1 => ![339162323400,51041092863,8669967155,546762934]
    | 3 => ![693339321802,59411799342,14014070169,259534836]
    | 4 => ![594651716801,55292408863,12524991364,305435323]
    | 5 => vx22
    | 7 => vx22
    | 9 => ![1389164622483,118408418862,20960835729,664290286]
    | 10 => vx22
    | 12 => vx40
    | 13 => vx22
    | 15 => ![1501512125805,121000169884,22934256118,612627364]
    | 16 => ![1956567867453,135393372024,29522269548,541097571]
    | 17 => vx22
    | 18 => ![1383724224123,118305673662,20878747706,667135400]
    | 23 => vx60
    | 24 => vx60
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,(181156843,1441713),rt0,rt879,rt704,rt426,rt5,rt427,rt0,rt2,rt3,rt1,rt2,rt0,rt2,rt3,rt1,rt0,rt2,(237805261,1064215),(87440671,3123235),rt1,rt182,rt67,rt60] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt2,(306235003,796155),rt2,rt248,rt248,rt248,rt2,rt248,rt248,rt248,rt1,rt248,rt248,rt100,rt100,rt67,rt60],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt0,rt2,rt0,rt2,rt0,rt428,rt5,rt429,rt3,rt5,rt1,rt2,rt3,rt2,rt3,rt0,rt0,rt5,rt3,rt2,(94192556,2889234),rt2,(250885066,990762),(144643680,1833732),(144052938,1842633)] [rt34,rt34,rt34,rt34,rt34,rt34,rt34,rt34,rt2,rt2,rt8,rt538,rt538,rt538,rt2,rt538,rt538,rt538,rt2,rt538,rt538,(141412655,1882418),(141412655,1882418),(144643680,1833732),(144052938,1842633)],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt2,rt1,rt2,rt1,rt1,rt430,rt431,rt432,rt3,rt1,rt0,rt2,rt0,rt2,rt1,rt3,rt1,rt0,rt0,(251051278,990178),(92311214,2954436),rt1,(249261207,999482),(144349888,1838159),(143851945,1845662)] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt1,rt2,rt2,rt539,rt539,rt539,rt1,rt539,rt539,rt539,rt2,rt539,rt539,(140974042,1889027),(140974042,1889027),(144349888,1838159),(143851945,1845662)],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt6,rt1,rt5,rt0,rt0,rt5,rt5,rt62,rt6,rt1,rt0,rt1,rt6,rt3,rt3,rt5,rt5,rt11,rt11,rt3,rt927,rt5,rt1,rt67,rt397] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt5,rt1,rt73,rt73,rt73,rt0,rt73,rt73,rt73,rt5,rt73,rt73,rt398,rt398,rt67,rt397],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt3,rt2,rt0,rt2,(267617427,931932),rt102,rt882,rt62,rt2,rt0,rt0,rt2,rt3,rt0,rt1,rt0,rt0,rt3,rt0,rt2,rt927,rt2,rt2,rt540,rt397] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt2,rt8,rt73,rt73,rt73,rt1,rt73,rt73,rt73,rt2,rt73,rt73,rt398,rt398,rt540,rt397],
quote90 11937 118407637067 4840429991 169410302 1542348 0 0 0 0 0 0 [rt3,rt2,rt1,rt1,rt2,(211725552,1211581),rt2,(129387823,2063612),rt0,rt3,rt0,rt3,rt0,rt2,rt1,rt3,rt0,rt0,rt1,rt1,(99732691,2725678),rt1,rt2,(145508833,1820695),(144644818,1833715)] [rt124,rt124,rt124,rt124,rt124,rt124,rt124,rt124,rt2,rt2,rt8,rt541,rt541,rt541,rt1,rt541,rt541,rt541,rt0,rt541,rt541,(142704269,1862955),(142704269,1862955),(145508833,1820695),(144644818,1833715)],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt6,rt5,rt6,rt5,rt0,rt102,rt1,rt62,rt0,rt5,rt0,rt9,rt3,rt0,rt0,rt0,rt3,rt1,rt0,rt2,rt927,rt1,rt2,rt540,rt397] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt6,rt54,rt11,rt73,rt73,rt73,rt6,rt73,rt73,rt73,rt6,rt73,rt73,rt398,rt398,rt540,rt397],
quote90 11937 118872510904 4633610532 172411763 1514188 0 0 0 0 0 0 [rt1,rt2,rt2,rt1,rt1,rt1,(266652467,935325),rt883,rt0,rt3,rt8,rt1,rt2,rt0,rt0,rt0,rt3,rt1,rt1,rt3,(100201884,2712069),rt8,rt1,(145582102,1819591),(144694945,1832959)] [rt63,rt63,rt63,rt63,rt63,rt63,rt63,rt63,rt0,rt0,rt0,rt542,rt542,rt542,rt3,rt542,rt542,rt542,rt0,rt542,rt542,(142813656,1861307),(142813656,1861307),(145582102,1819591),(144694945,1832959)],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt1,rt5,rt1,rt3,rt0,rt0,rt0,rt62,rt5,rt0,rt5,rt6,rt1,rt9,rt1,rt0,rt9,rt0,rt1,rt5,rt927,rt0,rt0,rt540,rt397] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt5,rt0,rt73,rt73,rt73,rt3,rt73,rt73,rt73,rt1,rt73,rt73,rt398,rt398,rt540,rt397],
quote90 11937 120999376373 4485854318 183111233 1425516 0 0 0 0 0 0 [rt6,rt3,rt9,rt3,rt5,rt3,rt1,(141569430,1880056),rt1,rt3,rt0,rt0,rt5,rt3,rt11,rt0,rt5,rt5,rt5,rt0,(101874441,2663554),rt2,(257819009,966383),(145843290,1815656),(144873632,1830267)] [rt247,rt247,rt247,rt247,rt247,rt247,rt247,rt247,rt0,rt0,rt0,rt543,rt543,rt543,rt0,rt543,rt543,rt543,rt3,rt543,rt543,(143203592,1855432),(143203592,1855432),(145843290,1815656),(144873632,1830267)],
quote90 11937 135392576966 974743156 170456489 1530393 0 0 0 0 0 0 [rt2,rt2,rt0,rt8,rt2,rt2,rt2,rt884,rt0,rt3,rt3,rt0,rt0,rt1,rt1,rt1,rt3,rt1,rt1,rt1,(110549439,2445966),rt2,rt2,(147197985,1796163),(145800426,1816302)] [rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt1,rt2,rt2,rt544,rt544,rt544,rt2,rt544,rt544,rt544,rt2,rt544,rt544,(145226062,1824956),(145226062,1824956),(147197985,1796163),(145800426,1816302)],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt0,rt1,rt5,rt1,rt1,rt102,rt0,rt62,rt9,rt0,rt11,rt1,rt3,rt5,rt0,rt5,rt3,rt3,rt1,rt1,rt927,rt3,rt2,rt540,rt397] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt1,rt1,rt73,rt73,rt73,rt3,rt73,rt73,rt73,rt0,rt73,rt73,rt398,rt398,rt540,rt397],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt0,rt8,rt1,rt2,rt1,rt991,rt2,rt992,rt0,rt2,rt0,rt2,rt3,rt1,rt1,rt3,rt0,rt0,rt2,rt2,(99628979,2728687),rt2,rt2,(145492637,1820940),(144633738,1833882)] [rt82,rt82,rt82,rt82,rt82,rt82,rt82,rt82,rt2,rt2,rt2,rt545,rt545,rt545,rt2,rt545,rt545,rt545,rt8,rt545,rt545,(142680090,1863320),(142680090,1863320),(145492637,1820940),(144633738,1833882)],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt2,rt8,rt1,rt2,rt2,rt188,rt2,rt123,rt0,rt1,rt0,rt2,rt0,rt2,rt3,rt3,rt0,rt0,rt3,rt1,(103334483,2621203),rt2,rt2,rt816,rt817] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt1,rt2,rt2,rt139,rt139,rt139,rt1,rt139,rt139,rt139,rt2,rt139,rt139,rt818,rt818,rt816,rt817],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt8,rt8,rt1,rt2,rt1,rt188,rt1,rt123,rt0,rt8,rt3,rt2,rt1,rt0,rt0,rt0,rt0,rt0,rt1,rt2,(103334483,2621203),rt2,rt1,rt816,rt817] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt8,rt2,rt2,rt139,rt139,rt139,rt2,rt139,rt139,rt139,rt2,rt139,rt139,rt818,rt818,rt816,rt817],
quote90 11937 122988577743 2224356382 192451227 1348110 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt2,rt188,rt2,rt123,rt0,rt0,rt0,rt2,rt3,rt2,rt0,rt1,rt3,rt0,rt0,rt2,(103334483,2621203),rt2,rt1,rt816,rt817] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt1,rt1,rt2,rt139,rt139,rt139,rt1,rt139,rt139,rt139,rt2,rt139,rt139,rt818,rt818,rt816,rt817]]
private theorem success : checkAll pk2_5_5_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20967710040222704,39438705751160040,34794701710963556,47023372736099480,29627373752625952,43348059891200208,41555056421264400,49033417874037248⟩,⟨20967709324862496,36040525121686256,30370063660966276,41979027270731768,26766591275132528,39243618966803736,35304081690636104,44317257195249032⟩,⟨11991364984287906,28604477916281416,27051585191798376,34380197231074984,24632446597015132,32396425472162184,30474571083069988,36834574414572320⟩,⟨11991357459061506,26884867473532884,27051577666571976,33621614073712932,22833393202694852,31592778028280208,30474563557843588,36176250755032528⟩,⟨9525032889380508,24990381653679920,25682458709254008,32077204811780764,20663516185236384,29918544078423436,29350338174698792,34700804932994140⟩,⟨9525032352902644,24990381117202056,22450973008801444,30659839643682732,19397778910593080,29358525084588352,27026382304927684,33393839432202280⟩,⟨7069647104289135,22112292624233192,22450965115466772,29132172712915000,18517348740161224,27090024720368824,26674419850352532,31972188362748200⟩,⟨7069646344906279,22112291864850336,20528299604686712,28254686942446916,17563372844455690,26675212952974664,25227578069070000,31102981297599504⟩,⟨2102637666986305,21468311661995364,18605626017908784,27183880322910508,13394322532527886,25564195750306708,23056656612191644,29758599376590640⟩,⟨2102637104568425,19286263325491956,18605625455490904,26217315895140320,13394321970110006,24192941867575724,23056656049773764,29003450333677100⟩,⟨2102636934922881,19286263155846412,18605625285845360,26217315725494776,13394321800464462,24192941697930180,23056655880128220,29003450164031556⟩,⟨1842547401887047,17158758428692762,18387465103061576,25274907809356020,13394313653044202,22855961563204640,23056647732707960,28267172248128032⟩,⟨1842545496649351,17158756523455066,15629976914294794,22575847520464784,12538625358831904,22433944610966064,21015421266052364,27110258372830608⟩,⟨1842545090331505,7597391770869848,10115003940918770,16194435477988182,8260193007641036,15384755260562968,14620823074475308,19750965002959728⟩,⟨1580070890,5590383091978895,4440764047916718,10031145559824722,5618473677573902,11275908785755570,10059236145419730,15716671253601398⟩]
private theorem credit : claim92 pk2_5_5_5_0 mn introIndices startCap (flat92 50229462179670592) qs92 = true := by decide +kernel
private theorem amount : price pk2_5_5_5_0 lg 50229462179670592 ≤ 103015763057432991 := by decide +kernel
theorem cert : Cert pk2_5_5_5_0 vx1 103015763057432991 := approve _ lg mn tickets _ success 50229462179670592 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_5_5_5_0 103015763057432991 ≤ 106622409524737690 := by decide +kernel
end pk2_5_5_5_0_v
namespace pk1_14_14_14_0_v
private def lg : Ledger := ⟨vx1,![247967995399,46540120715,176260917,450245449],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![163780746368,25744240805,2484131640,257139819],
vx0,
![851853050415,13836997132,12818290557,0],
![0,0,503124580,0],
![0,127993610709,0,0],
![0,0,0,1477821904],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,948218353412,956874325,722614281],
![30184159717329,0,187591738872,0],
vx0,
![35370075474688,323165713023,0,1672],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883089897,96251993362,18379832061,466973222]
  | some i => match i.val with
    | 1 => ![339162332106,51041096288,8669966989,546762984]
    | 3 => ![693339279801,59411799342,14014070839,259534836]
    | 4 => ![554279382642,53828834459,11911107822,328445965]
    | 5 => ![1073148344069,92916292424,16168998161,534984794]
    | 7 => ![1082221329200,92916292424,16168998161,534984794]
    | 9 => ![1095743515701,93341961280,16669089871,523186242]
    | 10 => ![1073148344069,92916292424,16168998161,534984794]
    | 12 => ![1096516794200,93356523312,16680979599,522782538]
    | 13 => ![1152087060297,92916423982,16578822236,534984794]
    | 15 => ![1267208204385,97613266400,19107785551,456004137]
    | 16 => ![1560530147329,107380076116,23512316856,389635617]
    | 17 => ![1108724527200,93155995470,16360709956,528340588]
    | 18 => ![1165467924200,94919395226,17741501631,490754464]
    | 23 => ![1216365475200,96165842136,18340626491,468510338]
    | 24 => ![1060302598200,92674299710,15985825549,541692724]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(176924507,1476789),(142681042,1863305),rt3,(134033703,1993606),(121181161,2220226),(89355776,3056863),(141629448,1879151),(69940439,3938653),rt0,(249007780,1000914),rt705,rt0,(210698870,1217382),rt5,rt1158,rt6,rt945,rt0,rt1,rt706,rt707,rt2,rt903,rt318,rt142] [rt31,rt31,rt31,rt31,rt31,rt31,rt17,rt17,(135666506,1969003),(135666506,1969003),rt117,rt44,rt44,rt44,rt117,rt44,rt44,rt44,rt117,rt44,rt44,rt319,rt319,rt318,rt142],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt0,rt1,rt0,(215004963,1193050),(194388054,1332059),(143336616,1853427),(208430738,1230199),(102928731,2632972),rt0,rt0,(154617890,1711377),rt8,rt3,rt2,rt0,rt0,(197341264,1307584),(247899752,1007175),rt1,rt946,rt947,rt2,rt1,rt1164,rt1165] [rt819,rt819,rt819,rt819,rt819,rt819,(73780741,3728885),(73780741,3728885),(165645928,1585362),(165645928,1585362),rt175,rt101,rt101,rt101,rt175,rt101,rt101,rt101,rt175,rt101,rt950,rt1166,rt1166,rt1164,rt1165],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [(241747318,1041940),rt3,(237007164,1068724),(183141893,1425262),(165580346,1586112),(122094569,2202677),rt3,(89947480,3036356),rt5,rt3,rt5,rt2,rt5,rt2,rt0,rt1,rt3,rt0,rt3,(65630342,4206473),(34655351,8091655),rt2,(236032104,1074234),(138301080,1929304),(137214085,1945683)] [rt820,rt820,rt820,rt820,rt820,rt820,(64475597,4287246),(64475597,4287246),(153875161,1719864),(153875161,1719864),(121370086,2216596),rt679,rt679,rt679,(121370086,2216596),rt679,rt679,rt679,(121370086,2216596),rt679,(56830097,4882705),(138301151,1929303),(138301151,1929303),(138301080,1929304),(137214085,1945683)],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt1,rt3,rt5,rt3,rt6,(163323151,1611904),rt0,rt9,rt3,rt3,(164817204,1594832),rt3,rt5,rt1,rt5,rt9,rt54,rt6,rt11,(75234177,3652877),(39819698,7025024),rt2,rt1,rt821,rt1167] [rt20,rt20,rt20,rt20,rt20,rt20,rt822,rt822,(176805664,1477774),(176805664,1477774),(139456677,1911891),rt155,rt155,rt155,(139456677,1911891),rt155,rt155,rt155,(139456677,1911891),rt155,(65298928,4229247),rt823,rt823,rt821,rt1167],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt1,rt1,rt3,rt1,rt0,(163323151,1611904),rt3,(115142724,2336379),rt3,rt0,rt3,rt2,rt3,rt1,rt0,rt0,rt0,rt3,rt3,(75234177,3652877),(39992658,6993945),rt8,(240483172,1049083),rt821,(137784297,1937091)] [rt20,rt20,rt20,rt20,rt20,rt20,rt822,rt822,rt0,rt3,(140062419,1902764),rt155,rt155,rt155,(140062419,1902764),rt155,rt155,rt155,(140062419,1902764),rt155,(65582559,4209449),rt823,rt823,rt821,(137784297,1937091)],
quote90 11937 93341173266 5754526058 133627255 1999731 0 0 0 0 0 0 [rt2,rt0,rt0,rt3,rt0,(168374576,1554183),rt0,(118229706,2276929),rt1,rt1,(167394993,1565376),rt1,rt0,rt3,rt1,rt0,(213648883,1200713),rt3,rt2,(76410862,3597026),(40250443,6947624),rt8,rt1,(141228698,1885190),(137811837,1936676)] [rt824,rt824,rt824,rt824,rt824,rt824,(84091616,3256999),(84091616,3256999),rt5,rt0,(140965234,1889160),rt546,rt546,rt546,(140965234,1889160),rt546,rt546,rt546,(140965234,1889160),rt546,rt546,(141228768,1885189),(141228768,1885189),(141228698,1885190),(137811837,1936676)],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt9,rt0,rt1,rt3,rt0,rt6,rt0,(115142724,2336379),rt0,rt6,(164817204,1594832),rt3,rt1,rt1,rt3,rt1,rt1,rt0,rt3,(75234177,3652877),(39819698,7025024),rt0,(240483172,1049083),rt821,rt1167] [rt20,rt20,rt20,rt20,rt20,rt20,rt822,rt822,rt0,rt0,rt9,rt155,rt155,rt155,rt9,rt155,rt155,rt155,rt6,rt155,(65298928,4229247),rt823,rt823,rt821,rt1167],
quote90 11937 93355737041 5603345424 133721533 1998310 0 0 0 0 0 0 [rt0,rt3,rt0,rt0,rt1,(168494682,1552810),rt0,(118303104,2275519),rt3,rt1,(167456284,1564676),rt3,rt2,rt0,rt0,rt1,rt0,rt2,rt3,(76438839,3595698),(40265181,6944976),rt2,(241041494,1045928),(141236295,1885075),(137813412,1936652)] [rt825,rt825,rt825,rt825,rt825,rt825,(84143230,3254893),(84143230,3254893),rt0,(178783677,1461381),(141016848,1888382),rt547,rt547,rt547,(141016848,1888382),rt547,rt547,rt547,(141016848,1888382),rt547,rt547,(141236366,1885074),(141236366,1885074),(141236295,1885075),(137813412,1936652)],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt5,rt6,rt11,rt9,rt3,rt384,rt3,(117672499,2287635),rt6,rt0,rt5,rt6,rt0,rt6,rt1,rt3,rt6,rt1,rt0,(76198468,3607107),(41324554,6764370),rt1,rt0,(141171019,1886059),rt142] [rt20,rt20,rt20,rt20,rt20,rt20,(84349284,3246484),(84349284,3246484),rt5,rt6,(143293598,1854075),rt680,rt680,rt680,(143293598,1854075),rt680,rt680,rt680,rt5,rt680,(67766688,4073417),(141171089,1886058),(141171089,1886058),(141171019,1886059),rt142],
quote90 11937 97612480889 5387101324 154537584 1712295 0 0 0 0 0 0 [rt11,rt54,rt6,rt5,rt3,rt3,rt1,rt6,rt1,rt0,rt0,rt0,rt5,rt0,rt5,rt0,rt6,rt5,rt9,(82148969,3336279),(43519177,6415784),rt8,rt1,(142786970,1861709),(138161052,1931414)] [rt826,rt826,rt826,rt826,rt826,rt826,(95539386,2847311),(95539386,2847311),rt0,rt3,(152413004,1736572),rt681,rt681,rt681,(152413004,1736572),rt681,rt681,rt681,(152413004,1736572),rt681,(71365573,3860808),(142787040,1861708),(142787040,1861708),(142786970,1861709),(138161052,1931414)],
quote90 11937 107379293553 2645604853 190308552 1365868 0 0 0 0 0 0 [rt0,rt0,rt2,rt2,rt2,rt3,rt2,(160471848,1644485),rt3,rt5,rt0,rt2,rt1,rt2,rt5,rt0,rt1,rt0,rt3,(92512572,2947458),(49110948,5670882),rt8,rt1,(145601367,1819301),(138758449,1922412)] [rt827,rt827,rt827,rt827,rt827,rt827,(115028463,2339105),(115028463,2339105),rt1,rt0,(171996523,1517630),rt682,rt682,rt682,(171996523,1517630),rt682,rt682,rt682,(171996523,1517630),rt682,(80535323,3402132),(145601437,1819300),(145601437,1819300),(145601367,1819301),(138758449,1922412)],
quote90 11937 93155213694 6104213960 135210282 1975877 0 0 0 0 0 0 [rt3,rt6,rt1,rt5,rt6,(165259632,1589776),rt5,(116326129,2313501),rt6,rt1,rt9,rt0,rt3,rt0,rt3,rt6,rt0,rt0,rt0,(75685263,3631466),(40497904,6903158),rt1,(240692236,1047902),(141031650,1888159),(137838275,1936278)] [rt828,rt828,rt828,rt828,rt828,rt828,(83384186,3285869),(83384186,3285869),rt11,rt5,(141831894,1876101),rt683,rt683,rt683,(141831894,1876101),rt683,rt683,rt683,(141831894,1876101),rt683,(66411094,4157846),(141031721,1888158),(141031721,1888158),(141031650,1888159),(137838275,1936278)],
quote90 11937 94918602333 6022345281 142130209 1871606 0 0 0 0 0 0 [rt5,rt3,rt3,rt1,rt3,rt0,rt2,(124849534,2149749),rt0,rt1,rt0,rt3,rt1,rt1,rt2,rt5,rt0,rt0,rt2,(78934184,3477256),(41579638,6721897),rt2,(242198006,1039393),(141913945,1874864),(137953842,1934536)] [rt829,rt829,rt829,rt829,rt829,rt829,(88746725,3077971),(88746725,3077971),rt3,rt3,(145620343,1819015),rt548,rt548,rt548,(145620343,1819015),rt548,rt548,rt548,(145620343,1819015),rt548,rt548,(141914016,1874863),(141914016,1874863),(141913945,1874864),(137953842,1934536)],
quote90 11937 96165051186 3771080026 148337226 1783145 0 0 0 0 0 0 [rt2,rt3,rt2,rt2,rt1,rt0,rt2,(128547836,2078697),rt0,rt3,rt3,rt2,rt3,rt2,rt0,rt0,rt0,rt0,rt1,(80343890,3410344),(42549928,6564876),rt2,(242851360,1035701),(142296772,1869096),(138057503,1932974)] [rt830,rt830,rt830,rt830,rt830,rt830,(92144879,2960201),(92144879,2960201),rt3,rt0,(149018497,1775361),rt684,rt684,rt684,(149018497,1775361),rt684,rt684,rt684,(149018497,1775361),rt684,(69776136,3948264),(142296843,1869095),(142296843,1869095),(142296772,1869096),(138057503,1932974)],
quote90 11937 92673507035 2986809542 129305171 2064857 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt1,rt5,rt0,(114012029,2363355),rt1,rt1,(163873016,1605621),rt2,rt0,rt5,rt1,rt1,rt0,rt0,rt3,(74803182,3673335),(39574808,7069028),rt2,(240283420,1050212),(140792107,1891769),(137739656,1937764)] [rt831,rt831,rt831,rt831,rt831,rt831,(81725407,3353564),(81725407,3353564),rt5,rt0,(138599025,1924815),rt685,rt685,rt685,(138599025,1924815),rt685,rt685,rt685,(138599025,1924815),rt685,(64897342,4257537),(140792178,1891767),(140792178,1891767),(140792107,1891769),(137739656,1937764)],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt0,rt1,rt2,rt3,(251778468,987621),rt0,rt3,(128789843,2074047),rt3,rt3,rt0,rt2,rt0,rt0,rt0,rt3,rt3,rt5,rt5,(80436137,3406179),(42616990,6554560),rt2,(242894113,1035460),(142321824,1868718),(138064667,1932866)] [rt832,rt832,rt832,rt832,rt832,rt832,(92318353,2954189),(92318353,2954189),rt3,(189226076,1374839),(149253362,1772677),rt686,rt686,rt686,(149253362,1772677),rt686,rt686,rt686,(149253362,1772677),rt686,(69886109,3941620),(142321894,1868717),(142321894,1868717),(142321824,1868718),(138064667,1932866)]]
private theorem success : checkAll pk1_14_14_14_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541514360537650,34012510071474976,29368506031278488,41597177056414416,24201178072940888,37921864211515136,36128860741579328,43607222194352176⟩,⟨15541513660417386,30614329457241144,24943867996521156,36552831606286640,21340395610687408,33817423302358620,29877886026190988,38891061530803920⟩,⟨11210368975898214,23624105854950120,21625389843491092,28954001882767692,19330116382541496,26970230123854904,25048375734762792,31408379066265040⟩,⟨11210368455326494,22339174674967764,21625389322919372,28195425730060328,18926064466213148,26179410812515656,25048375214191072,30750062411379928⟩,⟨9013099561801642,20923571287603276,20678567430609776,26774601935112300,17382723690077426,24814608651490640,24067788550394100,29303917959884212⟩,⟨9013099391780370,20923571117582004,18345473686826876,25604395635589224,16431629869115724,24372445144663984,22232445667231924,28087685440389336⟩,⟨6688227310573022,18707047805372548,18345473139732972,24253519479196496,15522008206739346,22572544807337904,21933447275491476,26786916250875132⟩,⟨6688226555950494,18707047050750020,16888316656465450,23560209765345976,14785859044102958,22250419302551596,20778374972207476,26035126624105080⟩,⟨1788364778316606,17631672270540932,15431148268351868,22703015091480300,11539275325120906,21276039126660804,18973285018522132,24886434835262836⟩,⟨1788364586328930,15846510670978686,15431148076364192,21883649623647168,11539275133133230,20178938788020748,18973284826534456,24220164241388884⟩,⟨1788364405672590,15846510490322346,15431147895707852,21883649442990828,11539274952476890,20178938607364408,18973284645878116,24220164060732544⟩,⟨1788362677345670,14105976389610220,15431146167380932,21084766570714584,11539273224149970,19109264236051416,18973282917551196,23570548690566504⟩,⟨1788359953577442,14105973665841992,13157346195273494,19921632150095628,10816980830248090,18738647597731988,17395246549849976,22611786231222292⟩,⟨1788359393063342,9062892128929724,8609751138080973,13916474255549284,7205531919065730,12922370411455490,12302264276129464,16656845379808426⟩,⟨1532818948,4824751231842866,3816175567905969,8640925266929887,4790483912189217,9666991216232784,8606657947276239,13483165251319804⟩]
private theorem credit : claim92 pk1_14_14_14_0 mn introIndices startCap (flat92 44803267530004496) qs92 = true := by decide +kernel
private theorem amount : price pk1_14_14_14_0 lg 44803267530004496 ≤ 83851651836637212 := by decide +kernel
theorem cert : Cert pk1_14_14_14_0 vx1 83851651836637212 := approve _ lg mn tickets _ success 44803267530004496 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_14_14_14_0 83851651836637212 ≤ 87553159964999208 := by decide +kernel
end pk1_14_14_14_0_v
namespace p_8_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx58,
vx0,
![3119939813602,22110490719,23198831810,0],
![0,135957015837,14069842240,0],
vx0,
![0,0,0,540312366],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,912190204434,172218151935,0],
![28067405043427,0,0,1666051223],
![0,332894583873,0,0],
![16887299965207,0,0,1268],
![20190371146895,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2548210852260,128838188227,18721401214,458202670]
  | some i => match i.val with
    | 1 => ![339162335914,51041092931,8669967154,546762873]
    | 3 => ![805804793801,56824507411,12098328144,288942867]
    | 4 => ![1471964133801,52578385776,19235937922,354778694]
    | 5 => vx33
    | 7 => vx33
    | 9 => ![2235330073569,131018776684,22936502224,526192484]
    | 10 => vx33
    | 12 => ![2288601476260,131842626685,17852061373,512628528]
    | 13 => ![2094334871260,131217734240,16578822280,562667710]
    | 15 => ![2454535927355,134408957975,20667996710,477028172]
    | 16 => ![3350924657260,144349031782,24618836065,390813770]
    | 17 => vx33
    | 18 => ![2336239452857,132463659179,18244217030,502237956]
    | 23 => ![2454321341260,132139137471,18039292800,477073918]
    | 24 => ![2454321341260,132139137471,18039292800,477073918]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1168,rt646,rt0,rt754,rt647,rt648,rt0,(94017022,2895318),rt3,rt0,rt3,rt0,rt2,rt0,rt0,rt0,rt1,rt2,rt8,(123528048,2175137),(99716713,2726142),rt1,rt182,rt67,rt60] [rt16,rt16,rt16,rt16,rt16,rt16,rt1169,rt1169,(215896480,1188013),(215896480,1188013),(168147740,1556775),rt549,rt549,rt549,(168147740,1556775),rt549,rt549,rt549,(168147740,1556775),rt549,rt549,rt390,rt390,rt67,rt60],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt0,(206338188,1242023),rt3,rt1170,(175246134,1490698),rt1171,(233239037,1090017),(115179742,2335526),rt0,rt0,rt1,rt0,rt3,rt1,rt3,rt8,rt3,rt3,rt5,(131594779,2030357),(108612592,2492176),rt1,(248795925,1002111),rt1172,rt550] [rt140,rt140,rt140,rt140,rt140,rt140,rt1173,rt1173,(235156933,1079179),(235156933,1079179),(183148456,1425207),rt551,rt551,rt551,(183148456,1425207),rt551,rt551,rt551,(183148456,1425207),rt551,rt551,rt1174,rt1174,rt1172,rt550],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt2,rt2,rt1,rt0,rt0,rt755,rt1,(159239064,1658572),rt0,rt0,rt2,rt0,rt1,rt0,rt1,rt1,rt1,rt2,rt2,(148389156,1782552),(121311987,2217712),rt2,rt2,rt833,rt399] [rt97,rt97,rt97,rt97,rt97,rt97,rt834,rt834,(262652370,949389),rt2,(204562865,1252055),rt552,rt552,rt552,(204562865,1252055),rt552,rt552,rt552,(204562865,1252055),rt552,rt552,rt835,rt835,rt833,rt399],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt5,rt1,rt6,rt5,rt6,rt3,rt1,rt323,rt5,rt1,rt0,rt3,rt6,rt1,rt3,rt11,rt9,rt3,rt6,rt1175,rt6,rt1,rt2,rt249,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,rt43,rt43,rt3,rt1,rt0,rt52,rt52,rt52,rt3,rt52,rt52,rt52,rt332,rt52,rt52,rt250,rt250,rt249,rt38],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt1,rt3,rt1,rt0,rt0,rt3,rt3,rt323,rt0,rt0,rt1,rt1,rt1,rt2,rt1,rt1,rt2,rt1,rt2,rt1175,rt1176,rt8,rt1,rt249,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,rt43,rt43,rt1177,rt1177,rt332,rt52,rt52,rt52,rt332,rt52,rt52,rt52,rt332,rt52,rt52,rt250,rt250,rt249,rt38],
quote90 11937 131017954360 4380570893 194377067 1332150 0 0 0 0 0 0 [rt0,rt2,rt0,rt3,rt0,rt0,rt1,(177794133,1469582),rt3,rt2,rt8,rt2,rt3,rt1,rt1,rt0,rt2,rt3,rt2,(155461911,1701733),(118030998,2280747),rt1,rt2,(152261435,1738304),(145288207,1824020)] [rt836,rt836,rt836,rt836,rt836,rt836,(98736474,2754575),(98736474,2754575),rt2,rt2,(199030284,1293586),rt553,rt553,rt553,(199030284,1293586),rt553,rt553,rt553,(199030284,1293586),rt553,rt553,(152261506,1738303),(152261506,1738303),(152261435,1738304),(145288207,1824020)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt6,rt0,rt0,rt3,rt3,rt291,rt1,rt323,rt1,rt5,rt0,rt3,rt5,rt1,rt0,rt0,rt0,rt5,rt5,rt1175,rt1176,rt1,rt2,rt249,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,rt43,rt43,rt1177,rt1177,rt332,rt52,rt52,rt52,rt332,rt52,rt52,rt52,rt332,rt52,rt52,rt250,rt250,rt249,rt38],
quote90 11937 131841835283 4140726657 151288585 1749421 0 0 0 0 0 0 [rt1,rt1,rt0,rt3,rt1,rt0,rt5,(146408695,1807136),rt0,rt0,rt0,rt1,rt1,rt3,rt1,rt1,rt0,rt2,rt0,(143498521,1850987),(119046541,2261236),rt2,rt1,(149012591,1775428),(145396703,1822385)] [rt837,rt837,rt837,rt837,rt837,rt837,(100448938,2704902),(100448938,2704902),rt2,rt2,(200742747,1279394),rt554,rt554,rt554,(200742747,1279394),rt554,rt554,rt554,(200742747,1279394),rt554,rt554,(149012662,1775427),(149012662,1775427),(149012591,1775428),(145396703,1822385)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt2,rt1,rt9,rt9,rt9,rt384,rt6,(138549191,1925565),rt5,rt5,rt0,rt9,rt1,rt11,rt0,rt5,rt1,rt0,rt0,(140502663,1896130),rt1176,rt0,rt3,rt1178,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,rt43,rt43,rt0,rt5,rt3,rt52,rt52,rt52,rt332,rt52,rt52,rt52,rt0,rt52,rt52,rt1179,rt1179,rt1178,rt38],
quote90 11937 134408137525 3969128793 175152444 1491475 0 0 0 0 0 0 [rt11,rt6,rt5,rt9,rt0,rt3,rt5,(163791012,1606558),rt0,rt1,rt0,rt0,rt9,rt1,rt5,rt0,rt5,rt5,rt6,(150124251,1762725),(122209850,2200463),rt1,rt2,rt1180,rt487] [rt136,rt136,rt136,rt136,rt136,rt136,rt488,rt488,rt0,rt0,rt0,rt555,rt555,rt555,rt0,rt555,rt555,rt555,rt3,rt555,rt555,(150811982,1754867),(150811982,1754867),rt1180,rt487],
quote90 11937 144348205017 440581713 170456489 1530393 0 0 0 0 0 0 [rt1,rt2,rt3,rt3,rt2,rt1141,rt0,(188178907,1383517),rt3,rt3,rt3,rt0,rt2,rt5,rt3,rt3,rt2,rt2,rt1,(159420343,1656501),(139298240,1914279),rt2,rt2,rt1181,rt489] [rt96,rt96,rt96,rt96,rt96,rt96,rt385,rt385,rt2,rt2,(234892263,1080675),rt687,rt687,rt687,rt1,rt687,rt687,rt687,(234892263,1080675),rt687,(145044037,1827699),rt1182,rt1182,rt1181,rt489],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt1,rt0,rt1,rt9,rt9,rt3,rt3,rt323,rt9,rt5,rt5,rt3,rt3,rt5,rt0,rt9,rt3,rt5,rt1,rt1175,rt1176,rt1,rt420,rt249,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,rt43,rt43,rt0,rt0,rt332,rt52,rt52,rt52,rt332,rt52,rt52,rt52,rt332,rt52,rt52,rt250,rt250,rt249,rt38],
quote90 11937 132462854582 4775882372 154611936 1711445 0 0 0 0 0 0 [rt0,rt0,rt0,rt5,rt0,(184284956,1415789),rt2,(148829408,1777521),rt1,rt2,rt1,rt0,rt0,rt1,rt1,rt0,rt2,rt1,rt1,(144421240,1837084),(119954694,2243789),rt2,rt2,(149263170,1772565),(145493725,1820923)] [rt838,rt838,rt838,rt838,rt838,rt838,(101980315,2660483),(101980315,2660483),rt2,rt2,(202274124,1266702),rt688,rt688,rt688,(202274124,1266702),rt688,rt688,rt688,(202274124,1266702),rt688,(124902605,2148729),(149263241,1772564),(149263241,1772564),(149263170,1772565),(145493725,1820923)],
quote90 11937 132138335906 1788343713 152875292 1731290 0 0 0 0 0 0 [rt2,rt2,rt5,rt3,(247113556,1011617),rt771,rt0,rt322,rt3,rt1,rt0,rt0,rt3,rt0,rt3,rt0,rt0,rt8,rt0,(143939065,1844349),(122205758,2200541),rt1,rt2,rt556,rt137] [rt22,rt22,rt22,rt22,rt22,rt22,rt138,rt138,(264587473,942585),rt1,rt1,rt296,rt296,rt296,rt928,rt296,rt296,rt296,rt928,rt296,(127246522,2103698),rt557,rt557,rt556,rt137],
quote90 11937 132138335906 415629200 152875292 1731290 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt1,rt771,(298818060,822233),rt322,rt3,rt3,rt2,rt1,rt3,rt1,rt0,rt0,rt0,rt0,rt3,(143939065,1844349),(122205758,2200541),rt2,rt2,rt556,rt137] [rt22,rt22,rt22,rt22,rt22,rt22,rt138,rt138,rt1,rt2,rt928,rt296,rt296,rt296,rt928,rt296,rt296,rt296,rt928,rt296,(127246522,2103698),rt557,rt557,rt556,rt137],
quote90 11937 128837357178 4669186324 158655872 1665236 0 0 0 0 0 0 [rt0,(301958031,811193),rt0,rt0,rt1,rt914,rt3,(151774991,1743863),rt3,rt0,rt2,rt0,rt2,rt1,rt0,rt0,rt1,rt1,rt2,(145544026,1820165),(123995630,2166154),rt2,rt2,rt1183,rt558] [rt78,rt78,rt78,rt78,rt78,rt78,rt773,rt773,rt1,rt2,(209088170,1226484),rt52,rt52,rt52,(209088170,1226484),rt52,rt52,rt52,(209088170,1226484),rt52,(129110222,2067892),rt1184,rt1184,rt1183,rt558]]
private theorem success : checkAll p_8_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33180856619889536,51651852330826864,47007848290630376,59236519315766296,41840520332292776,55561206470867032,53768203000931216,61246564453704072⟩,⟨33180855070230232,48253670867053992,42583209406334000,54192173016099488,38979737020500256,51456764712171464,47517227436003832,56530402940616752⟩,⟨25097054821640700,35977415843712652,39264729810208560,46593341849485160,33706241285020148,43580003265439032,42687715701480264,49047719032982504⟩,⟨19492226907774184,34851200905723880,39264727679767584,45834764086908536,32055891822467132,42557980158077504,42687713571039288,48389400768228144⟩,⟨16558068356116276,32745604007391640,37467225345956832,43898903833580776,29304731964584688,40372648600988072,41287104842071936,46754046961344160⟩,⟨16072706182143208,32258983409902280,33285390540439984,41668240460794216,27856244056073632,39505935580530640,38253668186459184,45044863492982160⟩,⟨13904992817095160,29246736741629008,33285388288991832,40108201116544712,26949815814323140,36715541049613120,37871490731471096,43498503714620912⟩,⟨13904992414565520,29246736339099368,30862838452475104,38750517667150608,25862746828691164,36093140288084800,36035994088312728,42325623369647408⟩,⟨8243852088416550,26974035791678344,28440286532020112,37195530853337840,20971323404020392,34396357334898856,33354422342335916,40540842237058304⟩,⟨8243851939780682,24863592408872132,28440286383384244,36209024302299976,20971323255384524,32883677306727388,33354422193700048,39731104635495968⟩,⟨8243851697448194,24863592166539644,28440286141051756,36209024059967488,20971323013052036,32883677064394900,33354421951367560,39731104393163480⟩,⟨7161511357822089,22805907726644072,28440283854472268,35247178031046052,20856237289955372,31408811895268200,33354419664788072,38941608089980688⟩,⟨7161509273982177,22805905642804160,24893819687857328,33016463174399760,19841811062994476,30771557650789464,30798974777936384,37351880042043048⟩,⟨7161509052926305,13521259912987342,17800895301251394,24374841591943580,14769690126333686,22338327298556668,22970023563042808,28541979497480256⟩,⟨7824715528,5743978012609552,8663403363567280,14407373551461302,9134926646009992,14931616299621264,17798322184861744,23595011838473016⟩]
private theorem credit : claim92 p_8_0_0_0_0 mn introIndices startCap (flat92 62442608662775760) qs92 = true := by decide +kernel
private theorem amount : price p_8_0_0_0_0 lg 62442608662775760 ≤ 118881139740758278 := by decide +kernel
theorem cert : Cert p_8_0_0_0_0 vx1 118881139740758278 := approve _ lg mn tickets _ success 62442608662775760 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_8_0_0_0_0 118881139740758278 ≤ 123096563368824495 := by decide +kernel
end p_8_0_0_0_0_v
namespace p_4_4_4_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,3318484943,177526752],
vx0,
![3312151992938,49257883073,21015469770,0],
![0,209264412461,0,0],
![0,0,31717455865,0],
![0,0,159301571123,887529565],
vx0,
vx0,
vx0,
vx0,
![0,0,0,1326372243],
vx0,
vx0,
vx0,
![0,834807662449,0,0],
![26876882703800,0,0,0],
vx0,
![16769411498910,345628957098,0,0],
vx5] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2548210852261,128838154280,18721401239,458202551]
  | some i => match i.val with
    | 1 => ![339162328663,51041092931,8669967153,546762875]
    | 3 => ![805804793802,56824507411,12098327633,302582531]
    | 4 => ![1471964133802,52578385776,19235937716,354778694]
    | 5 => ![2094334906202,131217734240,15585486210,562667898]
    | 7 => ![2094334906202,131217734240,15585486078,562667898]
    | 9 => ![2225660953262,130013811232,23814706287,528654402]
    | 10 => ![2094334906202,131217734240,15585486078,562667898]
    | 12 => ![2231140300082,129966842760,22710698171,527259238]
    | 13 => ![2094334906202,131217734240,16578821642,562667898]
    | 15 => ![2454541800261,128957151112,20313379817,477026926]
    | 16 => ![3322123088261,133834100785,24407234369,388448936]
    | 17 => ![2094334906202,131217734240,15954821715,562667898]
    | 18 => ![2338859582972,129295071732,18083290941,501679748]
    | 23 => ![2454321341261,128957795472,18031607122,477073918]
    | 24 => ![2449248853262,128972614068,17994340305,478154912]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1168,rt646,rt1129,rt5,rt647,rt648,(158538645,1666576),(78290660,3507801),rt0,rt1,rt0,rt1,rt0,rt8,rt1,rt3,rt3,rt3,rt3,(237805261,1064215),(87440671,3123235),rt1,rt182,rt67,rt60] [rt16,rt16,rt16,rt16,rt16,rt16,(56119823,4945404),(56119823,4945404),(189317644,1374080),(189317644,1374080),rt2,rt248,rt248,rt248,rt2,rt248,rt248,rt248,rt1,rt248,rt248,rt100,rt100,rt67,rt60],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt1,(206338188,1242023),rt1,rt1170,(175246134,1490698),rt1171,rt0,(99453379,2733780),rt1,rt3,rt5,rt8,rt1,rt1,rt1,rt1,rt3,rt0,rt5,rt1,(96336551,2824188),rt2,(248795925,1002111),rt1185,rt550] [rt140,rt140,rt140,rt140,rt140,rt140,(71289560,3864960),(71289560,3864960),(208578097,1229366),(208578097,1229366),rt2,rt559,rt559,rt559,rt8,rt559,rt559,rt559,rt8,rt559,rt559,rt1186,rt1186,rt1185,rt550],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt2,rt1,rt0,rt3,rt1,rt755,rt1,(143512701,1850774),rt1,rt0,rt1,rt1,rt0,rt8,rt0,rt0,rt1,rt0,rt3,rt2,(109035945,2482075),rt0,rt1,rt839,rt399] [rt97,rt97,rt97,rt97,rt97,rt97,(102871906,2634621),(102871906,2634621),rt1,rt1,rt0,rt560,rt560,rt560,rt2,rt560,rt560,rt560,rt8,rt560,rt560,rt840,rt840,rt839,rt399],
quote90 11937 131216935897 4503240457 132080320 2023040 0 0 0 0 0 0 [rt3,rt0,rt3,rt6,rt9,(157429090,1679254),rt0,(116691127,2306489),rt3,rt1,rt0,rt1,rt11,rt0,rt6,rt5,rt0,rt9,rt6,rt3,rt929,rt8,(251841198,987400),rt71,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,rt841,rt841,rt0,rt0,rt1,rt74,rt74,rt74,rt3,rt74,rt74,rt74,rt2,rt74,rt74,rt61,rt61,rt71,rt38],
quote90 11937 131216935897 4788317419 132080320 2023040 0 0 0 0 0 0 [rt0,rt1,rt0,rt1,rt0,rt5,rt0,(116691127,2306489),rt0,rt0,rt0,rt2,rt0,rt0,rt1,rt3,rt5,rt0,rt3,rt2,rt929,rt2,rt2,rt71,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,rt841,rt841,(223150355,1147024),rt1,rt1,rt74,rt74,rt74,rt1,rt74,rt74,rt74,rt2,rt74,rt74,rt61,rt61,rt71,rt38],
quote90 11937 130013023513 4417217599 201819474 1270470 0 0 0 0 0 0 [rt3,rt2,rt1,rt1,rt0,rt0,rt1,(167488783,1564304),rt0,rt0,rt3,rt1,rt0,rt3,rt1,rt1,rt1,rt3,rt1,rt2,(105570627,2564751),rt1,rt2,(146420490,1806958),(145268514,1824317)] [rt842,rt842,rt842,rt842,rt842,rt842,(120058301,2241798),(120058301,2241798),(228570779,1116395),(228570779,1116395),rt1,rt561,rt561,rt561,rt2,rt561,rt561,rt561,rt3,rt561,rt561,(144065313,1842447),(144065313,1842447),(146420490,1806958),(145268514,1824317)],
quote90 11937 131216935897 4907401961 132080320 2023040 0 0 0 0 0 0 [rt6,rt0,rt0,rt3,rt0,(157429090,1679254),rt0,(116691127,2306489),rt0,rt3,rt0,rt6,rt0,rt1,rt5,rt1,rt1,rt3,rt0,rt1,rt929,rt0,rt1,rt71,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,rt841,rt841,rt3,rt0,rt6,rt74,rt74,rt74,rt6,rt74,rt74,rt74,rt5,rt74,rt74,rt61,rt61,rt71,rt38],
quote90 11937 129966057073 4212013396 192463473 1348009 0 0 0 0 0 0 [rt3,rt2,rt1,rt3,rt1,rt1,rt1,(160673918,1642176),rt1,rt5,rt1,rt0,rt1,rt0,rt1,rt0,rt3,rt2,rt1,rt3,(105675083,2562259),rt1,(259611331,960081),(146436802,1806713),(145279674,1824148)] [rt843,rt843,rt843,rt843,rt843,rt843,rt6,rt6,(228796936,1115117),(228796936,1115117),rt0,rt562,rt562,rt562,rt0,rt562,rt562,rt562,rt0,rt562,rt562,(144089665,1842080),(144089665,1842080),(146436802,1806713),(145279674,1824148)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt1,rt1,rt11,rt9,rt0,rt3,rt5,(122822828,2188686),rt6,rt6,rt3,rt5,rt3,rt6,rt1,rt3,rt6,rt5,rt3,rt3,rt929,rt0,rt0,rt71,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,(88041112,3102426),(88041112,3102426),rt5,rt6,rt0,rt74,rt74,rt74,rt0,rt74,rt74,rt74,rt0,rt74,rt74,rt61,rt61,rt71,rt38],
quote90 11937 128956367274 4179220450 172147215 1516381 0 0 0 0 0 0 [rt3,rt11,rt5,rt5,rt0,rt5,rt0,(145875656,1815168),rt1,rt1,rt0,rt0,rt5,rt0,rt54,rt3,rt6,rt6,rt5,rt3,(109933920,2460651),rt1,rt1,(147101865,1797261),(145734667,1817293)] [rt844,rt844,rt844,rt844,rt844,rt844,(104565706,2588727),(104565706,2588727),rt1,rt3,rt3,rt563,rt563,rt563,rt0,rt563,rt563,rt563,rt3,rt563,rt563,(145082561,1827119),(145082561,1827119),(147101865,1797261),(145734667,1817293)],
quote90 11937 133833183142 1067753724 206840897 1239182 0 0 0 0 0 0 [rt2,rt1,rt0,rt0,rt2,(246537658,1014871),rt1,(171146363,1524676),rt0,rt1,rt0,rt2,rt0,rt8,rt3,rt1,rt1,rt3,rt3,rt2,(126473137,2118556),rt8,(261461425,953576),(149684644,1767749),(147501635,1792693)] [rt845,rt845,rt845,rt845,rt845,rt845,(122680106,2191428),(122680106,2191428),rt2,rt2,rt8,rt564,rt564,rt564,rt1,rt564,rt564,rt564,rt2,rt564,rt564,(148938477,1776275),(148938477,1776275),(149684644,1767749),(147501635,1792693)],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt0,rt0,rt3,rt6,rt3,rt291,rt3,(118970976,2262688),rt3,rt0,rt9,rt0,rt5,rt1,rt0,rt9,rt1,rt0,rt1,rt3,rt929,rt5,rt420,rt71,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,(85280050,3208499),(85280050,3208499),rt0,rt3,rt3,rt74,rt74,rt74,rt0,rt74,rt74,rt74,rt3,rt74,rt74,rt61,rt61,rt71,rt38],
quote90 11937 129294270435 4881078837 153248157 1727029 0 0 0 0 0 0 [rt3,rt3,rt1,rt1,rt3,rt0,rt2,(132109676,2022598),rt0,rt1,rt3,rt5,rt0,rt3,rt2,rt5,rt0,rt2,rt1,rt2,(107728600,2513266),rt8,(254565085,977823),(146757481,1801880),(145499061,1820843)] [rt846,rt846,rt846,rt846,rt846,rt846,rt11,rt11,(233243002,1089994),(233243002,1089994),rt1,rt565,rt565,rt565,rt8,rt565,rt565,rt565,rt1,rt565,rt565,(144568418,1834866),(144568418,1834866),(146757481,1801880),(145499061,1820843)],
quote90 11937 128957011321 1963688495 152810159 1732034 0 0 0 0 0 0 [rt1,rt1,rt3,rt0,rt1144,rt490,rt1,(131790640,2027405),rt0,rt3,rt1,rt2,rt1,rt2,rt3,rt3,rt5,rt3,rt0,rt2,(109929717,2460752),rt8,rt1,rt244,rt137] [rt22,rt22,rt22,rt22,rt22,rt22,(94469366,2879641),(94469366,2879641),(238008637,1063066),rt1,rt8,rt566,rt566,rt566,rt2,rt566,rt566,rt566,rt1,rt566,rt566,rt272,rt272,rt244,rt137],
quote90 11937 128971827798 621930953 152494338 1735643 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt0,(181760951,1436706),rt2,(131560598,2030872),rt1,rt2,rt1,rt8,rt5,rt0,rt1,rt3,rt5,rt1,rt0,rt1,(109833017,2463059),rt2,rt1,rt1187,rt1188] [rt328,rt328,rt328,rt328,rt328,rt328,(94304469,2885356),(94304469,2885356),(237799273,1064249),rt1,rt2,rt567,rt567,rt567,rt1,rt567,rt567,rt567,rt1,rt567,rt567,rt1189,rt1189,rt1187,rt1188],
quote90 11937 128837357178 4669186324 158655872 1665236 0 0 0 0 0 0 [rt2,rt2,rt0,rt0,rt0,rt914,rt1,(136048628,1963245),rt5,rt1,rt0,rt2,rt0,rt2,rt3,rt5,rt0,rt1,rt3,rt2,(111719588,2418049),rt2,rt2,rt1190,rt558] [rt78,rt78,rt78,rt78,rt78,rt78,(97521553,2789816),(97521553,2789816),(241883885,1041168),(241883885,1041168),rt2,rt568,rt568,rt568,rt8,rt568,rt568,rt568,rt2,rt568,rt568,rt1191,rt1191,rt1190,rt558]]
private theorem success : checkAll p_4_4_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33166399882397324,51637395593334656,46993391553138160,59222062578274080,41826063594800560,55546749733374824,53753746263439008,61232107716211856⟩,⟨33166398504084908,48239214300908664,42568752840188672,54177716449954160,38965280454354928,51442308146026144,47502770869858512,56515946374471432⟩,⟨19601926644568176,36603722790013416,39250274529394848,46578886568671440,33691786004206428,43565547984625312,42673260420666544,49033263752168784⟩,⟨19601924158095744,34843885263924716,39250272042922416,45820308450063360,32048172866236440,42543524521232328,42673257934194112,48374945131382968⟩,⟨16675560840258006,32739718470371532,37464056003372872,43886450066537488,29297808594640960,40361209477373280,41274350503034720,46739865251297328⟩,⟨15894714490746484,32290667280735680,33306355871184448,41657102647738856,27863461159350180,39495129854284904,38245781345585288,45031515911809776⟩,⟨14027147469641628,29239399937199296,33306353284529464,40103037320155584,26942785752033372,36708097876542128,37865822953207160,43486723410323952⟩,⟨14027147075732412,29239399543290080,30896452163759264,38745082253376832,25866482167924844,36085705987687672,36033443680368560,42314868777082416⟩,⟨8233097063917350,26966847222203900,28486548518496176,37190968714036672,20960568379521192,34389168765424392,33358446796862696,40531756850815296⟩,⟨8233096877809786,24856001947838696,28486548332388612,36210188787586512,20960568193413628,32876086845693944,33358446610755132,39723496376938424⟩,⟨8233096654247682,24856001724276592,28486548108826508,36210188564024408,20960567969851524,32876086622131840,33358446387193028,39723496153376320⟩,⟨7153902766990489,22797925125601472,28486545471202588,35253925679566464,20848628699123776,31400829294225600,33358443749569108,38935439735177320⟩,⟨7153902332893301,22797924691504284,24931104586403384,32990794098188040,19834204121905600,30763576699489588,30803668988249972,37346208246764992⟩,⟨5392478172,16162069968307176,16629229087662162,24371773792667424,14762083180512328,22330499469893304,22977619073238724,28538359709971824⟩,⟨5273019656,5743975460913680,8663400811871408,14407370999765430,9134924094314120,14931613747925392,17798319633165872,23595009286777144⟩]
private theorem credit : claim92 p_4_4_4_0_0 mn introIndices startCap (flat92 62428151804260816) qs92 = true := by decide +kernel
private theorem amount : price p_4_4_4_0_0 lg 62428151804260816 ≤ 118378400825429843 := by decide +kernel
theorem cert : Cert p_4_4_4_0_0 vx1 118378400825429843 := approve _ lg mn tickets _ success 62428151804260816 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_4_4_4_0_0 118378400825429843 ≤ 122593824453496060 := by decide +kernel
end p_4_4_4_0_0_v
namespace p_1_1_0_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![836164218609,35506415989,5873841432,101452476],
vx0,
![5689969825942,57249420027,34443135357,0],
![0,0,8708666524,0],
![0,33276192016,0,0],
![0,107793472038,0,416858460],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,854394884964,160457280252,0],
![23662900652188,0,0,1864085312],
vx29,
![16769411498910,350738530047,0,0],
vx5] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2454321341260,128957834951,18031607080,477074215]
  | some i => match i.val with
    | 1 => ![339162336180,51041092931,8669967171,546762873]
    | 3 => ![803402571802,56914981751,12139245382,289906737]
    | 4 => ![1471964133801,52578385776,19235937748,354778694]
    | 5 => vx61
    | 7 => vx61
    | 9 => ![2237094304831,130627725655,22740181975,525743212]
    | 10 => ![2094334906201,131217734240,15954821624,562667710]
    | 12 => ![2293299129149,131285215310,17454598477,511432368]
    | 13 => ![2094334906201,131217734240,16578821825,562667710]
    | 15 => ![2454535936499,133171227665,20667996725,656859653]
    | 16 => ![3350924657260,143053672556,24618835825,395191653]
    | 17 => vx61
    | 18 => ![2342996314621,131866550629,17829210980,500798114]
    | 23 => ![2454321341260,132180614024,18031607221,477074018]
    | 24 => ![2454321341260,132180614024,18031607221,477074018]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt646,rt0,rt754,rt647,rt648,rt0,(94064465,2893674),rt1,rt8,rt2,rt2,rt0,rt2,rt8,rt0,rt1,rt5,rt1,(137388786,1943051),(148710727,1778877),rt8,rt182,rt67,rt60] [rt16,rt16,rt16,rt16,rt16,rt16,rt1130,rt1130,rt1,rt1,rt1,rt289,rt289,rt289,rt2,rt289,rt289,rt289,rt2,rt289,(119515396,2252229),rt100,rt100,rt67,rt60],
quote90 11937 56914198522 8129257193 238024358 1062977 183927906 1418748 155631287 1699798 107426896 2520464 [rt5,(206998152,1238294),rt0,(194452805,1331522),rt0,(129635177,2059885),rt1,(115479764,2329762),rt1,rt0,rt1,rt0,rt0,rt3,rt0,rt2,rt3,rt3,rt0,(145551793,1820048),(157560814,1677749),rt8,(248840546,1001859),rt1131,rt1132] [rt320,rt320,rt320,rt320,rt320,rt320,rt1133,rt1133,rt1,rt2,rt0,rt290,rt290,rt290,rt1,rt290,rt290,rt290,rt1,rt290,(126628007,2115581),rt1134,rt1134,rt1131,rt1132],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt2,rt2,rt3,rt1,rt0,rt755,rt0,(159286507,1658030),rt3,rt0,rt2,rt0,rt2,rt0,rt1,rt0,rt3,rt1,rt2,(162249893,1624168),(170306001,1532113),rt8,rt901,rt839,rt399] [rt97,rt97,rt97,rt97,rt97,rt97,rt834,rt834,rt2,rt1,rt1,rt569,rt569,rt569,rt2,rt569,rt569,rt569,rt2,rt569,rt569,rt840,rt840,rt839,rt399],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt6,rt0,rt3,rt54,rt5,rt291,rt0,rt649,rt3,rt0,rt0,rt3,rt5,rt1,rt6,rt5,rt6,rt6,rt9,rt485,rt419,rt2,rt420,rt71,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,rt43,rt43,rt3,rt2,rt0,rt19,rt19,rt19,rt1,rt19,rt19,rt19,rt2,rt19,rt19,rt61,rt61,rt71,rt38],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt5,rt1,rt0,rt0,rt3,rt3,rt0,rt649,rt0,rt1,rt2,rt2,rt3,rt2,rt0,rt3,rt2,rt5,rt3,rt485,rt419,rt8,rt420,rt71,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,rt43,rt43,rt1,rt2,rt2,rt19,rt19,rt19,rt1135,rt19,rt19,rt19,rt1135,rt19,rt19,rt61,rt61,rt71,rt38],
quote90 11937 130626930311 4394830325 192713335 1345938 0 0 0 0 0 0 [rt0,rt1,rt3,rt5,rt1,rt1,rt0,(176629722,1479232),rt3,rt2,rt2,rt1,rt0,rt1,rt2,rt0,rt1,rt1,rt8,(168860719,1548627),(167058643,1569219),rt2,(259643483,959968),(146454527,1806445),(145291800,1823966)] [rt847,rt847,rt847,rt847,rt847,rt847,(98793184,2752930),(98793184,2752930),rt0,rt1,(281703362,882407),rt570,rt570,rt570,(281703362,882407),rt570,rt570,rt570,(281703362,882407),rt570,rt570,(144116127,1841681),(144116127,1841681),(146454527,1806445),(145291800,1823966)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt6,rt1,rt0,rt1,rt1,rt3,rt3,rt649,rt3,rt5,rt1,rt5,rt2,rt3,rt3,rt2,rt0,rt0,rt3,rt485,rt419,rt3,rt2,rt71,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,rt43,rt43,rt1,rt2,rt0,rt19,rt19,rt19,rt0,rt19,rt19,rt19,rt1,rt19,rt19,rt61,rt61,rt71,rt38],
quote90 11937 131284384060 4161911934 147920254 1787910 0 0 0 0 0 0 [rt1,rt2,rt3,rt1,(239104043,1056876),(176309012,1481890),rt1,(144002663,1843391),rt1,rt0,rt1,rt5,rt8,rt0,rt0,rt1,rt0,rt1,rt1,(156424051,1690739),(168130111,1556976),rt8,(253879488,980234),rt1136,rt1137] [rt321,rt321,rt321,rt321,rt321,rt321,rt1138,rt1138,rt2,rt2,rt758,rt242,rt242,rt242,rt758,rt242,rt242,rt242,rt758,rt242,rt242,rt1139,rt1139,rt1136,rt1137],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt3,rt0,rt5,rt5,rt3,rt384,rt6,(138596634,1924851),rt6,rt0,rt1,rt9,rt0,rt9,rt3,rt5,rt5,rt0,rt3,(154363401,1714285),rt419,rt3,rt1,rt71,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,rt43,rt43,rt0,rt0,rt3,rt19,rt19,rt19,rt3,rt19,rt19,rt19,rt1,rt19,rt19,rt61,rt61,rt71,rt38],
quote90 11937 133170442032 4016825135 175152444 1491475 0 0 0 0 0 0 [rt6,rt3,rt3,rt11,rt3,rt1,rt0,rt3,rt3,rt3,rt1,rt0,rt5,rt3,rt6,rt0,rt5,rt5,rt6,(163984989,1604341),rt3,rt2,rt2,rt1140,rt487] [rt136,rt136,rt136,rt136,rt136,rt136,rt488,rt488,rt1,rt0,rt1,rt243,rt243,rt243,rt1,rt243,rt243,rt243,rt3,rt243,rt243,(145082535,1827119),(137457735,1942012),rt1140,rt487],
quote90 11937 143052832875 517844619 208634130 1229050 0 0 0 0 0 0 [rt2,rt2,rt1,rt1,rt2,rt1141,rt2,(188226350,1383124),rt0,rt1,rt3,rt0,rt8,rt3,rt0,rt0,rt0,rt2,rt1,(173281081,1506984),(188292255,1382578),rt8,(261692179,952765),rt1142,rt489] [rt96,rt96,rt96,rt96,rt96,rt96,rt385,rt385,rt1,rt2,rt2,rt292,rt292,rt292,rt2,rt292,rt292,rt292,(317508632,756518),rt292,(151326160,1748991),rt1143,rt1143,rt1142,rt489],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt3,rt3,rt3,rt5,rt6,rt3,rt0,rt649,rt54,rt5,rt1,rt3,rt1,rt0,rt0,rt6,rt0,rt3,rt0,rt485,rt419,rt1,rt420,rt71,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,rt43,rt43,rt0,rt0,rt2,rt19,rt19,rt19,rt2,rt19,rt19,rt19,rt2,rt19,rt19,rt61,rt61,rt71,rt38],
quote90 11937 131865712426 4795707392 151094935 1751633 0 0 0 0 0 0 [rt5,rt1,rt0,rt0,rt0,(180092976,1450530),rt1,(146315085,1808547),rt1,rt2,rt2,rt0,rt0,rt2,rt2,rt2,rt2,rt0,rt3,(157305492,1680667),(169077515,1546150),rt8,(254288008,978798),(146769796,1801695),(145507486,1820716)] [rt848,rt848,rt848,rt848,rt848,rt848,(102197517,2654182),(102197517,2654182),rt1,rt8,(285107695,870437),rt571,rt571,rt571,(285107695,870437),rt571,rt571,rt571,rt2,rt571,rt571,(144586803,1834589),(144586803,1834589),(146769796,1801695),(145507486,1820716)],
quote90 11937 132179793683 1786058688 152810159 1732034 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt1144,rt490,rt0,rt322,rt3,rt1,rt3,rt3,rt0,rt0,rt3,rt3,rt1,rt2,rt0,rt760,rt761,rt8,rt2,rt244,rt137] [rt22,rt22,rt22,rt22,rt22,rt22,rt138,rt138,rt2,rt1,rt1,rt105,rt105,rt105,rt1,rt105,rt105,rt105,rt651,rt105,rt763,rt272,rt272,rt244,rt137],
quote90 11937 132179793683 412928176 152810159 1732034 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt1144,rt490,rt2,rt322,rt5,rt0,rt1,rt0,rt3,rt0,rt5,rt1,rt0,rt3,rt0,rt760,rt761,rt8,rt762,rt244,rt137] [rt22,rt22,rt22,rt22,rt22,rt22,rt138,rt138,rt8,rt2,rt651,rt105,rt105,rt105,rt651,rt105,rt105,rt105,rt2,rt105,rt763,rt272,rt272,rt244,rt137],
quote90 11937 128957011321 2999620597 152810159 1732034 0 0 0 0 0 0 [rt3,(290832319,850310),rt0,rt0,rt0,rt490,rt0,rt322,rt1,rt3,rt2,rt3,rt0,rt0,rt0,rt3,rt1,rt2,rt8,rt760,rt761,rt8,rt762,rt244,rt137] [rt22,rt22,rt22,rt22,rt22,rt22,rt138,rt138,rt1,rt2,rt2,rt19,rt19,rt19,rt1,rt19,rt19,rt19,rt2,rt19,rt763,rt272,rt272,rt244,rt137]]
private theorem success : checkAll p_1_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28499020974690256,46970016685627584,42326012645431096,54554683670567016,37158684687093496,50879370825667752,49086367355731936,56564728808504792⟩,⟨28499020221505176,43571836018328928,37901374557608944,49510338167374432,34297902171775200,46774929863446408,42835392587278776,51848568091891712⟩,⟨14810395473889812,31942714806240744,34582896245883200,41911508285159808,29024407720694844,38898169701113672,38005882137154912,44365885468657152⟩,⟨14810393334680588,30169367332630280,34582894106673976,41152930513814936,27374058249373532,37876146584983904,38005879997945688,43707567195134536⟩,⟨11876234766448186,28063770417723556,32785391756288736,39217070243912688,24622898374916596,35690815011319956,36605271252403832,42072213371676064⟩,⟨11390875448913560,27577152676672672,28603559807210376,36986409727564608,23174413322844032,34824104847301028,33571837453229580,40363032759752552⟩,⟨9223162119716108,24564906044249944,28603557591612776,35426370419165660,22267985116944088,32033710352234056,33189660034092044,38816673017241864⟩,⟨9223161929989276,24564905854523112,26181007967898864,34068687182574360,21180916344114924,31411309803508548,31354163603736524,37643792885071168⟩,⟨3562021557294575,22292205260556356,23758456000898140,32513700322215860,16289492872898416,29714526803776868,28672591811213976,35859011705936340⟩,⟨3562021378784439,20181761847875884,23758455822388004,31527193741303724,16289492694388280,28201846745731132,28672591632703840,35049274074499740⟩,⟨3562021161425907,20181761630517352,23758455605029472,31527193523945192,16289492477029748,28201846528372600,28672591415345308,35049273857141208⟩,⟨2479680798722978,18124077167544940,23758453295373148,30565347471946924,16174406730856262,26726981336169064,28672589105688984,34259777530881580⟩,⟨2479680175454094,18124076544276056,20211990589329236,28337230339540884,15159981964466394,26089728552261356,26117145679408320,32670050943514964⟩,⟨3057250416,9519469804593650,13119066186142480,19693932457221796,10087861011224772,17656498183447744,18288194447933900,23860518374526196⟩,⟨2927151104,5236296269455011,6451062036109744,11687355378413648,7175462742538219,12462533090249870,13626521851496858,18913592199208508⟩]
private theorem credit : claim92 p_1_1_0_0_0 mn introIndices startCap (flat92 57760773039504000) qs92 = true := by decide +kernel
private theorem amount : price p_1_1_0_0_0 lg 57760773039504000 ≤ 129108303883613807 := by decide +kernel
theorem cert : Cert p_1_1_0_0_0 vx1 129108303883613807 := approve _ lg mn tickets _ success 57760773039504000 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_1_1_0_0_0 129108303883613807 ≤ 132887705194486876 := by decide +kernel
end p_1_1_0_0_0_v
namespace p_2_2_0_0_0_v
private def lg : Ledger := ⟨vx1,![442130108072,67124425878,253948307,441017534],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![663466399793,105849254090,24251213028,403944085],
vx0,
![5075346044794,142646038689,5029580504,0],
![0,0,6414796605,312080746],
![0,0,3047980369,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,858997378909,171180048079,1718983092],
![24943565725539,0,0,0],
vx29,
![16769411498910,208534232289,0,0],
![22142733992091,122932011104,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1639067167224,106587250920,18721392883,458202178]
  | some i => match i.val with
    | 1 => ![339162324541,51041100438,8669967152,546762948]
    | 3 => ![738978220801,59395480719,13236652828,259662526]
    | 4 => ![598187407801,55423529064,11628541545,303476355]
    | 5 => ![1347123779874,103893644498,15386824228,562667710]
    | 7 => ![1347123779874,103893644498,15573434382,562667710]
    | 9 => ![1393080034624,104219659464,15911736061,543900992]
    | 10 => ![1347123779874,103893644498,15386824228,562667710]
    | 12 => ![1416999104874,104449851156,16184937982,534432460]
    | 13 => ![1347123779874,103893644498,16578821642,562667710]
    | 15 => ![1514378506873,105387021288,19906446304,498376246]
    | 16 => ![2140237161294,113650051040,22888707636,405674518]
    | 17 => ![1347123779874,103893644498,15954821732,562667710]
    | 18 => ![1450343991213,104770819800,16565802817,521232870]
    | 23 => ![1522649522123,105466609848,17391674554,495635936]
    | 24 => ![1342911554874,103894683752,15338711982,564631245]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478255,1463912),(143934065,1844425),(174978671,1492915),(135210784,1975870),(122245371,2199780),(90140497,3029667),rt0,(175975496,1484654),rt0,rt1,rt0,rt3,rt5,rt0,rt0,rt0,rt3,rt3,rt0,(112158744,2407571),(124296645,2160371),rt8,rt182,rt67,rt60] [rt17,rt17,rt17,rt17,rt17,rt17,(46443320,6003833),(46443320,6003833),rt1,rt2,(209595758,1223616),rt274,rt274,rt274,(209595758,1223616),rt274,rt274,rt274,(209595758,1223616),rt274,(99894359,2720989),rt100,rt100,rt67,rt60],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt1,(217590283,1178442),rt1,(204402989,1252958),(184802707,1411498),(136268633,1959930),rt1,(224674142,1138414),rt0,rt1,rt3,rt1,rt3,rt1,rt0,rt2,rt3,rt0,rt1,(122903886,2187129),(131918574,2025478),rt8,(250037283,995096),(144779547,1831685),(144145889,1841233)] [rt849,rt849,rt849,rt849,rt849,rt849,(59295830,4673478),(59295830,4673478),(240288644,1050182),rt2,(222448268,1150991),rt572,rt572,rt572,(222448268,1150991),rt572,rt572,rt572,(222448268,1150991),rt572,rt572,(141615494,1879361),(141615494,1879361),(144779547,1831685),(144145889,1841233)],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt1,(191653009,1354725),rt1,rt0,(162773790,1618182),(120025088,2242436),rt0,(207525418,1235314),rt0,rt2,(260959036,955343),rt1,rt0,rt0,rt0,rt5,rt3,rt3,rt0,(119120095,2259823),(129234591,2065921),rt8,(248283617,1005006),(144360414,1838000),(143859146,1845553)] [rt23,rt23,rt23,rt23,rt23,rt23,(54769952,5070105),(54769952,5070105),rt1,rt2,rt1,rt689,rt689,rt689,(217922390,1176565),rt689,rt689,rt689,(217922390,1176565),rt689,(103862872,2605876),(140989757,1888790),(140989757,1888790),(144360414,1838000),(143859146,1845553)],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt5,rt6,rt5,rt6,rt3,rt3,rt3,rt9,rt3,rt5,rt5,rt1,rt6,rt0,rt11,rt6,rt6,rt6,rt6,(127365588,2101410),rt930,rt2,rt1,rt400,rt401] [rt4,rt4,rt4,rt4,rt4,rt4,rt402,rt402,rt3,rt6,rt1,rt58,rt58,rt58,rt1,rt58,rt58,rt58,rt1,rt58,rt931,rt403,rt403,rt400,rt401],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt5,rt0,rt5,rt5,rt1,(157307355,1680645),rt0,rt0,rt3,rt0,rt1,rt1,rt0,rt8,rt1,rt3,rt3,rt0,rt0,(127804671,2092974),rt930,rt8,rt2,rt400,rt401] [rt4,rt4,rt4,rt4,rt4,rt4,rt402,rt402,rt2,rt1,rt932,rt58,rt58,rt58,rt932,rt58,rt58,rt58,rt932,rt58,rt931,rt403,rt403,rt400,rt401],
quote90 11937 104218690730 5357856786 134845147 1981379 0 0 0 0 0 0 [rt0,rt0,rt0,rt3,rt1,(160724541,1641598),rt0,rt1,rt1,rt2,rt0,rt1,rt0,rt2,rt2,rt3,rt1,rt0,rt2,(128600674,2077681),(135959517,1964587),rt8,(252677561,984460),(145410584,1822176),(144577603,1834728)] [rt850,rt850,rt850,rt850,rt850,rt850,(66109888,4176606),(66109888,4176606),rt2,rt1,(229262326,1112488),rt573,rt573,rt573,(229262326,1112488),rt573,rt573,rt573,(229262326,1112488),rt573,rt573,(142557591,1865166),(142557591,1865166),(145410584,1822176),(144577603,1834728)],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt0,rt11,rt0,rt3,rt1,rt11,rt3,rt9,rt0,rt0,rt1,rt0,rt0,rt0,rt0,(127365588,2101410),rt930,rt0,rt2,rt400,rt401] [rt4,rt4,rt4,rt4,rt4,rt4,rt402,rt402,rt0,rt0,rt932,rt58,rt58,rt58,rt932,rt58,rt58,rt58,rt1,rt58,rt931,rt403,rt403,rt400,rt401],
quote90 11937 104448911995 5181762395 137160420 1946492 0 0 0 0 0 0 [rt0,rt1,rt0,rt0,rt0,rt3,rt2,rt3,rt1,rt0,(283136604,877368),rt1,rt2,rt0,rt0,rt5,rt3,rt2,rt0,(129243503,2065786),(136415499,1957717),rt2,(252975491,983412),(145481791,1821103),(144626318,1833993)] [rt851,rt851,rt851,rt851,rt851,rt851,(66878790,4128717),(66878790,4128717),rt1,rt1,(230031229,1108143),rt574,rt574,rt574,(230031229,1108143),rt574,rt574,rt574,(230031229,1108143),rt574,rt574,(142663898,1863564),(142663898,1863564),(145481791,1821103),(144626318,1833993)],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt0,rt5,rt3,rt5,rt5,rt3,rt3,rt6,rt9,rt0,rt9,rt11,rt0,rt3,rt0,rt3,rt5,rt3,rt3,(130170288,2051821),rt930,rt1,rt3,rt400,rt401] [rt4,rt4,rt4,rt4,rt4,rt4,rt402,rt402,rt5,rt3,rt0,rt58,rt58,rt58,rt3,rt58,rt58,rt58,rt0,rt58,rt931,rt403,rt403,rt400,rt401],
quote90 11937 105386191001 5087530440 168698627 1550480 0 0 0 0 0 0 [rt5,rt3,rt5,rt54,rt0,rt5,rt3,rt11,rt0,rt0,rt0,rt3,rt54,rt3,rt6,rt1,rt6,rt5,rt5,(137999993,1933841),(138271899,1929744),rt1,rt2,(145771688,1816735),(144824647,1831005)] [rt852,rt852,rt852,rt852,rt852,rt852,(70009153,3934899),(70009153,3934899),rt5,rt5,rt5,rt575,rt575,rt575,rt3,rt575,rt575,rt575,rt1,rt575,rt575,(143096695,1857042),(143096695,1857042),(145771688,1816735),(144824647,1831005)],
quote90 11937 113649261891 2271630486 193972026 1335506 0 0 0 0 0 0 [rt1,rt5,rt8,rt1,rt3,rt3,rt0,rt1,rt3,rt1,rt2,rt1,rt0,rt1,rt0,rt0,rt3,rt3,rt3,(145017078,1828105),(150203016,1761825),rt8,(260286036,957709),(147634862,1791171),(146099308,1811798)] [rt853,rt853,rt853,rt853,rt853,rt853,(90128050,3030098),(90128050,3030098),rt2,rt2,rt2,rt576,rt576,rt576,(253280488,982340),rt576,rt576,rt576,rt1,rt576,rt576,(145878289,1815128),(145878289,1815128),(147634862,1791171),(146099308,1811798)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt0,rt6,rt3,rt6,rt3,rt291,rt5,rt3,rt11,rt0,rt5,rt1,rt1,rt0,rt0,rt5,rt0,rt1,rt3,(128702053,2075734),rt930,rt0,(252724546,984295),rt400,rt401] [rt4,rt4,rt4,rt4,rt4,rt4,rt402,rt402,rt0,rt1,rt5,rt58,rt58,rt58,rt0,rt58,rt58,rt58,rt3,rt58,rt931,rt403,rt403,rt400,rt401],
quote90 11937 104769857945 5695285239 140388088 1897856 0 0 0 0 0 0 [rt1,rt3,rt1,rt1,rt0,(167331279,1566104),rt0,rt0,rt8,rt2,rt3,rt1,rt3,rt2,rt8,rt1,rt0,rt0,rt0,(130139655,2052283),(137051174,1948138),(357803106,663821),(253390829,981952),(145581058,1819607),(144694230,1832970)] [rt854,rt854,rt854,rt854,rt854,rt854,(67950699,4061956),(67950699,4061956),rt2,rt2,rt1,rt577,rt577,rt577,(231103137,1102086),rt577,rt577,rt577,rt1,rt577,rt577,(142812097,1861331),(142812097,1861331),(145581058,1819607),(144694230,1832970)],
quote90 11937 105465801095 3258451426 147387002 1794003 0 0 0 0 0 0 [rt1,rt3,rt2,rt1,(238242074,1061746),rt0,rt5,rt2,rt5,rt0,rt0,rt3,rt1,rt3,rt3,rt0,rt0,rt0,rt0,(132082883,2023002),(138429577,1927368),rt8,(254291452,978785),(145796311,1816364),(144841492,1830751)] [rt855,rt855,rt855,rt855,rt855,rt855,(70275038,3920376),(70275038,3920376),rt2,rt1,(233427476,1088952),rt578,rt578,rt578,rt1,rt578,rt578,rt578,(233427476,1088952),rt578,rt578,(143133455,1856488),(143133455,1856488),(145796311,1816364),(144841492,1830751)],
quote90 11937 103893902223 2255787506 129989013 2054553 0 0 0 0 0 0 [rt2,rt1,rt2,(232404672,1094731),rt1,(154936422,1707738),rt8,(244382201,1027051),rt1,rt3,rt0,rt1,rt0,rt1,rt1,rt2,rt1,rt1,rt0,(127252383,2103585),(135003124,1978999),rt8,(252052671,986657),(145261233,1824426),(144475427,1836267)] [rt856,rt856,rt856,rt856,rt856,rt856,(64497166,4285727),(64497166,4285727),rt2,rt1,(227649604,1121600),rt58,rt58,rt58,(227649604,1121600),rt58,rt58,rt58,rt1,rt58,rt58,(142334620,1868525),(142334620,1868525),(145261233,1824426),(144475427,1836267)],
quote90 11937 106586323712 5445761887 158655798 1665237 0 0 0 0 0 0 [rt2,rt0,rt0,rt3,rt1,rt0,rt0,rt2,rt0,rt1,rt2,rt0,rt1,rt0,rt3,rt0,rt3,rt3,rt3,(135211631,1975857),(140648915,1893926),rt8,(255741527,973687),(146142885,1811141),(145078595,1827178)] [rt78,rt78,rt78,rt78,rt78,rt78,(74017405,3715958),(74017405,3715958),rt2,rt1,(237169843,1067805),rt579,rt579,rt579,rt1,rt579,rt579,rt579,rt1,rt579,rt579,(143650867,1848692),(143650867,1848692),(146142885,1811141),(145078595,1827178)]]
private theorem success : checkAll p_2_2_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23221851287670000,41692846998607328,37048842958410840,49277513983546768,31881515000073240,45602201138647496,43809197668711688,51287559121484536⟩,⟨23221850983350344,38294666780174096,32624205319454120,44233168929219600,29020732933620368,41497760625291584,37558223349123952,46571398853736872⟩,⟨16535512329898224,30477498442478008,29305726826431052,36634338865707648,26960233327652452,34650567106794856,32728712717702760,39088716049204992⟩,⟨16535508924695816,29034377176499800,29305723421228644,35875759828369596,25473462493899876,33854546696382972,32728709312500352,38430396509689200⟩,⟨14130562718170276,27444497919408564,28144791182872792,34349533687080788,23729723777190012,32243154170301612,31635575724208740,36961360519762336⟩,⟨13266275932463208,27444497787431844,25341945357955568,32968526401569624,22638909888506504,31697852191632500,29518898402274556,35671219945583936⟩,⟨11829495606106952,24805946195099900,25341941778992224,31549226350364204,21604490609071116,29611526602984888,29197590742978980,34297273661483220⟩,⟨11829495318856116,24805945907849064,23652885720130728,30706316043705328,20789907404906600,29211061281743636,27865489004084748,33461118412902180⟩,⟨6851056563849899,23818204215406628,21963825915250544,29689306650514768,17218088053156718,28078692014029020,25848025405677972,32170394959554180⟩,⟨6851055993339971,21906412360214252,21963825344740616,28818829377439856,17218087482646790,26854961419758832,25848024835168044,31458014721001864⟩,⟨6851055594671139,21906411961545420,21963824946071784,28818828978771024,17218087083977958,26854961021090000,25848024436499212,31458014322333032⟩,⟨6515926505412509,20042411764391096,21963821251482848,27970110499181232,17144098133296670,25661820553334816,25848020741910276,30763440451402764⟩,⟨6515926323227129,20042411582205716,19389171944952412,26648827194530828,16356825978675424,25245567868264720,24026389395572980,29671367094230116⟩,⟨6010011475195236,14504393953123786,14239873582631746,20007703735871504,12420466002865554,18765559465500468,18271087782162744,23038273735045360⟩,⟨12908535912,5282584855467818,6630595921337768,11913167868269674,7514835497696305,12850126886003954,14145418510498162,19480709898805812⟩]
private theorem credit : claim92 p_2_2_0_0_0 mn introIndices startCap (flat92 52483605211041072) qs92 = true := by decide +kernel
private theorem amount : price p_2_2_0_0_0 lg 52483605211041072 ≤ 115936426922372161 := by decide +kernel
theorem cert : Cert p_2_2_0_0_0 vx1 115936426922372161 := approve _ lg mn tickets _ success 52483605211041072 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_2_2_0_0_0 115936426922372161 ≤ 120151850550438378 := by decide +kernel
end p_2_2_0_0_0_v
namespace p_8_8_0_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx58,
vx0,
![1843486257574,526153372,33399471504,0],
![0,18070382128,0,0],
vx0,
![0,114972478441,589144398,607304675],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,13629875268,6025957097,1599058914],
![29325926705715,1255953405655,169472252987,0],
![37095603005841,0,0,0],
![0,0,0,1268],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2548210852261,128838170420,18721401371,458202670]
  | some i => match i.val with
    | 1 => ![339162341422,51041092931,8669967153,546762873]
    | 3 => ![805804793802,56824507411,12098328143,288942867]
    | 4 => ![1471964133802,52578385776,19235937888,354778694]
    | 5 => vx34
    | 7 => vx34
    | 9 => ![2234763968102,131629395023,22807838409,526336664]
    | 10 => vx34
    | 12 => ![2284719642833,132743298817,18180486894,513616784]
    | 13 => ![2094334839955,131217734240,16578822279,562667710]
    | 15 => ![2454535927355,136529905651,20667996710,505106988]
    | 16 => ![3350924657261,145356932381,24618836064,390813770]
    | 17 => vx34
    | 18 => ![2337468467621,132720869979,18168729671,501976118]
    | 23 => ![2454321341261,132474008708,18039292946,477073918]
    | 24 => ![2454321341261,132474008708,18039292946,477073918]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1168,rt646,rt1129,rt754,rt647,rt648,rt3,(94017022,2895318),rt2,rt2,rt2,rt2,rt3,rt1,rt2,rt0,rt0,rt0,rt0,(115810264,2323412),(75382918,3645817),rt2,rt1,rt67,rt60] [rt16,rt16,rt16,rt16,rt16,rt16,rt1169,rt1169,(163211423,1613181),(163211423,1613181),(127114773,2106229),rt580,rt580,rt580,(127114773,2106229),rt580,rt580,rt580,(127114773,2106229),rt580,rt580,rt390,rt390,rt67,rt60],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt0,(206338188,1242023),rt0,rt1170,rt0,rt1171,(233239037,1090017),(115179742,2335526),rt3,rt1,rt2,rt0,rt1,rt0,rt0,rt8,rt5,rt1,rt0,(123876995,2168433),(84278797,3249360),rt1,rt1,rt1172,rt550] [rt140,rt140,rt140,rt140,rt140,rt140,rt1173,rt1173,(182471876,1430815),(182471876,1430815),(142115488,1871827),rt581,rt581,rt581,(142115488,1871827),rt581,rt581,rt581,(142115488,1871827),rt581,rt581,rt1174,rt1174,rt1172,rt550],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt2,rt2,rt0,rt0,rt0,rt755,rt0,(159239064,1658572),rt3,rt3,rt1,rt0,rt2,rt1,rt0,rt0,rt0,rt2,rt2,(140671372,1893588),(96978192,2805577),rt1,rt0,rt833,rt399] [rt97,rt97,rt97,rt97,rt97,rt97,rt834,rt834,rt1,(209967313,1221516),(163529897,1609542),rt582,rt582,rt582,(163529897,1609542),rt582,rt582,rt582,(163529897,1609542),rt582,rt582,rt835,rt835,rt833,rt399],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt6,rt3,rt5,rt6,rt6,rt3,rt1,rt323,rt6,rt5,rt1,rt0,rt54,rt3,rt9,rt9,rt5,rt5,rt5,rt423,rt404,rt2,rt420,rt249,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,rt43,rt43,rt0,rt0,rt76,rt21,rt21,rt21,rt76,rt21,rt21,rt21,rt76,rt21,rt21,rt250,rt250,rt249,rt38],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt3,rt0,rt3,rt0,rt5,rt291,rt0,rt323,rt0,rt3,rt1,rt2,rt0,rt2,rt5,rt5,rt2,rt0,rt0,rt423,rt404,rt1,rt2,rt249,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,rt43,rt43,rt0,rt1192,rt76,rt21,rt21,rt21,rt76,rt21,rt21,rt21,rt76,rt21,rt21,rt250,rt250,rt249,rt38],
quote90 11937 131628581331 4358303224 193286691 1341186 0 0 0 0 0 0 [rt0,rt1,rt5,rt0,rt0,rt3,rt1,(176999909,1476164),rt1,rt2,rt1,rt2,rt0,rt2,rt2,rt0,rt0,rt3,rt2,(147441388,1793382),(93686410,2906776),rt2,rt1,(152179222,1739244),(145287054,1824037)] [rt857,rt857,rt857,rt857,rt857,rt857,(98718274,2755103),(98718274,2755103),(202840282,1262010),(202840282,1262010),(157979116,1672969),rt583,rt583,rt583,(157979116,1672969),rt583,rt583,rt583,(157979116,1672969),rt583,rt583,(152179293,1739243),(152179293,1739243),(152179222,1739244),(145287054,1824037)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt5,rt3,rt3,rt0,rt0,rt291,rt0,rt323,rt1,rt11,rt0,rt6,rt0,rt0,rt5,rt0,rt1,rt1,rt1,rt423,rt404,rt5,rt1,rt249,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,rt43,rt43,rt1192,rt1192,rt76,rt21,rt21,rt21,rt76,rt21,rt21,rt21,rt76,rt21,rt21,rt250,rt250,rt249,rt38],
quote90 11937 132742502181 4106497874 154071847 1717617 0 0 0 0 0 0 [rt0,rt2,rt5,rt3,rt0,(183641214,1421124),rt1,(148436010,1782016),rt3,rt5,rt6,rt0,rt2,rt3,rt1,rt0,rt2,rt2,rt0,(136553502,1955637),(94638746,2873771),rt2,rt2,(149222448,1773030),(145388797,1822504)] [rt858,rt858,rt858,rt858,rt858,rt858,(100324155,2708522),(100324155,2708522),(204902183,1250137),(204902183,1250137),(159584997,1654619),rt584,rt584,rt584,(159584997,1654619),rt584,rt584,rt584,(159584997,1654619),rt584,rt584,(149222518,1773029),(149222518,1773029),(149222448,1773030),(145388797,1822504)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt1,rt5,rt11,rt6,rt3,rt5,(138549191,1925565),rt5,rt1,rt0,rt3,rt3,rt9,rt1,rt3,rt5,rt1,rt0,(132784879,2012424),rt404,rt0,rt0,rt1178,rt60] [rt4,rt4,rt4,rt4,rt4,rt4,rt43,rt43,rt0,rt0,rt3,rt21,rt21,rt21,rt3,rt21,rt21,rt21,rt76,rt21,rt21,rt1179,rt1179,rt1178,rt60],
quote90 11937 136529092214 3887394812 175152444 1491475 0 0 0 0 0 0 [rt6,rt9,rt6,rt6,rt0,rt3,rt0,(163791012,1606558),rt0,rt1,rt1,rt5,rt6,rt0,rt6,rt0,rt11,rt6,rt5,(142406467,1867443),(97876055,2779533),rt1,rt2,rt1180,rt487] [rt136,rt136,rt136,rt136,rt136,rt136,rt488,rt488,rt1,rt5,rt3,rt585,rt585,rt585,rt3,rt585,rt585,rt585,(165043923,1592241),rt585,rt585,rt3,rt3,rt1180,rt487],
quote90 11937 145356118298 380464387 202924386 1261313 0 0 0 0 0 0 [rt2,rt2,rt1,rt0,rt0,rt1141,rt0,(188178907,1383517),rt1,rt3,rt0,rt3,rt2,rt1,rt3,rt3,rt0,rt2,rt0,(151702559,1744690),(114964445,2340632),rt2,rt2,rt1181,rt489] [rt96,rt96,rt96,rt96,rt96,rt96,rt385,rt385,rt1,(248909318,1001470),(193859295,1336441),rt690,rt690,rt690,(193859295,1336441),rt690,rt690,rt690,(193859295,1336441),rt690,(143291711,1854104),rt1182,rt1182,rt1181,rt489],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt0,rt0,rt0,rt54,rt6,rt3,rt0,rt323,rt6,rt1,rt2,rt3,rt1,rt1,rt0,rt5,rt1,rt3,rt5,rt423,rt404,rt3,rt420,rt249,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,rt43,rt43,rt0,rt1192,rt76,rt21,rt21,rt21,rt76,rt21,rt21,rt21,rt76,rt21,rt21,rt250,rt250,rt249,rt38],
quote90 11937 132720077561 4767342612 153972214 1718755 0 0 0 0 0 0 [rt0,rt2,rt1,rt3,rt1,(183522460,1422108),rt2,(148363438,1782846),rt2,rt2,rt1,rt1,rt0,rt2,rt2,rt1,rt1,rt0,rt3,(136525839,1956054),(95644328,2844267),rt1,rt2,(149214935,1773116),(145496228,1820885)] [rt859,rt859,rt859,rt859,rt859,rt859,(102019823,2659337),(102019823,2659337),rt1,rt1,(161280664,1635243),rt691,rt691,rt691,(161280664,1635243),rt691,rt691,rt691,(161280664,1635243),rt691,(119211113,2258075),(149215006,1773115),(149215006,1773115),(149214935,1773116),(145496228,1820885)],
quote90 11937 132473189826 1769887599 152875292 1731290 0 0 0 0 0 0 [rt2,rt1,rt3,rt1,(247113556,1011617),rt771,rt3,rt322,rt1,rt3,rt0,rt1,rt0,rt1,rt0,rt3,rt3,rt8,rt3,(136221282,1960643),(97871963,2779651),rt2,rt2,rt556,rt137] [rt22,rt22,rt22,rt22,rt22,rt22,rt138,rt138,rt1,(211902416,1210582),rt860,rt297,rt297,rt297,rt860,rt297,rt297,rt297,rt860,rt297,(121987638,2204732),rt557,rt557,rt556,rt137],
quote90 11937 132473189826 393813070 152875292 1731290 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt0,rt771,rt2,rt322,rt3,rt1,rt2,rt0,rt3,rt0,rt1,rt3,rt0,rt3,rt0,(136221282,1960643),(97871963,2779651),rt2,(254517105,977992),rt556,rt137] [rt22,rt22,rt22,rt22,rt22,rt22,rt138,rt138,(211902416,1210582),rt0,rt860,rt297,rt297,rt297,rt860,rt297,rt297,rt297,rt860,rt297,(121987638,2204732),rt557,rt557,rt556,rt137],
quote90 11937 128837357178 4669186324 158655872 1665236 0 0 0 0 0 0 [rt1,rt2,rt1,rt3,rt0,rt914,rt3,(151774991,1743863),rt3,rt0,rt2,rt0,rt1,rt1,rt1,rt0,rt1,rt2,rt1,(137826243,1936459),(99661835,2727734),rt2,rt2,rt1183,rt558] [rt78,rt78,rt78,rt78,rt78,rt78,rt773,rt773,(215777664,1188684),(215777664,1188684),(168055202,1557832),rt21,rt21,rt21,(168055202,1557832),rt21,rt21,rt21,(168055202,1557832),rt21,(124218534,2161872),rt1184,rt1184,rt1183,rt558]]
private theorem success : checkAll p_8_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33180854113371808,51651849824309144,47007845784112648,59236516809248568,41840517825775048,55561203964349312,53768200494413488,61246561947186344⟩,⟨33180852564042120,48253668360865872,42583206900145888,54192170509911376,38979734514312136,51456762205983352,47517224929815728,56530400434428656⟩,⟨25097052334242528,35977413356314464,39264727322810376,46593339362086976,33706238797621960,43580000778040848,42687713214082080,49047716545584320⟩,⟨19492224420705788,34851198418655488,39264725192699192,45834761599840144,32055889335398740,42557977671009112,42687711083970896,48389398281159752⟩,⟨16558065869398174,32745601520673540,37467222859238728,43898901346862672,29304729477866588,40372646114269960,41287102355353832,46754044474626056⟩,⟨16072703794873848,32258981022632940,33285388153170644,41668238073524872,27856241668804288,39505933193261304,38253665799189840,45044861105712816⟩,⟨13904990430186104,29246734354719952,33285385902082780,40108198729635656,26949813427414084,36715538662704064,37871488344562040,43498501327711864⟩,⟨13904990270236704,29246734194770552,30862836308146292,38750515522821792,25862744684362348,36093138143755992,36035991943983992,42325621225318592⟩,⟨8243850154776940,26974033858038732,28440284598380500,37195528919698232,20971321470380780,34396355401259244,33354420408696368,40540840303418696⟩,⟨8243850006141068,24863590475232520,28440284449744628,36209022368660360,20971321321744908,32883675373087772,33354420260060496,39731102701856368⟩,⟨8243849763912004,24863590233003456,28440284207515564,36209022126431296,20971321079515844,32883675130858708,33354420017831432,39731102459627304⟩,⟨7161509424640822,22805905793462796,28440281921290988,35247176097864768,20856235356774104,31408809962086920,33354417731606856,38941606156799432⟩,⟨7161508185557942,22805904554379916,24893818599433084,33016462085975524,19841809974570240,30771556562365216,30798973689512188,37351878953618816⟩,⟨7161507947023930,16114526686055418,13058918645231858,24374840486041200,14769689020431310,22338326192654284,22970022457140444,28541978391577888⟩,⟨6714693784,5743976902587808,8663402253545536,14407372441439558,9134925535988248,14931615189599520,17798321074840000,23595010728451272⟩]
private theorem credit : claim92 p_8_8_0_0_0 mn introIndices startCap (flat92 62442606254808096) qs92 = true := by decide +kernel
private theorem amount : price p_8_8_0_0_0 lg 62442606254808096 ≤ 117159836273422154 := by decide +kernel
theorem cert : Cert p_8_8_0_0_0 vx1 117159836273422154 := approve _ lg mn tickets _ success 62442606254808096 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_8_8_0_0_0 117159836273422154 ≤ 121375259901488371 := by decide +kernel
end p_8_8_0_0_0_v
namespace pk2_8_8_0_0_v
private def lg : Ledger := ⟨vx1,![1297430615240,155453906910,3219931837,646892395],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1792756810263,25401559956,13024400126,0],
![0,0,21126500567,0],
vx0,
![0,107645119045,0,667617870],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,943300247254,178676792496,0],
![29289739368833,0,0,1543418543],
![0,362611988826,0,0],
![37656726974862,0,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![4030791086585,168025994821,29283777520,465743578]
  | some i => match i.val with
    | 1 => ![339162339481,51041095206,8669967158,546762889]
    | 3 => ![807376622787,56765299641,12071549498,286428045]
    | 4 => ![1492034432409,51222753248,19235937889,403246993]
    | 5 => vx35
    | 7 => vx35
    | 9 => ![3249086775257,170799782738,24790049149,585702176]
    | 10 => vx35
    | 12 => ![3263077210105,171111724184,24953602120,583277196]
    | 13 => ![2981228499305,165167125578,21658693156,641557243]
    | 15 => ![3504655082513,176498478637,27777731836,548630673]
    | 16 => ![4530582411607,191996739703,34881278617,411030166]
    | 17 => vx35
    | 18 => ![3351269029042,170021976722,24382260170,567991008]
    | 23 => ![4030791086585,179371088520,29283777520,465743578]
    | 24 => ![4021734930042,179245626724,29217984121,466734420]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(237797926,1064256),rt3,rt0,rt5,(162875283,1617022),(120099926,2240999),(148623689,1779872),(73394385,3749989),rt0,rt0,rt1,rt5,rt2,rt3,rt1,rt1,rt0,rt2,rt0,(108331247,2498888),(65375738,4223836),rt2,rt1,rt67,rt60] [rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt933,rt933,rt933,rt586,rt586,rt586,rt933,rt586,rt586,rt586,rt933,rt586,rt586,rt390,rt390,rt67,rt60],
quote90 11937 56764515659 8132172223 236696988 1070477 182902212 1427248 154763391 1709715 106827818 2534757 [rt3,(246636743,1014311),rt0,rt1,rt3,(154459346,1713189),rt0,(94391808,2882329),rt0,rt1,rt2,rt5,rt0,rt3,rt0,rt2,rt3,rt0,rt0,(116334970,2313331),(74301586,3700436),rt1,rt1,(145762835,1816868),(144285193,1839134)] [rt587,rt587,rt587,rt587,rt587,rt587,rt587,rt587,rt934,rt934,rt934,rt588,rt588,rt588,rt934,rt588,rt588,rt588,rt934,rt588,rt588,(145762906,1816867),(145762906,1816867),(145762835,1816868),(144285193,1839134)],
quote90 11937 51221969570 8121920072 203082783 1260418 203082783 1260418 158695618 1664782 77010720 3568553 [rt2,rt1,rt2,rt2,rt2,(226826904,1126249),rt1,(138616427,1924552),rt0,rt1,rt1,rt0,rt2,rt3,rt1,rt1,rt0,rt2,rt0,(133192354,2006284),(87353626,3126252),rt1,rt2,rt833,(145679608,1818122)] [rt589,rt589,rt589,rt589,rt589,rt589,rt589,rt589,rt935,rt935,rt935,rt590,rt590,rt590,rt935,rt590,rt590,rt590,rt935,rt590,rt590,rt835,rt835,rt833,(145679608,1818122)],
quote90 11937 165166312335 3297673611 183548171 1421895 0 0 0 0 0 0 [rt6,rt1,rt3,rt0,rt3,rt0,rt1,rt379,rt6,rt0,rt5,rt3,rt11,rt0,rt9,rt5,rt3,rt5,rt9,rt423,rt404,rt1,rt2,rt3,rt405] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt76,rt76,rt76,rt21,rt21,rt21,rt76,rt21,rt21,rt21,rt76,rt21,rt21,rt406,rt406,rt3,rt405],
quote90 11937 165166312335 3653975928 183548171 1421895 0 0 0 0 0 0 [rt1,rt1,rt1,rt2,rt2,(218774610,1171750),rt1,rt379,rt0,rt3,rt2,rt2,rt3,rt2,rt3,rt3,rt2,rt0,rt0,rt423,rt404,rt2,rt2,rt861,rt405] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt76,rt76,rt76,rt21,rt21,rt21,rt76,rt21,rt21,rt21,rt76,rt21,rt21,rt406,rt406,rt861,rt405],
quote90 11937 170798972828 2929880727 210085091 1220851 0 0 0 0 0 0 [rt2,rt1,rt0,rt2,rt8,rt1,rt2,(153024942,1729580),rt1,rt1,rt1,rt1,rt2,rt1,rt2,rt3,rt2,rt1,rt2,(138684541,1923526),(96115669,2830595),rt2,rt2,(151832207,1743209),(146615701,1804017)] [rt591,rt591,rt591,rt591,rt591,rt591,rt591,rt591,rt936,rt936,rt936,rt592,rt592,rt592,rt936,rt592,rt592,rt592,rt936,rt592,rt592,(151832278,1743208),(151832278,1743208),(151832207,1743209),(146615701,1804017)],
quote90 11937 165166312335 3802813274 183548171 1421895 0 0 0 0 0 0 [rt0,rt0,rt5,rt0,rt0,rt1,rt3,rt379,rt3,rt5,rt0,rt3,rt1,rt0,rt0,rt0,rt0,rt0,rt3,rt423,rt404,rt3,rt1,rt861,rt405] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt76,rt76,rt76,rt21,rt21,rt21,rt76,rt21,rt21,rt21,rt76,rt21,rt21,rt406,rt406,rt861,rt405],
quote90 11937 171110933537 2648350898 211471133 1213019 0 0 0 0 0 0 [rt3,rt0,rt1,rt2,rt0,rt2,rt2,(154034528,1718043),rt1,rt3,rt0,rt0,rt0,rt1,rt1,rt0,rt0,rt2,rt1,(139069372,1917727),(96382377,2822859),rt2,rt1,(151936714,1742015),(146644195,1803587)] [rt593,rt593,rt593,rt593,rt593,rt593,rt593,rt593,rt937,rt937,rt937,rt594,rt594,rt594,rt937,rt594,rt594,rt594,rt937,rt594,rt594,(151936785,1742014),(151936785,1742014),(151936714,1742015),(146644195,1803587)],
quote90 11937 165166312335 3943184222 183548171 1421895 0 0 0 0 0 0 [rt3,rt1,rt3,rt0,rt3,rt0,rt5,rt379,rt6,rt5,rt3,rt9,rt2,rt11,rt0,rt6,rt3,rt3,rt3,rt423,rt404,rt0,rt3,(145373201,1822739),rt405] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt76,rt76,rt76,rt21,rt21,rt21,rt76,rt21,rt21,rt21,rt76,rt21,rt21,rt406,rt406,(145373201,1822739),rt405],
quote90 11937 176497674972 2347149098 235404434 1077781 0 0 0 0 0 0 [rt9,rt0,rt11,rt1,rt0,rt3,rt1,rt0,rt0,rt5,rt1,rt3,rt5,rt0,rt5,rt1,rt3,rt6,rt9,(145714382,1817598),(100987720,2689274),rt2,rt1,(153741270,1721394),(147136207,1796869)] [rt595,rt595,rt595,rt595,rt595,rt595,rt595,rt595,rt938,rt938,rt938,rt596,rt596,rt596,rt938,rt596,rt596,rt596,rt938,rt596,rt596,(150068660,1763361),(150068660,1763361),(153741270,1721394),(147136207,1796869)],
quote90 0 191995927655 0 202924386 1261313 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,rt2,rt8,rt2,(215316482,1191290),rt0,rt1,rt1,rt0,rt1,rt0,rt3,rt0,rt0,rt8,rt0,(162428610,1622126),(120545584,2232437),rt2,rt1,(158280277,1669528),(149225672,1772993)] [rt597,rt597,rt597,rt597,rt597,rt597,rt597,rt597,(203270515,1259357),rt1,rt1,rt692,rt692,rt692,(203270515,1259357),rt692,rt692,rt692,(203270515,1259357),rt692,(150248044,1761311),(158280348,1669527),(158280348,1669527),(158280277,1669528),(149225672,1772993)],
quote90 11937 165166312335 3730628123 183548171 1421895 0 0 0 0 0 0 [rt0,rt0,rt0,rt3,rt0,rt1,rt0,rt379,rt6,rt1,rt3,rt3,rt1,rt0,rt0,rt3,rt1,rt3,rt1,rt423,rt404,rt0,(255710247,973797),rt861,rt405] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt76,rt76,rt76,rt21,rt21,rt21,rt76,rt21,rt21,rt21,rt76,rt21,rt21,rt406,rt406,rt861,rt405],
quote90 11937 170021156534 3528953015 206629251 1240378 0 0 0 0 0 0 [rt3,rt0,rt5,rt2,rt1,(246285393,1016297),rt1,(150507726,1758343),rt2,rt2,rt2,rt3,rt3,rt2,rt2,rt2,rt0,rt0,rt1,(137725038,1937984),(98063627,2774092),rt2,rt2,(151571639,1746186),(146823812,1800881)] [rt598,rt598,rt598,rt598,rt598,rt598,rt598,rt598,rt939,rt939,rt939,rt693,rt693,rt693,rt939,rt693,rt693,rt693,rt939,rt693,(122226528,2200142),(151571710,1746185),(151571710,1746185),(151571639,1746186),(146823812,1800881)],
quote90 0 179370305145 0 248167535 1005662 0 0 0 0 0 0 [rt1,rt2,rt0,rt1,rt2,rt2,rt2,rt1125,rt0,rt0,rt1,rt0,rt0,rt0,rt2,rt3,rt1,rt1,rt5,(149258020,1772624),(111017764,2434793),rt1,rt1,rt1193,rt1194] [rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt424,rt0,rt424,rt694,rt694,rt694,rt424,rt694,rt694,rt694,rt424,rt694,(138372567,1928227),rt1195,rt1195,rt1193,rt1194],
quote90 0 179244809703 0 202924386 1261313 0 0 0 0 0 0 [rt2,rt8,rt2,rt8,rt2,rt1,rt2,(180357871,1448335),rt0,rt1,rt1,rt0,rt3,rt1,rt3,rt0,rt0,rt3,rt3,(149103210,1774393),(110845119,2438912),rt8,rt1,(154661559,1710878),(148189323,1784835)] [rt241,rt241,rt241,rt241,rt241,rt241,rt241,rt241,rt940,rt940,rt940,rt695,rt695,rt695,rt940,rt695,rt695,rt695,rt940,rt695,(138157381,1931469),(154661629,1710878),(154661629,1710878),(154661559,1710878),(148189323,1784835)],
quote90 11937 168025147989 3301506898 248167535 1005662 0 0 0 0 0 0 [rt1,rt2,rt0,rt8,rt1,rt2,rt2,rt1125,rt0,rt3,rt1,rt3,rt2,rt5,rt0,rt3,rt0,rt2,rt2,(149258020,1772624),(111017764,2434793),rt0,rt2,rt1193,rt1194] [rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt424,rt424,rt424,rt696,rt696,rt696,rt424,rt696,rt696,rt696,rt424,rt696,(138372567,1928227),rt1195,rt1195,rt1193,rt1194]]
private theorem success : checkAll pk2_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨52655683314242248,71126679025179584,66482674984983088,78711346010119008,61315347026645480,75036033165219744,73243029695283936,80721391148056784⟩,⟨52655683107220792,67728498904044552,62058037443324568,73667001053090048,58454565057490816,70931592749162032,66992055472994392,76005230977607328⟩,⟨28712731758688216,50704484725295480,58739559264664984,66068171303941584,46262144329567688,60994769911842080,62162545155936680,68522548487438936⟩,⟨28712728735889544,48428142360339216,57883986196841496,65309592649007264,46262141306769016,59469810907720264,62162542133138008,67864229330326880⟩,⟨24952018360454940,45732548376671456,55232050496679952,62688246770148000,42741976447904088,56578601680396720,60157354328014208,65921608637078360⟩,⟨24952018255694884,44800827393100184,49176043964674904,59297106986692632,40720390196842992,55346095518395176,55822206524214264,63512563941630912⟩,⟨21591420305800664,41106987522949488,49176040772561512,57413587581961600,39507435316948984,51738323571098592,55310960058290152,61722333426220368⟩,⟨21591420137686112,41106987354834936,45727963046101848,55375262406470528,38014433897905400,50852378732304944,52701556276557440,60049409557903504⟩,⟨14668860218529218,37705596011105936,42279881119621416,53093251446135832,32070626505665088,48475192575528096,49090026032434088,57563036985482512⟩,⟨14668857326382330,35109904578950412,42279878227474528,51874840629874648,32070623613518200,46626787872692424,49090023140287200,56608328633837216⟩,⟨14668857195919098,35109904448487180,42279878097011296,51874840499411416,32070623483054968,46626787742229192,49090023009823968,56608328503373984⟩,⟨12659002159299574,32579104893966968,42279874868999512,50686889545388192,31816645144322960,44824592748795840,49090019781812184,55677487452351248⟩,⟨12658997632463630,32579100367131024,37343058223880248,42785079890363144,30397555951929732,43917515047528128,45554226055529432,53409426679988848⟩,⟨12658997498873694,17284250558092744,27469433853723664,34103565800398812,23302132490553356,32798664004502040,34682708269789232,40922752253035704⟩,⟨6622689192,7569237372734768,12107876477806246,19677107227851820,14368763901197352,22020457768632236,26476633756314404,34128327623749288⟩]
private theorem credit : claim92 pk2_8_8_0_0 mn introIndices startCap (flat92 81917436021255968) qs92 = true := by decide +kernel
private theorem amount : price pk2_8_8_0_0 lg 81917436021255968 ≤ 137778952723420825 := by decide +kernel
theorem cert : Cert pk2_8_8_0_0 vx1 137778952723420825 := approve _ lg mn tickets _ success 81917436021255968 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_8_8_0_0 137778952723420825 ≤ 142003448462974040 := by decide +kernel
end pk2_8_8_0_0_v
namespace p_4_4_0_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,3797353221,3168043612,190807399],
vx0,
![3532231141228,47801077275,40503705945,0],
![0,174739431691,0,0],
vx0,
![0,0,0,806547654],
vx0,
vx0,
vx0,
![0,863241030607,0,0],
vx0,
vx0,
![0,0,60982183451,0],
vx0,
vx0,
![26656803555510,0,110699048692,1394073507],
vx0,
![16769411498910,349380022288,0,0],
vx5] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2548210852261,128838154280,18721401546,458202551]
  | some i => match i.val with
    | 1 => ![339162325373,51041092931,8669967154,546762892]
    | 3 => ![805804793802,56824507411,12098327648,297519696]
    | 4 => ![1471964133802,52578385776,19235937844,354778694]
    | 5 => ![2094334906202,131217771124,16004885242,562667994]
    | 7 => ![2094334906202,131217771124,16004885331,562667994]
    | 9 => ![2230467567261,133861921717,22304454025,527430652]
    | 10 => ![2094334906202,131217771124,16004885242,562667994]
    | 12 => ![2234660972792,134025661633,22416240005,526362830]
    | 13 => ![2094334906202,131217771124,16578821726,562667994]
    | 15 => ![2454543764261,131535178209,20715993998,477026570]
    | 16 => ![3354828628262,138019055578,24647518631,385849471]
    | 17 => ![2094334906202,131217771124,16004885331,562667994]
    | 18 => ![2322115978262,129729836641,19112161839,505247936]
    | 23 => ![2454321341261,128957795472,18031607130,477073918]
    | 24 => ![2449248853262,128972615240,17994340673,478154912]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1168,rt646,rt0,rt754,rt647,rt648,rt5,(77362009,3551879),rt2,rt1,rt2,rt0,rt3,rt0,rt0,rt2,rt3,rt3,rt0,rt1110,rt902,rt2,rt182,rt67,rt60] [rt16,rt16,rt16,rt16,rt16,rt16,(55454132,5004168),(55454132,5004168),(198401313,1298798),rt0,rt5,rt68,rt68,rt68,rt1,rt68,rt68,rt68,rt1111,rt68,rt68,rt100,rt100,rt67,rt60],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt3,rt1,rt0,rt1170,rt5,rt1171,(199512636,1289588),(98524729,2760717),rt2,rt0,rt0,rt0,rt0,rt3,rt0,rt2,rt3,rt0,rt3,rt1,(100532051,2702492),rt1,(248795925,1002111),rt1185,rt550] [rt140,rt140,rt140,rt140,rt140,rt140,(70623870,3901322),(70623870,3901322),rt5,rt3,rt3,rt599,rt599,rt599,rt0,rt599,rt599,rt599,rt2,rt599,rt599,rt1186,rt1186,rt1185,rt550],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt2,rt2,rt0,rt3,rt2,rt755,rt1,(142584051,1864767),rt8,rt1,rt2,rt0,rt0,rt5,rt3,rt2,rt0,rt1,rt0,rt2,(113231445,2381978),rt2,rt901,rt839,rt399] [rt97,rt97,rt97,rt97,rt97,rt97,(102206216,2653930),(102206216,2653930),rt0,rt3,rt3,rt600,rt600,rt600,rt5,rt600,rt600,rt600,rt2,rt600,rt600,rt840,rt840,rt839,rt399],
quote90 11937 131216935897 4503240457 135634550 1969484 0 0 0 0 0 0 [rt3,rt0,rt5,rt9,rt3,(161665446,1630846),rt3,rt1196,rt9,rt5,rt0,rt1,rt6,rt1,rt5,rt9,rt6,rt0,rt5,rt1,rt941,rt8,rt1,rt71,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,rt601,rt601,rt0,rt1,rt1,rt75,rt75,rt75,rt3,rt75,rt75,rt75,rt0,rt75,rt75,rt61,rt61,rt71,rt38],
quote90 11937 131216935897 4788317419 135634550 1969484 0 0 0 0 0 0 [rt0,rt5,rt0,rt5,rt3,rt5,rt0,rt1196,rt0,rt3,rt5,rt1,rt0,rt2,rt0,rt0,rt0,rt0,rt0,rt1,rt941,rt2,(252298558,985792),rt71,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,rt601,rt601,rt1,(232234024,1095696),rt2,rt75,rt75,rt75,rt2,rt75,rt75,rt75,rt2,rt75,rt75,rt61,rt61,rt71,rt38],
quote90 11937 133861135760 4276888899 189020725 1376541 0 0 0 0 0 0 [rt1,rt2,rt3,rt3,rt0,rt3,rt3,(157237587,1681443),rt1,rt8,rt0,rt8,rt0,rt2,rt1,rt3,rt1,rt1,rt1,rt2,(109857756,2462468),rt2,rt1,(146434799,1806743),(145278304,1824169)] [rt862,rt862,rt862,rt862,rt862,rt862,(112710078,2394417),(112710078,2394417),(237852836,1063946),(237852836,1063946),(291930016,846451),rt602,rt602,rt602,rt2,rt602,rt602,rt602,rt2,rt602,rt602,(144086675,1842125),(144086675,1842125),(146434799,1806743),(145278304,1824169)],
quote90 11937 131216935897 4907401961 135634550 1969484 0 0 0 0 0 0 [rt9,rt0,rt1,rt1,rt5,rt3,rt5,rt1196,rt5,rt3,rt1,rt5,rt0,rt0,rt0,rt1,rt3,rt3,rt0,rt2,rt941,rt3,rt1,rt71,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,rt601,rt601,rt5,rt1,rt3,rt75,rt75,rt75,rt3,rt75,rt75,rt75,rt5,rt75,rt75,rt61,rt61,rt71,rt38],
quote90 11937 134024877527 4057762712 189968064 1368689 0 0 0 0 0 0 [rt1,rt1,rt0,rt0,rt5,(226426604,1128511),rt1,(157927624,1673558),rt3,rt1,rt1,rt1,rt8,rt3,rt0,rt0,rt0,rt2,rt0,(298988596,821633),(109937700,2460561),rt1,rt2,(146447283,1806555),(145286844,1824040)] [rt863,rt863,rt863,rt863,rt863,rt863,(113204706,2382616),(113204706,2382616),rt1,(238025922,1062968),rt2,rt603,rt603,rt603,rt2,rt603,rt603,rt603,rt2,rt603,rt603,(144105313,1841844),(144105313,1841844),(146447283,1806555),(145286844,1824040)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt1,rt6,rt5,rt11,rt384,rt11,(121894178,2206527),rt6,rt3,rt3,rt9,rt3,rt6,rt0,rt5,rt6,rt0,rt0,rt0,rt941,rt0,rt3,rt71,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,(87375422,3125496),(87375422,3125496),rt5,rt9,rt3,rt75,rt75,rt75,rt1,rt75,rt75,rt75,rt0,rt75,rt75,rt61,rt61,rt71,rt38],
quote90 11937 131534391512 4079872649 175559200 1488104 0 0 0 0 0 0 [rt5,rt6,rt9,rt6,rt1,rt0,rt1,rt3,rt0,rt1,rt0,rt1,rt3,rt0,rt3,rt1,rt5,rt6,rt5,rt0,(114129455,2360554),rt2,rt2,(147101871,1797261),(145734671,1817292)] [rt864,rt864,rt864,rt864,rt864,rt864,(105681494,2562106),(105681494,2562106),rt0,rt0,rt3,rt604,rt604,rt604,rt3,rt604,rt604,rt604,rt3,rt604,rt604,(145082569,1827119),(145082569,1827119),(147101871,1797261),(145734671,1817292)],
quote90 11937 138018138989 818140627 170456489 1530393 0 0 0 0 0 0 [rt2,rt1,rt1,rt0,rt2,(248964771,1001157),rt0,(171700948,1520079),rt2,rt0,rt1,rt0,rt3,rt0,rt3,rt1,rt3,rt0,rt3,rt1,(131292124,2034917),rt1,(261723458,952655),(149782008,1766636),(147568245,1791932)] [rt865,rt865,rt865,rt865,rt865,rt865,(123077619,2183791),(123077619,2183791),rt0,rt1,rt1,rt605,rt605,rt605,rt3,rt605,rt605,rt605,rt2,rt605,rt605,(149083836,1774614),(149083836,1774614),(149782008,1766636),(147568245,1791932)],
quote90 11937 131216935897 4849646728 135634550 1969484 0 0 0 0 0 0 [rt1,rt3,rt2,rt9,rt54,(161665446,1630846),rt1,rt1196,rt54,rt1,rt5,rt3,rt1,rt1,rt3,rt6,rt5,rt3,rt3,rt2,rt941,rt1,(252298558,985792),rt71,rt38] [rt4,rt4,rt4,rt4,rt4,rt4,rt601,rt601,rt0,rt3,rt0,rt75,rt75,rt75,rt3,rt75,rt75,rt75,rt3,rt75,rt75,rt61,rt61,rt71,rt38],
quote90 11937 129729043962 4866644428 161967400 1627396 0 0 0 0 0 0 [rt0,rt3,rt0,rt3,rt0,(193052075,1343131),rt1,(137532079,1940892),rt1,rt1,rt5,rt2,rt0,rt8,rt2,rt0,rt0,rt1,rt2,rt2,(111604907,2420785),rt1,(255687082,973879),(146707635,1802632),(145464960,1821357)] [rt866,rt866,rt866,rt866,rt866,rt866,(98584890,2758972),(98584890,2758972),(241635587,1042571),(241635587,1042571),rt1,rt606,rt606,rt606,rt2,rt606,rt606,rt606,rt2,rt606,rt606,(144494002,1835987),(144494002,1835987),(146707635,1802632),(145464960,1821357)],
quote90 11937 128957011321 1963688495 152810159 1732034 0 0 0 0 0 0 [rt2,rt2,rt0,rt3,rt1,rt490,rt1,(130861989,2041399),rt2,rt0,rt1,rt1,rt1,rt2,rt3,rt1,rt1,rt5,rt2,rt2,(114125217,2360655),rt1,rt762,rt244,rt137] [rt22,rt22,rt22,rt22,rt22,rt22,(93803676,2902712),(93803676,2902712),rt1,rt0,rt1,rt607,rt607,rt607,rt1,rt607,rt607,rt607,rt1,rt607,rt607,rt272,rt272,rt244,rt137],
quote90 11937 128971827798 621930953 152494338 1735643 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,(246497769,1015097),(181760951,1436706),rt1,(130631947,2044865),rt2,rt3,rt3,rt5,rt5,rt2,rt3,rt2,rt1,rt0,rt0,rt2,(114028517,2362962),rt0,(254468084,978164),rt1187,rt1188] [rt328,rt328,rt328,rt328,rt328,rt328,(93638778,2908427),(93638778,2908427),(246882942,1012920),(246882942,1012920),rt2,rt608,rt608,rt608,rt1,rt608,rt608,rt608,rt2,rt608,rt608,rt1189,rt1189,rt1187,rt1188],
quote90 11937 128837357178 4669186324 158655872 1665236 0 0 0 0 0 0 [rt1,rt1,rt0,rt3,rt3,rt914,rt1,(135119978,1977238),rt2,rt0,rt1,rt1,rt1,rt1,rt1,rt1,rt2,rt1,rt3,rt2,(115915088,2321398),rt1,(255260953,975377),rt1190,rt558] [rt78,rt78,rt78,rt78,rt78,rt78,rt11,rt11,rt0,rt3,rt1,rt609,rt609,rt609,rt1,rt609,rt609,rt609,rt2,rt609,rt609,rt1191,rt1191,rt1190,rt558]]
private theorem success : checkAll p_4_4_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33181421039660588,51652416750597920,47008412710401424,59237083735537344,41841084752063824,55561770890638088,53768767420702272,61247128873475120⟩,⟨33181419656318252,48254235453142008,42583773992422016,54192737602187504,38980301606588272,51457329298259472,47517792022091848,56530967526704784⟩,⟨25097619450846516,35976900897056220,39265294439414336,46593906478690936,33706805914225868,43580567894644808,42688280330686032,49048283662188272⟩,⟨19475959297324940,34850794457732440,39265289062066648,45835325469207592,32055540043970688,42558541540376560,42688274953338344,48389962150527200⟩,⟨16540740571201756,32745000181708484,37466253338610624,43899190335121992,29304268817730228,40372797567049512,41287432086313704,46754567686518336⟩,⟨16095433425693546,32253289014642724,33281149049237232,41668350568547664,27853866144733092,39506000673732776,38253337623129464,45045273136030080⟩,⟨13887031586655924,29246328150038128,33281143372710624,40107497972508128,26949365643664984,36715146876350592,37870855902457296,43498697441902760⟩,⟨13887031294249308,29246327857631512,30856879107047164,38749851452292760,25860837513174280,36092745023417936,36034936809313760,42325678172426344⟩,⟨8243902878273771,26973571851361160,28432608634400704,37194742194170016,20971374193877612,34395924689798428,33352469765609976,40540666706523424⟩,⟨8243902303607595,24863186040290768,28432608059734528,36207458964881936,20971373619211436,32883298707141176,33352469190943800,39730728448374032⟩,⟨8243902144072343,24863185880755516,28432607900199276,36207458805346688,20971373459676184,32883298547605924,33352469031408548,39730728288838784⟩,⟨7143001154798352,22805554487310248,28432602112248116,35244852429139184,20853728727963576,31408482986863460,33352463243457388,38941033259491504⟩,⟨7142999209761468,22805552542273364,24884333340969604,33030054486030600,19838117333062604,30771227078896708,30796375505971392,37351237964679392⟩,⟨7142998983015528,16133637291912278,13100805488156412,24374212524301064,14760069856996210,22334188010700380,22962962990733328,28540798441605472⟩,⟨5378022256,5743975565916280,8663400916874008,14407371104768030,9134924199316720,14931613852927992,17798319738168472,23595009391779744⟩]
private theorem credit : claim92 p_4_4_0_0_0 mn introIndices startCap (flat92 62443172996956528) qs92 = true := by decide +kernel
private theorem amount : price p_4_4_0_0_0 lg 62443172996956528 ≤ 122150619303371764 := by decide +kernel
theorem cert : Cert p_4_4_0_0_0 vx1 122150619303371764 := approve _ lg mn tickets _ success 62443172996956528 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_4_4_0_0_0 122150619303371764 ≤ 126366042931437981 := by decide +kernel
end p_4_4_0_0_0_v
namespace p_2_2_2_0_0_v
private def lg : Ledger := ⟨vx1,![253123918350,46203477226,253944537,441017534],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![868551194827,259616872068,8968582552,467555419],
![0,0,27538360059,0],
![1500593197652,0,0,0],
![0,0,7484820372,0],
![3362253382639,0,0,331606420],
vx0,
vx0,
![0,0,0,1672472277],
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,165931859372,0],
![0,854413935098,0,0],
![25139986584730,0,0,0],
![0,5125849735,5870058136,0],
![16769411498910,319802258181,0,0],
vx5] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1300974042202,98614059838,19601618330,437200976]
  | some i => match i.val with
    | 1 => ![339162323802,51041095706,8669967152,546762948]
    | 3 => ![693581342801,59423150812,14009949183,259446018]
    | 4 => ![554279421802,53828834595,11911107571,328445965]
    | 5 => ![1021234642151,91976603194,15386820424,562667739]
    | 7 => ![1082221261151,91976603194,15573434485,562667710]
    | 9 => ![1073996165152,96429447598,16181770812,534542108]
    | 10 => ![1063100739151,91976603194,15386820424,562667710]
    | 12 => ![1077617154151,96464410306,16236326670,532651392]
    | 13 => ![1152087140152,92055174339,16578821642,558854950]
    | 15 => ![1231156828252,97942138594,18549690142,462297604]
    | 16 => ![1862887693151,104022605902,20487533864,416064240]
    | 17 => ![1124792925151,92782035154,16061493063,538710690]
    | 18 => ![1199110006522,94424519602,17255493087,499585934]
    | 23 => ![1208090093151,97720168030,18202145320,472126942]
    | 24 => ![1056120192151,96257353954,15912436659,543876428]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478180,1463913),(143934004,1844425),rt3,(135210727,1975870),(122245320,2199781),(90140459,3029668),rt3,rt5,rt0,rt1,rt3,rt2,rt0,rt2,rt8,rt3,rt3,rt0,rt0,(228245735,1118232),(120552157,2232310),rt2,rt182,rt67,rt60] [rt17,rt17,rt17,rt17,rt17,rt17,(46960184,5936659),(46960184,5936659),rt2,rt2,rt1,rt274,rt274,rt274,(203281599,1259295),rt274,rt274,rt274,(203281599,1259295),rt274,rt274,rt100,rt100,rt67,rt60],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt5,rt0,rt0,(216119549,1186752),(195395761,1323707),(144079673,1842230),rt2,(221103075,1158592),rt0,rt3,rt5,rt1,rt3,rt0,rt1,rt1,rt1,rt3,rt1,(234408961,1083406),(127308655,2102504),rt1,(250880572,990778),(144644401,1833721),(144053431,1842626)] [rt867,rt867,rt867,rt867,rt867,rt867,(58353357,4748239),(58353357,4748239),rt2,rt1,(214674772,1194916),rt610,rt610,rt610,(214674772,1194916),rt610,rt610,rt610,rt1,rt610,rt610,(141413730,1882402),(141413730,1882402),(144644401,1833721),(144053431,1842626)],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [(243300991,1033160),rt0,rt1,rt0,(166644505,1573952),(122879252,2187602),rt0,rt1,rt1,rt3,rt1,rt0,rt1,rt1,rt3,rt2,rt1,rt3,rt0,(230295532,1106649),(124653062,2153523),rt2,(248591759,1003264),(144229701,1839970),(143769720,1846901)] [rt868,rt868,rt868,rt868,rt868,rt868,(53875352,5157726),(53875352,5157726),rt1,rt2,(210196767,1220220),rt611,rt611,rt611,(210196767,1220220),rt611,rt611,rt611,(210196767,1220220),rt611,rt611,(140794611,1891731),(140794611,1891731),(144229701,1839970),(143769720,1846901)],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt5,rt3,rt6,rt11,rt9,rt3,rt5,rt6,rt6,rt0,rt0,rt5,rt5,rt3,rt3,rt9,rt5,rt9,rt11,(224372156,1140120),(128729455,2075207),rt1,rt2,(144866274,1830378),(144205222,1840339)] [rt4,rt4,rt4,rt4,rt4,rt4,(60749188,4558505),(60749188,4558505),rt0,rt1,rt1,rt612,rt612,rt612,rt0,rt612,rt612,rt612,rt1,rt612,rt612,(139923309,1904860),(141744972,1877410),(144866274,1830378),(144205222,1840339)],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt5,rt3,rt0,rt0,rt1,rt3,rt0,rt3,rt3,rt0,rt0,rt0,rt0,rt2,rt0,rt0,rt0,rt1,rt3,(224372156,1140120),(129892078,2056013),rt8,(252308643,985757),(145047830,1827642),(144329431,1838467)] [rt4,rt4,rt4,rt4,rt4,rt4,(62709666,4411646),(62709666,4411646),rt0,rt3,(219031081,1170300),rt697,rt697,rt697,(219031081,1170300),rt697,rt697,rt697,(219031081,1170300),rt697,(104391280,2592888),(139923309,1904860),(142016023,1873326),(145047830,1827642),(144329431,1838467)],
quote90 11937 96428552646 5641938923 130975129 2039694 0 0 0 0 0 0 [rt3,rt1,rt1,rt3,rt3,(163452169,1610430),rt5,(236607461,1070983),rt1,rt2,rt3,rt2,rt5,rt2,rt8,rt0,rt2,rt1,rt2,(227646308,1121619),(129735279,2058376),rt1,(252972041,983424),(145023344,1828011),(144312679,1838719)] [rt869,rt869,rt869,rt869,rt869,rt869,(62445263,4430272),(62445263,4430272),rt1,rt1,(218766678,1171794),rt613,rt613,rt613,(218766678,1171794),rt613,rt613,rt613,rt1,rt613,rt613,(141979468,1873877),(141979468,1873877),(145023344,1828011),(144312679,1838719)],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt5,rt3,rt1,rt0,rt1,rt9,rt1,rt5,rt0,rt6,rt0,rt6,rt0,rt1,rt3,rt1,rt1,rt1,rt0,rt0,(129527571,2061506),rt3,rt2,(144990908,1828500),(144290489,1839054)] [rt4,rt4,rt4,rt4,rt4,rt4,(62095014,4454945),(62095014,4454945),rt3,rt0,rt3,rt614,rt614,rt614,rt3,rt614,rt614,rt614,rt0,rt614,rt614,(139923309,1904860),(141931043,1874607),(144990908,1828500),(144290489,1839054)],
quote90 11937 96463404069 5485242205 131416704 2033040 0 0 0 0 0 0 [rt0,rt5,rt0,(246004896,1017882),rt3,(164003238,1604133),rt3,rt1,rt1,rt3,rt1,rt1,rt2,rt0,rt0,rt0,rt1,rt1,rt3,(227671934,1121474),(129804307,2057336),rt8,rt1,(145034124,1827849),(144320054,1838608)] [rt870,rt870,rt870,rt870,rt870,rt870,(62561661,4422072),(62561661,4422072),rt0,rt0,rt1,rt615,rt615,rt615,(218883076,1171137),rt615,rt615,rt615,(218883076,1171137),rt615,rt615,(141995561,1873635),(141995561,1873635),(145034124,1827849),(144320054,1838608)],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt3,rt9,rt11,rt6,rt6,rt384,rt5,rt3,rt6,rt0,rt3,rt6,rt0,rt9,rt0,rt6,rt5,rt3,rt0,(224429994,1139793),(131223974,2035944),rt0,rt5,(145255820,1824508),(144471724,1836323)] [rt54,rt54,rt54,rt54,rt54,rt54,(64955581,4253434),(64955581,4253434),rt3,rt3,rt0,rt698,rt698,rt698,rt5,rt698,rt698,rt698,rt1,rt698,(105461694,2567350),(139959632,1904312),(142326539,1868647),(145255820,1824508),(144471724,1836323)],
quote90 11937 97941229022 5374432551 150141065 1762533 0 0 0 0 0 0 [rt5,rt6,rt11,rt3,rt0,rt3,rt1,rt6,rt3,rt0,rt3,rt1,rt5,rt3,rt5,rt5,rt54,rt5,rt5,(228758561,1115334),(132731326,2013231),rt2,rt1,(145491210,1820961),(144632762,1833896)] [rt871,rt871,rt871,rt871,rt871,rt871,(67497361,4090191),(67497361,4090191),rt2,rt1,(223818776,1143247),rt616,rt616,rt616,(223818776,1143247),rt616,rt616,rt616,rt1,rt616,rt616,(142677959,1863352),(142677959,1863352),(145491210,1820961),(144632762,1833896)],
quote90 11937 104021658503 2845872123 173623095 1504149 0 0 0 0 0 0 [rt1,rt5,rt2,(310417122,781451),rt1,rt0,rt1,rt2,rt2,rt3,rt2,rt5,rt3,rt1,rt0,rt8,rt5,rt5,rt0,(233229429,1090071),(144774389,1831762),rt2,(257667530,966915),(147371865,1794176),(145919383,1814509)] [rt872,rt872,rt872,rt872,rt872,rt872,(87805027,3110608),(87805027,3110608),rt2,rt8,rt1,rt617,rt617,rt617,(244126442,1028496),rt617,rt617,rt617,rt1,rt617,rt617,(145485652,1821045),(145485652,1821045),(147371865,1794176),(145919383,1814509)],
quote90 11937 92781089910 6116545600 136114276 1962255 0 0 0 0 0 0 [rt0,rt5,rt0,rt9,rt5,rt5,rt5,rt0,rt6,rt0,rt6,rt3,rt1,rt0,rt3,rt3,rt0,rt3,rt2,(224964372,1136774),(130703647,2043784),rt0,(252840877,983886),(145174565,1825732),(144416135,1837161)] [rt873,rt873,rt873,rt873,rt873,rt873,(64078177,4315242),(64078177,4315242),rt6,rt5,rt3,rt618,rt618,rt618,rt3,rt618,rt618,rt618,rt0,rt618,rt618,(140295219,1899256),(142205231,1870475),(145174565,1825732),(144416135,1837161)],
quote90 11937 94423724031 6038775158 146232919 1809785 0 0 0 0 0 0 [rt1,rt0,rt0,rt2,rt0,rt0,rt8,rt0,rt2,rt2,rt1,rt1,rt3,rt1,rt2,rt2,rt0,rt0,rt1,(226172181,1129949),(132120399,2022436),rt2,(254142949,979308),(145395807,1822399),(144567493,1834880)] [rt874,rt874,rt874,rt874,rt874,rt874,(66467182,4154353),(66467182,4154353),(302036086,810918),rt2,(222788597,1149068),rt619,rt619,rt619,(222788597,1149068),rt619,rt619,rt619,(222788597,1149068),rt619,rt619,(141053720,1887826),(142535529,1865498),(145395807,1822399),(144567493,1834880)],
quote90 11937 97719210112 3685419587 147328037 1794677 0 0 0 0 0 0 [rt8,rt0,rt2,rt0,(249344413,999011),(183859992,1419311),rt2,rt1,rt2,rt0,rt1,rt3,rt0,rt1,rt3,rt0,rt3,rt0,rt3,(228595313,1116257),(132291590,2019857),rt1,(255175285,975678),(145422540,1821996),(144585783,1834604)] [rt875,rt875,rt875,rt875,rt875,rt875,(66755853,4136374),(66755853,4136374),rt2,rt1,(223077268,1147437),rt620,rt620,rt620,(223077268,1147437),rt620,rt620,rt620,(223077268,1147437),rt620,rt620,(142575440,1864897),(142575440,1864897),(145422540,1821996),(144585783,1834604)],
quote90 11937 96256496412 2753373540 128795140 2073945 0 0 0 0 0 0 [rt2,rt1,rt1,rt1,rt1,(160731622,1641517),rt1,rt0,rt1,rt1,rt1,rt3,rt1,rt0,rt3,rt1,rt0,rt3,rt3,(227519797,1122334),(129394500,2063511),rt1,(252678329,984457),(144970128,1828813),(144276272,1839268)] [rt876,rt876,rt876,rt876,rt876,rt876,(61870622,4470752),(61870622,4470752),rt2,rt2,(218192037,1175041),rt621,rt621,rt621,rt1,rt621,rt621,rt621,rt1,rt621,rt621,(141900019,1875074),(141900019,1875074),(144970128,1828813),(144276272,1839268)],
quote90 11937 98613222524 5724028312 158655367 1665242 0 0 0 0 0 0 [rt2,rt0,rt2,rt5,rt0,(197996080,1302157),rt0,rt1,rt5,rt0,rt8,rt0,rt0,rt1,rt5,rt1,rt3,rt3,rt1,(229252670,1112542),(134062295,1993175),rt2,(256701428,970312),(145699055,1817829),(144774956,1831754)] [rt877,rt877,rt877,rt877,rt877,rt877,(69741712,3950408),(69741712,3950408),rt1,rt2,(226063127,1130565),rt622,rt622,rt622,rt1,rt622,rt622,rt622,(226063127,1130565),rt622,rt622,(142988258,1858676),(142988258,1858676),(145699055,1817829),(144774956,1831754)]]
private theorem success : checkAll p_2_2_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20203315462524656,38674311173461984,34030307133265496,46258978158401424,28862979174927892,42583665313502144,40790661843566336,48269023296339184⟩,⟨20203314205211556,35276130002035312,29605668541315324,41214632151080808,26002196155481580,38479223847152792,34539686570985152,43552862075598080⟩,⟨16487685132065864,28422060317392084,26287190343405580,33615802382682188,23991916882456028,31632030623769380,29710176234677284,36070179566179528⟩,⟨16487672984183628,27186735650326956,26287178195523344,32857214602664300,23764046945382920,30841199685119624,29710164086795048,35411851283983900⟩,⟨13912481989217356,25698654470177308,25396300621572920,31458236989647748,22092012547562120,29508072859745304,28732919116097868,33969755132546016⟩,⟨13847746354235328,25698654069575992,23099536494500492,30306320085152344,21162520038057988,29075184005783992,26915510025961120,32762520755539996⟩,⟨11736730599073836,23493202298028464,23099522705852648,28965133565508748,20278586235768448,27286523959154580,26621959811816304,31465982092163360⟩,⟨11736729990919044,23493201689873672,21679173084350508,28281141548918920,19566764324555772,26970413212572608,25483215471463444,30721681911677168⟩,⟨6493688287901160,22353014799884988,20258817631509252,27435417506621264,16244598834705458,25997381656004868,23698456501333116,29585678976778076⟩,⟨6493688097825668,20566048242262032,20258817441433760,26626786344702168,16244598644629966,24898476359304084,23698456311257624,28922329775384840⟩,⟨6493687840015612,20566047984451976,20258817183623704,26626786086892112,16244598386819910,24898476101494028,23698456053447568,28922329517574784⟩,⟨6493673734487644,18823741670565220,20258803078095736,25838356783816628,16244584281291942,23827029517006408,23698441947919600,28275550126012020⟩,⟨6493671902446364,18823739838523940,17964613022119774,24669252432900116,15522292779117010,23456413770413932,22123425506058600,27321915173242416⟩,⟨6493671450640196,13775559398396154,13376236122444242,18664765701453572,11910843976642584,17635037680921918,17040277627063174,21385508976238960⟩,⟨5186597188,5139523388119809,5888081866623821,11027600068146442,7128342722870415,12323059080647244,13016419402897048,18211135760673876⟩]
private theorem credit : claim92 p_2_2_2_0_0 mn introIndices startCap (flat92 49465068317444256) qs92 = true := by decide +kernel
private theorem amount : price p_2_2_2_0_0 lg 49465068317444256 ≤ 109937676513421143 := by decide +kernel
theorem cert : Cert p_2_2_2_0_0 vx1 109937676513421143 := approve _ lg mn tickets _ success 49465068317444256 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_2_2_2_0_0 109937676513421143 ≤ 114153100141487360 := by decide +kernel
end p_2_2_2_0_0_v

end
end Band78A1.Early80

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
def pk2_29_12_4_0 : Profile := ⟨HS156, ML356, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_29_12_4_0_seedTab (i : ℕ) : Mass := ML357.getD i (fun _ => 0)
private theorem pk2_29_12_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_4_0.cutWeight 0) i k = pk2_29_12_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_12_4_0.cutWeight 0) pk2_29_12_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_12_4_0_seedLimit_eq : pk2_29_12_4_0.seedLimit = 5298552499 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_4_0.cutWeight 0) pk2_29_12_4_0.history pk2_29_12_4_0_seedTab pk2_29_12_4_0_seedRun]; decide +kernel
private def pk2_29_12_4_0_pointTab (i : ℕ) : Mass := ML358.getD i (fun _ => 0)
private theorem pk2_29_12_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_4_0.cutWeight 2) i k = pk2_29_12_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_12_4_0.cutWeight 2) pk2_29_12_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_12_4_0_pointLimit_eq : pk2_29_12_4_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_4_0.cutWeight 2) (fun _ => pk2_29_12_4_0.initialMass) pk2_29_12_4_0_pointTab pk2_29_12_4_0_pointRun]; decide +kernel
theorem pk2_29_12_4_0_valid : pk2_29_12_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_12_4_0 W49 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_12_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_12_4_0
section Prof_pk2_29_12_8_0
def pk2_29_12_8_0 : Profile := ⟨HS340, ML638, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_29_12_8_0_seedTab (i : ℕ) : Mass := ML639.getD i (fun _ => 0)
private theorem pk2_29_12_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_8_0.cutWeight 0) i k = pk2_29_12_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_12_8_0.cutWeight 0) pk2_29_12_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_12_8_0_seedLimit_eq : pk2_29_12_8_0.seedLimit = 6268676572 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_8_0.cutWeight 0) pk2_29_12_8_0.history pk2_29_12_8_0_seedTab pk2_29_12_8_0_seedRun]; decide +kernel
private def pk2_29_12_8_0_pointTab (i : ℕ) : Mass := ML640.getD i (fun _ => 0)
private theorem pk2_29_12_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_8_0.cutWeight 2) i k = pk2_29_12_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_12_8_0.cutWeight 2) pk2_29_12_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_12_8_0_pointLimit_eq : pk2_29_12_8_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_8_0.cutWeight 2) (fun _ => pk2_29_12_8_0.initialMass) pk2_29_12_8_0_pointTab pk2_29_12_8_0_pointRun]; decide +kernel
theorem pk2_29_12_8_0_valid : pk2_29_12_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_12_8_0 W57 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_12_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_12_8_0
section Prof_pk2_29_13_12_0
def pk2_29_13_12_0 : Profile := ⟨HS157, ML359, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_29_13_12_0_seedTab (i : ℕ) : Mass := ML360.getD i (fun _ => 0)
private theorem pk2_29_13_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_12_0.cutWeight 0) i k = pk2_29_13_12_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_12_0.cutWeight 0) pk2_29_13_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_12_0_seedLimit_eq : pk2_29_13_12_0.seedLimit = 5242008812 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_12_0.cutWeight 0) pk2_29_13_12_0.history pk2_29_13_12_0_seedTab pk2_29_13_12_0_seedRun]; decide +kernel
private def pk2_29_13_12_0_pointTab (i : ℕ) : Mass := ML361.getD i (fun _ => 0)
private theorem pk2_29_13_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_12_0.cutWeight 2) i k = pk2_29_13_12_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_12_0.cutWeight 2) pk2_29_13_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_12_0_pointLimit_eq : pk2_29_13_12_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_12_0.cutWeight 2) (fun _ => pk2_29_13_12_0.initialMass) pk2_29_13_12_0_pointTab pk2_29_13_12_0_pointRun]; decide +kernel
theorem pk2_29_13_12_0_valid : pk2_29_13_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_13_12_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_13_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_13_12_0
section Prof_pk2_29_13_13_0
def pk2_29_13_13_0 : Profile := ⟨HS341, ML641, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_29_13_13_0_seedTab (i : ℕ) : Mass := ML360.getD i (fun _ => 0)
private theorem pk2_29_13_13_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_13_0.cutWeight 0) i k = pk2_29_13_13_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_13_0.cutWeight 0) pk2_29_13_13_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_13_0_seedLimit_eq : pk2_29_13_13_0.seedLimit = 5209048892 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_13_0.cutWeight 0) pk2_29_13_13_0.history pk2_29_13_13_0_seedTab pk2_29_13_13_0_seedRun]; decide +kernel
private def pk2_29_13_13_0_pointTab (i : ℕ) : Mass := ML361.getD i (fun _ => 0)
private theorem pk2_29_13_13_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_13_0.cutWeight 2) i k = pk2_29_13_13_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_13_0.cutWeight 2) pk2_29_13_13_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_13_0_pointLimit_eq : pk2_29_13_13_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_13_0.cutWeight 2) (fun _ => pk2_29_13_13_0.initialMass) pk2_29_13_13_0_pointTab pk2_29_13_13_0_pointRun]; decide +kernel
theorem pk2_29_13_13_0_valid : pk2_29_13_13_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_13_13_0 W54 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_13_13_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_13_13_0
section Prof_pk2_29_13_5_0
def pk2_29_13_5_0 : Profile := ⟨HS158, ML362, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_29_13_5_0_seedTab (i : ℕ) : Mass := ML357.getD i (fun _ => 0)
private theorem pk2_29_13_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_5_0.cutWeight 0) i k = pk2_29_13_5_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_5_0.cutWeight 0) pk2_29_13_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_5_0_seedLimit_eq : pk2_29_13_5_0.seedLimit = 5238583219 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_5_0.cutWeight 0) pk2_29_13_5_0.history pk2_29_13_5_0_seedTab pk2_29_13_5_0_seedRun]; decide +kernel
private def pk2_29_13_5_0_pointTab (i : ℕ) : Mass := ML358.getD i (fun _ => 0)
private theorem pk2_29_13_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_5_0.cutWeight 2) i k = pk2_29_13_5_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_5_0.cutWeight 2) pk2_29_13_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_5_0_pointLimit_eq : pk2_29_13_5_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_5_0.cutWeight 2) (fun _ => pk2_29_13_5_0.initialMass) pk2_29_13_5_0_pointTab pk2_29_13_5_0_pointRun]; decide +kernel
theorem pk2_29_13_5_0_valid : pk2_29_13_5_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_13_5_0 W50 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_13_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_13_5_0
section Prof_pk2_29_13_8_0
def pk2_29_13_8_0 : Profile := ⟨HS342, ML642, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_29_13_8_0_seedTab (i : ℕ) : Mass := ML639.getD i (fun _ => 0)
private theorem pk2_29_13_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_8_0.cutWeight 0) i k = pk2_29_13_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_8_0.cutWeight 0) pk2_29_13_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_8_0_seedLimit_eq : pk2_29_13_8_0.seedLimit = 6187648492 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_8_0.cutWeight 0) pk2_29_13_8_0.history pk2_29_13_8_0_seedTab pk2_29_13_8_0_seedRun]; decide +kernel
private def pk2_29_13_8_0_pointTab (i : ℕ) : Mass := ML640.getD i (fun _ => 0)
private theorem pk2_29_13_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_8_0.cutWeight 2) i k = pk2_29_13_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_8_0.cutWeight 2) pk2_29_13_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_8_0_pointLimit_eq : pk2_29_13_8_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_8_0.cutWeight 2) (fun _ => pk2_29_13_8_0.initialMass) pk2_29_13_8_0_pointTab pk2_29_13_8_0_pointRun]; decide +kernel
theorem pk2_29_13_8_0_valid : pk2_29_13_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_13_8_0 W57 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_13_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_13_8_0
section Prof_pk2_29_16_0_0
def pk2_29_16_0_0 : Profile := ⟨HS159, ML363, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_29_16_0_0_seedTab (i : ℕ) : Mass := ML339.getD i (fun _ => 0)
private theorem pk2_29_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_0_0.cutWeight 0) i k = pk2_29_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_16_0_0.cutWeight 0) pk2_29_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_16_0_0_seedLimit_eq : pk2_29_16_0_0.seedLimit = 6945048334 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_0_0.cutWeight 0) pk2_29_16_0_0.history pk2_29_16_0_0_seedTab pk2_29_16_0_0_seedRun]; decide +kernel
private def pk2_29_16_0_0_pointTab (i : ℕ) : Mass := ML340.getD i (fun _ => 0)
private theorem pk2_29_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_0_0.cutWeight 2) i k = pk2_29_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_16_0_0.cutWeight 2) pk2_29_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_16_0_0_pointLimit_eq : pk2_29_16_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_0_0.cutWeight 2) (fun _ => pk2_29_16_0_0.initialMass) pk2_29_16_0_0_pointTab pk2_29_16_0_0_pointRun]; decide +kernel
theorem pk2_29_16_0_0_valid : pk2_29_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_16_0_0 W45 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_16_0_0
section Prof_pk2_29_16_16_0
def pk2_29_16_16_0 : Profile := ⟨HS343, ML643, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_29_16_16_0_seedTab (i : ℕ) : Mass := ML644.getD i (fun _ => 0)
private theorem pk2_29_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_16_0.cutWeight 0) i k = pk2_29_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_16_16_0.cutWeight 0) pk2_29_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_16_16_0_seedLimit_eq : pk2_29_16_16_0.seedLimit = 6940623867 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_16_0.cutWeight 0) pk2_29_16_16_0.history pk2_29_16_16_0_seedTab pk2_29_16_16_0_seedRun]; decide +kernel
private def pk2_29_16_16_0_pointTab (i : ℕ) : Mass := ML645.getD i (fun _ => 0)
private theorem pk2_29_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_16_0.cutWeight 2) i k = pk2_29_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_16_16_0.cutWeight 2) pk2_29_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_16_16_0_pointLimit_eq : pk2_29_16_16_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_16_0.cutWeight 2) (fun _ => pk2_29_16_16_0.initialMass) pk2_29_16_16_0_pointTab pk2_29_16_16_0_pointRun]; decide +kernel
theorem pk2_29_16_16_0_valid : pk2_29_16_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_16_16_0 W45 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_16_16_0
section Prof_pk2_29_17_0_0
def pk2_29_17_0_0 : Profile := ⟨HS160, ML364, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_29_17_0_0_seedTab (i : ℕ) : Mass := ML339.getD i (fun _ => 0)
private theorem pk2_29_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_0_0.cutWeight 0) i k = pk2_29_17_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_17_0_0.cutWeight 0) pk2_29_17_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_17_0_0_seedLimit_eq : pk2_29_17_0_0.seedLimit = 6864020254 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_0_0.cutWeight 0) pk2_29_17_0_0.history pk2_29_17_0_0_seedTab pk2_29_17_0_0_seedRun]; decide +kernel
private def pk2_29_17_0_0_pointTab (i : ℕ) : Mass := ML340.getD i (fun _ => 0)
private theorem pk2_29_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_0_0.cutWeight 2) i k = pk2_29_17_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_17_0_0.cutWeight 2) pk2_29_17_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_17_0_0_pointLimit_eq : pk2_29_17_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_0_0.cutWeight 2) (fun _ => pk2_29_17_0_0.initialMass) pk2_29_17_0_0_pointTab pk2_29_17_0_0_pointRun]; decide +kernel
theorem pk2_29_17_0_0_valid : pk2_29_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_17_0_0 W45 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_17_0_0
section Prof_pk2_29_17_16_0
def pk2_29_17_16_0 : Profile := ⟨HS344, ML646, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_29_17_16_0_seedTab (i : ℕ) : Mass := ML644.getD i (fun _ => 0)
private theorem pk2_29_17_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_16_0.cutWeight 0) i k = pk2_29_17_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_17_16_0.cutWeight 0) pk2_29_17_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_17_16_0_seedLimit_eq : pk2_29_17_16_0.seedLimit = 6859595787 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_16_0.cutWeight 0) pk2_29_17_16_0.history pk2_29_17_16_0_seedTab pk2_29_17_16_0_seedRun]; decide +kernel
private def pk2_29_17_16_0_pointTab (i : ℕ) : Mass := ML645.getD i (fun _ => 0)
private theorem pk2_29_17_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_16_0.cutWeight 2) i k = pk2_29_17_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_17_16_0.cutWeight 2) pk2_29_17_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_17_16_0_pointLimit_eq : pk2_29_17_16_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_16_0.cutWeight 2) (fun _ => pk2_29_17_16_0.initialMass) pk2_29_17_16_0_pointTab pk2_29_17_16_0_pointRun]; decide +kernel
theorem pk2_29_17_16_0_valid : pk2_29_17_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_17_16_0 W45 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_17_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_17_16_0
section Prof_pk2_29_17_1_0
def pk2_29_17_1_0 : Profile := ⟨HS161, ML365, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_29_17_1_0_seedTab (i : ℕ) : Mass := ML339.getD i (fun _ => 0)
private theorem pk2_29_17_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_1_0.cutWeight 0) i k = pk2_29_17_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_17_1_0.cutWeight 0) pk2_29_17_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_17_1_0_seedLimit_eq : pk2_29_17_1_0.seedLimit = 6765140494 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_1_0.cutWeight 0) pk2_29_17_1_0.history pk2_29_17_1_0_seedTab pk2_29_17_1_0_seedRun]; decide +kernel
private def pk2_29_17_1_0_pointTab (i : ℕ) : Mass := ML340.getD i (fun _ => 0)
private theorem pk2_29_17_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_1_0.cutWeight 2) i k = pk2_29_17_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_17_1_0.cutWeight 2) pk2_29_17_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_17_1_0_pointLimit_eq : pk2_29_17_1_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_1_0.cutWeight 2) (fun _ => pk2_29_17_1_0.initialMass) pk2_29_17_1_0_pointTab pk2_29_17_1_0_pointRun]; decide +kernel
theorem pk2_29_17_1_0_valid : pk2_29_17_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_17_1_0 W45 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_17_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_17_1_0
section Prof_pk2_29_1_0_0
def pk2_29_1_0_0 : Profile := ⟨HS345, ML647, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_29_1_0_0_seedTab (i : ℕ) : Mass := ML354.getD i (fun _ => 0)
private theorem pk2_29_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_0_0.cutWeight 0) i k = pk2_29_1_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_1_0_0.cutWeight 0) pk2_29_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_1_0_0_seedLimit_eq : pk2_29_1_0_0.seedLimit = 6874487181 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_0_0.cutWeight 0) pk2_29_1_0_0.history pk2_29_1_0_0_seedTab pk2_29_1_0_0_seedRun]; decide +kernel
private def pk2_29_1_0_0_pointTab (i : ℕ) : Mass := ML355.getD i (fun _ => 0)
private theorem pk2_29_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_0_0.cutWeight 2) i k = pk2_29_1_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_1_0_0.cutWeight 2) pk2_29_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_1_0_0_pointLimit_eq : pk2_29_1_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_0_0.cutWeight 2) (fun _ => pk2_29_1_0_0.initialMass) pk2_29_1_0_0_pointTab pk2_29_1_0_0_pointRun]; decide +kernel
theorem pk2_29_1_0_0_valid : pk2_29_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_1_0_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_1_0_0
section Prof_pk2_29_1_1_0
def pk2_29_1_1_0 : Profile := ⟨HS162, ML366, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_29_1_1_0_seedTab (i : ℕ) : Mass := ML354.getD i (fun _ => 0)
private theorem pk2_29_1_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_1_0.cutWeight 0) i k = pk2_29_1_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_1_1_0.cutWeight 0) pk2_29_1_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_1_1_0_seedLimit_eq : pk2_29_1_1_0.seedLimit = 6775607421 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_1_0.cutWeight 0) pk2_29_1_1_0.history pk2_29_1_1_0_seedTab pk2_29_1_1_0_seedRun]; decide +kernel
private def pk2_29_1_1_0_pointTab (i : ℕ) : Mass := ML355.getD i (fun _ => 0)
private theorem pk2_29_1_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_1_0.cutWeight 2) i k = pk2_29_1_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_1_1_0.cutWeight 2) pk2_29_1_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_1_1_0_pointLimit_eq : pk2_29_1_1_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_1_0.cutWeight 2) (fun _ => pk2_29_1_1_0.initialMass) pk2_29_1_1_0_pointTab pk2_29_1_1_0_pointRun]; decide +kernel
theorem pk2_29_1_1_0_valid : pk2_29_1_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_1_1_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_1_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_1_1_0
section Prof_pk2_29_21_0_0
def pk2_29_21_0_0 : Profile := ⟨HS346, ML648, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_29_21_0_0_seedTab (i : ℕ) : Mass := ML649.getD i (fun _ => 0)
private theorem pk2_29_21_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_0_0.cutWeight 0) i k = pk2_29_21_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_21_0_0.cutWeight 0) pk2_29_21_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_21_0_0_seedLimit_eq : pk2_29_21_0_0.seedLimit = 6210564612 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_0_0.cutWeight 0) pk2_29_21_0_0.history pk2_29_21_0_0_seedTab pk2_29_21_0_0_seedRun]; decide +kernel
private def pk2_29_21_0_0_pointTab (i : ℕ) : Mass := ML650.getD i (fun _ => 0)
private theorem pk2_29_21_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_0_0.cutWeight 2) i k = pk2_29_21_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_21_0_0.cutWeight 2) pk2_29_21_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_21_0_0_pointLimit_eq : pk2_29_21_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_0_0.cutWeight 2) (fun _ => pk2_29_21_0_0.initialMass) pk2_29_21_0_0_pointTab pk2_29_21_0_0_pointRun]; decide +kernel
theorem pk2_29_21_0_0_valid : pk2_29_21_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_21_0_0 W55 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_21_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_21_0_0
section Prof_pk2_29_21_5_0
def pk2_29_21_5_0 : Profile := ⟨HS163, ML367, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_29_21_5_0_seedTab (i : ℕ) : Mass := ML342.getD i (fun _ => 0)
private theorem pk2_29_21_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_5_0.cutWeight 0) i k = pk2_29_21_5_0_seedTab i k := running_eq_table_fast 25 (pk2_29_21_5_0.cutWeight 0) pk2_29_21_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_21_5_0_seedLimit_eq : pk2_29_21_5_0.seedLimit = 5241707404 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_5_0.cutWeight 0) pk2_29_21_5_0.history pk2_29_21_5_0_seedTab pk2_29_21_5_0_seedRun]; decide +kernel
private def pk2_29_21_5_0_pointTab (i : ℕ) : Mass := ML343.getD i (fun _ => 0)
private theorem pk2_29_21_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_5_0.cutWeight 2) i k = pk2_29_21_5_0_pointTab i k := running_eq_table_fast 25 (pk2_29_21_5_0.cutWeight 2) pk2_29_21_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_21_5_0_pointLimit_eq : pk2_29_21_5_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_5_0.cutWeight 2) (fun _ => pk2_29_21_5_0.initialMass) pk2_29_21_5_0_pointTab pk2_29_21_5_0_pointRun]; decide +kernel
theorem pk2_29_21_5_0_valid : pk2_29_21_5_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_21_5_0 W51 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_21_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_21_5_0
section Prof_pk2_29_24_0_0
def pk2_29_24_0_0 : Profile := ⟨HS347, ML651, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_29_24_0_0_seedTab (i : ℕ) : Mass := ML370.getD i (fun _ => 0)
private theorem pk2_29_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_0_0.cutWeight 0) i k = pk2_29_24_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_0_0.cutWeight 0) pk2_29_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_0_0_seedLimit_eq : pk2_29_24_0_0.seedLimit = 6937239986 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_0_0.cutWeight 0) pk2_29_24_0_0.history pk2_29_24_0_0_seedTab pk2_29_24_0_0_seedRun]; decide +kernel
private def pk2_29_24_0_0_pointTab (i : ℕ) : Mass := ML371.getD i (fun _ => 0)
private theorem pk2_29_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_0_0.cutWeight 2) i k = pk2_29_24_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_0_0.cutWeight 2) pk2_29_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_0_0_pointLimit_eq : pk2_29_24_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_0_0.cutWeight 2) (fun _ => pk2_29_24_0_0.initialMass) pk2_29_24_0_0_pointTab pk2_29_24_0_0_pointRun]; decide +kernel
theorem pk2_29_24_0_0_valid : pk2_29_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_24_0_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_24_0_0
section Prof_pk2_29_24_16_0
def pk2_29_24_16_0 : Profile := ⟨HS164, ML368, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_29_24_16_0_seedTab (i : ℕ) : Mass := ML345.getD i (fun _ => 0)
private theorem pk2_29_24_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_16_0.cutWeight 0) i k = pk2_29_24_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_16_0.cutWeight 0) pk2_29_24_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_16_0_seedLimit_eq : pk2_29_24_16_0.seedLimit = 6932023651 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_16_0.cutWeight 0) pk2_29_24_16_0.history pk2_29_24_16_0_seedTab pk2_29_24_16_0_seedRun]; decide +kernel
private def pk2_29_24_16_0_pointTab (i : ℕ) : Mass := ML346.getD i (fun _ => 0)
private theorem pk2_29_24_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_16_0.cutWeight 2) i k = pk2_29_24_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_16_0.cutWeight 2) pk2_29_24_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_16_0_pointLimit_eq : pk2_29_24_16_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_16_0.cutWeight 2) (fun _ => pk2_29_24_16_0.initialMass) pk2_29_24_16_0_pointTab pk2_29_24_16_0_pointRun]; decide +kernel
theorem pk2_29_24_16_0_valid : pk2_29_24_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_24_16_0 W45 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_24_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_24_16_0
section Prof_pk2_29_24_24_0
def pk2_29_24_24_0 : Profile := ⟨HS348, ML652, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_29_24_24_0_seedTab (i : ℕ) : Mass := ML345.getD i (fun _ => 0)
private theorem pk2_29_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_24_0.cutWeight 0) i k = pk2_29_24_24_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_24_0.cutWeight 0) pk2_29_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_24_0_seedLimit_eq : pk2_29_24_24_0.seedLimit = 6922006417 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_24_0.cutWeight 0) pk2_29_24_24_0.history pk2_29_24_24_0_seedTab pk2_29_24_24_0_seedRun]; decide +kernel
private def pk2_29_24_24_0_pointTab (i : ℕ) : Mass := ML346.getD i (fun _ => 0)
private theorem pk2_29_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_24_0.cutWeight 2) i k = pk2_29_24_24_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_24_0.cutWeight 2) pk2_29_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_24_0_pointLimit_eq : pk2_29_24_24_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_24_0.cutWeight 2) (fun _ => pk2_29_24_24_0.initialMass) pk2_29_24_24_0_pointTab pk2_29_24_24_0_pointRun]; decide +kernel
theorem pk2_29_24_24_0_valid : pk2_29_24_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_24_24_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_24_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_24_24_0
section Prof_pk2_29_24_8_0
def pk2_29_24_8_0 : Profile := ⟨HS165, ML369, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_29_24_8_0_seedTab (i : ℕ) : Mass := ML370.getD i (fun _ => 0)
private theorem pk2_29_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_8_0.cutWeight 0) i k = pk2_29_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_8_0.cutWeight 0) pk2_29_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_8_0_seedLimit_eq : pk2_29_24_8_0.seedLimit = 6926430296 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_8_0.cutWeight 0) pk2_29_24_8_0.history pk2_29_24_8_0_seedTab pk2_29_24_8_0_seedRun]; decide +kernel
private def pk2_29_24_8_0_pointTab (i : ℕ) : Mass := ML371.getD i (fun _ => 0)
private theorem pk2_29_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_8_0.cutWeight 2) i k = pk2_29_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_8_0.cutWeight 2) pk2_29_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_8_0_pointLimit_eq : pk2_29_24_8_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_8_0.cutWeight 2) (fun _ => pk2_29_24_8_0.initialMass) pk2_29_24_8_0_pointTab pk2_29_24_8_0_pointRun]; decide +kernel
theorem pk2_29_24_8_0_valid : pk2_29_24_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_24_8_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_24_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_24_8_0
section Prof_pk2_29_25_0_0
def pk2_29_25_0_0 : Profile := ⟨HS349, ML653, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_29_25_0_0_seedTab (i : ℕ) : Mass := ML370.getD i (fun _ => 0)
private theorem pk2_29_25_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_0_0.cutWeight 0) i k = pk2_29_25_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_0_0.cutWeight 0) pk2_29_25_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_0_0_seedLimit_eq : pk2_29_25_0_0.seedLimit = 6856211906 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_0_0.cutWeight 0) pk2_29_25_0_0.history pk2_29_25_0_0_seedTab pk2_29_25_0_0_seedRun]; decide +kernel
private def pk2_29_25_0_0_pointTab (i : ℕ) : Mass := ML371.getD i (fun _ => 0)
private theorem pk2_29_25_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_0_0.cutWeight 2) i k = pk2_29_25_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_0_0.cutWeight 2) pk2_29_25_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_0_0_pointLimit_eq : pk2_29_25_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_0_0.cutWeight 2) (fun _ => pk2_29_25_0_0.initialMass) pk2_29_25_0_0_pointTab pk2_29_25_0_0_pointRun]; decide +kernel
theorem pk2_29_25_0_0_valid : pk2_29_25_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_0_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_0_0
section Prof_pk2_29_25_16_0
def pk2_29_25_16_0 : Profile := ⟨HS166, ML372, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_29_25_16_0_seedTab (i : ℕ) : Mass := ML345.getD i (fun _ => 0)
private theorem pk2_29_25_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_16_0.cutWeight 0) i k = pk2_29_25_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_16_0.cutWeight 0) pk2_29_25_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_16_0_seedLimit_eq : pk2_29_25_16_0.seedLimit = 6850995571 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_16_0.cutWeight 0) pk2_29_25_16_0.history pk2_29_25_16_0_seedTab pk2_29_25_16_0_seedRun]; decide +kernel
private def pk2_29_25_16_0_pointTab (i : ℕ) : Mass := ML346.getD i (fun _ => 0)
private theorem pk2_29_25_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_16_0.cutWeight 2) i k = pk2_29_25_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_16_0.cutWeight 2) pk2_29_25_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_16_0_pointLimit_eq : pk2_29_25_16_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_16_0.cutWeight 2) (fun _ => pk2_29_25_16_0.initialMass) pk2_29_25_16_0_pointTab pk2_29_25_16_0_pointRun]; decide +kernel
theorem pk2_29_25_16_0_valid : pk2_29_25_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_16_0 W45 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_16_0
section Prof_pk2_29_25_1_0
def pk2_29_25_1_0 : Profile := ⟨HS350, ML654, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_29_25_1_0_seedTab (i : ℕ) : Mass := ML370.getD i (fun _ => 0)
private theorem pk2_29_25_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_1_0.cutWeight 0) i k = pk2_29_25_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_1_0.cutWeight 0) pk2_29_25_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_1_0_seedLimit_eq : pk2_29_25_1_0.seedLimit = 6757332146 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_1_0.cutWeight 0) pk2_29_25_1_0.history pk2_29_25_1_0_seedTab pk2_29_25_1_0_seedRun]; decide +kernel
private def pk2_29_25_1_0_pointTab (i : ℕ) : Mass := ML371.getD i (fun _ => 0)
private theorem pk2_29_25_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_1_0.cutWeight 2) i k = pk2_29_25_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_1_0.cutWeight 2) pk2_29_25_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_1_0_pointLimit_eq : pk2_29_25_1_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_1_0.cutWeight 2) (fun _ => pk2_29_25_1_0.initialMass) pk2_29_25_1_0_pointTab pk2_29_25_1_0_pointRun]; decide +kernel
theorem pk2_29_25_1_0_valid : pk2_29_25_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_1_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_1_0
section Prof_pk2_29_25_24_0
def pk2_29_25_24_0 : Profile := ⟨HS167, ML373, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_29_25_24_0_seedTab (i : ℕ) : Mass := ML345.getD i (fun _ => 0)
private theorem pk2_29_25_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_24_0.cutWeight 0) i k = pk2_29_25_24_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_24_0.cutWeight 0) pk2_29_25_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_24_0_seedLimit_eq : pk2_29_25_24_0.seedLimit = 6840978337 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_24_0.cutWeight 0) pk2_29_25_24_0.history pk2_29_25_24_0_seedTab pk2_29_25_24_0_seedRun]; decide +kernel
private def pk2_29_25_24_0_pointTab (i : ℕ) : Mass := ML346.getD i (fun _ => 0)
private theorem pk2_29_25_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_24_0.cutWeight 2) i k = pk2_29_25_24_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_24_0.cutWeight 2) pk2_29_25_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_24_0_pointLimit_eq : pk2_29_25_24_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_24_0.cutWeight 2) (fun _ => pk2_29_25_24_0.initialMass) pk2_29_25_24_0_pointTab pk2_29_25_24_0_pointRun]; decide +kernel
theorem pk2_29_25_24_0_valid : pk2_29_25_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_24_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_24_0
section Prof_pk2_29_25_25_0
def pk2_29_25_25_0 : Profile := ⟨HS351, ML655, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_29_25_25_0_seedTab (i : ℕ) : Mass := ML345.getD i (fun _ => 0)
private theorem pk2_29_25_25_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_25_0.cutWeight 0) i k = pk2_29_25_25_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_25_0.cutWeight 0) pk2_29_25_25_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_25_0_seedLimit_eq : pk2_29_25_25_0.seedLimit = 6742098577 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_25_0.cutWeight 0) pk2_29_25_25_0.history pk2_29_25_25_0_seedTab pk2_29_25_25_0_seedRun]; decide +kernel
private def pk2_29_25_25_0_pointTab (i : ℕ) : Mass := ML346.getD i (fun _ => 0)
private theorem pk2_29_25_25_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_25_0.cutWeight 2) i k = pk2_29_25_25_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_25_0.cutWeight 2) pk2_29_25_25_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_25_0_pointLimit_eq : pk2_29_25_25_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_25_0.cutWeight 2) (fun _ => pk2_29_25_25_0.initialMass) pk2_29_25_25_0_pointTab pk2_29_25_25_0_pointRun]; decide +kernel
theorem pk2_29_25_25_0_valid : pk2_29_25_25_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_25_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_25_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_25_0
section Prof_pk2_29_25_8_0
def pk2_29_25_8_0 : Profile := ⟨HS168, ML374, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_29_25_8_0_seedTab (i : ℕ) : Mass := ML370.getD i (fun _ => 0)
private theorem pk2_29_25_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_8_0.cutWeight 0) i k = pk2_29_25_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_8_0.cutWeight 0) pk2_29_25_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_8_0_seedLimit_eq : pk2_29_25_8_0.seedLimit = 6845402216 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_8_0.cutWeight 0) pk2_29_25_8_0.history pk2_29_25_8_0_seedTab pk2_29_25_8_0_seedRun]; decide +kernel
private def pk2_29_25_8_0_pointTab (i : ℕ) : Mass := ML371.getD i (fun _ => 0)
private theorem pk2_29_25_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_8_0.cutWeight 2) i k = pk2_29_25_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_8_0.cutWeight 2) pk2_29_25_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_8_0_pointLimit_eq : pk2_29_25_8_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_8_0.cutWeight 2) (fun _ => pk2_29_25_8_0.initialMass) pk2_29_25_8_0_pointTab pk2_29_25_8_0_pointRun]; decide +kernel
theorem pk2_29_25_8_0_valid : pk2_29_25_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_8_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_8_0
section Prof_pk2_29_28_12_0
def pk2_29_28_12_0 : Profile := ⟨HS352, ML656, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_29_28_12_0_seedTab (i : ℕ) : Mass := ML348.getD i (fun _ => 0)
private theorem pk2_29_28_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_12_0.cutWeight 0) i k = pk2_29_28_12_0_seedTab i k := running_eq_table_fast 25 (pk2_29_28_12_0.cutWeight 0) pk2_29_28_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_28_12_0_seedLimit_eq : pk2_29_28_12_0.seedLimit = 5265510814 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_12_0.cutWeight 0) pk2_29_28_12_0.history pk2_29_28_12_0_seedTab pk2_29_28_12_0_seedRun]; decide +kernel
private def pk2_29_28_12_0_pointTab (i : ℕ) : Mass := ML349.getD i (fun _ => 0)
private theorem pk2_29_28_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_12_0.cutWeight 2) i k = pk2_29_28_12_0_pointTab i k := running_eq_table_fast 25 (pk2_29_28_12_0.cutWeight 2) pk2_29_28_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_28_12_0_pointLimit_eq : pk2_29_28_12_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_12_0.cutWeight 2) (fun _ => pk2_29_28_12_0.initialMass) pk2_29_28_12_0_pointTab pk2_29_28_12_0_pointRun]; decide +kernel
theorem pk2_29_28_12_0_valid : pk2_29_28_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_28_12_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_28_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_28_12_0
section Prof_pk2_29_28_4_0
def pk2_29_28_4_0 : Profile := ⟨HS169, ML375, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_29_28_4_0_seedTab (i : ℕ) : Mass := ML376.getD i (fun _ => 0)
private theorem pk2_29_28_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_4_0.cutWeight 0) i k = pk2_29_28_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_28_4_0.cutWeight 0) pk2_29_28_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_28_4_0_seedLimit_eq : pk2_29_28_4_0.seedLimit = 5287546968 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_4_0.cutWeight 0) pk2_29_28_4_0.history pk2_29_28_4_0_seedTab pk2_29_28_4_0_seedRun]; decide +kernel
private def pk2_29_28_4_0_pointTab (i : ℕ) : Mass := ML377.getD i (fun _ => 0)
private theorem pk2_29_28_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_4_0.cutWeight 2) i k = pk2_29_28_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_28_4_0.cutWeight 2) pk2_29_28_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_28_4_0_pointLimit_eq : pk2_29_28_4_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_4_0.cutWeight 2) (fun _ => pk2_29_28_4_0.initialMass) pk2_29_28_4_0_pointTab pk2_29_28_4_0_pointRun]; decide +kernel
theorem pk2_29_28_4_0_valid : pk2_29_28_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_28_4_0 W49 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_28_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_28_4_0
section Prof_pk2_29_28_8_0
def pk2_29_28_8_0 : Profile := ⟨HS353, ML657, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_29_28_8_0_seedTab (i : ℕ) : Mass := ML396.getD i (fun _ => 0)
private theorem pk2_29_28_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_8_0.cutWeight 0) i k = pk2_29_28_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_28_8_0.cutWeight 0) pk2_29_28_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_28_8_0_seedLimit_eq : pk2_29_28_8_0.seedLimit = 6265169214 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_8_0.cutWeight 0) pk2_29_28_8_0.history pk2_29_28_8_0_seedTab pk2_29_28_8_0_seedRun]; decide +kernel
private def pk2_29_28_8_0_pointTab (i : ℕ) : Mass := ML397.getD i (fun _ => 0)
private theorem pk2_29_28_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_8_0.cutWeight 2) i k = pk2_29_28_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_28_8_0.cutWeight 2) pk2_29_28_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_28_8_0_pointLimit_eq : pk2_29_28_8_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_8_0.cutWeight 2) (fun _ => pk2_29_28_8_0.initialMass) pk2_29_28_8_0_pointTab pk2_29_28_8_0_pointRun]; decide +kernel
theorem pk2_29_28_8_0_valid : pk2_29_28_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_28_8_0 W57 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_28_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_28_8_0
section Prof_pk2_29_29_0_0
def pk2_29_29_0_0 : Profile := ⟨HS170, ML378, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_29_29_0_0_seedTab (i : ℕ) : Mass := ML379.getD i (fun _ => 0)
private theorem pk2_29_29_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_0_0.cutWeight 0) i k = pk2_29_29_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_0_0.cutWeight 0) pk2_29_29_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_0_0_seedLimit_eq : pk2_29_29_0_0.seedLimit = 6197463104 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_0_0.cutWeight 0) pk2_29_29_0_0.history pk2_29_29_0_0_seedTab pk2_29_29_0_0_seedRun]; decide +kernel
private def pk2_29_29_0_0_pointTab (i : ℕ) : Mass := ML380.getD i (fun _ => 0)
private theorem pk2_29_29_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_0_0.cutWeight 2) i k = pk2_29_29_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_0_0.cutWeight 2) pk2_29_29_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_0_0_pointLimit_eq : pk2_29_29_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_0_0.cutWeight 2) (fun _ => pk2_29_29_0_0.initialMass) pk2_29_29_0_0_pointTab pk2_29_29_0_0_pointRun]; decide +kernel
theorem pk2_29_29_0_0_valid : pk2_29_29_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_0_0 W53 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_0_0
section Prof_pk2_29_29_12_0
def pk2_29_29_12_0 : Profile := ⟨HS354, ML658, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_29_29_12_0_seedTab (i : ℕ) : Mass := ML348.getD i (fun _ => 0)
private theorem pk2_29_29_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_12_0.cutWeight 0) i k = pk2_29_29_12_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_12_0.cutWeight 0) pk2_29_29_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_12_0_seedLimit_eq : pk2_29_29_12_0.seedLimit = 5238501454 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_12_0.cutWeight 0) pk2_29_29_12_0.history pk2_29_29_12_0_seedTab pk2_29_29_12_0_seedRun]; decide +kernel
private def pk2_29_29_12_0_pointTab (i : ℕ) : Mass := ML349.getD i (fun _ => 0)
private theorem pk2_29_29_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_12_0.cutWeight 2) i k = pk2_29_29_12_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_12_0.cutWeight 2) pk2_29_29_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_12_0_pointLimit_eq : pk2_29_29_12_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_12_0.cutWeight 2) (fun _ => pk2_29_29_12_0.initialMass) pk2_29_29_12_0_pointTab pk2_29_29_12_0_pointRun]; decide +kernel
theorem pk2_29_29_12_0_valid : pk2_29_29_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_12_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_12_0
section Prof_pk2_29_29_13_0
def pk2_29_29_13_0 : Profile := ⟨HS171, ML381, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_29_29_13_0_seedTab (i : ℕ) : Mass := ML348.getD i (fun _ => 0)
private theorem pk2_29_29_13_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_13_0.cutWeight 0) i k = pk2_29_29_13_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_13_0.cutWeight 0) pk2_29_29_13_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_13_0_seedLimit_eq : pk2_29_29_13_0.seedLimit = 5205541534 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_13_0.cutWeight 0) pk2_29_29_13_0.history pk2_29_29_13_0_seedTab pk2_29_29_13_0_seedRun]; decide +kernel
private def pk2_29_29_13_0_pointTab (i : ℕ) : Mass := ML349.getD i (fun _ => 0)
private theorem pk2_29_29_13_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_13_0.cutWeight 2) i k = pk2_29_29_13_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_13_0.cutWeight 2) pk2_29_29_13_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_13_0_pointLimit_eq : pk2_29_29_13_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_13_0.cutWeight 2) (fun _ => pk2_29_29_13_0.initialMass) pk2_29_29_13_0_pointTab pk2_29_29_13_0_pointRun]; decide +kernel
theorem pk2_29_29_13_0_valid : pk2_29_29_13_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_13_0 W54 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_13_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_13_0
section Prof_pk2_29_29_16_0
def pk2_29_29_16_0 : Profile := ⟨HS355, ML659, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_29_29_16_0_seedTab (i : ℕ) : Mass := ML383.getD i (fun _ => 0)
private theorem pk2_29_29_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_16_0.cutWeight 0) i k = pk2_29_29_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_16_0.cutWeight 0) pk2_29_29_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_16_0_seedLimit_eq : pk2_29_29_16_0.seedLimit = 6192246769 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_16_0.cutWeight 0) pk2_29_29_16_0.history pk2_29_29_16_0_seedTab pk2_29_29_16_0_seedRun]; decide +kernel
private def pk2_29_29_16_0_pointTab (i : ℕ) : Mass := ML384.getD i (fun _ => 0)
private theorem pk2_29_29_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_16_0.cutWeight 2) i k = pk2_29_29_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_16_0.cutWeight 2) pk2_29_29_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_16_0_pointLimit_eq : pk2_29_29_16_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_16_0.cutWeight 2) (fun _ => pk2_29_29_16_0.initialMass) pk2_29_29_16_0_pointTab pk2_29_29_16_0_pointRun]; decide +kernel
theorem pk2_29_29_16_0_valid : pk2_29_29_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_16_0 W55 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_16_0
section Prof_pk2_29_29_17_0
def pk2_29_29_17_0 : Profile := ⟨HS172, ML382, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_29_29_17_0_seedTab (i : ℕ) : Mass := ML383.getD i (fun _ => 0)
private theorem pk2_29_29_17_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_17_0.cutWeight 0) i k = pk2_29_29_17_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_17_0.cutWeight 0) pk2_29_29_17_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_17_0_seedLimit_eq : pk2_29_29_17_0.seedLimit = 6093367009 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_17_0.cutWeight 0) pk2_29_29_17_0.history pk2_29_29_17_0_seedTab pk2_29_29_17_0_seedRun]; decide +kernel
private def pk2_29_29_17_0_pointTab (i : ℕ) : Mass := ML384.getD i (fun _ => 0)
private theorem pk2_29_29_17_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_17_0.cutWeight 2) i k = pk2_29_29_17_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_17_0.cutWeight 2) pk2_29_29_17_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_17_0_pointLimit_eq : pk2_29_29_17_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_17_0.cutWeight 2) (fun _ => pk2_29_29_17_0.initialMass) pk2_29_29_17_0_pointTab pk2_29_29_17_0_pointRun]; decide +kernel
theorem pk2_29_29_17_0_valid : pk2_29_29_17_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_17_0 W55 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_17_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_17_0
section Prof_pk2_29_29_1_0
def pk2_29_29_1_0 : Profile := ⟨HS356, ML660, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_29_29_1_0_seedTab (i : ℕ) : Mass := ML379.getD i (fun _ => 0)
private theorem pk2_29_29_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_1_0.cutWeight 0) i k = pk2_29_29_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_1_0.cutWeight 0) pk2_29_29_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_1_0_seedLimit_eq : pk2_29_29_1_0.seedLimit = 6098583344 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_1_0.cutWeight 0) pk2_29_29_1_0.history pk2_29_29_1_0_seedTab pk2_29_29_1_0_seedRun]; decide +kernel
private def pk2_29_29_1_0_pointTab (i : ℕ) : Mass := ML380.getD i (fun _ => 0)
private theorem pk2_29_29_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_1_0.cutWeight 2) i k = pk2_29_29_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_1_0.cutWeight 2) pk2_29_29_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_1_0_pointLimit_eq : pk2_29_29_1_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_1_0.cutWeight 2) (fun _ => pk2_29_29_1_0.initialMass) pk2_29_29_1_0_pointTab pk2_29_29_1_0_pointRun]; decide +kernel
theorem pk2_29_29_1_0_valid : pk2_29_29_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_1_0 W53 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_1_0
section Prof_pk2_29_29_20_0
def pk2_29_29_20_0 : Profile := ⟨HS173, ML385, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_29_29_20_0_seedTab (i : ℕ) : Mass := ML386.getD i (fun _ => 0)
private theorem pk2_29_29_20_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_20_0.cutWeight 0) i k = pk2_29_29_20_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_20_0.cutWeight 0) pk2_29_29_20_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_20_0_seedLimit_eq : pk2_29_29_20_0.seedLimit = 5255321273 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_20_0.cutWeight 0) pk2_29_29_20_0.history pk2_29_29_20_0_seedTab pk2_29_29_20_0_seedRun]; decide +kernel
private def pk2_29_29_20_0_pointTab (i : ℕ) : Mass := ML387.getD i (fun _ => 0)
private theorem pk2_29_29_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_20_0.cutWeight 2) i k = pk2_29_29_20_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_20_0.cutWeight 2) pk2_29_29_20_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_20_0_pointLimit_eq : pk2_29_29_20_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_20_0.cutWeight 2) (fun _ => pk2_29_29_20_0.initialMass) pk2_29_29_20_0_pointTab pk2_29_29_20_0_pointRun]; decide +kernel
theorem pk2_29_29_20_0_valid : pk2_29_29_20_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_20_0 W56 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_20_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_20_0
section Prof_pk2_29_29_21_0
def pk2_29_29_21_0 : Profile := ⟨HS357, ML661, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_29_29_21_0_seedTab (i : ℕ) : Mass := ML386.getD i (fun _ => 0)
private theorem pk2_29_29_21_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_21_0.cutWeight 0) i k = pk2_29_29_21_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_21_0.cutWeight 0) pk2_29_29_21_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_21_0_seedLimit_eq : pk2_29_29_21_0.seedLimit = 5222361353 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_21_0.cutWeight 0) pk2_29_29_21_0.history pk2_29_29_21_0_seedTab pk2_29_29_21_0_seedRun]; decide +kernel
private def pk2_29_29_21_0_pointTab (i : ℕ) : Mass := ML387.getD i (fun _ => 0)
private theorem pk2_29_29_21_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_21_0.cutWeight 2) i k = pk2_29_29_21_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_21_0.cutWeight 2) pk2_29_29_21_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_21_0_pointLimit_eq : pk2_29_29_21_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_21_0.cutWeight 2) (fun _ => pk2_29_29_21_0.initialMass) pk2_29_29_21_0_pointTab pk2_29_29_21_0_pointRun]; decide +kernel
theorem pk2_29_29_21_0_valid : pk2_29_29_21_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_21_0 W73 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_21_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_21_0
section Prof_pk2_29_29_24_0
def pk2_29_29_24_0 : Profile := ⟨HS174, ML388, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_29_29_24_0_seedTab (i : ℕ) : Mass := ML389.getD i (fun _ => 0)
private theorem pk2_29_29_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_24_0.cutWeight 0) i k = pk2_29_29_24_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_24_0.cutWeight 0) pk2_29_29_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_24_0_seedLimit_eq : pk2_29_29_24_0.seedLimit = 6179717255 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_24_0.cutWeight 0) pk2_29_29_24_0.history pk2_29_29_24_0_seedTab pk2_29_29_24_0_seedRun]; decide +kernel
private def pk2_29_29_24_0_pointTab (i : ℕ) : Mass := ML390.getD i (fun _ => 0)
private theorem pk2_29_29_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_24_0.cutWeight 2) i k = pk2_29_29_24_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_24_0.cutWeight 2) pk2_29_29_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_24_0_pointLimit_eq : pk2_29_29_24_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_24_0.cutWeight 2) (fun _ => pk2_29_29_24_0.initialMass) pk2_29_29_24_0_pointTab pk2_29_29_24_0_pointRun]; decide +kernel
theorem pk2_29_29_24_0_valid : pk2_29_29_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_24_0 W53 (by decide +kernel)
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

private def quote90 (z x y q t a b c d f n : Nat) (v w : List (Nat × Nat)) : Ticket :=
  ⟨z,x,y,q,t,a,b,c,d,f,n,v.map Prod.fst,v.map Prod.snd,w.map Prod.fst,w.map Prod.snd⟩
private def vx0:Vec:=![0,0,0,0]
private def vx1:Vec:=![5000000000000,1490000000000,0,0]
private def vx2:Vec:=![904854541683,116042192301,3219924375,646892395]
private def vx3:Vec:=![405211970651,72710841571,2561760545,719101610]
private def vx4:Vec:=![1294739629453,116673288390,19536075448,714398328]
private def vx5:Vec:=![2044025258485,144073301639,19536084159,714398643]
private def vx6:Vec:=![2044025258484,144073344456,19536084092,714398587]
private def vx7:Vec:=![2044025258484,144073288906,19536084092,714398587]
private def vx8:Vec:=![1706379934429,131726217913,19536080253,714398446]
private def vx9:Vec:=![650488125176,98710238837,2660397319,707385268]
private def vx10:Vec:=![1706379934429,131726208490,19536080265,714398328]
private def vx11:Vec:=![1578100225174,122989368746,23811646468,580765451]
private def vx12:Vec:=![1294739629453,116673552248,19536075448,714398328]
private def vx13:Vec:=![23136688578751,0,0,0]
private def vx14:Vec:=![0,0,0,848515396]
private def vx15:Vec:=![22856032845581,0,0,0]
private def vx16:Vec:=![2706974110945,147432713388,25872311834,531601442]
private def vx17:Vec:=![2079830228298,135226564229,23811651342,580764799]
private def vx18:Vec:=![1294739629451,116673508795,19536075546,714398350]
private def vx19:Vec:=![22909134300221,0,0,0]
private def vx20:Vec:=![1706379934428,131726208490,19536080265,714398328]
private def vx21:Vec:=![1294739629451,116673508797,19536075546,714398350]
private def vx22:Vec:=![339162335895,51041092743,8669967009,546762889]
private def vx23:Vec:=![767009209252,58285707578,12759172987,270022592]
private def vx24:Vec:=![2044025258484,144073301639,19536084159,714398643]
private def vx25:Vec:=![2044025258484,144073551211,19536084159,714398643]
private def vx26:Vec:=![2044025258484,144073301640,19536084159,714398643]
private def vx27:Vec:=![2044025258484,144073551211,19536084160,714398643]
private def vx28:Vec:=![2044025258484,144073301638,19536084159,714398643]
private def vx29:Vec:=![1706379934428,131726219700,19536080253,714398421]
private def vx30:Vec:=![1294739629451,116673524755,19536075455,714398485]
private def vx31:Vec:=![899820796631,116415686661,3171813642,652093889]
private def vx32:Vec:=![0,0,0,1073790541]
private def vx33:Vec:=![2044025245432,144073273967,19536084108,714399068]
private def vx34:Vec:=![2044025245432,144073304069,19536084108,714399711]
private def vx35:Vec:=![2044025245432,144073273968,19536084108,714399068]
private def vx36:Vec:=![1294739629452,116673288390,19536075546,714398350]
private def vx37:Vec:=![1706379934428,131726375621,19536080253,714398446]
private def vx38:Vec:=![1294739629451,116673288390,19536076041,714398350]
private def vx39:Vec:=![1294739629452,116673288390,19536076041,714398350]
private def vx40:Vec:=![1706379934429,131726208490,19536080265,714399218]
private def vx41:Vec:=![858389821530,36075768668,13420047148,0]
private def vx42:Vec:=![0,0,0,1466105562]
private def vx43:Vec:=![1294739629452,116673552248,19536075448,714398328]
private def vx44:Vec:=![1436494784801,54320831969,19386698828,319950399]
private def vx45:Vec:=![2706974110946,147432658804,25872311834,531600714]
private def vx46:Vec:=![767009209252,58285707578,12759173074,270022592]
private def vx47:Vec:=![679720457806,104297495296,6496524718,0]
private def vx48:Vec:=![2044025258485,144073551211,19536084092,714398587]
private def vx49:Vec:=![2044025245432,144073304069,19536084108,714399710]
private def vx50:Vec:=![738601137007,59411246451,13243075954,259539130]
private def vx51:Vec:=![2079830228299,135551046305,23811651342,580764076]
private def vx52:Vec:=![1706379934428,131726217913,19536080253,714398446]
private def vx53:Vec:=![1578100225172,122989504820,23811646521,580765432]
private def vx54:Vec:=![693339279800,59411799342,14014070245,259534836]
private def vx55:Vec:=![594651716800,55292408863,12524991377,305435323]
private def vx56:Vec:=![2079830228298,135226615788,23811651240,580765174]
private def vx57:Vec:=![0,105328359122,0,0]
private def vx58:Vec:=![1578100225174,122989368746,23811646468,580764693]
private def vx59:Vec:=![22909134300221,141600058291,0,0]
private def vx60:Vec:=![1578100225173,122989368746,23811646468,580764693]
private def vx61:Vec:=![1578100225172,122989504822,23811646521,580765432]
private def vx62:Vec:=![0,0,0,1252933243]
private def vx63:Vec:=![2079830228299,135226615790,23811651240,580765174]
private def vx64:Vec:=![0,0,740841816,0]
private def vx65:Vec:=![0,11538694544,5714047903,0]
private def vx66:Vec:=![2190191190738,143888715084,21130388438,665252368]
private def vx67:Vec:=![2701267335955,147375235750,25817769034,532901796]
private def vx68:Vec:=![23136688578751,170838335773,0,0]
private def vx69:Vec:=![0,11538694544,30962751827,0]
private def vx70:Vec:=![2079830228298,135226564230,23811651375,580764799]
private def vx71:Vec:=![1578100225172,122989399247,23811646511,580764467]
private def vx72:Vec:=![0,0,0,943914744]
private def vx73:Vec:=![339162325881,51041126941,8669967149,546762889]
private def vx74:Vec:=![2171285159858,144480360298,22729981199,671514828]
private def vx75:Vec:=![2342662260484,146203717332,25263680204,620333964]
private def vx76:Vec:=![3153358527655,156048018418,30138694949,452860732]
private def vx77:Vec:=![2198087592355,144568671256,22880653749,662636870]
private def vx78:Vec:=![339162330499,51041105761,8669967115,546763225]
private def vx79:Vec:=![767009209252,58285707578,12759173040,270022592]
private def vx80:Vec:=![0,0,11172860838,0]
private def vx81:Vec:=![2044025245433,144073483330,19536084108,714399068]
private def vx82:Vec:=![693339279802,59411799342,14014070270,259534836]
private def vx83:Vec:=![594651716802,55292408863,12524991395,305435323]
private def vx84:Vec:=![1411822016453,118836421723,21497582524,652442010]
private def vx85:Vec:=![1501512141878,121000169884,22934256240,612627364]
private def vx86:Vec:=![1955037902453,135334493252,29585367079,467899216]
private def vx87:Vec:=![1578100225173,122989399245,23811646521,580764468]
private def vx88:Vec:=![2079830228299,135226508722,23811651240,580764910]
private def vx89:Vec:=![2079830228299,135226589619,23811651826,580765433]
private def rt0:Nat×Nat:=(170456489,1530393)
private def rt1:Nat×Nat:=(202924386,1261313)
private def rt2:Nat×Nat:=(146945252,1799051)
private def rt3:Nat×Nat:=(250671290,991514)
private def rt4:Nat×Nat:=(86442744,3161050)
private def rt5:Nat×Nat:=(129133709,2067441)
private def rt6:Nat×Nat:=(105361200,2569748)
private def rt7:Nat×Nat:=(115173309,2335649)
private def rt8:Nat×Nat:=(114479148,2352211)
private def rt9:Nat×Nat:=(86060491,3176650)
private def rt10:Nat×Nat:=(69301710,3977812)
private def rt11:Nat×Nat:=(327800896,720331)
private def rt12:Nat×Nat:=(103936890,2603729)
private def rt13:Nat×Nat:=(66983923,4122169)
private def rt14:Nat×Nat:=(81309175,3370551)
private def rt15:Nat×Nat:=(75620807,3634526)
private def rt16:Nat×Nat:=(71187020,3870561)
private def rt17:Nat×Nat:=(76993370,3569377)
private def rt18:Nat×Nat:=(133356951,2003804)
private def rt19:Nat×Nat:=(114237810,2357968)
private def rt20:Nat×Nat:=(76034605,3614885)
private def rt21:Nat×Nat:=(94698056,2871715)
private def rt22:Nat×Nat:=(115188429,2335359)
private def rt23:Nat×Nat:=(75674108,3631996)
private def rt24:Nat×Nat:=(99072233,2744836)
private def rt25:Nat×Nat:=(143752787,1847156)
private def rt26:Nat×Nat:=(98939002,2748700)
private def rt27:Nat×Nat:=(52610033,5281656)
private def rt28:Nat×Nat:=(70703865,3896952)
private def rt29:Nat×Nat:=(49697842,5601166)
private def rt30:Nat×Nat:=(73344316,3752724)
private def rt31:Nat×Nat:=(66755472,4136398)
private def rt32:Nat×Nat:=(124638034,2153812)
private def rt33:Nat×Nat:=(120593060,2231524)
private def rt34:Nat×Nat:=(79877205,3432495)
private def rt35:Nat×Nat:=(85683555,3192032)
private def rt36:Nat×Nat:=(162671243,1619353)
private def rt37:Nat×Nat:=(150889197,1753984)
private def rt38:Nat×Nat:=(178063838,1467347)
private def rt39:Nat×Nat:=(50134267,5549324)
private def rt40:Nat×Nat:=(70369262,3915229)
private def rt41:Nat×Nat:=(159145382,1659643)
private def rt42:Nat×Nat:=(94187686,2889403)
private def rt43:Nat×Nat:=(131771359,2027696)
private def rt44:Nat×Nat:=(184074986,1417529)
private def rt45:Nat×Nat:=(164901219,1593872)
private def rt46:Nat×Nat:=(139001890,1918744)
private def rt47:Nat×Nat:=(143556490,1850114)
private def rt48:Nat×Nat:=(135137076,1976980)
private def rt49:Nat×Nat:=(92383772,2951922)
private def rt50:Nat×Nat:=(70519449,3907026)
private def rt51:Nat×Nat:=(99016711,2746446)
private def rt52:Nat×Nat:=(92301423,2954776)
private def rt53:Nat×Nat:=(197334121,1307643)
private def rt54:Nat×Nat:=(92624171,2943590)
private def rt55:Nat×Nat:=(89300947,3058763)
private def rt56:Nat×Nat:=(93952079,2897569)
private def rt57:Nat×Nat:=(89924229,3037162)
private def rt58:Nat×Nat:=(120593006,2231525)
private def rt59:Nat×Nat:=(143224833,1855111)
private def rt60:Nat×Nat:=(78830843,3482161)
private def rt61:Nat×Nat:=(107610513,2516083)
private def rt62:Nat×Nat:=(98828143,2751916)
private def rt63:Nat×Nat:=(94390203,2882385)
private def rt64:Nat×Nat:=(130629444,2044903)
private def rt65:Nat×Nat:=(133363787,2003701)
private def rt66:Nat×Nat:=(137896872,1935395)
private def rt67:Nat×Nat:=(178925601,1460205)
private def rt68:Nat×Nat:=(120593035,2231525)
private def rt69:Nat×Nat:=(212111390,1209401)
private def rt70:Nat×Nat:=(56224555,4936159)
private def rt71:Nat×Nat:=(64640106,4275657)
private def rt72:Nat×Nat:=(62295200,4440843)
private def rt73:Nat×Nat:=(197334033,1307644)
private def rt74:Nat×Nat:=(72130133,3819046)
private def rt75:Nat×Nat:=(85027329,3218813)
private def rt76:Nat×Nat:=(50105167,5552780)
private def rt77:Nat×Nat:=(92647763,2942772)
private def rt78:Nat×Nat:=(70215956,3923603)
private def rt79:Nat×Nat:=(94259699,2886907)
private def rt80:Nat×Nat:=(70970726,3882376)
private def rt81:Nat×Nat:=(100247837,2710736)
private def rt82:Nat×Nat:=(73774600,3729221)
private def rt83:Nat×Nat:=(130527287,2046442)
private def rt84:Nat×Nat:=(92327484,2953872)
private def rt85:Nat×Nat:=(135816575,1966741)
private def rt86:Nat×Nat:=(79310016,3459417)
private def rt87:Nat×Nat:=(91821845,2971396)
private def rt88:Nat×Nat:=(72174219,3816638)
private def rt89:Nat×Nat:=(65768133,4197891)
private def rt90:Nat×Nat:=(91824627,2971300)
private def rt91:Nat×Nat:=(87800835,3110753)
private def rt92:Nat×Nat:=(92958109,2932017)
private def rt93:Nat×Nat:=(52397154,5304672)
private def rt94:Nat×Nat:=(59981979,4619198)
private def rt95:Nat×Nat:=(70490985,3908580)
private def rt96:Nat×Nat:=(90364877,3021891)
private def rt97:Nat×Nat:=(88048278,3102177)
private def rt98:Nat×Nat:=(129645589,2059728)
private def rt99:Nat×Nat:=(183819675,1419645)
private def rt100:Nat×Nat:=(60967165,4541261)
private def rt101:Nat×Nat:=(57940582,4784677)
private def rt102:Nat×Nat:=(87409312,3124322)
private def rt103:Nat×Nat:=(150242275,1761377)
private def rt104:Nat×Nat:=(168336106,1554622)
private def rt105:Nat×Nat:=(99627748,2728722)
private def rt106:Nat×Nat:=(82976916,3302490)
private def rt107:Nat×Nat:=(86399561,3162812)
private def rt108:Nat×Nat:=(74079527,3712565)
private def rt109:Nat×Nat:=(102859197,2634989)
private def rt110:Nat×Nat:=(88107081,3100139)
private def rt111:Nat×Nat:=(94076827,2893245)
private def rt112:Nat×Nat:=(68293373,4040614)
private def rt113:Nat×Nat:=(87262262,3129418)
private def rt114:Nat×Nat:=(97170829,2799989)
private def rt115:Nat×Nat:=(88499318,3086546)
private def rt116:Nat×Nat:=(88388459,3090388)
private def rt117:Nat×Nat:=(85534646,3198109)
private def rt118:Nat×Nat:=(196648952,1313321)
private def rt119:Nat×Nat:=(190256413,1366300)
private def rt120:Nat×Nat:=(191584321,1355295)
private def rt121:Nat×Nat:=(159705574,1653241)
private def rt122:Nat×Nat:=(146985420,1798592)
private def rt123:Nat×Nat:=(92068130,2962861)
private def rt124:Nat×Nat:=(71303730,3864186)
private def rt125:Nat×Nat:=(74214819,3705175)
private def rt126:Nat×Nat:=(71416064,3858050)
private def rt127:Nat×Nat:=(54508736,5095690)
private def rt128:Nat×Nat:=(197334081,1307643)
private def rt129:Nat×Nat:=(91752854,2973787)
private def rt130:Nat×Nat:=(80191833,3417561)
private def rt131:Nat×Nat:=(90752092,3008471)
private def rt132:Nat×Nat:=(79574257,3446875)
private def rt133:Nat×Nat:=(96490384,2819726)
private def rt134:Nat×Nat:=(89949199,3036297)
private def rt135:Nat×Nat:=(93635813,2908530)
private def rt136:Nat×Nat:=(89775783,3042307)
private def rt137:Nat×Nat:=(93295698,2920317)
private def rt138:Nat×Nat:=(88627355,3082108)
private def rt139:Nat×Nat:=(60315086,4592846)
private def rt140:Nat×Nat:=(79868210,3432922)
private def rt141:Nat×Nat:=(92308687,2954524)
private def rt142:Nat×Nat:=(80096559,3422084)
private def rt143:Nat×Nat:=(91515402,2982017)
private def rt144:Nat×Nat:=(79724477,3439745)
private def rt145:Nat×Nat:=(136775965,1952285)
private def rt146:Nat×Nat:=(134207349,1990990)
private def rt147:Nat×Nat:=(138473981,1926699)
private def rt148:Nat×Nat:=(117856836,2284093)
private def rt149:Nat×Nat:=(119386656,2254702)
private def rt150:Nat×Nat:=(138832279,1921300)
private def rt151:Nat×Nat:=(129660574,2059502)
private def rt152:Nat×Nat:=(102641949,2641291)
private def rt153:Nat×Nat:=(108264849,2500472)
private def rt154:Nat×Nat:=(129397669,2063463)
private def rt155:Nat×Nat:=(63803673,4334579)
private def rt156:Nat×Nat:=(133859052,1996238)
private def rt157:Nat×Nat:=(138235699,1930289)
private def rt158:Nat×Nat:=(81810614,3350087)
private def rt159:Nat×Nat:=(92008701,2964921)
private def rt160:Nat×Nat:=(77777790,3532144)
private def rt161:Nat×Nat:=(168354789,1554409)
private def rt162:Nat×Nat:=(134187230,1991293)
private def rt163:Nat×Nat:=(134889156,1980716)
private def rt164:Nat×Nat:=(135826827,1966587)
private def rt165:Nat×Nat:=(69610023,3958610)
private def rt166:Nat×Nat:=(97815051,2781302)
private def rt167:Nat×Nat:=(135646964,1969297)
private def rt168:Nat×Nat:=(146985449,1798592)
private def rt169:Nat×Nat:=(86967603,3139630)
private def rt170:Nat×Nat:=(132755461,2012867)
private def rt171:Nat×Nat:=(112971090,2388190)
private def rt172:Nat×Nat:=(122400480,2196800)
private def rt173:Nat×Nat:=(146046954,1812587)
private def rt174:Nat×Nat:=(139458110,1911870)
private def rt175:Nat×Nat:=(84627887,3235114)
private def rt176:Nat×Nat:=(55601490,4991160)
private def rt177:Nat×Nat:=(107007885,2530461)
private def rt178:Nat×Nat:=(130654359,2044527)
private def rt179:Nat×Nat:=(124065515,2164811)
private def rt180:Nat×Nat:=(77543771,3543252)
private def rt181:Nat×Nat:=(41046386,6810686)
private def rt182:Nat×Nat:=(67310530,4101827)
private def rt183:Nat×Nat:=(149957806,1764627)
private def rt184:Nat×Nat:=(187837330,1386348)
private def rt185:Nat×Nat:=(117056486,2299469)
private def rt186:Nat×Nat:=(135150317,1976781)
private def rt187:Nat×Nat:=(94127381,2891493)
private def rt188:Nat×Nat:=(68017499,4057796)
private def rt189:Nat×Nat:=(84777026,3229028)
private def rt190:Nat×Nat:=(156271080,1692487)
private def rt191:Nat×Nat:=(157404562,1679535)
private def rt192:Nat×Nat:=(178684263,1462205)
private def rt193:Nat×Nat:=(81142838,3377339)
private def rt194:Nat×Nat:=(99236670,2740066)
private def rt195:Nat×Nat:=(87542235,3119715)
private def rt196:Nat×Nat:=(51924385,5355785)
private def rt197:Nat×Nat:=(85148980,3213848)
private def rt198:Nat×Nat:=(119110562,2260006)
private def rt199:Nat×Nat:=(127817917,2092720)
private def rt200:Nat×Nat:=(162102636,1625851)
private def rt201:Nat×Nat:=(142983495,1858748)
private def rt202:Nat×Nat:=(131725357,2028389)
private def rt203:Nat×Nat:=(79282660,3460715)
private def rt204:Nat×Nat:=(72496396,3799040)
private def rt205:Nat×Nat:=(92104604,2961597)
private def rt206:Nat×Nat:=(137110667,1947242)
private def rt207:Nat×Nat:=(140352091,1898399)
private def rt208:Nat×Nat:=(127263974,2103362)
private def rt209:Nat×Nat:=(79250811,3462227)
private def rt210:Nat×Nat:=(96490369,2819727)
private def rt211:Nat×Nat:=(86722981,3149613)
private def rt212:Nat×Nat:=(77798909,3531142)
private def rt213:Nat×Nat:=(91872899,2969627)
private def rt214:Nat×Nat:=(99161704,2742241)
private def rt215:Nat×Nat:=(92787235,2937939)
private def rt216:Nat×Nat:=(93193291,2923866)
private def rt217:Nat×Nat:=(98948825,2748415)
private def rt218:Nat×Nat:=(211870052,1210765)
private def rt219:Nat×Nat:=(197803404,1303754)
private def rt220:Nat×Nat:=(137372545,1943296)
private def rt221:Nat×Nat:=(69859223,3943089)
private def rt222:Nat×Nat:=(230989193,1102730)
private def rt223:Nat×Nat:=(88258770,3094882)
private def rt224:Nat×Nat:=(85658493,3193055)
private def rt225:Nat×Nat:=(81724463,3353603)
private def rt226:Nat×Nat:=(82472616,3323071)
private def rt227:Nat×Nat:=(142087920,1872243)
private def rt228:Nat×Nat:=(142953232,1859204)
private def rt229:Nat×Nat:=(167092840,1568829)
private def rt230:Nat×Nat:=(165086410,1591756)
private def rt231:Nat×Nat:=(240521619,1048866)
private def rt232:Nat×Nat:=(88329557,3092429)
private def rt233:Nat×Nat:=(108564552,2493322)
private def rt234:Nat×Nat:=(82409475,3325647)
private def rt235:Nat×Nat:=(46903210,5944064)
private def rt236:Nat×Nat:=(76914930,3573100)
private def rt237:Nat×Nat:=(116636857,2307531)
private def rt238:Nat×Nat:=(129948144,2055169)
private def rt239:Nat×Nat:=(128947382,2071021)
private def rt240:Nat×Nat:=(128144489,2086446)
private def rt241:Nat×Nat:=(115521666,2328956)
private def rt242:Nat×Nat:=(191268054,1357916)
private def rt243:Nat×Nat:=(142831105,1861044)
private def rt244:Nat×Nat:=(143461670,1851543)
private def rt245:Nat×Nat:=(134393891,1988179)
private def rt246:Nat×Nat:=(138493452,1926405)
private def rt247:Nat×Nat:=(117384674,2293164)
private def rt248:Nat×Nat:=(157742151,1675677)
private def rt249:Nat×Nat:=(134121957,1992276)
private def rt250:Nat×Nat:=(138415562,1927579)
private def rt251:Nat×Nat:=(110307199,2451746)
private def rt252:Nat×Nat:=(128592742,2077834)
private def rt253:Nat×Nat:=(89131202,3064646)
private def rt254:Nat×Nat:=(62054866,4457773)
private def rt255:Nat×Nat:=(77345199,3552677)
private def rt256:Nat×Nat:=(170280320,1532406)
private def rt257:Nat×Nat:=(170767162,1527818)
private def rt258:Nat×Nat:=(169973878,1535908)
private def rt259:Nat×Nat:=(128902404,2071885)
private def rt260:Nat×Nat:=(135308137,1974403)
private def rt261:Nat×Nat:=(134685674,1983782)
private def rt262:Nat×Nat:=(134970809,1979486)
private def rt263:Nat×Nat:=(138996290,1918828)
private def rt264:Nat×Nat:=(136000913,1963964)
private def rt265:Nat×Nat:=(139592870,1909839)
private def rt266:Nat×Nat:=(110537224,2446258)
private def rt267:Nat×Nat:=(130509426,2046711)
private def rt268:Nat×Nat:=(136407555,1957836)
private def rt269:Nat×Nat:=(203332082,1259009)
private def rt270:Nat×Nat:=(186041274,1401233)
private def rt271:Nat×Nat:=(159368892,1657089)
private def rt272:Nat×Nat:=(100247866,2710735)
private def rt273:Nat×Nat:=(157557880,1677783)
private def rt274:Nat×Nat:=(99072815,2744819)
private def rt275:Nat×Nat:=(92327757,2953863)
private def rt276:Nat×Nat:=(131619180,2029989)
private def rt277:Nat×Nat:=(137166776,1946396)
private def rt278:Nat×Nat:=(170084695,1534641)
private def rt279:Nat×Nat:=(92746993,2939333)
private def rt280:Nat×Nat:=(100247839,2710736)
private def rt281:Nat×Nat:=(99072244,2744836)
private def rt282:Nat×Nat:=(91872905,2969627)
private def rt283:Nat×Nat:=(99030515,2746046)
private def rt284:Nat×Nat:=(92798500,2937548)
private def rt285:Nat×Nat:=(93217966,2923011)
private def rt286:Nat×Nat:=(82057933,3339994)
private def rt287:Nat×Nat:=(79125466,3468177)
private def rt288:Nat×Nat:=(73913106,3721655)
private def rt289:Nat×Nat:=(96490519,2819722)
private def rt290:Nat×Nat:=(82058003,3339991)
private def rt291:Nat×Nat:=(100247865,2710735)
private def rt292:Nat×Nat:=(94688054,2872062)
private def rt293:Nat×Nat:=(61003363,4538397)
private def rt294:Nat×Nat:=(117477950,2291372)
private def rt295:Nat×Nat:=(169966649,1535990)
private def rt296:Nat×Nat:=(87603938,3117577)
private def rt297:Nat×Nat:=(46448258,6003191)
private def rt298:Nat×Nat:=(76168871,3608512)
private def rt299:Nat×Nat:=(149414647,1770834)
private def rt300:Nat×Nat:=(240521668,1048865)
private def rt301:Nat×Nat:=(118214359,2277224)
private def rt302:Nat×Nat:=(118718811,2267533)
private def rt303:Nat×Nat:=(189003151,1376686)
private def rt304:Nat×Nat:=(163608157,1608647)
private def rt305:Nat×Nat:=(110261049,2452847)
private def rt306:Nat×Nat:=(121532919,2213468)
private def rt307:Nat×Nat:=(121938976,2205667)
private def rt308:Nat×Nat:=(127694509,2095091)
private def rt309:Nat×Nat:=(152671215,1733622)
private def rt310:Nat×Nat:=(151569741,1746208)
private def rt311:Nat×Nat:=(69712932,3952200)
private def rt312:Nat×Nat:=(114536518,2350842)
private def rt313:Nat×Nat:=(95615104,2845115)
private def rt314:Nat×Nat:=(99559051,2730715)
private def rt315:Nat×Nat:=(121905544,2206309)
private def rt316:Nat×Nat:=(128537669,2078892)
private def rt317:Nat×Nat:=(135058608,1978163)
private def rt318:Nat×Nat:=(167413018,1565170)
private def rt319:Nat×Nat:=(82871882,3306777)
private def rt320:Nat×Nat:=(85598242,3195514)
private def rt321:Nat×Nat:=(81651625,3356575)
private def rt322:Nat×Nat:=(163518685,1609670)
private def rt323:Nat×Nat:=(148827737,1777540)
private def rt324:Nat×Nat:=(142931482,1859532)
private def rt325:Nat×Nat:=(143530341,1850508)
private def rt326:Nat×Nat:=(121242074,2219056)
private def rt327:Nat×Nat:=(92469642,2948946)
private def rt328:Nat×Nat:=(54022516,5143312)
private def rt329:Nat×Nat:=(88589631,3083416)
private def rt330:Nat×Nat:=(119140211,2259437)
private def rt331:Nat×Nat:=(117421121,2292464)
private def rt332:Nat×Nat:=(120099851,2241000)
private def rt333:Nat×Nat:=(73394339,3749992)
private def rt334:Nat×Nat:=(161404962,1633823)
private def rt335:Nat×Nat:=(98636351,2757479)
private def rt336:Nat×Nat:=(134029156,1993675)
private def rt337:Nat×Nat:=(138243923,1930165)
private def rt338:Nat×Nat:=(136026114,1963584)
private def rt339:Nat×Nat:=(139610112,1909579)
private def rt340:Nat×Nat:=(138439548,1927218)
private def rt341:Nat×Nat:=(141261224,1884700)
private def rt342:Nat×Nat:=(175851836,1485679)
private def rt343:Nat×Nat:=(124703091,2152562)
private def rt344:Nat×Nat:=(137093678,1947498)
private def rt345:Nat×Nat:=(140340468,1898574)
private def rt346:Nat×Nat:=(135237453,1975468)
private def rt347:Nat×Nat:=(139070561,1917709)
private def rt348:Nat×Nat:=(119657049,2249507)
private def rt349:Nat×Nat:=(107285024,2523849)
private def rt350:Nat×Nat:=(131634165,2029763)
private def rt351:Nat×Nat:=(137177028,1946242)
private def rt352:Nat×Nat:=(103851265,2606213)
private def rt353:Nat×Nat:=(99191370,2741380)
private def rt354:Nat×Nat:=(69174172,3985755)
private def rt355:Nat×Nat:=(86218704,3170193)
private def rt356:Nat×Nat:=(129745966,2058215)
private def rt357:Nat×Nat:=(135885246,1965707)
private def rt358:Nat×Nat:=(113451731,2376723)
private def rt359:Nat×Nat:=(140396548,1897729)
private def rt360:Nat×Nat:=(69331600,3975951)
private def rt361:Nat×Nat:=(167432572,1564947)
private def rt362:Nat×Nat:=(102319891,2650633)
private def rt363:Nat×Nat:=(152391372,1736819)
private def rt364:Nat×Nat:=(188584353,1380157)
private def rt365:Nat×Nat:=(93128046,2926127)
private def rt366:Nat×Nat:=(159307787,1657787)
private def rt367:Nat×Nat:=(244201005,1028075)
private def rt368:Nat×Nat:=(243334655,1032970)
private def rt369:Nat×Nat:=(118894037,2264166)
private def rt370:Nat×Nat:=(119342619,2255548)
private def rt371:Nat×Nat:=(132779737,2012501)
private def rt372:Nat×Nat:=(137497303,1941416)
private def rt373:Nat×Nat:=(132485945,2016928)
private def rt374:Nat×Nat:=(137296310,1944444)
private def rt375:Nat×Nat:=(133640465,1999532)
private def rt376:Nat×Nat:=(138086156,1932543)
private def rt377:Nat×Nat:=(169876883,1537016)
private def rt378:Nat×Nat:=(133712340,1998449)
private def rt379:Nat×Nat:=(138135329,1931802)
private def rt380:Nat×Nat:=(133979347,1994425)
private def rt381:Nat×Nat:=(135329487,1974081)
private def rt382:Nat×Nat:=(139241675,1915131)
private def rt383:Nat×Nat:=(149693815,1767644)
private def rt384:Nat×Nat:=(130403923,2048301)
private def rt385:Nat×Nat:=(114152117,2360013)
private def rt386:Nat×Nat:=(121392939,2216157)
private def rt387:Nat×Nat:=(120447466,2234322)
private def rt388:Nat×Nat:=(120924425,2225158)
private def rt389:Nat×Nat:=(196912154,1311140)
private def rt390:Nat×Nat:=(109036151,2482070)
private def rt391:Nat×Nat:=(80655687,3397219)
private def rt392:Nat×Nat:=(100529267,2702572)
private def rt393:Nat×Nat:=(124295781,2160387)
private def rt394:Nat×Nat:=(112170770,2407284)
private def rt395:Nat×Nat:=(115706873,2325398)
private def rt396:Nat×Nat:=(127776199,2093521)
private def rt397:Nat×Nat:=(102451005,2646830)
private def rt398:Nat×Nat:=(64562574,4281119)
private def rt399:Nat×Nat:=(105873902,2557516)
private def rt400:Nat×Nat:=(155551263,1700712)
private def rt401:Nat×Nat:=(121544184,2213251)
private def rt402:Nat×Nat:=(121963650,2205193)
private def rt403:Nat×Nat:=(109598986,2468642)
private def rt404:Nat×Nat:=(123354009,2178481)
private def rt405:Nat×Nat:=(112528293,2398754)
private def rt406:Nat×Nat:=(114830179,2343836)
private def rt407:Nat×Nat:=(121472657,2214626)
private def rt408:Nat×Nat:=(112591317,2397251)
private def rt409:Nat×Nat:=(113078829,2385620)
private def rt410:Nat×Nat:=(101712264,2668258)
private def rt411:Nat×Nat:=(114448063,2352952)
private def rt412:Nat×Nat:=(141629508,1879150)
private def rt413:Nat×Nat:=(69940469,3938651)
private def rt414:Nat×Nat:=(160641081,1642552)
private def rt415:Nat×Nat:=(98169535,2771020)
private def rt416:Nat×Nat:=(162875181,1617023)
private def rt417:Nat×Nat:=(148623596,1779873)
private def rt418:Nat×Nat:=(155948589,1696172)
private def rt419:Nat×Nat:=(171636231,1520616)
private def rt420:Nat×Nat:=(120946353,2224737)
private def rt421:Nat×Nat:=(121713649,2209996)
private def rt422:Nat×Nat:=(155875637,1697005)
private def rt423:Nat×Nat:=(157583941,1677485)
private def rt424:Nat×Nat:=(153859238,1720046)
private def rt425:Nat×Nat:=(140449490,1896931)
private def rt426:Nat×Nat:=(141832325,1876094)
private def rt427:Nat×Nat:=(228587097,1116303)
private def rt428:Nat×Nat:=(201333649,1274496)
private def rt429:Nat×Nat:=(155210426,1704607)
private def rt430:Nat×Nat:=(111832397,2415357)
private def rt431:Nat×Nat:=(183829251,1419565)
private def rt432:Nat×Nat:=(202575311,1264206)
private def rt433:Nat×Nat:=(170177637,1533579)
private def rt434:Nat×Nat:=(194887617,1327918)
private def rt435:Nat×Nat:=(244200896,1028075)
private def rt436:Nat×Nat:=(191915909,1352547)
private def rt437:Nat×Nat:=(90601382,3013694)
private def rt438:Nat×Nat:=(72052173,3823304)
private def rt439:Nat×Nat:=(240961661,1046379)
private def rt440:Nat×Nat:=(115584001,2327759)
private def rt441:Nat×Nat:=(93013157,2930109)
private def rt442:Nat×Nat:=(89483526,3052436)
private def rt443:Nat×Nat:=(124631667,2153934)
private def rt444:Nat×Nat:=(93248322,2921959)
private def rt445:Nat×Nat:=(89593906,3048610)
private def rt446:Nat×Nat:=(132948061,2009965)
private def rt447:Nat×Nat:=(138075909,1932697)
private def rt448:Nat×Nat:=(131602191,2030245)
private def rt449:Nat×Nat:=(137155153,1946571)
private def rt450:Nat×Nat:=(93004252,2930418)
private def rt451:Nat×Nat:=(89479346,3052581)
private def rt452:Nat×Nat:=(144804696,1831306)
private def rt453:Nat×Nat:=(144811871,1831197)
private def rt454:Nat×Nat:=(65082986,4244459)
private def rt455:Nat×Nat:=(73011820,3770886)
private def rt456:Nat×Nat:=(76491946,3593177)
private def rt457:Nat×Nat:=(81417751,3366120)
private def rt458:Nat×Nat:=(89849291,3039759)
private def rt459:Nat×Nat:=(80644830,3397663)
private def rt460:Nat×Nat:=(83247055,3291466)
private def rt461:Nat×Nat:=(129391965,2063549)
private def rt462:Nat×Nat:=(98653716,2756976)
private def rt463:Nat×Nat:=(91652552,2977264)
private def rt464:Nat×Nat:=(81351416,3368827)
private def rt465:Nat×Nat:=(61249507,4518925)
private def rt466:Nat×Nat:=(68279895,4041453)
private def rt467:Nat×Nat:=(66320951,4163461)
private def rt468:Nat×Nat:=(165531666,1586668)
private def rt469:Nat×Nat:=(74048550,3714257)
private def rt470:Nat×Nat:=(74537096,3687571)
private def rt471:Nat×Nat:=(76278644,3603302)
private def rt472:Nat×Nat:=(85311469,3207217)
private def rt473:Nat×Nat:=(73940560,3720156)
private def rt474:Nat×Nat:=(99042076,2745711)
private def rt475:Nat×Nat:=(163518697,1609670)
private def rt476:Nat×Nat:=(94167109,2890116)
private def rt477:Nat×Nat:=(136095548,1962538)
private def rt478:Nat×Nat:=(139765763,1907234)
private def rt479:Nat×Nat:=(115623634,2326997)
private def rt480:Nat×Nat:=(93079659,2927804)
private def rt481:Nat×Nat:=(88505974,3086315)
private def rt482:Nat×Nat:=(99243394,2739871)
private def rt483:Nat×Nat:=(71545331,3850989)
private def rt484:Nat×Nat:=(74214810,3705175)
private def rt485:Nat×Nat:=(72476742,3800113)
private def rt486:Nat×Nat:=(79547741,3448133)
private def rt487:Nat×Nat:=(74111170,3710837)
private def rt488:Nat×Nat:=(73971898,3718444)
private def rt489:Nat×Nat:=(128881107,2072294)
private def rt490:Nat×Nat:=(196768969,1312327)
private def rt491:Nat×Nat:=(178843364,1460886)
private def rt492:Nat×Nat:=(81636706,3357184)
private def rt493:Nat×Nat:=(67725881,4075958)
private def rt494:Nat×Nat:=(91258367,2990925)
private def rt495:Nat×Nat:=(75882178,3622120)
private def rt496:Nat×Nat:=(79012179,3473554)
private def rt497:Nat×Nat:=(139547002,1910530)
private def rt498:Nat×Nat:=(106852544,2534167)
private def rt499:Nat×Nat:=(88644981,3081497)
private def rt500:Nat×Nat:=(130434444,2047841)
private def rt501:Nat×Nat:=(103379052,2619910)
private def rt502:Nat×Nat:=(85763366,3188775)
private def rt503:Nat×Nat:=(124575067,2155022)
private def rt504:Nat×Nat:=(104124798,2599246)
private def rt505:Nat×Nat:=(108419755,2496776)
private def rt506:Nat×Nat:=(132327376,2019318)
private def rt507:Nat×Nat:=(104100593,2599824)
private def rt508:Nat×Nat:=(86361957,3164347)
private def rt509:Nat×Nat:=(114408183,2353904)
private def rt510:Nat×Nat:=(95506314,2848271)
private def rt511:Nat×Nat:=(99445774,2734001)
private def rt512:Nat×Nat:=(87674081,3115146)
private def rt513:Nat×Nat:=(178515583,1463603)
private def rt514:Nat×Nat:=(224441699,1139727)
private def rt515:Nat×Nat:=(88658036,3081045)
private def rt516:Nat×Nat:=(215476716,1190385)
private def rt517:Nat×Nat:=(131680201,2029069)
private def rt518:Nat×Nat:=(182236180,1432768)
private def rt519:Nat×Nat:=(132914481,2010471)
private def rt520:Nat×Nat:=(137589486,1940027)
private def rt521:Nat×Nat:=(134171104,1991536)
private def rt522:Nat×Nat:=(138449185,1927072)
private def rt523:Nat×Nat:=(134112294,1992422)
private def rt524:Nat×Nat:=(138408950,1927679)
private def rt525:Nat×Nat:=(134449509,1987341)
private def rt526:Nat×Nat:=(138639651,1924202)
private def rt527:Nat×Nat:=(136522821,1956099)
private def rt528:Nat×Nat:=(140058075,1902829)
private def rt529:Nat×Nat:=(134065111,1993133)
private def rt530:Nat×Nat:=(138376671,1928165)
private def rt531:Nat×Nat:=(200992182,1277326)
private def rt532:Nat×Nat:=(198092039,1301361)
private def rt533:Nat×Nat:=(133616246,1999897)
private def rt534:Nat×Nat:=(138069587,1932792)
private def rt535:Nat×Nat:=(164146150,1602500)
private def rt536:Nat×Nat:=(116402153,2312041)
private def rt537:Nat×Nat:=(136022206,1963643)
private def rt538:Nat×Nat:=(139607438,1909619)
private def rt539:Nat×Nat:=(135572210,1970423)
private def rt540:Nat×Nat:=(139299580,1914258)
private def rt541:Nat×Nat:=(121516642,2213781)
private def rt542:Nat×Nat:=(121781537,2208691)
private def rt543:Nat×Nat:=(180899835,1443843)
private def rt544:Nat×Nat:=(128282816,2083788)
private def rt545:Nat×Nat:=(135665687,1969015)
private def rt546:Nat×Nat:=(139363531,1913295)
private def rt547:Nat×Nat:=(175787301,1486213)
private def rt548:Nat×Nat:=(121870692,2206978)
private def rt549:Nat×Nat:=(124657327,2153441)
private def rt550:Nat×Nat:=(196704474,1312861)
private def rt551:Nat×Nat:=(133944585,1994949)
private def rt552:Nat×Nat:=(138186066,1931037)
private def rt553:Nat×Nat:=(177993698,1467928)
private def rt554:Nat×Nat:=(135205262,1975953)
private def rt555:Nat×Nat:=(139048538,1918041)
private def rt556:Nat×Nat:=(119570336,2251173)
private def rt557:Nat×Nat:=(135479612,1971819)
private def rt558:Nat×Nat:=(139236230,1915213)
private def rt559:Nat×Nat:=(120309375,2236975)
private def rt560:Nat×Nat:=(168736088,1550052)
private def rt561:Nat×Nat:=(135515927,1971272)
private def rt562:Nat×Nat:=(139261075,1914839)
private def rt563:Nat×Nat:=(135595718,1970069)
private def rt564:Nat×Nat:=(139315662,1914016)
private def rt565:Nat×Nat:=(115248779,2334199)
private def rt566:Nat×Nat:=(130540926,2046236)
private def rt567:Nat×Nat:=(136429105,1957512)
private def rt568:Nat×Nat:=(98671138,2756470)
private def rt569:Nat×Nat:=(130107188,2052772)
private def rt570:Nat×Nat:=(136132370,1961983)
private def rt571:Nat×Nat:=(104221259,2596945)
private def rt572:Nat×Nat:=(129936668,2055342)
private def rt573:Nat×Nat:=(136015712,1963741)
private def rt574:Nat×Nat:=(103618271,2612971)
private def rt575:Nat×Nat:=(130549613,2046106)
private def rt576:Nat×Nat:=(136435049,1957422)
private def rt577:Nat×Nat:=(105785760,2559619)
private def rt578:Nat×Nat:=(132963046,2009739)
private def rt579:Nat×Nat:=(138086162,1932543)
private def rt580:Nat×Nat:=(130135771,2052341)
private def rt581:Nat×Nat:=(136151925,1961688)
private def rt582:Nat×Nat:=(104322338,2594533)
private def rt583:Nat×Nat:=(190653501,1363009)
private def rt584:Nat×Nat:=(117758095,2285990)
private def rt585:Nat×Nat:=(107258270,2524487)
private def rt586:Nat×Nat:=(109620946,2468118)
private def rt587:Nat×Nat:=(131617176,2030019)
private def rt588:Nat×Nat:=(137165405,1946417)
private def rt589:Nat×Nat:=(146447337,1806554)
private def rt590:Nat×Nat:=(106691542,2538008)
private def rt591:Nat×Nat:=(105900129,2556890)
private def rt592:Nat×Nat:=(109010160,2482690)
private def rt593:Nat×Nat:=(109203777,2478071)
private def rt594:Nat×Nat:=(109923037,2460911)
private def rt595:Nat×Nat:=(113560029,2374139)
private def rt596:Nat×Nat:=(112593824,2397191)
private def rt597:Nat×Nat:=(128453098,2080517)
private def rt598:Nat×Nat:=(135000751,1979034)
private def rt599:Nat×Nat:=(132061438,2023325)
private def rt600:Nat×Nat:=(137469340,1941837)
private def rt601:Nat×Nat:=(127577223,2097344)
private def rt602:Nat×Nat:=(118761566,2266711)
private def rt603:Nat×Nat:=(201855520,1270171)
private def rt604:Nat×Nat:=(124677079,2153062)
private def rt605:Nat×Nat:=(116061824,2318579)
private def rt606:Nat×Nat:=(65088245,4244088)
private def rt607:Nat×Nat:=(45109551,6185491)
private def rt608:Nat×Nat:=(170137215,1534041)
private def rt609:Nat×Nat:=(77662605,3537612)
private def rt610:Nat×Nat:=(51861436,5362591)
private def rt611:Nat×Nat:=(206667791,1240161)
private def rt612:Nat×Nat:=(74158890,3708230)
private def rt613:Nat×Nat:=(49980094,5567638)
private def rt614:Nat×Nat:=(88854064,3074251)
private def rt615:Nat×Nat:=(57870764,4790840)
private def rt616:Nat×Nat:=(108124814,2503813)
private def rt617:Nat×Nat:=(68218319,4045288)
private def rt618:Nat×Nat:=(204538072,1252195)
private def rt619:Nat×Nat:=(127070966,2107070)
private def rt620:Nat×Nat:=(210698870,1217382)
private def rt621:Nat×Nat:=(58004129,4779067)
private def rt622:Nat×Nat:=(30554447,9195399)
private def rt623:Nat×Nat:=(70578490,3903801)
private def rt624:Nat×Nat:=(37306332,7506889)
private def rt625:Nat×Nat:=(61177347,4524634)
private def rt626:Nat×Nat:=(146942226,1799097)
private def rt627:Nat×Nat:=(67074775,4116511)
private def rt628:Nat×Nat:=(35424989,7912044)
private def rt629:Nat×Nat:=(58092199,4771293)
private def rt630:Nat×Nat:=(130408811,2048227)
private def rt631:Nat×Nat:=(227278139,1123699)
private def rt632:Nat×Nat:=(81285325,3371524)
private def rt633:Nat×Nat:=(42818133,6523620)
private def rt634:Nat×Nat:=(132701074,2013687)
private def rt635:Nat×Nat:=(179987744,1451402)
private def rt636:Nat×Nat:=(82159082,3335866)
private def rt637:Nat×Nat:=(43278396,6452821)
private def rt638:Nat×Nat:=(85539491,3197912)
private def rt639:Nat×Nat:=(44988217,6202677)
private def rt640:Nat×Nat:=(182625670,1429540)
private def rt641:Nat×Nat:=(101189163,2683431)
private def rt642:Nat×Nat:=(53634045,5181360)
private def rt643:Nat×Nat:=(87952592,3105493)
private def rt644:Nat×Nat:=(181156843,1441713)
private def rt645:Nat×Nat:=(163304020,1612123)
private def rt646:Nat×Nat:=(244200956,1028075)
private def rt647:Nat×Nat:=(119818842,2246399)
private def rt648:Nat×Nat:=(118875561,2264521)
private def rt649:Nat×Nat:=(113104444,2385008)
private def rt650:Nat×Nat:=(88670009,3080630)
private def rt651:Nat×Nat:=(171731965,1519822)
private def rt652:Nat×Nat:=(228349662,1117645)
private def rt653:Nat×Nat:=(234084247,1085241)
private def rt654:Nat×Nat:=(242107482,1039905)
private def rt655:Nat×Nat:=(190636494,1363150)
private def rt656:Nat×Nat:=(260785483,955953)
private def rt657:Nat×Nat:=(204002191,1255223)
private def rt658:Nat×Nat:=(141685221,1878311)
private def rt659:Nat×Nat:=(94650767,2873354)
private def rt660:Nat×Nat:=(76168217,3608543)
private def rt661:Nat×Nat:=(247560763,1009090)
private def rt662:Nat×Nat:=(151287119,1749437)
private def rt663:Nat×Nat:=(199995652,1285585)
private def rt664:Nat×Nat:=(183203506,1424751)
private def rt665:Nat×Nat:=(133339793,2004062)
private def rt666:Nat×Nat:=(156986267,1684314)
private def rt667:Nat×Nat:=(150397423,1759604)
private def rt668:Nat×Nat:=(90445027,3019113)
private def rt669:Nat×Nat:=(69315098,3976978)
private def rt670:Nat×Nat:=(76136340,3610056)
private def rt671:Nat×Nat:=(52766464,5266335)
private def rt672:Nat×Nat:=(85758001,3188994)
private def rt673:Nat×Nat:=(60922762,4544774)
private def rt674:Nat×Nat:=(75934144,3619653)
private def rt675:Nat×Nat:=(163488528,1610014)
private def rt676:Nat×Nat:=(229595702,1110604)
private def rt677:Nat×Nat:=(140308470,1899056)
private def rt678:Nat×Nat:=(222670340,1149736)
private def rt679:Nat×Nat:=(101642432,2670283)
private def rt680:Nat×Nat:=(70443532,3911172)
private def rt681:Nat×Nat:=(119074701,2260695)
private def rt682:Nat×Nat:=(89165382,3063462)
private def rt683:Nat×Nat:=(111135752,2431978)
private def rt684:Nat×Nat:=(141238551,1885041)
private def rt685:Nat×Nat:=(101996957,2660000)
private def rt686:Nat×Nat:=(70954481,3883263)
private def rt687:Nat×Nat:=(88437681,3088682)
private def rt688:Nat×Nat:=(108907816,2485132)
private def rt689:Nat×Nat:=(80546897,3401659)
private def rt690:Nat×Nat:=(100393672,2706506)
private def rt691:Nat×Nat:=(186590850,1396678)
private def rt692:Nat×Nat:=(162216129,1624554)
private def rt693:Nat×Nat:=(119613884,2250336)
private def rt694:Nat×Nat:=(73097359,3766214)
private def rt695:Nat×Nat:=(152119376,1739927)
private def rt696:Nat×Nat:=(69437992,3969324)
private def rt697:Nat×Nat:=(36577389,7658193)
private def rt698:Nat×Nat:=(160918995,1639376)
private def rt699:Nat×Nat:=(98339371,2766094)
private def rt700:Nat×Nat:=(79059653,3471301)
private def rt701:Nat×Nat:=(44733687,6238729)
private def rt702:Nat×Nat:=(73357205,3752020)
private def rt703:Nat×Nat:=(158335750,1668894)
private def rt704:Nat×Nat:=(101928861,2661975)
private def rt705:Nat×Nat:=(53692396,5175645)
private def rt706:Nat×Nat:=(101018931,2688369)
private def rt707:Nat×Nat:=(57617478,4813199)
private def rt708:Nat×Nat:=(94484884,2879103)
private def rt709:Nat×Nat:=(112489554,2399679)
private def rt710:Nat×Nat:=(73072268,3767584)
private def rt711:Nat×Nat:=(119828652,2246210)
private def rt712:Nat×Nat:=(102322670,2650552)
private def rt713:Nat×Nat:=(64453784,4288783)
private def rt714:Nat×Nat:=(105695502,2561772)
private def rt715:Nat×Nat:=(157526112,1678146)
private def rt716:Nat×Nat:=(163689847,1607714)
private def rt717:Nat×Nat:=(165449631,1587605)
private def rt718:Nat×Nat:=(117446101,2291984)
private def rt719:Nat×Nat:=(195261719,1324818)
private def rt720:Nat×Nat:=(157709286,1676053)
private def rt721:Nat×Nat:=(109262353,2476674)
private def rt722:Nat×Nat:=(115653350,2326427)
private def rt723:Nat×Nat:=(141503870,1881043)
private def rt724:Nat×Nat:=(142553663,1865225)
private def rt725:Nat×Nat:=(118027508,2280814)
private def rt726:Nat×Nat:=(141210078,1885470)
private def rt727:Nat×Nat:=(142352670,1868253)
private def rt728:Nat×Nat:=(117365974,2293523)
private def rt729:Nat×Nat:=(136372699,1958361)
private def rt730:Nat×Nat:=(90642734,3012261)
private def rt731:Nat×Nat:=(57207732,4849369)
private def rt732:Nat×Nat:=(142338753,1868463)
private def rt733:Nat×Nat:=(143124835,1856618)
private def rt734:Nat×Nat:=(119907420,2244697)
private def rt735:Nat×Nat:=(194654587,1329850)
private def rt736:Nat×Nat:=(142442292,1866903)
private def rt737:Nat×Nat:=(143195670,1855551)
private def rt738:Nat×Nat:=(120140561,2240218)
private def rt739:Nat×Nat:=(59543329,4653899)
private def rt740:Nat×Nat:=(142703481,1862967)
private def rt741:Nat×Nat:=(143374358,1852858)
private def rt742:Nat×Nat:=(120728684,2228919)
private def rt743:Nat×Nat:=(144058175,1842554)
private def rt744:Nat×Nat:=(144301151,1838893)
private def rt745:Nat×Nat:=(123779061,2170315)
private def rt746:Nat×Nat:=(316344610,760610)
private def rt747:Nat×Nat:=(87787116,3111228)
private def rt748:Nat×Nat:=(57297859,4841413)
private def rt749:Nat×Nat:=(63101908,4384015)
private def rt750:Nat×Nat:=(33239771,8441152)
private def rt751:Nat×Nat:=(188663738,1379499)
private def rt752:Nat×Nat:=(73862164,3724438)
private def rt753:Nat×Nat:=(40854511,6842634)
private def rt754:Nat×Nat:=(66995881,4121424)
private def rt755:Nat×Nat:=(114509960,2351475)
private def rt756:Nat×Nat:=(133438284,2002578)
private def rt757:Nat×Nat:=(137947837,1934627)
private def rt758:Nat×Nat:=(115689411,2325734)
private def rt759:Nat×Nat:=(150479630,1758664)
private def rt760:Nat×Nat:=(93801541,2902786)
private def rt761:Nat×Nat:=(48901486,5695764)
private def rt762:Nat×Nat:=(117339509,2294032)
private def rt763:Nat×Nat:=(146065383,1812309)
private def rt764:Nat×Nat:=(201807008,1270573)
private def rt765:Nat×Nat:=(92118934,2961100)
private def rt766:Nat×Nat:=(48524884,5740500)
private def rt767:Nat×Nat:=(117207084,2296576)
private def rt768:Nat×Nat:=(94707846,2871431)
private def rt769:Nat×Nat:=(50684291,5489858)
private def rt770:Nat×Nat:=(83115393,3296839)
private def rt771:Nat×Nat:=(117966395,2281988)
private def rt772:Nat×Nat:=(106513632,2542253)
private def rt773:Nat×Nat:=(63961065,4323492)
private def rt774:Nat×Nat:=(104887509,2581049)
private def rt775:Nat×Nat:=(122634892,2192297)
private def rt776:Nat×Nat:=(140609448,1894521)
private def rt777:Nat×Nat:=(90039260,3033176)
private def rt778:Nat×Nat:=(48222742,5776391)
private def rt779:Nat×Nat:=(79078786,3470392)
private def rt780:Nat×Nat:=(117100843,2298617)
private def rt781:Nat×Nat:=(203733637,1256740)
private def rt782:Nat×Nat:=(162182690,1624936)
private def rt783:Nat×Nat:=(154617890,1711377)
private def rt784:Nat×Nat:=(114206555,2358714)
private def rt785:Nat×Nat:=(113545021,2374497)
private def rt786:Nat×Nat:=(116144664,2316987)
private def rt787:Nat×Nat:=(116306505,2313878)
private def rt788:Nat×Nat:=(141569430,1880056)
private def rt789:Nat×Nat:=(116907728,2302327)
private def rt790:Nat×Nat:=(119947851,2243920)
private def rt791:Nat×Nat:=(210896380,1216266)
private def rt792:Nat×Nat:=(133628694,1999709)
private def rt793:Nat×Nat:=(138078103,1932664)
private def rt794:Nat×Nat:=(142590291,1864673)
private def rt795:Nat×Nat:=(162461550,1621749)
private def rt796:Nat×Nat:=(323215113,736454)
private def rt797:Nat×Nat:=(171672133,1520318)
private def rt798:Nat×Nat:=(309679719,784044)
private def rt799:Nat×Nat:=(190645399,1363076)
private def rt800:Nat×Nat:=(216535729,1184401)
private def rt801:Nat×Nat:=(323403846,735791)
private def rt802:Nat×Nat:=(199738670,1287715)
private def rt803:Nat×Nat:=(130530719,2046390)
private def rt804:Nat×Nat:=(136422123,1957617)
private def rt805:Nat×Nat:=(190880564,1361127)
private def rt806:Nat×Nat:=(213438205,1201904)
private def rt807:Nat×Nat:=(226474792,1128239)
private def rt808:Nat×Nat:=(130080723,2053171)
private def rt809:Nat×Nat:=(136114265,1962256)
private def rt810:Nat×Nat:=(130534668,2046331)
private def rt811:Nat×Nat:=(136424825,1957576)
private def rt812:Nat×Nat:=(130174200,2051762)
private def rt813:Nat×Nat:=(136178216,1961292)
private def rt814:Nat×Nat:=(223265351,1146374)
private def rt815:Nat×Nat:=(137900969,1935333)
private def rt816:Nat×Nat:=(128371935,2082076)
private def rt817:Nat×Nat:=(322722066,738188)
private def rt818:Nat×Nat:=(137293984,1944479)
private def rt819:Nat×Nat:=(105993747,2554656)
private def rt820:Nat×Nat:=(86219391,3170165)
private def rt821:Nat×Nat:=(135643424,1969350)
private def rt822:Nat×Nat:=(139348300,1913524)
private def rt823:Nat×Nat:=(115561720,2328187)
private def rt824:Nat×Nat:=(141723185,1877739)
private def rt825:Nat×Nat:=(142703703,1862964)
private def rt826:Nat×Nat:=(143716235,1847707)
private def rt827:Nat×Nat:=(144067218,1842418)
private def rt828:Nat×Nat:=(143337453,1853414)
private def rt829:Nat×Nat:=(143808080,1846323)
private def rt830:Nat×Nat:=(122064573,2203254)
private def rt831:Nat×Nat:=(143266239,1854488)
private def rt832:Nat×Nat:=(143759360,1847057)
private def rt833:Nat×Nat:=(143720143,1847648)
private def rt834:Nat×Nat:=(144069892,1842378)
private def rt835:Nat×Nat:=(122926281,2186698)
private def rt836:Nat×Nat:=(146133577,1811282)
private def rt837:Nat×Nat:=(145721004,1817498)
private def rt838:Nat×Nat:=(143359716,1853079)
private def rt839:Nat×Nat:=(143823311,1846093)
private def rt840:Nat×Nat:=(124496174,2156537)
private def rt841:Nat×Nat:=(125368377,2139781)
private def rt842:Nat×Nat:=(144787707,1831562)
private def rt843:Nat×Nat:=(144800248,1831373)
private def rt844:Nat×Nat:=(161920216,1627935)
private def rt845:Nat×Nat:=(134466516,1987084)
private def rt846:Nat×Nat:=(138543137,1925657)
private def rt847:Nat×Nat:=(117580311,2289406)
private def rt848:Nat×Nat:=(133809841,1996979)
private def rt849:Nat×Nat:=(138093883,1932426)
private def rt850:Nat×Nat:=(115811367,2323391)
private def rt851:Nat×Nat:=(133516049,2001406)
private def rt852:Nat×Nat:=(137892890,1935455)
private def rt853:Nat×Nat:=(115019954,2339308)
private def rt854:Nat×Nat:=(134674994,1983943)
private def rt855:Nat×Nat:=(138685763,1923508)
private def rt856:Nat×Nat:=(176388944,1481227)
private def rt857:Nat×Nat:=(118141904,2278616)
private def rt858:Nat×Nat:=(134748263,1982839)
private def rt859:Nat×Nat:=(138735890,1922752)
private def rt860:Nat×Nat:=(118339277,2274824)
private def rt861:Nat×Nat:=(135009451,1978903)
private def rt862:Nat×Nat:=(138914577,1920060)
private def rt863:Nat×Nat:=(119042862,2261307)
private def rt864:Nat×Nat:=(136364146,1958490)
private def rt865:Nat×Nat:=(139841371,1906094)
private def rt866:Nat×Nat:=(122692124,2191197)
private def rt867:Nat×Nat:=(134658798,1984187)
private def rt868:Nat×Nat:=(138674683,1923674)
private def rt869:Nat×Nat:=(176025723,1484238)
private def rt870:Nat×Nat:=(118098276,2279454)
private def rt871:Nat×Nat:=(166793592,1572248)
private def rt872:Nat×Nat:=(233703260,1087394)
private def rt873:Nat×Nat:=(142818645,1861232)
private def rt874:Nat×Nat:=(102599251,2642529)
private def rt875:Nat×Nat:=(71106658,3874951)
private def rt876:Nat×Nat:=(135619482,1969711)
private def rt877:Nat×Nat:=(139331920,1913771)
private def rt878:Nat×Nat:=(130127995,2052459)
private def rt879:Nat×Nat:=(136146605,1961768)
private def rt880:Nat×Nat:=(130024440,2054019)
private def rt881:Nat×Nat:=(136075760,1962836)
private def rt882:Nat×Nat:=(130534628,2046331)
private def rt883:Nat×Nat:=(136424797,1957576)
private def rt884:Nat×Nat:=(130104231,2052817)
private def rt885:Nat×Nat:=(136130347,1962013)
private def rt886:Nat×Nat:=(131792827,2027372)
private def rt887:Nat×Nat:=(122685869,2191317)
private def rt888:Nat×Nat:=(238867922,1058210)
private def rt889:Nat×Nat:=(163776082,1606729)
private def rt890:Nat×Nat:=(101157122,2684361)
private def rt891:Nat×Nat:=(130546676,2046150)
private def rt892:Nat×Nat:=(136433039,1957452)
private def rt893:Nat×Nat:=(132999052,2009197)
private def rt894:Nat×Nat:=(137647343,1939155)
private def rt895:Nat×Nat:=(107282328,2523913)
private def rt896:Nat×Nat:=(135002309,1979011)
private def rt897:Nat×Nat:=(139017840,1918504)
private def rt898:Nat×Nat:=(112678679,2395166)
private def rt899:Nat×Nat:=(134569364,1985535)
private def rt900:Nat×Nat:=(138721648,1922967)
private def rt901:Nat×Nat:=(111512416,2422991)
private def rt902:Nat×Nat:=(134398051,1988116)
private def rt903:Nat×Nat:=(138604447,1924733)
private def rt904:Nat×Nat:=(111050938,2434001)
private def rt905:Nat×Nat:=(135010996,1978880)
private def rt906:Nat×Nat:=(139023784,1918414)
private def rt907:Nat×Nat:=(112702080,2394608)
private def rt908:Nat×Nat:=(246433367,1015461)
private def rt909:Nat×Nat:=(137424429,1942514)
private def rt910:Nat×Nat:=(140674897,1893535)
private def rt911:Nat×Nat:=(119203359,2258223)
private def rt912:Nat×Nat:=(134598891,1985090)
private def rt913:Nat×Nat:=(138741849,1922662)
private def rt914:Nat×Nat:=(111591958,2421094)
private def rt915:Nat×Nat:=(163048310,1615045)
private def rt916:Nat×Nat:=(136078559,1962794)
private def rt917:Nat×Nat:=(139754140,1907409)
private def rt918:Nat×Nat:=(115577870,2327877)
private def rt919:Nat×Nat:=(138317997,1929049)
private def rt920:Nat×Nat:=(108944919,2484247)
private def rt921:Nat×Nat:=(154552567,1712124)
private def rt922:Nat×Nat:=(152964215,1730274)
private def rt923:Nat×Nat:=(69823636,3945305)
private def rt924:Nat×Nat:=(48391427,5756353)
private def rt925:Nat×Nat:=(80583892,3400149)
private def rt926:Nat×Nat:=(56006167,4955437)
private def rt927:Nat×Nat:=(69806100,3946398)
private def rt928:Nat×Nat:=(100831065,2693818)
private def rt929:Nat×Nat:=(64079104,4315177)
private def rt930:Nat×Nat:=(130017533,2054123)
private def rt931:Nat×Nat:=(203131661,1260142)
private def rt932:Nat×Nat:=(92723599,2940144)
private def rt933:Nat×Nat:=(64262310,4302271)
private def rt934:Nat×Nat:=(135233872,1975522)
private def rt935:Nat×Nat:=(139068111,1917746)
private def rt936:Nat×Nat:=(113235360,2381885)
private def rt937:Nat×Nat:=(79112721,3468782)
private def rt938:Nat×Nat:=(137552925,1940577)
private def rt939:Nat×Nat:=(140654655,1893840)
private def rt940:Nat×Nat:=(98606114,2758356)
private def rt941:Nat×Nat:=(128887507,2072171)
private def rt942:Nat×Nat:=(92292860,2955072)
private def rt943:Nat×Nat:=(63963785,4323300)
private def rt944:Nat×Nat:=(135187254,1976224)
private def rt945:Nat×Nat:=(139036218,1918227)
private def rt946:Nat×Nat:=(128967663,2070631)
private def rt947:Nat×Nat:=(135352782,1973730)
private def rt948:Nat×Nat:=(113309597,2380114)
private def rt949:Nat×Nat:=(199713435,1287924)
private def rt950:Nat×Nat:=(129713775,2058700)
private def rt951:Nat×Nat:=(135863223,1966038)
private def rt952:Nat×Nat:=(129742385,2058269)
private def rt953:Nat×Nat:=(135882796,1965743)
private def rt954:Nat×Nat:=(129988133,2054566)
private def rt955:Nat×Nat:=(136050921,1963210)
private def rt956:Nat×Nat:=(129695767,2058972)
private def rt957:Nat×Nat:=(135850903,1966224)
private def rt958:Nat×Nat:=(206550930,1240821)
private def rt959:Nat×Nat:=(115260287,2333978)
private def rt960:Nat×Nat:=(128318354,2083105)
private def rt961:Nat×Nat:=(134908568,1980423)
private def rt962:Nat×Nat:=(128024562,2088750)
private def rt963:Nat×Nat:=(134707575,1983452)
private def rt964:Nat×Nat:=(196667476,1313168)
private def rt965:Nat×Nat:=(129153237,2067147)
private def rt966:Nat×Nat:=(135479740,1971817)
private def rt967:Nat×Nat:=(113965820,2364458)
private def rt968:Nat×Nat:=(129256776,2065586)
private def rt969:Nat×Nat:=(135550575,1970750)
private def rt970:Nat×Nat:=(129517965,2061651)
private def rt971:Nat×Nat:=(135729263,1968057)
private def rt972:Nat×Nat:=(130872659,2041238)
private def rt973:Nat×Nat:=(136656056,1954092)
private def rt974:Nat×Nat:=(129167311,2066934)
private def rt975:Nat×Nat:=(135489368,1971672)
private def rt976:Nat×Nat:=(115323311,2332767)

namespace pk2_29_12_4_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1174100839771,46243939965,16430796142,0],
![0,292466696,0,0],
vx0,
![447791531592,135679133063,0,1242687393],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,67848463149,153335119858,0],
![14886900238365,631606235087,0,1649376936],
![0,420001888451,38806145830,0],
![29925221619630,0,0,0],
![22461283544191,137286788672,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx53
  | some i => match i.val with
    | 1 => ![339162338037,51041121340,8669967151,546762934]
    | 3 => vx54
    | 4 => vx55
    | 5 => vx18
    | 7 => vx18
    | 9 => ![1378996702451,119399291576,22092385632,669607614]
    | 10 => vx18
    | 12 => ![1413776687451,120026445752,21332201082,651420038]
    | 13 => vx18
    | 15 => ![1501512618572,121608472320,22908464996,612627138]
    | 16 => ![1956567859432,135393372024,29522269594,504485767]
    | 17 => vx18
    | 18 => ![1383724224122,118305673662,20878747871,667135400]
    | 23 => vx53
    | 24 => vx53
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(224634500,1138638),rt2,rt0,rt5,rt424,rt358,rt359,rt360,rt5,rt0,rt5,rt3,rt1,rt3,rt2,rt0,(181990250,1434806),rt0,rt1,rt606,rt607,rt3,(195109771,1326077),rt425,rt426] [rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt172,rt172,rt172,rt70,rt70,rt70,rt172,rt70,rt70,rt70,rt172,rt70,rt70,rt722,rt722,rt425,rt426],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt2,rt3,rt0,rt1,rt2,rt361,rt0,rt362,rt1,rt1,rt608,rt3,rt0,rt3,rt2,rt0,rt1,rt0,rt5,rt609,rt610,rt1,(199115028,1292883),rt723,rt724] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt173,rt173,rt173,rt71,rt71,rt71,rt173,rt71,rt71,rt71,rt173,rt71,rt71,rt725,rt725,rt723,rt724],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt3,rt368,rt3,rt427,rt611,rt363,rt364,rt365,rt1,rt0,rt5,rt3,rt5,rt1,rt3,rt0,rt1,rt1,rt1,rt612,rt613,rt3,(197999005,1302133),rt726,rt727] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt174,rt174,rt174,rt72,rt72,rt72,rt174,rt72,rt72,rt72,rt174,rt72,rt72,rt728,rt728,rt726,rt727],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt5,rt0,rt2,rt0,rt2,rt0,rt2,rt58,rt12,rt2,(185396208,1406579),rt0,rt2,rt0,rt7,rt2,rt0,rt12,rt7,rt175,rt176,rt2,rt428,rt227,rt228] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt41,rt5,rt10,rt10,rt10,rt41,rt10,rt10,rt10,rt41,rt10,rt10,rt369,rt370,rt227,rt228],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt2,rt3,rt2,rt3,rt0,rt73,rt1,rt58,rt5,rt0,rt0,rt1,rt3,rt2,rt2,rt5,rt0,rt1,rt0,rt175,rt176,rt1,rt428,rt227,rt228] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt41,rt41,rt41,rt10,rt10,rt10,rt41,rt10,rt10,rt10,rt41,rt10,rt10,rt369,rt370,rt227,rt228],
quote90 11937 119398438463 4804298542 168170300 1556517 0 0 0 0 0 0 [rt3,rt1,rt1,rt1,rt3,(223155349,1146996),rt0,rt729,rt0,rt1,rt0,rt5,rt0,rt1,rt3,rt1,rt3,rt0,rt3,rt730,rt731,rt1,(202286482,1266600),rt732,rt733] [rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt0,rt0,rt0,rt124,rt124,rt124,rt0,rt124,rt124,rt124,rt0,rt124,rt124,rt734,rt734,rt732,rt733],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt5,rt3,rt12,rt2,rt0,rt73,rt5,rt58,rt5,rt7,rt0,rt7,rt0,rt0,rt0,rt2,rt0,rt0,rt2,rt175,rt176,rt5,rt428,rt227,rt228] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt21,rt2,rt21,rt10,rt10,rt10,rt7,rt10,rt10,rt10,rt7,rt10,rt10,rt369,rt370,rt227,rt228],
quote90 11937 120025574463 4589789712 172411763 1514188 0 0 0 0 0 0 [rt0,rt1,rt1,rt3,rt5,rt516,rt1,rt517,rt1,rt0,rt735,rt1,rt3,rt2,rt2,rt1,rt2,rt3,rt5,rt614,rt615,rt1,(202679796,1263340),rt736,rt737] [rt63,rt63,rt63,rt63,rt63,rt63,rt63,rt63,rt2,rt229,rt229,rt74,rt74,rt74,rt229,rt74,rt74,rt74,rt229,rt74,rt74,rt738,rt738,rt736,rt737],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt0,rt0,rt1,rt2,rt0,rt0,rt0,rt58,rt7,rt5,rt21,rt7,rt0,rt5,rt1,rt5,rt12,rt1,rt2,rt175,rt176,rt2,rt0,rt227,rt228] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt41,rt2,rt41,rt10,rt10,rt10,rt41,rt10,rt10,rt10,rt2,rt10,rt10,rt369,rt370,rt227,rt228],
quote90 11937 121607588752 4462415996 183111285 1425515 0 0 0 0 0 0 [rt2,rt2,rt5,rt0,rt0,rt1,rt0,(141410226,1882455),rt2,rt0,rt0,rt1,rt21,rt0,rt5,rt1,rt12,rt12,rt2,(92562921,2945713),rt739,rt1,(203671971,1257089),rt740,rt741] [rt272,rt272,rt272,rt272,rt272,rt272,rt272,rt272,rt5,rt0,rt0,rt125,rt125,rt125,rt2,rt125,rt125,rt125,rt0,rt125,rt125,rt742,rt742,rt740,rt741],
quote90 11937 135392576966 974743156 238605832 1059691 0 0 0 0 0 0 [rt3,rt3,rt0,rt3,rt0,rt3,rt3,rt518,rt2,rt2,rt0,rt3,rt0,rt3,rt1,rt1,rt1,rt5,rt0,rt616,rt617,rt3,(208818025,1228010),rt743,rt744] [rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt1,rt1,rt269,rt75,rt75,rt75,rt269,rt75,rt75,rt75,rt1,rt75,rt75,rt745,rt745,rt743,rt744],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt0,rt0,rt1,rt2,rt2,rt73,rt1,rt58,rt7,rt0,rt5,rt1,rt5,rt1,rt1,rt7,rt0,rt1,rt1,rt175,rt176,rt0,rt428,rt227,rt228] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt5,rt41,rt10,rt10,rt10,rt41,rt10,rt10,rt10,rt41,rt10,rt10,rt369,rt370,rt227,rt228],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt2,rt1,rt0,rt746,rt3,rt1,rt3,rt489,rt2,rt3,rt0,rt0,rt2,rt1,rt3,rt2,rt1,rt0,rt3,rt747,rt748,rt1,(202339945,1266157),(142352827,1868251),(143134463,1856473)] [rt49,rt49,rt49,rt49,rt49,rt49,rt49,rt49,rt230,rt230,rt230,rt126,rt126,rt126,rt230,rt126,rt126,rt126,rt230,rt126,rt126,(119500884,2252507),(119939111,2244088),(142352827,1868251),(143134463,1856473)],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt1,rt3,rt1,rt3,rt1,rt231,rt3,rt122,rt2,rt2,rt1,rt1,rt1,rt1,rt2,rt1,rt2,rt0,rt1,rt292,rt293,rt3,rt618,rt324,rt325] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt38,rt0,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt326,rt326,rt324,rt325],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt3,rt1,rt3,rt3,rt1,rt231,rt1,rt122,rt2,rt3,rt0,rt1,rt0,rt0,rt2,rt1,rt0,rt5,rt2,rt292,rt293,rt1,rt1,rt324,rt325] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt38,rt38,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt326,rt326,rt324,rt325],
quote90 11937 122988577743 3939905201 192451227 1348110 0 0 0 0 0 0 [rt3,rt3,rt3,rt0,rt1,rt1,rt3,rt122,rt0,rt1,rt0,rt1,rt0,rt11,rt1,rt2,rt2,rt2,rt2,rt292,rt293,rt1,rt618,rt324,rt325] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt38,rt38,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt326,rt326,rt324,rt325]]
private theorem success : checkAll pk2_29_12_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨24582358479514760,43053354190452080,38409350150255600,50638021175391536,33242022191917996,46962708330492256,45169704860556448,52648066313329296⟩,⟨24582357978585036,39655173775408792,33984712314688808,45593675924454296,30381239928855060,42858267620526272,38918730344358640,47931905848971568⟩,⟨22892093600581500,31377876631746400,30666233844366672,37994845883643272,28247095249583420,36011074124730476,34089219735638368,40449223067140616⟩,⟨15605994522573654,30499504537045032,30666214730084128,37236251137225080,26448030266206996,35207415091792356,34089200621355824,39790887818544680⟩,⟨13139657631104590,28605006395404000,29297083450978084,35691829553504844,24278140926960468,33533168820147516,32964962916422948,38315429674718224⟩,⟨13139656807929678,28605005572229088,26065597463828472,34274464098709768,23012403365620116,32973149539615384,30641006759954752,37008463887229272⟩,⟨10684259394755586,25726904914699684,26065577405933260,32746785003381492,22131961030627672,30704637010835308,30289032140819060,35586800653214660⟩,⟨10684258635375710,25726904155319808,24142911895156176,31869299232916388,21177985134925120,30289825243444128,28842190359539500,34717593588068968⟩,⟨5717236142378660,25082910137387720,22220224493301140,30798478798302872,17008921007920242,29178794225699064,26671255087584020,33373197851983004⟩,⟨5717234421324052,22900860642247584,22220222772246532,29831913211895956,17008919286865634,27807539184331352,26671253366529412,32618047650432736⟩,⟨5717234264357008,22900860485280540,22220222615279488,29831913054928912,17008919129898590,27807539027364308,26671253209562368,32618047493465692⟩,⟨5457132260952744,20773343287758452,22002049962127272,28889492668421716,17008898512109894,26470546422270328,26671232591773672,31881757107193728⟩,⟨5457130296395096,20773341323200804,19244561714040540,26190432320210548,16153210158577644,26048529410711800,24630006065798120,30724843172576356⟩,⟨5457129877031896,11211976557570258,13729588727619162,19809020264688576,11874777794341424,18999340047263356,18235407861175700,23365549789660116⟩,⟨11811043164,6051882281877405,5967810162979830,12019680633814072,7244533618182527,13363457685290432,13212331970119194,19331256037227096⟩]
private theorem credit : claim92 pk2_29_12_4_0 mn introIndices startCap (flat92 53844117229014976) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_12_4_0 lg 53844117229014976 ≤ 95301664465185486 := by decide +kernel
theorem cert : Cert pk2_29_12_4_0 vx1 95301664465185486 := approve _ lg mn tickets _ success 53844117229014976 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_12_4_0 95301664465185486 ≤ 99238819808943497 := by decide +kernel
end pk2_29_12_4_0_v
namespace pk2_29_12_8_0_v
private def lg : Ledger := ⟨vx1,vx9,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![753975032177,16427049429,8632135627,0],
![0,4499304556,6855830696,0],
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
![0,212953005367,6336373607,1702327609],
![14939531654485,534377180956,160349676158,0],
vx0,
![27564707872140,575179701338,12646140825,0],
vx19] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx56
  | some i => match i.val with
    | 1 => ![339162325144,51041108255,8669967031,546763208]
    | 3 => ![738601170142,59411246451,13243075954,259539130]
    | 4 => ![914551670322,70570931743,17519895973,193422830]
    | 5 => vx20
    | 7 => vx20
    | 9 => ![1811201466977,132967047845,24377708495,672076890]
    | 10 => vx20
    | 12 => ![1791446454648,132825838805,23662600601,679915474]
    | 13 => vx20
    | 15 => ![1904720345298,133636699940,24762888245,637259104]
    | 16 => ![2601166651078,145707349760,29780347100,475691074]
    | 17 => vx20
    | 18 => ![1775597221258,132414995728,22778739056,686204150]
    | 23 => vx56
    | 24 => vx56
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(226607235,1127490),rt2,rt2,rt5,rt429,rt411,rt412,rt413,rt3,rt5,(138238780,1930243),rt5,rt1,rt0,rt5,rt3,rt5,rt2,(237330306,1066899),rt749,rt750,(305451629,798909),rt751,rt202,rt145] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt232,rt232,rt232,rt127,rt127,rt127,rt232,rt127,rt127,rt127,rt232,rt127,rt127,rt430,rt430,rt202,rt145],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt1,rt1,rt0,rt0,rt0,rt414,(198793368,1295549),rt415,rt11,rt0,rt2,rt2,rt1,rt5,rt0,rt11,rt2,rt0,rt2,rt752,rt753,rt3,(193180846,1342063),rt519,rt520] [rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt233,rt233,rt233,rt155,rt155,rt155,rt233,rt155,rt155,rt155,rt233,rt155,rt754,rt755,rt755,rt519,rt520],
quote90 11937 70570144689 7704201388 265452915 939542 265452915 939542 188956942 1377069 154589520 1711702 [rt1,rt1,rt3,rt1,rt3,rt0,rt3,(124569660,2155126),rt3,rt5,(183856971,1419336),rt0,rt2,rt3,rt2,rt1,rt5,rt0,rt1,(83925270,3263788),(44208760,6313081),rt3,(195170606,1325573),rt756,rt757] [rt203,rt203,rt203,rt203,rt203,rt203,rt203,rt203,rt294,rt294,rt294,rt204,rt204,rt204,rt294,rt204,rt204,rt204,rt294,rt204,rt204,rt758,rt758,rt756,rt757],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt21,rt1,rt2,rt1,rt2,rt128,rt1,rt68,rt12,rt0,(180536285,1446856),rt0,rt21,rt0,rt2,rt5,rt2,rt7,rt7,rt234,rt235,rt3,rt490,rt156,rt157] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt32,rt32,rt16,rt16,rt16,rt32,rt16,rt16,rt16,rt32,rt16,rt236,rt237,rt237,rt156,rt157],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt1,rt3,rt3,rt1,rt1,rt128,rt1,rt68,rt1,rt5,rt0,rt3,rt0,rt3,rt0,rt0,rt2,rt0,rt0,rt234,rt235,rt1,rt490,rt156,rt157] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt32,rt32,rt16,rt16,rt16,rt32,rt16,rt16,rt16,rt32,rt16,rt236,rt237,rt237,rt156,rt157],
quote90 11937 132966264395 4309522078 206590679 1240596 0 0 0 0 0 0 [rt0,rt3,rt2,rt1,rt3,rt0,rt3,rt759,rt1,rt3,rt0,rt3,rt1,rt3,rt1,rt2,(262274139,950719),rt2,rt3,rt760,rt761,rt1,(197954358,1302503),rt521,rt522] [rt129,rt129,rt129,rt129,rt129,rt129,rt129,rt129,rt238,rt238,rt238,rt130,rt130,rt130,rt238,rt130,rt130,rt130,rt238,rt130,rt130,rt762,rt762,rt521,rt522],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt12,rt0,rt7,rt1,rt2,rt128,rt0,rt68,rt0,rt7,rt5,rt21,rt2,rt0,rt1,rt1,rt0,rt2,rt1,rt234,rt235,rt0,rt2,rt156,rt157] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt7,rt12,rt16,rt16,rt16,rt7,rt16,rt16,rt16,rt32,rt16,rt236,rt237,rt237,rt156,rt157],
quote90 11937 132825033955 4103361352 200530441 1281153 0 0 0 0 0 0 [rt2,rt11,rt1,rt3,rt0,(239016104,1057373),(295782459,832906),rt763,rt2,rt2,rt764,rt0,rt3,rt5,rt0,rt1,rt1,rt1,rt2,rt765,rt766,rt3,(197730955,1304354),rt523,rt524] [rt131,rt131,rt131,rt131,rt131,rt131,rt131,rt131,rt239,rt239,rt239,rt132,rt132,rt132,rt239,rt132,rt132,rt132,rt239,rt132,rt132,rt767,rt767,rt523,rt524],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt0,rt5,rt0,rt68,rt7,rt2,rt21,rt5,rt0,rt7,rt1,rt2,rt5,rt1,rt5,rt234,rt235,rt5,rt490,rt156,rt157] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt32,rt32,rt16,rt16,rt16,rt32,rt16,rt16,rt16,rt32,rt16,rt236,rt237,rt237,rt156,rt157],
quote90 11937 133635900343 3998888042 209854913 1222151 0 0 0 0 0 0 [rt7,rt0,rt7,rt1,rt2,rt2,rt1,(152857282,1731496),rt3,rt0,rt0,rt0,rt2,rt5,rt2,rt1,rt7,rt5,rt2,rt768,rt769,rt1,(199011928,1293738),rt525,rt526] [rt133,rt133,rt133,rt133,rt133,rt133,rt133,rt133,rt7,rt261,rt5,rt158,rt158,rt158,rt261,rt158,rt158,rt158,rt261,rt158,rt770,rt771,rt771,rt525,rt526],
quote90 11937 145706555742 359562428 202924386 1261313 0 0 0 0 0 0 [rt3,rt1,rt2,rt3,rt11,rt3,rt1,rt431,rt3,rt2,rt0,rt0,rt0,rt2,rt1,rt3,rt2,rt1,rt0,rt772,rt773,rt1,rt1,rt527,rt528] [rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt5,rt295,rt295,rt159,rt159,rt159,rt2,rt159,rt159,rt159,rt295,rt159,rt774,rt775,rt775,rt527,rt528],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt2,rt2,rt0,rt2,rt1,rt128,rt1,rt68,rt7,rt2,rt21,rt1,rt2,rt1,rt2,rt12,rt1,rt2,rt0,rt234,rt235,rt0,rt490,rt156,rt157] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt32,rt32,rt16,rt16,rt16,rt32,rt16,rt16,rt16,rt32,rt16,rt236,rt237,rt237,rt156,rt157],
quote90 11937 132414209251 4777497389 193040091 1343230 0 0 0 0 0 0 [rt0,rt3,rt2,rt3,rt3,rt1,rt3,rt776,rt1,rt1,rt0,rt3,rt2,rt3,rt3,rt2,rt1,rt0,rt5,rt777,rt778,rt1,(197551723,1305839),rt529,rt530] [rt134,rt134,rt134,rt134,rt134,rt134,rt134,rt134,rt240,rt240,rt240,rt160,rt160,rt160,rt240,rt160,rt160,rt160,rt240,rt160,rt779,rt780,rt780,rt529,rt530],
quote90 11937 135225714690 1618176933 201793583 1270685 0 0 0 0 0 0 [rt11,rt3,rt3,rt3,rt0,rt1,rt1,rt168,rt11,rt0,rt432,rt0,rt5,rt0,rt1,rt3,rt2,rt2,rt2,rt327,rt328,rt1,rt531,rt262,rt263] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt47,rt34,rt34,rt34,rt47,rt34,rt34,rt34,rt47,rt34,rt329,rt330,rt330,rt262,rt263],
quote90 10181 135225714690 221058815 170456489 1530393 0 0 0 0 0 0 [rt3,rt1,rt3,rt3,rt3,rt1,rt1,rt168,rt3,rt0,rt2,rt0,rt1,rt3,rt2,rt3,rt1,rt1,rt1,rt327,rt328,(325411709,728731),rt531,rt262,rt263] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt47,rt34,rt34,rt34,rt47,rt34,rt34,rt34,rt47,rt34,rt329,rt330,rt330,rt262,rt263],
quote90 11937 135225714690 3423342253 201793583 1270685 0 0 0 0 0 0 [rt3,rt3,rt1,rt1,rt3,rt1,rt3,rt168,rt3,rt1,rt432,rt1,rt1,rt0,rt1,rt1,rt0,rt3,rt0,rt327,rt328,rt3,rt531,rt262,rt263] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt47,rt34,rt34,rt34,rt5,rt34,rt34,rt34,rt47,rt34,rt329,rt330,rt330,rt262,rt263]]
private theorem success : checkAll pk2_29_12_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨29661494812601992,48132490523539320,43488486483342832,55717157508478752,38321158525005232,52041844663579488,50248841193643672,57727202646416528⟩,⟨29661494367651212,44734310164474976,39063848703754976,50672812313520464,35460376317921236,47937404009592448,43997866733424816,53011042238037744⟩,⟨16932758334836564,35666937663547832,35745370482954356,43073982522230944,32333136401729524,41017163645238256,39168356374226056,45528359705728304⟩,⟨16932755930063244,33727783363346504,35646167707655312,42315404485321976,29247230725588664,40118288245084208,39168353969452736,44870041166641592⟩,⟨14144768607472014,31591427005028160,33944945879927264,40569279319464288,26732227545423056,38006486141352440,37825463219804776,43338352638337720⟩,⟨14144767696536190,31591426094092336,29984909514500388,38773707945641240,25301833573356428,37277501237652488,34967962258141220,41874447691372608⟩,⟨11644493664384188,28344623910471904,29984906987824264,37138121854425440,24443595210001824,34533133903342032,34584647981954260,40323693235086384⟩,⟨11644493147941176,28344623394028892,27692354805951244,36038934094988240,23377002898090680,34017424220826512,32848294113761724,39303127909909744⟩,⟨6186605155505020,27168330701665404,25399800362241912,34729497380348932,18778663647456132,32583753807801056,30324702700434580,37726574427919632⟩,⟨6186604498404148,24804191954856324,25399799705141040,33678263256419100,18778662990355260,31028250034041596,30324702043333708,36892560055045792⟩,⟨6186604389008260,24804191845460436,25399799595745152,33678263147023212,18778662880959372,31028249924645708,30324701933937820,36892559945649904⟩,⟨5529649587019228,22499154590208848,25399796977959072,32653307899078896,18776871371233284,29511631768117512,30324699316151740,36079393954985184⟩,⟨5529648648674660,22499153651864280,22088104807791200,29246851686029172,17795594745169158,28992188075853780,27932508121861784,34686705399601684⟩,⟨9865129592,13299189621651878,15464722000198686,22010146532443748,12889215962625462,20865442607367920,20512534256422776,26153700545241672⟩,⟨9712407544,6305629901780483,6955940892005622,13261561081378560,8138615335741796,14511289134798190,15094546515339874,21467220314396268⟩]
private theorem credit : claim92 pk2_29_12_8_0 mn introIndices startCap (flat92 58923251803975344) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_12_8_0 lg 58923251803975344 ≤ 99159526661109463 := by decide +kernel
theorem cert : Cert pk2_29_12_8_0 vx1 99159526661109463 := approve _ lg mn tickets _ success 58923251803975344 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_12_8_0 99159526661109463 ≤ 103096682004867474 := by decide +kernel
end pk2_29_12_8_0_v
namespace pk2_29_13_12_0_v
private def lg : Ledger := ⟨vx1,![405211970650,72710841571,2561760545,719101610],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx41,
vx57,
vx0,
vx42,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,731194631182,267293517,146191221],
![15080393019656,0,168431868321,1394651805],
![0,0,12799584699,0],
![27564707872140,566360156109,0,0],
vx19] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx58
  | some i => match i.val with
    | 1 => ![339162332108,51041092863,8669967027,546762934]
    | 3 => ![693339279803,59411799342,14014070270,259534836]
    | 4 => ![594651716803,55292408863,12524991395,305435323]
    | 5 => vx4
    | 7 => vx4
    | 9 => ![1387678283514,118380345744,21126235758,665067500]
    | 10 => vx4
    | 12 => ![1411822016453,118836372446,21497582524,652442010]
    | 13 => vx4
    | 15 => ![1501512171034,121000169884,22934256240,612627364]
    | 16 => ![1955037902453,135334493252,29585367079,504793333]
    | 17 => vx4
    | 18 => ![1383724224124,118305673662,20878747876,667135400]
    | 23 => vx58
    | 24 => vx58
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt0,rt0,rt433,rt424,rt358,rt359,rt360,rt2,(249007780,1000914),rt619,rt1,rt620,rt1,rt781,rt1,rt782,rt0,(218157244,1175238),rt621,rt622,(305451629,798909),rt751,rt202,rt145] [rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt177,rt177,rt177,rt76,rt76,rt76,rt177,rt76,rt76,rt76,rt177,rt76,rt76,rt430,rt430,rt202,rt145],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt2,rt3,rt0,rt1,rt0,rt361,rt5,rt362,rt0,rt1,rt783,rt3,rt0,rt1,rt2,rt0,rt0,rt1,rt1,rt623,rt624,rt3,(192668996,1346305),rt371,rt372] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt178,rt178,rt178,rt100,rt100,rt100,rt178,rt100,rt100,rt100,rt178,rt100,rt625,rt784,rt784,rt371,rt372],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt3,rt368,rt3,rt1,rt611,rt363,rt364,rt365,rt2,rt0,rt626,rt1,rt1,rt11,rt0,rt0,rt0,rt0,rt2,rt627,rt628,rt3,(191552972,1355554),rt373,rt374] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt179,rt179,rt179,rt101,rt101,rt101,rt179,rt101,rt101,rt101,rt179,rt101,rt629,rt785,rt785,rt373,rt374],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt12,rt0,rt0,rt2,rt0,rt5,rt1,rt58,rt21,rt0,rt2,rt0,rt7,rt0,rt7,rt7,rt2,rt7,rt5,rt180,rt181,rt3,rt434,rt65,rt66] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt25,rt25,rt25,rt13,rt13,rt13,rt25,rt13,rt13,rt13,rt25,rt13,rt182,rt241,rt241,rt65,rt66],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt0,rt1,rt1,rt3,rt3,rt73,rt435,rt58,rt0,rt1,rt2,rt1,rt5,rt0,rt5,rt0,rt0,rt1,rt0,rt180,rt181,rt3,rt0,rt65,rt66] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt25,rt25,rt25,rt13,rt13,rt13,rt25,rt13,rt13,rt13,rt25,rt13,rt182,rt241,rt241,rt65,rt66],
quote90 11937 118379564233 4841453720 169229049 1544419 0 0 0 0 0 0 [rt0,rt1,rt0,rt1,rt1,(213396259,1202141),rt1,rt630,rt2,rt2,(178073586,1467266),rt0,rt0,rt0,rt1,rt0,rt631,rt2,rt1,rt632,rt633,rt1,(195938628,1319208),rt375,rt376] [rt77,rt77,rt77,rt77,rt77,rt77,rt77,rt77,rt183,rt183,rt183,rt78,rt78,rt78,rt183,rt78,rt78,rt78,rt183,rt78,rt78,rt786,rt786,rt375,rt376],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt7,rt0,rt5,rt5,rt1,rt73,rt1,rt58,rt0,rt2,rt377,rt2,rt1,rt1,rt1,rt2,rt1,rt0,rt0,rt180,rt181,rt2,rt2,rt65,rt66] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt7,rt21,rt5,rt13,rt13,rt13,rt25,rt13,rt13,rt13,rt12,rt13,rt182,rt241,rt241,rt65,rt66],
quote90 11937 118835590547 4635013647 172173387 1516164 0 0 0 0 0 0 [rt5,rt3,rt3,rt3,rt0,rt1,rt3,rt634,rt2,rt1,rt635,rt1,rt1,rt0,rt2,rt1,rt0,rt1,rt1,rt636,rt637,rt3,(196211658,1316945),rt378,rt379] [rt79,rt79,rt79,rt79,rt79,rt79,rt79,rt79,rt2,rt310,rt2,rt80,rt80,rt80,rt310,rt80,rt80,rt80,rt310,rt80,rt80,rt787,rt787,rt378,rt379],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt5,rt1,rt5,rt2,rt0,rt2,rt5,rt58,rt5,rt0,rt5,rt5,rt1,rt7,rt2,rt12,rt12,rt1,rt0,rt180,rt181,rt1,rt434,rt65,rt66] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt25,rt25,rt25,rt13,rt13,rt13,rt25,rt13,rt13,rt13,rt25,rt13,rt182,rt241,rt241,rt65,rt66],
quote90 11937 120999376373 4485854318 183111233 1425516 0 0 0 0 0 0 [rt12,rt2,rt12,rt5,rt0,rt0,rt1,rt788,rt0,rt2,rt0,rt0,rt5,rt1,rt5,rt2,rt2,rt2,rt21,rt638,rt639,rt0,(197225934,1308539),rt380,rt145] [rt81,rt81,rt81,rt81,rt81,rt81,rt81,rt81,rt273,rt2,rt273,rt82,rt82,rt82,rt273,rt82,rt82,rt82,rt2,rt82,rt82,rt789,rt789,rt380,rt145],
quote90 11937 135333703000 978254713 238419233 1060745 0 0 0 0 0 0 [rt3,rt3,rt2,rt11,rt3,rt3,rt3,rt640,rt0,rt0,rt1,rt1,rt0,rt1,rt5,rt2,rt0,rt2,rt1,rt641,rt642,rt1,(202354689,1266034),rt381,rt382] [rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt184,rt184,rt184,rt102,rt102,rt102,rt184,rt102,rt102,rt102,rt184,rt102,rt643,rt790,rt790,rt381,rt382],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt5,rt1,rt1,rt1,rt1,rt73,rt5,rt58,rt7,rt2,rt12,rt0,rt2,rt1,rt2,rt12,rt1,rt2,rt2,rt180,rt181,rt1,rt434,rt65,rt66] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt25,rt25,rt25,rt13,rt13,rt13,rt25,rt13,rt13,rt13,rt5,rt13,rt182,rt241,rt241,rt65,rt66],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt1,rt3,rt0,rt746,rt0,rt791,rt1,rt489,rt0,rt1,(176797875,1477838),rt1,rt0,rt5,rt1,rt1,rt0,rt0,(303529105,805669),(80703000,3395289),(42742754,6535215),rt3,(195893913,1319579),rt792,rt793] [rt49,rt49,rt49,rt49,rt49,rt49,rt49,rt49,rt383,rt383,rt383,rt311,rt311,rt311,rt383,rt311,rt311,rt311,rt383,rt311,(70092345,3930355),(116118158,2317497),(116118158,2317497),rt792,rt793],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt1,rt3,rt1,rt3,rt1,rt1,rt3,rt122,rt1,rt0,rt0,rt11,rt2,rt1,rt2,rt2,rt5,rt0,rt0,rt296,rt297,rt3,rt532,rt146,rt147] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt36,rt36,rt36,rt23,rt23,rt23,rt36,rt23,rt23,rt23,rt36,rt23,rt298,rt331,rt331,rt146,rt147],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt1,rt3,rt1,rt3,rt3,rt231,rt3,rt122,rt1,rt3,rt436,rt3,rt2,rt2,rt0,rt0,rt1,rt2,rt0,rt296,rt297,rt1,rt532,rt146,rt147] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt36,rt36,rt36,rt23,rt23,rt23,rt36,rt23,rt23,rt23,rt36,rt23,rt298,rt331,rt331,rt146,rt147],
quote90 11937 122988577743 3282310445 192451227 1348110 0 0 0 0 0 0 [rt0,rt1,rt0,rt3,rt3,rt0,rt1,rt122,rt0,rt2,rt0,rt3,rt0,rt0,rt0,rt0,rt0,rt1,rt1,rt296,rt297,rt3,rt532,rt146,rt147] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt36,rt36,rt36,rt23,rt23,rt23,rt36,rt23,rt23,rt23,rt36,rt23,rt298,rt331,rt331,rt146,rt147]]
private theorem success : checkAll pk2_29_13_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22954302181397216,41425297892334544,36781293852138064,49009964877273984,31613965893800452,45334652032374704,43541648562438896,51020010015211744⟩,⟨22954301672067156,38027117468890912,32356656008170932,43965619617936416,28753183622337180,41230211314008392,37290674037840760,46303849542453688⟩,⟨21264037292457908,29749820323622808,29038177536243080,36366789575519688,26619038941459832,34383017816606884,32461163427514780,38821166759017024⟩,⟨13977954895132944,28871464909604320,29038175102643416,35608211509784372,24819990638766288,33579375464351648,32461160993915116,38162848191103968⟩,⟨11511635739384616,26976984503684024,27669061559258112,34063807661784860,22650119035240492,31905146928427540,31336941024702980,36687407782998248⟩,⟨11511635416231820,26976984180531228,24437576072130616,32646442707011896,21384381973922256,31345128147917524,29012985368256896,35380442495531388⟩,⟨9056255508360240,24098901028304356,24437573519537940,31118781116986160,20503957144232328,29076633124439984,28661028254423740,33958796766819324⟩,⟨9056254694916720,24098900214860836,22514907954697208,30241295292457416,19549981194466132,28661821302985164,27214186419080532,33089589647609980⟩,⟨4089252080598923,23454926075608004,20592240431521420,29170494736523152,15380936946140504,27550810163919352,25043271025804304,31745213790203272⟩,⟨4089251435206671,21272877656130224,20592239786129168,28203930225778596,15380936300748252,26179556198213988,25043270380412052,30990064664315360⟩,⟨4089250989928411,21272877210851964,20592239340850908,28203929780500336,15380935855469992,26179555752935728,25043269935133792,30990064219037100⟩,⟨3829166936987548,19145377963793272,20374084638162080,27261527344456536,15380933188144692,24842581098305144,25043267267808492,30253791783228532⟩,⟨3829164970620552,19145375997426276,17616596388265996,24562466994436008,14525244832803092,24420564084937268,23002040740023592,29096877846801812⟩,⟨2596442488,12874608026327018,7999113118927387,18181054945254240,10246812474907074,17371374727829016,16607442541741362,21737584470225780⟩,⟨2428866588,5844024457504026,5280044284038115,11124066312675552,6512173239204528,12423248864115630,11792215094376054,17703290719287156⟩]
private theorem credit : claim92 pk2_29_13_12_0 mn introIndices startCap (flat92 52216054349341856) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_13_12_0 lg 52216054349341856 ≤ 90214119663036811 := by decide +kernel
theorem cert : Cert pk2_29_13_12_0 vx1 90214119663036811 := approve _ lg mn tickets _ success 52216054349341856 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_13_12_0 90214119663036811 ≤ 94002287819644878 := by decide +kernel
end pk2_29_13_12_0_v
namespace pk2_29_13_13_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![858389821530,141404127790,13420047148,0],
vx0,
vx0,
vx42,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,250624346941,267293517,146191221],
![15080393019657,480570284241,181231453020,1394651805],
vx0,
![27564707872140,424760097818,0,0],
vx59] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx60
  | some i => match i.val with
    | 1 => ![339162332107,51041099754,8669967027,546762934]
    | 3 => ![693339279801,59411799342,14014070270,259534836]
    | 4 => ![594651716801,55292408863,12524991395,305435323]
    | 5 => ![1294739629452,116673288390,19536075448,714398328]
    | 7 => vx43
    | 9 => ![1387678283513,118380345744,21126235754,665067500]
    | 10 => vx43
    | 12 => ![1411822016452,118836372446,21497582524,652442010]
    | 13 => vx43
    | 15 => ![1501512171033,121000169884,22934256240,612627364]
    | 16 => ![1955037902452,135334493252,29585367079,504793333]
    | 17 => vx43
    | 18 => ![1379542816443,118226693076,20950723077,669321950]
    | 23 => vx60
    | 24 => vx60
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,rt644,rt1,rt433,rt2,rt358,rt359,rt360,rt5,(249007780,1000914),rt619,rt0,rt620,rt1,rt781,rt2,rt782,rt2,rt1,rt621,rt622,rt1,rt751,rt202,rt145] [rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt177,rt177,rt177,rt76,rt76,rt76,rt177,rt76,rt76,rt76,rt177,rt76,rt76,rt430,rt430,rt202,rt145],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt0,rt1,rt0,rt3,rt5,rt361,rt1,rt362,rt0,rt2,rt2,rt1,rt2,rt3,rt0,rt1,rt0,rt5,rt5,rt623,rt624,rt3,(192668996,1346305),rt371,rt372] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt178,rt178,rt178,rt100,rt100,rt100,rt178,rt100,rt100,rt100,rt178,rt100,rt625,rt784,rt784,rt371,rt372],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt3,rt368,rt1,rt1,rt1,rt363,rt364,rt365,rt0,rt2,rt626,rt1,rt0,rt3,rt2,rt0,rt5,rt1,rt1,rt627,rt628,rt1,(191552972,1355554),rt373,rt374] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt179,rt179,rt179,rt101,rt101,rt101,rt179,rt101,rt101,rt101,rt179,rt101,rt629,rt785,rt785,rt373,rt374],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt12,rt2,rt1,rt0,rt5,rt0,rt0,rt58,rt5,rt2,rt2,rt0,rt12,rt1,rt5,rt7,rt21,rt5,rt0,rt180,rt181,rt1,rt434,rt202,rt66] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt25,rt25,rt25,rt13,rt13,rt13,rt25,rt13,rt13,rt13,rt25,rt13,rt182,rt241,rt241,rt202,rt66],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt1,rt1,rt0,rt3,rt3,rt73,rt435,rt58,rt2,rt0,rt377,rt3,rt2,rt0,rt2,rt2,rt0,rt2,rt0,rt180,rt181,(315528255,763481),rt434,rt65,rt66] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt25,rt25,rt25,rt13,rt13,rt13,rt25,rt13,rt13,rt13,rt25,rt13,rt182,rt241,rt241,rt65,rt66],
quote90 11937 118379564233 4841453720 169229049 1544419 0 0 0 0 0 0 [rt1,rt3,rt0,rt1,rt3,(213396259,1202141),rt3,rt630,rt0,rt2,rt0,rt2,rt0,rt1,rt1,rt1,rt631,rt1,rt1,rt632,rt633,rt3,(195938628,1319208),rt375,rt376] [rt77,rt77,rt77,rt77,rt77,rt77,rt77,rt77,rt183,rt183,rt183,rt78,rt78,rt78,rt183,rt78,rt78,rt78,rt183,rt78,rt78,rt786,rt786,rt375,rt376],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt5,rt3,rt169,rt1,rt0,rt73,rt0,rt58,rt0,rt7,rt377,rt21,rt0,rt0,rt0,rt0,rt2,rt0,rt1,rt180,rt181,rt2,rt434,rt65,rt66] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt25,rt21,rt13,rt13,rt13,rt25,rt13,rt13,rt13,rt5,rt13,rt182,rt241,rt241,rt65,rt66],
quote90 11937 118835590547 4635013647 172173387 1516164 0 0 0 0 0 0 [rt2,rt11,rt1,rt3,rt2,(217147235,1180945),(268719733,928057),rt634,rt2,rt2,rt635,rt5,rt3,rt5,rt2,rt0,rt2,rt1,rt2,rt636,rt637,rt3,(196211658,1316945),rt378,rt379] [rt79,rt79,rt79,rt79,rt79,rt79,rt79,rt79,rt310,rt310,rt310,rt80,rt80,rt80,rt310,rt80,rt80,rt80,rt310,rt80,rt80,rt787,rt787,rt378,rt379],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt0,rt0,rt2,rt0,rt0,rt0,rt2,rt58,rt2,rt0,rt7,rt12,rt2,rt12,rt5,rt7,rt5,rt1,rt0,rt180,rt181,rt0,rt434,rt65,rt66] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt25,rt25,rt25,rt13,rt13,rt13,rt25,rt13,rt13,rt13,rt25,rt13,rt182,rt241,rt241,rt65,rt66],
quote90 11937 120999376373 4485854318 183111233 1425516 0 0 0 0 0 0 [rt5,rt0,rt5,rt0,rt1,rt2,rt1,rt788,rt0,rt5,rt5,rt1,rt5,rt2,rt2,rt0,rt7,rt5,rt21,rt638,rt639,rt3,(197225934,1308539),rt380,rt145] [rt81,rt81,rt81,rt81,rt81,rt81,rt81,rt81,rt2,rt273,rt273,rt82,rt82,rt82,rt273,rt82,rt82,rt82,rt2,rt82,rt82,rt789,rt789,rt380,rt145],
quote90 11937 135333703000 978254713 202924386 1261313 0 0 0 0 0 0 [rt1,rt3,rt0,rt3,rt11,rt3,rt1,rt640,rt1,rt2,rt0,rt1,rt1,rt3,rt1,rt1,rt0,rt2,rt0,rt641,rt642,rt1,(202354689,1266034),rt381,rt382] [rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt184,rt184,rt184,rt102,rt102,rt102,rt184,rt102,rt102,rt102,rt184,rt102,rt643,rt790,rt790,rt381,rt382],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt0,rt1,rt0,rt1,rt0,rt73,rt0,rt58,rt7,rt0,rt2,rt1,rt1,rt0,rt3,rt21,rt1,rt5,rt1,rt180,rt181,rt1,rt434,rt65,rt66] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt25,rt25,rt25,rt13,rt13,rt13,rt25,rt13,rt13,rt13,rt25,rt13,rt182,rt241,rt241,rt65,rt66],
quote90 11937 118225901120 5248546851 168236922 1555755 0 0 0 0 0 0 [rt5,rt3,rt0,rt1,rt3,(211623404,1212158),rt1,(129325399,2064552),rt2,rt3,rt2,rt2,rt1,rt2,rt3,rt2,rt2,rt0,rt3,(80872354,3388377),(42663042,6547477),rt3,(195846627,1319970),rt533,rt534] [rt205,rt205,rt205,rt205,rt205,rt205,rt205,rt205,rt299,rt299,rt299,rt221,rt221,rt221,rt299,rt221,rt221,rt221,rt299,rt221,(69961628,3937495),(116090129,2318035),(116090129,2318035),rt533,rt534],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt3,rt1,rt3,rt3,rt3,rt231,rt3,rt122,rt0,rt2,rt2,rt1,rt1,rt1,rt0,rt1,rt0,rt0,rt1,rt296,rt297,(320716300,745240),rt532,rt146,rt147] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt36,rt36,rt36,rt23,rt23,rt23,rt36,rt23,rt23,rt23,rt36,rt23,rt298,rt331,rt331,rt146,rt147],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt3,rt0,rt3,rt1,rt3,rt1,rt3,rt122,rt0,rt1,rt0,rt3,rt2,rt0,rt0,rt1,rt5,rt2,rt0,rt296,rt297,rt3,rt532,rt146,rt147] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt36,rt36,rt36,rt23,rt23,rt23,rt36,rt23,rt23,rt23,rt36,rt23,rt298,rt331,rt331,rt146,rt147],
quote90 11937 122988577743 2224356382 170456489 1530393 0 0 0 0 0 0 [rt1,rt3,rt0,rt11,rt3,rt1,rt3,rt122,rt1,rt1,rt2,rt3,rt0,rt3,rt1,rt5,rt0,rt1,rt1,rt296,rt297,rt1,rt532,rt146,rt147] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt36,rt36,rt36,rt23,rt23,rt23,rt36,rt23,rt23,rt23,rt36,rt23,rt298,rt331,rt331,rt146,rt147]]
private theorem success : checkAll pk2_29_13_13_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20967769884130744,39438765595068072,34794761554871588,47023432580007512,29627433596533984,43348119735108240,41555116265172432,49033477717945280⟩,⟨20967769374812112,36040585171635872,30370123710915892,41979087320681376,26766651325082140,39243679016753352,35304141740585720,44317317245198640⟩,⟨11991425031480994,28604537963474512,27051645238991472,34380257278268076,24632506644208224,32396485519355276,30474631130263188,36834634461765408⟩,⟨11991422597887690,26884932612359072,27051642805398168,33621679212539124,22833458341521036,31592843167106396,30474628696669884,36176315893858720⟩,⟨9525082299732516,24990431064031920,25682508119606004,32077254222132760,20663565595588388,29918593488775436,29350387585050884,34700854343346148⟩,⟨9525081976695132,24990430740994536,22451022632593924,30659889267475204,19397828534385564,29358574708380832,27026431928720236,33393889055994704⟩,⟨7069681206633525,22112326726577636,22450999217811220,29132206815259448,18517382842505612,27090058822713268,26674453952697044,31972222465092612⟩,⟨7069680393192997,22112325913137108,20528333652973480,28254720990733692,17563406892742408,26675247001261440,25227612117356824,31103015345886248⟩,⟨2102654094196254,21468328089205340,18605642445118748,27183896750120484,13394338959737836,25564212177516688,23056673039401660,29758615803800604⟩,⟨2102653448805002,19286279669728556,18605641799727496,26217332239376928,13394338314346584,24192958211812324,23056672394010408,29003466677913696⟩,⟨2102653003528582,19286279224452136,18605641354451076,26217331794100508,13394337869070164,24192957766535904,23056671948733988,29003466232637276⟩,⟨1842547549600301,17158758576406018,18387465250774832,25274907957069284,13394313800757440,22855961710917900,23056647880421264,28267172395841284⟩,⟨1842546011636385,17158757038442102,15629977429281828,22575848035451832,12538625873818918,22433945125953104,21015421781039436,27110258887817644⟩,⟨1842545598615334,9906790033631572,5892105698157370,16194435986272024,8260193515924854,15384755768846796,14620823582759148,19750965511243560⟩,⟨2029231994,5590383541139999,4440764497077822,10031146008985828,5618474126735006,11275909234916674,10059236594580834,15716671702762502⟩]
private theorem credit : claim92 pk2_29_13_13_0 mn introIndices startCap (flat92 50229523588543584) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_13_13_0 lg 50229523588543584 ≤ 88227588902242357 := by decide +kernel
theorem cert : Cert pk2_29_13_13_0 vx1 88227588902242357 := approve _ lg mn tickets _ success 50229523588543584 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_13_13_0 88227588902242357 ≤ 91833945798995056 := by decide +kernel
end pk2_29_13_13_0_v
namespace pk2_29_13_5_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1174100839771,182215539723,16430796142,0],
vx0,
vx0,
![447791531592,0,0,1242687393],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,699454698235,0,0],
![14886900238365,0,153335119858,1649376936],
![0,2165781779,0,0],
![29925221619630,417836106672,38806145830,0],
![22461283544191,137286788672,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx61
  | some i => match i.val with
    | 1 => ![339162338037,51041105712,8669967151,546762934]
    | 3 => vx54
    | 4 => vx55
    | 5 => vx21
    | 7 => vx21
    | 9 => ![1378996702451,119399291578,22092385632,669607614]
    | 10 => vx21
    | 12 => ![1413776687451,120026445754,21332201082,651420038]
    | 13 => vx21
    | 15 => ![1501512618572,121608472322,22908465120,612627138]
    | 16 => ![1956567859432,135393372024,29522269599,504485767]
    | 17 => vx21
    | 18 => ![1410495579302,117801503074,20475927582,681095872]
    | 23 => vx61
    | 24 => vx61
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt2,rt0,rt433,rt424,rt358,rt359,rt360,rt0,rt0,rt794,rt3,rt0,rt3,rt2,rt2,rt2,rt0,rt0,rt606,rt607,rt0,(195109771,1326077),rt425,rt426] [rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt172,rt172,rt172,rt70,rt70,rt70,rt172,rt70,rt70,rt70,rt172,rt70,rt70,rt722,rt722,rt425,rt426],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt0,rt3,rt0,(251148897,989835),rt1,rt361,rt1,rt362,rt0,rt0,rt608,rt3,rt5,rt11,rt2,rt0,rt0,rt2,rt1,rt609,rt610,rt3,(199115028,1292883),rt723,rt724] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt173,rt173,rt173,rt71,rt71,rt71,rt173,rt71,rt71,rt71,rt173,rt71,rt71,rt725,rt725,rt723,rt724],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt3,rt368,rt3,rt427,rt1,rt363,rt364,rt365,rt0,rt1,rt795,rt11,rt1,rt3,rt2,rt1,rt5,rt2,rt0,rt612,rt613,rt3,(197999005,1302133),rt726,rt727] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt174,rt174,rt174,rt72,rt72,rt72,rt174,rt72,rt72,rt72,rt174,rt72,rt72,rt728,rt728,rt726,rt727],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt7,rt0,rt2,rt2,rt0,rt0,rt1,rt58,rt0,rt1,rt0,rt1,rt7,rt0,rt5,rt2,rt169,rt2,rt2,rt175,rt176,rt5,rt428,rt227,rt228] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt41,rt2,rt41,rt10,rt10,rt10,rt2,rt10,rt10,rt10,rt2,rt10,rt10,rt369,rt370,rt227,rt228],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt5,rt3,rt0,(296001089,832137),rt0,rt73,rt1,rt58,rt2,rt1,rt0,rt3,rt0,rt2,rt2,rt1,rt0,rt0,rt2,rt175,rt176,rt3,rt428,rt227,rt228] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt41,rt41,rt41,rt10,rt10,rt10,rt41,rt10,rt10,rt10,rt41,rt10,rt10,rt369,rt370,rt227,rt228],
quote90 11937 119398438463 4804298542 168170300 1556517 0 0 0 0 0 0 [rt2,rt11,rt0,rt1,rt3,(223155349,1146996),rt3,rt729,rt2,rt0,rt0,rt1,rt0,rt1,rt1,rt3,rt3,rt0,rt3,rt730,rt731,rt3,(202286482,1266600),rt732,rt733] [rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt0,rt0,rt0,rt124,rt124,rt124,rt0,rt124,rt124,rt124,rt0,rt124,rt124,rt734,rt734,rt732,rt733],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt2,rt0,rt7,rt1,rt2,rt73,rt0,rt58,rt0,rt7,rt0,rt7,rt2,rt0,rt2,rt0,rt2,rt0,rt0,rt175,rt176,rt3,rt428,rt227,rt228] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt7,rt7,rt10,rt10,rt10,rt7,rt10,rt10,rt10,rt7,rt10,rt10,rt369,rt370,rt227,rt228],
quote90 11937 120025574463 4589789712 172411763 1514188 0 0 0 0 0 0 [rt1,rt3,rt1,rt796,rt2,rt516,rt3,rt517,rt0,rt0,rt735,rt1,rt1,rt1,rt3,rt2,rt1,rt3,rt0,rt614,rt615,rt0,(202679796,1263340),rt736,rt737] [rt63,rt63,rt63,rt63,rt63,rt63,rt63,rt63,rt229,rt2,rt229,rt74,rt74,rt74,rt229,rt74,rt74,rt74,rt5,rt74,rt74,rt738,rt738,rt736,rt737],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt0,rt0,rt2,rt0,rt2,rt0,rt2,rt58,rt2,rt0,rt5,rt5,rt2,rt2,rt2,rt12,rt5,rt0,rt1,rt175,rt176,rt0,rt2,rt227,rt228] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt41,rt2,rt41,rt10,rt10,rt10,rt41,rt10,rt10,rt10,rt41,rt10,rt10,rt369,rt370,rt227,rt228],
quote90 11937 121607588752 4462415996 170456489 1530393 0 0 0 0 0 0 [rt7,rt0,rt7,rt5,rt0,rt0,rt0,(141410226,1882455),rt0,rt0,(202779660,1262513),rt0,rt5,rt0,rt0,rt2,rt5,rt7,rt7,(92562921,2945713),rt739,rt3,(203671971,1257089),rt740,rt741] [rt272,rt272,rt272,rt272,rt272,rt272,rt272,rt272,rt0,rt0,rt0,rt125,rt125,rt125,rt5,rt125,rt125,rt125,rt2,rt125,rt125,rt742,rt742,rt740,rt741],
quote90 11937 135392576966 974743156 238605832 1059691 0 0 0 0 0 0 [rt3,rt11,rt0,rt3,rt3,(298204682,824389),rt3,rt518,rt0,rt5,rt2,rt0,rt1,rt3,rt0,rt2,rt1,rt5,rt5,rt616,rt617,rt3,rt1,rt743,rt744] [rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt269,rt1,rt1,rt75,rt75,rt75,rt269,rt75,rt75,rt75,rt1,rt75,rt75,rt745,rt745,rt743,rt744],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt1,rt0,rt0,rt0,rt0,rt73,rt0,rt58,rt21,rt1,rt5,rt1,rt1,rt1,rt1,rt5,rt1,rt5,rt0,rt175,rt176,rt0,rt428,rt227,rt228] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt41,rt41,rt2,rt10,rt10,rt10,rt2,rt10,rt10,rt10,rt41,rt10,rt10,rt369,rt370,rt227,rt228],
quote90 11937 117800630494 5262665765 172011636 1517505 0 0 0 0 0 0 [rt1,rt11,rt2,rt3,rt3,(206827489,1239258),rt3,(126394563,2120065),rt0,rt1,rt0,rt1,rt1,rt0,rt3,rt1,rt5,rt0,rt3,(86839303,3144866),(57808215,4796361),rt1,(202642692,1263648),(142432525,1867050),(143188987,1855652)] [rt437,rt437,rt437,rt437,rt437,rt437,rt437,rt437,rt645,rt645,rt645,rt438,rt438,rt438,rt645,rt438,rt438,rt438,rt645,rt438,rt438,(119313426,2256109),(120118567,2240640),(142432525,1867050),(143188987,1855652)],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt1,rt231,rt1,rt122,rt1,rt0,rt0,rt3,rt1,rt3,rt0,rt0,rt2,rt0,rt2,rt292,rt293,(305809648,797651),rt618,rt324,rt325] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt38,rt38,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt326,rt326,rt324,rt325],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt3,rt1,rt3,rt1,rt3,rt231,rt1,rt122,rt2,rt11,rt2,rt3,rt0,rt5,rt2,rt0,rt2,rt2,rt2,rt292,rt293,(305809648,797651),rt618,rt324,rt325] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt38,rt38,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt326,rt326,rt324,rt325],
quote90 11937 122988577743 2224356382 192451227 1348110 0 0 0 0 0 0 [rt0,rt11,rt1,rt3,rt3,rt231,rt3,rt122,rt2,rt1,rt0,rt3,rt1,rt3,rt2,rt0,rt0,rt2,rt0,rt292,rt293,rt1,rt618,rt324,rt325] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt38,rt38,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt326,rt326,rt324,rt325]]
private theorem success : checkAll pk2_29_13_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20967787498116124,39438783209053456,34794779168856964,47023450193992896,29627451210519364,43348137349093616,41555133879157808,49033495331930656⟩,⟨20967786997186404,36040602794010160,30370141333290180,41979104943055664,26766668947456472,39243696639127632,35304159362960008,44317334867572928⟩,⟨11991442655457564,28604555587451092,27051662862968036,34380274902244628,24632524268184832,32396503143331856,30474648754239764,36834652085741984⟩,⟨11991423541024300,26884933555495696,27051643748534772,33621680155675720,22833459284657648,31592844110243024,30474629639806500,36176316836995336⟩,⟨9525086649394990,24990435413694408,25682512469268480,32077258571795228,20663569945250868,29918597838437924,29350391934713368,34700858693008628⟩,⟨9525085826220078,24990434590519496,22451026482118868,30659893117000148,19397832383910516,29358578557905792,27026435778245196,33393892905519644⟩,⟨7069688412887820,22112333932831948,22451006424065520,29132214021513748,18517390048759908,27090066028967580,26674461158951364,31972229671346912⟩,⟨7069687653507952,22112333173452080,20528340913288440,28254728251048652,17563414153057362,26675254261576412,25227619377671796,31103022606201220⟩,⟨2102665160331384,21468339155340464,18605653511253864,27183907816255596,13394350025872960,25564223243651812,23056684105536780,29758626869935728⟩,⟨2102663400840392,19286289621763940,18605651751762872,26217342191412296,13394348266381968,24192968163847708,23056682346045788,29003476629949080⟩,⟨2102663243650732,19286289464574280,18605651594573212,26217342034222636,13394348109192308,24192968006658048,23056682188856128,29003476472759420⟩,⟨1842561240084257,17158772266889978,18387478941258788,25274921647553224,13394327491241396,22855975401401856,23056661570905216,28267186086325240⟩,⟨1842552736370681,17158763763176402,15629984154016124,22575854760186128,12538632598553214,22433951850687400,21015428505773728,27110265612551940⟩,⟨1842552317007481,7597398997545863,10115011167594746,16194442704664168,8260200234317001,15384762487238942,14620830301151290,19750972229635708⟩,⟨8803672178,5590390315580183,4440771271518006,10031152783426010,5618480901175190,11275916009356858,10059243369021018,15716678477202686⟩]
private theorem credit : claim92 pk2_29_13_5_0 mn introIndices startCap (flat92 50229542763041184) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_13_5_0 lg 50229542763041184 ≤ 91687089999196545 := by decide +kernel
theorem cert : Cert pk2_29_13_5_0 vx1 91687089999196545 := approve _ lg mn tickets _ success 50229542763041184 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_13_5_0 91687089999196545 ≤ 95293446895949244 := by decide +kernel
end pk2_29_13_5_0_v
namespace pk2_29_13_8_0_v
private def lg : Ledger := ⟨vx1,vx9,fun i => ([vx0,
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
vx62,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,747330186322,6336373607,135000519],
![14939531654484,0,160349676158,1567327090],
![0,0,12646140825,0],
![27564707872140,575179701338,0,0],
vx19] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx63
  | some i => match i.val with
    | 1 => ![339162325144,51041099859,8669967031,546763208]
    | 3 => ![738601170143,59411246451,13243075954,259539130]
    | 4 => ![914551670323,70570931743,17519895973,193422830]
    | 5 => vx10
    | 7 => vx10
    | 9 => ![1811201466978,132967047846,24377708463,672076890]
    | 10 => vx10
    | 12 => ![1791446454649,132825838806,23662600601,679915474]
    | 13 => vx10
    | 15 => ![1904720345299,133636699941,24762888245,637259104]
    | 16 => ![2601166651079,145707349760,29780347100,475691074]
    | 17 => vx10
    | 18 => ![1775597221259,132414995729,22778739056,686204150]
    | 23 => vx63
    | 24 => vx63
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt0,rt0,rt797,rt429,rt411,rt412,rt413,rt1,rt2,(138238780,1930243),rt5,rt0,rt2,rt0,rt1,rt0,rt1,rt0,rt749,rt750,rt3,rt751,rt202,rt145] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt232,rt232,rt232,rt127,rt127,rt127,rt232,rt127,rt127,rt127,rt232,rt127,rt127,rt430,rt430,rt202,rt145],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt0,rt1,rt2,rt439,rt2,rt414,rt0,rt415,rt1,rt0,(161811506,1629177),rt0,rt2,rt3,rt0,rt3,rt0,rt0,rt2,rt752,rt753,rt3,(193180846,1342063),rt519,rt520] [rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt233,rt233,rt233,rt155,rt155,rt155,rt233,rt155,rt155,rt155,rt233,rt155,rt754,rt755,rt755,rt519,rt520],
quote90 11937 70570144689 7704201388 265452915 939542 265452915 939542 188956942 1377069 154589520 1711702 [rt3,rt3,rt3,rt3,rt3,(203841284,1256132),rt0,(124569660,2155126),rt11,rt1,(183856971,1419336),rt5,rt0,rt0,rt0,rt3,rt2,rt0,rt0,(83925270,3263788),(44208760,6313081),rt3,(195170606,1325573),rt756,rt757] [rt203,rt203,rt203,rt203,rt203,rt203,rt203,rt203,rt294,rt294,rt294,rt204,rt204,rt204,rt294,rt204,rt204,rt204,rt294,rt204,rt204,rt758,rt758,rt756,rt757],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt7,rt1,rt0,rt2,rt2,rt128,rt0,rt68,rt21,rt2,rt0,rt0,rt12,rt0,rt7,rt21,rt5,rt7,rt7,rt234,rt235,(318574214,752771),rt490,rt156,rt157] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt32,rt32,rt16,rt16,rt16,rt32,rt16,rt16,rt16,rt32,rt16,rt236,rt237,rt237,rt156,rt157],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt0,rt3,rt0,(296001161,832137),rt1,rt128,rt646,rt68,rt0,rt0,rt0,rt3,rt0,rt3,rt0,rt0,rt0,rt1,rt2,rt234,rt235,rt3,rt490,rt156,rt157] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt32,rt32,rt16,rt16,rt16,rt32,rt16,rt16,rt16,rt32,rt16,rt236,rt237,rt237,rt156,rt157],
quote90 11937 132966264395 4309522078 206590679 1240596 0 0 0 0 0 0 [rt0,rt1,rt2,rt3,rt1,(246239418,1016557),rt1,rt759,rt0,rt1,rt1,rt11,rt1,rt3,rt1,rt2,rt3,rt2,rt3,rt760,rt761,rt1,(197954358,1302503),rt521,rt522] [rt129,rt129,rt129,rt129,rt129,rt129,rt129,rt129,rt238,rt238,rt238,rt130,rt130,rt130,rt238,rt130,rt130,rt130,rt238,rt130,rt130,rt762,rt762,rt521,rt522],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt7,rt1,rt12,rt1,rt3,rt128,rt1,rt68,rt0,rt7,(180536285,1446856),rt169,rt2,rt1,rt0,rt0,rt0,rt5,rt1,rt234,rt235,rt0,rt2,rt156,rt157] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt169,rt12,rt7,rt16,rt16,rt16,rt7,rt16,rt16,rt16,rt12,rt16,rt236,rt237,rt237,rt156,rt157],
quote90 11937 132825033955 4103361352 200530441 1281153 0 0 0 0 0 0 [rt0,rt3,rt1,rt11,rt2,rt1,rt3,rt763,rt1,rt2,rt764,rt0,rt1,rt1,rt7,rt2,rt1,rt3,rt1,rt765,rt766,rt3,rt0,rt523,rt524] [rt131,rt131,rt131,rt131,rt131,rt131,rt131,rt131,rt239,rt239,rt239,rt132,rt132,rt132,rt239,rt132,rt132,rt132,rt239,rt132,rt132,rt767,rt767,rt523,rt524],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt1,rt0,rt1,rt0,rt1,rt2,rt0,rt68,rt7,rt2,rt21,rt5,rt1,rt2,rt1,rt21,rt7,rt1,rt2,rt234,rt235,rt0,rt490,rt156,rt145] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt32,rt32,rt16,rt16,rt16,rt32,rt16,rt16,rt16,rt32,rt16,rt236,rt237,rt237,rt156,rt145],
quote90 11937 133635900343 3998888042 202924386 1261313 0 0 0 0 0 0 [rt21,rt5,rt5,rt0,rt0,rt2,rt1,rt5,rt5,rt2,rt0,rt0,rt21,rt0,rt5,rt0,rt21,rt2,rt7,rt768,rt769,rt1,rt0,rt525,rt526] [rt133,rt133,rt133,rt133,rt133,rt133,rt133,rt133,rt261,rt261,rt261,rt158,rt158,rt158,rt261,rt158,rt158,rt158,rt261,rt158,rt770,rt771,rt771,rt525,rt526],
quote90 11937 145706555742 359562428 250671290 991514 0 0 0 0 0 0 [rt3,rt3,rt1,rt3,rt3,rt3,rt11,rt431,rt3,rt0,rt2,rt0,rt0,rt0,rt0,rt1,rt5,rt2,rt2,rt772,rt773,rt11,rt1,rt527,rt528] [rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt295,rt295,rt2,rt159,rt159,rt159,rt295,rt159,rt159,rt159,rt295,rt159,rt774,rt775,rt775,rt527,rt528],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt0,rt1,rt1,rt0,rt0,rt128,rt5,rt68,rt7,rt2,rt7,rt2,rt0,rt0,rt0,rt7,rt1,rt5,rt2,rt234,rt235,rt2,rt0,rt156,rt157] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt32,rt32,rt16,rt16,rt16,rt32,rt16,rt16,rt16,rt32,rt16,rt236,rt237,rt237,rt156,rt157],
quote90 11937 132414209251 4777497389 193040091 1343230 0 0 0 0 0 0 [rt0,rt3,rt1,rt3,rt3,(230088211,1107821),rt1,rt776,rt1,rt1,rt2,rt11,rt0,rt3,rt3,rt1,rt1,rt0,rt0,rt777,rt778,rt1,(197551723,1305839),rt529,rt530] [rt134,rt134,rt134,rt134,rt134,rt134,rt134,rt134,rt240,rt240,rt240,rt160,rt160,rt160,rt240,rt160,rt160,rt160,rt240,rt160,rt779,rt780,rt780,rt529,rt530],
quote90 11937 135225714690 1618176933 201793583 1270685 0 0 0 0 0 0 [rt1,rt3,rt3,rt1,rt1,rt300,rt1,rt168,rt1,rt2,rt432,rt1,rt1,rt2,rt0,rt3,rt2,rt1,rt1,rt327,rt328,rt3,rt531,rt262,rt263] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt47,rt34,rt34,rt34,rt47,rt34,rt34,rt34,rt47,rt34,rt329,rt330,rt330,rt262,rt263],
quote90 10181 135225714690 221058815 201793583 1270685 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt1,rt300,rt3,rt168,rt3,rt0,rt5,rt2,rt0,rt11,rt0,rt3,rt0,rt2,rt2,rt327,rt328,(325411709,728731),rt531,rt262,rt263] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt47,rt34,rt34,rt34,rt47,rt34,rt34,rt34,rt47,rt34,rt329,rt330,rt330,rt262,rt263],
quote90 11937 135225714690 2702708722 201793583 1270685 0 0 0 0 0 0 [rt2,rt3,rt2,rt1,rt1,rt1,rt3,rt168,rt11,rt0,rt432,rt5,rt0,rt2,rt0,rt3,rt0,rt2,rt0,rt327,rt328,rt1,rt531,rt262,rt263] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt5,rt34,rt34,rt34,rt47,rt34,rt34,rt34,rt47,rt34,rt329,rt330,rt330,rt262,rt263]]
private theorem success : checkAll pk2_29_13_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨27965107534838264,46436103245775592,41792099205579104,54020770230715024,36624771247241504,50345457385815768,48552453915879952,56030815368652800⟩,⟨27965107089881776,43037922886705536,37367461425985544,48976425035751032,33763989040151800,46241016731823016,42301479455655384,51314654960268304⟩,⟨23862448691479760,32974584474953880,34048983205183196,41377595244459792,30636749123958372,39320776367467104,37471969096454912,43831972427957152⟩,⟨15236368652285730,32031396085568984,33949780429877808,40619017207544464,27550843447811148,38421900967306696,37471966691675232,43173653888864080⟩,⟨12448381329687534,29895039727243676,32248558602142776,38872892041679808,25035840267638576,36310098863567952,36129075942020296,41641965360553240⟩,⟨12448380429147198,29895038826703340,28288522247111396,37077320678252248,23605446305967440,35581113970263500,33271574990752228,40178060423983616⟩,⟨9948106396988602,26648236643076332,28288519720428688,35441734587029876,22747207942606248,32836746635946448,32888260714558684,38627305967690816⟩,⟨9948105880542590,26648236126630320,25995967538552668,34342546827589672,21680615630692100,32321036953427928,31151906846363124,37606740642511168⟩,⟨4490217888099724,25471943434260108,23703413094836616,33033110112943644,17082276380050838,30887366540395756,28628315433029268,36030187160514336⟩,⟨4490217230984712,23107804687436888,23703412437721604,31981875988999668,17082275722935826,29331862766622160,28628314775914256,35196172787626364⟩,⟨4490217121588108,23107804578040284,23703412328325000,31981875879603064,17082275613539222,29331862657225556,28628314666517652,35196172678229760⟩,⟨3833262319591849,20802767322781464,23703409710531688,30956920631651516,17080484103805906,27815244500690124,28628312048724340,34383006687557800⟩,⟨3833261381161493,20802766384351108,20391717540278028,27550464418516004,16099207477655990,27295800808340612,26236120854348596,32990318132088512⟩,⟨8749649792,13528292130645762,9399246065335116,20313759264928620,11192828695110340,19169055339852800,18816146988907644,24457313277726540⟩,⟨8596927324,6097780344103459,6199753209948374,12297524957124508,7406263077000080,13571088433859672,13606007690021130,19770833046880720⟩]
private theorem credit : claim92 pk2_29_13_8_0 mn introIndices startCap (flat92 57226862654155488) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_13_8_0 lg 57226862654155488 ≤ 97463137511273636 := by decide +kernel
theorem cert : Cert pk2_29_13_8_0 vx1 97463137511273636 := approve _ lg mn tickets _ success 57226862654155488 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_13_8_0 97463137511273636 ≤ 101251305667881703 := by decide +kernel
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
![2308611988614,55280486156,22064886638,0],
![0,111027165429,0,0],
vx64,
vx14,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,638689162730,142104262336,0],
![10534640253419,0,0,2072763868],
vx65,
![30506618134902,622423406224,25248703925,0],
vx15] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706974110945,147432713387,25872311833,531601442]
  | some i => match i.val with
    | 1 => vx22
    | 3 => vx23
    | 4 => vx44
    | 5 => vx24
    | 7 => vx24
    | 9 => ![2199389243605,143881910130,23880120734,662205662]
    | 10 => vx24
    | 12 => vx66
    | 13 => vx24
    | 15 => ![2342662260484,146203717331,25263680203,620333964]
    | 16 => ![3153358527655,156048018417,30138694852,452860732]
    | 17 => vx24
    | 18 => ![2221590989484,143865484734,21437043928,654851622]
    | 23 => ![2706974110945,147432713387,25872311833,531601442]
    | 24 => vx67
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt2,rt2,rt0,rt416,rt332,rt417,rt333,rt1,rt0,rt491,rt2,rt0,rt1,rt0,rt0,rt1,rt0,rt2,rt492,rt493,rt3,rt366,rt170,rt220] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt103,rt103,rt103,rt50,rt50,rt50,rt103,rt50,rt50,rt50,rt103,rt50,rt50,rt171,rt171,rt170,rt220],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt2,rt3,rt0,rt1,rt0,rt334,rt2,rt335,rt0,rt0,(199921745,1286198),rt1,rt2,rt2,rt0,rt1,rt1,rt0,rt1,rt494,rt495,rt3,rt535,rt336,rt337] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt104,rt104,rt104,rt60,rt60,rt60,rt104,rt60,rt60,rt60,rt104,rt60,rt496,rt440,rt536,rt336,rt337],
quote90 11937 54320046280 8055033943 217718796 1177716 217718796 1177716 172826437 1510752 96087418 2831415 [rt1,rt1,rt0,rt3,rt798,rt1,rt0,rt497,rt0,rt0,rt1,rt0,rt0,rt0,rt0,rt1,rt2,rt2,rt2,rt498,rt499,rt3,(171717118,1519945),rt537,rt538] [rt51,rt51,rt51,rt51,rt51,rt51,rt51,rt51,rt118,rt118,rt118,rt52,rt52,rt52,rt118,rt52,rt52,rt52,rt118,rt52,rt52,rt647,(121771009,2208894),rt537,rt538],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt7,rt0,rt0,rt2,rt0,rt0,rt2,rt33,rt12,rt0,rt0,rt1,rt0,rt0,rt5,rt5,rt169,rt7,rt5,rt105,rt106,rt2,rt161,rt170,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt0,rt0,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt0,rt9,rt107,rt148,rt149,rt170,rt46],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt0,rt1,rt2,rt1,rt0,rt53,rt367,rt33,rt0,rt2,rt0,rt3,rt1,rt3,rt1,rt0,rt0,rt2,rt1,rt105,rt106,rt3,rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt44,rt9,rt9,rt9,rt44,rt9,rt9,rt9,rt44,rt9,rt107,rt148,rt149,rt48,rt46],
quote90 11937 143881116827 3911491316 202373834 1265876 0 0 0 0 0 0 [rt0,rt3,rt2,rt3,rt3,(241213279,1044957),rt3,(147408101,1793762),rt1,rt1,rt2,rt3,rt0,rt0,rt3,rt1,rt3,rt0,rt3,(109849010,2462677),(85938712,3181619),rt3,(170111744,1534332),(135599593,1970011),(139318313,1913976)] [rt441,rt441,rt441,rt441,rt441,rt441,rt441,rt441,rt799,rt0,rt799,rt442,rt442,rt442,rt799,rt442,rt442,rt442,rt799,rt442,rt442,(120632578,2230765),(120632578,2230765),(135599593,1970011),(139318313,1913976)],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt5,rt2,rt7,rt2,rt5,rt53,rt0,rt33,rt1,rt5,rt2,rt7,rt2,rt0,rt0,rt0,rt2,rt0,rt5,rt105,rt106,rt2,rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt2,rt2,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt44,rt9,rt107,rt148,rt149,rt48,rt46],
quote90 11937 143887924706 3682929238 179071017 1458999 0 0 0 0 0 0 [rt2,rt1,rt3,rt3,rt1,rt1,rt1,rt500,rt2,rt0,rt1,rt1,rt1,rt3,rt0,rt5,rt5,rt3,rt1,rt501,rt502,rt3,(170007727,1535521),rt539,rt540] [rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt119,rt119,rt119,rt55,rt55,rt55,rt119,rt55,rt55,rt55,rt119,rt55,rt55,rt648,(120558816,2232182),rt539,rt540],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt0,rt0,rt0,rt2,rt2,rt2,rt5,rt33,rt21,rt2,rt2,rt5,rt1,rt5,rt2,rt2,rt7,rt0,rt1,rt105,rt106,rt2,rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt2,rt2,rt9,rt9,rt9,rt12,rt9,rt9,rt9,rt7,rt9,rt107,rt148,rt149,rt48,rt46],
quote90 11937 146202811352 3514604400 202924386 1261313 0 0 0 0 0 0 [rt7,rt2,rt12,rt0,rt0,rt1,rt0,rt418,rt2,rt5,rt1,rt1,rt5,rt2,rt7,rt2,rt5,rt5,rt12,rt649,rt650,rt3,rt651,rt338,rt339] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt2,rt0,rt2,rt84,rt84,rt84,rt5,rt84,rt84,rt84,rt0,rt84,rt84,rt541,rt542,rt338,rt339],
quote90 450 156047200201 411578 202924386 1261313 0 0 0 0 0 0 [rt11,rt3,rt3,rt1,rt1,rt3,rt11,rt270,rt0,rt0,(272909361,913326),rt1,rt5,rt0,rt0,rt3,rt0,rt0,rt1,rt503,rt504,rt3,rt543,rt340,rt341] [rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt222,rt0,rt222,rt61,rt61,rt61,rt222,rt61,rt61,rt61,rt222,rt61,rt505,rt443,rt544,rt340,rt341],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt1,rt0,rt0,rt2,rt0,rt53,rt0,rt33,rt12,rt1,rt7,rt1,rt0,rt0,rt2,rt5,rt5,rt2,rt1,rt105,rt106,rt0,rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt44,rt44,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt2,rt9,rt107,rt148,rt149,rt48,rt46],
quote90 11937 143864684210 4397343531 181669787 1437462 0 0 0 0 0 0 [rt0,rt1,rt1,rt1,(293658083,840375),rt800,rt3,rt506,rt3,rt1,rt0,rt1,rt1,rt3,rt1,rt3,rt2,rt0,rt0,rt507,rt508,rt1,(170362815,1531463),rt545,rt546] [rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt120,rt120,rt120,rt57,rt57,rt57,rt120,rt57,rt57,rt57,rt120,rt57,rt57,(119071507,2260757),(120810622,2227345),rt545,rt546],
quote90 11937 147431854901 945412196 219256805 1169025 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt1,rt1,rt801,rt121,rt1,rt2,rt3,rt5,rt0,rt2,rt0,rt1,rt1,rt0,rt5,rt312,rt313,rt3,rt342,rt206,rt207] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt1,rt69,rt0,rt26,rt26,rt26,rt69,rt26,rt26,rt26,rt1,rt26,rt314,rt315,rt343,rt206,rt207],
quote90 0 147374452577 0 218794581 1171637 0 0 0 0 0 0 [rt3,rt3,rt3,rt11,rt3,rt1,rt3,rt271,rt11,rt0,rt1,rt5,rt0,rt0,rt1,rt1,rt0,rt0,rt2,rt509,rt510,rt1,rt547,rt344,rt345] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt1,rt1,rt218,rt62,rt62,rt62,rt1,rt62,rt62,rt62,rt218,rt62,rt511,rt548,rt549,rt344,rt345],
quote90 11937 147431854901 2908087761 219256805 1169025 0 0 0 0 0 0 [rt1,rt1,rt3,rt3,rt3,rt3,rt3,rt121,rt0,rt0,rt1,rt2,rt5,rt0,rt0,rt0,rt0,rt0,rt0,rt312,rt313,rt1,rt342,rt206,rt207] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt69,rt69,rt69,rt26,rt26,rt26,rt1,rt26,rt26,rt26,rt1,rt26,rt314,rt315,rt343,rt206,rt207]]
private theorem success : checkAll pk2_29_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨35638588365506488,54109584076443816,49465580036247328,61694251061383240,44298252077909720,58018938216483984,56225934746548168,63704296199321024⟩,⟨35638587415277560,50711403212101312,45040941751381328,56649905361146816,41437469365547584,53914497057218792,49974959781051160,58988135285664080⟩,⟨27689089244128848,38637229987730824,41722461093517816,49051073132794400,36986739847732080,46098600041413960,45145446984789520,51505450316291760⟩,⟨19831968174272912,37503996069012048,41507442461205936,48292492185225096,33354201671329292,45155437267336032,45145441669355864,50847128866544712⟩,⟨16780131489344246,35256080803255800,39536939147791928,46322750606638944,30556103417220476,42797335241431896,43610590215429120,49206231102784024⟩,⟨16780131354333942,35028338983288148,34985577481092092,44109416510952016,28990651926769688,41940374374810664,40316270534449248,47490925058622464⟩,⟨14057287520180914,31632366474299248,34985571862693284,42411476723319192,28051375495106592,38922898494930136,39906211604253736,45867706718972208⟩,⟨14057287364810250,31632366318928584,32369536164508576,41064087786821032,26885201341825452,38315354004506896,37919788537678752,44671645723198352⟩,⟨8178844822002411,29734799721561956,29753494227612604,39497117991578576,21837526452289440,36627248383881280,35103324188480484,42854076602266224⟩,⟨8178843987684503,27305958898561284,29753493393294696,38399244057095488,21837525617971532,34960800007975564,35103323354162576,41980751552310496⟩,⟨8178843853229159,27305958764105940,29753493258839352,38399243922640144,21837525483516188,34960799873520220,35103323219707232,41980751417855152⟩,⟨7171163631557794,24937834083031896,29753487566731004,37328811957870736,21804083229755888,33336007828363752,35103317527598884,41129254615499920⟩,⟨7171163147715102,24937833599189204,25989766427026112,31728837381945412,20720162775676300,32713920400422408,32375888248405348,39492103284005176⟩,⟨7171162686611554,12368382208448448,18462324654198160,24693006005021420,15300562463388274,23747578438519724,24013088420605372,29718314934010996⟩,⟨6954347392,6644778770101285,8086495307082655,14731267122836546,9639758319901460,16357386564332470,17726246672636722,24443874917067736⟩]
private theorem credit : claim92 pk2_29_16_0_0 mn introIndices startCap (flat92 64900340308480080) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_16_0_0 lg 64900340308480080 ≤ 110282640130529783 := by decide +kernel
theorem cert : Cert pk2_29_16_0_0 vx1 110282640130529783 := approve _ lg mn tickets _ success 64900340308480080 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_16_0_0 110282640130529783 ≤ 114219795474287794 := by decide +kernel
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
![2308611988614,51278180211,22064886638,0],
vx0,
![0,115029471374,740841816,0],
vx14,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,142104232630,0],
![7178721024173,548030560203,0,2275181373],
![0,49244149010,22368604378,0],
![32017891965978,504538218511,0,0],
vx68] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706974110945,147432679010,25872311409,531601037]
  | some i => match i.val with
    | 1 => ![339162344146,51041092743,8669967009,546762889]
    | 3 => vx23
    | 4 => vx44
    | 5 => vx25
    | 7 => vx25
    | 9 => ![2204950017484,147432668380,23261295638,660363762]
    | 10 => vx25
    | 12 => ![2190191192743,161245789516,21130388438,665252368]
    | 13 => vx25
    | 15 => ![2342676008484,169111870564,24429856309,620330122]
    | 16 => ![3153358533277,182721834148,30138694852,452860732]
    | 17 => vx25
    | 18 => ![2221590989484,149562268108,21437043284,654851622]
    | 23 => ![2706974110945,172550700760,25872311833,531600714]
    | 24 => ![2701267335955,168299923744,25817769034,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt0,rt2,(180149816,1450059),rt416,rt332,rt417,rt333,rt2,rt2,rt491,rt0,rt1,rt1,rt2,rt2,rt0,rt5,rt1,rt492,rt493,(196480095,1314721),(121356921,2216849),rt208,rt162] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt103,rt103,rt103,rt50,rt50,rt50,rt103,rt50,rt50,rt50,rt103,rt50,rt50,rt171,rt171,rt208,rt162],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt5,(257727323,966705),rt5,rt1,rt5,rt334,rt802,rt335,rt5,rt0,rt0,rt0,rt2,rt0,rt0,rt3,rt0,rt1,rt2,rt494,rt495,(204313533,1253464),(126195284,2123894),rt316,rt317] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt104,rt104,rt104,rt60,rt60,rt60,rt104,rt60,rt60,rt60,rt104,rt60,rt496,rt440,(117475119,2291427),rt316,rt317],
quote90 11937 54320046280 8055033943 217718796 1177716 217718796 1177716 172826437 1510752 96087418 2831415 [rt1,rt1,rt3,rt3,rt1,rt652,rt1,rt497,rt1,rt0,rt653,rt0,rt2,rt0,rt0,rt2,rt0,rt0,rt1,rt498,rt499,(216571133,1184201),(133766251,1997636),rt803,rt804] [rt51,rt51,rt51,rt51,rt51,rt51,rt51,rt51,rt118,rt118,rt118,rt52,rt52,rt52,rt118,rt52,rt52,rt52,rt118,rt52,rt52,rt647,(124522929,2156023),rt803,rt804],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt12,rt1,rt0,rt0,rt5,rt5,rt1,rt33,rt7,rt0,rt0,rt0,rt2,rt2,rt2,rt7,rt12,rt7,rt7,rt105,rt106,rt0,rt384,rt98,rt85] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt2,rt0,rt9,rt9,rt9,rt44,rt9,rt9,rt9,rt44,rt9,rt107,rt385,rt386,rt98,rt85],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt0,rt3,rt5,rt3,rt3,rt53,rt367,rt33,rt5,rt0,rt5,rt1,rt2,rt3,rt2,rt1,rt0,rt0,rt0,rt105,rt106,(211127432,1214961),rt384,rt98,rt85] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt44,rt9,rt9,rt9,rt44,rt9,rt9,rt9,rt44,rt9,rt107,rt385,rt386,rt98,rt85],
quote90 11937 147431854901 3782006929 197129553 1309338 0 0 0 0 0 0 [rt1,rt3,rt2,rt3,rt3,(234962520,1080278),rt3,(143588193,1849636),rt2,rt3,rt2,rt1,rt1,rt1,rt1,rt2,rt3,rt1,rt3,(108392951,2497416),(86044719,3177293),rt1,(132223761,2020879),(130124660,2052509),(136144324,1961803)] [rt444,rt444,rt444,rt444,rt444,rt444,rt444,rt444,rt805,rt805,rt805,rt445,rt445,rt445,rt805,rt445,rt445,rt445,rt0,rt445,rt445,rt7,(123087026,2183610),(130124660,2052509),(136144324,1961803)],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt2,rt1,rt169,rt0,rt0,rt53,rt1,rt33,rt0,rt2,rt1,rt2,rt0,rt2,rt0,rt2,rt1,rt2,rt0,rt105,rt106,rt0,rt384,rt98,rt85] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt0,rt2,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt44,rt9,rt107,rt385,rt386,rt98,rt85],
quote90 11937 161244977494 3023294920 179071017 1458999 0 0 0 0 0 0 [rt1,rt11,rt3,rt3,rt1,rt806,rt3,rt500,rt0,rt2,rt807,rt1,rt3,rt2,rt2,rt2,rt2,rt0,rt0,rt501,rt502,(213803584,1199839),(132056861,2023394),rt808,rt809] [rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt119,rt119,rt119,rt55,rt55,rt55,rt119,rt55,rt55,rt55,rt119,rt55,rt55,rt648,(122931658,2186595),rt808,rt809],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt2,rt1,rt0,rt0,rt2,rt2,rt2,rt33,rt7,rt2,rt7,rt21,rt0,rt0,rt2,rt21,rt2,rt2,rt0,rt105,rt106,rt0,rt384,rt98,rt85] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt21,rt5,rt9,rt9,rt9,rt7,rt9,rt9,rt9,rt12,rt9,rt107,rt385,rt386,rt98,rt85],
quote90 11937 169111005315 2631804832 207032610 1238099 0 0 0 0 0 0 [rt12,rt5,rt7,rt1,rt1,rt2,rt0,(150801530,1754986),rt0,rt1,rt5,rt1,rt2,rt2,rt2,rt0,rt7,rt7,rt2,(111142506,2431817),(88670271,3080621),rt1,(133781254,1997410),rt810,rt811] [rt274,rt274,rt274,rt274,rt274,rt274,rt274,rt274,rt0,rt0,(196705057,1312856),rt275,rt275,rt275,rt0,rt275,rt275,rt275,(196705057,1312856),rt275,rt275,(120983847,2224017),(124536895,2155755),rt810,rt811],
quote90 0 182721042898 0 250671290 991514 0 0 0 0 0 0 [rt3,rt3,rt2,rt3,rt3,rt3,rt1,rt270,rt0,rt2,rt3,rt1,rt2,rt1,rt2,rt3,rt1,rt0,rt0,rt503,rt504,rt1,(142948969,1859268),rt446,rt447] [rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt1,rt222,rt222,rt61,rt61,rt61,rt1,rt61,rt61,rt61,rt222,rt61,rt505,rt443,(133071116,2008111),rt446,rt447],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt5,rt0,rt1,rt1,rt2,rt53,rt1,rt33,rt7,rt0,rt7,rt0,rt1,rt5,rt2,rt2,rt0,rt5,rt0,rt105,rt106,rt2,rt384,rt98,rt85] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt5,rt0,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt0,rt9,rt107,rt385,rt386,rt98,rt85],
quote90 11937 149561393587 4208213730 181669787 1437462 0 0 0 0 0 0 [rt1,rt3,rt5,rt3,rt1,rt800,rt3,rt506,rt3,rt1,rt0,rt0,rt0,rt3,rt1,rt3,rt2,rt0,rt0,rt507,rt508,(214378480,1196590),(132411949,2018043),rt812,rt813] [rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt120,rt120,rt120,rt57,rt57,rt57,rt120,rt57,rt57,rt57,rt0,rt57,rt57,(115744077,2324684),(123262209,2180245),rt812,rt813],
quote90 0 172549860184 0 219256805 1169025 0 0 0 0 0 0 [rt3,rt1,rt11,rt0,rt1,rt3,rt3,rt121,rt2,rt2,rt1,rt1,rt0,rt2,rt0,rt1,rt2,rt0,rt0,rt312,rt313,rt814,rt815,rt276,rt277] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt69,rt69,rt69,rt26,rt26,rt26,rt69,rt26,rt26,rt26,rt1,rt26,rt314,rt315,rt816,rt276,rt277],
quote90 0 168299119955 0 218794581 1171637 0 0 0 0 0 0 [rt3,rt3,rt11,rt3,rt11,rt1,rt817,rt271,rt11,rt1,rt1,rt0,rt2,rt0,rt1,rt1,rt1,rt2,rt0,rt509,rt510,(223160867,1146965),(137836434,1936305),rt448,rt449] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt218,rt218,rt1,rt62,rt62,rt62,rt218,rt62,rt62,rt62,rt218,rt62,rt511,(120766242,2228197),(128311860,2083230),rt448,rt449],
quote90 11937 147431854901 2908087761 202924386 1261313 0 0 0 0 0 0 [rt3,rt1,rt3,rt1,rt11,rt3,rt3,rt121,rt1,rt1,rt3,rt1,rt0,rt3,rt1,rt0,rt0,rt0,rt2,rt312,rt313,rt814,rt815,rt276,rt277] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt69,rt0,rt69,rt26,rt26,rt26,rt1,rt26,rt26,rt26,rt1,rt26,rt314,rt7,rt816,rt276,rt277]]
private theorem success : checkAll pk2_29_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨35638696333387352,54109692044324680,49465688004128192,61694359029264104,44298360045790584,58019046184364848,56226042714429032,63704404167201888⟩,⟨35638695383158424,50711511179982176,45041049719262192,56650013329027680,41437577333428448,53914605025099656,49975067748932024,58988243253544944⟩,⟨27689197212009708,38637337955611656,41722569061398648,49051181100675232,36986847815612904,46098708009294792,45145554952670352,51505558284172592⟩,⟨19832057334906968,37504085229646104,41507531621839992,48292581345859152,33354290831963348,45155526427970088,45145530829989920,50847218027178768⟩,⟨16780200652273086,35256149966184640,39537008310720768,46322819769567784,30556172580149316,42797404404360744,43610659378357968,49206300265712864⟩,⟨16780199888319366,35028407517273632,34985646015077516,44109485044937432,28990720460755112,41940442908796104,40316339068434672,47490993592607888⟩,⟨14057336321506586,31632415275624932,34985620664018956,42411525524644856,28051424296432264,38922947296255816,39906260405579408,45867755520297880⟩,⟨14057336160144978,31632415114263324,32369584959843300,41064136582155760,26885250137160180,38315402799841632,37919837333013424,44671694518533080⟩,⟨8178871215005705,29734826114565260,29753520620615892,39497144384581872,21837552845292732,36627274776884584,35103350581483728,42854102995269512⟩,⟨8178869620022417,27305984530899208,29753519025632604,38399269689433400,21837551250309444,34960825640313488,35103348986500440,41980777184648392⟩,⟨8178869481620385,27305984392497176,29753518887230572,38399269551031368,21837551111907412,34960825501911456,35103348848098408,41980777046246360⟩,⟨7171169017663227,24937839469137352,29753492952836444,37328817343976192,21804088615861320,33336013214469208,35103322913704280,41129260001605344⟩,⟨7171160446109539,24937830897583664,25989763725420552,31728834680339860,20720160074070736,32713917698816864,32375885546799756,39492100582399624⟩,⟨7171159985005991,12368379506842966,18462321952592600,24693003303415860,15300559761782710,23747575736914172,24013085718999776,29718312232405440⟩,⟨4074279164,6644775890033057,8086492427014427,14731264242768318,9639755439833232,16357383684264242,17726243792568494,24443872036999508⟩]
private theorem credit : claim92 pk2_29_16_16_0 mn introIndices startCap (flat92 64900448425497768) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_16_16_0 lg 64900448425497768 ≤ 109701401094413505 := by decide +kernel
theorem cert : Cert pk2_29_16_16_0 vx1 109701401094413505 := approve _ lg mn tickets _ success 64900448425497768 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_16_16_0 109701401094413505 ≤ 113638556438171516 := by decide +kernel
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
![2308611988614,166307651584,22064886638,0],
vx0,
vx64,
vx14,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,638689162730,142104262336,0],
![10534640253419,0,0,2072763868],
vx65,
![30506618134902,622423406224,25248703925,0],
vx15] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706974110945,147432713388,25872311833,531601442]
  | some i => match i.val with
    | 1 => vx22
    | 3 => vx23
    | 4 => vx44
    | 5 => vx26
    | 7 => vx26
    | 9 => ![2214112568484,143871023208,22241633903,657328808]
    | 10 => vx26
    | 12 => vx66
    | 13 => vx26
    | 15 => ![2342662260484,146203717332,25263680203,620333964]
    | 16 => ![3153358527655,156048018418,30138694812,452860732]
    | 17 => vx26
    | 18 => ![2221590989484,143865484734,21437043928,654851622]
    | 23 => ![2706974110945,147432713388,25872311833,531601442]
    | 24 => vx67
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(237797777,1064257),rt2,rt0,(180149816,1450059),rt416,rt332,rt417,rt333,rt2,rt2,rt491,rt0,rt3,rt0,rt2,rt0,rt0,rt1,rt1,rt492,rt493,rt3,rt366,rt170,rt220] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt103,rt103,rt103,rt50,rt50,rt50,rt103,rt50,rt50,rt50,rt103,rt50,rt50,rt171,rt171,rt170,rt220],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt1,rt1,rt2,rt1,rt2,rt334,rt0,rt335,rt1,rt0,rt0,rt2,rt1,rt0,rt2,rt3,rt0,rt0,rt2,rt494,rt495,rt3,rt535,rt336,rt337] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt104,rt104,rt104,rt60,rt60,rt60,rt104,rt60,rt60,rt60,rt104,rt60,rt496,rt440,rt536,rt336,rt337],
quote90 11937 54320046280 8055033943 217718796 1177716 217718796 1177716 172826437 1510752 96087418 2831415 [rt1,rt11,rt1,rt3,rt798,rt652,rt3,rt497,rt0,rt0,rt653,rt1,rt1,rt0,rt0,rt0,rt5,rt2,rt0,rt498,rt499,rt1,(171717118,1519945),rt537,rt538] [rt51,rt51,rt51,rt51,rt51,rt51,rt51,rt51,rt118,rt118,rt118,rt52,rt52,rt52,rt118,rt52,rt52,rt52,rt118,rt52,rt52,rt647,(121771009,2208894),rt537,rt538],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt5,rt2,rt0,rt0,rt0,rt0,rt0,rt33,rt2,rt1,rt0,rt0,rt5,rt0,rt5,rt12,rt7,rt2,rt12,rt105,rt106,rt1,rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt44,rt2,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt44,rt9,rt107,rt148,rt149,rt48,rt46],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt0,rt3,rt1,rt1,rt3,rt0,rt367,rt33,rt0,rt1,rt2,rt3,rt0,rt3,rt2,rt0,rt0,rt0,rt2,rt105,rt106,rt0,rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt44,rt9,rt9,rt9,rt44,rt9,rt9,rt9,rt44,rt9,rt107,rt148,rt149,rt48,rt46],
quote90 11937 143870219373 3911888712 188488352 1380953 0 0 0 0 0 0 [rt5,rt3,rt2,rt3,rt3,(224662906,1138477),(278020377,895356),rt818,rt5,rt1,rt2,rt3,rt1,rt3,rt1,rt1,rt1,rt1,rt3,rt819,rt820,rt3,(170278244,1532430),rt821,rt822] [rt135,rt135,rt135,rt135,rt135,rt135,rt135,rt135,rt242,rt242,rt242,rt136,rt136,rt136,rt242,rt136,rt136,rt136,rt242,rt136,rt136,(119585622,2250879),(120750650,2228497),rt821,rt822],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt5,rt0,rt7,rt1,rt3,rt53,rt1,rt33,rt0,rt7,rt0,rt5,rt0,rt1,rt0,rt5,rt2,rt0,rt5,rt105,rt106,rt1,rt2,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt44,rt2,rt9,rt9,rt9,rt44,rt9,rt9,rt9,rt44,rt9,rt107,rt148,rt149,rt48,rt46],
quote90 11937 143887924706 3682929238 179071017 1458999 0 0 0 0 0 0 [rt0,rt3,rt1,rt1,rt2,rt806,rt1,rt500,rt3,rt1,rt1,rt0,rt3,rt0,rt2,rt0,rt1,rt1,rt2,rt501,rt502,rt3,(170007727,1535521),rt539,rt540] [rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt119,rt119,rt119,rt55,rt55,rt55,rt119,rt55,rt55,rt55,rt119,rt55,rt55,rt648,(120558816,2232182),rt539,rt540],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt0,rt1,rt1,rt2,rt0,rt2,rt0,rt33,rt12,rt1,rt2,rt7,rt0,rt7,rt1,rt7,rt7,rt1,rt1,rt105,rt106,rt2,rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt7,rt5,rt7,rt9,rt9,rt9,rt12,rt9,rt9,rt9,rt7,rt9,rt107,rt148,rt149,rt48,rt46],
quote90 11937 146202811352 3514604400 214098910 1198170 0 0 0 0 0 0 [rt21,rt0,rt2,rt5,rt2,rt2,rt0,rt418,rt1,rt2,rt0,rt1,rt7,rt2,rt12,rt2,rt7,rt12,rt5,rt649,rt650,rt3,rt651,rt338,rt339] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt0,rt550,rt5,rt84,rt84,rt84,rt0,rt84,rt84,rt84,rt550,rt84,rt84,rt541,rt542,rt338,rt339],
quote90 450 156047200201 411578 202924386 1261313 0 0 0 0 0 0 [rt3,rt3,rt2,rt3,rt0,rt1,rt3,rt270,rt0,rt1,rt3,rt2,rt0,rt0,rt0,rt1,rt1,rt5,rt2,rt503,rt504,rt3,rt543,rt340,rt341] [rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt1,rt1,rt1,rt61,rt61,rt61,rt1,rt61,rt61,rt61,rt222,rt61,rt505,rt443,rt544,rt340,rt341],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt3,rt0,rt0,rt0,rt2,rt53,rt2,rt33,rt7,rt2,rt7,rt2,rt1,rt2,rt1,rt0,rt0,rt2,rt0,rt105,rt106,rt0,rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt44,rt44,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt0,rt9,rt107,rt148,rt149,rt48,rt46],
quote90 11937 143864684210 4397343531 181669787 1437462 0 0 0 0 0 0 [rt1,rt1,rt0,rt1,rt1,rt800,(267962995,930717),rt506,rt1,rt1,rt1,rt1,rt0,rt11,rt3,rt3,rt0,rt0,rt2,rt507,rt508,(275821946,903086),(170362815,1531463),rt545,rt546] [rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt120,rt120,rt120,rt57,rt57,rt57,rt120,rt57,rt57,rt57,rt120,rt57,rt57,(119071507,2260757),(120810622,2227345),rt545,rt546],
quote90 11937 147431854901 945412196 219256805 1169025 0 0 0 0 0 0 [rt1,rt0,rt3,rt3,rt11,rt3,rt3,rt121,rt1,rt2,rt3,rt1,rt2,rt2,rt5,rt3,rt0,rt1,rt0,rt312,rt313,rt3,rt342,rt206,rt207] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt69,rt69,rt69,rt26,rt26,rt26,rt69,rt26,rt26,rt26,rt69,rt26,rt314,rt315,rt343,rt206,rt207],
quote90 0 147374452577 0 218794581 1171637 0 0 0 0 0 0 [rt1,rt3,rt1,rt3,rt3,rt3,rt3,rt271,rt3,rt0,rt0,rt0,rt1,rt0,rt2,rt11,rt0,rt5,rt2,rt509,rt510,rt1,rt547,rt344,rt345] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt1,rt218,rt218,rt62,rt62,rt62,rt218,rt62,rt62,rt62,rt218,rt62,rt511,rt548,rt549,rt344,rt345],
quote90 11937 147431854901 2124575134 202924386 1261313 0 0 0 0 0 0 [rt0,rt3,rt0,rt3,rt1,rt3,rt1,rt121,rt5,rt5,rt3,rt2,rt0,rt2,rt2,rt0,rt2,rt1,rt1,rt312,rt313,rt0,rt342,rt206,rt207] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt69,rt69,rt1,rt26,rt26,rt26,rt69,rt26,rt26,rt26,rt69,rt26,rt314,rt315,rt343,rt206,rt207]]
private theorem success : checkAll pk2_29_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33828162472824732,52299158183762048,47655154143565568,59883825168701496,42487826185227968,56208512323802216,54415508853866416,61893870306639264⟩,⟨33828161522595804,48900977319419560,43230515858699568,54839479468465056,39627043472865824,52104071164537024,48164533888369408,57177709392982336⟩,⟨25878663351447100,36826804095048992,39912035200835992,47240647240112584,35176313955050236,44288174148732136,43335021092107688,49695024423609936⟩,⟨18021542281515724,35693570176254864,39697016568448752,46482066292467920,31543775778572108,43345011374578856,43335015776598672,49036702973787528⟩,⟨14969705596506938,33445654910418496,37726513254954624,44512324713801640,28745677524383168,40986909348594608,41800164322591824,47395805209946720⟩,⟨14969705017600218,33217912646554452,33175151144358356,42298990174218296,27180225590035964,40129948038076968,38505844197715520,45680498721888744⟩,⟨12246861183368126,29821940137486476,33175145525880484,40601050386506392,26240949158293804,37112472158117360,38095785267440944,44057280382159424⟩,⟨12246861027997462,29821939982115812,30559109827695780,39253661450008240,25074775005012664,36504927667694128,36109362200865960,42861219386385552⟩,⟨6368418485099838,27924373384659408,27943067890710036,37686691654676016,20027100115386864,34816822046978736,33292897851577908,41043650265363664⟩,⟨6368417650781930,25495532561658732,27943067056392128,36588817720192928,20027099281068956,33150373671073012,33292897017260000,40170325215407920⟩,⟨6368417520488898,25495532431365700,27943066926099096,36588817589899896,20027099150775924,33150373540779980,33292896886966968,40170325085114888⟩,⟨5360737298736425,23127407750210544,27943061233909636,35518385625049384,19993656896934520,31525581495542400,33292891194777508,39318828282678544⟩,⟨5360736814893733,23127407266367852,24179340094204740,29918411049124088,18909736442854932,30903494067601052,30565461915583976,37681676951183808⟩,⟨5360736353790185,10557955875627212,16651898321376790,22882579672200056,13490136130566904,21937152105698364,22202662087784004,27907888601189640⟩,⟨6170748052,6454524546873482,7262051220847682,13716569596973112,8844028729344200,15371403534146750,16106073779443830,22633448584246376⟩]
private theorem credit : claim92 pk2_29_17_0_0 mn introIndices startCap (flat92 63089914415798320) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_17_0_0 lg 63089914415798320 ≤ 108472214237836062 := by decide +kernel
theorem cert : Cert pk2_29_17_0_0 vx1 108472214237836062 := approve _ lg mn tickets _ success 63089914415798320 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_17_0_0 108472214237836062 ≤ 112260382394444129 := by decide +kernel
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
![2308611988614,45137719516,22805728453,0],
![0,121169932069,0,0],
vx0,
vx14,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,548030560203,142104232630,0],
![7178721024173,0,0,2275181373],
![0,49244149010,13207736454,0],
![32017891965978,504538218511,9160867925,0],
vx68] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706974110945,147432679010,25872311410,531601037]
  | some i => match i.val with
    | 1 => ![339162344146,51041092743,8669967010,546762889]
    | 3 => vx23
    | 4 => ![1436494784801,54320831969,19386698829,319950399]
    | 5 => vx27
    | 7 => vx27
    | 9 => ![2199178803484,149676043588,23903555860,662275496]
    | 10 => vx27
    | 12 => ![2190191192743,161245789516,21130388439,665252368]
    | 13 => vx27
    | 15 => ![2342676008484,169111870564,24429856310,620330122]
    | 16 => ![3153358533277,182721834148,30138695560,452860732]
    | 17 => vx27
    | 18 => ![2221590989484,149562268108,21437043285,654851622]
    | 23 => ![2706974110945,172550700760,25872311834,531600714]
    | 24 => ![2701267335955,147432668380,25817769035,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,(191772389,1353736),rt1,rt5,rt416,rt332,rt417,rt333,rt0,rt0,rt491,rt0,rt0,rt2,rt1,rt0,rt2,rt0,rt0,rt492,rt493,(196480095,1314721),(121356921,2216849),rt208,rt162] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt103,rt103,rt103,rt50,rt50,rt50,rt103,rt50,rt50,rt50,rt103,rt50,rt50,rt171,rt171,rt208,rt162],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt1,rt3,rt2,rt654,rt2,rt334,rt802,rt335,rt0,rt2,rt0,rt0,rt0,rt1,rt1,rt3,rt0,rt0,rt5,rt494,rt495,(204313533,1253464),(126195284,2123894),rt316,rt317] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt104,rt104,rt104,rt60,rt60,rt60,rt104,rt60,rt60,rt60,rt104,rt60,rt496,rt440,(117475119,2291427),rt316,rt317],
quote90 11937 54320046280 8055033943 217718796 1177716 217718796 1177716 172826437 1510752 96087418 2831415 [rt11,rt1,rt11,rt1,rt3,rt1,rt1,rt497,rt2,rt5,rt653,rt2,rt2,rt2,rt0,rt0,rt2,rt1,rt1,rt498,rt499,rt1,(133766251,1997636),rt803,rt804] [rt51,rt51,rt51,rt51,rt51,rt51,rt51,rt51,rt118,rt118,rt118,rt52,rt52,rt52,rt118,rt52,rt52,rt52,rt118,rt52,rt52,rt647,(124522929,2156023),rt803,rt804],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt2,rt1,rt2,rt0,rt0,rt2,rt0,rt33,rt2,rt0,rt0,rt0,rt12,rt0,rt5,rt21,rt2,rt5,rt7,rt105,rt106,rt0,rt384,rt98,rt85] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt44,rt2,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt2,rt9,rt107,rt385,rt386,rt98,rt85],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt2,rt3,rt1,(296001220,832137),(267617546,931932),rt53,rt1,rt33,rt2,rt0,rt1,rt3,rt0,rt3,rt0,rt0,rt0,rt2,rt5,rt105,rt106,(211127432,1214961),rt384,rt98,rt85] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt44,rt44,rt9,rt9,rt9,rt44,rt9,rt9,rt9,rt44,rt9,rt107,rt385,rt386,rt98,rt85],
quote90 11937 149675242145 3700197565 202572435 1264230 0 0 0 0 0 0 [rt0,rt3,rt0,rt3,rt3,rt1,(298794400,822316),(147552761,1792109),rt0,rt3,rt1,rt1,rt0,rt3,rt3,rt1,rt3,rt1,rt3,(109904152,2461361),(85934698,3181783),rt1,(132158496,2021862),(130107479,2052768),(136132570,1961980)] [rt450,rt450,rt450,rt450,rt450,rt450,rt450,rt450,rt655,rt655,rt655,rt451,rt451,rt451,rt655,rt451,rt451,rt451,rt655,rt451,rt451,(115774591,2324097),(123026270,2184777),(130107479,2052768),(136132570,1961980)],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt2,rt1,rt5,rt2,rt0,rt53,rt1,rt33,rt0,rt7,rt1,rt12,rt0,rt1,rt1,rt0,rt0,rt0,rt0,rt105,rt106,rt1,rt384,rt98,rt85] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt2,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt2,rt9,rt107,rt385,rt386,rt98,rt85],
quote90 11937 161244977494 3023294920 179071017 1458999 0 0 0 0 0 0 [rt1,rt3,rt3,rt1,rt5,rt1,rt3,rt500,rt1,rt0,rt807,rt0,rt1,rt0,rt0,rt2,rt1,rt11,rt2,rt501,rt502,(213803584,1199839),(132056861,2023394),rt808,rt809] [rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt119,rt119,rt119,rt55,rt55,rt55,rt119,rt55,rt55,rt55,rt119,rt55,rt55,rt648,(122931658,2186595),rt808,rt809],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt1,rt0,rt0,rt1,rt1,rt53,rt5,rt33,rt5,rt0,rt2,rt21,rt0,rt7,rt1,rt7,rt2,rt0,rt0,rt105,rt106,rt0,rt384,rt98,rt85] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt21,rt7,rt9,rt9,rt9,rt12,rt9,rt9,rt9,rt5,rt9,rt107,rt385,rt386,rt98,rt85],
quote90 11937 169111005315 2631804832 202924386 1261313 0 0 0 0 0 0 [rt21,rt0,rt21,rt1,rt2,rt0,rt1,rt2,rt2,rt2,rt2,rt2,rt7,rt0,rt2,rt2,rt21,rt7,rt5,(111142506,2431817),(88670271,3080621),rt1,(133781254,1997410),rt810,rt811] [rt274,rt274,rt274,rt274,rt274,rt274,rt274,rt274,rt0,(196705057,1312856),rt0,rt275,rt275,rt275,rt0,rt275,rt275,rt275,rt2,rt275,rt275,(120983847,2224017),(124536895,2155755),rt810,rt811],
quote90 0 182721042898 0 255412597 974844 0 0 0 0 0 0 [rt1,rt11,rt0,rt1,rt3,rt3,rt1,rt270,rt1,rt2,rt3,rt1,rt0,rt0,rt0,rt1,rt2,rt1,rt1,rt503,rt504,(231438197,1100193),(142948969,1859268),rt446,rt447] [rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt1,rt1,rt222,rt61,rt61,rt61,rt222,rt61,rt61,rt61,rt222,rt61,rt505,rt443,(133071116,2008111),rt446,rt447],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt1,rt0,rt1,rt1,rt0,rt53,rt0,rt33,rt5,rt0,rt5,rt2,rt1,rt0,rt1,rt2,rt5,rt0,rt0,rt105,rt106,rt2,rt384,rt98,rt85] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt2,rt44,rt9,rt9,rt9,rt44,rt9,rt9,rt9,rt2,rt9,rt107,rt385,rt386,rt98,rt85],
quote90 11937 149561393587 4208213730 181669787 1437462 0 0 0 0 0 0 [rt0,rt3,rt0,rt3,rt3,rt800,rt1,rt506,rt1,rt3,rt1,rt3,rt1,rt1,rt3,rt3,rt0,rt2,rt0,rt507,rt508,(214378480,1196590),(132411949,2018043),rt812,rt813] [rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt120,rt120,rt120,rt57,rt57,rt57,rt120,rt57,rt57,rt57,rt120,rt57,rt57,(115744077,2324684),(123262209,2180245),rt812,rt813],
quote90 0 172549860184 0 219256805 1169025 0 0 0 0 0 0 [rt3,rt11,rt3,rt3,rt1,rt3,rt3,rt121,rt1,rt2,rt3,rt0,rt0,rt0,rt2,rt3,rt2,rt1,rt1,rt312,rt313,rt814,rt815,rt276,rt277] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt69,rt69,rt69,rt26,rt26,rt26,rt1,rt26,rt26,rt26,rt1,rt26,rt314,rt315,rt816,rt276,rt277],
quote90 0 147431854901 0 202924386 1261313 0 0 0 0 0 0 [rt1,rt1,rt1,rt3,rt11,rt656,rt817,rt271,rt3,rt0,rt1,rt2,rt1,rt3,rt0,rt3,rt0,rt0,rt0,rt509,rt510,(223160867,1146965),(137836434,1936305),rt448,rt449] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt1,rt0,rt218,rt62,rt62,rt62,rt1,rt62,rt62,rt62,rt218,rt62,rt511,rt7,(128311860,2083230),rt448,rt449],
quote90 11937 147431854901 2124575134 219256805 1169025 0 0 0 0 0 0 [rt1,rt3,rt5,rt11,rt1,(261336417,954016),rt0,rt121,rt1,rt0,(250917694,990647),rt1,rt0,rt0,rt0,rt1,rt0,rt2,rt2,rt312,rt313,rt814,rt815,rt276,rt277] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt1,rt69,rt1,rt26,rt26,rt26,rt69,rt26,rt26,rt26,rt0,rt26,rt314,rt7,rt816,rt276,rt277]]
private theorem success : checkAll pk2_29_17_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33828271740028800,52299267450966128,47655263410769640,59883934435905560,42487935452432040,56208621591006296,54415618121070480,61893979573843336⟩,⟨33828270789799880,48901086586623640,43230625125903648,54839588735669136,39627152740069904,52104180431741112,48164643155573480,57177818660186416⟩,⟨18021658196363560,37734096356835792,39912145800174800,47240757839451392,35176424554389096,44288284748070952,43335131691446512,49695135022948752⟩,⟨18021634073346976,35693661968086120,39697108360280008,46482158084299160,31543867570403360,43345103166410104,43335107568429928,49036794765618776⟩,⟨14969777390355836,33445726704267400,37726585048803520,44512396507650544,28745749318232060,40986981142443504,41800236116440728,47395877003795616⟩,⟨14969774023067212,33217981652021484,33175220149825364,42299059179685288,27180294595502956,40130017043543960,38505913203182520,45680567727355744⟩,⟨12246910455887560,29821989410005912,33175194798399932,40601099659025832,26240998430813240,37112521430636800,38095834539960384,44057329654678856⟩,⟨12246910294490640,29821989248608992,30559159094188964,39253710716501424,25074824271505844,36504976934187304,36109411467359144,42861268652878744⟩,⟨6368445348937837,27924400248497392,27943094754548016,37686718518514000,20027126979224864,34816848910816720,33292924715415904,41043677129201656⟩,⟨6368443753644813,25495558664521600,27943093159254992,36588843823055800,20027125383931840,33150399773935876,33292923120122880,40170351318270800⟩,⟨6368443541569765,25495558452446552,27943092947179944,36588843610980752,20027125171856792,33150399561860828,33292922908047832,40170351106195752⟩,⟨5360743077250466,23127413528724572,27943067012423664,35518391403563420,19993662675448560,31525587274056432,33292896973291552,39318834061192584⟩,⟨5360734505337234,23127404956811340,24179337784648236,29918408739567588,18909734133298432,30903491758044544,30565459606027472,37681674641627304⟩,⟨3378088043590488,15119907540528828,9301360315591348,22882577362523848,13490133820890690,21937149796022144,22202659778107784,27907886291513420⟩,⟨3641104228,6454522017229658,7262048691203858,13716567067329288,8844026199700376,15371401004502926,16106071249800006,22633446054602552⟩]
private theorem credit : claim92 pk2_29_17_16_0 mn introIndices startCap (flat92 63090023833146256) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_17_16_0 lg 63090023833146256 ≤ 107890976502039962 := by decide +kernel
theorem cert : Cert pk2_29_17_16_0 vx1 107890976502039962 := approve _ lg mn tickets _ success 63090023833146256 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_17_16_0 107890976502039962 ≤ 111679144658648029 := by decide +kernel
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
![2308611988614,51278180211,22064886638,0],
![0,4002305946,740841816,0],
vx0,
![0,111027165429,0,848515396],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,398147156,0],
![10534640253419,638689162730,141706115180,2072763868],
vx69,
![30506618134902,454769234770,0,0],
![22856032845581,167654171454,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706974110945,147432713386,25872311833,531601442]
  | some i => match i.val with
    | 1 => vx22
    | 3 => vx23
    | 4 => vx44
    | 5 => vx28
    | 7 => vx28
    | 9 => ![2214112568484,143871023208,22241633903,657328808]
    | 10 => vx28
    | 12 => vx66
    | 13 => vx28
    | 15 => ![2342662260484,146203717330,25263680203,620333964]
    | 16 => ![3153358527655,156048018416,30138694812,452860732]
    | 17 => vx28
    | 18 => ![2221590989484,143865647548,21437043928,654851622]
    | 23 => ![2706974110945,147432713386,25872311833,531601442]
    | 24 => vx67
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt0,rt2,rt0,rt416,rt332,rt417,rt333,rt2,rt3,rt491,rt2,rt1,rt0,rt1,rt5,rt2,rt1,rt0,rt492,rt493,rt3,rt366,rt170,rt220] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt103,rt103,rt103,rt50,rt50,rt50,rt103,rt50,rt50,rt50,rt103,rt50,rt50,rt171,rt171,rt170,rt220],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt0,rt3,rt2,rt654,rt1,rt334,rt0,rt335,rt1,rt2,rt2,rt0,rt0,rt0,rt0,rt3,rt1,rt2,rt5,rt494,rt495,rt1,rt535,rt336,rt337] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt104,rt104,rt104,rt60,rt60,rt60,rt104,rt60,rt60,rt60,rt104,rt60,rt496,rt440,rt536,rt336,rt337],
quote90 11937 54320046280 8055033943 217718796 1177716 217718796 1177716 172826437 1510752 96087418 2831415 [rt1,rt1,rt1,rt3,rt798,rt652,rt1,rt497,rt1,rt0,rt1,rt1,rt2,rt0,rt0,rt0,rt0,rt0,rt1,rt498,rt499,rt3,(171717118,1519945),rt537,rt538] [rt51,rt51,rt51,rt51,rt51,rt51,rt51,rt51,rt118,rt118,rt118,rt52,rt52,rt52,rt118,rt52,rt52,rt52,rt118,rt52,rt52,rt647,(121771009,2208894),rt537,rt538],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt7,rt0,rt2,rt1,rt1,rt53,rt0,rt33,rt2,rt0,rt2,rt0,rt7,rt1,rt12,rt5,rt169,rt5,rt21,rt105,rt106,rt2,rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt2,rt44,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt44,rt9,rt107,rt148,rt149,rt48,rt46],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt0,rt1,rt1,rt3,rt3,rt53,rt367,rt33,rt0,rt0,rt1,rt0,rt0,rt1,rt1,rt0,rt1,rt1,rt2,rt105,rt106,rt1,rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt44,rt9,rt9,rt9,rt44,rt9,rt9,rt9,rt44,rt9,rt107,rt148,rt149,rt48,rt46],
quote90 11937 143870219373 3911888712 188488352 1380953 0 0 0 0 0 0 [rt0,rt3,rt0,rt1,rt0,(224662906,1138477),(278020377,895356),rt818,rt0,rt3,rt2,rt3,rt0,rt1,rt3,rt3,rt1,rt1,rt3,rt819,rt820,rt3,(170278244,1532430),rt821,rt822] [rt135,rt135,rt135,rt135,rt135,rt135,rt135,rt135,rt242,rt242,rt242,rt136,rt136,rt136,rt242,rt136,rt136,rt136,rt242,rt136,rt136,(119585622,2250879),(120750650,2228497),rt821,rt822],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt5,rt1,rt7,rt1,rt0,rt53,rt0,rt33,rt5,rt5,rt0,rt7,rt0,rt2,rt2,rt2,rt0,rt2,rt2,rt105,rt106,rt2,rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt0,rt44,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt0,rt9,rt107,rt148,rt149,rt48,rt46],
quote90 11937 143887924706 3682929238 179071017 1458999 0 0 0 0 0 0 [rt1,rt3,rt3,rt3,rt0,rt1,rt1,rt500,rt0,rt0,rt807,rt0,rt11,rt1,rt2,rt0,rt2,rt3,rt0,rt501,rt502,(275247050,905107),(170007727,1535521),rt539,rt540] [rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt119,rt119,rt119,rt55,rt55,rt55,rt0,rt55,rt55,rt55,rt119,rt55,rt55,rt648,(120558816,2232182),rt539,rt540],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt0,rt2,rt3,rt1,rt2,rt0,rt1,rt33,rt2,rt0,rt7,rt21,rt0,rt2,rt5,rt12,rt7,rt0,rt0,rt105,rt106,rt0,rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt2,rt0,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt5,rt9,rt107,rt148,rt149,rt48,rt46],
quote90 11937 146202811352 3514604400 202924386 1261313 0 0 0 0 0 0 [rt2,rt0,rt2,rt0,rt0,rt1,rt2,rt418,rt2,rt0,rt2,rt0,rt2,rt2,rt5,rt5,rt7,rt2,rt7,rt649,rt650,rt3,rt651,rt338,rt339] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt550,rt0,rt5,rt84,rt84,rt84,rt2,rt84,rt84,rt84,rt2,rt84,rt84,rt541,rt542,rt338,rt339],
quote90 450 156047200201 411578 250671290 991514 0 0 0 0 0 0 [rt11,rt1,rt5,rt3,rt3,rt3,rt3,rt270,rt1,rt0,(272909361,913326),rt3,rt0,rt0,rt0,rt1,rt0,rt2,rt2,rt503,rt504,rt3,rt543,rt340,rt341] [rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt1,rt222,rt1,rt61,rt61,rt61,rt222,rt61,rt61,rt61,rt222,rt61,rt505,rt443,rt544,rt340,rt341],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt0,rt2,rt2,rt1,rt1,rt53,rt5,rt33,rt7,rt2,rt21,rt1,rt2,rt0,rt5,rt7,rt0,rt1,rt0,rt105,rt106,rt1,rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt2,rt44,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt0,rt9,rt107,rt148,rt149,rt48,rt46],
quote90 11937 143864684210 4397343531 181669787 1437462 0 0 0 0 0 0 [rt1,rt11,rt5,rt3,rt3,rt1,rt3,rt506,rt11,rt3,rt5,rt1,rt5,rt3,rt3,rt11,rt0,rt0,rt0,rt507,rt508,rt3,(170362815,1531463),rt545,rt546] [rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt120,rt120,rt120,rt57,rt57,rt57,rt120,rt57,rt57,rt57,rt120,rt57,rt57,(119071507,2260757),(120810622,2227345),rt545,rt546],
quote90 11937 147431854901 945412196 219256805 1169025 0 0 0 0 0 0 [rt3,rt3,rt3,rt1,rt3,(261336417,954016),rt1,rt121,rt0,rt0,rt1,rt0,rt0,rt5,rt0,rt3,rt0,rt0,rt2,rt312,rt313,rt3,rt342,rt206,rt207] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt69,rt69,rt69,rt26,rt26,rt26,rt1,rt26,rt26,rt26,rt69,rt26,rt314,rt315,rt343,rt206,rt207],
quote90 0 147374452577 0 218794581 1171637 0 0 0 0 0 0 [rt1,rt3,rt1,rt11,rt11,rt656,rt3,rt271,rt1,rt1,rt2,rt0,rt0,rt0,rt0,rt1,rt1,rt2,rt0,rt509,rt510,rt3,rt547,rt344,rt345] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt218,rt218,rt1,rt62,rt62,rt62,rt218,rt62,rt62,rt62,rt218,rt62,rt511,rt548,rt549,rt344,rt345],
quote90 11937 147431854901 864041411 202924386 1261313 0 0 0 0 0 0 [rt0,rt3,rt0,rt3,rt3,rt3,rt3,rt121,rt1,rt2,(250917694,990647),rt2,rt2,rt0,rt2,rt5,rt0,rt5,rt2,rt312,rt313,rt1,rt342,rt206,rt207] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt69,rt1,rt69,rt26,rt26,rt26,rt1,rt26,rt26,rt26,rt69,rt26,rt314,rt315,rt343,rt206,rt207]]
private theorem success : checkAll pk2_29_17_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨31618871214680892,50089866925618224,45445862885421736,57674533910557648,40278534927084128,53999221065658392,52206217595722576,59684579048495432⟩,⟨31618870264451964,46691686061275720,41021224600555736,52630188210321208,37417752214721992,49894779906393200,45955242630225568,54968418134838496⟩,⟨15812257671104574,35524695831576808,37702745274915808,45031357314192408,32967024029130104,42078884222811960,41125731166187528,47485734497689768⟩,⟨15812252355746278,33484280250485424,37487726642679312,44272776366698464,29334485852802664,41135721448809408,41125725850829232,46827413048018080⟩,⟨12760415670897746,31236364984809312,35517223329345432,42303034788192448,26536387598773972,38777619422985408,39590874396982632,45186515284337528⟩,⟨12760415091991034,31008622720945312,30965861218749184,40089700248609120,24970935664426780,37920658112467776,36296554272106344,43471208796279568⟩,⟨10037571257917082,27612650212035432,30965855600429452,38391760461055360,24031659232842760,34903182232666324,35886495341989912,41847990456708384⟩,⟨10037571102546422,27612650056664772,28349819902244752,37044371524557216,22865485079561628,34295637742243092,33900072275414928,40651929460934520⟩,⟨4159128559828334,25715083459387892,25733777965438524,35477401729404512,17817810190115360,32607532121707228,31083607926306404,38834360340092160⟩,⟨4159127725510434,23286242636387224,25733777131120624,34379527794921432,17817809355797460,30941083745801504,31083607091988504,37961035290136432⟩,⟨4159127595217406,23286242506094196,25733777000827596,34379527664628404,17817809225504432,30941083615508476,31083606961695476,37961035159843400⟩,⟨3151447373627149,20918117825101256,25733771308800352,33309095699940108,17784366971825240,29316291570433112,31083601269668232,37109538357569280⟩,⟨3151446889784457,20918117341258564,21970050169095464,27709121124014756,16700446517745652,28694204142491760,28356171990474704,35472387026074528⟩,⟨3151446428680916,11710706828089180,8294876505851522,20673289747090776,11280846205457632,19727862180589088,19993372162674732,25698598676080360⟩,⟨5214359292,6222354514657714,6255969953803422,12478319254101844,7872988184493201,14168193913468742,14128952923937330,20424158652912868⟩]
private theorem credit : claim92 pk2_29_17_1_0 mn introIndices startCap (flat92 60880623157654480) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_17_1_0 lg 60880623157654480 ≤ 106262922979694419 := by decide +kernel
theorem cert : Cert pk2_29_17_1_0 vx1 106262922979694419 := approve _ lg mn tickets _ success 60880623157654480 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_17_1_0 106262922979694419 ≤ 109869279876447118 := by decide +kernel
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
![2308611988614,56562719091,22064886638,0],
![0,109744932494,740841816,0],
vx0,
vx14,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,146158622767,0],
![13686868686680,699672647378,0,1994871623],
![0,3062052218,1781493088,0],
![29938890983030,569916563901,37168053693,0],
![22461283544191,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx45
  | some i => match i.val with
    | 1 => vx22
    | 3 => ![767009209253,58285707578,12759172987,270022592]
    | 4 => ![1436494784802,54320831969,19386698829,319950399]
    | 5 => vx5
    | 7 => vx5
    | 9 => ![2214112568485,143871023208,22241633854,657328808]
    | 10 => vx5
    | 12 => ![2190191190738,143888715084,21130388439,665252368]
    | 13 => vx5
    | 15 => ![2342662260485,144360323724,25263679959,620333964]
    | 16 => ![3153358555646,154765825065,30138695516,452860732]
    | 17 => vx5
    | 18 => ![2221590989485,143865484734,21437043929,654851622]
    | 23 => vx45
    | 24 => ![2701267335956,147375235750,25817769034,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,(191772389,1353736),rt2,rt0,rt416,rt332,rt2,rt333,rt0,rt3,rt491,rt3,rt0,rt1,rt3,rt2,rt0,rt0,rt0,rt492,rt493,rt3,(194955189,1327358),rt425,rt426] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt103,rt103,rt103,rt50,rt50,rt50,rt103,rt50,rt50,rt50,rt103,rt50,rt50,rt823,rt823,rt425,rt426],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt2,rt3,rt0,rt1,rt0,rt334,rt802,rt335,rt2,rt0,rt0,rt2,rt0,rt1,rt0,rt3,rt0,rt0,rt2,rt494,rt495,rt3,(199793552,1287260),rt824,rt825] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt104,rt104,rt104,rt60,rt60,rt60,rt104,rt60,rt60,rt60,rt104,rt60,rt496,(118174631,2277988),(118429710,2273087),rt824,rt825],
quote90 11937 54320046280 8055033943 217718796 1177716 217718796 1177716 172826437 1510752 96087418 2831415 [rt3,rt3,rt11,rt3,rt3,rt652,rt1,rt497,rt2,rt1,rt653,rt5,rt2,rt5,rt2,rt0,rt0,rt0,rt1,rt498,rt499,rt1,(207364520,1236224),rt826,rt827] [rt51,rt51,rt51,rt51,rt51,rt51,rt51,rt51,rt118,rt118,rt118,rt52,rt52,rt52,rt118,rt52,rt52,rt52,rt118,rt52,rt52,(122409472,2196627),(122917480,2186867),rt826,rt827],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt7,rt2,rt0,rt1,rt2,rt0,rt1,rt33,rt7,rt2,rt0,rt0,rt7,rt0,rt7,rt2,rt12,rt169,rt12,rt105,rt106,rt0,rt657,rt243,rt244] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt44,rt0,rt9,rt9,rt9,rt44,rt9,rt9,rt9,rt2,rt9,rt107,rt387,rt388,rt243,rt244],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt0,rt3,rt0,rt1,rt1,rt53,rt367,rt33,rt2,rt2,rt0,rt11,rt2,rt11,rt2,rt0,rt2,rt2,rt2,rt105,rt106,rt3,rt1,rt243,rt244] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt44,rt9,rt9,rt9,rt44,rt9,rt9,rt9,rt44,rt9,rt107,rt387,rt388,rt243,rt244],
quote90 11937 143870219373 3911888712 188488352 1380953 0 0 0 0 0 0 [rt0,rt3,rt2,rt3,(304679872,801623),rt1,rt3,rt818,rt1,rt11,rt0,rt11,rt1,rt1,rt3,rt0,rt1,rt0,rt1,rt819,rt820,rt3,(205925646,1244354),rt828,rt829] [rt135,rt135,rt135,rt135,rt135,rt135,rt135,rt135,rt242,rt242,rt242,rt136,rt136,rt136,rt242,rt136,rt136,rt136,rt242,rt136,rt136,rt830,rt830,rt828,rt829],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt2,rt2,rt5,rt0,rt0,rt53,rt0,rt33,rt5,rt12,rt2,rt12,rt0,rt1,rt1,rt1,rt1,rt2,rt3,rt105,rt106,rt1,rt657,rt243,rt244] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt0,rt44,rt9,rt9,rt9,rt44,rt9,rt9,rt9,rt2,rt9,rt107,rt387,rt388,rt243,rt244],
quote90 11937 143887924706 3682929238 179071017 1458999 0 0 0 0 0 0 [rt1,rt1,rt3,rt1,rt1,rt806,rt3,rt500,rt0,rt0,rt1,rt0,rt3,rt0,rt0,rt1,rt2,rt11,rt0,rt501,rt502,rt3,rt1,rt831,rt832] [rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt119,rt119,rt119,rt55,rt55,rt55,rt119,rt55,rt55,rt55,rt119,rt55,rt55,(121466191,2214750),(121904221,2206334),rt831,rt832],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt1,rt0,rt5,rt2,rt0,rt5,rt1,rt33,rt5,rt2,rt7,rt2,rt1,rt5,rt2,rt7,rt7,rt1,rt0,rt105,rt106,rt1,rt2,rt243,rt244] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt169,rt5,rt7,rt9,rt9,rt9,rt12,rt9,rt9,rt9,rt12,rt9,rt107,rt387,rt388,rt243,rt244],
quote90 11937 144359526300 3585637990 214098910 1198170 0 0 0 0 0 0 [rt7,rt2,rt7,rt1,rt5,rt2,rt0,rt418,rt0,rt1,rt0,rt1,rt7,rt1,rt12,rt5,rt12,rt5,rt5,rt649,rt650,rt3,(207379367,1236140),rt833,rt834] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt0,rt0,rt550,rt84,rt84,rt84,rt2,rt84,rt84,rt84,rt0,rt84,rt84,rt835,rt835,rt833,rt834],
quote90 2091 154764967266 8542533 250671290 991514 0 0 0 0 0 0 [rt3,rt3,rt0,rt3,rt3,(304431199,802497),rt1,rt270,rt2,rt2,rt3,rt1,rt0,rt0,rt1,rt3,rt1,rt5,rt0,rt503,rt504,(314538690,766960),rt1,rt836,rt837] [rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt222,rt222,rt1,rt61,rt61,rt61,rt0,rt61,rt61,rt61,rt222,rt61,rt505,(127222297,2104163),(128360632,2082293),rt836,rt837],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt2,rt2,rt2,rt0,rt2,rt53,rt0,rt33,rt5,rt1,rt5,rt5,rt0,rt5,rt1,rt12,rt0,rt1,rt2,rt105,rt106,rt2,rt1,rt243,rt244] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt0,rt2,rt9,rt9,rt9,rt44,rt9,rt9,rt9,rt2,rt9,rt107,rt387,rt388,rt243,rt244],
quote90 11937 143864684210 4397343531 181669787 1437462 0 0 0 0 0 0 [rt0,rt3,rt2,(324803632,730869),rt0,rt1,rt3,rt506,rt3,rt1,rt0,rt1,rt1,rt3,rt1,rt3,rt0,rt2,rt1,rt507,rt508,rt3,(206010217,1243876),rt838,rt839] [rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt120,rt120,rt120,rt57,rt57,rt57,rt120,rt57,rt57,rt57,rt120,rt57,rt57,(121662137,2210985),(122114703,2202291),rt838,rt839],
quote90 11937 147431854901 945412196 219256805 1169025 0 0 0 0 0 0 [rt1,rt11,rt11,rt3,rt1,rt3,rt3,rt121,rt0,rt5,rt1,rt1,rt0,rt1,rt1,rt3,rt0,rt0,rt0,rt312,rt313,rt3,rt1,rt452,rt453] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt69,rt1,rt1,rt26,rt26,rt26,rt1,rt26,rt26,rt26,rt69,rt26,rt314,rt840,rt841,rt452,rt453],
quote90 0 147374452577 0 218794581 1171637 0 0 0 0 0 0 [rt11,rt3,rt3,rt3,rt3,rt1,rt3,rt271,rt11,rt0,rt0,rt0,rt1,rt0,rt1,rt3,rt1,rt2,rt1,rt509,rt510,rt3,(211434702,1213225),rt842,rt843] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt218,rt218,rt0,rt62,rt62,rt62,rt218,rt62,rt62,rt62,rt218,rt62,rt511,(124461322,2157207),(125330123,2140516),rt842,rt843],
quote90 11937 147431854901 2124575134 202924386 1261313 0 0 0 0 0 0 [rt2,rt1,rt0,rt3,rt11,rt3,rt0,rt121,rt0,rt0,rt3,rt0,rt1,rt0,rt1,rt2,rt1,rt0,rt1,rt312,rt313,rt3,(211499237,1212860),rt452,rt453] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt69,rt69,rt1,rt26,rt26,rt26,rt69,rt26,rt26,rt26,rt1,rt26,rt314,rt840,rt841,rt452,rt453]]
private theorem success : checkAll pk2_29_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33828157231335980,52299152942273296,47655148902076816,59883819927212744,42487820943739216,56208507082313464,54415503612377664,61893865065150512⟩,⟨33828156281101340,48900972077925096,43230510617205104,54839474226970592,39627038231371360,52104065923042560,48164528646874944,57177704151487872⟩,⟨18021543687659412,37733981848131640,39912031291470664,47240643330747256,35176310045684920,44288170239366808,43335017182742360,49695020514244608⟩,⟨18021538372219396,35693566266958536,39697012659152424,46482062383171592,31543771869275788,43345007465282528,43335011867302344,49036699064491200⟩,⟨14969701687283764,33445651001195328,37726509345731456,44512320804578472,28745673615160000,40986905439371440,41800160413368656,47395801300723552⟩,⟨14969701108530524,33217908737484808,33175147235288680,42298986265148616,27180221680966280,40129944129007280,38505840288645832,45680494812819056⟩,⟨12246857274370900,29821936228489252,33175141616883272,40601046477509184,26240945249296584,37112468249120136,38095781358443720,44057276473162200⟩,⟨12246857118964916,29821936073083268,30559105918663240,39253657540975712,25074771095980128,36504923758661584,36109358291833400,42861215477353016⟩,⟨6368414576150361,27924369475709912,27943063981760540,37686687745726528,20027096206437380,34816818138029236,33292893942628408,41043646356414176⟩,⟨6368413741842357,25495528652719140,27943063147452536,36588813811253336,20027095372129376,33150369762133420,33292893108320404,40170321306468336⟩,⟨6368413518642805,25495528429519588,27943062924252984,36588813588053784,20027095148929824,33150369538933868,33292892885120852,40170321083268784⟩,⟨5360733296964182,23127403748438296,27943057232137388,35518381623277140,19993652895162276,31525577493770152,33292887193005256,39318824280906304⟩,⟨5360732813065034,23127403264539148,24179336092376036,29918407047295384,18909732441026232,30903490065772348,30565457913755272,37681672949355104⟩,⟨2295635896,15119905848254762,10990400651157440,22882575670249700,13490132128616554,21937148103748012,22202658085833648,27907884599239284⟩,⟨2168797272,6454520544922702,7262047218896902,13716565595022332,8844024727393420,15371399532195970,16106069777493050,22633444582295600⟩]
private theorem credit : claim92 pk2_29_1_0_0 mn introIndices startCap (flat92 63089909174309568) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_1_0_0 lg 63089909174309568 ≤ 109963009070646488 := by decide +kernel
theorem cert : Cert pk2_29_1_0_0 vx1 109963009070646488 := approve _ lg mn tickets _ success 63089909174309568 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_1_0_0 109963009070646488 ≤ 113751177227254555 := by decide +kernel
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
![2308611988614,56562719091,22064886638,0],
vx64,
![0,109744932494,0,0],
vx14,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,699672647378,146158622767,0],
![13686868686680,0,0,1994871623],
![0,3062052218,1781493088,0],
![29938890983030,569916563901,37168053693,0],
![22461283544191,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx45
  | some i => match i.val with
    | 1 => vx22
    | 3 => ![767009209253,58285707578,12759172987,270022592]
    | 4 => ![1436494784802,54320831969,19386698829,319950399]
    | 5 => vx5
    | 7 => vx5
    | 9 => ![2214112568485,143871023208,22241633854,657328808]
    | 10 => vx5
    | 12 => ![2190191190738,143888715084,21130388439,665252368]
    | 13 => vx5
    | 15 => ![2342662260485,144360323724,25263679959,620333964]
    | 16 => ![3153358555646,154765825065,30138695516,452860732]
    | 17 => vx5
    | 18 => ![2221590989485,143865484734,21437043929,654851622]
    | 23 => vx45
    | 24 => ![2701267335956,147375235750,25817769034,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt2,rt0,rt0,rt2,rt332,rt2,rt333,rt1,rt3,rt491,rt3,rt0,rt1,rt3,rt1,rt1,rt0,rt1,rt492,rt493,rt1,(194955189,1327358),rt425,rt426] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt103,rt103,rt103,rt50,rt50,rt50,rt103,rt50,rt50,rt50,rt103,rt50,rt50,rt823,rt823,rt425,rt426],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt1,rt3,rt0,rt1,rt1,rt334,rt802,rt335,rt2,rt5,rt2,rt0,rt2,rt0,rt1,rt3,rt0,rt2,rt2,rt494,rt495,rt1,(199793552,1287260),rt824,rt825] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt104,rt104,rt104,rt60,rt60,rt60,rt104,rt60,rt60,rt60,rt104,rt60,rt496,(118174631,2277988),(118429710,2273087),rt824,rt825],
quote90 11937 54320046280 8055033943 217718796 1177716 217718796 1177716 172826437 1510752 96087418 2831415 [rt1,rt3,rt3,rt3,rt798,rt652,rt1,rt497,rt0,rt2,rt653,rt0,rt2,rt0,rt1,rt2,rt0,rt1,rt1,rt498,rt499,rt3,(207364520,1236224),rt826,rt827] [rt51,rt51,rt51,rt51,rt51,rt51,rt51,rt51,rt118,rt118,rt118,rt52,rt52,rt52,rt118,rt52,rt52,rt52,rt0,rt52,rt52,(122409472,2196627),(122917480,2186867),rt826,rt827],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt12,rt1,rt1,rt0,rt0,rt2,rt0,rt33,rt7,rt1,rt1,rt0,rt7,rt0,rt21,rt12,rt5,rt7,rt7,rt105,rt106,rt0,rt657,rt243,rt244] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt2,rt0,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt0,rt9,rt107,rt387,rt388,rt243,rt244],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt0,rt3,rt0,rt3,rt3,rt53,rt367,rt33,rt0,rt0,rt0,rt3,rt0,rt1,rt0,rt1,rt2,rt1,rt1,rt105,rt106,rt1,rt657,rt243,rt244] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt44,rt9,rt9,rt9,rt44,rt9,rt9,rt9,rt44,rt9,rt107,rt387,rt388,rt243,rt244],
quote90 11937 143870219373 3911888712 188488352 1380953 0 0 0 0 0 0 [rt1,rt1,rt1,rt0,rt3,rt1,rt3,rt818,rt2,rt3,rt0,rt3,rt2,rt3,rt3,rt0,rt1,rt0,rt3,rt819,rt820,rt1,rt1,rt828,rt829] [rt135,rt135,rt135,rt135,rt135,rt135,rt135,rt135,rt242,rt242,rt242,rt136,rt136,rt136,rt242,rt136,rt136,rt136,rt242,rt136,rt136,rt830,rt830,rt828,rt829],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt7,rt1,rt5,rt1,rt1,rt53,rt5,rt33,rt2,rt7,rt1,rt2,rt2,rt1,rt2,rt1,rt0,rt0,rt2,rt105,rt106,rt2,rt657,rt243,rt244] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt0,rt0,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt44,rt9,rt107,rt387,rt388,rt243,rt244],
quote90 11937 143887924706 3682929238 179071017 1458999 0 0 0 0 0 0 [rt2,rt3,rt11,rt1,rt1,rt806,rt3,rt500,rt0,rt1,rt807,rt1,rt3,rt5,rt2,rt0,rt5,rt11,rt2,rt501,rt502,rt3,(205655129,1245883),rt831,rt832] [rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt119,rt119,rt119,rt55,rt55,rt55,rt119,rt55,rt55,rt55,rt119,rt55,rt55,(121466191,2214750),(121904221,2206334),rt831,rt832],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt2,rt2,rt2,rt0,rt2,rt2,rt367,rt33,rt12,rt0,rt7,rt7,rt2,rt7,rt1,rt21,rt21,rt0,rt1,rt105,rt106,rt0,rt1,rt243,rt244] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt7,rt5,rt9,rt9,rt9,rt5,rt9,rt9,rt9,rt2,rt9,rt107,rt387,rt388,rt243,rt244],
quote90 11937 144359526300 3585637990 214098910 1198170 0 0 0 0 0 0 [rt2,rt2,rt7,rt2,rt0,rt0,rt2,rt418,rt1,rt0,rt0,rt0,rt5,rt0,rt7,rt1,rt2,rt12,rt12,rt649,rt650,rt3,(207379367,1236140),rt833,rt834] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt0,rt2,rt0,rt84,rt84,rt84,rt550,rt84,rt84,rt84,rt550,rt84,rt84,rt835,rt835,rt833,rt834],
quote90 2091 154764967266 8542533 250671290 991514 0 0 0 0 0 0 [rt11,rt0,rt2,rt1,rt3,rt3,rt3,rt270,rt0,rt1,rt3,rt2,rt2,rt2,rt0,rt1,rt0,rt0,rt5,rt503,rt504,rt3,rt1,rt836,rt837] [rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt1,rt222,rt222,rt61,rt61,rt61,rt222,rt61,rt61,rt61,rt222,rt61,rt505,(127222297,2104163),(128360632,2082293),rt836,rt837],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt2,rt1,rt5,rt2,rt1,rt53,rt0,rt33,rt5,rt2,rt5,rt0,rt0,rt2,rt1,rt21,rt2,rt0,rt2,rt105,rt106,rt0,rt1,rt243,rt244] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt2,rt0,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt2,rt9,rt107,rt387,rt388,rt243,rt244],
quote90 11937 143864684210 4397343531 181669787 1437462 0 0 0 0 0 0 [rt0,rt3,rt2,rt3,rt1,rt1,rt1,rt506,rt3,rt1,rt1,rt1,rt1,rt11,rt3,rt1,rt0,rt0,rt2,rt507,rt508,rt1,(206010217,1243876),rt838,rt839] [rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt56,rt120,rt120,rt120,rt57,rt57,rt57,rt120,rt57,rt57,rt57,rt120,rt57,rt57,(121662137,2210985),(122114703,2202291),rt838,rt839],
quote90 11937 147431854901 945412196 219256805 1169025 0 0 0 0 0 0 [rt3,rt1,rt1,rt3,rt11,rt3,rt1,rt121,rt1,rt0,rt3,rt1,rt1,rt1,rt0,rt3,rt2,rt1,rt0,rt312,rt313,rt3,(211499237,1212860),rt452,rt453] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt1,rt69,rt69,rt26,rt26,rt26,rt69,rt26,rt26,rt26,rt1,rt26,rt314,rt840,rt841,rt452,rt453],
quote90 0 147374452577 0 218794581 1171637 0 0 0 0 0 0 [rt3,rt3,rt11,rt3,rt3,rt3,rt817,rt271,rt3,rt1,rt2,rt2,rt5,rt0,rt0,rt11,rt0,rt5,rt1,rt509,rt510,rt3,(211434702,1213225),rt842,rt843] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt218,rt218,rt1,rt62,rt62,rt62,rt1,rt62,rt62,rt62,rt218,rt62,rt511,(124461322,2157207),(125330123,2140516),rt842,rt843],
quote90 11937 147431854901 864041411 219256805 1169025 0 0 0 0 0 0 [rt5,rt3,rt0,rt3,rt3,rt1,rt3,rt121,rt0,rt0,rt3,rt0,rt2,rt1,rt0,rt5,rt2,rt0,rt0,rt312,rt313,rt3,rt1,rt452,rt453] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt69,rt1,rt69,rt26,rt26,rt26,rt69,rt26,rt26,rt26,rt69,rt26,rt314,rt840,rt841,rt452,rt453]]
private theorem success : checkAll pk2_29_1_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨31618869323165180,50089865034102512,45445860993906024,57674532019041936,40278533035568416,53999219174142680,52206215704206864,59684577156979720⟩,⟨31618868372930548,46691684169754304,41021222709034320,52630186318799792,37417750323200576,49894778014871784,45955240738704152,54968416243317080⟩,⟨23669370201220060,34617510944821940,37702742050608920,45031354089885520,32967020804823212,42078880998505072,41125727941880640,47485731273382880⟩,⟨15812249131357668,33484277026096808,37487723418290696,44272773142309848,29334482628414048,41135718224420792,41125722626440616,46827409823629464⟩,⟨12760412446422034,31236361760333600,35517220104869720,42303031563716736,26536384374298260,38777616198509696,39590871172506920,45186512059861816⟩,⟨12760411867668802,31008619496623080,30965857994426952,40089697024286880,24970932440104548,37920654888145544,36296551047784112,43471205571957336⟩,⟨10037568033509186,27612646987627536,30965852376021556,38391757236647456,24031656008434864,34903179008258416,35886492117582008,41847987232300480⟩,⟨10037567878103198,27612646832221548,28349816677801528,37044368300113976,22865481855118404,34295634517799860,33900069050971708,40651926236491296⟩,⟨4159125335288637,25715080234848200,25733774740898832,35477398504864808,17817806965575662,32607528897167536,31083604701766720,38834357115552464⟩,⟨4159124500980645,23286239411857440,25733773906590840,34379524570391636,17817806131267670,30941080521271720,31083603867458728,37961032065606640⟩,⟨4159124277781113,23286239188657908,25733773683391308,34379524347192104,17817805908068138,30941080298072188,31083603644259196,37961031842407104⟩,⟨3151444056102504,20918114507576616,25733767991275712,33309092382415456,17784363654300598,29316288252908472,31083597952143600,37109535040044624⟩,⟨3151443572203356,20918114023677468,21970046851514364,27709117806433716,16700443200164552,28694200824910664,28356168672893612,35472383708493432⟩,⟨3151443110978144,8348662632815126,14442605078564748,20673286429388028,11280842887754862,19727858862886320,19993368844971964,25698595358377600⟩,⟨1902880336,6222351203178758,6255966642324467,12478315942622888,7872984873014245,14168190601989786,14128949612458374,20424155341433912⟩]
private theorem credit : claim92 pk2_29_1_1_0 mn introIndices startCap (flat92 60880621266138768) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_1_1_0 lg 60880621266138768 ≤ 107753721162475688 := by decide +kernel
theorem cert : Cert pk2_29_1_1_0 vx1 107753721162475688 := approve _ lg mn tickets _ success 60880621266138768 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_1_1_0 107753721162475688 ≤ 111360078059228387 := by decide +kernel
end pk2_29_1_1_0_v
namespace pk2_29_21_0_0_v
private def lg : Ledger := ⟨vx1,vx9,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2232102369890,181106889625,20690515713,0],
![56997902217,0,0,0],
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
![0,0,144779002132,0],
![10808518386433,633064743395,0,1913318745],
![0,6690515777,30962751827,0],
![30506618134902,618096766285,0,0],
vx15] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx70
  | some i => match i.val with
    | 1 => ![339162342397,51041099859,8669967106,546762984]
    | 3 => ![738601143837,59411246451,13243075906,259539130]
    | 4 => ![913922993801,70536561415,17637112045,193560012]
    | 5 => vx29
    | 7 => vx29
    | 9 => ![1812563252285,132296477532,24508521750,671536524]
    | 10 => vx29
    | 12 => ![1773625236977,132063974844,25170415580,686986562]
    | 13 => vx29
    | 15 => ![1904720009388,133213568586,24780834975,637259330]
    | 16 => ![2680876869977,146193582925,29242604633,476424684]
    | 17 => vx29
    | 18 => ![1809221468208,132276538866,20713497048,672862692]
    | 23 => vx70
    | 24 => vx70
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt0,rt1,rt5,rt429,rt411,rt412,rt413,rt5,rt3,rt2,rt3,rt0,rt3,rt1,rt1,rt0,rt2,rt1,(75343201,3647702),(62504779,4426079),rt3,rt366,rt170,rt220] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt658,rt658,rt658,rt454,rt454,rt454,rt658,rt454,rt454,rt454,rt658,rt454,rt454,rt171,rt171,rt170,rt220],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt2,(256507578,970994),rt2,rt439,rt0,rt414,rt5,rt415,rt3,rt5,rt5,rt0,rt0,rt1,rt0,rt11,rt2,rt2,rt1,(86103457,3174896),(70119519,3928871),rt1,(163824895,1606171),rt551,rt552] [rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt2,rt844,rt844,rt455,rt455,rt455,rt844,rt455,rt455,rt455,rt844,rt455,rt455,(115893204,2321818),(116174339,2316417),rt551,rt552],
quote90 11937 70535776451 7704943384 267228917 933298 267228917 933298 188827044 1378146 154483248 1712916 [rt1,rt0,rt1,rt3,rt3,(205025285,1249442),rt1,(125293216,2141225),rt3,rt1,rt1,rt0,rt0,rt1,rt0,rt1,rt0,rt2,rt5,(96442365,2821119),(73461782,3746308),rt3,(165807545,1583515),rt845,rt846] [rt209,rt209,rt209,rt209,rt209,rt209,rt209,rt209,(181362854,1440006),rt0,(181362854,1440006),rt456,rt456,rt456,rt2,rt456,rt456,rt456,(181362854,1440006),rt456,rt456,rt847,rt847,rt845,rt846],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt7,rt0,rt0,rt1,rt0,rt0,rt2,rt68,rt21,rt0,rt1,rt1,rt5,rt1,rt12,rt2,rt12,rt12,rt21,rt659,rt660,rt0,rt318,rt163,rt150] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt553,rt0,rt86,rt86,rt86,rt0,rt86,rt86,rt86,rt5,rt86,rt86,rt301,rt302,rt163,rt150],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt0,rt1,rt1,rt1,rt3,rt128,rt1,rt68,rt1,rt2,rt0,rt3,rt5,rt1,rt1,rt0,rt0,rt0,rt2,rt659,rt660,rt3,rt318,rt163,rt150] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt553,rt553,rt553,rt86,rt86,rt86,rt553,rt86,rt86,rt86,rt553,rt86,rt86,rt301,rt302,rt163,rt150],
quote90 11937 132295694275 4333975687 207699265 1234332 0 0 0 0 0 0 [rt0,rt11,rt1,rt3,rt3,rt661,rt1,rt662,rt0,rt3,rt0,rt3,rt0,rt3,rt3,rt1,rt3,rt2,rt11,(106350630,2546142),(78192456,3512462),rt3,(168613808,1551449),rt554,rt555] [rt87,rt87,rt87,rt87,rt87,rt87,rt87,rt87,rt663,rt663,rt663,rt457,rt457,rt457,rt663,rt457,rt457,rt457,rt663,rt457,rt457,rt556,rt556,rt554,rt555],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt21,rt1,rt21,rt0,rt0,rt128,rt0,rt68,rt0,rt7,rt1,rt7,rt5,rt0,rt5,rt0,rt0,rt2,rt2,rt659,rt660,rt1,rt318,rt163,rt150] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt7,rt12,rt5,rt86,rt86,rt86,rt2,rt86,rt86,rt86,rt12,rt86,rt86,rt301,rt302,rt163,rt150],
quote90 11937 132063191325 4132314282 213308536 1202636 0 0 0 0 0 0 [rt0,rt3,rt3,rt3,rt5,rt3,rt1,(155372884,1702750),rt2,rt1,rt1,rt0,rt3,rt0,rt0,rt2,rt0,rt3,rt0,(107908027,2508985),(77450154,3547696),rt1,(168173470,1556481),(135089344,1977699),(138969235,1919236)] [rt458,rt458,rt458,rt458,rt458,rt458,rt458,rt458,rt1,rt1,rt1,rt459,rt459,rt459,rt1,rt459,rt459,rt459,rt1,rt459,rt459,(119258076,2257172),(119258076,2257172),(135089344,1977699),(138969235,1919236)],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt1,rt0,rt5,rt1,rt0,rt2,rt2,rt68,rt12,rt2,rt7,rt21,rt1,rt7,rt1,rt169,rt7,rt0,rt0,rt659,rt660,rt1,rt318,rt163,rt150] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt0,rt0,rt86,rt86,rt86,rt0,rt86,rt86,rt86,rt2,rt86,rt86,rt301,rt302,rt163,rt150],
quote90 11937 133212677684 4015197524 202924386 1261313 0 0 0 0 0 0 [rt2,rt2,rt7,rt2,rt2,rt1,rt0,(152968065,1730230),rt0,rt2,rt1,rt0,rt2,rt1,rt5,rt0,rt21,rt7,rt2,(106991367,2530855),(79949293,3429074),rt3,(169655974,1539540),rt557,rt558] [rt210,rt210,rt210,rt210,rt210,rt210,rt210,rt210,rt0,rt5,rt2,rt460,rt460,rt460,rt2,rt460,rt460,rt460,rt2,rt460,rt460,rt559,rt559,rt557,rt558],
quote90 11937 146192739806 330563816 247818608 1007633 0 0 0 0 0 0 [rt0,rt3,rt0,rt3,rt3,rt3,rt3,(180509850,1447075),rt1,rt0,rt1,rt0,rt0,rt0,rt1,rt3,rt0,rt1,rt0,(117489647,2291147),(94745633,2870335),(288888193,857145),(178433248,1464285),(137790221,1937002),(140816998,1891393)] [rt461,rt461,rt461,rt461,rt461,rt461,rt461,rt461,rt1,rt0,rt0,rt462,rt462,rt462,rt2,rt462,rt462,rt462,(220942920,1159497),rt462,rt462,(124416611,2158066),(126533667,2117393),(137790221,1937002),(140816998,1891393)],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt1,rt1,rt0,rt2,rt1,rt128,rt2,rt68,rt5,rt7,rt7,rt2,rt0,rt0,rt1,rt2,rt0,rt5,rt0,rt659,rt660,rt0,rt318,rt163,rt150] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt2,rt0,rt86,rt86,rt86,rt0,rt86,rt86,rt86,rt0,rt86,rt86,rt301,rt302,rt163,rt150],
quote90 11937 132275739844 4782094550 175538037 1488279 0 0 0 0 0 0 [rt1,rt1,rt5,rt3,rt3,(209227178,1225698),rt3,(127861039,2091891),rt3,rt3,rt2,rt11,rt0,rt3,rt3,rt0,rt2,rt0,rt0,(97421159,2792728),(78128748,3515486),rt3,(168576016,1551881),(135195314,1976103),(139041732,1918144)] [rt463,rt463,rt463,rt463,rt463,rt463,rt463,rt463,rt664,rt664,rt664,rt464,rt464,rt464,rt664,rt464,rt464,rt464,rt664,rt464,rt464,(118966702,2262770),(119543537,2251688),(135195314,1976103),(139041732,1918144)],
quote90 11937 135225714690 1618176933 201793583 1270685 0 0 0 0 0 0 [rt1,rt1,rt3,rt1,(326186959,726005),rt300,rt3,rt168,rt1,rt1,rt0,rt2,rt2,rt0,rt0,rt3,rt2,rt2,rt0,(104710935,2585262),(83287523,3289814),rt3,rt419,rt264,rt265] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt389,rt389,rt0,rt211,rt211,rt211,rt2,rt211,rt211,rt211,rt389,rt211,rt211,rt420,rt421,rt264,rt265],
quote90 10181 135225714690 221058815 201793583 1270685 0 0 0 0 0 0 [rt1,rt3,rt1,rt3,(326186959,726005),rt300,rt1,rt168,rt1,rt2,rt2,rt1,rt0,rt3,rt0,rt3,rt2,rt2,rt1,(104710935,2585262),(83287523,3289814),(277883641,895837),rt419,rt264,rt265] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt389,rt389,rt389,rt211,rt211,rt211,rt389,rt211,rt211,rt211,rt389,rt211,rt211,rt420,rt421,rt264,rt265],
quote90 11937 135225714690 2702708722 201793583 1270685 0 0 0 0 0 0 [rt1,rt3,rt0,rt3,rt3,rt0,(297645594,826355),rt168,rt3,rt0,rt1,rt1,rt0,rt5,rt1,rt3,rt0,rt0,rt2,(104710935,2585262),(83287523,3289814),rt3,rt419,rt264,rt265] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt389,rt5,rt2,rt211,rt211,rt211,rt2,rt211,rt211,rt211,rt389,rt211,rt211,rt420,rt421,rt264,rt265]]
private theorem success : checkAll pk2_29_21_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨27965110464501212,46436106175438536,41792102135242056,54020773160377984,36624774176904448,50345460315478704,48552456845542896,56030818298315744⟩,⟨27965110185900340,43037925982724096,37367464522004112,48976428131769600,33763992136170364,46241019827841568,42301482551673944,51314658056286864⟩,⟨23862451743352096,32974587526826220,34048986257055536,41377598296332128,30627408175766448,39321858276489712,37471972148327240,43831975479829480⟩,⟨15236370700800384,32031398134083644,33949782478392456,40619019256059120,27550845496325804,38421903015821344,37471968740189880,43173655937378728⟩,⟨12448382314699318,29895040712255472,32248559587154568,38872893026691592,25035841252650364,36310099848579744,36129076927032088,41641966345565024⟩,⟨12448381936139126,29895040333695280,28288523754103324,37077322185244176,23605447812959372,35581115477255432,33271576497744160,40178061930975552⟩,⟨9948106841049868,26648237087137592,28288520164489948,35441735031091140,22747208386667516,32836747080007716,32888261158619952,38627306411752072⟩,⟨9948106129209436,26648236375297160,25995967787219508,34342547076256516,21680615879358944,32321037202094772,31151907095029984,37606740891178016⟩,⟨4490216907416535,25471942453576920,23703412114153416,33033109132260448,17082275399367648,30887365559712560,28628314452346076,36030186179831136⟩,⟨4490214901111707,23107802357563880,23703410107848588,31981873659126660,17082273393062820,29331860436749148,28628312446041248,35196170457753348⟩,⟨4490214460944143,23107801917396316,23703409667681024,31981873218959096,17082272952895256,29331859996581584,28628312005873684,35196170017585784⟩,⟨3833258591844537,20802763595034160,23703405982784376,30956916903904208,17080480376058594,27815240772942820,28628308320977036,34383002959810496⟩,⟨3833258225134541,20802763228324164,20391714384251076,27550461262489064,16099204321629038,27295797652313664,26236117698321656,32990314976061564⟩,⟨3833257865029141,10090788671124250,13768331560499060,20313756092744128,11192825522925840,19169052167668300,18816143816723148,24457310105542048⟩,⟨5420934628,6097777168110763,6199750033955678,12297521781131812,7406259901007384,13571085257866976,13606004514028434,19770829870888024⟩]
private theorem credit : claim92 pk2_29_21_0_0 mn introIndices startCap (flat92 57226864734026736) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_21_0_0 lg 57226864734026736 ≤ 100541493386599716 := by decide +kernel
theorem cert : Cert pk2_29_21_0_0 vx1 100541493386599716 := approve _ lg mn tickets _ success 57226864734026736 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_21_0_0 100541493386599716 ≤ 104329661543207783 := by decide +kernel
end pk2_29_21_0_0_v
namespace pk2_29_21_5_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1252789134921,54383887836,18903080819,0],
![1088464286650,156521471321,0,0],
vx0,
![0,0,0,1163389650],
vx0,
vx0,
vx0,
vx0,
![0,0,0,1776331459],
vx0,
vx0,
vx0,
![0,611428835282,0,0],
![11001641391495,0,146665073800,0],
![0,0,30962751827,0],
![30506618134902,475533952648,0,0],
![22856032845581,141090767994,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx71
  | some i => match i.val with
    | 1 => ![339162341194,51041093398,8669967058,546762934]
    | 3 => ![693339279800,59411799342,14014070182,259534836]
    | 4 => ![594651716800,55292408863,12524991524,305435323]
    | 5 => vx30
    | 7 => vx30
    | 9 => ![1389164622482,118408418862,20960835729,664290286]
    | 10 => vx30
    | 12 => ![1413776687451,118873306138,21332201082,651420038]
    | 13 => vx30
    | 15 => ![1501512156239,121048412675,22932212564,612627364]
    | 16 => ![1956567858451,135393373444,29522269769,489509317]
    | 17 => vx30
    | 18 => ![1383724224122,118305673662,20878747783,667135400]
    | 23 => vx71
    | 24 => vx71
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt2,rt0,rt433,rt424,rt358,rt359,rt360,rt3,rt1,(155334026,1703194),rt5,rt1,rt0,(249047965,1000687),rt0,(198255280,1300009),rt0,rt3,(70905385,3885945),(58823160,4710870),rt3,rt366,rt170,rt220] [rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt665,rt665,rt665,rt465,rt465,rt465,rt665,rt465,rt465,rt465,rt665,rt465,rt465,rt171,rt171,rt170,rt220],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt0,rt3,rt7,rt3,rt2,rt361,rt0,rt362,rt1,rt0,rt5,rt3,rt0,rt11,rt0,rt0,rt2,rt1,rt0,(83479745,3281970),(65575045,4209917),(264408179,943216),(163313045,1612020),rt848,rt849] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt666,rt666,rt666,rt466,rt466,rt466,rt666,rt466,rt466,rt466,rt666,rt466,rt466,rt850,rt850,rt848,rt849],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt1,rt1,rt3,rt427,rt1,rt363,rt364,rt365,rt0,rt0,rt0,rt3,rt1,rt3,rt1,rt0,rt5,rt2,rt0,(79976031,3427805),(63693702,4342326),rt3,(162197021,1624772),rt851,rt852] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt667,rt667,rt667,rt467,rt467,rt467,rt667,rt467,rt467,rt467,rt667,rt467,rt467,rt853,rt853,rt851,rt852],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt2,rt1,rt0,rt2,rt0,rt73,rt2,rt58,rt7,rt1,rt2,rt0,rt5,rt0,rt12,rt5,rt12,rt5,rt21,rt668,rt669,rt1,rt468,rt245,rt246] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt278,rt278,rt88,rt88,rt88,rt5,rt88,rt88,rt88,rt278,rt88,rt88,rt247,rt247,rt245,rt246],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt0,rt3,rt0,rt3,rt0,rt73,rt435,rt58,rt2,rt0,(198139943,1300964),rt3,rt1,rt1,rt1,rt1,rt1,rt0,rt0,rt668,rt669,rt0,rt468,rt245,rt246] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt278,rt278,rt278,rt88,rt88,rt88,rt278,rt88,rt88,rt88,rt278,rt88,rt88,rt247,rt247,rt245,rt246],
quote90 11937 118407637067 4840429991 169410302 1542348 0 0 0 0 0 0 [rt1,rt1,rt2,rt3,rt1,(211725552,1211581),rt1,(129387823,2063612),rt2,rt0,rt1,rt0,rt0,rt1,rt3,rt0,rt3,rt0,rt1,(93797404,2902929),(71115179,3874485),rt1,(166599484,1574466),rt854,rt855] [rt279,rt279,rt279,rt279,rt279,rt279,rt279,rt279,rt856,rt856,rt856,rt469,rt469,rt469,rt856,rt469,rt469,rt469,rt0,rt469,rt469,rt857,rt857,rt854,rt855],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt12,rt1,rt169,rt2,rt0,rt73,rt0,rt58,rt0,rt12,rt5,rt7,rt2,rt0,rt1,rt0,rt0,rt1,rt1,rt668,rt669,rt0,rt2,rt245,rt246] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt7,rt2,rt7,rt88,rt88,rt88,rt5,rt88,rt88,rt88,rt278,rt88,rt88,rt247,rt247,rt245,rt246],
quote90 11937 118872510904 4633610532 172411763 1514188 0 0 0 0 0 0 [rt0,rt11,rt0,rt796,rt1,rt516,rt1,rt517,rt0,rt0,(207398323,1236033),rt1,rt1,rt0,rt0,rt2,rt1,rt3,rt1,(94671205,2872646),(71584372,3848857),(270179634,922924),(166877812,1571286),rt858,rt859] [rt63,rt63,rt63,rt63,rt63,rt63,rt63,rt63,rt0,rt0,rt5,rt470,rt470,rt470,rt5,rt470,rt470,rt470,rt2,rt470,rt470,rt860,rt860,rt858,rt859],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt2,rt1,rt0,rt0,rt2,rt2,rt0,rt58,rt12,rt0,rt7,rt21,rt0,rt7,rt0,rt12,rt169,rt1,rt1,rt668,rt669,rt0,rt468,rt245,rt246] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt278,rt278,rt2,rt88,rt88,rt88,rt278,rt88,rt88,rt88,rt2,rt88,rt88,rt247,rt247,rt245,rt246],
quote90 11937 121047567149 4483997218 183111237 1425516 0 0 0 0 0 0 [rt7,rt3,rt5,rt0,rt0,rt0,rt0,(141556816,1880246),rt0,rt0,rt0,rt0,rt5,rt1,rt12,rt1,rt7,rt5,rt7,(98435938,2763293),(73256930,3757497),rt3,(167869983,1559948),rt861,rt862] [rt280,rt280,rt280,rt280,rt280,rt280,rt280,rt280,(183889790,1419064),rt0,(185111850,1408936),rt471,rt471,rt471,rt2,rt471,rt471,rt471,rt0,rt471,rt471,rt863,rt863,rt861,rt862],
quote90 11937 135392576966 974743156 238605832 1059691 0 0 0 0 0 0 [rt1,rt3,rt2,rt3,rt3,rt1,rt3,rt518,rt1,rt0,rt2,rt1,rt1,rt1,rt0,rt0,rt5,rt2,rt2,(113941955,2365027),(81931928,3345136),rt3,(173016042,1509180),rt864,rt865] [rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt64,(214271395,1197196),rt1,(214271395,1197196),rt472,rt472,rt472,rt1,rt472,rt472,rt472,(214271395,1197196),rt472,rt472,rt866,rt866,rt864,rt865],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt3,rt2,rt1,rt1,rt0,rt73,rt1,rt58,rt12,rt1,rt5,rt0,rt0,rt5,rt1,rt5,rt0,rt0,rt2,rt668,rt669,rt0,rt468,rt245,rt246] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt278,rt278,rt278,rt88,rt88,rt88,rt2,rt88,rt88,rt88,rt278,rt88,rt88,rt247,rt247,rt245,rt246],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt2,rt1,rt0,rt3,(286010200,867264),rt1,rt3,rt489,rt2,rt11,rt7,rt2,rt1,rt0,rt3,rt2,rt2,rt0,rt0,(93604256,2909623),(71011467,3880150),rt3,(166537962,1575169),rt867,rt868] [rt49,rt49,rt49,rt49,rt49,rt49,rt49,rt49,rt0,rt869,rt869,rt473,rt473,rt473,rt869,rt473,rt473,rt473,rt869,rt473,rt473,rt870,rt870,rt867,rt868],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt11,rt1,rt3,rt1,rt1,rt1,rt1,rt122,rt1,rt1,rt1,rt1,rt0,rt3,rt2,rt2,rt2,rt0,rt1,(100505194,2703271),(74716971,3677746),rt1,rt560,rt346,rt347] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt303,rt303,rt303,rt212,rt212,rt212,rt303,rt212,rt212,rt212,rt303,rt212,rt212,rt348,rt348,rt346,rt347],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt3,rt1,rt11,rt1,rt1,rt1,rt3,rt122,rt2,rt3,rt0,rt3,rt5,rt1,rt0,rt1,rt0,rt2,rt5,(100505194,2703271),(74716971,3677746),rt1,rt560,rt346,rt347] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt303,rt303,rt303,rt212,rt212,rt212,rt303,rt212,rt212,rt212,rt303,rt212,rt212,rt348,rt348,rt346,rt347],
quote90 11937 122988577743 2224356382 170456489 1530393 0 0 0 0 0 0 [rt1,rt3,rt1,rt1,rt3,rt231,rt1,rt122,rt0,rt0,rt0,rt1,rt5,rt1,rt2,rt1,rt0,rt1,rt2,(100505194,2703271),(74716971,3677746),rt0,rt560,rt346,rt347] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt303,rt303,rt303,rt212,rt212,rt212,rt303,rt212,rt212,rt212,rt303,rt212,rt212,rt348,rt348,rt346,rt347]]
private theorem success : checkAll pk2_29_21_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20967782222866868,39438777933804192,34794773893607712,47023444918743632,29627445935270108,43348132073844368,41555128603908560,49033490056681408⟩,⟨20967781743062812,36040597539886576,30370136079166592,41979099688932080,26766663693332840,39243691385004048,35304154108836420,44317329613449344⟩,⟨11991437388262730,28604550320256248,27051657595773208,34380269635049812,24632519000989960,32396497876137012,30474643487044924,36834646818547144⟩,⟨11991416865773738,26884926880245120,27051637073284216,33621673480425172,22833452609407084,31592837434992444,30474622964555932,36176310161744768⟩,⟨9525078481833884,24990427246133292,25682504301707376,32077250404234132,20663561777689760,29918589670876808,29350383767152256,34700850525447520⟩,⟨9525077945359144,24990426709658552,22451018601257936,30659885236139220,19397824503049580,29358570677044848,27026427897384252,33393885024658720⟩,⟨7069679040921497,22112324560865608,22450997052099188,29132204649547420,18517380676793584,27090056657001240,26674451786985016,31972220299380584⟩,⟨7069678281541629,22112323801485740,20528331541322112,28254718879082324,17563404781091040,26675244889610072,25227610005705456,31103013234234880⟩,⟨2102654062479906,21468328057488992,18605642413402400,27183896718404136,13394338928021488,25564212145800340,23056673007685308,29758615772084256⟩,⟨2102652809842162,19286279030765716,18605641160764656,26217331600414088,13394337675383744,24192957572849484,23056671755047564,29003466038950856⟩,⟨2102652646884706,19286278867808260,18605640997807200,26217331437456632,13394337512426288,24192957409892028,23056671592090108,29003465875993400⟩,⟨1842549146449065,17158760173254782,18387466847623596,25274909553918048,13394315397606204,22855963307766664,23056649477270024,28267173992690048⟩,⟨1842547213531817,17158758240337534,15629978631177260,22575849237347264,12538627075714350,22433946327848536,21015422982934864,27110260089713076⟩,⟨1842546795365621,9906791230381872,5892106894907657,16194437183022304,8260194712675141,15384756965597082,14620824779509430,19750966707993848⟩,⟨3010859098,5590384522767103,4440765478704926,10031146990612930,5618475108362110,11275910216543778,10059237576207938,15716672684389606⟩]
private theorem credit : claim92 pk2_29_21_5_0 mn introIndices startCap (flat92 50229534705547968) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_21_5_0 lg 50229534705547968 ≤ 91094498515666137 := by decide +kernel
theorem cert : Cert pk2_29_21_5_0 vx1 91094498515666137 := approve _ lg mn tickets _ success 50229534705547968 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_21_5_0 91094498515666137 ≤ 94700855412418836 := by decide +kernel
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
![1523900824038,139826850952,20468072689,0],
vx0,
vx0,
vx72,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,27067211276,144441918100,1977364520],
![11319351417995,638102752086,0,0],
vx69,
![30506618134902,454300098298,0,0],
![22856032845581,168123307926,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx16
  | some i => match i.val with
    | 1 => vx73
    | 3 => vx46
    | 4 => ![1437094570012,54016007586,19447693366,324504299]
    | 5 => vx6
    | 7 => vx6
    | 9 => ![2206070157595,144718737268,23136629234,659992670]
    | 10 => vx6
    | 12 => vx74
    | 13 => vx6
    | 15 => vx75
    | 16 => vx76
    | 17 => vx6
    | 18 => vx77
    | 23 => vx16
    | 24 => ![2701267335955,147375235750,25817768932,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,rt0,rt1,rt0,rt5,rt332,rt417,rt333,rt0,rt3,rt871,rt3,rt1,rt0,rt3,rt5,rt2,rt2,rt0,rt670,rt671,rt3,rt366,rt170,rt220] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt185,rt185,rt185,rt89,rt89,rt89,rt185,rt89,rt89,rt89,rt185,rt89,rt89,rt171,rt171,rt170,rt220],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt1,rt1,rt0,rt1,rt1,rt334,rt0,rt335,rt5,rt0,rt0,rt0,rt1,rt0,rt2,rt3,rt2,rt0,rt0,rt672,rt673,rt3,rt535,rt336,rt337] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt186,rt186,rt186,rt108,rt108,rt108,rt186,rt108,rt108,rt108,rt186,rt108,rt674,rt440,rt536,rt336,rt337],
quote90 11937 54015223549 8061614933 216278745 1185853 216278745 1185853 171511913 1521646 94698056 2871715 [rt11,rt3,rt11,rt3,rt0,(228965772,1114163),rt3,(139923513,1904857),rt1,rt0,(222348881,1151553),rt1,rt1,rt1,rt0,rt2,rt0,rt2,rt1,(101495695,2674540),(73696998,3733460),rt3,(171723901,1519889),(136023992,1963616),(139608659,1909601)] [rt474,rt474,rt474,rt474,rt474,rt474,rt474,rt474,rt675,rt675,rt675,rt512,rt512,rt512,rt675,rt512,rt512,rt512,rt675,rt512,(91855955,2970214),(119857816,2245650),(121775819,2208801),(136023992,1963616),(139608659,1909601)],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt7,rt2,rt1,rt1,rt1,rt0,rt1,rt33,rt5,rt5,rt0,rt2,rt2,rt1,rt7,rt12,rt12,rt12,rt12,rt187,rt188,rt0,rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt2,rt5,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt2,rt14,rt189,rt148,rt149,rt48,rt46],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt5,rt3,rt2,rt3,rt3,rt53,rt1,rt33,rt2,rt0,rt0,rt1,rt0,rt1,rt0,rt3,rt2,rt5,rt1,rt187,rt188,rt3,rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt37,rt37,rt37,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt37,rt14,rt189,rt148,rt149,rt48,rt46],
quote90 11937 144717940854 3880974943 196073055 1318094 0 0 0 0 0 0 [rt0,rt1,rt2,rt0,rt1,rt872,rt3,rt873,rt0,rt3,rt0,rt3,rt5,rt3,rt3,rt2,(286872999,864231),rt0,rt3,rt874,rt875,rt3,(170187296,1533469),rt876,rt877] [rt137,rt137,rt137,rt137,rt137,rt137,rt137,rt137,rt248,rt248,rt248,rt138,rt138,rt138,rt248,rt138,rt138,rt138,rt248,rt138,rt138,(120157504,2239892),(120686155,2229736),rt876,rt877],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt2,rt0,rt5,rt0,rt2,rt53,rt0,rt33,rt5,rt21,rt0,rt12,rt1,rt1,rt2,rt1,rt2,rt0,rt1,rt187,rt188,rt2,rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt37,rt5,rt2,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt5,rt14,rt189,rt148,rt149,rt48,rt46],
quote90 11937 144479554386 3660445050 192626884 1346654 0 0 0 0 0 0 [rt0,rt0,rt1,rt3,rt1,rt676,rt1,rt677,rt0,rt5,rt678,rt0,rt3,rt0,rt1,rt5,rt2,rt3,rt0,rt679,rt680,rt1,(169793926,1537964),rt561,rt562] [rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt190,rt190,rt190,rt91,rt91,rt91,rt190,rt91,rt91,rt91,rt190,rt91,rt91,(119897665,2244884),(120407202,2235095),rt561,rt562],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt5,rt0,rt2,rt33,rt5,rt0,rt5,rt12,rt0,rt21,rt0,rt7,rt12,rt0,rt2,rt187,rt188,rt2,rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt5,rt2,rt14,rt14,rt14,rt5,rt14,rt14,rt14,rt5,rt14,rt189,rt148,rt149,rt48,rt46],
quote90 11937 146202811352 3514604400 214098910 1198170 0 0 0 0 0 0 [rt5,rt0,rt7,rt5,rt1,rt5,rt2,rt418,rt1,rt0,rt2,rt2,rt12,rt1,rt5,rt2,rt7,rt12,rt12,(107604077,2516237),(73710592,3732717),rt3,rt0,rt338,rt339] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt322,rt322,rt322,rt213,rt213,rt213,rt322,rt213,rt213,rt213,rt322,rt213,rt213,rt541,rt542,rt338,rt339],
quote90 450 156047200201 411578 202924386 1261313 0 0 0 0 0 0 [rt3,rt0,rt0,rt3,rt11,rt3,rt11,rt270,rt1,rt0,(260859589,955692),rt1,rt1,rt0,rt2,rt3,rt1,rt2,rt1,rt681,rt682,rt1,rt543,rt340,rt341] [rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt219,rt219,rt219,rt109,rt109,rt109,rt0,rt109,rt109,rt109,rt219,rt109,rt683,rt443,rt544,rt340,rt341],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt1,rt1,rt0,rt2,rt1,rt53,rt1,rt33,rt7,rt0,rt2,rt1,rt0,rt1,rt0,rt0,rt1,rt0,rt0,rt187,rt188,rt1,rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt37,rt37,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt5,rt14,rt189,rt148,rt149,rt48,rt46],
quote90 11937 144567882405 4373997468 193903774 1336072 0 0 0 0 0 0 [rt1,rt3,rt0,rt3,rt1,rt1,(286008126,867272),rt684,rt3,rt11,rt5,rt3,rt0,rt1,rt3,rt3,rt2,rt2,rt1,rt685,rt686,rt1,(170097024,1534500),rt563,rt564] [rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt191,rt191,rt191,rt110,rt110,rt110,rt191,rt110,rt110,rt110,rt191,rt110,rt687,(119993941,2243035),(120622140,2230966),rt563,rt564],
quote90 11937 147431854901 945412196 219256805 1169025 0 0 0 0 0 0 [rt1,rt3,rt3,rt3,rt1,(261336417,954016),rt1,rt121,rt2,rt2,rt1,rt0,rt2,rt2,rt2,rt11,rt2,rt1,rt0,rt390,rt391,rt1,rt342,rt206,rt207] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt67,rt67,rt67,rt42,rt42,rt42,rt67,rt42,rt42,rt42,rt67,rt42,rt392,rt315,rt343,rt206,rt207],
quote90 0 147374452577 0 170456489 1530393 0 0 0 0 0 0 [rt1,rt3,rt1,rt1,rt3,rt1,rt817,rt271,rt1,rt1,rt5,rt0,rt2,rt1,rt1,rt3,rt0,rt5,rt0,rt688,rt689,rt3,rt547,rt344,rt345] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt192,rt192,rt192,rt111,rt111,rt111,rt192,rt111,rt111,rt111,rt192,rt111,rt690,rt548,rt549,rt344,rt345],
quote90 11937 147431854901 2908087761 219256805 1169025 0 0 0 0 0 0 [rt11,rt1,rt3,rt3,rt1,rt1,rt801,rt121,rt0,rt0,rt1,rt0,rt1,rt1,rt1,rt0,rt5,rt0,rt5,rt390,rt391,rt3,rt342,rt206,rt207] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt67,rt67,rt67,rt42,rt42,rt42,rt67,rt42,rt42,rt42,rt67,rt42,rt392,rt315,rt343,rt206,rt207]]
private theorem success : checkAll pk2_29_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨35638605779782312,54109601490719640,49465597450523152,61694268475659064,44298269492185544,58018955630759808,56225952160823992,63704313613596848⟩,⟨35638604800379848,50711420597203600,45040959136483616,56649922746249104,41437486750649872,53914514442321080,49974977166153448,58988152670766368⟩,⟨27672315562648716,38639186686440056,41722479033575872,49051091072852456,36995671943368808,46097588754115568,45145464924847576,51505468256349816⟩,⟨19831983008180224,37504010902919360,41507457295113248,48292507019132408,33354216505236604,45155452101243344,45145456503263176,50847143700452024⟩,⟨16780143018449222,35256092332360776,39536950676896904,46322762135743920,30556114946325452,42797346770536872,43610601744534104,49206242631889000⟩,⟨16780142896857462,35028350525811716,34985589023615612,44109428053475536,28990663469293208,41940385917334184,40316282076972768,47490936601145984⟩,⟨14057295810911866,31632374765030200,34985580153424236,42411485014050144,28051383785837544,38922906785661088,39906219894984688,45867715009703160⟩,⟨14057295657863170,31632374611981504,32369544457561496,41064096079873952,26885209634878372,38315362297559816,37919796830731672,44671654016251272⟩,⟨8178849436714971,29734804336274520,29753498842325168,39497122606291136,21837531067002004,36627252998593848,35103328803193048,42854081216978792⟩,⟨8178848602397007,27305963513273792,29753498008007204,38399248671808000,21837530232684040,34960804622688072,35103327968875084,41980756167023008⟩,⟨8178848457848035,27305963368724820,29753497863458232,38399248527259024,21837530088135068,34960804478139100,35103327824326112,41980756022474032⟩,⟨7171164885329870,24937835336803972,29753488820503080,37328813211642816,21804084483527964,33336009082135828,35103318781370960,41129255869271992⟩,⟨7171163145294526,24937833596768628,25989766424605536,31728837379524840,20720162773255724,32713920398001832,32375888245984776,39492103281584600⟩,⟨7078645320,17515588460593130,12635868160089698,24693006002481148,15300562460848006,23747578435979456,24013088418065108,29718314931470736⟩,⟨6954684752,6644778770438645,8086495307420015,14731267123173906,9639758320238820,16357386564669830,17726246672974082,24443874917405096⟩]
private theorem credit : claim92 pk2_29_24_0_0 mn introIndices startCap (flat92 64900365307865672) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_24_0_0 lg 64900365307865672 ≤ 109188318035080313 := by decide +kernel
theorem cert : Cert pk2_29_24_0_0 vx1 109188318035080313 := approve _ lg mn tickets _ success 64900365307865672 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_24_0_0 109188318035080313 ≤ 113125473378838324 := by decide +kernel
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
![1523900824038,139826850952,20468072689,0],
vx0,
vx0,
vx72,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,574511360835,4072065196,0],
![7423301407277,0,131471129908,2179782025],
![0,31487629149,13207736454,0],
![32558022747450,693133074145,18059561215,0],
vx13] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706974110945,147432668381,25872311401,531601037]
  | some i => match i.val with
    | 1 => ![339162344842,51041092743,8669967149,546762889]
    | 3 => vx46
    | 4 => ![1439923268122,52578385776,19735360649,354778694]
    | 5 => vx7
    | 7 => vx7
    | 9 => ![2206070157595,145123714145,23136629234,659992670]
    | 10 => vx7
    | 12 => ![2171285186017,144480360298,22729981199,671514828]
    | 13 => vx7
    | 15 => ![2342662323181,149844887873,25246875318,620333964]
    | 16 => ![3153358533277,161507167517,30138695560,452860732]
    | 17 => vx7
    | 18 => ![2198087592355,144568715837,22880653749,662636870]
    | 23 => ![2706974110945,151335939137,25872311834,531600714]
    | 24 => ![2701267335955,151205946065,25817768932,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,rt5,rt1,rt5,rt416,rt332,rt417,rt333,rt0,rt1,rt5,rt1,rt0,rt3,rt3,rt0,rt2,rt0,rt2,rt670,rt671,rt691,rt565,rt208,rt162] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt185,rt185,rt185,rt89,rt89,rt89,rt185,rt89,rt89,rt89,rt185,rt89,rt89,rt349,rt349,rt208,rt162],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt2,rt1,rt1,rt654,rt1,rt334,rt5,rt335,rt0,rt1,(187871973,1386061),rt0,rt0,rt1,rt1,rt3,rt0,rt2,rt0,rt672,rt673,(194424288,1331758),(120087142,2241244),rt316,rt317] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt186,rt186,rt186,rt108,rt108,rt108,rt186,rt108,rt108,rt108,rt186,rt108,rt674,(109897935,2461510),(111789053,2416391),rt316,rt317],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt3,rt1,rt3,rt3,rt3,(231871503,1097744),rt1,(141699238,1878100),rt2,rt5,rt1,rt5,rt2,rt1,rt0,rt1,rt1,rt2,rt1,(102172560,2654906),(73750924,3730514),(206744660,1239726),(127696881,2095045),rt566,rt567] [rt214,rt214,rt214,rt214,rt214,rt214,rt214,rt214,rt304,rt304,rt304,rt223,rt223,rt223,rt304,rt223,rt223,rt223,rt304,rt223,(91923168,2967885),(114355563,2355159),(118872956,2264571),rt566,rt567],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt2,rt2,rt0,rt0,rt2,rt2,rt0,rt33,rt5,rt0,rt1,rt2,rt21,rt1,rt5,rt5,rt12,rt7,rt12,rt187,rt188,rt2,rt393,rt98,rt85] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt37,rt37,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt37,rt14,rt189,rt394,rt395,rt98,rt85],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt0,rt3,rt0,(296001220,832137),rt3,rt53,rt1,rt33,rt0,rt1,rt0,rt3,rt0,rt11,rt1,rt5,rt0,rt0,rt1,rt187,rt188,(201238188,1275288),rt393,rt98,rt85] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt37,rt37,rt37,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt37,rt14,rt189,rt394,rt395,rt98,rt85],
quote90 11937 145122931528 3866206192 196073055 1318094 0 0 0 0 0 0 [rt0,rt3,rt0,rt3,rt3,rt872,rt1,rt873,rt0,rt3,rt5,rt1,rt1,rt3,rt3,rt0,rt3,rt2,rt3,rt874,rt875,(204205066,1254076),(126128288,2125181),rt878,rt879] [rt137,rt137,rt137,rt137,rt137,rt137,rt137,rt137,rt248,rt248,rt248,rt138,rt138,rt138,rt248,rt138,rt138,rt138,rt248,rt138,rt138,(114471438,2352394),(117412753,2292625),rt878,rt879],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt12,rt1,rt7,rt0,rt2,rt53,rt5,rt33,rt1,rt5,rt0,rt5,rt5,rt0,rt5,rt1,rt0,rt2,rt0,rt187,rt188,rt0,rt393,rt98,rt85] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt37,rt5,rt37,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt37,rt14,rt189,rt394,rt395,rt98,rt85],
quote90 11937 144479554386 3660445050 192626884 1346654 0 0 0 0 0 0 [rt2,rt3,rt1,rt3,rt1,rt676,rt3,rt677,rt2,rt1,rt678,rt1,rt1,rt1,rt5,rt0,rt2,rt3,rt5,rt679,rt680,rt0,(125734918,2132739),rt880,rt881] [rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt190,rt190,rt190,rt91,rt91,rt91,rt190,rt91,rt91,rt91,rt190,rt91,rt91,(114211599,2358594),(117046565,2299660),rt880,rt881],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt0,rt53,rt1,rt33,rt12,rt0,rt7,rt2,rt0,rt2,rt5,rt5,rt7,rt1,rt2,rt187,rt188,rt2,rt393,rt98,rt85] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt5,rt12,rt14,rt14,rt14,rt5,rt14,rt14,rt14,rt12,rt14,rt189,rt394,rt395,rt98,rt85],
quote90 11937 149844057904 3374283828 213956500 1198975 0 0 0 0 0 0 [rt21,rt1,rt5,rt2,rt5,rt0,rt0,(155844857,1697357),rt0,rt0,rt1,rt0,rt7,rt5,rt12,rt5,rt5,rt7,rt5,(107564537,2517180),(73710597,3732717),(206705930,1239945),(127672959,2095505),rt882,rt883] [rt281,rt281,rt281,rt281,rt281,rt281,rt281,rt281,rt475,rt475,rt475,rt282,rt282,rt282,rt2,rt282,rt282,rt282,rt475,rt282,rt282,(115819838,2323228),(118850687,2264999),rt882,rt883],
quote90 0 161506298402 0 202924386 1261313 0 0 0 0 0 0 [rt3,rt3,rt2,rt1,rt3,rt3,rt11,rt270,rt1,rt2,rt3,rt1,rt7,rt1,rt0,rt3,rt1,rt2,rt2,rt681,rt682,rt1,(136840827,1951308),rt446,rt447] [rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt219,rt219,rt219,rt109,rt109,rt109,rt219,rt109,rt109,rt109,rt219,rt109,rt683,(118945601,2263176),(127385050,2101036),rt446,rt447],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt0,rt2,rt0,rt1,rt5,rt53,rt0,rt33,rt2,rt1,rt7,rt5,rt1,rt0,rt5,rt5,rt0,rt0,rt0,rt187,rt188,rt0,rt393,rt98,rt85] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt37,rt37,rt5,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt37,rt14,rt189,rt394,rt395,rt98,rt85],
quote90 11937 144567882405 4373997468 193903774 1336072 0 0 0 0 0 0 [rt5,rt1,rt2,rt3,rt1,(231117653,1102004),rt3,rt684,rt3,rt11,rt0,rt1,rt1,rt1,rt3,rt11,rt0,rt0,rt5,rt685,rt686,(204058912,1254902),(126038015,2126916),rt884,rt885] [rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt191,rt191,rt191,rt110,rt110,rt110,rt191,rt110,rt110,rt110,rt191,rt110,rt687,(114302713,2356420),(117328718,2294239),rt884,rt885],
quote90 11937 151335115688 730276520 219256805 1169025 0 0 0 0 0 0 [rt0,rt3,rt1,rt3,rt3,rt3,rt1,rt121,rt0,rt0,rt1,rt1,rt2,rt5,rt0,rt1,rt2,rt1,rt2,rt390,rt391,rt1,rt886,rt276,rt277] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt67,rt67,rt67,rt42,rt42,rt42,rt67,rt42,rt42,rt42,rt67,rt42,rt392,(116219478,2315550),rt887,rt276,rt277],
quote90 0 151205085044 0 218794581 1171637 0 0 0 0 0 0 [rt3,rt3,rt1,rt3,rt3,rt3,rt3,rt271,rt1,rt0,rt1,rt0,rt2,rt2,rt1,rt1,rt0,rt0,rt0,rt688,rt689,(213271622,1202845),(131728292,2028345),rt448,rt449] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt192,rt192,rt192,rt111,rt111,rt111,rt192,rt111,rt111,rt111,rt192,rt111,rt690,(116184626,2316220),(122625794,2192471),rt448,rt449],
quote90 11937 147431854901 2908087761 202924386 1261313 0 0 0 0 0 0 [rt3,rt1,rt1,rt3,rt3,rt1,rt1,rt121,rt0,rt0,rt888,rt1,rt5,rt0,rt0,rt5,rt2,rt0,rt1,rt390,rt391,(213376106,1202254),rt886,rt276,rt277] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt67,rt67,rt67,rt42,rt42,rt42,rt67,rt42,rt42,rt42,rt67,rt42,rt392,rt7,rt887,rt276,rt277]]
private theorem success : checkAll pk2_29_24_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨35638582719838408,54109578430775744,49465574390579248,61694245415715168,44298246432241648,58018932570815904,56225929100880088,63704290553652944⟩,⟨35638581740435952,50711397537259712,45040936076539720,56649899686305208,41437463690705976,53914491382377184,49974954106209552,58988129610822472⟩,⟨19831969437711940,39544407598184176,41722457041523176,49051069080799768,37037691386271384,46092712662919320,45145442932794888,51505446264297128⟩,⟨19831965202264436,37503993097003576,41507439489197464,48292489213216616,33354198699320816,45155434295327560,45145438697347384,50847125894536240⟩,⟨16780129663643842,35256078977555404,39536937322091520,46322748780938544,30556101591520072,42797333415731504,43610588389728728,49206229277083624⟩,⟨16780129542052074,35028337171006344,34985575668810224,44109414698670152,28990650114487820,41940372562528816,40316268722167384,47490923246340592⟩,⟨14057286848222776,31632365802341128,34985571190735152,42411476051361048,28051374823148460,38922897822972016,39906210932295608,45867706047014080⟩,⟨14057286617010984,31632365571129336,32369535416709312,41064087039021768,26885200594026196,38315353256707656,37919787789879488,44671644975399088⟩,⟨8178845382197434,29734800281757000,29753494787807632,39497118551773608,21837527012484464,36627248944076336,35103324748675512,42854077162461264⟩,⟨8178844267698386,27305959178575184,29753493673308584,38399244337109384,21837525897985416,34960800287989464,35103323634176464,41980751832324384⟩,⟨8178844055623330,27305958966500128,29753493461233528,38399244125034328,21837525685910360,34960800075914408,35103323422101408,41980751620249328⟩,⟨7171164988654566,24937835440128676,29753488923827776,37328813314967520,21804084586852660,33336009185460536,35103318884695656,41129255972596688⟩,⟨7171159682495870,24937830133969980,25989762961806876,31728833916726188,20720159310457068,32713916935203180,32375884783186120,39492099818785944⟩,⟨7171159221272622,12368378743109706,18462321188859228,24693002539682488,15300558998049340,23747574973180796,24013084955266440,29718311468672072⟩,⟨3491886088,6644775307639981,8086491844621351,14731263660375242,9639754857440156,16357383101871166,17726243210175418,24443871454606432⟩]
private theorem credit : claim92 pk2_29_24_16_0 mn introIndices startCap (flat92 64900334965513784) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_24_16_0 lg 64900334965513784 ≤ 108555056715473143 := by decide +kernel
theorem cert : Cert pk2_29_24_16_0 vx1 108555056715473143 := approve _ lg mn tickets _ success 64900334965513784 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_24_16_0 108555056715473143 ≤ 112492212059231154 := by decide +kernel
end pk2_29_24_16_0_v
namespace pk2_29_24_24_0_v
private def lg : Ledger := ⟨vx1,vx31,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![679720457806,12050493234,6496524718,0],
![0,92247002063,11172860838,0],
vx0,
vx32,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,584002870804,11147648797,2345437927],
![7026418536881,0,113169943012,0],
![0,14263116803,45339698830,0],
![33804119729130,736395432178,0,0],
vx13] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706974002737,147432658804,25872311742,531600808]
  | some i => match i.val with
    | 1 => vx78
    | 3 => vx79
    | 4 => ![1441854820666,51596681600,19931799226,385046874]
    | 5 => vx33
    | 7 => vx33
    | 9 => ![2194047133173,147487337061,24474625742,663975242]
    | 10 => vx33
    | 12 => ![2136767919226,148755285992,25650400082,682948394]
    | 13 => vx33
    | 15 => ![2342662247432,148253501148,25263679832,620333964]
    | 16 => ![3153358730432,156400769668,30138694911,452860732]
    | 17 => vx33
    | 18 => ![2203648631601,145750196075,22539082826,660794744]
    | 23 => ![2706974002737,149043248444,25872311742,531600808]
    | 24 => ![2701267305849,148972475667,25817769024,532902888]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(236835562,1069694),rt2,rt0,rt0,rt692,rt693,(148022212,1786745),rt694,rt0,rt0,rt695,rt0,rt1,rt1,rt0,rt2,rt0,rt0,rt1,rt696,rt697,rt889,rt890,rt208,rt162] [rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt193,rt193,rt193,rt94,rt94,rt94,rt193,rt94,rt94,rt94,rt193,rt94,rt94,rt476,rt476,rt208,rt162],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt0,rt3,rt2,(241378531,1044024),rt1,rt698,rt0,rt699,rt0,rt0,(173197757,1507675),rt0,rt1,rt2,rt1,rt3,rt1,rt1,rt1,rt700,rt701,(171609521,1520837),(105995485,2554615),rt316,rt317] [rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt194,rt194,rt194,rt112,rt112,rt112,rt194,rt112,rt112,rt112,rt194,rt112,rt702,rt568,rt568,rt316,rt317],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt3,rt1,rt1,rt3,rt3,(233369764,1089278),rt1,(142614841,1864303),rt0,rt0,(210170057,1220371),rt2,rt1,rt2,rt0,rt1,rt7,rt1,rt0,(95936420,2835795),(57598673,4814859),(183965259,1418438),(113627069,2372540),rt891,rt892] [rt283,rt283,rt283,rt283,rt283,rt283,rt283,rt283,rt396,rt396,rt396,rt319,rt319,rt319,rt396,rt319,rt319,rt319,rt396,rt319,(94454045,2880172),(105489133,2566696),(105775376,2559866),rt891,rt892],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt12,rt1,rt1,rt0,rt0,rt2,rt0,rt33,rt21,rt1,rt0,rt5,rt2,rt1,rt7,rt169,rt2,rt7,rt21,rt195,rt196,rt513,rt305,rt151,rt164] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt22,rt22,rt22,rt15,rt15,rt15,rt22,rt15,rt15,rt15,rt22,rt15,rt197,rt152,rt152,rt151,rt164],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt1,rt1,rt0,rt3,rt1,rt53,rt1,rt33,rt2,rt0,rt0,rt3,rt0,rt11,rt0,rt2,rt1,rt2,rt0,rt195,rt196,rt513,rt305,rt151,rt164] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt22,rt22,rt22,rt15,rt15,rt15,rt22,rt15,rt15,rt15,rt22,rt15,rt197,rt152,rt152,rt151,rt164],
quote90 11937 147486542085 3780012657 207412012 1235955 0 0 0 0 0 0 [rt1,rt1,rt0,rt3,rt0,(247218380,1011025),rt1,(151077885,1751828),rt0,rt3,rt2,rt3,rt0,rt3,rt1,rt1,rt1,rt5,rt3,(99162333,2742222),(54784341,5068696),(181262330,1440839),(111957591,2412370),rt569,rt570] [rt215,rt215,rt215,rt215,rt215,rt215,rt215,rt215,rt306,rt306,rt306,rt224,rt224,rt224,rt306,rt224,rt224,rt224,rt306,rt224,(89838921,3040119),rt571,rt571,rt569,rt570],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt12,rt0,rt5,rt0,rt1,rt53,rt2,rt33,rt0,rt7,rt0,rt5,rt2,rt0,rt1,rt0,rt2,rt2,rt1,rt195,rt196,rt0,rt305,rt151,rt164] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt22,rt22,rt22,rt15,rt15,rt15,rt22,rt15,rt15,rt15,rt22,rt15,rt197,rt152,rt152,rt151,rt164],
quote90 11937 148754497309 3497980887 217376200 1179651 0 0 0 0 0 0 [rt0,rt3,rt11,rt3,rt1,rt1,rt1,rt703,rt1,rt5,rt1,rt0,rt3,rt0,rt0,rt1,rt5,rt3,rt0,rt704,rt705,(180213608,1449530),(111309843,2427824),rt572,rt573] [rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt198,rt198,rt198,rt97,rt97,rt97,rt198,rt97,rt97,rt97,rt198,rt97,rt97,rt574,rt574,rt572,rt573],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,rt0,rt0,rt0,rt33,rt21,rt2,rt5,rt21,rt0,rt12,rt0,rt12,rt7,rt0,rt3,rt195,rt196,rt513,rt305,rt151,rt164] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt22,rt22,rt21,rt15,rt15,rt15,rt7,rt15,rt15,rt15,rt22,rt15,rt197,rt152,rt152,rt151,rt164],
quote90 11937 148252713015 3435608548 202924386 1261313 0 0 0 0 0 0 [rt5,rt2,rt5,rt1,rt2,rt5,rt5,rt418,rt0,rt0,rt2,rt0,rt2,rt0,rt7,rt1,rt7,rt2,rt21,rt706,rt707,(183983320,1418288),(113638225,2372273),rt575,rt576] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt199,rt199,rt199,rt113,rt113,rt113,rt199,rt113,rt113,rt113,rt199,rt113,rt708,rt577,rt577,rt575,rt576],
quote90 0 156399894452 0 250671290 991514 0 0 0 0 0 0 [rt3,rt3,rt0,rt3,rt3,rt3,rt1,rt270,rt0,rt1,rt1,rt1,rt5,rt2,rt1,rt11,rt0,rt0,rt1,rt709,rt710,(198826347,1295276),(122806095,2189007),rt578,rt579] [rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt200,rt200,rt200,rt114,rt114,rt114,rt200,rt114,rt114,rt114,rt200,rt114,rt711,(109984393,2459447),(114320126,2356005),rt578,rt579],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt0,rt1,rt2,rt1,rt2,rt53,rt2,rt33,rt5,rt1,rt2,rt1,rt1,rt2,rt0,rt2,rt2,rt2,rt0,rt195,rt196,rt2,rt305,rt151,rt164] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt22,rt22,rt22,rt15,rt15,rt15,rt22,rt15,rt15,rt15,rt22,rt15,rt197,rt152,rt152,rt151,rt164],
quote90 11937 145749390969 4334771581 191009106 1360062 0 0 0 0 0 0 [rt0,rt3,rt2,rt3,rt1,(227667441,1121500),rt1,(139130089,1916812),rt11,rt11,rt0,rt3,rt2,rt3,rt3,rt0,rt2,rt0,rt2,(94608114,2874832),(54967382,5050768),rt0,(112066172,2409780),rt580,rt581] [rt216,rt216,rt216,rt216,rt216,rt216,rt216,rt216,rt307,rt307,rt307,rt225,rt225,rt225,rt307,rt225,rt225,rt225,rt307,rt225,(90139084,3029716),rt582,rt582,rt580,rt581],
quote90 11937 149042435919 856641946 219256805 1169025 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt3,rt1,rt3,rt121,rt1,rt0,rt514,rt0,rt0,rt1,rt0,rt1,rt1,rt2,rt2,rt397,rt398,rt583,rt584,rt350,rt351] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt59,rt59,rt59,rt115,rt115,rt115,rt59,rt115,rt115,rt115,rt59,rt115,rt399,rt585,rt586,rt350,rt351],
quote90 0 148971665069 0 202924386 1261313 0 0 0 0 0 0 [rt3,rt11,rt3,rt11,rt3,rt656,rt0,rt271,rt3,rt1,rt2,rt1,rt2,rt0,rt0,rt3,rt0,rt0,rt2,rt712,rt713,(190549017,1363875),(117693561,2287230),rt587,rt588] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt201,rt201,rt201,rt116,rt116,rt116,rt201,rt116,rt116,rt116,rt201,rt116,rt714,(107223418,2525319),(109560870,2469552),rt587,rt588],
quote90 11937 147431854901 2908087761 219256805 1169025 0 0 0 0 0 0 [rt1,rt1,rt3,rt3,rt1,rt3,rt3,rt121,rt0,rt0,rt514,rt1,rt1,rt1,rt2,rt2,rt1,rt2,rt2,rt397,rt398,rt583,rt584,rt350,rt351] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt59,rt59,rt59,rt117,rt117,rt117,rt59,rt117,rt117,rt117,rt59,rt117,rt399,rt585,rt586,rt350,rt351]]
private theorem success : checkAll pk2_29_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨35638578397529000,54109574108466328,49465570068269840,61694241093405752,44298242109932232,58018928248506496,56225924778570680,63704286231343536⟩,⟨35638577429527688,50711393226351440,45040931765631456,56649895375396944,41437459379797712,53914487071468920,49974949795301288,58988125299914208⟩,⟨27455740693696724,38664163108532016,41722452778173808,49051064817450392,37066395826989456,46089393695969200,45145438669445512,51505442000947752⟩,⟨19831961301166952,37503989195906088,41507435588099976,48292485312119136,33354194798223332,45155430394230072,45145434796249904,50847121993438752⟩,⟨16780126167813398,35256075481724952,39536933826261080,46322745285108096,30556098095689628,42797329919901048,43610584893898272,49206225781253176⟩,⟨16780123872595606,35028331501549860,34985569999353756,44109409029213680,28990644445031352,41940366893072328,40316263052710912,47490917576884128⟩,⟨14057281503975754,31632360458094088,34985565846488124,42411470707114032,28051369478901432,38922892478724976,39906205588048576,45867700702767048⟩,⟨14057281352663442,31632360306781776,32369530152361768,41064081774674224,26885195329678644,38315347992360088,37919782525531944,44671639711051544⟩,⟨8178840360255393,29734795259814936,29753489765865584,39497113529831560,21837521990542420,36627243922134264,35103319726733464,42854072140519208⟩,⟨8178839568598401,27305954479475180,29753488974208592,38399239638009384,21837521198885428,34960795588889460,35103318935076472,41980747133224392⟩,⟨8178839285654177,27305954196530956,29753488691264368,38399239355065160,21837520915941204,34960795305945236,35103318652132248,41980746850280168⟩,⟨7171160679995918,24937831131470020,29753484615169128,37328809006308872,21804080278194012,33336004876801876,35103314576037008,41129251663938040⟩,⟨7171158207758638,24937828659232740,25989761487069648,31728832441988964,20720157835719836,32713915460465944,32375883308448888,39492098344048712⟩,⟨7171157968553398,12368377490390218,18462319936140004,24693001286963260,15300557745330118,23747573720461568,24013083702547220,29718310215952848⟩,⟨2249215880,6644774064969773,8086490601951143,14731262417705034,9639753614769948,16357381859200958,17726241967505210,24443870211936224⟩]
private theorem credit : claim92 pk2_29_24_24_0 mn introIndices startCap (flat92 64900335108089808) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_24_24_0 lg 64900335108089808 ≤ 106666622351685504 := by decide +kernel
theorem cert : Cert pk2_29_24_24_0 vx1 106666622351685504 := approve _ lg mn tickets _ success 64900335108089808 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_24_24_0 106666622351685504 ≤ 110603777695443515 := by decide +kernel
end pk2_29_24_24_0_v
namespace pk2_29_24_8_0_v
private def lg : Ledger := ⟨vx1,vx31,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx47,
![0,0,6478156870,0],
![0,0,4694703969,0],
vx32,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,169979526249,11147648797,2048799359],
![11031341591429,514586764195,165491706236,0],
vx0,
![31297819838112,481469939999,0,0],
![22909134300221,168625189342,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706973995873,147432658804,25872311412,531600714]
  | some i => match i.val with
    | 1 => ![339162358798,51041128462,8669967114,546763225]
    | 3 => ![767009209252,58285707578,12759173039,270022592]
    | 4 => ![1439923268122,52578385776,19735360614,354778694]
    | 5 => vx34
    | 7 => vx34
    | 9 => ![2194313509803,147460737057,24444981987,669398136]
    | 10 => vx34
    | 12 => ![2136767942187,148755285993,25650400081,686628786]
    | 13 => vx34
    | 15 => ![2342662247432,148253501149,25263679831,624978741]
    | 16 => ![3153358730432,155025992846,30138694910,452860732]
    | 17 => vx34
    | 18 => ![2204232162432,145718016426,22503246608,666429331]
    | 23 => ![2706973995873,149043248445,25872311412,531600714]
    | 24 => ![2701267308723,148972475668,25817769024,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt5,(190996409,1360167),rt1,rt0,rt692,rt693,rt5,rt694,rt5,rt3,rt695,rt1,rt0,rt1,(243893898,1029810),rt0,rt0,rt2,rt2,rt696,rt697,(237102148,1068188),rt589,rt202,rt145] [rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt193,rt193,rt193,rt94,rt94,rt94,rt193,rt94,rt94,rt94,rt193,rt94,rt94,rt352,rt352,rt202,rt145],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt0,rt3,rt0,(241378531,1044024),rt2,rt698,rt5,rt699,rt0,rt2,rt0,rt2,rt0,rt0,rt2,rt3,rt0,rt0,rt0,rt700,rt701,(244935586,1023924),(151285699,1749454),rt893,rt894] [rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt194,rt194,rt194,rt112,rt112,rt112,rt194,rt112,rt112,rt112,rt194,rt112,rt702,rt895,rt895,rt893,rt894],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt3,rt3,rt11,rt3,(313796863,769568),rt0,rt3,(141402258,1882575),rt1,rt2,(209157487,1226092),rt0,rt2,rt1,rt1,rt0,rt0,rt5,rt0,(95474212,2849202),(57561849,4818109),rt3,(158895439,1662499),rt896,rt897] [rt217,rt217,rt217,rt217,rt217,rt217,rt217,rt217,rt308,rt308,rt308,rt226,rt226,rt226,rt308,rt226,rt226,rt226,rt308,rt226,(94393659,2882265),rt898,rt898,rt896,rt897],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt7,rt1,rt0,rt0,rt5,rt2,rt5,rt33,rt7,rt0,rt0,rt0,rt5,rt2,rt5,rt12,rt5,rt5,rt7,rt195,rt196,rt1,rt400,rt249,rt250] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt22,rt22,rt22,rt15,rt15,rt15,rt22,rt15,rt15,rt15,rt22,rt15,rt197,rt251,rt251,rt249,rt250],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt2,rt3,rt1,rt0,rt3,rt53,rt367,rt33,rt2,rt2,rt5,rt1,rt2,rt3,rt0,rt5,rt1,rt0,rt0,rt195,rt196,rt1,rt400,rt249,rt250] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt22,rt22,rt22,rt15,rt15,rt15,rt22,rt15,rt15,rt15,rt22,rt15,rt197,rt251,rt251,rt249,rt250],
quote90 11937 147459936734 3780982872 207160793 1237375 0 0 0 0 0 0 [rt1,rt3,rt5,rt11,rt3,rt1,rt3,(150894898,1753919),rt0,rt3,rt2,rt3,rt0,rt3,rt11,rt0,rt1,rt0,rt3,(99092583,2744246),(54789419,5068198),(254593272,977724),(157250818,1681291),rt899,rt900] [rt284,rt284,rt284,rt284,rt284,rt284,rt284,rt284,rt401,rt401,rt401,rt320,rt320,rt320,rt401,rt320,rt320,rt320,rt401,rt320,(89847248,3039830),rt901,rt901,rt899,rt900],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt0,rt0,rt21,rt1,rt2,rt53,rt1,rt33,rt0,rt21,rt0,rt12,rt0,rt2,rt0,rt1,rt2,rt0,rt2,rt195,rt196,rt2,rt400,rt249,rt250] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt22,rt22,rt22,rt15,rt15,rt15,rt22,rt15,rt15,rt15,rt22,rt15,rt197,rt251,rt251,rt249,rt250],
quote90 11937 148754497309 3497980887 217376200 1179651 0 0 0 0 0 0 [rt0,rt1,rt11,rt1,rt5,rt3,rt1,rt703,rt1,rt2,(223297826,1146191),rt3,rt1,rt0,rt0,rt1,rt3,rt1,rt0,rt704,rt705,rt1,(156600057,1688728),rt902,rt903] [rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt198,rt198,rt198,rt97,rt97,rt97,rt198,rt97,rt97,rt97,rt198,rt97,rt97,rt904,rt904,rt902,rt903],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt2,rt53,rt2,rt33,rt5,rt0,rt5,rt0,rt1,rt21,rt1,rt7,rt2,rt0,rt2,rt195,rt196,rt1,rt400,rt249,rt250] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt22,rt21,rt22,rt15,rt15,rt15,rt22,rt15,rt15,rt15,rt22,rt15,rt197,rt251,rt251,rt249,rt250],
quote90 11937 148252713015 3435608548 214098910 1198170 0 0 0 0 0 0 [rt7,rt0,rt5,rt5,rt0,rt0,rt5,rt2,rt0,rt1,rt2,rt1,rt5,rt1,rt5,rt1,rt2,rt5,rt7,rt706,rt707,rt3,(158928439,1662122),rt905,rt906] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt199,rt199,rt199,rt113,rt113,rt113,rt199,rt113,rt113,rt113,rt199,rt113,rt708,rt907,rt907,rt905,rt906],
quote90 1758 155025191008 6040582 250671290 991514 0 0 0 0 0 0 [rt1,rt3,rt2,rt3,rt3,(304431199,802497),rt3,rt270,rt3,rt0,rt908,rt2,rt2,rt0,rt0,rt3,rt1,rt0,rt2,rt709,rt710,rt1,(168096309,1557362),rt909,rt910] [rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt200,rt200,rt200,rt114,rt114,rt114,rt200,rt114,rt114,rt114,rt200,rt114,rt711,rt911,rt911,rt909,rt910],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,rt1,rt0,rt0,rt33,rt12,rt1,rt7,rt0,rt2,rt5,rt0,rt5,rt5,rt1,rt2,rt195,rt196,rt0,rt400,rt249,rt250] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt22,rt22,rt22,rt15,rt15,rt15,rt22,rt15,rt15,rt15,rt22,rt15,rt197,rt251,rt251,rt249,rt250],
quote90 11937 145717227924 4335839389 190705409 1362579 0 0 0 0 0 0 [rt2,rt11,rt1,rt3,rt3,(227305459,1123545),rt3,(138908878,1920146),rt3,rt3,rt2,rt3,rt1,rt3,rt11,rt11,rt0,rt2,rt0,(94523794,2877755),(54978505,5049679),rt3,(157362985,1680010),rt912,rt913] [rt285,rt285,rt285,rt285,rt285,rt285,rt285,rt285,rt402,rt402,rt402,rt321,rt321,rt321,rt402,rt321,rt321,rt321,rt402,rt321,(90157323,3029084),rt914,rt914,rt912,rt913],
quote90 11937 149042435919 856641946 219256805 1169025 0 0 0 0 0 0 [rt1,rt3,rt3,rt1,rt1,rt3,rt1,rt121,rt2,rt5,rt1,rt2,rt2,rt0,rt1,rt3,rt1,rt2,rt0,rt397,rt398,rt0,rt915,rt477,rt478] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt59,rt59,rt59,rt115,rt115,rt115,rt59,rt115,rt115,rt115,rt59,rt115,rt399,rt479,rt479,rt477,rt478],
quote90 0 148971665069 0 202924386 1261313 0 0 0 0 0 0 [rt3,rt3,rt0,rt1,rt3,rt1,rt3,rt271,rt0,rt1,rt2,rt0,rt0,rt2,rt1,rt1,rt1,rt0,rt1,rt712,rt713,rt3,(162983775,1615782),rt916,rt917] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt201,rt201,rt201,rt116,rt116,rt116,rt201,rt116,rt116,rt116,rt201,rt116,rt714,rt918,rt918,rt916,rt917],
quote90 11937 147431854901 2908087761 219256805 1169025 0 0 0 0 0 0 [rt3,rt3,rt1,rt11,rt1,rt1,rt3,rt121,rt5,rt1,rt514,rt2,rt2,rt1,rt0,rt1,rt1,rt2,rt0,rt397,rt398,rt1,rt915,rt477,rt478] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt59,rt59,rt59,rt117,rt117,rt117,rt59,rt117,rt117,rt117,rt59,rt117,rt399,rt479,rt479,rt477,rt478]]
private theorem success : checkAll pk2_29_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨35638599736656496,54109595447593832,49465591407397336,61694262432533256,44298263449059736,58018949587633992,56225946117698176,63704307570471032⟩,⟨35638598768990520,50711414565814280,45040953105094288,56649916714859776,41437480719260544,53914508410931752,49974971134764120,58988146639377040⟩,⟨19831986469378700,39544424629850936,41722474073189936,49051086112466528,37037708417938152,46092729694586080,45145459964461648,51505463295963888⟩,⟨19831979203303884,37504007098043024,41507453490236912,48292503214256064,33354212700360264,45155448296367008,45145452698386832,50847139895575688⟩,⟨16780140485588810,35256089799500364,39536948144036488,46322759602883512,30556112413465040,42797344237676464,43610599211673688,49206240099028592⟩,⟨16780137378400458,35028345007354724,34985583505158608,44109422535018528,28990657950836204,41940380398877192,40316276558515768,47490931082688992⟩,⟨14057291378236700,31632370332355032,34985575720749064,42411480581374960,28051379353162372,38922902352985928,39906215462309520,45867710577027992⟩,⟨14057291158352244,31632370112470576,32369539958050564,41064091580363016,26885205135367444,38315357798048888,37919792331220712,44671649516740336⟩,⟨8178845886987154,29734800786546708,29753495292597344,39497119056563312,21837527517274180,36627249448866032,35103325253465196,42854077667250976⟩,⟨8178845095330214,27305960006207000,29753494500940404,38399245164741192,21837526725617240,34960801115621280,35103324461808256,41980752659956200⟩,⟨8178844812490022,27305959723366808,29753494218100212,38399244881901000,21837526442777048,34960800832781088,35103324178968064,41980752377116008⟩,⟨7171162643624534,24937833095098648,29753486578797748,37328810969937488,21804082241822628,33336006840430504,35103316539665600,41129253627566656⟩,⟨7171158038833802,24937828490307916,25989761318144816,31728832273064092,20720157666795000,32713915291541112,32375883139524036,39492098175123872⟩,⟨4998404587119502,17515583629036412,10136662158517336,24693001170924220,15300557629291080,23747573604422536,24013083586508176,29718310099913804⟩,⟨1930668160,6644773746422053,8086490283403423,14731262099157314,9639753296222228,16357381540653238,17726241648957490,24443869893388504⟩]
private theorem credit : claim92 pk2_29_24_8_0 mn introIndices startCap (flat92 64900362019356664) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_24_8_0 lg 64900362019356664 ≤ 107001914713315850 := by decide +kernel
theorem cert : Cert pk2_29_24_8_0 vx1 107001914713315850 := approve _ lg mn tickets _ success 64900362019356664 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_24_8_0 107001914713315850 ≤ 110939070057073861 := by decide +kernel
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
![1523900824038,33418894058,14564898344,0],
![0,106407956894,5903174345,0],
vx0,
vx72,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,27067211276,4072065196,1977364520],
![11319351417995,638102752086,140369852904,0],
vx69,
![30506618134902,622423406224,0,0],
vx15] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx16
  | some i => match i.val with
    | 1 => vx73
    | 3 => vx46
    | 4 => ![1439923268122,52578385776,19735360649,354778694]
    | 5 => vx7
    | 7 => vx7
    | 9 => ![2200961660587,144683740463,23705125274,661684732]
    | 10 => vx7
    | 12 => vx74
    | 13 => vx7
    | 15 => vx75
    | 16 => vx76
    | 17 => vx7
    | 18 => vx77
    | 23 => vx16
    | 24 => ![2701267335955,147375235750,25817768966,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt0,rt5,rt2,rt2,rt332,rt417,rt333,rt1,(326848076,723681),rt871,rt1,rt3,rt1,rt3,rt1,rt0,rt0,rt0,rt670,rt671,rt3,rt366,rt170,rt220] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt185,rt185,rt185,rt89,rt89,rt89,rt185,rt89,rt89,rt89,rt185,rt89,rt89,rt171,rt171,rt170,rt220],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt1,rt3,rt1,rt1,rt1,rt334,rt2,rt335,rt3,rt0,(187871973,1386061),rt1,rt0,rt0,rt0,rt3,rt0,rt1,rt0,rt672,rt673,rt3,rt535,rt336,rt337] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt186,rt186,rt186,rt108,rt108,rt108,rt186,rt108,rt108,rt108,rt186,rt108,rt674,rt440,rt536,rt336,rt337],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt1,rt3,rt3,rt11,rt3,rt1,rt3,(141699238,1878100),rt1,rt0,(223831703,1143174),rt0,rt1,rt2,rt0,rt1,rt1,rt0,rt0,(102172560,2654906),(73750924,3730514),rt1,(171755890,1519624),(136032413,1963489),(139614420,1909514)] [rt214,rt214,rt214,rt214,rt214,rt214,rt214,rt214,rt304,rt304,rt304,rt223,rt223,rt223,rt304,rt223,rt223,rt223,rt304,rt223,(91923168,2967885),(120041629,2242119),(121798504,2208365),(136032413,1963489),(139614420,1909514)],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt5,rt0,rt1,rt0,rt1,rt2,rt5,rt33,rt5,rt0,rt1,rt0,rt5,rt0,rt12,rt7,rt7,rt12,rt0,rt187,rt188,rt0,rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt37,rt37,rt2,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt37,rt14,rt189,rt148,rt149,rt48,rt46],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt2,rt3,rt1,rt3,rt3,rt53,rt367,rt33,rt5,rt0,rt0,rt3,rt1,rt1,rt0,rt0,rt1,rt0,rt1,rt187,rt188,(272570899,914516),rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt37,rt37,rt37,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt37,rt14,rt189,rt148,rt149,rt48,rt46],
quote90 11937 144682931812 3882251614 200890821 1278166 0 0 0 0 0 0 [rt1,rt3,rt5,rt3,rt1,(239445647,1054946),rt1,(146327881,1808354),rt1,rt1,rt2,rt1,rt2,rt1,rt1,rt0,(290613106,851081),rt2,rt0,rt12,(71009273,3880270),rt3,(170129527,1534129),(135604274,1969940),(139321516,1913928)] [rt480,rt480,rt480,rt480,rt480,rt480,rt480,rt480,rt715,rt715,rt715,rt481,rt481,rt481,rt715,rt481,rt481,rt481,rt715,rt481,rt481,(120520760,2232913),(120645189,2230523),(135604274,1969940),(139321516,1913928)],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt21,rt0,rt7,rt1,rt0,rt53,rt0,rt33,rt2,rt2,rt1,rt7,rt1,rt1,rt0,rt0,rt0,rt2,rt2,rt187,rt188,rt0,rt5,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt2,rt2,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt37,rt14,rt189,rt148,rt149,rt48,rt46],
quote90 11937 144479554386 3660445050 192626884 1346654 0 0 0 0 0 0 [rt5,rt1,rt3,rt3,rt1,rt676,rt3,rt677,rt0,rt0,rt678,rt0,rt3,rt2,rt1,rt0,rt1,rt11,rt5,rt679,rt680,rt1,(169793926,1537964),rt561,rt562] [rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt190,rt190,rt190,rt91,rt91,rt91,rt190,rt91,rt91,rt91,rt190,rt91,rt91,(119897665,2244884),(120407202,2235095),rt561,rt562],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt0,rt53,rt0,rt33,rt12,rt1,rt21,rt2,rt1,rt7,rt1,rt7,rt5,rt0,rt0,rt187,rt188,rt1,rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt5,rt2,rt14,rt14,rt14,rt7,rt14,rt14,rt14,rt5,rt14,rt189,rt148,rt149,rt48,rt46],
quote90 11937 146202811352 3514604400 214098910 1198170 0 0 0 0 0 0 [rt5,rt0,rt5,rt1,rt0,rt1,rt2,rt418,rt0,rt1,rt1,rt2,rt5,rt0,rt7,rt0,rt7,rt5,rt12,(107604077,2516237),(73710592,3732717),(278038636,895292),rt651,rt338,rt339] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt322,rt2,rt322,rt213,rt213,rt213,rt322,rt213,rt213,rt213,rt322,rt213,rt213,rt541,rt542,rt338,rt339],
quote90 450 156047200201 411578 202924386 1261313 0 0 0 0 0 0 [rt3,rt3,rt2,rt1,rt1,rt3,rt11,rt270,rt1,rt2,rt3,rt0,rt1,rt2,rt1,rt11,rt0,rt0,rt0,rt681,rt682,rt3,rt543,rt340,rt341] [rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt219,rt219,rt219,rt109,rt109,rt109,rt219,rt109,rt109,rt109,rt219,rt109,rt683,rt443,rt544,rt340,rt341],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt0,rt5,rt1,rt0,rt5,rt53,rt2,rt33,rt169,rt2,rt2,rt0,rt3,rt1,rt0,rt7,rt0,rt1,rt0,rt187,rt188,rt1,rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt2,rt2,rt14,rt14,rt14,rt2,rt14,rt14,rt14,rt37,rt14,rt189,rt148,rt149,rt48,rt46],
quote90 11937 144567882405 4373997468 193903774 1336072 0 0 0 0 0 0 [rt0,rt3,rt5,rt11,rt3,rt1,rt3,rt684,rt3,rt3,rt1,rt1,rt0,rt1,rt3,rt3,rt2,rt0,rt1,rt685,rt686,rt3,(170097024,1534500),rt563,rt564] [rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt191,rt191,rt191,rt110,rt110,rt110,rt191,rt110,rt110,rt110,rt191,rt110,rt687,(119993941,2243035),(120622140,2230966),rt563,rt564],
quote90 11937 147431854901 945412196 219256805 1169025 0 0 0 0 0 0 [rt3,rt3,rt1,rt3,rt3,rt3,rt801,rt121,rt5,rt1,rt1,rt1,rt0,rt0,rt1,rt11,rt5,rt0,rt0,rt390,rt391,(284708817,871840),rt342,rt206,rt207] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt0,rt67,rt67,rt42,rt42,rt42,rt67,rt42,rt42,rt42,rt67,rt42,rt392,rt315,rt343,rt206,rt207],
quote90 0 147374452577 0 218794581 1171637 0 0 0 0 0 0 [rt3,rt3,rt1,rt3,rt1,rt656,rt3,rt271,rt3,rt1,rt0,rt1,rt2,rt2,rt1,rt1,rt2,rt0,rt2,rt688,rt689,rt3,rt547,rt344,rt345] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt192,rt192,rt192,rt111,rt111,rt111,rt192,rt111,rt111,rt111,rt192,rt111,rt690,rt548,rt549,rt344,rt345],
quote90 11937 147431854901 2124575134 202924386 1261313 0 0 0 0 0 0 [rt0,rt1,rt0,rt3,rt1,rt1,rt3,rt121,rt0,rt1,rt888,rt1,rt5,rt0,rt2,rt0,rt2,rt2,rt2,rt390,rt391,rt1,rt342,rt206,rt207] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt67,rt67,rt67,rt42,rt42,rt42,rt67,rt42,rt42,rt42,rt67,rt42,rt392,rt315,rt343,rt206,rt207]]
private theorem success : checkAll pk2_29_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33828156592524264,52299152303461592,47655148263265104,59883819288401024,42487820304927504,56208506443501760,54415502973565944,61893864426338800⟩,⟨33828155613121808,48900971409945568,43230509949225576,54839473558991064,39627037563391832,52104065255063040,48164527978895408,57177703483508344⟩,⟨25752648306870108,36841348161488344,39912030166310496,47240642205587088,35227264511058676,44282285787706640,43335016057582200,49695019389084448⟩,⟨18021538327051752,35693566221790892,39697012613984784,46482062338003944,31543771824108140,43345007420114880,43335011822134704,49036699019323560⟩,⟨14969702788431158,33445652102342724,37726510446878848,44512321905725864,28745674716307388,40986906540518808,41800161514516032,47395802401870936⟩,⟨14969702680909622,33217910309863884,33175148807667772,42298987837527696,27180223253345368,40129945701386360,38505841861024936,45680496385198152⟩,⟨12246859987080334,29821938941198672,33175144329592700,40601049190218608,26240947962006008,37112470961829552,38095784071153160,44057279185871632⟩,⟨12246859834031630,29821938788149968,30559108633729956,39253660256042408,25074773811046832,36504926473728280,36109361006900168,42861218192419728⟩,⟨6368418599218070,27924373498777612,27943068004828260,37686691768794240,20027100229505100,34816822161096940,33292897965696168,41043650379481888⟩,⟨6368417764900106,25495532675776884,27943067170510296,36588817834311088,20027099395187136,33150373785191164,33292897131378204,40170325329526096⟩,⟨6368417620351162,25495532531227940,27943067025961352,36588817689762144,20027099250638192,33150373640642220,33292896986829260,40170325184977152⟩,⟨5360738553382391,23127409004856496,27943062488555600,35518386879695344,19993658151580488,31525582750188348,33292892449423508,39318829537324512⟩,⟨5360736813347047,23127407264821152,24179340092658060,29918411047577396,18909736441308248,30903494066054352,30565461914037316,37681676949637128⟩,⟨6295919872,12023780498704132,16651898319710406,22882579670533676,13490136128900518,21937152104031972,22202662086117624,27907888599523252⟩,⟨6171000076,6454524547125506,7262051221099706,13716569597225136,8844028729596224,15371403534398774,16106073779695854,22633448584498400⟩]
private theorem credit : claim92 pk2_29_25_0_0 mn introIndices startCap (flat92 63089916120607624) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_25_0_0 lg 63089916120607624 ≤ 107377868847822265 := by decide +kernel
theorem cert : Cert pk2_29_25_0_0 vx1 107377868847822265 := approve _ lg mn tickets _ success 63089916120607624 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_25_0_0 107377868847822265 ≤ 111166037004430332 := by decide +kernel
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
![1523900824038,30593682986,14564898344,0],
vx0,
![0,0,5903174345,0],
![0,109233167967,0,943914744],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,574511360835,4072065196,0],
![7423301407276,0,131471129908,2179782025],
![0,31487629149,13207736454,0],
![32558022747450,522294738372,18059561215,0],
vx68] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706974110946,147432668380,25872311401,531601037]
  | some i => match i.val with
    | 1 => ![339162344843,51041092743,8669967149,546762889]
    | 3 => ![767009209253,58285707578,12759173074,270022592]
    | 4 => ![1439923268123,52578385776,19735360649,354778694]
    | 5 => ![2044025258485,144073288905,19536084092,714398587]
    | 7 => vx48
    | 9 => ![2206070157596,145123714144,23136629234,659992670]
    | 10 => vx48
    | 12 => ![2171285186018,144480360297,22729981199,671514828]
    | 13 => vx48
    | 15 => ![2342662323182,149844887872,25246875249,620333964]
    | 16 => ![3153358533278,161507167516,30138695560,452860732]
    | 17 => vx48
    | 18 => ![2198087592356,144568715836,22880653749,662636870]
    | 23 => ![2706974110946,151335939136,25872311834,531600714]
    | 24 => ![2701267335956,151205946064,25817768966,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,(191772389,1353736),rt1,rt0,rt416,rt332,rt417,rt333,rt2,rt3,rt871,rt1,rt1,rt3,rt3,rt0,rt0,rt1,rt0,rt670,rt671,rt691,rt565,rt208,rt162] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt185,rt185,rt185,rt89,rt89,rt89,rt185,rt89,rt89,rt89,rt185,rt89,rt89,rt349,rt349,rt208,rt162],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt2,rt3,rt2,rt654,rt1,rt334,rt0,rt335,rt0,rt0,(187871973,1386061),rt0,rt0,rt0,rt1,rt1,rt0,rt1,rt1,rt672,rt673,(194424288,1331758),(120087142,2241244),rt316,rt317] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt186,rt186,rt186,rt108,rt108,rt108,rt186,rt108,rt108,rt108,rt186,rt108,rt674,(109897935,2461510),(111789053,2416391),rt316,rt317],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt3,rt3,rt11,rt3,(314455914,767251),(231871503,1097744),rt1,(141699238,1878100),rt2,rt0,(223831703,1143174),rt2,rt1,rt1,rt0,rt0,rt0,rt1,rt0,(102172560,2654906),(73750924,3730514),(206744660,1239726),(127696881,2095045),rt566,rt567] [rt214,rt214,rt214,rt214,rt214,rt214,rt214,rt214,rt304,rt304,rt304,rt223,rt223,rt223,rt304,rt223,rt223,rt223,rt304,rt223,(91923168,2967885),(114355563,2355159),(118872956,2264571),rt566,rt567],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt2,rt0,rt0,rt5,rt0,rt53,rt5,rt33,rt7,rt0,rt0,rt1,rt21,rt0,rt2,rt7,rt12,rt12,rt12,rt187,rt188,rt0,rt393,rt5,rt85] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt37,rt37,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt37,rt14,rt189,rt394,rt395,rt5,rt85],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt2,rt3,rt2,rt3,rt3,rt53,rt367,rt33,rt2,rt1,rt2,rt3,rt1,rt3,rt5,rt0,rt0,rt0,rt2,rt187,rt188,(201238188,1275288),rt393,rt98,rt85] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt37,rt37,rt37,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt37,rt14,rt189,rt394,rt395,rt98,rt85],
quote90 11937 145122931528 3866206192 196073055 1318094 0 0 0 0 0 0 [rt1,rt3,rt1,rt11,rt3,rt872,rt3,rt873,rt0,rt1,rt2,rt1,rt2,rt3,rt1,rt1,rt1,rt1,rt11,rt874,rt875,(204205066,1254076),(126128288,2125181),rt878,rt879] [rt137,rt137,rt137,rt137,rt137,rt137,rt137,rt137,rt248,rt248,rt248,rt138,rt138,rt138,rt248,rt138,rt138,rt138,rt248,rt138,rt138,(114471438,2352394),(117412753,2292625),rt878,rt879],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt7,rt2,rt21,rt1,rt2,rt53,rt5,rt33,rt0,rt2,rt0,rt12,rt2,rt1,rt0,rt0,rt1,rt1,rt1,rt187,rt188,rt2,rt393,rt98,rt85] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt37,rt37,rt37,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt5,rt14,rt189,rt394,rt395,rt98,rt85],
quote90 11937 144479554386 3660445050 192626884 1346654 0 0 0 0 0 0 [rt1,rt3,rt1,rt1,rt5,rt676,rt3,rt677,rt0,rt0,rt678,rt1,rt1,rt0,rt1,rt2,rt2,rt1,rt0,rt679,rt680,(203568189,1257675),(125734918,2132739),rt880,rt881] [rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt190,rt190,rt190,rt91,rt91,rt91,rt190,rt91,rt91,rt91,rt190,rt91,rt91,(114211599,2358594),(117046565,2299660),rt880,rt881],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt0,rt0,rt2,rt0,rt0,rt5,rt0,rt33,rt7,rt0,rt21,rt5,rt0,rt5,rt0,rt5,rt7,rt2,rt1,rt187,rt188,rt2,rt393,rt98,rt85] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt2,rt5,rt14,rt14,rt14,rt7,rt14,rt14,rt14,rt12,rt14,rt189,rt394,rt395,rt98,rt85],
quote90 11937 149844057904 3374283828 202924386 1261313 0 0 0 0 0 0 [rt21,rt1,rt12,rt0,rt0,rt0,rt0,rt2,rt1,rt2,rt0,rt5,rt21,rt0,rt12,rt0,rt12,rt12,rt7,(107564537,2517180),(73710597,3732717),(206705930,1239945),(127672959,2095505),rt882,rt883] [rt281,rt281,rt281,rt281,rt281,rt281,rt281,rt281,rt475,rt2,rt475,rt282,rt282,rt282,rt475,rt282,rt282,rt282,rt475,rt282,rt282,(115819838,2323228),(118850687,2264999),rt882,rt883],
quote90 0 161506298402 0 170456489 1530393 0 0 0 0 0 0 [rt3,rt1,rt1,rt1,rt1,rt3,rt1,rt270,rt0,rt5,rt1,rt2,rt1,rt2,rt1,rt1,rt2,rt1,rt2,rt681,rt682,rt0,(136840827,1951308),rt446,rt447] [rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt0,rt219,rt219,rt109,rt109,rt109,rt219,rt109,rt109,rt109,rt219,rt109,rt683,(118945601,2263176),(127385050,2101036),rt446,rt447],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt0,rt2,rt2,rt2,rt1,rt53,rt0,rt33,rt7,rt0,rt7,rt0,rt0,rt0,rt0,rt7,rt2,rt0,rt1,rt187,rt188,rt2,rt393,rt98,rt85] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt37,rt37,rt37,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt37,rt14,rt189,rt394,rt395,rt98,rt85],
quote90 11937 144567882405 4373997468 193903774 1336072 0 0 0 0 0 0 [rt0,rt3,rt5,rt3,rt3,(231117653,1102004),rt3,rt684,rt1,rt0,rt0,rt3,rt0,rt3,rt1,rt3,rt0,rt2,rt3,rt685,rt686,(204058912,1254902),(126038015,2126916),rt884,rt885] [rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt191,rt191,rt191,rt110,rt110,rt110,rt191,rt110,rt110,rt110,rt191,rt110,rt687,(114302713,2356420),(117328718,2294239),rt884,rt885],
quote90 11937 151335115688 730276520 219256805 1169025 0 0 0 0 0 0 [rt3,rt1,rt11,rt3,rt3,rt3,rt3,rt121,rt0,rt2,rt1,rt1,rt0,rt0,rt0,rt3,rt0,rt2,rt5,rt390,rt391,rt1,rt886,rt276,rt277] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt67,rt67,rt67,rt42,rt42,rt42,rt67,rt42,rt42,rt42,rt67,rt42,rt392,(116219478,2315550),rt887,rt276,rt277],
quote90 0 151205085044 0 202924386 1261313 0 0 0 0 0 0 [rt1,rt3,rt3,rt1,rt11,rt656,rt3,rt271,rt3,rt0,rt1,rt5,rt1,rt5,rt2,rt3,rt5,rt0,rt2,rt688,rt689,(213271622,1202845),(131728292,2028345),rt448,rt449] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt192,rt192,rt192,rt111,rt111,rt111,rt192,rt111,rt111,rt111,rt192,rt111,rt690,(116184626,2316220),(122625794,2192471),rt448,rt449],
quote90 11937 147431854901 2124575134 219256805 1169025 0 0 0 0 0 0 [rt1,rt3,rt0,rt11,rt1,rt3,rt3,rt121,rt1,rt0,rt1,rt0,rt2,rt0,rt5,rt2,rt2,rt2,rt2,rt390,rt391,rt1,rt886,rt276,rt277] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt67,rt67,rt67,rt42,rt42,rt42,rt67,rt42,rt42,rt42,rt0,rt42,rt392,rt7,rt887,rt276,rt277]]
private theorem success : checkAll pk2_29_25_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33828244101904188,52299239812841520,47655235772645032,59883906797780944,42487907814307424,56208593952881688,54415590482945872,61893951935718728⟩,⟨33828243122496020,48901058919319776,43230597458599792,54839561068365280,39627125072766048,52104152764437256,48164615488269624,57177790992882552⟩,⟨25752735816235440,36841435670853720,39912117675675856,47240729714952456,35227352020424036,44282373297072000,43335103566947568,49695106898449808⟩,⟨18021625836486112,35693653731225260,39697100123419144,46482149847438312,31543859333542500,43345094929549240,43335099331569072,49036786528757920⟩,⟨14969769279883512,33445718593795072,37726576938331200,44512388397178216,28745741207759736,40986973031971168,41800228005968392,47395868893323288⟩,⟨14969769158291400,33217976787245632,33175215285049552,42299054314909480,27180289730727144,40130012178768128,38505908338406704,45680562862579920⟩,⟨12246905725048374,29821984679166712,33175190067560744,40601094928186648,26240993699974048,37112516699797600,38095829809121192,44057324923839664⟩,⟨12246905493833598,29821984447951936,30559154293531924,39253705915844384,25074819470848800,36504972133530248,36109406666702088,42861263852221696⟩,⟨6368440713729610,27924395613289164,27943090119339800,37686713883305776,20027122344016636,34816844275608488,33292920080207672,41043672493993424⟩,⟨6368439620616062,25495554531492848,27943089026226252,36588839690027040,20027121250903088,33150395640907128,33292918987094124,40170347185242048⟩,⟨6368439408540298,25495554319417084,27943088814150488,36588839477951280,20027121038827324,33150395428831364,33292918775018360,40170346973166280⟩,⟨5360739066530338,23127409518004452,27943063001703552,35518387392843296,19993658664728428,31525583263336308,33292892962571424,39318830050472456⟩,⟨5360733760445834,23127404211919948,24179337039756848,29918407994676172,18909733388407028,30903491013153148,30565458861136080,37681673896735904⟩,⟨5360733299220626,10557952821057626,16651895266807234,22882576617630500,13490133075997342,21937149051128800,22202659033214444,27907885546620076⟩,⟨3118096484,6454521494221914,7262048168196114,13716566544321544,8844025676692632,15371400481495182,16106070726792262,22633445531594808⟩]
private theorem credit : claim92 pk2_29_25_16_0 mn introIndices startCap (flat92 63089996347597648) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_25_16_0 lg 63089996347597648 ≤ 106744718097568646 := by decide +kernel
theorem cert : Cert pk2_29_25_16_0 vx1 106744718097568646 := approve _ lg mn tickets _ success 63089996347597648 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_25_16_0 106744718097568646 ≤ 110532886254176713 := by decide +kernel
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
![1523900824038,33418894058,20468072689,0],
vx0,
vx0,
![0,106407956894,0,943914744],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,27067211276,4072065196,0],
![11319351417995,638102752086,140369852904,1977364520],
vx65,
![30506618134902,454300098298,25248703925,0],
![22856032845581,168123307926,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx16
  | some i => match i.val with
    | 1 => vx73
    | 3 => vx46
    | 4 => ![1441854795823,51596681600,19931799284,385046874]
    | 5 => vx6
    | 7 => vx6
    | 9 => ![2206070157595,144718737268,23136629234,659992670]
    | 10 => vx6
    | 12 => vx74
    | 13 => vx6
    | 15 => vx75
    | 16 => vx76
    | 17 => vx6
    | 18 => vx77
    | 23 => vx16
    | 24 => ![2701267335955,147375235750,25817768932,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt5,rt5,rt2,rt0,rt416,rt332,rt2,rt333,rt2,rt3,rt871,rt3,rt2,rt3,rt3,rt2,rt0,rt0,rt0,rt670,rt671,rt1,rt366,rt170,rt220] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt185,rt185,rt185,rt89,rt89,rt89,rt185,rt89,rt89,rt89,rt185,rt89,rt89,rt171,rt171,rt170,rt220],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt1,rt1,rt0,rt654,rt0,rt334,rt0,rt335,rt0,rt1,rt0,rt2,rt5,rt1,rt0,rt3,rt0,rt2,rt2,rt672,rt673,rt1,rt535,rt336,rt337] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt186,rt186,rt186,rt108,rt108,rt108,rt186,rt108,rt108,rt108,rt186,rt108,rt674,rt440,rt536,rt336,rt337],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt3,rt3,rt3,rt1,rt3,(233855731,1086532),rt1,(142911821,1859828),rt0,rt1,(224844273,1137452),rt1,rt0,rt1,rt0,rt1,rt2,rt5,rt2,(102634768,2641499),(73787748,3728503),(278112738,895031),(171777734,1519443),(136038163,1963402),(139618354,1909455)] [rt482,rt482,rt482,rt482,rt482,rt482,rt482,rt482,rt716,rt716,rt716,rt515,rt515,rt515,rt716,rt515,rt515,rt515,rt716,rt515,(91969066,2966294),(120167149,2239707),(121813994,2208068),(136038163,1963402),(139618354,1909455)],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt7,rt0,rt0,rt1,rt0,rt0,rt1,rt33,rt12,rt2,rt2,rt2,rt2,rt1,rt7,rt7,rt0,rt2,rt2,rt187,rt188,rt0,rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt37,rt37,rt37,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt2,rt14,rt189,rt148,rt149,rt48,rt46],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt1,rt3,rt2,rt1,rt1,rt53,rt1,rt33,rt0,rt5,rt0,rt11,rt0,rt1,rt0,rt5,rt1,rt2,rt0,rt187,rt188,rt1,rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt37,rt37,rt37,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt37,rt14,rt189,rt148,rt149,rt48,rt46],
quote90 11937 144717940854 3880974943 196073055 1318094 0 0 0 0 0 0 [rt5,rt3,rt0,rt3,rt1,rt872,rt0,rt873,rt0,rt1,rt1,rt1,rt0,rt1,rt11,rt0,rt1,rt0,rt3,rt874,rt875,(275537777,904085),(170187296,1533469),rt876,rt877] [rt137,rt137,rt137,rt137,rt137,rt137,rt137,rt137,rt248,rt248,rt248,rt138,rt138,rt138,rt248,rt138,rt138,rt138,rt248,rt138,rt138,(120157504,2239892),(120686155,2229736),rt876,rt877],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt12,rt1,rt21,rt1,rt3,rt53,rt2,rt33,rt0,rt12,rt0,rt21,rt2,rt1,rt0,rt1,rt1,rt0,rt0,rt187,rt188,rt0,rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt37,rt37,rt14,rt14,rt14,rt2,rt14,rt14,rt14,rt37,rt14,rt189,rt148,rt149,rt48,rt46],
quote90 11937 144479554386 3660445050 192626884 1346654 0 0 0 0 0 0 [rt0,rt3,rt11,rt3,rt1,rt676,rt3,rt677,rt1,rt0,rt678,rt0,rt3,rt0,rt1,rt0,rt1,rt3,rt1,rt679,rt680,rt1,(169793926,1537964),rt561,rt562] [rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt90,rt190,rt190,rt190,rt91,rt91,rt91,rt190,rt91,rt91,rt91,rt190,rt91,rt91,(119897665,2244884),(120407202,2235095),rt561,rt562],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt1,rt2,rt2,rt5,rt0,rt0,rt1,rt33,rt169,rt1,rt5,rt5,rt0,rt5,rt1,rt5,rt5,rt2,rt1,rt187,rt188,rt1,rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt21,rt7,rt5,rt14,rt14,rt14,rt7,rt14,rt14,rt14,rt7,rt14,rt189,rt148,rt149,rt48,rt46],
quote90 11937 146202811352 3514604400 214098910 1198170 0 0 0 0 0 0 [rt7,rt1,rt7,rt2,rt1,rt0,rt5,rt2,rt0,rt0,rt2,rt0,rt7,rt2,rt21,rt2,rt7,rt2,rt2,(107604077,2516237),(73710592,3732717),rt3,rt651,rt338,rt339] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt322,rt322,rt2,rt213,rt213,rt213,rt322,rt213,rt213,rt213,rt322,rt213,rt213,rt541,rt542,rt338,rt339],
quote90 450 156047200201 411578 202924386 1261313 0 0 0 0 0 0 [rt1,rt3,rt2,rt1,rt3,rt1,rt11,rt270,rt2,rt0,rt0,rt0,rt5,rt1,rt0,rt1,rt1,rt2,rt1,rt681,rt682,(292881663,843105),rt543,rt340,rt341] [rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt219,rt219,rt219,rt109,rt109,rt109,rt219,rt109,rt109,rt109,rt219,rt109,rt683,rt443,rt544,rt340,rt341],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt1,rt2,rt2,rt1,rt2,rt53,rt0,rt33,rt2,rt1,rt21,rt0,rt0,rt5,rt1,rt5,rt2,rt1,rt0,rt187,rt188,rt1,rt161,rt48,rt46] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt37,rt37,rt37,rt14,rt14,rt14,rt37,rt14,rt14,rt14,rt37,rt14,rt189,rt148,rt149,rt48,rt46],
quote90 11937 144567882405 4373997468 193903774 1336072 0 0 0 0 0 0 [rt0,rt3,rt2,rt3,rt3,(231117653,1102004),rt3,rt684,rt3,rt1,rt0,rt3,rt1,rt1,rt3,rt3,rt0,rt1,rt0,rt685,rt686,rt1,(170097024,1534500),rt563,rt564] [rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt191,rt191,rt191,rt110,rt110,rt110,rt191,rt110,rt110,rt110,rt191,rt110,rt687,(119993941,2243035),(120622140,2230966),rt563,rt564],
quote90 11937 147431854901 945412196 219256805 1169025 0 0 0 0 0 0 [rt1,rt3,rt3,rt1,rt11,rt3,rt801,rt121,rt0,rt0,rt888,rt0,rt0,rt2,rt0,rt1,rt1,rt0,rt0,rt390,rt391,rt3,rt342,rt206,rt207] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt67,rt67,rt67,rt42,rt42,rt42,rt67,rt42,rt42,rt42,rt67,rt42,rt392,rt315,rt343,rt206,rt207],
quote90 0 147374452577 0 202924386 1261313 0 0 0 0 0 0 [rt3,rt3,rt3,rt1,rt1,rt3,rt1,rt271,rt3,rt0,rt2,rt0,rt2,rt0,rt0,rt1,rt2,rt0,rt0,rt688,rt689,rt3,rt547,rt344,rt345] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt192,rt192,rt192,rt111,rt111,rt111,rt192,rt111,rt111,rt111,rt192,rt111,rt690,rt548,rt549,rt344,rt345],
quote90 11937 147431854901 864041411 219256805 1169025 0 0 0 0 0 0 [rt2,rt3,rt5,rt3,rt1,rt3,rt3,rt121,rt2,rt1,rt888,rt2,rt2,rt5,rt2,rt0,rt1,rt1,rt1,rt390,rt391,(284708817,871840),rt342,rt206,rt207] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt67,rt67,rt67,rt42,rt42,rt42,rt67,rt42,rt42,rt42,rt67,rt42,rt392,rt315,rt343,rt206,rt207]]
private theorem success : checkAll pk2_29_25_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨31618887805213468,50089883516150800,45445879475954312,57674550501090224,40278551517616704,53999237656190968,52206234186255152,59684595639028000⟩,⟨31618886825811012,46691702622634768,41021241161914784,52630204771680272,37417768776081032,49894796467752248,45955259191584616,54968434696197544⟩,⟨15812275165571254,35524713326043488,37702762769382504,45031374808659088,33046705818198148,42069703687177880,41125748660654208,47485751992156440⟩,⟨15812266743986846,33484294638725984,37487741030919872,44272790754939032,29334500241043224,41135735837049960,41125740239069800,46827427436258648⟩,⟨12760426754255846,31236376068167408,35517234412703536,42303045871550552,26536398682132068,38777630506343496,39590885480340736,45186526367695616⟩,⟨12760426632664078,31008634261618312,30965872759422228,40089711789282152,24970947205099824,37920669653140808,36296565812779392,43471220336952600⟩,⟨10037579546718484,27612658500836824,30965863889230856,38391768749856768,24031667521644164,34903190521467712,35886503630791312,41847998745509776⟩,⟨10037579393669784,27612658347788124,28349828193368108,37044379815680568,22865493370684992,34295646033366436,33900080566538284,40651937752057888⟩,⟨4159133172521585,25715088072081140,25733782578131776,35477406342097752,17817814802808610,32607536734400460,31083612538999652,38834364952785408⟩,⟨4159132338203617,23286247249080404,25733781743813808,34379532407614604,17817813968490642,30941088358494680,31083611704681684,37961039902829608⟩,⟨4159132193654641,23286247104531428,25733781599264832,34379532263065628,17817813823941666,30941088213945704,31083611560132708,37961039758280632⟩,⟨3151448621136471,20918119072610576,25733772556309680,33309096947449424,17784368219334564,29316292817942436,31083602517177556,37109539605078592⟩,⟨3151446881101127,20918117332575232,21970050160412136,27709121115331440,16700446509062326,28694204133808432,28356171981791372,35472387017391200⟩,⟨5338618680,11976840579383912,9383952447784874,20673289738287744,11280846196654600,19727862171786052,19993372153871700,25698598667277324⟩,⟨5214658112,6222354514956534,6255969954102242,12478319254400664,7872988184792021,14168193913767562,14128952924236150,20424158653211688⟩]
private theorem credit : claim92 pk2_29_25_1_0 mn introIndices startCap (flat92 60880647333296832) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_25_1_0 lg 60880647333296832 ≤ 105168600060533198 := by decide +kernel
theorem cert : Cert pk2_29_25_1_0 vx1 105168600060533198 := approve _ lg mn tickets _ success 60880647333296832 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_25_1_0 105168600060533198 ≤ 108774956957285897 := by decide +kernel
end pk2_29_25_1_0_v
namespace pk2_29_25_24_0_v
private def lg : Ledger := ⟨vx1,vx31,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx47,
vx0,
vx80,
vx32,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,584002870804,11147648797,124368312],
![7026418536881,0,113169943012,2221069615],
![0,14263116803,6785421218,0],
![33804119729130,736395432178,38554277612,0],
vx13] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706974002737,147432658804,25872311742,531600808]
  | some i => match i.val with
    | 1 => vx78
    | 3 => vx79
    | 4 => ![1439923268122,52578385776,19735360615,354778694]
    | 5 => vx35
    | 7 => vx35
    | 9 => ![2194047133173,147487337062,24474625742,663975242]
    | 10 => vx35
    | 12 => ![2136767919226,148755285993,25650400082,682948394]
    | 13 => vx35
    | 15 => ![2342662247432,148253501149,25263679832,620333964]
    | 16 => ![3153358730432,156400769669,30138695164,452860732]
    | 17 => vx35
    | 18 => ![2203648631601,145750196076,22539082826,660794744]
    | 23 => ![2706974002737,149043248445,25872311742,531600808]
    | 24 => ![2701267305849,148972475668,25817769024,532902888]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(236835562,1069694),rt0,rt2,rt0,rt692,rt693,(148022212,1786745),rt694,rt0,rt2,rt695,rt0,rt5,rt0,rt0,rt0,rt0,rt2,rt1,rt696,rt697,rt889,rt890,rt208,rt162] [rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt193,rt193,rt193,rt94,rt94,rt94,rt193,rt94,rt94,rt94,rt193,rt94,rt94,rt476,rt476,rt208,rt162],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt0,rt0,rt2,(241378531,1044024),rt0,rt698,rt0,rt699,rt2,rt5,rt2,rt0,rt1,rt1,rt1,rt1,rt0,rt0,rt1,rt700,rt701,(171609521,1520837),(105995485,2554615),rt316,rt317] [rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt194,rt194,rt194,rt112,rt112,rt112,rt194,rt112,rt112,rt112,rt194,rt112,rt702,rt568,rt568,rt316,rt317],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt3,rt3,rt3,rt3,rt3,rt1,(286339631,866106),(141402258,1882575),rt2,rt0,rt1,rt5,rt0,rt5,rt2,rt2,rt1,rt2,rt1,(95474212,2849202),(57561849,4818109),(183929892,1418731),(113605225,2373061),rt566,rt567] [rt217,rt217,rt217,rt217,rt217,rt217,rt217,rt217,rt308,rt308,rt308,rt226,rt226,rt226,rt308,rt226,rt226,rt226,rt308,rt226,(94393659,2882265),(105363613,2569690),(105755041,2560352),rt566,rt567],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt12,rt1,rt0,rt1,rt0,rt2,rt2,rt33,rt2,rt2,rt0,rt1,rt7,rt0,rt7,rt5,rt5,rt5,rt7,rt195,rt196,rt513,rt305,rt151,rt164] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt22,rt22,rt22,rt15,rt15,rt15,rt22,rt15,rt15,rt15,rt22,rt15,rt197,rt152,rt152,rt151,rt164],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt2,rt3,rt1,rt1,rt3,rt53,rt1,rt33,rt1,rt0,rt0,rt3,rt2,rt0,rt0,rt0,rt0,rt0,rt2,rt195,rt196,rt513,rt305,rt151,rt164] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt22,rt22,rt22,rt15,rt15,rt15,rt22,rt15,rt15,rt15,rt22,rt15,rt197,rt152,rt152,rt151,rt164],
quote90 11937 147486542085 3780012657 207412012 1235955 0 0 0 0 0 0 [rt2,rt3,rt0,rt3,rt3,rt1,(305932776,797218),(151077885,1751828),rt0,rt3,rt0,rt1,rt0,rt1,rt1,rt1,rt3,rt0,rt3,(99162333,2742222),(54784341,5068696),(181262330,1440839),(111957591,2412370),rt569,rt570] [rt215,rt215,rt215,rt215,rt215,rt215,rt215,rt215,rt306,rt306,rt306,rt224,rt224,rt224,rt306,rt224,rt224,rt224,rt306,rt224,(89838921,3040119),rt571,rt571,rt569,rt570],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt7,rt0,rt2,rt2,rt2,rt53,rt1,rt33,rt1,rt2,rt0,rt12,rt0,rt0,rt1,rt5,rt1,rt5,rt2,rt195,rt196,rt0,rt305,rt151,rt164] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt22,rt22,rt22,rt15,rt15,rt15,rt22,rt15,rt15,rt15,rt22,rt15,rt197,rt152,rt152,rt151,rt164],
quote90 11937 148754497309 3497980887 217376200 1179651 0 0 0 0 0 0 [rt1,rt1,rt3,rt3,rt1,rt3,rt3,rt703,rt2,rt1,(223297826,1146191),rt0,rt11,rt0,rt2,rt0,rt2,rt3,rt5,rt704,rt705,(180213608,1449530),(111309843,2427824),rt572,rt573] [rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt198,rt198,rt198,rt97,rt97,rt97,rt198,rt97,rt97,rt97,rt198,rt97,rt97,rt574,rt574,rt572,rt573],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,rt1,rt2,rt2,rt33,rt5,rt0,rt21,rt21,rt2,rt5,rt5,rt7,rt169,rt2,rt0,rt195,rt196,rt2,rt305,rt151,rt164] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt22,rt22,rt22,rt15,rt15,rt15,rt169,rt15,rt15,rt15,rt22,rt15,rt197,rt152,rt152,rt151,rt164],
quote90 11937 148252713015 3435608548 214098910 1198170 0 0 0 0 0 0 [rt7,rt3,rt5,rt0,rt0,rt2,rt0,rt418,rt0,rt0,rt2,rt0,rt5,rt0,rt7,rt0,rt5,rt5,rt2,rt706,rt707,(183983320,1418288),(113638225,2372273),rt575,rt576] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt199,rt199,rt199,rt113,rt113,rt113,rt199,rt113,rt113,rt113,rt199,rt113,rt708,rt577,rt577,rt575,rt576],
quote90 0 156399894452 0 250671290 991514 0 0 0 0 0 0 [rt11,rt3,rt2,rt3,rt1,rt3,rt11,rt270,rt2,rt5,rt908,rt2,rt2,rt0,rt2,rt3,rt2,rt1,rt2,rt709,rt710,(198826347,1295276),(122806095,2189007),rt578,rt579] [rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt200,rt200,rt200,rt114,rt114,rt114,rt200,rt114,rt114,rt114,rt200,rt114,rt711,(109984393,2459447),(114320126,2356005),rt578,rt579],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt2,rt53,rt0,rt33,rt7,rt2,rt5,rt0,rt1,rt2,rt1,rt7,rt1,rt1,rt0,rt195,rt196,rt5,rt305,rt151,rt164] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt22,rt22,rt22,rt15,rt15,rt15,rt22,rt15,rt15,rt15,rt22,rt15,rt197,rt152,rt152,rt151,rt164],
quote90 11937 145749390969 4334771581 191009106 1360062 0 0 0 0 0 0 [rt0,rt3,rt2,rt11,rt3,(227667441,1121500),rt3,(139130089,1916812),rt3,rt1,rt2,rt11,rt2,rt1,rt11,rt1,rt1,rt2,rt0,(94608114,2874832),(54967382,5050768),(181438125,1439382),(112066172,2409780),rt580,rt581] [rt216,rt216,rt216,rt216,rt216,rt216,rt216,rt216,rt307,rt307,rt307,rt225,rt225,rt225,rt307,rt225,rt225,rt225,rt307,rt225,(90139084,3029716),rt582,rt582,rt580,rt581],
quote90 11937 149042435919 856641946 219256805 1169025 0 0 0 0 0 0 [rt1,rt3,rt3,rt3,rt3,rt3,rt1,rt121,rt1,rt2,rt514,rt1,rt5,rt1,rt0,rt3,rt0,rt1,rt0,rt397,rt398,rt583,rt584,rt350,rt351] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt59,rt59,rt59,rt115,rt115,rt115,rt59,rt115,rt115,rt115,rt59,rt115,rt399,rt585,rt586,rt350,rt351],
quote90 0 148971665069 0 218794581 1171637 0 0 0 0 0 0 [rt3,rt11,rt1,rt3,rt3,rt3,rt1,rt271,rt3,rt1,rt0,rt0,rt0,rt0,rt0,rt11,rt0,rt5,rt1,rt712,rt713,(190549017,1363875),(117693561,2287230),rt587,rt588] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt201,rt201,rt201,rt116,rt116,rt116,rt201,rt116,rt116,rt116,rt201,rt116,rt714,(107223418,2525319),(109560870,2469552),rt587,rt588],
quote90 11937 147431854901 2124575134 202924386 1261313 0 0 0 0 0 0 [rt0,rt3,rt2,rt1,rt0,rt3,rt1,rt121,rt1,rt2,rt514,rt1,rt2,rt2,rt0,rt1,rt2,rt0,rt2,rt397,rt398,rt583,rt584,rt350,rt351] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt59,rt59,rt59,rt117,rt117,rt117,rt59,rt117,rt117,rt117,rt59,rt117,rt399,rt585,rt586,rt350,rt351]]
private theorem success : checkAll pk2_29_25_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33828152872453356,52299148583390688,47655144543194200,59883815568330112,42487816584856592,56208502723430856,54415499253495040,61893860706267896⟩,⟨33828151904452044,48900967701275800,43230506240555816,54839469850321304,39627033854722072,52104061546393280,48164524270225648,57177699774838576⟩,⟨18021539604751312,37733977765223552,39912027208562560,47240639247839160,35227261553310764,44282282829958704,43335013099834272,49695016431336512⟩,⟨18021535731480352,35693563626219500,39697010018413384,46482059742432552,31543769228536740,43345004824543480,43335009226563312,49036696423752160⟩,⟨14969700598046672,33445649911958232,37726508256494360,44512319715341376,28745672525922896,40986904350134328,41800159324131552,47395800211486448⟩,⟨14969698302755152,33217905931709412,33175144429513304,42298983459373232,27180218875190896,40129941323231880,38505837482870464,45680492007043672⟩,⟨12246855934056230,29821934888174568,33175140276568600,40601045137194504,26240943908981904,37112466908805456,38095780018129056,44057275132847520⟩,⟨12246855782743918,29821934736862256,30559104582442244,39253656204754704,25074769759759120,36504922422440568,36109356955612408,42861214141132016⟩,⟨6368414790246094,27924369689805648,27943064195856284,37686687959822256,20027096420533120,34816818352124972,33292894156724156,41043646570509904⟩,⟨6368413998589098,25495528909465884,27943063404199288,36588814068000080,20027095628876124,33150370018880164,33292893365067160,40170321563215080⟩,⟨6368413689318194,25495528600194980,27943063094928384,36588813758729176,20027095319605220,33150369709609260,33292893055796256,40170321253944176⟩,⟨5360735083578818,23127405535052932,27943059018752032,35518383409891776,19993654681776912,31525579280384788,33292888979619904,39318826067520936⟩,⟨5360732611261538,23127403062735652,24179335890572552,29918406845491876,18909732239222736,30903489863968852,30565457711951784,37681672747551608⟩,⟨5360732372056286,14571836886469880,9312218924645640,22882575690466156,13490132148833006,21937148123964464,22202658106050104,27907884619455736⟩,⟨2000495476,6454520376620906,7262047050595106,13716565426720536,8844024559091624,15371399363894174,16106069609191254,22633444413993800⟩]
private theorem credit : claim92 pk2_29_25_24_0 mn introIndices startCap (flat92 63089909583014160) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_25_24_0 lg 63089909583014160 ≤ 104856196826597895 := by decide +kernel
theorem cert : Cert pk2_29_25_24_0 vx1 104856196826597895 := approve _ lg mn tickets _ success 63089909583014160 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_25_24_0 104856196826597895 ≤ 108644364983205962 := by decide +kernel
end pk2_29_25_24_0_v
namespace pk2_29_25_25_0_v
private def lg : Ledger := ⟨vx1,vx31,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx47,
vx80,
vx0,
vx32,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,584002870804,11147648797,2345437927],
![7026418536880,0,113169943012,0],
![0,14263116803,45339698830,0],
![33804119729130,565564505287,0,0],
![23136688578751,170830926892,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706974002738,147432658804,25872311742,531600808]
  | some i => match i.val with
    | 1 => vx78
    | 3 => ![767009209253,58285707578,12759173040,270022592]
    | 4 => ![1441854820667,51596681600,19931799226,385046874]
    | 5 => ![2044025172226,144073483330,19536084108,714399068]
    | 7 => vx81
    | 9 => ![2194047133174,147487337062,24474625742,663975242]
    | 10 => vx81
    | 12 => ![2136767919226,148755285993,25650400082,682948394]
    | 13 => ![2044025245433,144073483330,19536084092,714399068]
    | 15 => ![2342662247433,148253501149,25263679832,620333964]
    | 16 => ![3153358730433,156400769669,30138694911,452860732]
    | 17 => vx81
    | 18 => ![2203648631602,145750196076,22539082826,660794744]
    | 23 => ![2706974002738,149043248445,25872311742,531600808]
    | 24 => ![2701267305850,148972475668,25817769024,532902888]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,(190996409,1360167),rt0,(179420865,1456100),rt692,rt693,(148022212,1786745),rt694,rt0,rt0,rt695,rt1,rt2,rt1,rt1,rt3,rt0,rt0,rt2,rt696,rt697,rt889,rt890,rt208,rt162] [rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt193,rt193,rt193,rt94,rt94,rt94,rt193,rt94,rt94,rt94,rt193,rt94,rt94,rt476,rt476,rt208,rt162],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt1,rt1,rt0,rt1,rt5,rt698,rt2,rt699,rt2,rt2,rt0,rt2,rt1,rt1,rt2,rt1,rt5,rt0,rt5,rt700,rt701,(171609521,1520837),(105995485,2554615),rt316,rt317] [rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt194,rt194,rt194,rt112,rt112,rt112,rt194,rt112,rt112,rt112,rt194,rt112,rt702,rt568,rt568,rt316,rt317],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt1,rt11,rt3,rt11,rt3,(233369764,1089278),rt3,(142614841,1864303),rt1,rt0,rt1,rt2,rt1,rt0,rt1,rt0,rt2,rt2,rt2,(95936420,2835795),(57598673,4814859),(183965259,1418438),(113627069,2372540),rt891,rt892] [rt283,rt283,rt283,rt283,rt283,rt283,rt283,rt283,rt396,rt396,rt396,rt319,rt319,rt319,rt396,rt319,rt319,rt319,rt396,rt319,(94454045,2880172),(105489133,2566696),(105775376,2559866),rt891,rt892],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt5,rt1,rt2,rt0,rt2,rt0,rt0,rt33,rt5,rt1,(191780734,1353667),rt2,rt5,rt1,rt7,rt5,rt5,rt21,rt2,rt195,rt196,rt513,rt305,rt151,rt162] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt22,rt22,rt22,rt15,rt15,rt15,rt22,rt15,rt15,rt15,rt22,rt15,rt197,rt152,rt152,rt151,rt162],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt1,rt1,rt1,rt3,rt3,rt53,rt367,rt33,rt0,rt0,rt0,rt1,rt1,rt3,rt0,rt0,rt2,rt1,rt0,rt195,rt196,rt513,rt305,rt151,rt164] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt22,rt22,rt22,rt15,rt15,rt15,rt22,rt15,rt15,rt15,rt22,rt15,rt197,rt152,rt152,rt151,rt164],
quote90 11937 147486542085 3780012657 207412012 1235955 0 0 0 0 0 0 [rt1,rt3,rt1,rt1,rt1,(247218380,1011025),rt1,(151077885,1751828),rt0,rt1,rt1,rt3,rt0,rt11,rt1,rt2,rt3,rt1,rt1,(99162333,2742222),(54784341,5068696),(181262330,1440839),(111957591,2412370),rt569,rt570] [rt215,rt215,rt215,rt215,rt215,rt215,rt215,rt215,rt306,rt306,rt306,rt224,rt224,rt224,rt306,rt224,rt224,rt224,rt306,rt224,(89838921,3040119),rt571,rt571,rt569,rt570],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt2,rt0,rt2,rt5,rt0,rt53,rt0,rt33,rt2,rt12,(191780734,1353667),rt5,rt2,rt1,rt0,rt1,rt0,rt0,rt1,rt195,rt196,rt0,rt305,rt151,rt164] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt22,rt22,rt22,rt15,rt15,rt15,rt22,rt15,rt15,rt15,rt22,rt15,rt197,rt152,rt152,rt151,rt164],
quote90 11937 148754497309 3497980887 217376200 1179651 0 0 0 0 0 0 [rt2,rt11,rt1,rt3,rt0,rt3,rt1,rt703,rt0,rt5,rt1,rt0,rt3,rt1,rt0,rt1,rt2,rt1,rt1,rt704,rt705,(180213608,1449530),(111309843,2427824),rt572,rt573] [rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt198,rt198,rt198,rt97,rt97,rt97,rt198,rt97,rt97,rt97,rt198,rt97,rt97,rt574,rt574,rt572,rt573],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt0,rt5,rt5,rt1,rt2,rt53,rt0,rt33,rt2,rt0,rt2,rt7,rt3,rt5,rt0,rt7,rt12,rt0,rt1,rt195,rt196,rt2,rt305,rt151,rt164] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt7,rt22,rt15,rt15,rt15,rt22,rt15,rt15,rt15,rt12,rt15,rt197,rt152,rt152,rt151,rt164],
quote90 11937 148252713015 3435608548 214098910 1198170 0 0 0 0 0 0 [rt12,rt3,rt12,rt2,rt2,rt1,rt1,rt2,rt0,rt3,rt0,rt1,rt7,rt2,rt5,rt2,rt7,rt0,rt7,rt706,rt707,(183983320,1418288),(113638225,2372273),rt575,rt576] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt199,rt199,rt199,rt113,rt113,rt113,rt199,rt113,rt113,rt113,rt199,rt113,rt708,rt577,rt577,rt575,rt576],
quote90 0 156399894452 0 250671290 991514 0 0 0 0 0 0 [rt11,rt1,rt0,rt11,rt1,rt1,rt3,rt270,rt0,rt0,rt908,rt0,rt0,rt0,rt0,rt1,rt2,rt0,rt0,rt709,rt710,(198826347,1295276),(122806095,2189007),rt578,rt579] [rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt200,rt200,rt200,rt114,rt114,rt114,rt200,rt114,rt114,rt114,rt200,rt114,rt711,(109984393,2459447),(114320126,2356005),rt578,rt579],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt2,rt1,rt1,rt0,rt1,rt53,rt0,rt33,rt2,rt2,rt2,rt0,rt0,rt2,rt1,rt5,rt0,rt0,rt0,rt195,rt196,rt2,rt305,rt151,rt164] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt22,rt22,rt22,rt15,rt15,rt15,rt22,rt15,rt15,rt15,rt22,rt15,rt197,rt152,rt152,rt151,rt164],
quote90 11937 145749390969 4334771581 191009106 1360062 0 0 0 0 0 0 [rt2,rt11,rt5,rt11,rt3,rt1,(281738489,882283),(139130089,1916812),rt3,rt3,rt0,rt1,rt1,rt3,rt3,rt3,rt1,rt2,rt1,(94608114,2874832),(54967382,5050768),(181438125,1439382),(112066172,2409780),rt580,rt581] [rt216,rt216,rt216,rt216,rt216,rt216,rt216,rt216,rt307,rt307,rt307,rt225,rt225,rt225,rt307,rt225,rt225,rt225,rt307,rt225,(90139084,3029716),rt582,rt582,rt580,rt581],
quote90 11937 149042435919 856641946 219256805 1169025 0 0 0 0 0 0 [rt3,rt11,rt1,rt3,rt3,rt1,rt1,rt121,rt5,rt2,rt514,rt1,rt1,rt2,rt0,rt3,rt0,rt2,rt2,rt397,rt398,rt583,rt584,rt350,rt351] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt59,rt59,rt59,rt115,rt115,rt115,rt59,rt115,rt115,rt115,rt59,rt115,rt399,rt585,rt586,rt350,rt351],
quote90 0 148971665069 0 218794581 1171637 0 0 0 0 0 0 [rt3,rt3,rt3,rt11,rt3,rt3,rt3,rt271,rt3,rt1,rt0,rt0,rt0,rt2,rt2,rt0,rt0,rt2,rt1,rt712,rt713,(190549017,1363875),(117693561,2287230),rt587,rt588] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt201,rt201,rt201,rt116,rt116,rt116,rt201,rt116,rt116,rt116,rt201,rt116,rt714,(107223418,2525319),(109560870,2469552),rt587,rt588],
quote90 11937 147431854901 864041411 202924386 1261313 0 0 0 0 0 0 [rt1,rt1,rt1,rt3,rt1,rt3,rt1,rt121,rt1,rt2,rt514,rt5,rt2,rt0,rt5,rt1,rt2,rt5,rt0,rt397,rt398,rt583,rt584,rt350,rt351] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt59,rt59,rt59,rt117,rt117,rt117,rt59,rt117,rt117,rt117,rt59,rt117,rt399,rt585,rt586,rt350,rt351]]
private theorem success : checkAll pk2_29_25_25_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨31618947269813276,50089942980750608,45445938940554120,57674609965690032,40278610982216512,53999297120790776,52206293650854960,59684655103627808⟩,⟨31618946301806252,46691762098630008,41021300637910024,52630264247675512,37417828252076272,49894855943747488,45955318667579856,54968494172192784⟩,⟨15812334506529160,35524772667001400,37702822110340416,45031434149617000,33046765159156060,42069763028135792,41125808001612120,47485811333114352⟩,⟨15812315321746752,33484343216485896,37487789608679784,44272839332698944,29334548818803136,41135784414809872,41125788816829712,46827476014018560⟩,⟨12760463412547774,31236412726459336,35517271070995464,42303082529842480,26536435340423996,38777667164635424,39590922138632656,45186563025987544⟩,⟨12760461117250646,31008668746204908,30965907244008796,40089746273868720,24970981689686392,37920704137727376,36296600297365960,43471254821539168⟩,⟨10037602195129244,27612681149247580,30965886537641612,38391791398267520,24031690170054920,34903213169878468,35886526279202068,41848021393920536⟩,⟨10037602043816932,27612680997935268,28349850843515252,37044402465827712,22865516020832136,34295668683513580,33900103216685428,40651960402205032⟩,⟨4159142264967561,25715097164527116,25733791670577752,35477415434543728,17817823895254586,32607545826846436,31083621631445628,38834374045231384⟩,⟨4159141473307297,23286256384184084,25733790878917488,34379541542718288,17817823103594322,30941097493598360,31083620839785364,37961049037933288⟩,⟨4159141190362369,23286256101239156,25733790595972560,34379541259773360,17817822820649394,30941097210653432,31083620556840436,37961048754988360⟩,⟨3151445603682663,20918116055156768,25733769538855872,33309093929995620,17784365201880754,29316289800488628,31083599499723748,37109536587624784⟩,⟨3151443131359595,20918113582833700,21970046410670604,27709117365589900,16700442759320792,28694200384066900,28356168232049840,35472383267649668⟩,⟨1810893204,9210384584646158,14442604859739008,20673286210562264,11280842668929120,19727858644060572,19993368626146220,25698595139551848⟩,⟨1696981224,6222350997279646,6255966436425354,12478315736723776,7872984667115133,14168190396090674,14128949406559262,20424155135534800⟩]
private theorem credit : claim92 pk2_29_25_25_0 mn introIndices startCap (flat92 60880703980374080) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_25_25_0 lg 60880703980374080 ≤ 102646991223962383 := by decide +kernel
theorem cert : Cert pk2_29_25_25_0 vx1 102646991223962383 := approve _ lg mn tickets _ success 60880703980374080 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_25_25_0 102646991223962383 ≤ 106253348120715082 := by decide +kernel
end pk2_29_25_25_0_v
namespace pk2_29_25_8_0_v
private def lg : Ledger := ⟨vx1,vx31,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx47,
vx80,
vx0,
vx32,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,169979526249,11147648797,124368312],
![11031341591429,514586764195,165491706236,1924431048],
vx0,
![31297819838112,481469939999,0,0],
![22909134300221,168625189342,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706973995873,147432658804,25872311412,531600714]
  | some i => match i.val with
    | 1 => ![339162358798,51041128462,8669967115,546763225]
    | 3 => vx79
    | 4 => ![1439923268122,52578385776,19735360615,354778694]
    | 5 => vx49
    | 7 => vx49
    | 9 => ![2194313509803,147460737057,24444981988,669398135]
    | 10 => vx49
    | 12 => ![2136767942187,148755285993,25650400082,686628785]
    | 13 => ![2044025245432,144073304069,19536084092,714399710]
    | 15 => ![2342662247432,148253501149,25263679832,624978740]
    | 16 => ![3153358730432,155025992846,30138694911,452860732]
    | 17 => vx49
    | 18 => ![2204232162432,145718016426,22503246608,666429330]
    | 23 => ![2706973995873,149043248445,25872311412,531600714]
    | 24 => ![2701267308723,148972475668,25817769024,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt5,rt2,rt0,(179420865,1456100),rt692,rt693,rt2,rt694,rt0,rt3,rt695,rt3,rt1,rt3,(243893898,1029810),rt2,(194152371,1334012),rt0,rt1,rt696,rt697,(237102148,1068188),rt589,rt202,rt145] [rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt193,rt193,rt193,rt94,rt94,rt94,rt193,rt94,rt94,rt94,rt193,rt94,rt94,rt352,rt352,rt202,rt145],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt1,rt1,rt1,rt1,rt1,rt698,rt0,rt699,rt2,rt0,rt0,rt0,rt2,rt0,rt1,rt1,rt0,rt0,rt0,rt700,rt701,(244935586,1023924),(151285699,1749454),rt893,rt894] [rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt194,rt194,rt194,rt112,rt112,rt112,rt194,rt112,rt112,rt112,rt194,rt112,rt702,rt895,rt895,rt893,rt894],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt3,rt1,rt3,rt3,rt3,(231385536,1100490),rt3,(141402258,1882575),rt2,rt1,(209157487,1226092),rt5,rt2,rt0,rt0,rt2,rt0,rt0,rt2,(95474212,2849202),(57561849,4818109),rt3,(158895439,1662499),rt896,rt897] [rt217,rt217,rt217,rt217,rt217,rt217,rt217,rt217,rt308,rt308,rt308,rt226,rt226,rt226,rt308,rt226,rt226,rt226,rt308,rt226,(94393659,2882265),rt898,rt898,rt896,rt897],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt7,rt0,rt5,rt5,rt0,rt2,rt0,rt33,rt12,rt0,rt2,rt1,rt2,rt2,rt7,rt169,rt5,rt21,rt5,rt195,rt196,(251841648,987399),rt400,rt249,rt250] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt22,rt22,rt22,rt15,rt15,rt15,rt22,rt15,rt15,rt15,rt22,rt15,rt197,rt251,rt251,rt249,rt250],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt5,rt1,rt2,(296001220,832137),rt1,rt53,rt1,rt33,rt1,rt2,rt0,rt3,rt5,rt11,rt1,rt5,rt0,rt0,rt5,rt195,rt196,rt1,rt400,rt249,rt250] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt22,rt22,rt22,rt15,rt15,rt15,rt22,rt15,rt15,rt15,rt22,rt15,rt197,rt251,rt251,rt249,rt250],
quote90 11937 147459936734 3780982872 207160793 1237375 0 0 0 0 0 0 [rt0,rt3,rt0,rt3,rt3,(246918947,1012717),rt3,(150894898,1753919),rt0,rt3,rt0,rt3,rt2,rt3,rt1,rt0,rt3,rt1,rt1,(99092583,2744246),(54789419,5068198),rt3,(157250818,1681291),rt899,rt900] [rt284,rt284,rt284,rt284,rt284,rt284,rt284,rt284,rt401,rt401,rt401,rt320,rt320,rt320,rt401,rt320,rt320,rt320,rt401,rt320,(89847248,3039830),rt901,rt901,rt899,rt900],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt169,rt0,rt7,rt0,rt0,rt53,rt1,rt33,rt2,rt0,rt0,rt2,rt1,rt0,rt0,rt0,rt0,rt0,rt2,rt195,rt196,rt1,rt400,rt249,rt250] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt22,rt22,rt22,rt15,rt15,rt15,rt22,rt15,rt15,rt15,rt22,rt15,rt197,rt251,rt251,rt249,rt250],
quote90 11937 148754497309 3497980887 217376200 1179651 0 0 0 0 0 0 [rt2,rt1,rt3,rt3,rt0,rt3,rt3,rt703,rt2,rt5,(223297826,1146191),rt2,rt1,rt1,rt0,rt2,rt0,rt1,rt0,rt704,rt705,rt1,(156600057,1688728),rt902,rt903] [rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt198,rt198,rt198,rt97,rt97,rt97,rt198,rt97,rt97,rt97,rt198,rt97,rt97,rt904,rt904,rt902,rt903],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt0,rt1,rt5,rt1,rt5,rt2,rt1,rt33,rt5,rt2,rt5,rt5,rt0,rt7,rt1,rt7,rt12,rt2,rt5,rt195,rt196,rt1,rt400,rt249,rt250] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt22,rt15,rt15,rt15,rt7,rt15,rt15,rt15,rt22,rt15,rt197,rt251,rt251,rt249,rt250],
quote90 11937 148252713015 3435608548 214098910 1198170 0 0 0 0 0 0 [rt5,rt2,rt7,rt2,rt0,rt5,rt2,rt2,rt2,rt2,rt1,rt1,rt12,rt1,rt21,rt1,rt2,rt5,rt7,rt706,rt707,rt3,(158928439,1662122),rt905,rt906] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt199,rt199,rt199,rt113,rt113,rt113,rt199,rt113,rt113,rt113,rt199,rt113,rt708,rt907,rt907,rt905,rt906],
quote90 1758 155025191008 6040582 202924386 1261313 0 0 0 0 0 0 [rt3,rt0,rt2,rt0,rt1,rt3,rt3,rt270,rt2,rt2,rt908,rt1,rt2,rt0,rt0,rt11,rt0,rt5,rt0,rt709,rt710,rt3,(168096309,1557362),rt909,rt910] [rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt200,rt200,rt200,rt114,rt114,rt114,rt200,rt114,rt114,rt114,rt200,rt114,rt711,rt911,rt911,rt909,rt910],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt0,rt53,rt0,rt33,rt12,rt0,rt21,rt0,rt1,rt1,rt0,rt2,rt2,rt1,rt2,rt195,rt196,rt1,rt400,rt249,rt250] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt22,rt22,rt22,rt15,rt15,rt15,rt22,rt15,rt15,rt15,rt22,rt15,rt197,rt251,rt251,rt249,rt250],
quote90 11937 145717227924 4335839389 190705409 1362579 0 0 0 0 0 0 [rt0,rt1,rt0,rt1,rt3,rt1,rt3,(138908878,1920146),rt1,rt3,rt1,rt1,rt0,rt3,rt0,rt1,rt1,rt0,rt0,(94523794,2877755),(54978505,5049679),(254774873,977086),(157362985,1680010),rt912,rt913] [rt285,rt285,rt285,rt285,rt285,rt285,rt285,rt285,rt402,rt402,rt402,rt321,rt321,rt321,rt402,rt321,rt321,rt321,rt402,rt321,(90157323,3029084),rt914,rt914,rt912,rt913],
quote90 11937 149042435919 856641946 219256805 1169025 0 0 0 0 0 0 [rt1,rt3,rt3,rt11,rt11,rt3,rt3,rt121,rt5,rt2,rt1,rt0,rt0,rt0,rt0,rt3,rt0,rt1,rt0,rt397,rt398,rt3,rt915,rt477,rt478] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt59,rt59,rt59,rt115,rt115,rt115,rt59,rt115,rt115,rt115,rt59,rt115,rt399,rt479,rt479,rt477,rt478],
quote90 0 148971665069 0 218794581 1171637 0 0 0 0 0 0 [rt1,rt11,rt1,rt3,rt1,rt3,rt3,rt271,rt3,rt2,rt0,rt0,rt1,rt0,rt5,rt3,rt5,rt0,rt0,rt712,rt713,rt1,(162983775,1615782),rt916,rt917] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt201,rt201,rt201,rt116,rt116,rt116,rt201,rt116,rt116,rt116,rt201,rt116,rt714,rt918,rt918,rt916,rt917],
quote90 11937 147431854901 2124575134 219256805 1169025 0 0 0 0 0 0 [rt1,rt3,rt0,rt3,rt3,rt3,rt0,rt121,rt2,rt2,rt1,rt1,rt2,rt0,rt0,rt0,rt0,rt2,rt0,rt397,rt398,rt0,rt915,rt477,rt478] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt59,rt59,rt59,rt117,rt117,rt117,rt59,rt117,rt117,rt117,rt59,rt117,rt399,rt479,rt479,rt477,rt478]]
private theorem success : checkAll pk2_29_25_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33828174493866524,52299170204803856,47655166164607368,59883837189743280,42487838206269760,56208524344844024,54415520874908208,61893882327681064⟩,⟨33828173525865212,48900989322688968,43230527861968984,54839491471734472,39627055476135240,52104083167806448,48164545891638816,57177721396251744⟩,⟨25752666238412312,36841366093030584,39912048097852720,47240660137129320,35227282442600928,44282303719248872,43335033989124432,49695037320626672⟩,⟨18021553229715428,35693581124454564,39697027516648448,46482077240667616,31543786726771816,43345022322778552,43335026724798376,49036713921987224⟩,⟨14969714513823596,33445663827735164,37726522172271280,44512333631118304,28745686441699824,40986918265911256,41800173239908472,47395814127263376⟩,⟨14969711408183772,33217919037138040,33175157534941924,42298996564801848,27180231980619520,40129954428660512,38505850588299088,45680505112472296⟩,⟨12246865409966344,29821944364084684,33175149752478716,40601054613104616,26240953384892024,37112476384715576,38095789494039176,44057284608757640⟩,⟨12246865190046568,29821944144164908,30559113989744896,39253665612057352,25074779167061772,36504931829743224,36109366362915064,42861223548434672⟩,⟨6368419927750290,27924374827309848,27943069333360492,37686693097326464,20027101558037324,34816823489629172,33292899294228364,41043651708014128⟩,⟨6368419136093294,25495534046970084,27943068541703496,36588819205504288,20027100766380328,33150375156384364,33292898502571368,40170326700719296⟩,⟨6368418853149062,25495533764025852,27943068258759264,36588818922560056,20027100483436096,33150374873440132,33292898219627136,40170326417775064⟩,⟨5360736686028061,23127407137502164,27943060621201272,35518385012341012,19993656284226156,31525580882834020,33292890582069144,39318827669970184⟩,⟨5360732083380741,23127402534854844,24179335362691748,29918406317611044,18909731711341940,30903489336088044,30565457184070988,37681672219670816⟩,⟨5360731897061293,10557951418898190,16651893864647898,22882575215471152,13490131673838012,21937147648969464,22202657631055112,27907884144460736⟩,⟨1725738708,6454520101864138,7262046775838338,13716565151963768,8844024284334856,15371399089137406,16106069334434486,22633444139237032⟩]
private theorem credit : claim92 pk2_29_25_8_0 mn introIndices startCap (flat92 63089936777573728) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_25_8_0 lg 63089936777573728 ≤ 105191489471628429 := by decide +kernel
theorem cert : Cert pk2_29_25_8_0 vx1 105191489471628429 := approve _ lg mn tickets _ success 63089936777573728 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_25_8_0 105191489471628429 ≤ 108979657628236496 := by decide +kernel
end pk2_29_25_8_0_v
namespace pk2_29_28_12_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx41,
vx0,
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
![0,655506138613,267293517,1781529878],
![11347281053684,0,181231453020,0],
vx0,
![31297819838112,500448590387,0,0],
vx59] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx11
  | some i => match i.val with
    | 1 => ![339162358799,51041092863,8669967027,546762934]
    | 3 => vx82
    | 4 => vx83
    | 5 => ![1294739457736,116673552248,19536075448,714398328]
    | 7 => vx12
    | 9 => ![1387678220734,118380345744,21126235754,665067500]
    | 10 => vx12
    | 12 => vx84
    | 13 => vx12
    | 15 => vx85
    | 16 => vx86
    | 17 => vx12
    | 18 => ![1379542816444,118226693076,20950723048,669321950]
    | 23 => vx11
    | 24 => vx11
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt0,rt2,rt433,rt2,rt358,rt359,rt360,rt2,rt1,rt619,rt2,rt620,rt0,rt781,rt2,rt2,rt0,(218157244,1175238),rt621,rt622,(237102148,1068188),rt589,rt202,rt145] [rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt177,rt177,rt177,rt76,rt76,rt76,rt177,rt76,rt76,rt76,rt177,rt76,rt76,rt352,rt352,rt202,rt145],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt1,(267352056,932865),rt1,rt1,rt0,rt361,rt1,rt362,rt1,rt0,rt783,rt1,rt0,rt3,rt2,rt0,rt2,rt0,rt2,rt623,rt624,rt1,(150452594,1758973),rt371,rt372] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt178,rt178,rt178,rt100,rt100,rt100,rt178,rt100,rt100,rt100,rt178,rt100,rt625,rt590,rt590,rt371,rt372],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [(301734988,811977),rt368,rt3,rt427,rt611,rt363,rt364,rt365,rt2,rt1,rt626,rt11,rt0,rt11,rt0,rt2,rt0,rt0,rt0,rt627,rt628,(241779895,1041756),(149336571,1771726),rt373,rt374] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt179,rt179,rt179,rt101,rt101,rt101,rt179,rt101,rt101,rt101,rt179,rt101,rt629,rt591,rt591,rt373,rt374],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt0,rt2,rt2,rt1,rt5,rt73,rt0,rt58,rt12,rt2,rt377,rt0,rt5,rt0,rt2,rt7,rt21,rt5,rt7,rt180,rt181,(247178774,1011249),rt309,rt65,rt145] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt25,rt25,rt5,rt13,rt13,rt13,rt25,rt13,rt13,rt13,rt25,rt13,rt182,rt153,rt153,rt65,rt145],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt0,rt1,rt0,rt3,rt3,rt73,rt435,rt58,rt5,rt1,rt377,rt1,rt0,rt1,rt1,rt0,rt0,rt1,rt1,rt180,rt181,rt1,rt309,rt65,rt66] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt25,rt25,rt25,rt13,rt13,rt13,rt25,rt13,rt13,rt13,rt25,rt13,rt182,rt153,rt153,rt65,rt66],
quote90 11937 118379564233 4841453720 169229049 1544419 0 0 0 0 0 0 [rt1,rt3,rt5,(320094428,747426),(289400446,855344),rt1,rt3,rt630,rt2,rt1,rt0,rt0,rt0,rt0,rt1,rt0,rt631,rt0,rt3,rt632,rt633,(248880388,1001633),(153722226,1721612),rt375,rt376] [rt77,rt77,rt77,rt77,rt77,rt77,rt77,rt77,rt183,rt183,rt183,rt78,rt78,rt78,rt183,rt78,rt78,rt78,rt183,rt78,rt78,rt592,rt592,rt375,rt376],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt169,rt0,rt7,rt0,rt2,rt73,rt0,rt58,rt2,rt21,rt377,rt12,rt0,rt1,rt2,rt1,rt2,rt1,rt5,rt180,rt181,rt2,rt309,rt65,rt66] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt7,rt5,rt13,rt13,rt13,rt5,rt13,rt13,rt13,rt25,rt13,rt182,rt153,rt153,rt65,rt66],
quote90 11937 118835590547 4635013647 172173387 1516164 0 0 0 0 0 0 [rt1,rt3,rt3,rt3,rt2,(217147235,1180945),rt1,rt634,rt0,rt2,rt635,rt1,rt3,rt2,rt2,rt3,rt2,rt3,rt0,rt636,rt637,(249322432,999136),(153995257,1718492),rt378,rt379] [rt79,rt79,rt79,rt79,rt79,rt79,rt79,rt79,rt310,rt2,rt2,rt80,rt80,rt80,rt2,rt80,rt80,rt80,rt310,rt80,rt80,rt593,rt593,rt378,rt379],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt1,rt0,rt2,rt0,rt0,rt0,rt2,rt58,rt2,rt0,rt5,rt2,rt5,rt5,rt0,rt7,rt21,rt0,rt0,rt180,rt181,rt0,rt309,rt65,rt66] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt25,rt25,rt25,rt13,rt13,rt13,rt25,rt13,rt13,rt13,rt25,rt13,rt182,rt153,rt153,rt65,rt66],
quote90 11937 120999376373 4485854318 183111233 1425516 0 0 0 0 0 0 [rt21,rt0,rt7,rt2,rt1,rt2,rt1,rt5,rt0,rt0,rt2,rt0,rt21,rt0,rt5,rt0,rt0,rt5,rt5,rt638,rt639,rt3,(155009532,1706902),rt380,rt919] [rt81,rt81,rt81,rt81,rt81,rt81,rt81,rt81,rt2,rt273,rt273,rt82,rt82,rt82,rt273,rt82,rt82,rt82,rt2,rt82,rt82,rt594,rt594,rt380,rt919],
quote90 11937 135333703000 978254713 238419233 1060745 0 0 0 0 0 0 [rt3,rt1,rt1,rt3,rt3,rt3,rt3,rt640,rt1,rt1,rt1,rt3,rt0,rt1,rt0,rt1,rt0,rt2,rt0,rt641,rt642,rt1,(160138288,1648297),rt381,rt382] [rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt184,rt184,rt184,rt102,rt102,rt102,rt184,rt102,rt102,rt102,rt184,rt102,rt643,rt595,rt595,rt381,rt382],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt2,rt0,rt2,rt2,rt1,rt73,rt2,rt58,rt21,rt2,rt5,rt2,rt2,rt1,rt1,rt12,rt5,rt0,rt2,rt180,rt181,rt5,rt309,rt65,rt66] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt25,rt25,rt25,rt13,rt13,rt13,rt25,rt13,rt13,rt13,rt25,rt13,rt182,rt153,rt153,rt65,rt66],
quote90 11937 118225901120 5248546851 168236922 1555755 0 0 0 0 0 0 [rt1,rt11,rt0,rt3,rt3,rt1,rt1,(129325399,2064552),rt1,rt3,rt0,rt0,rt5,rt2,rt3,rt1,rt0,rt1,rt3,(80872354,3388377),(42663042,6547477),(248731436,1002475),(153630225,1722663),rt533,rt534] [rt205,rt205,rt205,rt205,rt205,rt205,rt205,rt205,rt299,rt299,rt299,rt221,rt221,rt221,rt299,rt221,rt221,rt221,rt299,rt221,(69961628,3937495),rt920,rt920,rt533,rt534],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt3,rt1,rt1,rt122,rt1,rt1,rt436,rt3,rt1,rt3,rt0,rt5,rt2,rt0,rt0,rt296,rt297,rt3,rt422,rt146,rt147] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt36,rt36,rt36,rt23,rt23,rt23,rt36,rt23,rt23,rt23,rt36,rt23,rt298,rt266,rt266,rt146,rt147],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt1,rt1,rt3,rt1,rt3,rt1,rt3,rt122,rt2,rt11,rt436,rt3,rt0,rt0,rt0,rt0,(244945315,1023869),rt1,rt2,rt296,rt297,rt3,rt422,rt146,rt147] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt36,rt36,rt36,rt23,rt23,rt23,rt36,rt23,rt23,rt23,rt36,rt23,rt298,rt266,rt266,rt146,rt147],
quote90 11937 122988577743 3939905201 192451227 1348110 0 0 0 0 0 0 [rt11,rt11,rt3,rt3,rt3,rt231,rt1,rt122,rt0,rt0,rt436,rt1,rt2,rt1,rt0,rt1,rt5,rt2,rt0,rt296,rt297,rt1,rt422,rt146,rt147] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt36,rt36,rt36,rt23,rt23,rt23,rt36,rt23,rt23,rt23,rt36,rt23,rt298,rt266,rt266,rt146,rt147]]
private theorem success : checkAll pk2_29_28_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨24582365316688496,43053361027625832,38409356987429344,50638028012565272,33242029029091744,46962715167666000,45169711697730192,52648073150503040⟩,⟨24582364807364160,39655180604187920,33984719143467940,45593682753233424,30381246757634188,42858274449305408,38918737173137768,47931912677750696⟩,⟨15606020464031340,32219133396024852,30666240671541808,37994852710818400,28247102076758556,36011080951905616,34089226562813488,40449229894315760⟩,⟨15605999238740644,30499509253212024,30666219446251112,37236255853392064,26448034982373988,35207419807959348,34089205337522792,39790892534711672⟩,⟨13139658940578498,28605007704877904,29297084760451984,35691830862978736,24278142236434376,33533170129621420,32964964225896832,38315430984192128⟩,⟨13139658813662710,28605007577962116,26065599469561504,34274466104442780,23012405371353148,32973151545348412,30641008765687760,37008465892962264⟩,⟨10684258043594488,25726903563538624,26065576054772204,32746783652220420,22131959679466576,30704635659674260,30289030789657980,35586799302053576⟩,⟨10684257230150976,25726902750095112,24142910489931476,31869297827691688,21177983729700388,30289823838219440,28842188954314784,34717592182844240⟩,⟨5717230931147530,25082904926156624,22220219282070024,30798473587071764,17008915796689106,29178789014467964,26671249876352900,33373192640751880⟩,⟨5717230314882126,22900856535805684,22220218665804620,29831909105454056,17008915180423702,27807535077889448,26671249260087496,32618043543990816⟩,⟨5717229869603866,22900856090527424,22220218220526360,29831908660175796,17008914735145442,27807534632611188,26671248814809236,32618043098712556⟩,⟨5457124415668340,20773335442474064,22002042116842868,28889484823137332,17008890666825478,26470538576985944,26671224746489272,31881749261909324⟩,⟨5457122888125576,20773333914931300,19244554305771020,26190424911941040,16153202750308112,26048522002442304,24629998657528604,30724835764306836⟩,⟨5457122475102576,11211969155640894,13729581325689842,19809012862759260,11874770392412098,18999332645334044,18235400459246380,23365542387730800⟩,⟨4410608248,6051874881442489,5967802762544914,12019673233379154,7244526217747611,13363450284855516,13212324569684278,19331248636792180⟩]
private theorem credit : claim92 pk2_29_28_12_0 mn introIndices startCap (flat92 53844117967072960) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_28_12_0 lg 53844117967072960 ≤ 91793352021051309 := by decide +kernel
theorem cert : Cert pk2_29_28_12_0 vx1 91793352021051309 := approve _ lg mn tickets _ success 53844117967072960 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_28_12_0 91793352021051309 ≤ 95730507364809320 := by decide +kernel
end pk2_29_28_12_0_v
namespace pk2_29_28_4_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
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
![0,67848463149,0,0],
![11721002441703,572270191568,149137358476,1697033715],
vx0,
![30506618134902,616624720642,30962751827,0],
vx15] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx87
  | some i => match i.val with
    | 1 => ![339162323400,51041121340,8669967151,546762934]
    | 3 => ![693339279801,59411799342,14014070245,259534836]
    | 4 => ![594651716801,55292408863,12524991377,305435323]
    | 5 => vx36
    | 7 => vx36
    | 9 => ![1389164622483,118408418862,20960835780,664290286]
    | 10 => vx36
    | 12 => ![1413776687452,118873306138,21332201082,651420038]
    | 13 => vx36
    | 15 => ![1501512164384,121048412673,22932212721,612627364]
    | 16 => ![1956567858452,135393372024,29522269594,489509318]
    | 17 => vx36
    | 18 => ![1383724224123,118305673662,20878747871,667135400]
    | 23 => vx87
    | 24 => vx87
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt644,rt0,rt433,rt2,rt358,rt359,rt360,rt5,(279419386,890437),rt794,rt2,(236431767,1071976),rt2,rt1,rt5,(181990250,1434806),rt0,(244801041,1024684),rt606,rt607,rt1,rt366,rt170,rt220] [rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt172,rt172,rt172,rt70,rt70,rt70,rt172,rt70,rt70,rt70,rt172,rt70,rt70,rt171,rt171,rt170,rt220],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt5,rt3,rt5,rt1,(227066131,1124897),rt361,rt1,rt362,rt1,rt0,rt608,rt3,rt1,rt1,rt0,rt5,rt0,rt0,rt1,rt609,rt610,rt1,(163313045,1612020),rt848,rt849] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt173,rt173,rt173,rt71,rt71,rt71,rt173,rt71,rt71,rt71,rt173,rt71,rt71,rt850,rt850,rt848,rt849],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt3,rt368,rt1,rt427,rt1,rt363,rt364,rt365,rt0,rt2,rt795,rt3,rt2,rt1,rt0,rt2,rt0,rt5,rt0,rt612,rt613,rt1,(162197021,1624772),rt851,rt852] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt174,rt174,rt174,rt72,rt72,rt72,rt174,rt72,rt72,rt72,rt174,rt72,rt72,rt853,rt853,rt851,rt852],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt2,rt2,rt0,rt1,rt1,rt2,rt2,rt58,rt7,rt0,rt0,rt2,rt21,rt3,rt12,rt2,rt7,rt2,rt2,rt175,rt176,rt0,rt468,rt245,rt246] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt41,rt2,rt2,rt10,rt10,rt10,rt41,rt10,rt10,rt10,rt41,rt10,rt10,rt247,rt247,rt245,rt246],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt0,rt1,rt0,rt3,rt3,rt73,rt1,rt58,rt0,rt0,rt0,rt11,rt1,rt0,rt3,rt2,rt2,rt0,rt0,rt175,rt176,rt1,rt468,rt245,rt246] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt41,rt41,rt41,rt10,rt10,rt10,rt41,rt10,rt10,rt10,rt41,rt10,rt10,rt247,rt247,rt245,rt246],
quote90 11937 118407637067 4840429991 169410302 1542348 0 0 0 0 0 0 [rt2,rt1,rt0,rt3,(287134693,863311),(211725552,1211581),rt3,(129387823,2063612),rt2,rt0,rt0,rt0,rt0,rt0,rt1,rt2,(245997541,1017923),rt5,rt3,(87980264,3104534),(57401571,4832258),rt3,(166599484,1574466),rt854,rt855] [rt279,rt279,rt279,rt279,rt279,rt279,rt279,rt279,rt717,rt717,rt717,rt483,rt483,rt483,rt717,rt483,rt483,rt483,rt717,rt483,rt483,rt857,rt857,rt854,rt855],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt2,rt1,rt7,rt0,rt0,rt73,rt2,rt58,rt0,rt2,rt0,rt5,rt2,rt0,rt0,rt1,rt2,rt0,rt0,rt175,rt176,rt0,rt5,rt245,rt246] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt7,rt10,rt10,rt10,rt7,rt10,rt10,rt10,rt5,rt10,rt10,rt247,rt247,rt245,rt246],
quote90 11937 118872510904 4633610532 172411763 1514188 0 0 0 0 0 0 [rt2,rt1,rt3,rt796,rt0,rt516,rt3,rt517,rt2,rt3,rt735,rt1,rt1,rt1,rt2,rt0,rt0,rt3,rt1,rt614,rt615,rt1,(166877812,1571286),rt858,rt859] [rt63,rt63,rt63,rt63,rt63,rt63,rt63,rt63,rt229,rt2,rt229,rt74,rt74,rt74,rt229,rt74,rt74,rt74,rt229,rt74,rt74,rt860,rt860,rt858,rt859],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt0,rt2,rt5,rt2,rt0,rt73,rt0,rt58,rt5,rt0,rt5,rt12,rt0,rt7,rt0,rt5,rt7,rt5,rt0,rt175,rt176,rt2,rt468,rt245,rt246] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt41,rt2,rt41,rt10,rt10,rt10,rt2,rt10,rt10,rt10,rt2,rt10,rt10,rt247,rt247,rt245,rt246],
quote90 11937 121047567149 4483997218 183111237 1425516 0 0 0 0 0 0 [rt5,rt1,rt5,rt1,rt0,rt0,rt2,(141556816,1880246),rt2,rt1,rt2,rt0,rt7,rt0,rt7,rt1,rt12,rt12,rt5,(92618798,2943776),(59543321,4653899),rt3,(167869983,1559948),rt861,rt862] [rt280,rt280,rt280,rt280,rt280,rt280,rt280,rt280,rt5,rt0,rt0,rt484,rt484,rt484,rt0,rt484,rt484,rt484,(174172538,1499596),rt484,rt484,rt863,rt863,rt861,rt862],
quote90 11937 135392576966 974743156 238605832 1059691 0 0 0 0 0 0 [rt1,rt3,rt1,rt3,rt3,rt3,rt3,rt518,rt2,rt2,rt0,rt3,rt0,rt1,rt2,rt0,rt1,rt0,rt2,rt616,rt617,rt1,(173016042,1509180),rt864,rt865] [rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt1,rt269,rt269,rt75,rt75,rt75,rt269,rt75,rt75,rt75,rt269,rt75,rt75,rt866,rt866,rt864,rt865],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt2,rt1,rt2,rt1,rt1,rt73,rt0,rt58,rt7,rt0,rt7,rt3,rt2,rt2,rt0,rt12,rt1,rt2,rt1,rt175,rt176,rt2,rt468,rt245,rt246] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt2,rt41,rt10,rt10,rt10,rt2,rt10,rt10,rt10,rt41,rt10,rt10,rt247,rt247,rt245,rt246],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt0,rt1,rt1,rt1,rt1,rt791,rt3,rt489,rt0,rt3,rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt2,rt3,rt747,rt748,rt1,(166537962,1575169),rt867,rt868] [rt49,rt49,rt49,rt49,rt49,rt49,rt49,rt49,rt230,rt230,rt230,rt126,rt126,rt126,rt230,rt126,rt126,rt126,rt230,rt126,rt126,rt870,rt870,rt867,rt868],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt3,rt11,rt3,rt3,rt3,rt231,rt3,rt122,rt0,rt0,rt0,rt3,rt1,rt3,rt0,rt1,rt5,rt2,rt2,rt292,rt293,rt3,rt560,rt346,rt347] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt38,rt38,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt348,rt348,rt346,rt347],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt3,rt3,rt11,rt3,rt1,rt231,rt1,rt122,rt2,rt3,rt2,rt1,rt0,rt2,rt0,rt0,rt0,rt2,rt2,rt292,rt293,rt3,rt560,rt346,rt347] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt38,rt38,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt348,rt348,rt346,rt347],
quote90 11937 122988577743 3939905201 192451227 1348110 0 0 0 0 0 0 [rt0,rt11,rt3,rt1,rt3,rt231,rt1,rt122,rt5,rt2,rt2,rt3,rt1,rt3,rt2,rt2,rt0,rt2,rt0,rt292,rt293,rt3,rt560,rt346,rt347] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt38,rt38,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt348,rt348,rt346,rt347]]
private theorem success : checkAll pk2_29_28_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨24582260557457964,43053256268395296,38409252228198816,50637923253334736,33241924269861212,46962610408435472,45169606938499664,52647968391272512⟩,⟨24582260056522540,39655075853346304,33984614392626320,45593578002391808,30381142006792568,42858169698463792,38918632422296144,47931807926909072⟩,⟨22891995678517296,31377778709682196,30666135922302464,37994747961579056,28246997327519212,36010976202666272,34089121813574144,40449125145076416⟩,⟨15605913209783084,30499423224254464,30666133417293552,37236169824434504,26447948953416428,35207333779001788,34089119308565232,39790806505754112⟩,⟨13139593978918894,28604942743218300,29297019798792380,35691765901319132,24278077274774772,33533105167961816,32964899264237228,38315366022532520⟩,⟨13139593441009358,28604942205308764,26065534096908152,34274400731789428,23012339998699796,32973086172695060,30640943393034408,37008400520308912⟩,⟨10684213454370356,25726858974314492,26065531465548072,32746739062996288,22131915090242444,30704591070450128,30288986200433848,35586754712829444⟩,⟨10684212694987504,25726858214931640,24142865954768004,31869253292528216,21177939194536916,30289779303055968,28842144419151312,34717547647680768⟩,⟨5717209986197754,25082883981206848,22220198337120248,30798452642121988,17008894851739330,29178768069518188,26671228931403124,33373171695802104⟩,⟨5717208676817262,22900834897740820,22220197027739756,29831887467389192,17008893542358838,27807513439824584,26671227622022632,32618021905925952⟩,⟨5717208521649494,22900834742573052,22220196872571988,29831887312221424,17008893387191070,27807513284656816,26671227466854864,32618021750758184⟩,⟨5457124394846736,20773335421652460,22002042096021264,28889484802315728,17008890646003874,26470538556164340,26671224725667668,31881749241087720⟩,⟨5457122430283288,20773333457089012,19244553847928732,26190424454098752,16153202292465824,26048521544600016,24629998199686316,30724835306464548⟩,⟨4113999692,14502565479647598,10441048540129368,19809012398574824,11874769928227654,18999332181149600,18235399995061936,23365541923546356⟩,⟨3944928988,6051874415763229,5967802296865654,12019672767699896,7244525752068351,13363449819176256,13212324104005018,19331248171112920⟩]
private theorem credit : claim92 pk2_29_28_4_0 mn introIndices startCap (flat92 53844019042394416) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_28_4_0 lg 53844019042394416 ≤ 93827922495837454 := by decide +kernel
theorem cert : Cert pk2_29_28_4_0 vx1 93827922495837454 := approve _ lg mn tickets _ success 53844019042394416 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_28_4_0 93827922495837454 ≤ 97765077839595465 := by decide +kernel
end pk2_29_28_4_0_v
namespace pk2_29_28_8_0_v
private def lg : Ledger := ⟨vx1,vx9,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![753975032177,20926353985,15487966323,0],
![0,95522673436,0,0],
vx0,
vx62,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,674057863388,6336373607,1917912883],
![11206419688512,0,131147715485,0],
![0,0,41848101497,0],
![31297819838112,648452024272,0,0],
vx19] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx88
  | some i => match i.val with
    | 1 => ![339162358799,51041099859,8669967031,546763208]
    | 3 => ![738601132802,59411246451,13243075954,259539130]
    | 4 => ![913922993802,70536561415,17637112096,193560012]
    | 5 => vx10
    | 7 => vx10
    | 9 => ![1811201466978,132967047845,24377708440,672076890]
    | 10 => vx10
    | 12 => ![1791446454649,132825838805,23662600601,679915474]
    | 13 => ![1706379840978,131726208490,19536080265,714398328]
    | 15 => ![1904720345299,133636699940,24762888245,637259104]
    | 16 => ![2601166646400,145707436529,29780347100,458260324]
    | 17 => vx10
    | 18 => ![1775597250775,132414995728,22778739056,686204150]
    | 23 => vx88
    | 24 => vx88
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt0,rt5,rt0,rt5,rt411,rt412,rt413,rt1,(270892183,920418),(138238780,1930243),rt3,rt1,rt3,(221639058,1155564),rt5,rt0,rt5,(237330306,1066899),rt749,rt750,rt1,rt589,rt202,rt145] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt232,rt232,rt232,rt127,rt127,rt127,rt232,rt127,rt127,rt127,rt232,rt127,rt127,rt352,rt352,rt202,rt145],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt1,rt0,rt0,rt439,rt2,rt414,rt2,rt415,rt3,rt0,(161811506,1629177),rt2,rt1,rt0,rt2,rt1,rt0,rt2,rt0,rt752,rt753,rt1,(150964444,1753125),rt519,rt520] [rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt233,rt233,rt233,rt155,rt155,rt155,rt233,rt155,rt155,rt155,rt233,rt155,rt754,(107054514,2529349),(107054514,2529349),rt519,rt520],
quote90 11937 70535776451 7704943384 267228917 933298 267228917 933298 188827044 1378146 154483248 1712916 [rt1,(327379131,721814),rt1,rt1,rt1,(205025285,1249442),(253718821,980799),(125293216,2141225),rt3,rt0,(184461177,1414328),rt2,rt0,rt1,rt0,rt3,rt0,rt0,rt2,(84201073,3252532),(44196775,6314778),(247625429,1008725),(152947094,1730469),(133436412,2002606),(137946557,1934646)] [rt209,rt209,rt209,rt209,rt209,rt209,rt209,rt209,rt718,rt718,rt718,rt485,rt485,rt485,rt718,rt485,rt485,rt485,rt718,rt485,rt485,(108460486,2495805),(108460486,2495805),(133436412,2002606),(137946557,1934646)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt21,rt2,rt1,rt0,rt1,rt0,rt0,rt68,rt5,rt1,rt0,rt2,rt7,rt2,rt7,rt0,rt7,rt5,rt2,rt234,rt235,(250224733,994037),rt921,rt156,rt157] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt32,rt32,rt16,rt16,rt16,rt32,rt16,rt16,rt16,rt32,rt16,rt236,rt403,rt403,rt156,rt157],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt0,rt3,rt0,rt3,rt1,rt128,rt646,rt68,rt0,rt2,rt5,rt3,rt2,rt3,rt5,rt0,rt1,rt0,rt0,rt234,rt235,(250224733,994037),rt921,rt156,rt157] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt32,rt32,rt16,rt16,rt16,rt32,rt16,rt16,rt16,rt32,rt16,rt236,rt403,rt403,rt156,rt157],
quote90 11937 132966264395 4309522078 206590679 1240596 0 0 0 0 0 0 [rt1,rt3,rt2,rt1,rt11,rt1,rt3,rt759,rt0,rt1,rt2,rt3,rt0,rt3,rt3,rt0,rt3,rt1,rt3,rt760,rt761,rt3,(155737956,1698579),rt521,rt522] [rt129,rt129,rt129,rt129,rt129,rt129,rt129,rt129,rt238,rt238,rt238,rt130,rt130,rt130,rt238,rt130,rt130,rt130,rt238,rt130,rt130,(110439590,2448587),(110439590,2448587),rt521,rt522],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt7,rt0,rt5,rt1,rt0,rt128,rt1,rt68,rt2,rt7,rt2,rt7,rt0,rt0,rt2,rt0,rt1,rt0,rt5,rt234,rt235,rt2,rt5,rt156,rt157] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt7,rt32,rt32,rt16,rt16,rt16,rt12,rt16,rt16,rt16,rt32,rt16,rt236,rt403,rt403,rt156,rt157],
quote90 11937 132825033955 4103361352 200530441 1281153 0 0 0 0 0 0 [rt1,rt1,rt3,rt3,rt1,rt1,rt1,rt763,rt2,rt1,rt764,rt0,rt3,rt0,rt1,rt2,rt5,(323558337,735247),rt1,rt765,rt766,rt3,(155514554,1701131),rt523,rt524] [rt131,rt131,rt131,rt131,rt131,rt131,rt131,rt131,rt239,rt239,rt239,rt132,rt132,rt132,rt239,rt132,rt132,rt132,rt239,rt132,rt132,(110281167,2452367),(110281167,2452367),rt523,rt524],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt0,rt0,rt1,rt1,rt1,rt128,rt5,rt68,rt5,rt5,rt5,rt5,rt0,rt7,rt2,rt7,rt7,rt2,rt0,rt234,rt235,rt5,rt921,rt202,rt157] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt32,rt32,rt16,rt16,rt16,rt32,rt16,rt16,rt16,rt32,rt16,rt236,rt403,rt403,rt202,rt157],
quote90 11937 133635900343 3998888042 209854913 1222151 0 0 0 0 0 0 [rt2,rt5,rt2,rt1,rt2,rt0,rt1,(152857282,1731496),rt2,rt2,rt0,rt0,rt7,rt2,rt12,rt1,rt7,rt2,rt21,rt768,rt769,rt0,(156795527,1686494),rt525,rt526] [rt133,rt133,rt133,rt133,rt133,rt133,rt133,rt133,rt261,rt261,rt261,rt158,rt158,rt158,rt261,rt158,rt158,rt158,rt261,rt158,rt770,(111189552,2430694),(111189552,2430694),rt525,rt526],
quote90 11937 145706555742 359562428 250671290 991514 0 0 0 0 0 0 [rt3,rt1,rt1,rt3,rt1,rt3,rt3,rt431,rt1,rt2,rt2,rt1,rt0,rt0,rt0,rt1,rt2,rt0,rt1,rt772,rt773,rt1,(164671385,1596498),rt527,rt528] [rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt295,rt295,rt295,rt159,rt159,rt159,rt295,rt159,rt159,rt159,rt295,rt159,rt774,(116774617,2304885),(116774617,2304885),rt527,rt528],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt1,rt128,rt0,rt68,rt7,rt0,rt2,rt0,rt0,rt1,rt0,rt7,rt2,rt0,rt0,rt234,rt235,rt1,rt921,rt156,rt157] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt32,rt32,rt16,rt16,rt16,rt32,rt16,rt16,rt16,rt32,rt16,rt236,rt403,rt403,rt156,rt157],
quote90 11937 132414209251 4777497389 193040091 1343230 0 0 0 0 0 0 [rt2,rt3,rt0,rt1,(312037478,775754),(230088211,1107821),rt0,rt776,rt3,rt1,rt2,rt1,rt2,rt1,rt3,rt0,rt0,rt0,rt2,rt777,rt778,rt3,(155335322,1703179),rt529,rt530] [rt134,rt134,rt134,rt134,rt134,rt134,rt134,rt134,rt240,rt240,rt240,rt160,rt160,rt160,rt240,rt160,rt160,rt160,rt240,rt160,rt779,(110154067,2455399),(110154067,2455399),rt529,rt530],
quote90 11937 135225714690 1618176933 201793583 1270685 0 0 0 0 0 0 [rt1,rt3,rt11,rt3,rt1,rt1,rt1,rt168,rt3,rt2,rt2,rt0,rt5,rt5,rt1,rt3,rt0,rt1,rt2,rt327,rt328,rt0,(158775781,1663866),rt262,rt263] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt47,rt34,rt34,rt34,rt47,rt34,rt34,rt34,rt47,rt34,rt329,rt596,rt596,rt262,rt263],
quote90 10181 135225714690 221058815 201793583 1270685 0 0 0 0 0 0 [rt3,rt3,rt1,rt3,rt3,rt300,rt3,rt168,rt1,rt3,rt432,rt2,rt1,rt3,rt0,rt1,rt0,rt0,rt2,rt327,rt328,rt3,(158775781,1663866),rt262,rt263] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt47,rt34,rt34,rt34,rt47,rt34,rt34,rt34,rt47,rt34,rt329,rt596,rt596,rt262,rt263],
quote90 11937 135225714690 3423342253 201793583 1270685 0 0 0 0 0 0 [rt11,rt3,rt3,rt1,rt3,rt300,rt3,rt168,rt11,rt0,rt432,rt0,rt0,rt5,rt2,rt3,rt0,rt0,rt0,rt327,rt328,rt1,(158775781,1663866),rt262,rt263] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt47,rt34,rt34,rt34,rt47,rt34,rt34,rt34,rt47,rt34,rt329,rt596,rt596,rt262,rt263]]
private theorem success : checkAll pk2_29_28_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨29661487750404580,48132483461341904,43488479421145416,55717150446281344,38321151462807816,52041837601382064,50248834131446264,57727195584219112⟩,⟨29661487518739880,44734303315563632,39063841854843648,50672805464609136,35460369469009904,47937397160681104,43997859884513488,53011035389126400⟩,⟨16932751437240646,35666930765951916,35745363585358432,43073975624635024,32323785504069352,41018235604792616,39168349476630136,45528352808132384⟩,⟨16932749032460966,33727776465744228,35646160810053036,42315397587719696,29247223827986388,40118281347481928,39168347071850456,44870034269039312⟩,⟨14144761709862772,31591420107418924,33944938982318020,40569272421855048,26732220647813816,38006479243743200,37825456322195544,43338345740728480⟩,⟨14144760816924932,31591419214481084,29984902634889132,38773701066029984,25301826693745176,37277494358041240,34967955378529972,41874440811761360⟩,⟨11644486784766346,28344617030854072,29984900108206428,37138114974807616,24443588330383992,34533127023724200,34584641102336436,40323686355468560⟩,⟨11644486268320346,28344616514408072,27692347926330416,36038927215367424,23376996018469856,34017417341205688,32848287234140844,39303121030288920⟩,⟨6186598903587847,27168324449748244,25399794110324736,34729491128431764,18778657395538960,32583747555883884,30324696448517356,37726568176002464⟩,⟨6186598246485979,24804185702938164,25399793453222868,33678257004500932,18778656738437092,31028243782123432,30324695791415488,36892553803127632⟩,⟨6186598140373999,24804185596826184,25399793347110888,33678256898388952,18778656632325112,31028243676011452,30324695685303508,36892553697015648⟩,⟨5529643338377735,22499148341567364,25399790729317576,32653301650437404,18776865122591792,29511625519476024,30324693067510196,36079387706343688⟩,⟨5529642228864087,22499147232053716,22088098387980624,29246845266218588,17795588325358584,28992181656043216,27932501702051172,34686698979791104⟩,⟨3445317052,13299183201839242,15464715580386156,22010140112631212,12889209542812934,20865436187555400,20512527836610236,26153694125429132⟩,⟨3292594588,6305623481967527,6955934472192666,13261554661565604,8138608915928840,14511282714985234,15094540095526918,21467213894583312⟩]
private theorem credit : claim92 pk2_29_28_8_0 mn introIndices startCap (flat92 58923243478035936) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_28_8_0 lg 58923243478035936 ≤ 99107230487725997 := by decide +kernel
theorem cert : Cert pk2_29_28_8_0 vx1 99107230487725997 := approve _ lg mn tickets _ success 58923243478035936 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_28_8_0 99107230487725997 ≤ 103044385831484008 := by decide +kernel
end pk2_29_28_8_0_v
namespace pk2_29_29_0_0_v
private def lg : Ledger := ⟨vx1,vx9,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1548770304503,40364253376,17731615442,0],
![0,0,613085179,0],
vx0,
![0,112637748270,0,1041737277],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,52142120735,389202887,1859218450],
![11548848354037,609027510640,146735614337,0],
![0,3584484787,30962751828,0],
![30506618134902,465303974423,0,0],
![22856032845581,155898822852,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx17
  | some i => match i.val with
    | 1 => ![339162325144,51041113982,8669967073,546762984]
    | 3 => vx50
    | 4 => ![919784436352,67937137689,16544308683,204205064]
    | 5 => vx37
    | 7 => vx37
    | 9 => ![1812563243712,132296477532,24508521717,671536524]
    | 10 => vx37
    | 12 => ![1822173519657,132353871536,21062848985,667723452]
    | 13 => vx37
    | 15 => ![1904720009388,133213568585,24780834942,637259330]
    | 16 => ![2601166651387,147279515201,29780347158,466094119]
    | 17 => vx37
    | 18 => ![1806514076605,132260368786,20879784641,673936870]
    | 23 => vx17
    | 24 => vx17
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(226607235,1127490),(182747759,1428528),rt0,rt797,rt429,rt411,rt412,rt413,rt3,rt0,rt922,rt0,rt1,rt2,rt1,rt3,rt0,rt2,rt1,rt923,rt924,rt3,rt366,rt170,rt220] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt252,rt252,rt252,rt139,rt139,rt139,rt252,rt139,rt139,rt139,rt252,rt139,rt139,rt171,rt171,rt170,rt220],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt1,rt1,rt2,rt439,rt5,rt414,rt2,rt415,rt3,rt2,rt0,rt2,rt0,rt0,rt1,rt3,rt5,rt0,rt5,rt925,rt926,rt1,(163824895,1606171),rt551,rt552] [rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt323,rt2,rt323,rt165,rt165,rt165,rt323,rt165,rt165,rt165,rt323,rt165,rt927,(115893204,2321818),(116174339,2316417),rt551,rt552],
quote90 11937 67936353420 7761063796 250671290 991514 250671290 991514 190038077 1368109 146409758 1807120 [rt3,rt3,rt11,rt1,rt3,(193986867,1335383),rt1,(118547516,2270824),rt1,rt5,(193553605,1338974),rt1,rt1,rt1,rt2,rt3,rt0,rt0,rt2,(88351498,3091669),(59460170,4660477),rt3,(165873830,1582758),(134483966,1986821),(138555074,1925477)] [rt486,rt486,rt486,rt486,rt486,rt486,rt486,rt486,rt2,rt2,rt2,rt487,rt487,rt487,(158006216,1672660),rt487,rt487,rt487,(158006216,1672660),rt487,rt487,(117627315,2288503),(117627315,2288503),(134483966,1986821),(138555074,1925477)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt5,rt0,rt0,rt0,rt1,rt0,rt1,rt68,rt2,rt0,rt719,rt0,rt7,rt0,rt12,rt12,rt169,rt7,rt7,rt253,rt254,rt2,rt318,rt163,rt150] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt45,rt2,rt17,rt17,rt17,rt45,rt17,rt17,rt17,rt45,rt17,rt255,rt301,rt302,rt163,rt150],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt2,rt3,rt2,rt3,rt3,rt128,rt646,rt68,rt1,rt1,rt2,rt3,rt5,rt1,rt0,rt5,rt1,rt2,rt5,rt253,rt254,rt1,rt318,rt163,rt150] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt45,rt17,rt17,rt17,rt45,rt17,rt17,rt17,rt45,rt17,rt255,rt301,rt302,rt163,rt150],
quote90 11937 132295694275 4333975687 207699265 1234332 0 0 0 0 0 0 [rt0,rt3,rt0,rt3,rt3,rt661,(306356474,795728),rt662,rt0,rt1,rt0,rt3,rt0,rt3,rt3,rt0,(281929056,881613),rt2,rt11,rt928,rt929,rt3,(168613808,1551449),rt554,rt555] [rt87,rt87,rt87,rt87,rt87,rt87,rt87,rt87,rt256,rt256,rt256,rt140,rt140,rt140,rt256,rt140,rt140,rt140,rt256,rt140,rt140,rt556,rt556,rt554,rt555],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt7,rt0,rt21,rt2,rt2,rt128,rt1,rt68,rt1,rt5,rt719,rt7,rt0,rt0,rt1,rt0,rt0,rt0,rt1,rt253,rt254,rt0,rt318,rt163,rt150] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt7,rt5,rt5,rt17,rt17,rt17,rt5,rt17,rt17,rt17,rt7,rt17,rt255,rt301,rt302,rt163,rt150],
quote90 11937 132353077858 4121297486 178498648 1463743 0 0 0 0 0 0 [rt0,rt1,rt3,rt3,rt1,(212755987,1205759),(263285564,947163),rt930,rt0,rt5,rt931,rt5,rt1,rt0,rt1,rt2,rt0,rt3,rt0,rt932,rt933,rt3,(168722487,1550207),rt934,rt935] [rt141,rt141,rt141,rt141,rt141,rt141,rt141,rt141,rt257,rt257,rt257,rt142,rt142,rt142,rt257,rt142,rt142,rt142,rt257,rt142,rt142,(119189930,2258481),(119647404,2249692),rt934,rt935],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt1,rt0,rt2,rt0,rt0,rt0,rt0,rt68,rt7,rt0,rt5,rt2,rt1,rt7,rt2,rt7,rt5,rt2,rt0,rt253,rt254,rt2,rt318,rt163,rt150] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt2,rt17,rt17,rt17,rt2,rt17,rt17,rt17,rt2,rt17,rt255,rt301,rt302,rt163,rt150],
quote90 11937 133212677684 4015197524 210007004 1221292 0 0 0 0 0 0 [rt21,rt5,rt7,rt0,rt0,rt0,rt0,(152968065,1730230),rt2,rt2,rt2,rt0,rt5,rt0,rt5,rt5,rt7,rt7,rt5,(101471802,2675233),(65835942,4193668),rt3,(169655974,1539540),rt557,rt558] [rt210,rt210,rt210,rt210,rt210,rt210,rt210,rt210,rt2,(174948844,1493162),rt2,rt286,rt286,rt286,rt0,rt286,rt286,rt286,rt2,rt286,rt286,rt559,rt559,rt557,rt558],
quote90 11671 147278634084 265939644 250671290 991514 0 0 0 0 0 0 [rt3,rt1,rt2,rt3,rt1,rt3,rt3,rt431,rt11,rt2,rt0,rt1,rt5,rt2,rt0,rt1,rt0,rt2,rt0,rt936,rt937,rt3,(177531836,1471756),rt938,rt939] [rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt1,rt2,rt0,rt166,rt166,rt166,rt0,rt166,rt166,rt166,(210229834,1220033),rt166,rt940,(124760216,2151465),(125894442,2129674),rt938,rt939],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt1,rt2,rt0,rt0,rt1,rt128,rt1,rt68,rt2,rt1,rt2,rt2,rt1,rt5,rt2,rt7,rt2,rt0,rt0,rt253,rt254,rt5,rt318,rt163,rt150] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt2,rt45,rt17,rt17,rt17,rt45,rt17,rt17,rt17,rt45,rt17,rt255,rt301,rt302,rt163,rt150],
quote90 11937 132259574173 4782631248 176947256 1476600 0 0 0 0 0 0 [rt2,rt3,rt0,rt3,rt1,(210906852,1216207),rt3,rt941,rt3,rt3,rt0,rt3,rt1,rt0,(324169261,733099),rt1,rt1,rt2,rt5,rt942,rt943,rt3,(168545400,1552231),rt944,rt945] [rt143,rt143,rt143,rt143,rt143,rt143,rt143,rt143,rt258,rt258,rt258,rt144,rt144,rt144,rt258,rt144,rt144,rt144,rt258,rt144,rt144,(119072956,2260729),(119521825,2252105),rt944,rt945],
quote90 11937 135225714690 1618176933 201793583 1270685 0 0 0 0 0 0 [rt11,rt0,rt1,rt1,rt1,rt1,rt3,rt168,rt3,rt0,rt2,rt2,rt1,rt0,rt0,rt1,rt2,rt0,rt0,rt353,rt354,rt3,rt419,rt264,rt265] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt99,rt2,rt2,rt35,rt35,rt35,rt2,rt35,rt35,rt35,rt99,rt35,rt355,rt420,rt421,rt264,rt265],
quote90 10181 135225714690 221058815 201793583 1270685 0 0 0 0 0 0 [rt1,rt3,rt3,rt3,rt1,rt1,rt3,rt168,rt3,rt0,rt1,rt2,rt3,rt3,rt0,rt3,rt0,rt0,rt0,rt353,rt354,rt3,rt419,rt264,rt265] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt99,rt99,rt99,rt35,rt35,rt35,rt99,rt35,rt35,rt35,rt99,rt35,rt355,rt420,rt421,rt264,rt265],
quote90 11937 135225714690 2702708722 201793583 1270685 0 0 0 0 0 0 [rt1,rt1,rt1,rt3,rt1,rt300,rt3,rt168,rt1,rt2,(217300745,1180078),rt2,rt0,rt2,rt0,rt3,rt2,rt1,rt3,rt353,rt354,rt1,rt419,rt264,rt265] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt5,rt2,rt0,rt35,rt35,rt35,rt99,rt35,rt35,rt35,rt99,rt35,rt355,rt420,rt421,rt264,rt265]]
private theorem success : checkAll pk2_29_29_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨27965173271091056,46436168982028384,41792164941831896,54020835966967816,36624836983494296,50345523122068560,48552519652132744,56030881104905592⟩,⟨27965173015407400,43037988812231160,37367527351511168,48976490961276656,33764054965677424,46241082657348640,42301545381181008,51314720885793928⟩,⟨15236436863449310,33970616192160580,34049049011567100,41377661050843696,30714584844805032,39311862868658632,37472034902838816,43832038234341056⟩,⟨15236421661698238,32031449094981496,33949833439290320,40619070216956976,27550896457223660,38421953976719208,37472019701087744,43173706898276592⟩,⟨12448420736378094,29895079133934236,32248598008833336,38872931448370368,25035879674329136,36310138270258512,36129115348710864,41642004767243800⟩,⟨12448420416663150,29895078814219292,28288562234627348,37077360665768200,23605486293483392,35581153957779452,33271614978268180,40178100411499568⟩,⟨9948132944865492,26648263190953220,28288546268305576,35441761134906764,22747234490483136,32836773183823336,32888287262435572,38627332515567696⟩,⟨9948132786246232,26648263032333960,25995994444256308,34342573733293312,21680642536395740,32321063859131568,31151933752066784,37606767548214808⟩,⟨4490229507205900,25471955053366284,23703424713942792,33033121732049824,17082287999157014,30887378159501932,28628327052135452,36030198779620512⟩,⟨4490227511136256,23107814967588432,23703422717873148,31981886269151220,17082286003087370,29331873046773704,28628325056065808,35196183067777908⟩,⟨4490227395488076,23107814851940252,23703422602224968,31981886153503040,17082285887439190,29331872931125524,28628324940417628,35196182952129728⟩,⟨3833258836336261,20802763839525876,23703406227276100,30956917148395932,17080480620550318,27815241017434536,28628308565468760,34383003204302220⟩,⟨3833258680921597,20802763684111212,20391714840038132,27550461718276124,16099204777416094,27295798108100716,26236118154108712,32990315431848616⟩,⟨3833258324766298,13287433058102300,7923040267567231,20313756552481280,11192825982662996,19169052627405456,18816144276460304,24457310565279200⟩,⟨5412568784,6097777159744919,6199750025589834,12297521772765968,7406259892641540,13571085249501132,13606004505662590,19770829862522180⟩]
private theorem credit : claim92 pk2_29_29_0_0 mn introIndices startCap (flat92 57226930344541792) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_0_0 lg 57226930344541792 ≤ 99504491689091628 := by decide +kernel
theorem cert : Cert pk2_29_29_0_0 vx1 99504491689091628 := approve _ lg mn tickets _ success 57226930344541792 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_29_0_0 99504491689091628 ≤ 103292659845699695 := by decide +kernel
end pk2_29_29_0_0_v
namespace pk2_29_29_12_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx41,
vx0,
vx57,
vx42,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,250624346941,267293517,1781529878],
![11347281053684,404881791672,137608287828,0],
vx0,
![31297819838112,642048648678,43623165193,0],
vx19] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx11
  | some i => match i.val with
    | 1 => ![339162358799,51041099754,8669967027,546762934]
    | 3 => vx82
    | 4 => vx83
    | 5 => vx4
    | 7 => vx4
    | 9 => ![1387678220734,118380345744,21126235754,665067500]
    | 10 => vx4
    | 12 => vx84
    | 13 => vx4
    | 15 => vx85
    | 16 => vx86
    | 17 => vx4
    | 18 => ![1383724224124,118305673662,20878747876,667135400]
    | 23 => vx11
    | 24 => vx11
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt644,rt1,rt433,rt424,rt358,rt359,rt360,rt2,(249007780,1000914),rt619,rt0,rt620,rt0,rt1,rt0,rt782,rt2,(218157244,1175238),rt621,rt622,rt1,rt589,rt202,rt145] [rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt177,rt177,rt177,rt76,rt76,rt76,rt177,rt76,rt76,rt76,rt177,rt76,rt76,rt352,rt352,rt202,rt145],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt0,rt1,rt2,rt3,rt0,rt361,rt1,rt362,rt2,rt1,rt783,rt3,rt0,rt3,rt0,rt0,rt0,rt2,rt1,rt623,rt624,rt1,(150452594,1758973),rt371,rt372] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt178,rt178,rt178,rt100,rt100,rt100,rt178,rt100,rt100,rt100,rt178,rt100,rt625,rt590,rt590,rt371,rt372],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt3,rt368,rt3,rt427,rt611,rt363,rt364,rt365,rt1,rt0,rt626,rt3,rt2,rt3,rt2,rt5,(187544693,1388773),rt0,rt2,rt627,rt628,(241779895,1041756),(149336571,1771726),rt373,rt374] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt179,rt179,rt179,rt101,rt101,rt101,rt179,rt101,rt101,rt101,rt179,rt101,rt629,rt591,rt591,rt373,rt374],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt7,rt0,rt0,rt0,rt1,rt0,rt1,rt58,rt5,rt0,rt377,rt1,rt5,rt0,rt5,rt5,rt0,rt2,rt7,rt180,rt181,(247178774,1011249),rt309,rt65,rt66] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt25,rt25,rt25,rt13,rt13,rt13,rt25,rt13,rt13,rt13,rt25,rt13,rt182,rt153,rt153,rt65,rt66],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt5,rt3,rt5,rt3,rt3,rt73,rt435,rt58,rt1,rt1,rt5,rt1,rt0,rt1,rt1,rt0,rt0,rt2,rt0,rt180,rt181,(247178774,1011249),rt309,rt65,rt66] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt25,rt25,rt25,rt13,rt13,rt13,rt25,rt13,rt13,rt13,rt25,rt13,rt182,rt153,rt153,rt65,rt66],
quote90 11937 118379564233 4841453720 169229049 1544419 0 0 0 0 0 0 [rt0,rt3,rt2,rt3,rt3,rt1,rt1,rt630,rt0,rt2,rt2,rt0,rt0,rt0,rt0,rt1,rt631,rt0,(305719264,797968),rt632,rt633,(248880388,1001633),(153722226,1721612),rt375,rt376] [rt77,rt77,rt77,rt77,rt77,rt77,rt77,rt77,rt183,rt183,rt183,rt78,rt78,rt78,rt183,rt78,rt78,rt78,rt183,rt78,rt78,rt592,rt592,rt375,rt376],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt5,rt1,rt5,rt2,rt1,rt73,rt0,rt58,rt0,rt7,rt2,rt2,rt2,rt0,rt0,rt0,(216816558,1182814),rt1,rt5,rt180,rt181,rt2,rt309,rt65,rt66] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt7,rt5,rt7,rt13,rt13,rt13,rt5,rt13,rt13,rt13,rt7,rt13,rt182,rt153,rt153,rt65,rt66],
quote90 11937 118835590547 4635013647 172173387 1516164 0 0 0 0 0 0 [rt2,rt3,rt1,rt3,rt0,rt1,rt3,rt634,rt0,rt1,rt635,rt1,rt3,rt1,rt0,rt0,rt0,(288575385,858245),rt2,rt636,rt637,(249322432,999136),(153995257,1718492),rt378,rt379] [rt79,rt79,rt79,rt79,rt79,rt79,rt79,rt79,rt2,rt2,rt310,rt80,rt80,rt80,rt5,rt80,rt80,rt80,rt5,rt80,rt80,rt593,rt593,rt378,rt379],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt1,rt0,rt2,rt2,rt2,rt73,rt0,rt58,rt7,rt1,rt12,rt5,rt1,rt21,rt1,rt2,rt2,rt0,rt3,rt180,rt181,rt1,rt309,rt65,rt66] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt25,rt25,rt25,rt13,rt13,rt13,rt25,rt13,rt13,rt13,rt25,rt13,rt182,rt153,rt153,rt65,rt66],
quote90 11937 120999376373 4485854318 183111233 1425516 0 0 0 0 0 0 [rt5,rt1,rt5,rt2,rt1,rt1,rt5,rt788,rt2,rt5,rt2,rt0,rt2,rt5,rt7,rt5,rt7,rt7,rt7,rt638,rt639,rt3,(155009532,1706902),rt380,rt919] [rt81,rt81,rt81,rt81,rt81,rt81,rt81,rt81,rt273,rt273,rt5,rt82,rt82,rt82,rt2,rt82,rt82,rt82,rt273,rt82,rt82,rt594,rt594,rt380,rt919],
quote90 11937 135333703000 978254713 238419233 1060745 0 0 0 0 0 0 [rt3,rt1,rt5,rt1,rt3,rt1,rt11,rt640,rt2,rt5,rt0,rt3,rt2,rt1,rt0,rt2,rt1,rt0,rt0,rt641,rt642,rt1,(160138288,1648297),rt381,rt382] [rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt184,rt184,rt184,rt102,rt102,rt102,rt184,rt102,rt102,rt102,rt184,rt102,rt643,rt595,rt595,rt381,rt382],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt1,rt73,rt2,rt58,rt5,rt1,rt12,rt2,rt2,rt0,rt1,rt2,rt0,rt1,rt2,rt180,rt181,rt5,rt309,rt65,rt66] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt25,rt25,rt25,rt13,rt13,rt13,rt25,rt13,rt13,rt13,rt5,rt13,rt182,rt153,rt153,rt65,rt66],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt0,rt1,rt2,rt746,rt3,rt791,(260984301,955254),rt489,rt0,rt3,rt5,rt1,rt1,rt3,rt1,rt0,rt2,rt0,rt1,(80703000,3395289),(42742754,6535215),rt1,(153677511,1722123),rt792,rt793] [rt49,rt49,rt49,rt49,rt49,rt49,rt49,rt49,rt383,rt383,rt383,rt311,rt311,rt311,rt383,rt311,rt311,rt311,rt383,rt311,(70092345,3930355),(108978451,2483447),(108978451,2483447),rt792,rt793],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt0,rt231,rt1,rt122,rt0,rt0,rt436,rt11,rt5,rt1,rt2,rt2,(244945315,1023869),rt2,rt1,rt296,rt297,rt1,rt422,rt146,rt147] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt36,rt36,rt36,rt23,rt23,rt23,rt36,rt23,rt23,rt23,rt36,rt23,rt298,rt266,rt266,rt146,rt147],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt1,rt1,rt3,rt3,rt3,rt1,rt3,rt122,rt2,rt1,rt0,rt3,rt0,rt2,rt1,rt2,rt0,rt0,rt0,rt296,rt297,rt1,rt422,rt146,rt147] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt36,rt36,rt36,rt23,rt23,rt23,rt36,rt23,rt23,rt23,rt36,rt23,rt298,rt266,rt266,rt146,rt147],
quote90 11937 122988577743 3282310445 192451227 1348110 0 0 0 0 0 0 [rt0,rt0,rt0,rt3,rt3,rt231,rt3,rt122,rt5,rt0,rt436,rt11,rt1,rt3,rt1,rt2,rt0,rt0,rt2,rt296,rt297,rt3,rt422,rt146,rt147] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt36,rt36,rt36,rt23,rt23,rt23,rt36,rt23,rt23,rt23,rt36,rt23,rt298,rt266,rt266,rt146,rt147]]
private theorem success : checkAll pk2_29_29_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22954303396548792,41425299107486120,36781295067289632,49009966092425560,31613967108952032,45334653247526288,43541649777590480,51020011230363328⟩,⟨22954302887224448,38027118684048208,32356657223328220,43965620833093704,28753184837494536,41230212529165680,37290675252998048,46303850757610976⟩,⟨21264038507616940,29749821538781840,29038178751402092,36366790790678688,26619040156618904,34383019031765912,32461164642673804,38821167974176048⟩,⟨13977956110291968,28871466124763352,29038176317802428,35608212724943380,24819991853925312,33579376679510680,32461162209074140,38162849406262992⟩,⟨11511636954543640,26976985718843052,27669062774417124,34063808876943872,22650120250399516,31905148143586576,31336942239862004,36687408998157272⟩,⟨11511636827627860,26976985591927272,24437577483526648,32646444118407928,21384383385318296,31345129559313576,29012986779652940,35380443906927424⟩,⟨9056256919756274,24098902439700404,24437574930933972,31118782528382196,20503958555628364,29076634535836028,28661029665819780,33958798178215356⟩,⟨9056256106312750,24098901626256880,22514909366093236,30241296703853444,19549982605862160,28661822714381204,27214187830476568,33089591059006016⟩,⟨4089253491994961,23454927487004040,20592241842917444,29170496147919184,15380938357536536,27550811575315388,25043272437200336,31745215201599304⟩,⟨4089252875729557,21272879096653108,20592241226652040,28203931666301476,15380937741271132,26179557638736876,25043271820934932,30990066104838240⟩,⟨4089252430451301,21272878651374852,20592240781373784,28203931221023220,15380937295992876,26179557193458620,25043271375656676,30990065659559984⟩,⟨3829168377510432,19145379404316160,20374086078684964,27261528784979420,15380934628667576,24842582538828032,25043268708331376,30253793223751416⟩,⟨3829166411143436,19145377437949164,17616597828788880,24562468434958868,14525246273325976,24420565525460160,23002042180546476,29096879287324696⟩,⟨2535459419669732,12874609466849916,6731386868098129,18181056385777124,10246813915429968,17371376168351912,16607443982264256,21737585910748672⟩,⟨3811846684,5844025840484122,5280045667018211,11124067695655648,6512174622184624,12423250247095726,11792216477356150,17703292102267252⟩]
private theorem credit : claim92 pk2_29_29_12_0 mn introIndices startCap (flat92 52216057583419528) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_12_0 lg 52216057583419528 ≤ 90165291637419242 := by decide +kernel
theorem cert : Cert pk2_29_29_12_0 vx1 90165291637419242 := approve _ lg mn tickets _ success 52216057583419528 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_29_12_0 90165291637419242 ≤ 93953459794027309 := by decide +kernel
end pk2_29_29_12_0_v
namespace pk2_29_29_13_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx41,
vx0,
vx57,
vx42,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,250624346941,267293517,146191221],
![11347281053684,404881791672,137608287828,1635338657],
vx0,
![31297819838112,500448590387,43623165193,0],
vx59] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx11
  | some i => match i.val with
    | 1 => ![339162358799,51041099754,8669967027,546762934]
    | 3 => vx82
    | 4 => vx83
    | 5 => vx12
    | 7 => vx12
    | 9 => ![1387678220734,118380345744,21126235758,665067500]
    | 10 => vx12
    | 12 => vx84
    | 13 => vx12
    | 15 => vx85
    | 16 => vx86
    | 17 => vx12
    | 18 => ![1379542816444,118226693076,20950723077,669321950]
    | 23 => vx11
    | 24 => vx11
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt644,rt0,rt2,rt424,rt358,rt359,rt360,rt1,rt1,rt619,rt2,rt620,rt0,rt781,rt2,rt782,rt0,rt1,rt621,rt622,rt1,rt589,rt202,rt145] [rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt177,rt177,rt177,rt76,rt76,rt76,rt177,rt76,rt76,rt76,rt177,rt76,rt76,rt352,rt352,rt202,rt145],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt2,rt3,rt0,(251148897,989835),rt0,rt361,rt5,rt362,rt2,rt0,rt783,rt3,rt2,rt3,rt0,rt0,rt2,rt2,rt2,rt623,rt624,(243586766,1031546),(150452594,1758973),rt371,rt372] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt178,rt178,rt178,rt100,rt100,rt100,rt178,rt100,rt100,rt100,rt178,rt100,rt625,rt590,rt590,rt371,rt372],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt3,rt368,rt1,rt427,rt1,rt363,rt364,rt365,rt0,rt2,rt626,rt3,rt0,rt3,rt0,rt1,rt0,rt1,rt2,rt627,rt628,(241779895,1041756),(149336571,1771726),rt373,rt374] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt179,rt179,rt179,rt101,rt101,rt101,rt179,rt101,rt101,rt101,rt179,rt101,rt629,rt591,rt591,rt373,rt374],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt12,rt1,rt0,rt0,rt5,rt73,rt435,rt58,rt2,rt2,rt2,rt5,rt7,rt5,rt7,rt5,rt2,rt7,rt21,rt180,rt181,rt0,rt309,rt65,rt66] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt25,rt25,rt25,rt13,rt13,rt13,rt25,rt13,rt13,rt13,rt25,rt13,rt182,rt153,rt153,rt65,rt66],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt2,rt3,rt2,rt1,rt3,rt73,rt435,rt58,rt2,rt3,rt377,rt3,rt0,rt2,rt0,rt0,rt2,rt2,rt0,rt180,rt181,rt1,rt309,rt65,rt66] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt25,rt25,rt25,rt13,rt13,rt13,rt25,rt13,rt13,rt13,rt25,rt13,rt182,rt153,rt153,rt65,rt66],
quote90 11937 118379564233 4841453720 169229049 1544419 0 0 0 0 0 0 [rt0,rt3,rt5,rt3,rt3,(213396259,1202141),rt1,rt630,rt1,rt0,(178073586,1467266),rt1,rt1,rt1,rt1,rt1,rt631,rt0,rt3,rt632,rt633,rt1,(153722226,1721612),rt375,rt376] [rt77,rt77,rt77,rt77,rt77,rt77,rt77,rt77,rt183,rt183,rt183,rt78,rt78,rt78,rt183,rt78,rt78,rt78,rt183,rt78,rt78,rt592,rt592,rt375,rt376],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt5,rt0,rt7,rt0,rt2,rt73,rt1,rt58,rt1,rt7,rt377,rt12,rt0,rt2,rt1,rt0,rt5,rt1,rt0,rt180,rt181,rt0,rt309,rt65,rt66] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt7,rt12,rt5,rt13,rt13,rt13,rt12,rt13,rt13,rt13,rt25,rt13,rt182,rt153,rt153,rt65,rt66],
quote90 11937 118835590547 4635013647 172173387 1516164 0 0 0 0 0 0 [rt1,rt1,rt1,rt3,rt2,rt1,rt1,rt634,rt0,rt1,rt635,rt1,rt3,rt2,rt2,rt2,rt1,rt3,rt0,rt636,rt637,rt1,(153995257,1718492),rt378,rt379] [rt79,rt79,rt79,rt79,rt79,rt79,rt79,rt79,rt310,rt310,rt310,rt80,rt80,rt80,rt2,rt80,rt80,rt80,rt2,rt80,rt80,rt593,rt593,rt378,rt379],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt2,rt2,rt5,rt0,rt0,rt73,rt0,rt58,rt12,rt0,rt5,rt5,rt1,rt5,rt2,rt2,rt2,rt5,rt0,rt180,rt181,rt2,rt309,rt65,rt66] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt25,rt25,rt25,rt13,rt13,rt13,rt25,rt13,rt13,rt13,rt25,rt13,rt182,rt153,rt153,rt65,rt66],
quote90 11937 120999376373 4485854318 170456489 1530393 0 0 0 0 0 0 [rt5,rt2,rt2,rt0,rt0,rt0,rt5,rt788,rt0,rt1,rt2,rt0,rt21,rt5,rt7,rt0,rt7,rt2,rt7,rt638,rt639,rt3,(155009532,1706902),rt380,rt145] [rt81,rt81,rt81,rt81,rt81,rt81,rt81,rt81,rt273,rt273,rt273,rt82,rt82,rt82,rt273,rt82,rt82,rt82,rt2,rt82,rt82,rt594,rt594,rt380,rt145],
quote90 11937 135333703000 978254713 202924386 1261313 0 0 0 0 0 0 [rt11,rt3,rt1,rt11,rt3,rt1,rt3,rt640,rt2,rt2,rt0,rt1,rt1,rt1,rt2,rt1,rt2,rt2,rt5,rt641,rt642,rt1,(160138288,1648297),rt381,rt382] [rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt184,rt184,rt184,rt102,rt102,rt102,rt184,rt102,rt102,rt102,rt184,rt102,rt643,rt595,rt595,rt381,rt382],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt1,rt0,rt3,rt5,rt1,rt73,rt1,rt58,rt12,rt1,rt377,rt0,rt5,rt2,rt1,rt5,rt0,rt1,rt0,rt180,rt181,rt5,rt309,rt65,rt66] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt25,rt25,rt25,rt13,rt13,rt13,rt25,rt13,rt13,rt13,rt25,rt13,rt182,rt153,rt153,rt65,rt66],
quote90 11937 118225901120 5248546851 168236922 1555755 0 0 0 0 0 0 [rt1,rt1,rt0,rt1,rt1,(211623404,1212158),rt3,(129325399,2064552),rt0,rt3,(177168881,1474764),rt2,rt5,rt2,rt1,rt5,rt0,rt0,rt3,(80872354,3388377),(42663042,6547477),(248731436,1002475),(153630225,1722663),rt533,rt534] [rt205,rt205,rt205,rt205,rt205,rt205,rt205,rt205,rt299,rt299,rt299,rt221,rt221,rt221,rt299,rt221,rt221,rt221,rt299,rt221,(69961628,3937495),rt920,rt920,rt533,rt534],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt3,rt1,rt3,rt3,rt3,rt231,rt3,rt122,rt0,rt1,rt436,rt1,rt2,rt3,rt0,rt1,rt2,rt0,rt0,rt296,rt297,rt3,rt422,rt146,rt147] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt36,rt36,rt36,rt23,rt23,rt23,rt36,rt23,rt23,rt23,rt36,rt23,rt298,rt266,rt266,rt146,rt147],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt1,rt3,rt3,rt3,rt0,rt1,rt3,rt122,rt2,rt3,rt0,rt3,rt5,rt0,rt0,rt0,rt1,rt1,rt5,rt296,rt297,(252366818,985552),rt422,rt146,rt147] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt36,rt36,rt36,rt23,rt23,rt23,rt36,rt23,rt23,rt23,rt36,rt23,rt298,rt266,rt266,rt146,rt147],
quote90 11937 122988577743 2224356382 192451227 1348110 0 0 0 0 0 0 [rt0,rt3,rt1,rt0,rt3,rt231,rt3,rt122,rt1,rt5,rt436,rt3,rt5,rt3,rt2,rt0,rt0,rt0,rt2,rt296,rt297,(252366818,985552),rt422,rt146,rt147] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt36,rt36,rt36,rt23,rt23,rt23,rt36,rt23,rt23,rt23,rt36,rt23,rt298,rt266,rt266,rt146,rt147]]
private theorem success : checkAll pk2_29_29_13_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20967790537255316,39438786248192640,34794782207996160,47023453233132080,29627454249658556,43348140388232816,41555136918297008,49033498371069856⟩,⟨20967790027930972,36040605824754736,30370144364034752,41979107973800240,26766671978201000,39243699669872208,35304162393704580,44317337898317504⟩,⟨11991445684598138,28604558616591656,27051665892108616,34380277931385220,24632527297325368,32396506172472420,30474651783380332,36834655114882552⟩,⟨11991423367187314,26884933381658696,27051643574697792,33621679981838748,22833459110820660,31592843936406020,30474629465969508,36176316663158344⟩,⟨9525083069025172,24990431833324580,25682508888898664,32077254991425420,20663566364881048,29918594258068096,29350388354343544,34700855112638808⟩,⟨9525082941997096,24990431706296504,22451023597895888,30659890232777172,19397829499687532,29358575673682800,27026432894022204,33393890021296672⟩,⟨7069682171928897,22112327691873008,22451000183106588,29132207780554820,18517383807800984,27090059788008640,26674454917992416,31972223430387984⟩,⟨7069681358485381,22112326878429492,20528334618265864,28254721956026076,17563407858034792,26675247966553824,25227613082649208,31103016311178632⟩,⟨2102655059481922,21468329054491008,18605643410404416,27183897715406152,13394339925023504,25564213142802356,23056674004687324,29758616769086272⟩,⟨2102654443216518,19286280664140072,18605642794139012,26217333233788444,13394339308758100,24192959206223840,23056673388421920,29003467672325212⟩,⟨2102653997938262,19286280218861816,18605642348860756,26217332788510188,13394338863479844,24192958760945584,23056672943143664,29003467227046956⟩,⟨1842548544002741,17158759570808458,18387466245177272,25274908951471724,13394314795159880,22855962705320340,23056648874823700,28267173390243724⟩,⟨1842547006033029,17158758032838746,15629978423678472,22575849029848476,12538626868215562,22433946120349748,21015422775436076,27110259882214288⟩,⟨3248745022,9990042582650946,6661146950513765,16194436980666718,8260194510319555,15384756763241496,14620824577153844,19750966505638264⟩,⟨3081169128,5590384593077133,4440765549014956,10031147060922960,5618475178672140,11275910286853808,10059237646517968,15716672754699636⟩]
private theorem credit : claim92 pk2_29_29_13_0 mn introIndices startCap (flat92 50229544724126048) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_13_0 lg 50229544724126048 ≤ 88178778778125762 := by decide +kernel
theorem cert : Cert pk2_29_29_13_0 vx1 88178778778125762 := approve _ lg mn tickets _ success 50229544724126048 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_29_13_0 88178778778125762 ≤ 91785135674878461 := by decide +kernel
end pk2_29_29_13_0_v
namespace pk2_29_29_16_0_v
private def lg : Ledger := ⟨vx1,vx9,fun i => ([vx0,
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
![0,573542350353,389202887,2032796059],
![7652798343318,0,137836891341,0],
![0,19310307148,31267297669,0],
![32558022747450,693104255935,0,0],
vx13] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2079830228299,135226528169,23811651342,580764470]
  | some i => match i.val with
    | 1 => ![339162344843,51041099859,8669967073,546762984]
    | 3 => vx50
    | 4 => ![911448593404,70401301748,18098424222,194100039]
    | 5 => vx8
    | 7 => vx8
    | 9 => ![1812563254225,132296523425,24508521717,671536524]
    | 10 => vx8
    | 12 => ![1822173538867,132353871536,21062848985,667723452]
    | 13 => vx8
    | 15 => ![1904722868179,137434881641,24601828753,637258200]
    | 16 => ![2601166674991,149780615309,29780347158,463478675]
    | 17 => vx8
    | 18 => ![1806514107667,132260368786,20879784641,673936870]
    | 23 => vx51
    | 24 => vx51
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt2,rt1,rt2,rt429,rt411,rt412,rt413,rt1,rt0,rt922,rt2,rt0,rt2,rt0,rt3,(195230653,1325075),rt0,rt5,rt923,rt924,rt691,rt565,rt208,rt162] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt252,rt252,rt252,rt139,rt139,rt139,rt252,rt139,rt139,rt139,rt252,rt139,rt139,rt349,rt349,rt208,rt162],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt2,(256507578,970994),rt0,rt439,rt1,rt414,rt0,rt415,rt1,rt2,rt2,rt5,rt2,rt1,rt1,rt11,rt2,rt0,rt0,rt925,rt926,(193904168,1336069),(119765886,2247416),rt597,rt598] [rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt5,rt323,rt2,rt165,rt165,rt165,rt2,rt165,rt165,rt165,rt323,rt165,rt927,(110207138,2454133),(111489997,2423526),rt597,rt598],
quote90 11937 70400517867 7707863558 266505434 935842 266505434 935842 188315823 1382383 154065007 1717695 [rt3,rt3,rt3,(314527546,766999),rt3,rt0,rt3,(128140822,2086516),rt1,rt2,(201564510,1272583),rt2,rt2,rt0,rt5,rt3,rt0,rt1,rt7,(92008241,2964936),(59301261,4673048),(197068829,1309841),(121720555,2209863),rt946,rt947] [rt287,rt287,rt287,rt287,rt287,rt287,rt287,rt287,rt423,rt423,rt423,rt288,rt288,rt288,rt2,rt288,rt288,rt288,rt423,rt288,rt288,rt948,rt948,rt946,rt947],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt7,rt2,rt0,rt1,rt2,rt0,rt2,rt68,rt2,rt0,rt0,rt0,rt12,rt1,rt5,rt2,rt5,rt5,rt5,rt253,rt254,rt949,rt404,rt154,rt167] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt2,rt17,rt17,rt17,rt45,rt17,rt17,rt17,rt5,rt17,rt255,rt405,rt406,rt154,rt167],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt1,rt3,rt2,rt0,rt3,rt128,rt646,rt68,rt0,rt0,rt0,rt1,rt0,rt3,rt0,rt0,rt0,rt1,rt1,rt253,rt254,rt949,rt404,rt154,rt167] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt45,rt17,rt17,rt17,rt45,rt17,rt17,rt17,rt45,rt17,rt255,rt405,rt406,rt154,rt167],
quote90 11937 132295694275 4333975687 207699265 1234332 0 0 0 0 0 0 [rt1,rt3,rt0,rt3,rt11,rt661,rt1,rt662,rt0,rt1,rt0,rt3,rt7,rt3,rt1,rt0,rt3,rt1,rt11,rt928,rt929,(201657546,1271812),(124554799,2155411),rt950,rt951] [rt87,rt87,rt87,rt87,rt87,rt87,rt87,rt87,rt256,rt256,rt256,rt140,rt140,rt140,rt256,rt140,rt140,rt140,rt256,rt140,rt140,(114282635,2356899),(115947993,2320766),rt950,rt951],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt12,rt2,rt7,rt1,rt2,rt128,rt0,rt68,rt0,rt5,rt2,rt7,rt1,rt2,rt1,rt0,rt1,rt0,rt0,rt253,rt254,rt0,rt404,rt154,rt167] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt21,rt7,rt17,rt17,rt17,rt2,rt17,rt17,rt17,rt5,rt17,rt255,rt405,rt406,rt154,rt167],
quote90 11937 132353077858 4121297486 178498648 1463743 0 0 0 0 0 0 [rt0,rt3,rt3,rt1,rt2,(212755987,1205759),rt1,rt930,rt0,rt0,rt931,rt2,rt3,rt0,rt2,rt2,rt0,rt3,rt0,rt932,rt933,(201833500,1270354),(124663478,2153323),rt952,rt953] [rt141,rt141,rt141,rt141,rt141,rt141,rt141,rt141,rt257,rt257,rt257,rt142,rt142,rt142,rt257,rt142,rt142,rt142,rt257,rt142,rt142,(113503864,2375479),(116049163,2318822),rt952,rt953],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt0,rt5,rt0,rt68,rt5,rt2,rt5,rt12,rt2,rt12,rt1,rt7,rt7,rt0,rt1,rt253,rt254,rt949,rt404,rt154,rt167] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt2,rt2,rt17,rt17,rt17,rt45,rt17,rt17,rt17,rt45,rt17,rt255,rt405,rt406,rt154,rt167],
quote90 11937 137434035197 3852521558 208489998 1229864 0 0 0 0 0 0 [rt5,rt1,rt5,rt1,rt0,rt0,rt0,(151863085,1742856),rt5,rt1,rt2,rt0,rt7,rt2,rt5,rt0,rt169,rt2,rt7,(101050609,2687450),(65835998,4193665),rt1,(125596999,2135388),rt954,rt955] [rt289,rt289,rt289,rt289,rt289,rt289,rt289,rt289,(174948994,1493161),rt2,rt0,rt290,rt290,rt290,rt0,rt290,rt290,rt290,rt0,rt290,rt290,(115765193,2324278),(116918176,2302127),rt954,rt955],
quote90 8470 149779775567 140081785 250671290 991514 0 0 0 0 0 0 [rt3,rt3,rt0,rt3,rt3,rt1,rt3,rt431,rt1,rt0,rt2,rt0,rt0,rt0,rt2,rt3,rt0,rt0,rt2,rt936,rt937,(216096072,1186885),(133472828,2002058),rt599,rt600] [rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt1,rt1,rt1,rt166,rt166,rt166,rt2,rt166,rt166,rt166,(210229834,1220033),rt166,rt940,(119074150,2260706),(124249781,2161271),rt599,rt600],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt0,rt1,rt0,rt0,rt1,rt128,rt646,rt68,rt7,rt2,rt2,rt0,rt2,rt0,rt2,rt7,rt2,rt0,rt0,rt253,rt254,rt0,rt404,rt154,rt167] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt45,rt17,rt17,rt17,rt45,rt17,rt17,rt17,rt5,rt17,rt255,rt405,rt406,rt154,rt167],
quote90 11937 132259574173 4782631248 176947256 1476600 0 0 0 0 0 0 [rt0,rt3,rt2,(316360318,760555),rt3,(210906852,1216207),rt1,rt941,rt11,rt11,rt2,rt1,rt0,rt3,rt3,rt2,rt1,rt2,rt0,rt942,rt943,(201546791,1272730),(124486391,2156725),rt956,rt957] [rt143,rt143,rt143,rt143,rt143,rt143,rt143,rt143,rt258,rt258,rt258,rt144,rt144,rt144,rt258,rt144,rt144,rt144,rt258,rt144,rt144,(113386890,2378270),(115884313,2321989),rt956,rt957],
quote90 11937 135550230363 1600290631 201793583 1270685 0 0 0 0 0 0 [rt3,rt3,rt1,rt0,(326186959,726005),rt300,rt1,rt168,rt3,rt0,rt1,rt5,rt0,rt0,rt0,rt3,rt0,rt0,rt5,rt353,rt354,rt958,rt601,rt267,rt268] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt99,rt0,rt99,rt35,rt35,rt35,rt0,rt35,rt35,rt35,rt99,rt35,rt355,rt959,rt602,rt267,rt268],
quote90 9766 135550230363 203397781 201793583 1270685 0 0 0 0 0 0 [rt3,rt1,rt11,rt3,rt3,rt300,rt3,rt168,rt3,rt5,rt2,rt0,rt0,rt1,rt2,rt11,rt0,rt5,rt0,rt353,rt354,rt1,rt601,rt267,rt268] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt99,rt99,rt99,rt35,rt35,rt35,rt99,rt35,rt35,rt35,rt99,rt35,rt355,rt959,rt602,rt267,rt268],
quote90 11937 135225714690 2702708722 201793583 1270685 0 0 0 0 0 0 [rt2,rt3,rt0,rt1,rt1,rt1,rt3,rt168,rt3,rt0,(217300745,1180078),rt1,rt1,rt1,rt1,rt3,rt5,rt2,rt0,rt353,rt354,rt958,rt601,rt267,rt268] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt99,rt2,rt99,rt35,rt35,rt35,rt99,rt35,rt35,rt35,rt0,rt35,rt355,rt7,rt602,rt267,rt268]]
private theorem success : checkAll pk2_29_29_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨27965109374365804,46436105085303128,41792101045106648,54020772070242576,36624773086769040,50345459225343296,48552455755407488,56030817208180336⟩,⟨27965109118682148,43037924915505904,37367463454785920,48976427064551408,33763991068952172,46241018760623376,42301481484455752,51314656989068672⟩,⟨15236373194128968,33970552522840240,34048985342246760,41377597381523352,30590633300850668,39326103278797008,37471971233518464,43831974565020704⟩,⟨15236369876930992,32031397310214252,33949781654523064,40619018432189728,27550844672456412,38421902191951952,37471967916320488,43173655113509336⟩,⟨12448381588430492,29895039985986640,32248558860885736,38872892300422760,25035840526381532,36310099122310912,36129076200763256,41641965619296192⟩,⟨12448377826293372,29895036223849520,28288519644257568,37077318075398416,23605443703113612,35581111367409672,33271572387898408,40178057821129792⟩,⟨9948102823829856,26648233069917580,28288516147269940,35441731013871128,22747204369447504,32836743062787704,32888257141399944,38627302394532064⟩,⟨9948102607811124,26648232853898848,25995964265821200,34342543554858204,21680612357960632,32321033680696460,31151903573631664,37606737369779704⟩,⟨4490213485107287,25471939031267672,23703408691844172,33033105709951200,17082271977058400,30887362137403312,28628311030036828,36030182757521888⟩,⟨4490212234087115,23107799690539288,23703407440824000,31981870992102068,17082270726038228,29331857769724556,28628309779016656,35196167790728756⟩,⟨4490212101868923,23107799558321096,23703407308605808,31981870859883876,17082270593820036,29331857637506364,28628309646798464,35196167658510564⟩,⟨3833256334090321,20802761337279944,23703403725030164,30956914646149992,17080478118304378,27815238515188604,28628306063222820,34383000702056280⟩,⟨3833256077196101,20802761080385724,20391712236312636,27550459114550624,16099202173690598,27295795504375224,26236115550383216,32990312828123124⟩,⟨2947831986033978,13528286814470882,7925326472880825,20313753948753840,11192823378935552,19169050023678012,18816141672732860,24457307961551760⟩,⟨3045799980,6097774792976115,6199747658821030,12297519405997164,7406257525872736,13571082882732328,13606002138893786,19770827495753376⟩]
private theorem credit : claim92 pk2_29_29_16_0 mn introIndices startCap (flat92 57226863654870656) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_16_0 lg 57226863654870656 ≤ 98875582470975431 := by decide +kernel
theorem cert : Cert pk2_29_29_16_0 vx1 98875582470975431 := approve _ lg mn tickets _ success 57226863654870656 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_29_16_0 98875582470975431 ≤ 102663750627583498 := by decide +kernel
end pk2_29_29_16_0_v
namespace pk2_29_29_17_0_v
private def lg : Ledger := ⟨vx1,vx9,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1548770304503,39896144207,17731615442,0],
![0,0,613085179,0],
vx0,
![0,113105857439,0,1041737277],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,573542350353,389202887,2032796059],
![7652798343318,0,137836891341,0],
![0,19310307148,8099861900,0],
![32558022747450,693104255935,23167435769,0],
vx13] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2079830228299,135226528169,23811651342,580764470]
  | some i => match i.val with
    | 1 => ![339162344843,51041099859,8669967073,546762984]
    | 3 => vx50
    | 4 => ![911448593404,70401301748,18098424222,194100039]
    | 5 => vx8
    | 7 => vx8
    | 9 => ![1812563254225,132296523425,24508521717,671536524]
    | 10 => vx8
    | 12 => ![1822173538867,132353871536,21062848985,667723452]
    | 13 => vx8
    | 15 => ![1904722868179,137434881641,24601828753,637258200]
    | 16 => ![2601166674991,149780615309,29780347158,463478675]
    | 17 => vx8
    | 18 => ![1806514107667,132260368786,20879784641,673936870]
    | 23 => vx51
    | 24 => vx51
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(226607235,1127490),rt0,rt2,rt797,rt429,rt411,rt412,rt413,rt1,rt1,rt922,rt2,rt0,rt1,rt5,rt3,rt0,rt0,rt0,rt923,rt924,rt0,rt565,rt208,rt162] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt252,rt252,rt252,rt139,rt139,rt139,rt252,rt139,rt139,rt139,rt252,rt139,rt139,rt349,rt349,rt208,rt162],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt1,rt1,rt0,rt439,rt0,rt414,rt2,rt415,rt3,rt0,rt5,rt2,rt2,rt1,rt0,rt3,rt0,rt1,rt0,rt925,rt926,(193904168,1336069),(119765886,2247416),rt597,rt598] [rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt323,rt323,rt323,rt165,rt165,rt165,rt323,rt165,rt165,rt165,rt323,rt165,rt927,(110207138,2454133),(111489997,2423526),rt597,rt598],
quote90 11937 70400517867 7707863558 266505434 935842 266505434 935842 188315823 1382383 154065007 1717695 [rt3,rt1,rt1,rt0,rt3,rt1,(259485223,960525),(128140822,2086516),rt1,rt1,(201564510,1272583),rt2,rt2,rt0,rt1,rt1,rt0,rt2,rt2,(92008241,2964936),(59301261,4673048),(197068829,1309841),(121720555,2209863),rt946,rt947] [rt287,rt287,rt287,rt287,rt287,rt287,rt287,rt287,rt423,rt423,rt423,rt288,rt288,rt288,rt423,rt288,rt288,rt288,rt423,rt288,rt288,rt948,rt948,rt946,rt947],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt12,rt0,rt5,rt1,rt2,rt5,rt0,rt68,rt7,rt2,rt719,rt1,rt7,rt2,rt169,rt5,rt5,rt5,rt7,rt253,rt254,rt0,rt404,rt154,rt167] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt2,rt45,rt17,rt17,rt17,rt45,rt17,rt17,rt17,rt45,rt17,rt255,rt405,rt406,rt154,rt167],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt0,rt3,rt0,(296001161,832137),rt1,rt128,rt1,rt68,rt0,rt0,rt0,rt3,rt0,rt3,rt1,rt1,rt0,rt2,rt1,rt253,rt254,rt949,rt404,rt154,rt167] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt45,rt17,rt17,rt17,rt45,rt17,rt17,rt17,rt45,rt17,rt255,rt405,rt406,rt154,rt167],
quote90 11937 132295694275 4333975687 207699265 1234332 0 0 0 0 0 0 [rt0,rt3,rt0,rt3,rt3,rt661,rt1,rt662,rt0,rt3,rt2,rt1,rt2,rt3,rt3,rt2,rt1,rt0,rt3,rt928,rt929,(201657546,1271812),(124554799,2155411),rt950,rt951] [rt87,rt87,rt87,rt87,rt87,rt87,rt87,rt87,rt256,rt256,rt256,rt140,rt140,rt140,rt256,rt140,rt140,rt140,rt256,rt140,rt140,(114282635,2356899),(115947993,2320766),rt950,rt951],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt5,rt1,rt21,rt0,rt1,rt128,rt0,rt68,rt0,rt7,rt719,rt5,rt1,rt0,rt5,rt2,rt0,rt2,rt1,rt253,rt254,rt0,rt404,rt154,rt167] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt7,rt21,rt2,rt17,rt17,rt17,rt5,rt17,rt17,rt17,rt7,rt17,rt255,rt405,rt406,rt154,rt167],
quote90 11937 132353077858 4121297486 178498648 1463743 0 0 0 0 0 0 [rt0,rt1,rt3,rt3,rt2,(212755987,1205759),rt3,rt930,rt2,rt0,rt931,rt0,rt1,rt0,rt2,rt0,rt2,rt3,rt1,rt932,rt933,(201833500,1270354),(124663478,2153323),rt952,rt953] [rt141,rt141,rt141,rt141,rt141,rt141,rt141,rt141,rt257,rt257,rt257,rt142,rt142,rt142,rt257,rt142,rt142,rt142,rt257,rt142,rt142,(113503864,2375479),(116049163,2318822),rt952,rt953],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt0,rt0,rt5,rt0,rt0,rt128,rt2,rt68,rt2,rt0,rt2,rt5,rt1,rt5,rt1,rt7,rt7,rt0,rt0,rt253,rt254,rt2,rt404,rt154,rt162] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt45,rt17,rt17,rt17,rt45,rt17,rt17,rt17,rt45,rt17,rt255,rt405,rt406,rt154,rt162],
quote90 11937 137434035197 3852521558 202924386 1261313 0 0 0 0 0 0 [rt7,rt0,rt21,rt0,rt2,rt0,rt2,(151863085,1742856),rt1,rt0,rt0,rt1,rt7,rt0,rt7,rt0,rt12,rt7,rt21,(101050609,2687450),(65835998,4193665),rt1,(125596999,2135388),rt954,rt955] [rt289,rt289,rt289,rt289,rt289,rt289,rt289,rt289,rt0,rt0,rt0,rt290,rt290,rt290,rt0,rt290,rt290,rt290,rt0,rt290,rt290,(115765193,2324278),(116918176,2302127),rt954,rt955],
quote90 8470 149779775567 140081785 250671290 991514 0 0 0 0 0 0 [rt0,rt1,rt0,rt1,rt3,rt3,rt3,rt431,rt1,rt0,rt2,rt0,rt1,rt0,rt0,rt11,rt1,rt3,rt2,rt936,rt937,(216096072,1186885),(133472828,2002058),rt599,rt600] [rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt0,rt0,rt2,rt166,rt166,rt166,rt1,rt166,rt166,rt166,(210229834,1220033),rt166,rt940,(119074150,2260706),(124249781,2161271),rt599,rt600],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt5,rt1,rt1,rt1,rt2,rt128,rt0,rt68,rt7,rt1,rt21,rt0,rt0,rt2,rt1,rt7,rt1,rt2,rt2,rt253,rt254,rt2,rt404,rt154,rt167] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt45,rt45,rt17,rt17,rt17,rt2,rt17,rt17,rt17,rt45,rt17,rt255,rt405,rt406,rt154,rt167],
quote90 11937 132259574173 4782631248 176947256 1476600 0 0 0 0 0 0 [rt0,rt3,rt2,rt1,rt3,(210906852,1216207),rt1,rt941,rt3,rt1,rt0,rt3,rt0,rt1,rt0,rt1,rt1,rt2,rt1,rt942,rt943,(201546791,1272730),(124486391,2156725),rt956,rt957] [rt143,rt143,rt143,rt143,rt143,rt143,rt143,rt143,rt258,rt258,rt258,rt144,rt144,rt144,rt258,rt144,rt144,rt144,rt258,rt144,rt144,(113386890,2378270),(115884313,2321989),rt956,rt957],
quote90 11937 135550230363 1600290631 201793583 1270685 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt3,rt300,rt3,rt168,rt3,rt0,rt0,rt1,rt2,rt1,rt0,rt3,rt0,rt1,rt0,rt353,rt354,rt1,rt601,rt267,rt268] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt99,rt0,rt0,rt35,rt35,rt35,rt0,rt35,rt35,rt35,rt99,rt35,rt355,rt959,rt602,rt267,rt268],
quote90 9766 135550230363 203397781 201793583 1270685 0 0 0 0 0 0 [rt1,rt3,rt3,rt1,rt3,rt300,rt3,rt168,rt1,rt2,rt1,rt2,rt0,rt3,rt5,rt1,rt2,rt0,rt2,rt353,rt354,rt958,rt601,rt267,rt268] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt99,rt99,rt99,rt35,rt35,rt35,rt99,rt35,rt35,rt35,rt99,rt35,rt355,rt959,rt602,rt267,rt268],
quote90 11937 135225714690 1543336383 201793583 1270685 0 0 0 0 0 0 [rt1,rt3,rt0,rt3,rt3,rt0,rt1,rt168,rt3,rt0,(217300745,1180078),rt5,rt1,rt0,rt0,rt3,rt2,rt0,rt2,rt353,rt354,rt958,rt601,rt267,rt268] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt0,rt0,rt2,rt35,rt35,rt35,rt2,rt35,rt35,rt35,rt99,rt35,rt355,rt7,rt602,rt267,rt268]]
private theorem success : checkAll pk2_29_29_17_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25894983664327744,44365979375265072,39721975335068584,51950646360204504,34554647376730984,48275333515305240,46482330045369424,53960691498142280⟩,⟨25894983408644088,40967799205467848,35297337744747856,46906301354513344,31693865358914112,44170893050585328,40231355774417696,49244531279030624⟩,⟨13166247484090900,31900426812802172,31978859632208692,39307471671485280,28520507590812608,37255977568758944,35401845523480392,41761848854982640⟩,⟨13166244166892932,29961271600176192,31879655944485004,38548892722151672,25480718962418352,36351776481913896,35401842206282424,41103529403471280⟩,⟨10378255878392432,27824914275948580,30178433150847676,36802766590384704,22965714816343472,34239973412272848,34058950490725196,39571839909258136⟩,⟨10378252116255312,27824910513811460,26218393934219508,35007192365360360,21535317993075552,33510985657371608,31201446677860340,38107932111091728⟩,⟨7877977113791796,24578107359879524,26218390437231880,33371605303833068,20677078659409444,30766617352749648,30818131431361880,36557176684494000⟩,⟨7877976897773064,24578107143860792,23925838555783140,32272417844820144,19610486647922572,30250907970658408,29081777863593600,35536611659741644⟩,⟨2420087775069223,23401813321229612,21633282981806108,30962979999913136,15012146267020336,28817236427365256,26558185319998760,33960057047483832⟩,⟨2420086524049063,21037673980501240,21633281730785948,29911745282064016,15012145016000176,27261732059686508,26558184068978600,33126042080690704⟩,⟨2420086391830867,21037673848283044,21633281598567752,29911745149845820,15012144883781980,27261731927468312,26558183936760404,33126041948472508⟩,⟨1763130624052265,18732635627241892,21633278014992108,28886788936111936,15010352408266324,25745112805150552,26558180353184760,32312874992018224⟩,⟨1763130367158045,18732635370347672,18321586526274584,25480333404512564,14029076463652544,25225669794337176,24165989840345152,30920187118085068⟩,⟨1763130011000797,10571464150215028,7033877611624208,18243628238715780,9122697668897496,17098924313639964,16746015962694806,22387182251513704⟩,⟨2585985840,5844133816432542,5276961589149658,11121092819596358,6512558174496284,12423743014626444,11789517177660102,17700702017790258⟩]
private theorem credit : claim92 pk2_29_29_17_0 mn introIndices startCap (flat92 55156737944832592) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_17_0 lg 55156737944832592 ≤ 96805456760937367 := by decide +kernel
theorem cert : Cert pk2_29_29_17_0 vx1 96805456760937367 := approve _ lg mn tickets _ success 55156737944832592 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_29_17_0 96805456760937367 ≤ 100411813657690066 := by decide +kernel
end pk2_29_29_17_0_v
namespace pk2_29_29_1_0_v
private def lg : Ledger := ⟨vx1,vx9,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1548770304503,40220659880,18344700621,0],
![0,112781341766,0,0],
vx0,
![0,0,0,1041737277],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,52142120735,389202887,1859218450],
![11548848354037,609027510640,146735614337,0],
![0,3584484787,1775063696,0],
![30506618134902,621202797275,29187688132,0],
vx15] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx17
  | some i => match i.val with
    | 1 => ![339162325600,51041113982,8669967073,546762984]
    | 3 => vx50
    | 4 => ![913922993801,70536561415,17637112198,193560012]
    | 5 => ![1706379840977,131726217913,19536080253,714398446]
    | 7 => vx52
    | 9 => ![1812563243712,132296477532,24508521717,671536524]
    | 10 => vx52
    | 12 => ![1822173519657,132353871536,21062848985,667723452]
    | 13 => vx52
    | 15 => ![1904720009388,133213568585,24780834942,637259330]
    | 16 => ![2601166651387,147279515201,29780347158,466094119]
    | 17 => vx52
    | 18 => ![1806514076605,132260368786,20879784641,673936870]
    | 23 => vx17
    | 24 => vx17
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt0,rt0,rt0,rt429,rt411,rt412,rt413,rt3,rt2,rt922,rt0,rt2,rt0,rt0,rt1,(195230653,1325075),rt5,rt1,rt923,rt924,(257923561,966015),rt366,rt170,rt220] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt252,rt252,rt252,rt139,rt139,rt139,rt252,rt139,rt139,rt139,rt252,rt139,rt139,rt171,rt171,rt170,rt220],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt2,rt3,rt0,rt439,rt0,rt414,rt2,rt415,rt11,rt2,rt0,rt1,rt5,rt1,rt0,rt3,rt0,rt1,rt0,rt925,rt926,rt1,(163824895,1606171),rt551,rt552] [rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt2,rt2,rt2,rt165,rt165,rt165,rt323,rt165,rt165,rt165,rt323,rt165,rt927,(115893204,2321818),(116174339,2316417),rt551,rt552],
quote90 11937 70535776451 7704943384 267228917 933298 267228917 933298 188827044 1378146 154483248 1712916 [rt3,rt3,rt3,rt3,rt1,(205025285,1249442),rt3,(125293216,2141225),rt0,rt2,(199186612,1292290),rt1,rt0,rt0,rt0,rt11,rt0,rt1,rt0,(90922801,3002555),(59348431,4669317),rt3,(165807545,1583515),rt845,rt846] [rt209,rt209,rt209,rt209,rt209,rt209,rt209,rt209,rt720,rt720,rt720,rt488,rt488,rt488,rt720,rt488,rt488,rt488,rt720,rt488,rt488,rt847,rt847,rt845,rt846],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt21,rt1,rt0,rt1,rt5,rt0,rt0,rt68,rt7,rt0,rt719,rt2,rt5,rt2,rt5,rt5,rt7,rt5,rt21,rt253,rt254,rt2,rt318,rt170,rt150] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt2,rt17,rt17,rt17,rt2,rt17,rt17,rt17,rt45,rt17,rt255,rt301,rt302,rt170,rt150],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt0,(315098014,764993),rt1,rt3,rt3,rt128,rt1,rt68,rt3,rt2,rt0,rt3,rt0,rt3,rt0,rt1,rt0,rt1,rt1,rt253,rt254,rt3,rt318,rt163,rt150] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt45,rt17,rt17,rt17,rt45,rt17,rt17,rt17,rt45,rt17,rt255,rt301,rt302,rt163,rt150],
quote90 11937 132295694275 4333975687 207699265 1234332 0 0 0 0 0 0 [rt0,rt3,rt0,rt3,rt3,rt661,rt3,rt662,rt1,rt1,rt1,rt3,rt0,rt1,rt1,rt2,rt3,rt1,rt1,rt928,rt929,rt3,(168613808,1551449),rt554,rt555] [rt87,rt87,rt87,rt87,rt87,rt87,rt87,rt87,rt256,rt256,rt256,rt140,rt140,rt140,rt256,rt140,rt140,rt140,rt256,rt140,rt140,rt556,rt556,rt554,rt555],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt7,rt0,rt5,rt1,rt1,rt128,rt5,rt68,rt0,rt2,rt0,rt7,rt2,rt1,rt0,rt1,rt1,rt1,rt2,rt253,rt254,rt0,rt5,rt163,rt150] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt12,rt12,rt17,rt17,rt17,rt12,rt17,rt17,rt17,rt5,rt17,rt255,rt301,rt302,rt163,rt150],
quote90 11937 132353077858 4121297486 178498648 1463743 0 0 0 0 0 0 [rt1,rt3,rt3,rt3,rt0,rt1,rt3,rt930,rt0,rt5,rt931,rt1,rt3,rt2,rt0,rt0,rt0,rt3,rt0,rt932,rt933,rt3,(168722487,1550207),rt934,rt935] [rt141,rt141,rt141,rt141,rt141,rt141,rt141,rt141,rt257,rt257,rt257,rt142,rt142,rt142,rt257,rt142,rt142,rt142,rt257,rt142,rt142,(119189930,2258481),(119647404,2249692),rt934,rt935],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt2,rt2,rt0,rt0,rt0,rt2,rt2,rt68,rt5,rt1,rt5,rt21,rt5,rt7,rt0,rt5,rt5,rt0,rt1,rt253,rt254,rt2,rt318,rt163,rt150] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt45,rt17,rt17,rt17,rt45,rt17,rt17,rt17,rt45,rt17,rt255,rt301,rt302,rt163,rt150],
quote90 11937 133212677684 4015197524 210007004 1221292 0 0 0 0 0 0 [rt2,rt0,rt7,rt0,rt1,rt2,rt2,(152968065,1730230),rt1,rt0,rt1,rt0,rt12,rt2,rt7,rt0,rt7,rt5,rt2,(101471802,2675233),(65835942,4193668),rt3,(169655974,1539540),rt557,rt558] [rt210,rt210,rt210,rt210,rt210,rt210,rt210,rt210,rt0,(174948844,1493162),(174948844,1493162),rt286,rt286,rt286,rt0,rt286,rt286,rt286,rt5,rt286,rt286,rt559,rt559,rt557,rt558],
quote90 11671 147278634084 265939644 202924386 1261313 0 0 0 0 0 0 [rt3,rt3,rt5,rt3,rt3,rt3,rt3,rt431,rt3,rt0,rt0,rt1,rt2,rt0,rt0,rt3,rt0,rt1,rt0,rt936,rt937,rt3,(177531836,1471756),rt938,rt939] [rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt0,rt0,rt1,rt166,rt166,rt166,rt0,rt166,rt166,rt166,rt1,rt166,rt940,(124760216,2151465),(125894442,2129674),rt938,rt939],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt2,rt128,rt0,rt68,rt7,rt0,rt7,rt2,rt0,rt0,rt1,rt12,(249215625,999739),rt1,rt0,rt253,rt254,rt0,rt318,rt163,rt150] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt2,rt45,rt17,rt17,rt17,rt45,rt17,rt17,rt17,rt45,rt17,rt255,rt301,rt302,rt163,rt150],
quote90 11937 132259574173 4782631248 176947256 1476600 0 0 0 0 0 0 [rt2,rt3,rt2,rt3,rt3,rt1,rt3,rt941,rt1,rt3,rt0,rt11,rt5,rt1,rt1,rt2,rt2,rt1,rt0,rt942,rt943,rt1,(168545400,1552231),rt944,rt945] [rt143,rt143,rt143,rt143,rt143,rt143,rt143,rt143,rt258,rt258,rt258,rt144,rt144,rt144,rt258,rt144,rt144,rt144,rt258,rt144,rt144,(119072956,2260729),(119521825,2252105),rt944,rt945],
quote90 11937 135225714690 1618176933 201793583 1270685 0 0 0 0 0 0 [rt3,rt1,rt3,rt1,rt3,rt300,rt3,rt168,rt1,rt1,rt0,rt2,rt1,rt0,rt0,rt1,rt2,rt0,rt0,rt353,rt354,(277883641,895837),rt419,rt264,rt265] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt2,rt0,rt0,rt35,rt35,rt35,rt99,rt35,rt35,rt35,rt99,rt35,rt355,rt420,rt421,rt264,rt265],
quote90 10181 135225714690 221058815 201793583 1270685 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt0,rt300,rt3,rt168,rt11,rt0,rt0,rt1,rt2,rt11,rt0,rt1,rt0,rt0,rt0,rt353,rt354,rt3,rt419,rt264,rt265] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt99,rt99,rt99,rt35,rt35,rt35,rt99,rt35,rt35,rt35,rt99,rt35,rt355,rt420,rt421,rt264,rt265],
quote90 11937 135225714690 1543336383 201793583 1270685 0 0 0 0 0 0 [rt2,rt11,rt0,rt1,rt3,rt1,(297645594,826355),rt168,rt3,rt1,rt1,rt1,rt2,rt0,rt0,rt3,rt0,rt0,rt2,rt353,rt354,rt3,rt419,rt264,rt265] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt2,rt99,rt2,rt35,rt35,rt35,rt2,rt35,rt35,rt35,rt99,rt35,rt355,rt420,rt421,rt264,rt265]]
private theorem success : checkAll pk2_29_29_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25894982340144764,44365978051082096,39721974010885600,51950645036021520,34554646052548004,48275332191122256,46482328721186448,53960690173959296⟩,⟨25894982084461108,40967797881284864,35297336420564876,46906300030330368,31693864034731132,44170891726402352,40231354450234720,49244529954847648⟩,⟨13166245993893760,31900425322605020,31978858142011556,39307470181288144,28557280060722456,37251730161445736,35401844033283256,41761847364785496⟩,⟨13166243271050504,29961270704333760,31879655048642580,38548891826309248,25480718066575920,36351775586071472,35401841310440000,41103528507628848⟩,⟨10378254982556970,27824913380113112,30178432255012212,36802765694549240,22965713920508012,34239972516437388,34058949594889740,39571839013422672⟩,⟨10378254662842026,27824913060398168,26218396480806224,35007194911947072,21535320539662268,33510988203958320,31201449224447060,38107934657678448⟩,⟨7877979660385103,24578109906472828,26218392983825188,33371607850426376,20677081206002748,30766619899342956,30818133977955192,36557179231087312⟩,⟨7877979501765855,24578109747853580,23925841159775932,32272420448812936,19610489251915364,30250910574651200,29081780467586396,35536614263734432⟩,⟨2420090379068728,23401815925229128,21633285585805620,30962982603912648,15012148871019842,28817239031364764,26558187923998276,33960059651483348⟩,⟨2420088382999092,21037675839451276,21633283589735984,29911747141014052,15012146874950206,27261733918636544,26558185927928640,33126043939640744⟩,⟨2420088267350912,21037675723803096,21633283474087804,29911747025365872,15012146759302026,27261733802988364,26558185812280460,33126043823992564⟩,⟨1763132499579561,18732637502769184,21633279890519400,28886790811639228,15010354283793620,25745114680677844,26558182228712056,32312876867545520⟩,⟨1763132344164897,18732637347354520,18321588503281428,25480335381519404,14029078440659396,25225671771344020,24165991817352004,30920189095091920⟩,⟨1763131988009597,8020662794104646,11698205683479516,18243630215724580,9122699645906296,17098926290648758,16746017939703602,22387184228522504⟩,⟨4562995058,5844135793441760,5276963566158876,11121094796605576,6512560151505502,12423744991635660,11789519154669320,17700703994799476⟩]
private theorem credit : claim92 pk2_29_29_1_0 mn introIndices startCap (flat92 55156739421837696) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_1_0 lg 55156739421837696 ≤ 97434300766387532 := by decide +kernel
theorem cert : Cert pk2_29_29_1_0 vx1 97434300766387532 := approve _ lg mn tickets _ success 55156739421837696 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_29_1_0 97434300766387532 ≤ 101040657663140231 := by decide +kernel
end pk2_29_29_1_0_v
namespace pk2_29_29_20_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1174100839771,182215539723,16430796142,0],
vx0,
vx0,
![447791531592,0,0,1242687393],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,556565949223,0,0],
![7824952430985,0,140238635479,1831845943],
![0,4006201814,31267297669,0],
![32558022747450,696171224321,0,0],
vx13] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1578100225172,122989391222,23811646521,580764470]
  | some i => match i.val with
    | 1 => ![339162344841,51041105712,8669967151,546762934]
    | 3 => vx54
    | 4 => vx55
    | 5 => vx38
    | 7 => vx38
    | 9 => ![1378996702451,119017206866,22092385610,669607614]
    | 10 => vx38
    | 12 => ![1413776687451,118873306138,21332201501,651420038]
    | 13 => vx38
    | 15 => ![1501512553928,121586329142,22909402241,612627138]
    | 16 => ![1956567869396,137163356760,29522269594,466541380]
    | 17 => vx38
    | 18 => ![1383724224122,118305673662,20878747871,667135400]
    | 23 => ![1578100225172,123549035390,23811646651,580764076]
    | 24 => ![1578100225172,123549035390,23811646651,580764076]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt2,rt0,rt2,rt424,rt358,rt359,rt360,rt1,rt3,rt794,rt0,(236431767,1071976),rt2,(228615860,1116140),rt5,rt2,rt0,rt1,rt606,rt607,rt691,rt565,rt208,rt162] [rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt172,rt172,rt172,rt70,rt70,rt70,rt172,rt70,rt70,rt70,rt172,rt70,rt70,rt349,rt349,rt208,rt162],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt2,(267352056,932865),rt0,rt3,rt0,rt361,rt2,rt362,rt0,rt0,rt608,rt1,rt3,rt3,rt0,rt1,rt0,rt0,rt0,rt609,rt610,(193075468,1342937),(119254036,2257250),rt960,rt961] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt173,rt173,rt173,rt71,rt71,rt71,rt173,rt71,rt71,rt71,rt173,rt71,rt71,(110699786,2442379),(111013516,2434894),rt960,rt961],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt3,rt368,rt3,rt427,rt1,rt363,rt364,rt365,rt1,rt0,rt795,rt1,rt2,rt11,rt1,rt2,rt2,rt0,rt1,rt612,rt613,(191268597,1357911),(118138013,2278691),rt962,rt963] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt174,rt174,rt174,rt72,rt72,rt72,rt174,rt72,rt72,rt72,rt174,rt72,rt72,(109748298,2465080),(109974610,2459680),rt962,rt963],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt12,rt0,rt0,rt2,rt0,rt0,rt0,rt58,rt169,rt1,(185396208,1406579),rt2,rt5,rt0,rt5,rt2,rt21,rt7,rt7,rt175,rt176,rt0,rt407,rt259,rt260] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt41,rt2,rt2,rt10,rt10,rt10,rt41,rt10,rt10,rt10,rt41,rt10,rt10,rt408,rt409,rt259,rt260],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt0,rt3,rt0,rt3,rt3,rt73,rt1,rt58,rt0,rt0,rt0,rt3,rt0,rt0,rt5,rt2,rt0,rt0,rt2,rt175,rt176,rt964,rt407,rt259,rt260] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt41,rt41,rt41,rt10,rt10,rt10,rt41,rt10,rt10,rt10,rt41,rt10,rt10,rt408,rt409,rt259,rt260],
quote90 11937 119016340520 4818232467 168170300 1556517 0 0 0 0 0 0 [rt1,rt3,rt2,rt1,rt3,rt1,rt3,rt729,rt5,rt2,rt2,rt0,rt2,rt0,rt3,rt1,rt3,rt1,rt3,rt730,rt731,rt0,(122425489,2196320),rt965,rt966] [rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt0,rt0,rt0,rt124,rt124,rt124,rt0,rt124,rt124,rt124,rt0,rt124,rt124,rt967,rt967,rt965,rt966],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt12,rt1,rt5,rt0,rt0,rt0,rt1,rt58,rt0,rt7,rt2,rt7,rt2,rt0,rt1,rt1,rt2,rt0,rt0,rt175,rt176,rt0,rt407,rt259,rt260] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt2,rt10,rt10,rt10,rt12,rt10,rt10,rt10,rt5,rt10,rt10,rt408,rt409,rt259,rt260],
quote90 11937 118872510904 4633610532 172411763 1514188 0 0 0 0 0 0 [rt2,rt11,rt0,rt1,rt1,rt516,rt3,rt517,rt2,rt0,rt0,rt0,rt3,rt0,rt0,rt1,rt0,rt1,rt5,rt614,rt615,(198846923,1295105),(122818804,2188763),rt968,rt969] [rt63,rt63,rt63,rt63,rt63,rt63,rt63,rt63,rt229,rt229,rt229,rt74,rt74,rt74,rt229,rt74,rt74,rt74,rt229,rt74,rt74,(113739001,2369869),(114331956,2355722),rt968,rt969],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt1,rt1,rt1,rt5,rt0,rt73,rt2,rt58,rt12,rt0,rt2,rt0,rt2,rt12,rt0,rt5,rt5,rt0,rt0,rt175,rt176,rt2,rt407,rt259,rt260] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt41,rt41,rt41,rt10,rt10,rt10,rt41,rt10,rt10,rt10,rt41,rt10,rt10,rt408,rt409,rt259,rt260],
quote90 11937 121585494209 4463267440 183111283 1425516 0 0 0 0 0 0 [rt21,rt0,rt5,rt0,rt5,rt1,rt0,(141416010,1882367),rt0,rt2,rt5,rt1,rt7,rt2,rt5,rt1,rt169,rt7,rt7,(92565126,2945636),rt739,(200453281,1281793),(123810979,2169702),rt970,rt971] [rt291,rt291,rt291,rt291,rt291,rt291,rt291,rt291,rt0,rt0,rt5,rt125,rt125,rt125,(174071606,1500432),rt125,rt125,rt125,(174071606,1500432),rt125,rt125,(114746797,2345825),(115255571,2334069),rt970,rt971],
quote90 11937 137162527300 869173874 202924386 1261313 0 0 0 0 0 0 [rt3,rt3,rt0,rt1,rt0,rt1,rt1,rt518,rt0,rt1,rt2,rt1,rt0,rt0,rt0,rt0,rt1,rt2,rt1,rt616,rt617,(208784880,1228198),(128957033,2070835),rt972,rt973] [rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt269,rt269,rt269,rt75,rt75,rt75,rt269,rt75,rt75,rt75,rt1,rt75,rt75,(118972271,2262663),(120046031,2242034),rt972,rt973],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt1,rt73,rt2,rt58,rt2,rt2,rt169,rt1,rt0,rt0,rt2,rt5,rt5,rt0,rt1,rt175,rt176,rt964,rt407,rt259,rt260] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt41,rt41,rt10,rt10,rt10,rt41,rt10,rt10,rt10,rt2,rt10,rt10,rt408,rt409,rt259,rt260],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt1,rt3,rt0,rt746,(286010200,867264),rt791,rt3,rt489,rt1,rt1,(192317199,1349221),rt1,rt0,rt2,rt3,rt0,rt0,rt0,rt11,rt747,rt748,(198296695,1299665),(122478953,2195293),rt974,rt975] [rt49,rt49,rt49,rt49,rt49,rt49,rt49,rt49,rt230,rt230,rt230,rt126,rt126,rt126,rt230,rt126,rt126,rt126,rt230,rt126,rt126,(113449254,2376782),(114015589,2363270),rt974,rt975],
quote90 11937 123548235010 2261803535 192451227 1348110 0 0 0 0 0 0 [rt3,rt1,rt3,rt3,rt1,rt231,(297645534,826355),rt122,rt2,rt0,rt2,rt3,rt5,rt3,rt0,rt0,rt0,rt1,rt0,rt292,rt293,rt603,rt604,rt356,rt357] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt38,rt38,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt976,rt605,rt356,rt357],
quote90 11937 123548235010 975284447 192451227 1348110 0 0 0 0 0 0 [rt3,rt11,rt3,rt3,rt3,rt1,rt1,rt122,rt0,rt11,rt1,rt11,rt2,rt1,rt0,rt0,rt0,rt0,rt0,rt292,rt293,rt603,rt604,rt356,rt357] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt38,rt38,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt976,rt605,rt356,rt357],
quote90 11937 122988577743 3282310445 192451227 1348110 0 0 0 0 0 0 [rt0,rt1,rt0,rt3,rt3,rt1,rt3,rt122,rt0,rt2,rt2,rt1,rt0,rt3,rt1,rt0,rt2,rt0,rt2,rt292,rt293,rt603,rt604,rt356,rt357] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt38,rt38,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt7,rt605,rt356,rt357]]
private theorem success : checkAll pk2_29_29_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22954304995729380,41425300706666704,36781296666470224,49009967691606144,31613968708132616,45334654846706872,43541651376771064,51020012829543912⟩,⟨22954304494799656,38027120291623408,32356658830903432,43965622440668912,28753186445069680,41230214136740896,37290676860573264,46303852365186192⟩,⟨21264040116796116,29749823147961016,29038180360581288,36366792399857896,26619041765798040,34383020640945092,32461166251852988,38821169583355232⟩,⟨13977957481673016,28871467496144392,29038177689183488,35608214096324444,24819993225306360,33579378050891720,32461163580455188,38162850777644040⟩,⟨11511638073972584,26976986838271992,27669063893846080,34063809996372828,22650121369828460,31905149263015508,31336943359290948,36687410117586216⟩,⟨11511637251415256,26976986015714664,24437577907314052,32646444542195332,21384383809105692,31345129983100960,29012987203440332,35380444330714824⟩,⟨9056257083176276,24098902603120392,24437575094353976,31118782691802196,20503958719048364,29076634699256020,28661029829239776,33958798341635360⟩,⟨9056256308999000,24098901828943116,22514909568779488,30241296906539696,19549982808548412,28661822917067444,27214188033162812,33089591261692260⟩,⟨4089253395522079,23454927390531160,20592241746444576,29170496051446308,15380938261063660,27550811478842508,25043272340727460,31745215105126428⟩,⟨4089252269615891,21272878490539444,20592240620538388,28203931060187816,15380937135157472,26179557032623208,25043271214821272,30990065498724580⟩,⟨4089252094354939,21272878315278492,20592240445277436,28203930884926864,15380936959896520,26179556857362256,25043271039560320,30990065323463628⟩,⟨3829167788294676,19145378815100400,20374085489469208,27261528195763664,15380934039451820,24842581949612272,25043268119115620,30253792634535660⟩,⟨3829165823737028,19145376850542752,17616597241382472,24562467847552484,14525245685919568,24420564938053744,23002041593140068,29096878699918288⟩,⟨2527564284948999,12874608857542298,6735333521497063,18181055776469516,10246813306122354,17371375559044296,16607443372956642,21737585301441060⟩,⟨3136406226,5844025165043664,5280044991577753,11124067020215190,6512173946744166,12423249571655268,11792215801915692,17703291426826794⟩]
private theorem credit : claim92 pk2_29_29_20_0 mn introIndices startCap (flat92 52216060383636736) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_20_0 lg 52216060383636736 ≤ 91574739172256713 := by decide +kernel
theorem cert : Cert pk2_29_29_20_0 vx1 91574739172256713 := approve _ lg mn tickets _ success 52216060383636736 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_29_20_0 91574739172256713 ≤ 95362907328864780 := by decide +kernel
end pk2_29_29_20_0_v
namespace pk2_29_29_21_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1174100839771,44766456326,16430796142,0],
![447791531592,0,0,0],
vx0,
![0,137449083397,0,1242687393],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,67848463149,0,1831845943],
![7824952430984,488717486075,140238635479,0],
![0,4006201814,31267297669,0],
![32558022747450,696171224321,0,0],
vx13] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1578100225173,122989391221,23811646521,580764470]
  | some i => match i.val with
    | 1 => ![339162344842,51041121341,8669967151,546762934]
    | 3 => ![693339279801,59411799342,14014070245,259534836]
    | 4 => ![594651716801,55292408863,12524991377,305435323]
    | 5 => vx39
    | 7 => vx39
    | 9 => ![1378996702452,119017206865,22092385632,669607614]
    | 10 => vx39
    | 12 => ![1413776687452,118873306138,21332201501,651420038]
    | 13 => vx39
    | 15 => ![1501512553929,121586329141,22909402241,612627138]
    | 16 => ![1956567869397,137163356759,29522269594,466541380]
    | 17 => vx39
    | 18 => ![1383724224123,118305673662,20878747871,667135400]
    | 23 => ![1578100225173,123549035389,23811646651,580764076]
    | 24 => ![1578100225173,123549035389,23811646651,580764076]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt644,rt0,rt433,rt424,rt358,rt359,rt360,rt5,rt1,rt794,rt2,(236431767,1071976),rt0,(228615860,1116140),rt2,rt5,rt0,rt1,rt606,rt607,rt691,rt565,rt208,rt162] [rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt172,rt172,rt172,rt70,rt70,rt70,rt172,rt70,rt70,rt70,rt172,rt70,rt70,rt349,rt349,rt208,rt162],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt2,rt3,rt2,(251148897,989835),rt0,rt361,rt0,rt362,rt0,rt2,rt608,rt3,rt2,rt3,rt0,rt5,rt1,rt0,rt1,rt609,rt610,(193075468,1342937),(119254036,2257250),rt960,rt961] [rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt30,rt173,rt173,rt173,rt71,rt71,rt71,rt173,rt71,rt71,rt71,rt173,rt71,rt71,(110699786,2442379),(111013516,2434894),rt960,rt961],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt3,rt368,rt1,rt1,rt611,rt363,rt364,rt365,rt2,rt0,rt795,rt1,rt0,rt3,rt2,rt0,rt0,rt0,rt2,rt612,rt613,(191268597,1357911),(118138013,2278691),rt962,rt963] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt174,rt174,rt174,rt72,rt72,rt72,rt174,rt72,rt72,rt72,rt174,rt72,rt72,(109748298,2465080),(109974610,2459680),rt962,rt963],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt5,rt0,rt1,rt2,rt3,rt0,rt0,rt58,rt7,rt0,rt0,rt0,rt7,rt0,rt5,rt5,rt2,rt12,rt2,rt175,rt176,rt0,rt407,rt259,rt260] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt41,rt5,rt41,rt10,rt10,rt10,rt41,rt10,rt10,rt10,rt41,rt10,rt10,rt408,rt409,rt259,rt260],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt2,rt1,rt0,rt1,rt3,rt73,rt435,rt58,rt2,rt1,(185396208,1406579),rt3,rt0,rt2,rt2,rt1,rt2,rt0,rt0,rt175,rt176,rt964,rt407,rt259,rt260] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt41,rt41,rt41,rt10,rt10,rt10,rt41,rt10,rt10,rt10,rt41,rt10,rt10,rt408,rt409,rt259,rt260],
quote90 11937 119016340520 4818232467 168170300 1556517 0 0 0 0 0 0 [rt1,rt1,rt1,rt11,rt1,(223155349,1146996),rt3,rt729,rt0,rt1,rt5,rt2,rt1,rt0,rt3,rt0,rt0,rt1,rt3,rt730,rt731,(198210136,1300383),(122425489,2196320),rt965,rt966] [rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt0,rt0,rt0,rt124,rt124,rt124,rt0,rt124,rt124,rt124,rt0,rt124,rt124,rt967,rt967,rt965,rt966],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt5,rt2,rt2,rt2,rt2,rt73,rt0,rt58,rt2,rt7,rt0,rt12,rt1,rt7,rt2,rt1,rt0,rt1,rt2,rt175,rt176,rt5,rt407,rt259,rt260] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt7,rt5,rt2,rt10,rt10,rt10,rt5,rt10,rt10,rt10,rt7,rt10,rt10,rt408,rt409,rt259,rt260],
quote90 11937 118872510904 4633610532 172411763 1514188 0 0 0 0 0 0 [rt0,rt3,rt3,rt796,rt2,rt516,rt1,rt517,rt2,rt2,rt735,rt1,rt3,rt1,rt5,rt0,rt1,rt1,rt2,rt614,rt615,(198846923,1295105),(122818804,2188763),rt968,rt969] [rt63,rt63,rt63,rt63,rt63,rt63,rt63,rt63,rt229,rt2,rt229,rt74,rt74,rt74,rt229,rt74,rt74,rt74,rt229,rt74,rt74,(113739001,2369869),(114331956,2355722),rt968,rt969],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt5,rt1,rt0,rt0,rt2,rt73,rt5,rt58,rt12,rt0,rt7,rt21,rt0,rt5,rt0,rt21,rt2,rt0,rt1,rt175,rt176,rt5,rt407,rt259,rt260] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt41,rt2,rt2,rt10,rt10,rt10,rt41,rt10,rt10,rt10,rt41,rt10,rt10,rt408,rt409,rt259,rt260],
quote90 11937 121585494209 4463267440 183111283 1425516 0 0 0 0 0 0 [rt5,rt1,rt5,rt1,rt1,rt1,rt5,(141416010,1882367),rt0,rt2,rt0,rt0,rt7,rt0,rt12,rt5,rt12,rt12,rt2,(92565126,2945636),rt739,(200453281,1281793),(123810979,2169702),rt970,rt971] [rt291,rt291,rt291,rt291,rt291,rt291,rt291,rt291,rt0,rt2,rt2,rt125,rt125,rt125,(174071606,1500432),rt125,rt125,rt125,rt0,rt125,rt125,(114746797,2345825),(115255571,2334069),rt970,rt971],
quote90 11937 137162527300 869173874 170456489 1530393 0 0 0 0 0 0 [rt3,rt3,rt0,rt3,rt3,rt1,rt3,rt518,rt2,rt0,rt2,rt3,rt1,rt3,rt0,rt1,rt5,rt2,rt0,rt616,rt617,rt0,(128957033,2070835),rt972,rt973] [rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt269,rt269,rt269,rt75,rt75,rt75,rt269,rt75,rt75,rt75,rt269,rt75,rt75,(118972271,2262663),(120046031,2242034),rt972,rt973],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt0,rt1,rt0,rt0,rt0,rt73,rt0,rt58,rt21,rt2,rt2,rt0,rt0,rt0,rt1,rt2,rt0,rt0,rt2,rt175,rt176,rt964,rt407,rt259,rt260] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt2,rt41,rt10,rt10,rt10,rt2,rt10,rt10,rt10,rt41,rt10,rt10,rt408,rt409,rt259,rt260],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt0,rt3,rt5,rt1,rt3,rt1,rt1,rt489,rt2,rt3,(192317199,1349221),rt1,rt2,rt0,rt3,rt2,rt1,rt1,rt3,rt747,rt748,(198296695,1299665),(122478953,2195293),rt974,rt975] [rt49,rt49,rt49,rt49,rt49,rt49,rt49,rt49,rt230,rt230,rt230,rt126,rt126,rt126,rt230,rt126,rt126,rt126,rt230,rt126,rt126,(113449254,2376782),(114015589,2363270),rt974,rt975],
quote90 11937 123548235010 2261803535 192451227 1348110 0 0 0 0 0 0 [rt3,rt3,rt3,rt1,rt3,rt231,rt1,rt122,rt0,rt5,rt2,rt3,rt1,rt3,rt0,rt0,rt2,rt2,rt0,rt292,rt293,rt603,rt604,rt356,rt357] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt38,rt0,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt976,rt605,rt356,rt357],
quote90 11937 123548235010 975284447 192451227 1348110 0 0 0 0 0 0 [rt3,rt1,rt1,rt1,rt1,rt231,rt3,rt122,rt0,rt1,rt5,rt3,rt2,rt0,rt0,rt0,rt2,rt0,rt0,rt292,rt293,rt603,rt604,rt356,rt357] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt38,rt38,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt976,rt605,rt356,rt357],
quote90 11937 122988577743 2224356382 192451227 1348110 0 0 0 0 0 0 [rt1,rt3,rt1,rt3,rt1,rt231,rt1,rt122,rt1,rt0,rt2,rt3,rt2,rt3,rt1,rt0,rt0,rt5,rt2,rt292,rt293,rt603,rt604,rt356,rt357] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt38,rt38,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt20,rt38,rt20,rt20,rt7,rt605,rt356,rt357]]
private theorem success : checkAll pk2_29_29_21_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20967685803344328,39438681514281648,34794677474085168,47023348499221088,29627349515747564,43348035654321824,41555032184386016,49033393637158848⟩,⟨20967685302408892,36040501099232640,30370039638512660,41979003248278144,26766567252678916,39243594944350128,35304057668182488,44317233172795424⟩,⟨19277420924403632,27763203955568536,27051561168188804,34380173207465408,24632422573405560,32396401448552608,30474547059460500,36834550390962752⟩,⟨11991338289274180,26884848303745560,27051558496784652,33621594903925608,22833374032907528,31592758858492884,30474544388056348,36176231585245208⟩,⟨9525018881566782,24990367645866188,25682444701440276,32077190803967024,20663502177422660,29918530070609712,29350324166885136,34700790925180420⟩,⟨9525018058388754,24990366822688160,22450958714287548,30659825349168832,19397764616079192,29358510790074464,27026368010413844,33393825137688312⟩,⟨7069637890143167,22112283410087296,22450955901320876,29132163498769092,18517339526015252,27090015506222916,26674410636206688,31972179148602256⟩,⟨7069637115962895,22112282635907024,20528290375743392,28254677713503600,17563363615512306,26675203724031344,25227568840126728,31102972068656152⟩,⟨2102634202479254,21468308197488340,18605622553401756,27183876858403492,13394319068020836,25564192285799688,23056653147684656,29758595912083600⟩,⟨2102633076585194,19286259297508748,18605621427507696,26217311867157124,13394317942126776,24192937839592512,23056652021790596,29003446305693888⟩,⟨2102632901322402,19286259122245956,18605621252244904,26217311691894332,13394317766863984,24192937664329720,23056651846527804,29003446130431096⟩,⟨1842548595254900,17158759622060618,18387466296429432,25274909002723888,13394314846412040,22855962756572496,23056648926075860,28267173441495892⟩,⟨1842546630691460,17158757657497178,15629978048336904,22575848654506928,12538626492873996,22433945745008172,21015422400094508,27110259506872720⟩,⟨2851500284,9990042185406052,6661146553269027,16194436583421998,8260194113074829,15384756365996770,14620824179909118,19750966108393536⟩,⟨2678762028,5590384190670033,4440765146607856,10031146658515860,5618474776265040,11275909884446708,10059237244110868,15716672352292536⟩]
private theorem credit : claim92 pk2_29_29_21_0 mn introIndices startCap (flat92 50229444676067896) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_21_0 lg 50229444676067896 ≤ 89588123464694131 := by decide +kernel
theorem cert : Cert pk2_29_29_21_0 vx1 89588123464694131 := approve _ lg mn tickets _ success 50229444676067896 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_29_21_0 89588123464694131 ≤ 93194480361446830 := by decide +kernel
end pk2_29_29_21_0_v
namespace pk2_29_29_24_0_v
private def lg : Ledger := ⟨vx1,vx9,fun i => ([vx0,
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
vx62,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,212953005367,6336373607,2208498430],
![7201496633964,363054607978,118393718876,0],
![0,8246367469,3923060967,0],
![33804119729130,738255906847,43696972744,0],
vx13] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx89
  | some i => match i.val with
    | 1 => ![339162325144,51041108256,8669967031,546763208]
    | 3 => ![738601132802,59411246451,13243075954,259539130]
    | 4 => ![914551630373,70570931743,17519895973,193422830]
    | 5 => vx40
    | 7 => vx40
    | 9 => ![1811201466978,132967047846,24377708440,672076890]
    | 10 => vx40
    | 12 => ![1791446454649,132825838806,23662600601,679915474]
    | 13 => vx40
    | 15 => ![1904720345299,133636699941,24762888245,637259104]
    | 16 => ![2601166650349,147772900383,29780347421,467242694]
    | 17 => vx40
    | 18 => ![1775597232511,132414995729,22778739056,686204150]
    | 23 => vx89
    | 24 => vx89
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt2,(222163946,1152598),rt797,rt429,rt411,rt412,rt413,rt0,(270892183,920418),rt5,(323112356,736815),rt1,rt3,rt1,rt5,rt0,rt0,(237330306,1066899),rt749,rt750,rt889,rt890,rt208,rt162] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt232,rt232,rt232,rt127,rt127,rt127,rt232,rt127,rt127,rt127,rt232,rt127,rt127,rt476,rt476,rt208,rt162],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt1,rt1,rt2,rt439,rt1,rt414,rt2,rt415,rt3,rt1,rt2,rt1,rt2,rt0,rt1,rt3,rt0,rt2,rt1,rt752,rt753,(171089400,1525148),(105674230,2562280),rt597,rt598] [rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt233,rt233,rt233,rt155,rt155,rt155,rt233,rt155,rt155,rt155,rt233,rt155,rt754,(98372082,2765145),(98372082,2765145),rt597,rt598],
quote90 11937 70570144689 7704201388 265452915 939542 265452915 939542 188956942 1377069 154589520 1711702 [rt3,rt3,rt3,rt3,(276442330,900904),rt1,(252253620,985950),(124569660,2155126),rt3,rt0,(183856971,1419336),rt0,rt0,rt0,rt0,rt3,rt0,rt0,rt1,(83925270,3263788),(44208760,6313081),(174310874,1498449),(107663990,2514808),(128976901,2070453),(135359102,1973635)] [rt203,rt203,rt203,rt203,rt203,rt203,rt203,rt203,rt294,rt294,rt294,rt204,rt204,rt204,rt294,rt204,rt204,rt204,rt294,rt204,rt204,(100224348,2711417),(100224348,2711417),(128976901,2070453),(135359102,1973635)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt7,rt0,rt2,rt2,rt0,rt2,rt0,rt68,rt7,rt0,rt2,rt1,rt0,rt1,rt7,rt7,rt7,rt5,rt21,rt234,rt235,(176898667,1477003),rt721,rt154,rt167] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt32,rt32,rt16,rt16,rt16,rt32,rt16,rt16,rt16,rt32,rt16,rt236,rt410,rt410,rt154,rt167],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt0,rt1,rt1,rt1,rt3,rt128,rt1,rt68,rt1,rt0,rt0,rt3,rt5,rt1,rt1,rt0,rt0,rt0,rt5,rt234,rt235,(176898667,1477003),rt721,rt154,rt167] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt32,rt32,rt16,rt16,rt16,rt32,rt16,rt16,rt16,rt32,rt16,rt236,rt410,rt410,rt154,rt167],
quote90 11937 132966264395 4309522078 206590679 1240596 0 0 0 0 0 0 [rt0,rt3,rt1,rt1,rt11,rt1,rt1,rt759,rt0,rt11,rt2,rt3,rt0,rt1,rt11,rt7,rt1,rt1,rt3,rt760,rt761,(178817843,1461098),(110447742,2448392),(129709721,2058761),(135860450,1966080)] [rt129,rt129,rt129,rt129,rt129,rt129,rt129,rt129,rt238,rt238,rt238,rt130,rt130,rt130,rt238,rt130,rt130,rt130,rt238,rt130,rt130,(102815742,2636250),(102815742,2636250),(129709721,2058761),(135860450,1966080)],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt7,rt1,rt7,rt1,rt0,rt128,rt2,rt68,rt2,rt7,rt2,rt21,rt0,rt1,rt1,rt1,rt5,rt0,rt1,rt234,rt235,rt2,rt721,rt154,rt167] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt21,rt21,rt7,rt16,rt16,rt16,rt7,rt16,rt16,rt16,rt7,rt16,rt236,rt410,rt410,rt154,rt167],
quote90 11937 132825033955 4103361352 200530441 1281153 0 0 0 0 0 0 [rt5,rt1,rt0,rt3,rt0,(239016104,1057373),rt1,rt763,rt5,rt5,rt764,rt0,rt3,rt2,rt0,rt0,rt0,rt1,rt1,rt765,rt766,(178456149,1464095),(110224340,2453722),(129650911,2059647),(135820215,1966686)] [rt131,rt131,rt131,rt131,rt131,rt131,rt131,rt131,rt239,rt239,rt239,rt132,rt132,rt132,rt239,rt132,rt132,rt132,rt239,rt132,rt132,(102607776,2642282),(102607776,2642282),(129650911,2059647),(135820215,1966686)],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt1,rt0,rt1,rt1,rt1,rt128,rt1,rt68,rt21,rt0,rt5,rt12,rt0,rt7,rt0,rt5,rt12,rt5,rt2,rt234,rt235,rt0,rt721,rt154,rt167] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt32,rt32,rt16,rt16,rt16,rt32,rt16,rt16,rt16,rt32,rt16,rt236,rt410,rt410,rt154,rt167],
quote90 11937 133635900343 3998888042 202924386 1261313 0 0 0 0 0 0 [rt21,rt0,rt5,rt1,rt0,rt0,rt1,rt5,rt0,rt0,rt2,rt0,rt7,rt0,rt5,rt0,rt7,rt5,rt21,rt768,rt769,(180530078,1446907),(111505313,2423161),(129988126,2054566),(136050916,1963210)] [rt133,rt133,rt133,rt133,rt133,rt133,rt133,rt133,rt261,rt261,rt261,rt158,rt158,rt158,rt261,rt158,rt158,rt158,rt261,rt158,rt770,(103800233,2607693),(103800233,2607693),(129988126,2054566),(136050916,1963210)],
quote90 11039 147772055442 237939421 250671290 991514 0 0 0 0 0 0 [rt3,rt3,rt0,rt3,rt3,rt3,rt3,rt431,rt3,rt2,rt5,rt2,rt1,rt0,rt0,rt3,rt1,rt1,rt0,rt772,rt773,(193281304,1341231),(119381171,2254807),rt599,rt600] [rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt295,rt295,rt5,rt159,rt159,rt159,rt2,rt159,rt159,rt159,rt295,rt159,rt774,(108625118,2491877),(111131866,2432070),rt599,rt600],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt1,rt2,rt0,rt0,rt5,rt128,rt0,rt68,rt12,rt2,rt12,rt1,rt1,rt1,rt2,rt5,rt1,rt2,rt1,rt234,rt235,rt2,rt721,rt154,rt167] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt32,rt32,rt16,rt16,rt16,rt32,rt16,rt16,rt16,rt32,rt16,rt236,rt410,rt410,rt154,rt167],
quote90 11937 132414209251 4777497389 193040091 1343230 0 0 0 0 0 0 [rt1,rt3,rt0,rt3,rt3,rt1,rt3,rt776,rt1,rt3,rt0,rt0,rt2,rt3,(316253726,760930),rt0,rt0,rt0,rt2,rt777,rt778,(178165967,1466500),(110045108,2457999),(129603728,2060358),(135787936,1967173)] [rt134,rt134,rt134,rt134,rt134,rt134,rt134,rt134,rt240,rt240,rt240,rt160,rt160,rt160,rt240,rt160,rt160,rt160,rt240,rt160,rt779,(102440929,2647122),(102440929,2647122),(129603728,2060358),(135787936,1967173)],
quote90 11937 135225714690 1618176933 201793583 1270685 0 0 0 0 0 0 [rt3,rt1,rt3,rt1,rt1,rt1,rt1,rt168,rt3,rt1,rt0,rt5,rt5,rt0,rt2,rt3,rt0,rt0,rt2,rt327,rt328,(183736162,1420337),(113485567,2375916),rt267,rt268] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt47,rt34,rt34,rt34,rt47,rt34,rt34,rt34,rt47,rt34,rt329,(104811255,2582869),(105643651,2563009),rt267,rt268],
quote90 10181 135225714690 221058815 201793583 1270685 0 0 0 0 0 0 [rt1,rt3,rt3,rt3,rt3,rt300,rt1,rt168,rt1,rt5,rt432,rt0,rt2,rt3,rt2,rt3,rt1,rt0,rt0,rt327,rt328,(183736162,1420337),(113485567,2375916),rt267,rt268] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt47,rt34,rt34,rt34,rt47,rt34,rt34,rt34,rt47,rt34,rt329,(104811255,2582869),(105643651,2563009),rt267,rt268],
quote90 11937 135225714690 2702708722 170456489 1530393 0 0 0 0 0 0 [rt1,rt1,rt0,rt3,rt3,rt300,rt3,rt168,rt3,rt0,rt432,rt1,rt0,rt2,rt0,rt3,rt0,rt0,rt0,rt327,rt328,(183736162,1420337),(113485567,2375916),rt267,rt268] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt47,rt34,rt34,rt34,rt47,rt34,rt34,rt34,rt47,rt34,rt329,(104811255,2582869),(105643651,2563009),rt267,rt268]]
private theorem success : checkAll pk2_29_29_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨27965115415023848,46436111125961176,41792107085764688,54020778110900608,36624779127427088,50345465266001352,48552461796065536,56030823248838384⟩,⟨27965115183359148,43037930980182912,37367469519462912,48976433129228400,33763997133629172,46241024825300384,42301487549132752,51314663053745680⟩,⟨15236379219096970,33970558547808236,34048991367214756,41377603406491352,30636757285989944,39320784529498664,37471977258486472,43831980589988712⟩,⟨15236375257920890,32031402691204144,33949787035512968,40619023813179624,27550850053446308,38421907572941856,37471973297310392,43173660494499240⟩,⟨12448386312631974,29895044710188116,32248563585087216,38872897024624248,25035845250583016,36310103846512392,36129080924964744,41641970343497680⟩,⟨12448385419620414,29895043817176556,28288527237584612,37077325668725464,23605451296440656,35581118960736716,33271579981225444,40178065414456832⟩,⟨9948109655215658,26648239901303388,28288522978655744,35441737845256932,22747211200833304,32836749894173504,32888263972785740,38627309225917872⟩,⟨9948109138769646,26648239384857376,25995970796779724,34342550085816728,21680618888919156,32321040211654984,31151910104590180,37606743900738224⟩,⟨4490218963665860,25471944509826244,23703414170402752,33033111188509784,17082277455616974,30887367615961892,28628316508595404,36030188236080472⟩,⟨4490218306550848,23107805763003024,23703413513287740,31981877064565812,17082276798501962,29331863842188296,28628315851480392,35196173863192500⟩,⟨4490218164264084,23107805620716260,23703413371000976,31981876922279048,17082276656215198,29331863699901532,28628315709193628,35196173720905736⟩,⟨3833261809689525,20802766812879140,23703409200629364,30956920121749196,17080483593903582,27815243990787800,28628311538822016,34383006177655476⟩,⟨3833260806008821,20802765809198436,20391716965125356,27550463843363332,16099206902503318,27295800233187940,26236120279195924,32990317556935840⟩,⟨8104352920,11138946120392704,13768334087386688,20313758619631752,11192828049813468,19169054694555928,18816146343610772,24457312632429668⟩,⟨7935098220,6097779682274355,6199752548119270,12297524295295404,7406262415170976,13571087772030568,13606007028192026,19770832385051616⟩]
private theorem credit : claim92 pk2_29_29_24_0 mn introIndices startCap (flat92 57226872406620168) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_29_24_0 lg 57226872406620168 ≤ 97073932431715415 := by decide +kernel
theorem cert : Cert pk2_29_29_24_0 vx1 97073932431715415 := approve _ lg mn tickets _ success 57226872406620168 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_29_24_0 97073932431715415 ≤ 100862100588323482 := by decide +kernel
end pk2_29_29_24_0_v

end
end Band78A1.Early80

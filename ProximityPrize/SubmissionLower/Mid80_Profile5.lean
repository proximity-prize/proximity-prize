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
def pk1_26_18_16_0 : Profile := ⟨HS329, ML588, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk1_26_18_16_0_seedTab (i : ℕ) : Mass := ML589.getD i (fun _ => 0)
private theorem pk1_26_18_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_16_0.cutWeight 0) i k = pk1_26_18_16_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_16_0.cutWeight 0) pk1_26_18_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_16_0_seedLimit_eq : pk1_26_18_16_0.seedLimit = 1514818244 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_16_0.cutWeight 0) pk1_26_18_16_0.history pk1_26_18_16_0_seedTab pk1_26_18_16_0_seedRun]; decide +kernel
private def pk1_26_18_16_0_pointTab (i : ℕ) : Mass := ML590.getD i (fun _ => 0)
private theorem pk1_26_18_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_16_0.cutWeight 2) i k = pk1_26_18_16_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_16_0.cutWeight 2) pk1_26_18_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_16_0_pointLimit_eq : pk1_26_18_16_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_16_0.cutWeight 2) (fun _ => pk1_26_18_16_0.initialMass) pk1_26_18_16_0_pointTab pk1_26_18_16_0_pointRun]; decide +kernel
theorem pk1_26_18_16_0_valid : pk1_26_18_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_16_0 W55 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_16_0
section Prof_pk1_26_18_18_0
def pk1_26_18_18_0 : Profile := ⟨HS49, ML135, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk1_26_18_18_0_seedTab (i : ℕ) : Mass := ML136.getD i (fun _ => 0)
private theorem pk1_26_18_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_18_0.cutWeight 0) i k = pk1_26_18_18_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_18_0.cutWeight 0) pk1_26_18_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_18_0_seedLimit_eq : pk1_26_18_18_0.seedLimit = 1364263414 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_18_0.cutWeight 0) pk1_26_18_18_0.history pk1_26_18_18_0_seedTab pk1_26_18_18_0_seedRun]; decide +kernel
private def pk1_26_18_18_0_pointTab (i : ℕ) : Mass := ML137.getD i (fun _ => 0)
private theorem pk1_26_18_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_18_0.cutWeight 2) i k = pk1_26_18_18_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_18_0.cutWeight 2) pk1_26_18_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_18_0_pointLimit_eq : pk1_26_18_18_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_18_0.cutWeight 2) (fun _ => pk1_26_18_18_0.initialMass) pk1_26_18_18_0_pointTab pk1_26_18_18_0_pointRun]; decide +kernel
theorem pk1_26_18_18_0_valid : pk1_26_18_18_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_18_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_18_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_18_0
section Prof_pk1_26_18_2_0
def pk1_26_18_2_0 : Profile := ⟨HS143, ML331, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk1_26_18_2_0_seedTab (i : ℕ) : Mass := ML332.getD i (fun _ => 0)
private theorem pk1_26_18_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_2_0.cutWeight 0) i k = pk1_26_18_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_2_0.cutWeight 0) pk1_26_18_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_2_0_seedLimit_eq : pk1_26_18_2_0.seedLimit = 1373026538 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_2_0.cutWeight 0) pk1_26_18_2_0.history pk1_26_18_2_0_seedTab pk1_26_18_2_0_seedRun]; decide +kernel
private def pk1_26_18_2_0_pointTab (i : ℕ) : Mass := ML333.getD i (fun _ => 0)
private theorem pk1_26_18_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_2_0.cutWeight 2) i k = pk1_26_18_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_2_0.cutWeight 2) pk1_26_18_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_2_0_pointLimit_eq : pk1_26_18_2_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_2_0.cutWeight 2) (fun _ => pk1_26_18_2_0.initialMass) pk1_26_18_2_0_pointTab pk1_26_18_2_0_pointRun]; decide +kernel
theorem pk1_26_18_2_0_valid : pk1_26_18_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_2_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_2_0
section Prof_pk1_26_26_10_0
def pk1_26_26_10_0 : Profile := ⟨HS237, ML476, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk1_26_26_10_0_seedTab (i : ℕ) : Mass := ML74.getD i (fun _ => 0)
private theorem pk1_26_26_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_10_0.cutWeight 0) i k = pk1_26_26_10_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_10_0.cutWeight 0) pk1_26_26_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_10_0_seedLimit_eq : pk1_26_26_10_0.seedLimit = (33623673597 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_10_0.cutWeight 0) pk1_26_26_10_0.history pk1_26_26_10_0_seedTab pk1_26_26_10_0_seedRun]; decide +kernel
private def pk1_26_26_10_0_pointTab (i : ℕ) : Mass := ML75.getD i (fun _ => 0)
private theorem pk1_26_26_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_10_0.cutWeight 2) i k = pk1_26_26_10_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_10_0.cutWeight 2) pk1_26_26_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_10_0_pointLimit_eq : pk1_26_26_10_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_10_0.cutWeight 2) (fun _ => pk1_26_26_10_0.initialMass) pk1_26_26_10_0_pointTab pk1_26_26_10_0_pointRun]; decide +kernel
theorem pk1_26_26_10_0_valid : pk1_26_26_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_10_0 W53 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_10_0
section Prof_pk1_26_26_18_0
def pk1_26_26_18_0 : Profile := ⟨HS330, ML591, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk1_26_26_18_0_seedTab (i : ℕ) : Mass := ML563.getD i (fun _ => 0)
private theorem pk1_26_26_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_18_0.cutWeight 0) i k = pk1_26_26_18_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_18_0.cutWeight 0) pk1_26_26_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_18_0_seedLimit_eq : pk1_26_26_18_0.seedLimit = 1350254632 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_18_0.cutWeight 0) pk1_26_26_18_0.history pk1_26_26_18_0_seedTab pk1_26_26_18_0_seedRun]; decide +kernel
private def pk1_26_26_18_0_pointTab (i : ℕ) : Mass := ML564.getD i (fun _ => 0)
private theorem pk1_26_26_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_18_0.cutWeight 2) i k = pk1_26_26_18_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_18_0.cutWeight 2) pk1_26_26_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_18_0_pointLimit_eq : pk1_26_26_18_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_18_0.cutWeight 2) (fun _ => pk1_26_26_18_0.initialMass) pk1_26_26_18_0_pointTab pk1_26_26_18_0_pointRun]; decide +kernel
theorem pk1_26_26_18_0_valid : pk1_26_26_18_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_18_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_18_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_18_0
section Prof_pk1_26_26_24_0
def pk1_26_26_24_0 : Profile := ⟨HS50, ML138, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk1_26_26_24_0_seedTab (i : ℕ) : Mass := ML71.getD i (fun _ => 0)
private theorem pk1_26_26_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_24_0.cutWeight 0) i k = pk1_26_26_24_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_24_0.cutWeight 0) pk1_26_26_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_24_0_seedLimit_eq : pk1_26_26_24_0.seedLimit = (37169938022 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_24_0.cutWeight 0) pk1_26_26_24_0.history pk1_26_26_24_0_seedTab pk1_26_26_24_0_seedRun]; decide +kernel
private def pk1_26_26_24_0_pointTab (i : ℕ) : Mass := ML72.getD i (fun _ => 0)
private theorem pk1_26_26_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_24_0.cutWeight 2) i k = pk1_26_26_24_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_24_0.cutWeight 2) pk1_26_26_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_24_0_pointLimit_eq : pk1_26_26_24_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_24_0.cutWeight 2) (fun _ => pk1_26_26_24_0.initialMass) pk1_26_26_24_0_pointTab pk1_26_26_24_0_pointRun]; decide +kernel
theorem pk1_26_26_24_0_valid : pk1_26_26_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_24_0 W17 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_24_0
section Prof_pk1_26_26_2_0
def pk1_26_26_2_0 : Profile := ⟨HS144, ML334, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk1_26_26_2_0_seedTab (i : ℕ) : Mass := ML74.getD i (fun _ => 0)
private theorem pk1_26_26_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_2_0.cutWeight 0) i k = pk1_26_26_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_2_0.cutWeight 0) pk1_26_26_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_2_0_seedLimit_eq : pk1_26_26_2_0.seedLimit = 1359099936 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_2_0.cutWeight 0) pk1_26_26_2_0.history pk1_26_26_2_0_seedTab pk1_26_26_2_0_seedRun]; decide +kernel
private def pk1_26_26_2_0_pointTab (i : ℕ) : Mass := ML75.getD i (fun _ => 0)
private theorem pk1_26_26_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_2_0.cutWeight 2) i k = pk1_26_26_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_2_0.cutWeight 2) pk1_26_26_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_2_0_pointLimit_eq : pk1_26_26_2_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_2_0.cutWeight 2) (fun _ => pk1_26_26_2_0.initialMass) pk1_26_26_2_0_pointTab pk1_26_26_2_0_pointRun]; decide +kernel
theorem pk1_26_26_2_0_valid : pk1_26_26_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_2_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_2_0
section Prof_pk1_26_26_8_0
def pk1_26_26_8_0 : Profile := ⟨HS238, ML477, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk1_26_26_8_0_seedTab (i : ℕ) : Mass := ML287.getD i (fun _ => 0)
private theorem pk1_26_26_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_8_0.cutWeight 0) i k = pk1_26_26_8_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_8_0.cutWeight 0) pk1_26_26_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_8_0_seedLimit_eq : pk1_26_26_8_0.seedLimit = (37289951047 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_8_0.cutWeight 0) pk1_26_26_8_0.history pk1_26_26_8_0_seedTab pk1_26_26_8_0_seedRun]; decide +kernel
private def pk1_26_26_8_0_pointTab (i : ℕ) : Mass := ML288.getD i (fun _ => 0)
private theorem pk1_26_26_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_8_0.cutWeight 2) i k = pk1_26_26_8_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_8_0.cutWeight 2) pk1_26_26_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_8_0_pointLimit_eq : pk1_26_26_8_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_8_0.cutWeight 2) (fun _ => pk1_26_26_8_0.initialMass) pk1_26_26_8_0_pointTab pk1_26_26_8_0_pointRun]; decide +kernel
theorem pk1_26_26_8_0_valid : pk1_26_26_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_8_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_8_0
section Prof_pk1_26_2_0_0
def pk1_26_2_0_0 : Profile := ⟨HS331, ML592, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk1_26_2_0_0_seedTab (i : ℕ) : Mass := ML290.getD i (fun _ => 0)
private theorem pk1_26_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_2_0_0.cutWeight 0) i k = pk1_26_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_2_0_0.cutWeight 0) pk1_26_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_2_0_0_seedLimit_eq : pk1_26_2_0_0.seedLimit = 1532713344 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_2_0_0.cutWeight 0) pk1_26_2_0_0.history pk1_26_2_0_0_seedTab pk1_26_2_0_0_seedRun]; decide +kernel
private def pk1_26_2_0_0_pointTab (i : ℕ) : Mass := ML291.getD i (fun _ => 0)
private theorem pk1_26_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_2_0_0.cutWeight 2) i k = pk1_26_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_2_0_0.cutWeight 2) pk1_26_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_2_0_0_pointLimit_eq : pk1_26_2_0_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_2_0_0.cutWeight 2) (fun _ => pk1_26_2_0_0.initialMass) pk1_26_2_0_0_pointTab pk1_26_2_0_0_pointRun]; decide +kernel
theorem pk1_26_2_0_0_valid : pk1_26_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_2_0_0 W55 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_2_0_0
section Prof_pk1_2_2_0_0
def pk1_2_2_0_0 : Profile := ⟨HS51, ML139, [], [], ![0, 0, 0, 0], 0, 0, 320, 8360⟩
private def pk1_2_2_0_0_seedTab (i : ℕ) : Mass := ML10.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 0) i k = pk1_2_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_2_0_0_seedLimit_eq : pk1_2_2_0_0.seedLimit = 1681058851 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0.history pk1_2_2_0_0_seedTab pk1_2_2_0_0_seedRun]; decide +kernel
private def pk1_2_2_0_0_pointTab (i : ℕ) : Mass := ML11.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 2) i k = pk1_2_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_2_2_0_0.cutWeight 2) pk1_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_2_0_0_pointLimit_eq : pk1_2_2_0_0.pointLimit = 1073002037103 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_0_0.cutWeight 2) (fun _ => pk1_2_2_0_0.initialMass) pk1_2_2_0_0_pointTab pk1_2_2_0_0_pointRun]; decide +kernel
theorem pk1_2_2_0_0_valid : pk1_2_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_2_2_0_0 W3 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_2_0_0
section Prof_pk1_2_2_2_0
def pk1_2_2_2_0 : Profile := ⟨HS145, ML335, [], [], ![0, 0, 0, 0], 0, 0, 320, 8360⟩
private def pk1_2_2_2_0_seedTab (i : ℕ) : Mass := ML336.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 0) i k = pk1_2_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_2_2_0_seedLimit_eq : pk1_2_2_2_0.seedLimit = 1530504021 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0.history pk1_2_2_2_0_seedTab pk1_2_2_2_0_seedRun]; decide +kernel
private def pk1_2_2_2_0_pointTab (i : ℕ) : Mass := ML337.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 2) i k = pk1_2_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_2_2_2_0.cutWeight 2) pk1_2_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_2_2_0_pointLimit_eq : pk1_2_2_2_0.pointLimit = 1073002037103 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_2_0.cutWeight 2) (fun _ => pk1_2_2_2_0.initialMass) pk1_2_2_2_0_pointTab pk1_2_2_2_0_pointRun]; decide +kernel
theorem pk1_2_2_2_0_valid : pk1_2_2_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_2_2_2_0 W57 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_2_2_0
section Prof_pk1_30_10_0_0
def pk1_30_10_0_0 : Profile := ⟨HS239, ML478, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk1_30_10_0_0_seedTab (i : ℕ) : Mass := ML84.getD i (fun _ => 0)
private theorem pk1_30_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_0_0.cutWeight 0) i k = pk1_30_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_0_0.cutWeight 0) pk1_30_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_0_0_seedLimit_eq : pk1_30_10_0_0.seedLimit = 1466813734 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_0_0.cutWeight 0) pk1_30_10_0_0.history pk1_30_10_0_0_seedTab pk1_30_10_0_0_seedRun]; decide +kernel
private def pk1_30_10_0_0_pointTab (i : ℕ) : Mass := ML85.getD i (fun _ => 0)
private theorem pk1_30_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_0_0.cutWeight 2) i k = pk1_30_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_0_0.cutWeight 2) pk1_30_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_0_0_pointLimit_eq : pk1_30_10_0_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_0_0.cutWeight 2) (fun _ => pk1_30_10_0_0.initialMass) pk1_30_10_0_0_pointTab pk1_30_10_0_0_pointRun]; decide +kernel
theorem pk1_30_10_0_0_valid : pk1_30_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_0_0 W19 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_0_0
section Prof_pk1_30_10_10_0
def pk1_30_10_10_0 : Profile := ⟨HS332, ML593, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk1_30_10_10_0_seedTab (i : ℕ) : Mass := ML594.getD i (fun _ => 0)
private theorem pk1_30_10_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_10_0.cutWeight 0) i k = pk1_30_10_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_10_0.cutWeight 0) pk1_30_10_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_10_0_seedLimit_eq : pk1_30_10_10_0.seedLimit = 1302566721 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_10_0.cutWeight 0) pk1_30_10_10_0.history pk1_30_10_10_0_seedTab pk1_30_10_10_0_seedRun]; decide +kernel
private def pk1_30_10_10_0_pointTab (i : ℕ) : Mass := ML595.getD i (fun _ => 0)
private theorem pk1_30_10_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_10_0.cutWeight 2) i k = pk1_30_10_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_10_0.cutWeight 2) pk1_30_10_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_10_0_pointLimit_eq : pk1_30_10_10_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_10_0.cutWeight 2) (fun _ => pk1_30_10_10_0.initialMass) pk1_30_10_10_0_pointTab pk1_30_10_10_0_pointRun]; decide +kernel
theorem pk1_30_10_10_0_valid : pk1_30_10_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_10_0 W20 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_10_0
section Prof_pk1_30_10_2_0
def pk1_30_10_2_0 : Profile := ⟨HS52, ML140, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk1_30_10_2_0_seedTab (i : ℕ) : Mass := ML141.getD i (fun _ => 0)
private theorem pk1_30_10_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_2_0.cutWeight 0) i k = pk1_30_10_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_2_0.cutWeight 0) pk1_30_10_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_2_0_seedLimit_eq : pk1_30_10_2_0.seedLimit = 1325731724 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_2_0.cutWeight 0) pk1_30_10_2_0.history pk1_30_10_2_0_seedTab pk1_30_10_2_0_seedRun]; decide +kernel
private def pk1_30_10_2_0_pointTab (i : ℕ) : Mass := ML142.getD i (fun _ => 0)
private theorem pk1_30_10_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_2_0.cutWeight 2) i k = pk1_30_10_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_2_0.cutWeight 2) pk1_30_10_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_2_0_pointLimit_eq : pk1_30_10_2_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_2_0.cutWeight 2) (fun _ => pk1_30_10_2_0.initialMass) pk1_30_10_2_0_pointTab pk1_30_10_2_0_pointRun]; decide +kernel
theorem pk1_30_10_2_0_valid : pk1_30_10_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_2_0 W25 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_2_0
section Prof_pk1_30_10_8_0
def pk1_30_10_8_0 : Profile := ⟨HS146, ML338, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk1_30_10_8_0_seedTab (i : ℕ) : Mass := ML297.getD i (fun _ => 0)
private theorem pk1_30_10_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_8_0.cutWeight 0) i k = pk1_30_10_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_8_0.cutWeight 0) pk1_30_10_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_8_0_seedLimit_eq : pk1_30_10_8_0.seedLimit = 1443648731 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_8_0.cutWeight 0) pk1_30_10_8_0.history pk1_30_10_8_0_seedTab pk1_30_10_8_0_seedRun]; decide +kernel
private def pk1_30_10_8_0_pointTab (i : ℕ) : Mass := ML298.getD i (fun _ => 0)
private theorem pk1_30_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_8_0.cutWeight 2) i k = pk1_30_10_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_8_0.cutWeight 2) pk1_30_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_8_0_pointLimit_eq : pk1_30_10_8_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_8_0.cutWeight 2) (fun _ => pk1_30_10_8_0.initialMass) pk1_30_10_8_0_pointTab pk1_30_10_8_0_pointRun]; decide +kernel
theorem pk1_30_10_8_0_valid : pk1_30_10_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_8_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_8_0
section Prof_pk1_30_12_12_0
def pk1_30_12_12_0 : Profile := ⟨HS240, ML479, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk1_30_12_12_0_seedTab (i : ℕ) : Mass := ML294.getD i (fun _ => 0)
private theorem pk1_30_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_12_12_0.cutWeight 0) i k = pk1_30_12_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_12_12_0.cutWeight 0) pk1_30_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_12_12_0_seedLimit_eq : pk1_30_12_12_0.seedLimit = 1561469005 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_12_12_0.cutWeight 0) pk1_30_12_12_0.history pk1_30_12_12_0_seedTab pk1_30_12_12_0_seedRun]; decide +kernel
private def pk1_30_12_12_0_pointTab (i : ℕ) : Mass := ML295.getD i (fun _ => 0)
private theorem pk1_30_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_12_12_0.cutWeight 2) i k = pk1_30_12_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_12_12_0.cutWeight 2) pk1_30_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_12_12_0_pointLimit_eq : pk1_30_12_12_0.pointLimit = 979903278187 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_12_12_0.cutWeight 2) (fun _ => pk1_30_12_12_0.initialMass) pk1_30_12_12_0_pointTab pk1_30_12_12_0_pointRun]; decide +kernel
theorem pk1_30_12_12_0_valid : pk1_30_12_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_12_12_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_12_12_0
section Prof_pk1_30_14_12_0
def pk1_30_14_12_0 : Profile := ⟨HS333, ML596, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk1_30_14_12_0_seedTab (i : ℕ) : Mass := ML340.getD i (fun _ => 0)
private theorem pk1_30_14_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_12_0.cutWeight 0) i k = pk1_30_14_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_12_0.cutWeight 0) pk1_30_14_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_12_0_seedLimit_eq : pk1_30_14_12_0.seedLimit = 1419244111 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_12_0.cutWeight 0) pk1_30_14_12_0.history pk1_30_14_12_0_seedTab pk1_30_14_12_0_seedRun]; decide +kernel
private def pk1_30_14_12_0_pointTab (i : ℕ) : Mass := ML341.getD i (fun _ => 0)
private theorem pk1_30_14_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_12_0.cutWeight 2) i k = pk1_30_14_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_12_0.cutWeight 2) pk1_30_14_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_12_0_pointLimit_eq : pk1_30_14_12_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_12_0.cutWeight 2) (fun _ => pk1_30_14_12_0.initialMass) pk1_30_14_12_0_pointTab pk1_30_14_12_0_pointRun]; decide +kernel
theorem pk1_30_14_12_0_valid : pk1_30_14_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_14_12_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_14_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_14_12_0
section Prof_pk1_30_14_4_0
def pk1_30_14_4_0 : Profile := ⟨HS53, ML143, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk1_30_14_4_0_seedTab (i : ℕ) : Mass := ML144.getD i (fun _ => 0)
private theorem pk1_30_14_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_4_0.cutWeight 0) i k = pk1_30_14_4_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_4_0.cutWeight 0) pk1_30_14_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_4_0_seedLimit_eq : pk1_30_14_4_0.seedLimit = 1446135386 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_4_0.cutWeight 0) pk1_30_14_4_0.history pk1_30_14_4_0_seedTab pk1_30_14_4_0_seedRun]; decide +kernel
private def pk1_30_14_4_0_pointTab (i : ℕ) : Mass := ML145.getD i (fun _ => 0)
private theorem pk1_30_14_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_4_0.cutWeight 2) i k = pk1_30_14_4_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_4_0.cutWeight 2) pk1_30_14_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_4_0_pointLimit_eq : pk1_30_14_4_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_4_0.cutWeight 2) (fun _ => pk1_30_14_4_0.initialMass) pk1_30_14_4_0_pointTab pk1_30_14_4_0_pointRun]; decide +kernel
theorem pk1_30_14_4_0_valid : pk1_30_14_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_14_4_0 W19 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_14_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_14_4_0
section Prof_pk1_30_14_8_0
def pk1_30_14_8_0 : Profile := ⟨HS147, ML339, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk1_30_14_8_0_seedTab (i : ℕ) : Mass := ML340.getD i (fun _ => 0)
private theorem pk1_30_14_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_8_0.cutWeight 0) i k = pk1_30_14_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_8_0.cutWeight 0) pk1_30_14_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_8_0_seedLimit_eq : pk1_30_14_8_0.seedLimit = 1425432419 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_8_0.cutWeight 0) pk1_30_14_8_0.history pk1_30_14_8_0_seedTab pk1_30_14_8_0_seedRun]; decide +kernel
private def pk1_30_14_8_0_pointTab (i : ℕ) : Mass := ML341.getD i (fun _ => 0)
private theorem pk1_30_14_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_8_0.cutWeight 2) i k = pk1_30_14_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_8_0.cutWeight 2) pk1_30_14_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_8_0_pointLimit_eq : pk1_30_14_8_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_8_0.cutWeight 2) (fun _ => pk1_30_14_8_0.initialMass) pk1_30_14_8_0_pointTab pk1_30_14_8_0_pointRun]; decide +kernel
theorem pk1_30_14_8_0_valid : pk1_30_14_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_14_8_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_14_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_14_8_0
section Prof_pk1_30_18_0_0
def pk1_30_18_0_0 : Profile := ⟨HS241, ML480, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk1_30_18_0_0_seedTab (i : ℕ) : Mass := ML306.getD i (fun _ => 0)
private theorem pk1_30_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_0_0.cutWeight 0) i k = pk1_30_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_0_0.cutWeight 0) pk1_30_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_0_0_seedLimit_eq : pk1_30_18_0_0.seedLimit = 1471164812 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_0_0.cutWeight 0) pk1_30_18_0_0.history pk1_30_18_0_0_seedTab pk1_30_18_0_0_seedRun]; decide +kernel
private def pk1_30_18_0_0_pointTab (i : ℕ) : Mass := ML307.getD i (fun _ => 0)
private theorem pk1_30_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_0_0.cutWeight 2) i k = pk1_30_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_0_0.cutWeight 2) pk1_30_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_0_0_pointLimit_eq : pk1_30_18_0_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_0_0.cutWeight 2) (fun _ => pk1_30_18_0_0.initialMass) pk1_30_18_0_0_pointTab pk1_30_18_0_0_pointRun]; decide +kernel
theorem pk1_30_18_0_0_valid : pk1_30_18_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_18_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_18_0_0
section Prof_pk1_30_18_16_0
def pk1_30_18_16_0 : Profile := ⟨HS334, ML597, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk1_30_18_16_0_seedTab (i : ℕ) : Mass := ML93.getD i (fun _ => 0)
private theorem pk1_30_18_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_16_0.cutWeight 0) i k = pk1_30_18_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_16_0.cutWeight 0) pk1_30_18_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_16_0_seedLimit_eq : pk1_30_18_16_0.seedLimit = 1462401688 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_16_0.cutWeight 0) pk1_30_18_16_0.history pk1_30_18_16_0_seedTab pk1_30_18_16_0_seedRun]; decide +kernel
private def pk1_30_18_16_0_pointTab (i : ℕ) : Mass := ML94.getD i (fun _ => 0)
private theorem pk1_30_18_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_16_0.cutWeight 2) i k = pk1_30_18_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_16_0.cutWeight 2) pk1_30_18_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_16_0_pointLimit_eq : pk1_30_18_16_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_16_0.cutWeight 2) (fun _ => pk1_30_18_16_0.initialMass) pk1_30_18_16_0_pointTab pk1_30_18_16_0_pointRun]; decide +kernel
theorem pk1_30_18_16_0_valid : pk1_30_18_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_18_16_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_18_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_18_16_0
section Prof_pk1_30_18_2_0
def pk1_30_18_2_0 : Profile := ⟨HS54, ML146, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk1_30_18_2_0_seedTab (i : ℕ) : Mass := ML147.getD i (fun _ => 0)
private theorem pk1_30_18_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_2_0.cutWeight 0) i k = pk1_30_18_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_2_0.cutWeight 0) pk1_30_18_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_2_0_seedLimit_eq : pk1_30_18_2_0.seedLimit = 1330082802 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_2_0.cutWeight 0) pk1_30_18_2_0.history pk1_30_18_2_0_seedTab pk1_30_18_2_0_seedRun]; decide +kernel
private def pk1_30_18_2_0_pointTab (i : ℕ) : Mass := ML148.getD i (fun _ => 0)
private theorem pk1_30_18_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_2_0.cutWeight 2) i k = pk1_30_18_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_2_0.cutWeight 2) pk1_30_18_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_2_0_pointLimit_eq : pk1_30_18_2_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_2_0.cutWeight 2) (fun _ => pk1_30_18_2_0.initialMass) pk1_30_18_2_0_pointTab pk1_30_18_2_0_pointRun]; decide +kernel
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
def pk1_30_22_16_0 : Profile := ⟨HS148, ML342, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk1_30_22_16_0_seedTab (i : ℕ) : Mass := ML343.getD i (fun _ => 0)
private theorem pk1_30_22_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_22_16_0.cutWeight 0) i k = pk1_30_22_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_22_16_0.cutWeight 0) pk1_30_22_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_22_16_0_seedLimit_eq : pk1_30_22_16_0.seedLimit = 1447698792 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_22_16_0.cutWeight 0) pk1_30_22_16_0.history pk1_30_22_16_0_seedTab pk1_30_22_16_0_seedRun]; decide +kernel
private def pk1_30_22_16_0_pointTab (i : ℕ) : Mass := ML344.getD i (fun _ => 0)
private theorem pk1_30_22_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_22_16_0.cutWeight 2) i k = pk1_30_22_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_22_16_0.cutWeight 2) pk1_30_22_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_22_16_0_pointLimit_eq : pk1_30_22_16_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_22_16_0.cutWeight 2) (fun _ => pk1_30_22_16_0.initialMass) pk1_30_22_16_0_pointTab pk1_30_22_16_0_pointRun]; decide +kernel
theorem pk1_30_22_16_0_valid : pk1_30_22_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_22_16_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_22_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_22_16_0
section Prof_pk1_30_24_0_0
def pk1_30_24_0_0 : Profile := ⟨HS242, ML481, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk1_30_24_0_0_seedTab (i : ℕ) : Mass := ML310.getD i (fun _ => 0)
private theorem pk1_30_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_24_0_0.cutWeight 0) i k = pk1_30_24_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_24_0_0.cutWeight 0) pk1_30_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_24_0_0_seedLimit_eq : pk1_30_24_0_0.seedLimit = 1586171404 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_24_0_0.cutWeight 0) pk1_30_24_0_0.history pk1_30_24_0_0_seedTab pk1_30_24_0_0_seedRun]; decide +kernel
private def pk1_30_24_0_0_pointTab (i : ℕ) : Mass := ML311.getD i (fun _ => 0)
private theorem pk1_30_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_24_0_0.cutWeight 2) i k = pk1_30_24_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_24_0_0.cutWeight 2) pk1_30_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_24_0_0_pointLimit_eq : pk1_30_24_0_0.pointLimit = 979903278187 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_24_0_0.cutWeight 2) (fun _ => pk1_30_24_0_0.initialMass) pk1_30_24_0_0_pointTab pk1_30_24_0_0_pointRun]; decide +kernel
theorem pk1_30_24_0_0_valid : pk1_30_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_24_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_24_0_0
section Prof_pk1_30_26_0_0
def pk1_30_26_0_0 : Profile := ⟨HS335, ML598, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk1_30_26_0_0_seedTab (i : ℕ) : Mass := ML599.getD i (fun _ => 0)
private theorem pk1_30_26_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_0_0.cutWeight 0) i k = pk1_30_26_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_0_0.cutWeight 0) pk1_30_26_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_0_0_seedLimit_eq : pk1_30_26_0_0.seedLimit = 1458024858 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_0_0.cutWeight 0) pk1_30_26_0_0.history pk1_30_26_0_0_seedTab pk1_30_26_0_0_seedRun]; decide +kernel
private def pk1_30_26_0_0_pointTab (i : ℕ) : Mass := ML600.getD i (fun _ => 0)
private theorem pk1_30_26_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_0_0.cutWeight 2) i k = pk1_30_26_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_0_0.cutWeight 2) pk1_30_26_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_0_0_pointLimit_eq : pk1_30_26_0_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_0_0.cutWeight 2) (fun _ => pk1_30_26_0_0.initialMass) pk1_30_26_0_0_pointTab pk1_30_26_0_0_pointRun]; decide +kernel
theorem pk1_30_26_0_0_valid : pk1_30_26_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_0_0
section Prof_pk1_30_26_10_0
def pk1_30_26_10_0 : Profile := ⟨HS55, ML149, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk1_30_26_10_0_seedTab (i : ℕ) : Mass := ML150.getD i (fun _ => 0)
private theorem pk1_30_26_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_10_0.cutWeight 0) i k = pk1_30_26_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_10_0.cutWeight 0) pk1_30_26_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_10_0_seedLimit_eq : pk1_30_26_10_0.seedLimit = 1300377997 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_10_0.cutWeight 0) pk1_30_26_10_0.history pk1_30_26_10_0_seedTab pk1_30_26_10_0_seedRun]; decide +kernel
private def pk1_30_26_10_0_pointTab (i : ℕ) : Mass := ML151.getD i (fun _ => 0)
private theorem pk1_30_26_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_10_0.cutWeight 2) i k = pk1_30_26_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_10_0.cutWeight 2) pk1_30_26_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_10_0_pointLimit_eq : pk1_30_26_10_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_10_0.cutWeight 2) (fun _ => pk1_30_26_10_0.initialMass) pk1_30_26_10_0_pointTab pk1_30_26_10_0_pointRun]; decide +kernel
theorem pk1_30_26_10_0_valid : pk1_30_26_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_10_0 W20 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_10_0
section Prof_pk1_30_26_16_0
def pk1_30_26_16_0 : Profile := ⟨HS149, ML345, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk1_30_26_16_0_seedTab (i : ℕ) : Mass := ML346.getD i (fun _ => 0)
private theorem pk1_30_26_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_16_0.cutWeight 0) i k = pk1_30_26_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_16_0.cutWeight 0) pk1_30_26_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_16_0_seedLimit_eq : pk1_30_26_16_0.seedLimit = 1449179554 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_16_0.cutWeight 0) pk1_30_26_16_0.history pk1_30_26_16_0_seedTab pk1_30_26_16_0_seedRun]; decide +kernel
private def pk1_30_26_16_0_pointTab (i : ℕ) : Mass := ML347.getD i (fun _ => 0)
private theorem pk1_30_26_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_16_0.cutWeight 2) i k = pk1_30_26_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_16_0.cutWeight 2) pk1_30_26_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_16_0_pointLimit_eq : pk1_30_26_16_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_16_0.cutWeight 2) (fun _ => pk1_30_26_16_0.initialMass) pk1_30_26_16_0_pointTab pk1_30_26_16_0_pointRun]; decide +kernel
theorem pk1_30_26_16_0_valid : pk1_30_26_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_16_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_16_0
section Prof_pk1_30_26_24_0
def pk1_30_26_24_0 : Profile := ⟨HS243, ML482, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk1_30_26_24_0_seedTab (i : ℕ) : Mass := ML100.getD i (fun _ => 0)
private theorem pk1_30_26_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_24_0.cutWeight 0) i k = pk1_30_26_24_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_24_0.cutWeight 0) pk1_30_26_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_24_0_seedLimit_eq : pk1_30_26_24_0.seedLimit = 1436659486 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_24_0.cutWeight 0) pk1_30_26_24_0.history pk1_30_26_24_0_seedTab pk1_30_26_24_0_seedRun]; decide +kernel
private def pk1_30_26_24_0_pointTab (i : ℕ) : Mass := ML101.getD i (fun _ => 0)
private theorem pk1_30_26_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_24_0.cutWeight 2) i k = pk1_30_26_24_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_24_0.cutWeight 2) pk1_30_26_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_24_0_pointLimit_eq : pk1_30_26_24_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_24_0.cutWeight 2) (fun _ => pk1_30_26_24_0.initialMass) pk1_30_26_24_0_pointTab pk1_30_26_24_0_pointRun]; decide +kernel
theorem pk1_30_26_24_0_valid : pk1_30_26_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_24_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_24_0
section Prof_pk1_30_26_26_0
def pk1_30_26_26_0 : Profile := ⟨HS336, ML601, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk1_30_26_26_0_seedTab (i : ℕ) : Mass := ML602.getD i (fun _ => 0)
private theorem pk1_30_26_26_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_26_0.cutWeight 0) i k = pk1_30_26_26_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_26_0.cutWeight 0) pk1_30_26_26_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_26_0_seedLimit_eq : pk1_30_26_26_0.seedLimit = 1295577476 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_26_0.cutWeight 0) pk1_30_26_26_0.history pk1_30_26_26_0_seedTab pk1_30_26_26_0_seedRun]; decide +kernel
private def pk1_30_26_26_0_pointTab (i : ℕ) : Mass := ML603.getD i (fun _ => 0)
private theorem pk1_30_26_26_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_26_0.cutWeight 2) i k = pk1_30_26_26_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_26_0.cutWeight 2) pk1_30_26_26_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_26_0_pointLimit_eq : pk1_30_26_26_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_26_0.cutWeight 2) (fun _ => pk1_30_26_26_0.initialMass) pk1_30_26_26_0_pointTab pk1_30_26_26_0_pointRun]; decide +kernel
theorem pk1_30_26_26_0_valid : pk1_30_26_26_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_26_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_26_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_26_0
section Prof_pk1_30_26_2_0
def pk1_30_26_2_0 : Profile := ⟨HS56, ML152, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk1_30_26_2_0_seedTab (i : ℕ) : Mass := ML153.getD i (fun _ => 0)
private theorem pk1_30_26_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_2_0.cutWeight 0) i k = pk1_30_26_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_2_0.cutWeight 0) pk1_30_26_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_2_0_seedLimit_eq : pk1_30_26_2_0.seedLimit = 1316942848 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_2_0.cutWeight 0) pk1_30_26_2_0.history pk1_30_26_2_0_seedTab pk1_30_26_2_0_seedRun]; decide +kernel
private def pk1_30_26_2_0_pointTab (i : ℕ) : Mass := ML154.getD i (fun _ => 0)
private theorem pk1_30_26_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_2_0.cutWeight 2) i k = pk1_30_26_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_2_0.cutWeight 2) pk1_30_26_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_2_0_pointLimit_eq : pk1_30_26_2_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_2_0.cutWeight 2) (fun _ => pk1_30_26_2_0.initialMass) pk1_30_26_2_0_pointTab pk1_30_26_2_0_pointRun]; decide +kernel
theorem pk1_30_26_2_0_valid : pk1_30_26_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_2_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_2_0
section Prof_pk1_30_26_8_0
def pk1_30_26_8_0 : Profile := ⟨HS150, ML348, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk1_30_26_8_0_seedTab (i : ℕ) : Mass := ML349.getD i (fun _ => 0)
private theorem pk1_30_26_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_8_0.cutWeight 0) i k = pk1_30_26_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_8_0.cutWeight 0) pk1_30_26_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_8_0_seedLimit_eq : pk1_30_26_8_0.seedLimit = 1441460007 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_8_0.cutWeight 0) pk1_30_26_8_0.history pk1_30_26_8_0_seedTab pk1_30_26_8_0_seedRun]; decide +kernel
private def pk1_30_26_8_0_pointTab (i : ℕ) : Mass := ML350.getD i (fun _ => 0)
private theorem pk1_30_26_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_8_0.cutWeight 2) i k = pk1_30_26_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_8_0.cutWeight 2) pk1_30_26_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_8_0_pointLimit_eq : pk1_30_26_8_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_8_0.cutWeight 2) (fun _ => pk1_30_26_8_0.initialMass) pk1_30_26_8_0_pointTab pk1_30_26_8_0_pointRun]; decide +kernel
theorem pk1_30_26_8_0_valid : pk1_30_26_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_8_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_8_0
section Prof_pk1_30_2_0_0
def pk1_30_2_0_0 : Profile := ⟨HS244, ML483, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk1_30_2_0_0_seedTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem pk1_30_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_0_0.cutWeight 0) i k = pk1_30_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_2_0_0.cutWeight 0) pk1_30_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_2_0_0_seedLimit_eq : pk1_30_2_0_0.seedLimit = 1480296788 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_0_0.cutWeight 0) pk1_30_2_0_0.history pk1_30_2_0_0_seedTab pk1_30_2_0_0_seedRun]; decide +kernel
private def pk1_30_2_0_0_pointTab (i : ℕ) : Mass := ML110.getD i (fun _ => 0)
private theorem pk1_30_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_0_0.cutWeight 2) i k = pk1_30_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_2_0_0.cutWeight 2) pk1_30_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_2_0_0_pointLimit_eq : pk1_30_2_0_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_0_0.cutWeight 2) (fun _ => pk1_30_2_0_0.initialMass) pk1_30_2_0_0_pointTab pk1_30_2_0_0_pointRun]; decide +kernel
theorem pk1_30_2_0_0_valid : pk1_30_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_2_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_2_0_0
section Prof_pk1_30_2_2_0
def pk1_30_2_2_0 : Profile := ⟨HS337, ML604, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk1_30_2_2_0_seedTab (i : ℕ) : Mass := ML315.getD i (fun _ => 0)
private theorem pk1_30_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_2_0.cutWeight 0) i k = pk1_30_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_2_2_0.cutWeight 0) pk1_30_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_2_2_0_seedLimit_eq : pk1_30_2_2_0.seedLimit = 1339214778 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_2_0.cutWeight 0) pk1_30_2_2_0.history pk1_30_2_2_0_seedTab pk1_30_2_2_0_seedRun]; decide +kernel
private def pk1_30_2_2_0_pointTab (i : ℕ) : Mass := ML316.getD i (fun _ => 0)
private theorem pk1_30_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_2_0.cutWeight 2) i k = pk1_30_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_2_2_0.cutWeight 2) pk1_30_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_2_2_0_pointLimit_eq : pk1_30_2_2_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_2_0.cutWeight 2) (fun _ => pk1_30_2_2_0.initialMass) pk1_30_2_2_0_pointTab pk1_30_2_2_0_pointRun]; decide +kernel
theorem pk1_30_2_2_0_valid : pk1_30_2_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_2_2_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_2_2_0
section Prof_pk1_30_30_0_0
def pk1_30_30_0_0 : Profile := ⟨HS57, ML155, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk1_30_30_0_0_seedTab (i : ℕ) : Mass := ML156.getD i (fun _ => 0)
private theorem pk1_30_30_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_0_0.cutWeight 0) i k = pk1_30_30_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_0_0.cutWeight 0) pk1_30_30_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_0_0_seedLimit_eq : pk1_30_30_0_0.seedLimit = 1443198218 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_0_0.cutWeight 0) pk1_30_30_0_0.history pk1_30_30_0_0_seedTab pk1_30_30_0_0_seedRun]; decide +kernel
private def pk1_30_30_0_0_pointTab (i : ℕ) : Mass := ML157.getD i (fun _ => 0)
private theorem pk1_30_30_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_0_0.cutWeight 2) i k = pk1_30_30_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_0_0.cutWeight 2) pk1_30_30_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_0_0_pointLimit_eq : pk1_30_30_0_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_0_0.cutWeight 2) (fun _ => pk1_30_30_0_0.initialMass) pk1_30_30_0_0_pointTab pk1_30_30_0_0_pointRun]; decide +kernel
theorem pk1_30_30_0_0_valid : pk1_30_30_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_0_0
section Prof_pk1_30_30_10_0
def pk1_30_30_10_0 : Profile := ⟨HS151, ML351, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk1_30_30_10_0_seedTab (i : ℕ) : Mass := ML352.getD i (fun _ => 0)
private theorem pk1_30_30_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_10_0.cutWeight 0) i k = pk1_30_30_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_10_0.cutWeight 0) pk1_30_30_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_10_0_seedLimit_eq : pk1_30_30_10_0.seedLimit = 1279648501 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_10_0.cutWeight 0) pk1_30_30_10_0.history pk1_30_30_10_0_seedTab pk1_30_30_10_0_seedRun]; decide +kernel
private def pk1_30_30_10_0_pointTab (i : ℕ) : Mass := ML353.getD i (fun _ => 0)
private theorem pk1_30_30_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_10_0.cutWeight 2) i k = pk1_30_30_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_10_0.cutWeight 2) pk1_30_30_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_10_0_pointLimit_eq : pk1_30_30_10_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_10_0.cutWeight 2) (fun _ => pk1_30_30_10_0.initialMass) pk1_30_30_10_0_pointTab pk1_30_30_10_0_pointRun]; decide +kernel
theorem pk1_30_30_10_0_valid : pk1_30_30_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_10_0 W20 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_10_0
section Prof_pk1_30_30_12_0
def pk1_30_30_12_0 : Profile := ⟨HS245, ML484, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk1_30_30_12_0_seedTab (i : ℕ) : Mass := ML485.getD i (fun _ => 0)
private theorem pk1_30_30_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_12_0.cutWeight 0) i k = pk1_30_30_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_12_0.cutWeight 0) pk1_30_30_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_12_0_seedLimit_eq : pk1_30_30_12_0.seedLimit = 1417055387 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_12_0.cutWeight 0) pk1_30_30_12_0.history pk1_30_30_12_0_seedTab pk1_30_30_12_0_seedRun]; decide +kernel
private def pk1_30_30_12_0_pointTab (i : ℕ) : Mass := ML486.getD i (fun _ => 0)
private theorem pk1_30_30_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_12_0.cutWeight 2) i k = pk1_30_30_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_12_0.cutWeight 2) pk1_30_30_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_12_0_pointLimit_eq : pk1_30_30_12_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_12_0.cutWeight 2) (fun _ => pk1_30_30_12_0.initialMass) pk1_30_30_12_0_pointTab pk1_30_30_12_0_pointRun]; decide +kernel
theorem pk1_30_30_12_0_valid : pk1_30_30_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_12_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_12_0
section Prof_pk1_30_30_14_0
def pk1_30_30_14_0 : Profile := ⟨HS338, ML605, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk1_30_30_14_0_seedTab (i : ℕ) : Mass := ML103.getD i (fun _ => 0)
private theorem pk1_30_30_14_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_14_0.cutWeight 0) i k = pk1_30_30_14_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_14_0.cutWeight 0) pk1_30_30_14_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_14_0_seedLimit_eq : pk1_30_30_14_0.seedLimit = 1260787201 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_14_0.cutWeight 0) pk1_30_30_14_0.history pk1_30_30_14_0_seedTab pk1_30_30_14_0_seedRun]; decide +kernel
private def pk1_30_30_14_0_pointTab (i : ℕ) : Mass := ML104.getD i (fun _ => 0)
private theorem pk1_30_30_14_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_14_0.cutWeight 2) i k = pk1_30_30_14_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_14_0.cutWeight 2) pk1_30_30_14_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_14_0_pointLimit_eq : pk1_30_30_14_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_14_0.cutWeight 2) (fun _ => pk1_30_30_14_0.initialMass) pk1_30_30_14_0_pointTab pk1_30_30_14_0_pointRun]; decide +kernel
theorem pk1_30_30_14_0_valid : pk1_30_30_14_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_14_0 W20 (by decide +kernel)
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

private def quote90 (z x y q t f n : Nat) (v w : List (Nat × Nat)) : Ticket :=
  ⟨z,x,y,q,t,f,n,v.map Prod.fst,v.map Prod.snd,w.map Prod.fst,w.map Prod.snd⟩
private def vx0:Vec:=![0,0,0,0]
private def vx1:Vec:=![5000000000000,1490000000000,0,0]
private def vx2:Vec:=![482621246039,37037720009,1425446510,272923400]
private def vx3:Vec:=![77414909839,24675086942,0,332436242]
private def vx4:Vec:=![1264476174328,93416142330,15554624103,470108333]
private def vx5:Vec:=![73816440972,45286882020,0,435066951]
private def vx6:Vec:=![192097386656,75068293107,0,653851517]
private def vx7:Vec:=![1264476174327,93416193259,15554623777,470108582]
private def vx8:Vec:=![1264476174327,93416203390,15554623776,470108219]
private def vx9:Vec:=![1264476174328,93416142330,15554623772,470107566]
private def vx10:Vec:=![1643633473848,102375705684,16641322049,438597586]
private def vx11:Vec:=![1264476174328,93416142330,15554623778,470107566]
private def vx12:Vec:=![1264476174329,93416193260,15554623811,470108583]
private def vx13:Vec:=![1264476174329,93416193259,15554623729,470108583]
private def vx14:Vec:=![1264476174328,93416174496,15554623740,470108219]
private def vx15:Vec:=![1264476174328,93416203391,15554623811,470108220]
private def vx16:Vec:=![0,0,0,935081087]
private def vx17:Vec:=![1264476174328,93416212851,15554623978,470108540]
private def vx18:Vec:=![1643633473847,102375762383,16641322049,438597377]
private def vx19:Vec:=![1264476174328,93416142330,15554624104,470108334]
private def vx20:Vec:=![1264476174328,93416174496,15554623792,470108220]
private def vx21:Vec:=![26707074473190,149908584762,0,0]
private def vx22:Vec:=![1264476174328,93416142330,15554623772,470108334]
private def vx23:Vec:=![1264476174328,93416190273,15554623978,470108220]
private def vx24:Vec:=![1264476174328,93416144209,15554623727,470107658]
private def vx25:Vec:=![1264476174328,93416190272,15554623979,470108220]
private def vx26:Vec:=![26838815956500,150437009527,0,0]
private def vx27:Vec:=![26577749408260,0,0,0]
private def vx28:Vec:=![26707074473190,0,0,0]
private def vx29:Vec:=![26707074473190,162271217829,0,0]
private def vx30:Vec:=![1264476174328,93416145112,15554624105,470108333]
private def vx31:Vec:=![1264476174328,93416248067,15554623715,470107765]
private def vx32:Vec:=![1264476174328,93416142330,15554623772,470108333]
private def vx33:Vec:=![0,8451243265,0,309106369]
private def vx34:Vec:=![0,25655534385,0,314570786]
private def rt0:Nat×Nat:=(170456489,1529890)
private def rt1:Nat×Nat:=(202924386,1260898)
private def rt2:Nat×Nat:=(146945252,1798459)
private def rt3:Nat×Nat:=(129133709,2066761)
private def rt4:Nat×Nat:=(94845184,2866505)
private def rt5:Nat×Nat:=(250671290,991188)
private def rt6:Nat×Nat:=(115173309,2334881)
private def rt7:Nat×Nat:=(86836416,3143950)
private def rt8:Nat×Nat:=(103936890,2602873)
private def rt9:Nat×Nat:=(60048548,4612414)
private def rt10:Nat×Nat:=(64733115,4267701)
private def rt11:Nat×Nat:=(59772534,4634242)
private def rt12:Nat×Nat:=(58375516,4744722)
private def rt13:Nat×Nat:=(94698056,2870771)
private def rt14:Nat×Nat:=(90234144,3025426)
private def rt15:Nat×Nat:=(139238099,1914555)
private def rt16:Nat×Nat:=(100381971,2705955)
private def rt17:Nat×Nat:=(95425452,2849679)
private def rt18:Nat×Nat:=(101471376,2674365)
private def rt19:Nat×Nat:=(80846704,3388309)
private def rt20:Nat×Nat:=(60295110,4592915)
private def rt21:Nat×Nat:=(108018162,2505533)
private def rt22:Nat×Nat:=(60296347,4592817)
private def rt23:Nat×Nat:=(59634677,4645144)
private def rt24:Nat×Nat:=(49554074,5616396)
private def rt25:Nat×Nat:=(327800896,720094)
private def rt26:Nat×Nat:=(134944458,1979231)
private def rt27:Nat×Nat:=(146981687,1798043)
private def rt28:Nat×Nat:=(149650802,1767554)
private def rt29:Nat×Nat:=(119884698,2244395)
private def rt30:Nat×Nat:=(86967603,3138598)
private def rt31:Nat×Nat:=(83363445,3285635)
private def rt32:Nat×Nat:=(94445479,2879521)
private def rt33:Nat×Nat:=(74276080,3700611)
private def rt34:Nat×Nat:=(103633484,2611671)
private def rt35:Nat×Nat:=(76716697,3581331)
private def rt36:Nat×Nat:=(67374081,4096521)
private def rt37:Nat×Nat:=(54968261,5049021)
private def rt38:Nat×Nat:=(47881041,5815068)
private def rt39:Nat×Nat:=(50740018,5482029)
private def rt40:Nat×Nat:=(134161136,1991031)
private def rt41:Nat×Nat:=(50094896,5552174)
private def rt42:Nat×Nat:=(57016054,4864689)
private def rt43:Nat×Nat:=(54283065,5116110)
private def rt44:Nat×Nat:=(74609696,3682394)
private def rt45:Nat×Nat:=(66416088,4156168)
private def rt46:Nat×Nat:=(124872085,2148609)
private def rt47:Nat×Nat:=(150089330,1762544)
private def rt48:Nat×Nat:=(134977128,1978739)
private def rt49:Nat×Nat:=(112394745,2401151)
private def rt50:Nat×Nat:=(135279575,1974183)
private def rt51:Nat×Nat:=(55222414,5024136)
private def rt52:Nat×Nat:=(98897041,2749013)
private def rt53:Nat×Nat:=(30794189,9119697)
private def rt54:Nat×Nat:=(78985357,3473684)
private def rt55:Nat×Nat:=(62471482,4426968)
private def rt56:Nat×Nat:=(89236132,3060003)
private def rt57:Nat×Nat:=(74781783,3673142)
private def rt58:Nat×Nat:=(143395522,1851930)
private def rt59:Nat×Nat:=(152231647,1738073)
private def rt60:Nat×Nat:=(61759603,4477099)
private def rt61:Nat×Nat:=(80130146,3419364)
private def rt62:Nat×Nat:=(149525600,1768984)
private def rt63:Nat×Nat:=(140131731,1901094)
private def rt64:Nat×Nat:=(114714940,2345813)
private def rt65:Nat×Nat:=(105386203,2568306)
private def rt66:Nat×Nat:=(127224079,2103437)
private def rt67:Nat×Nat:=(86744720,3147691)
private def rt68:Nat×Nat:=(97081084,2801670)
private def rt69:Nat×Nat:=(81563199,3359079)
private def rt70:Nat×Nat:=(193397776,1339825)
private def rt71:Nat×Nat:=(110034142,2457452)
private def rt72:Nat×Nat:=(108509746,2493809)
private def rt73:Nat×Nat:=(60005140,4615847)
private def rt74:Nat×Nat:=(182289290,1431857)
private def rt75:Nat×Nat:=(59718723,4638497)
private def rt76:Nat×Nat:=(219079157,1169644)
private def rt77:Nat×Nat:=(153298103,1725890)
private def rt78:Nat×Nat:=(112794833,2391608)
private def rt79:Nat×Nat:=(181980363,1434416)
private def rt80:Nat×Nat:=(74761624,3674098)
private def rt81:Nat×Nat:=(114855172,2342469)
private def rt82:Nat×Nat:=(144842611,1830132)
private def rt83:Nat×Nat:=(204671689,1251028)
private def rt84:Nat×Nat:=(133932753,1994471)
private def rt85:Nat×Nat:=(75243956,3651212)
private def rt86:Nat×Nat:=(83623078,3275043)
private def rt87:Nat×Nat:=(178788703,1460859)
private def rt88:Nat×Nat:=(106303115,2546438)
private def rt89:Nat×Nat:=(57263853,4842821)
private def rt90:Nat×Nat:=(49801873,5586970)
private def rt91:Nat×Nat:=(71583164,3847657)
private def rt92:Nat×Nat:=(102966235,2631019)
private def rt93:Nat×Nat:=(80404011,3406370)
private def rt94:Nat×Nat:=(103703019,2609654)
private def rt95:Nat×Nat:=(93402664,2915651)
private def rt96:Nat×Nat:=(125138845,2143485)
private def rt97:Nat×Nat:=(152106445,1739503)
private def rt98:Nat×Nat:=(139055090,1917312)
private def rt99:Nat×Nat:=(106343343,2545478)
private def rt100:Nat×Nat:=(94980934,2862568)
private def rt101:Nat×Nat:=(85542841,3196723)
private def rt102:Nat×Nat:=(150432430,1758625)
private def rt103:Nat×Nat:=(156603267,1688135)
private def rt104:Nat×Nat:=(156391767,1690551)
private def rt105:Nat×Nat:=(63974972,4321091)
private def rt106:Nat×Nat:=(96296044,2824434)
private def rt107:Nat×Nat:=(127141142,2105030)
private def rt108:Nat×Nat:=(200579982,1280321)
private def rt109:Nat×Nat:=(62990830,4390395)
private def rt110:Nat×Nat:=(91663967,2975889)
private def rt111:Nat×Nat:=(158408843,1667510)
private def rt112:Nat×Nat:=(211167768,1214333)
private def rt113:Nat×Nat:=(107143132,2526403)
private def rt114:Nat×Nat:=(146856485,1799796)
private def rt115:Nat×Nat:=(174468750,1496649)
private def rt116:Nat×Nat:=(187399417,1389520)
private def rt117:Nat×Nat:=(228744424,1115047)
private def rt118:Nat×Nat:=(68713221,4013144)
private def rt119:Nat×Nat:=(68515891,4025430)
private def rt120:Nat×Nat:=(74513794,3687631)
private def rt121:Nat×Nat:=(50900109,5464727)
private def rt122:Nat×Nat:=(104390927,2592044)
private def rt123:Nat×Nat:=(50744036,5481595)
private def rt124:Nat×Nat:=(67308809,4100585)
private def rt125:Nat×Nat:=(65919806,4187067)
private def rt126:Nat×Nat:=(69635672,3955711)
private def rt127:Nat×Nat:=(134761449,1981988)
private def rt128:Nat×Nat:=(98381585,2763960)
private def rt129:Nat×Nat:=(139231049,1914661)
private def rt130:Nat×Nat:=(149645980,1767609)
private def rt131:Nat×Nat:=(148341687,1782508)
private def rt132:Nat×Nat:=(52992654,5242456)
private def rt133:Nat×Nat:=(108906094,2484356)
private def rt134:Nat×Nat:=(144821944,1830443)
private def rt135:Nat×Nat:=(55347272,5011952)
private def rt136:Nat×Nat:=(55225548,5023829)
private def rt137:Nat×Nat:=(143212513,1854687)
private def rt138:Nat×Nat:=(126285402,2121465)
private def rt139:Nat×Nat:=(193862511,1335974)
private def rt140:Nat×Nat:=(104715028,2584314)
private def rt141:Nat×Nat:=(139573197,1909507)
private def rt142:Nat×Nat:=(95770931,2839661)
private def rt143:Nat×Nat:=(74361534,3695945)
private def rt144:Nat×Nat:=(39895157,7009159)
private def rt145:Nat×Nat:=(60070426,4610684)
private def rt146:Nat×Nat:=(111004375,2434311)
private def rt147:Nat×Nat:=(117562511,2288994)
private def rt148:Nat×Nat:=(74361509,3695946)
private def rt149:Nat×Nat:=(139573181,1909507)
private def rt150:Nat×Nat:=(139222436,1914791)
private def rt151:Nat×Nat:=(100323389,2707653)
private def rt152:Nat×Nat:=(55343022,5012327)
private def rt153:Nat×Nat:=(74361556,3695944)
private def rt154:Nat×Nat:=(48162136,5781688)
private def rt155:Nat×Nat:=(143730620,1846882)
private def rt156:Nat×Nat:=(140561238,1894624)
private def rt157:Nat×Nat:=(79502435,3449149)
private def rt158:Nat×Nat:=(129352288,2063468)
private def rt159:Nat×Nat:=(129590811,2059875)
private def rt160:Nat×Nat:=(94028434,2893970)
private def rt161:Nat×Nat:=(110262614,2452002)
private def rt162:Nat×Nat:=(102069006,2657036)
private def rt163:Nat×Nat:=(97885907,2778333)
private def rt164:Nat×Nat:=(118134394,2278011)
private def rt165:Nat×Nat:=(127316885,2101654)
private def rt166:Nat×Nat:=(85401513,3202489)
private def rt167:Nat×Nat:=(93442085,2914285)
private def rt168:Nat×Nat:=(89704788,3043766)
private def rt169:Nat×Nat:=(95334129,2852327)
private def rt170:Nat×Nat:=(86819934,3144622)
private def rt171:Nat×Nat:=(119118147,2259117)
private def rt172:Nat×Nat:=(86746608,3147614)
private def rt173:Nat×Nat:=(143388472,1852036)
private def rt174:Nat×Nat:=(152226825,1738128)
private def rt175:Nat×Nat:=(143807336,1845727)
private def rt176:Nat×Nat:=(139649913,1908352)
private def rt177:Nat×Nat:=(79933575,3428692)
private def rt178:Nat×Nat:=(88932141,3070535)
private def rt179:Nat×Nat:=(84809497,3226641)
private def rt180:Nat×Nat:=(81654452,3355356)
private def rt181:Nat×Nat:=(118341867,2274026)
private def rt182:Nat×Nat:=(81565490,3358985)
private def rt183:Nat×Nat:=(81950046,3343297)
private def rt184:Nat×Nat:=(116250538,2314192)
private def rt185:Nat×Nat:=(94964308,2863050)
private def rt186:Nat×Nat:=(140798517,1891050)
private def rt187:Nat×Nat:=(150718339,1755359)
private def rt188:Nat×Nat:=(66783277,4133306)
private def rt189:Nat×Nat:=(63251437,4372043)
private def rt190:Nat×Nat:=(71122446,3872814)
private def rt191:Nat×Nat:=(60096393,4608630)
private def rt192:Nat×Nat:=(96783808,2810290)
private def rt193:Nat×Nat:=(60007431,4615666)
private def rt194:Nat×Nat:=(98001004,2774995)
private def rt195:Nat×Nat:=(111461679,2423404)
private def rt196:Nat×Nat:=(82869288,3305795)
private def rt197:Nat×Nat:=(76635789,3585170)
private def rt198:Nat×Nat:=(65742138,4198129)
private def rt199:Nat×Nat:=(62678791,4412369)
private def rt200:Nat×Nat:=(68983857,3996294)
private def rt201:Nat×Nat:=(59793937,4632549)
private def rt202:Nat×Nat:=(92092149,2961054)
private def rt203:Nat×Nat:=(59720611,4638348)
private def rt204:Nat×Nat:=(57976022,4779975)
private def rt205:Nat×Nat:=(178072319,1466794)
private def rt206:Nat×Nat:=(124694479,2152020)
private def rt207:Nat×Nat:=(139231297,1914657)
private def rt208:Nat×Nat:=(102766700,2636805)
private def rt209:Nat×Nat:=(108361341,2497348)
private def rt210:Nat×Nat:=(134450059,1986679)
private def rt211:Nat×Nat:=(133945738,1994276)
private def rt212:Nat×Nat:=(100146396,2712786)
private def rt213:Nat×Nat:=(90883339,3002934)
private def rt214:Nat×Nat:=(119549719,2250829)
private def rt215:Nat×Nat:=(100313403,2707943)
private def rt216:Nat×Nat:=(64013439,4318382)
private def rt217:Nat×Nat:=(120160268,2239103)
private def rt218:Nat×Nat:=(74029579,3714071)
private def rt219:Nat×Nat:=(106638515,2538438)
private def rt220:Nat×Nat:=(106311534,2546237)
private def rt221:Nat×Nat:=(103965382,2602193)
private def rt222:Nat×Nat:=(93470908,2913286)
private def rt223:Nat×Nat:=(77097652,3563255)
private def rt224:Nat×Nat:=(217573822,1178147)
private def rt225:Nat×Nat:=(211283835,1213678)
private def rt226:Nat×Nat:=(217457755,1178803)
private def rt227:Nat×Nat:=(118512567,2270748)
private def rt228:Nat×Nat:=(76889724,3573121)
private def rt229:Nat×Nat:=(156672521,1687344)
private def rt230:Nat×Nat:=(142351975,1867649)
private def rt231:Nat×Nat:=(69481067,3965337)
private def rt232:Nat×Nat:=(103305276,2621188)
private def rt233:Nat×Nat:=(134937408,1979338)
private def rt234:Nat×Nat:=(146976865,1798098)
private def rt235:Nat×Nat:=(135356291,1973028)
private def rt236:Nat×Nat:=(148677087,1778677)
private def rt237:Nat×Nat:=(148350106,1782412)
private def rt238:Nat×Nat:=(130180855,2050987)
private def rt239:Nat×Nat:=(140385060,1897278)
private def rt240:Nat×Nat:=(103555174,2613941)
private def rt241:Nat×Nat:=(41521453,6729371)
private def rt242:Nat×Nat:=(84233641,3250134)
private def rt243:Nat×Nat:=(102588778,2641964)
private def rt244:Nat×Nat:=(150767512,1754798)
private def rt245:Nat×Nat:=(140243814,1899405)
private def rt246:Nat×Nat:=(190114573,1367025)
private def rt247:Nat×Nat:=(181228912,1440642)
private def rt248:Nat×Nat:=(102412691,2647070)
private def rt249:Nat×Nat:=(118199572,2276759)
private def rt250:Nat×Nat:=(156857766,1685228)
private def rt251:Nat×Nat:=(150424412,1758717)
private def rt252:Nat×Nat:=(140026160,1902684)
private def rt253:Nat×Nat:=(29668532,9470750)
private def rt254:Nat×Nat:=(76011845,3614776)
private def rt255:Nat×Nat:=(60187886,4601395)
private def rt256:Nat×Nat:=(74668372,3679190)
private def rt257:Nat×Nat:=(78870822,3479119)
private def rt258:Nat×Nat:=(116674201,2306055)
private def rt259:Nat×Nat:=(115564678,2327364)
private def rt260:Nat×Nat:=(115993885,2319121)
private def rt261:Nat×Nat:=(149640087,1767676)
private def rt262:Nat×Nat:=(80006294,3425241)
private def rt263:Nat×Nat:=(106973387,2530452)
private def rt264:Nat×Nat:=(97223329,2797546)
private def rt265:Nat×Nat:=(61365612,4508257)
private def rt266:Nat×Nat:=(137700959,1937709)
private def rt267:Nat×Nat:=(91124797,2994569)
private def rt268:Nat×Nat:=(145352139,1822457)
private def rt269:Nat×Nat:=(101845547,2663515)
private def rt270:Nat×Nat:=(143379859,1852166)
private def rt271:Nat×Nat:=(152220932,1738195)
private def rt272:Nat×Nat:=(105131714,2574376)
private def rt273:Nat×Nat:=(115697856,2324807)
private def rt274:Nat×Nat:=(238153788,1061896)
private def rt275:Nat×Nat:=(237237475,1067072)
private def rt276:Nat×Nat:=(108860177,2485451)
private def rt277:Nat×Nat:=(115273658,2332954)
private def rt278:Nat×Nat:=(194962527,1326861)
private def rt279:Nat×Nat:=(204787756,1250373)
private def rt280:Nat×Nat:=(249845249,995854)
private def rt281:Nat×Nat:=(140348420,1897830)
private def rt282:Nat×Nat:=(150410412,1758877)
private def rt283:Nat×Nat:=(139240902,1914513)
private def rt284:Nat×Nat:=(149652721,1767532)
private def rt285:Nat×Nat:=(149646149,1767607)
private def rt286:Nat×Nat:=(179623704,1453941)
private def rt287:Nat×Nat:=(144184136,1840051)
private def rt288:Nat×Nat:=(152771166,1731910)
private def rt289:Nat×Nat:=(156478065,1689566)
private def rt290:Nat×Nat:=(40392085,6919895)
private def rt291:Nat×Nat:=(81942517,3343604)
private def rt292:Nat×Nat:=(30750830,9132841)
private def rt293:Nat×Nat:=(62383521,4433162)
private def rt294:Nat×Nat:=(142708685,1862276)
private def rt295:Nat×Nat:=(152025150,1740431)
private def rt296:Nat×Nat:=(124250567,2160545)
private def rt297:Nat×Nat:=(141364687,1882521)
private def rt298:Nat×Nat:=(189361455,1373265)
private def rt299:Nat×Nat:=(120050190,2241217)
private def rt300:Nat×Nat:=(134761623,1981986)
private def rt301:Nat×Nat:=(64379532,4292601)
private def rt302:Nat×Nat:=(63438182,4358892)
private def rt303:Nat×Nat:=(93911284,2898029)
private def rt304:Nat×Nat:=(210384130,1218760)
private def rt305:Nat×Nat:=(170096628,1534000)
private def rt306:Nat×Nat:=(90107131,3029827)
private def rt307:Nat×Nat:=(93936958,2897140)
private def rt308:Nat×Nat:=(77546484,3541958)
private def rt309:Nat×Nat:=(104439685,2590881)
private def rt310:Nat×Nat:=(128286524,2083032)
private def rt311:Nat×Nat:=(92867766,2934182)
private def rt312:Nat×Nat:=(61812629,4473365)
private def rt313:Nat×Nat:=(61085012,4530448)
private def rt314:Nat×Nat:=(68894994,4001827)
private def rt315:Nat×Nat:=(107798564,2510771)
private def rt316:Nat×Nat:=(90086713,3030534)
private def rt317:Nat×Nat:=(77636915,3537667)
private def rt318:Nat×Nat:=(151340970,1748247)
private def rt319:Nat×Nat:=(70665038,3897791)
private def rt320:Nat×Nat:=(96313577,2823926)
private def rt321:Nat×Nat:=(78873724,3478981)
private def rt322:Nat×Nat:=(132613091,2014350)
private def rt323:Nat×Nat:=(135814759,1966122)
private def rt324:Nat×Nat:=(147577091,1791242)
private def rt325:Nat×Nat:=(111492956,2422658)
private def rt326:Nat×Nat:=(113863415,2366122)
private def rt327:Nat×Nat:=(101088023,2685481)
private def rt328:Nat×Nat:=(91693897,2974852)
private def rt329:Nat×Nat:=(167678782,1561619)
private def rt330:Nat×Nat:=(108136229,2502717)
private def rt331:Nat×Nat:=(143998592,1842846)
private def rt332:Nat×Nat:=(209429109,1224155)
private def rt333:Nat×Nat:=(103873493,2604711)
private def rt334:Nat×Nat:=(98515136,2760087)
private def rt335:Nat×Nat:=(143212668,1854685)
private def rt336:Nat×Nat:=(101635693,2669601)
private def rt337:Nat×Nat:=(92138225,2959458)
private def rt338:Nat×Nat:=(143398325,1851888)
private def rt339:Nat×Nat:=(152233566,1738051)
private def rt340:Nat×Nat:=(103825366,2606107)
private def rt341:Nat×Nat:=(98843761,2750558)
private def rt342:Nat×Nat:=(143388720,1852033)
private def rt343:Nat×Nat:=(152226994,1738126)
private def rt344:Nat×Nat:=(73323125,3752647)
private def rt345:Nat×Nat:=(139532006,1910128)
private def rt346:Nat×Nat:=(149851875,1765257)
private def rt347:Nat×Nat:=(89461404,3052198)
private def rt348:Nat×Nat:=(139230543,1914669)
private def rt349:Nat×Nat:=(88120695,3098648)
private def rt350:Nat×Nat:=(91984164,2964795)
private def rt351:Nat×Nat:=(101364953,2677451)
private def rt352:Nat×Nat:=(111600168,2420101)
private def rt353:Nat×Nat:=(99426225,2733668)
private def rt354:Nat×Nat:=(163251954,1612187)
private def rt355:Nat×Nat:=(88341336,3091004)
private def rt356:Nat×Nat:=(92260540,2955220)
private def rt357:Nat×Nat:=(94477165,2878424)
private def rt358:Nat×Nat:=(228104268,1118663)
private def rt359:Nat×Nat:=(112173535,2406426)
private def rt360:Nat×Nat:=(113975612,2363446)
private def rt361:Nat×Nat:=(102536472,2643481)
private def rt362:Nat×Nat:=(109434394,2471756)
private def rt363:Nat×Nat:=(219081531,1169630)
private def rt364:Nat×Nat:=(105565564,2564029)
private def rt365:Nat×Nat:=(123747849,2170200)
private def rt366:Nat×Nat:=(128048339,2087606)
private def rt367:Nat×Nat:=(118384046,2273216)
private def rt368:Nat×Nat:=(93909551,2898089)
private def rt369:Nat×Nat:=(106227428,2548243)
private def rt370:Nat×Nat:=(100807473,2693616)
private def rt371:Nat×Nat:=(98850663,2750358)
private def rt372:Nat×Nat:=(97547943,2788133)
private def rt373:Nat×Nat:=(101709166,2667470)
private def rt374:Nat×Nat:=(113458565,2375778)
private def rt375:Nat×Nat:=(95023370,2861338)
private def rt376:Nat×Nat:=(110046747,2457151)
private def rt377:Nat×Nat:=(122241256,2199136)
private def rt378:Nat×Nat:=(105296629,2570443)
private def rt379:Nat×Nat:=(94965791,2863007)
private def rt380:Nat×Nat:=(146256364,1808836)
private def rt381:Nat×Nat:=(156266565,1691982)
private def rt382:Nat×Nat:=(172588274,1512228)
private def rt383:Nat×Nat:=(84310159,3247012)
private def rt384:Nat×Nat:=(76677891,3583172)
private def rt385:Nat×Nat:=(139912527,1904396)
private def rt386:Nat×Nat:=(150112202,1762283)
private def rt387:Nat×Nat:=(139867745,1905070)
private def rt388:Nat×Nat:=(150081565,1762633)
private def rt389:Nat×Nat:=(230043672,1107708)
private def rt390:Nat×Nat:=(142742789,1861762)
private def rt391:Nat×Nat:=(152048482,1740165)
private def rt392:Nat×Nat:=(74668398,3679189)
private def rt393:Nat×Nat:=(105271667,2571038)
private def rt394:Nat×Nat:=(81960190,3342883)
private def rt395:Nat×Nat:=(72912119,3775090)
private def rt396:Nat×Nat:=(133698656,1997997)
private def rt397:Nat×Nat:=(141116046,1886267)
private def rt398:Nat×Nat:=(196477759,1314308)
private def rt399:Nat×Nat:=(48421864,5750845)
private def rt400:Nat×Nat:=(66763044,4134566)
private def rt401:Nat×Nat:=(57420429,4829004)
private def rt402:Nat×Nat:=(53101881,5231761)
private def rt403:Nat×Nat:=(73942356,3718834)
private def rt404:Nat×Nat:=(66724239,4136982)
private def rt405:Nat×Nat:=(86342391,3164104)
private def rt406:Nat×Nat:=(78533998,3495101)
private def rt407:Nat×Nat:=(135366052,1972881)
private def rt408:Nat×Nat:=(147270115,1794748)
private def rt409:Nat×Nat:=(78374080,3502689)
private def rt410:Nat×Nat:=(74668419,3679188)
private def rt411:Nat×Nat:=(127109543,2105636)
private def rt412:Nat×Nat:=(81895576,3345519)
private def rt413:Nat×Nat:=(76916291,3571860)
private def rt414:Nat×Nat:=(71970530,3826505)
private def rt415:Nat×Nat:=(53571243,5185805)
private def rt416:Nat×Nat:=(69805423,3945142)
private def rt417:Nat×Nat:=(61611815,4488787)
private def rt418:Nat×Nat:=(58186557,4761396)
private def rt419:Nat×Nat:=(78065016,3517354)
private def rt420:Nat×Nat:=(71831516,3834096)
private def rt421:Nat×Nat:=(86160825,3171511)
private def rt422:Nat×Nat:=(73569808,3739177)
private def rt423:Nat×Nat:=(145192908,1824856)
private def rt424:Nat×Nat:=(153461302,1724026)
private def rt425:Nat×Nat:=(118150280,2277706)
private def rt426:Nat×Nat:=(61646496,4486044)
private def rt427:Nat×Nat:=(84154678,3253355)
private def rt428:Nat×Nat:=(76544504,3589501)
private def rt429:Nat×Nat:=(180451344,1447084)
private def rt430:Nat×Nat:=(95197424,2856291)
private def rt431:Nat×Nat:=(143316866,1853115)
private def rt432:Nat×Nat:=(78613352,3491336)
private def rt433:Nat×Nat:=(83980767,3260450)
private def rt434:Nat×Nat:=(84543842,3237479)
private def rt435:Nat×Nat:=(82829930,3307400)
private def rt436:Nat×Nat:=(76520617,3590635)
private def rt437:Nat×Nat:=(78405435,3501201)
private def rt438:Nat×Nat:=(81661693,3355061)
private def rt439:Nat×Nat:=(76675528,3583284)
private def rt440:Nat×Nat:=(71770933,3837404)
private def rt441:Nat×Nat:=(52610033,5279919)
private def rt442:Nat×Nat:=(70951214,3882164)
private def rt443:Nat×Nat:=(61608599,4489041)
private def rt444:Nat×Nat:=(57979320,4779684)
private def rt445:Nat×Nat:=(160470448,1643961)
private def rt446:Nat×Nat:=(142045404,1872267)
private def rt447:Nat×Nat:=(71654635,3843754)
private def rt448:Nat×Nat:=(90530561,3015157)
private def rt449:Nat×Nat:=(112512820,2398334)
private def rt450:Nat×Nat:=(145537037,1819672)
private def rt451:Nat×Nat:=(203888051,1255455)
private def rt452:Nat×Nat:=(178560108,1462752)
private def rt453:Nat×Nat:=(139055245,1917309)
private def rt454:Nat×Nat:=(90970699,2999908)
private def rt455:Nat×Nat:=(83251538,3290200)
private def rt456:Nat×Nat:=(78961048,3474838)
private def rt457:Nat×Nat:=(95011274,2861688)
private def rt458:Nat×Nat:=(90590761,3013071)
private def rt459:Nat×Nat:=(118661527,2267887)
private def rt460:Nat×Nat:=(86387533,3162263)
private def rt461:Nat×Nat:=(97749431,2782290)
private def rt462:Nat×Nat:=(102893403,2633131)
private def rt463:Nat×Nat:=(92908454,2932773)
private def rt464:Nat×Nat:=(104426623,2591193)
private def rt465:Nat×Nat:=(97940068,2776762)
private def rt466:Nat×Nat:=(102349361,2648906)
private def rt467:Nat×Nat:=(97581149,2787170)
private def rt468:Nat×Nat:=(104327333,2593561)
private def rt469:Nat×Nat:=(98790882,2752091)
private def rt470:Nat×Nat:=(102806098,2635662)
private def rt471:Nat×Nat:=(97592289,2786847)
private def rt472:Nat×Nat:=(101757841,2666059)
private def rt473:Nat×Nat:=(169520084,1540586)
private def rt474:Nat×Nat:=(188351593,1381632)
private def rt475:Nat×Nat:=(113389767,2377419)
private def rt476:Nat×Nat:=(69858339,3941847)
private def rt477:Nat×Nat:=(72289699,3809077)
private def rt478:Nat×Nat:=(83931322,3262467)
private def rt479:Nat×Nat:=(120539389,2231821)
private def rt480:Nat×Nat:=(74263152,3701317)
private def rt481:Nat×Nat:=(73887406,3721835)
private def rt482:Nat×Nat:=(71251655,3865759)
private def rt483:Nat×Nat:=(120169784,2238920)
private def rt484:Nat×Nat:=(74035442,3713751)
private def rt485:Nat×Nat:=(76470739,3593002)
private def rt486:Nat×Nat:=(86188455,3170384)
private def rt487:Nat×Nat:=(74543354,3686017)
private def rt488:Nat×Nat:=(81044656,3380234)
private def rt489:Nat×Nat:=(80447653,3404589)
private def rt490:Nat×Nat:=(69057626,3991701)
private def rt491:Nat×Nat:=(63375137,4363332)
private def rt492:Nat×Nat:=(145102714,1826214)
private def rt493:Nat×Nat:=(85688814,3190768)
private def rt494:Nat×Nat:=(77893081,3525512)
private def rt495:Nat×Nat:=(102989610,2630341)
private def rt496:Nat×Nat:=(82943861,3302752)
private def rt497:Nat×Nat:=(58393876,4743270)
private def rt498:Nat×Nat:=(55108179,5035321)
private def rt499:Nat×Nat:=(75720766,3628587)
private def rt500:Nat×Nat:=(132694331,2013126)
private def rt501:Nat×Nat:=(67746084,4073360)
private def rt502:Nat×Nat:=(67927674,4062054)
private def rt503:Nat×Nat:=(69765951,3947599)
private def rt504:Nat×Nat:=(65855856,4191049)
private def rt505:Nat×Nat:=(62887311,4397685)
private def rt506:Nat×Nat:=(83676084,3272880)
private def rt507:Nat×Nat:=(74076899,3711487)
private def rt508:Nat×Nat:=(100932888,2689980)
private def rt509:Nat×Nat:=(77769159,3531392)
private def rt510:Nat×Nat:=(106716945,2536568)
private def rt511:Nat×Nat:=(139069940,1917088)
private def rt512:Nat×Nat:=(138684372,1922896)
private def rt513:Nat×Nat:=(77342414,3551641)
private def rt514:Nat×Nat:=(78344000,3504116)
private def rt515:Nat×Nat:=(79953171,3427762)
private def rt516:Nat×Nat:=(82329283,3327825)
private def rt517:Nat×Nat:=(71251892,3865746)
private def rt518:Nat×Nat:=(77594934,3539659)
private def rt519:Nat×Nat:=(85552402,3196333)
private def rt520:Nat×Nat:=(76470760,3593001)
private def rt521:Nat×Nat:=(95975189,2833738)
private def rt522:Nat×Nat:=(79465069,3450922)
private def rt523:Nat×Nat:=(83094047,3296625)
private def rt524:Nat×Nat:=(75278476,3649574)
private def rt525:Nat×Nat:=(71753917,3838333)
private def rt526:Nat×Nat:=(83268281,3289517)
private def rt527:Nat×Nat:=(76899696,3572648)
private def rt528:Nat×Nat:=(72321148,3807360)
private def rt529:Nat×Nat:=(85252830,3208555)
private def rt530:Nat×Nat:=(79921887,3429246)
private def rt531:Nat×Nat:=(78094002,3515978)
private def rt532:Nat×Nat:=(65680727,4201953)
private def rt533:Nat×Nat:=(65483397,4214866)
private def rt534:Nat×Nat:=(60980945,4538678)
private def rt535:Nat×Nat:=(71481300,3853219)
private def rt536:Nat×Nat:=(81216772,3373212)
private def rt537:Nat×Nat:=(73830574,3724938)
private def rt538:Nat×Nat:=(101358432,2677640)
private def rt539:Nat×Nat:=(69671681,3953469)
private def rt540:Nat×Nat:=(57904610,4786277)
private def rt541:Nat×Nat:=(55109449,5035197)
private def rt542:Nat×Nat:=(75269532,3649998)
private def rt543:Nat×Nat:=(135386099,1972579)
private def rt544:Nat×Nat:=(67212989,4106551)
private def rt545:Nat×Nat:=(69427412,3968677)
private def rt546:Nat×Nat:=(58218746,4758556)
private def rt547:Nat×Nat:=(58021416,4775970)
private def rt548:Nat×Nat:=(53518965,5190924)
private def rt549:Nat×Nat:=(64019320,4317967)
private def rt550:Nat×Nat:=(73502460,3742854)
private def rt551:Nat×Nat:=(67863504,4066049)
private def rt552:Nat×Nat:=(93896452,2898543)
private def rt553:Nat×Nat:=(65103460,4241621)
private def rt554:Nat×Nat:=(136888116,1949953)
private def rt555:Nat×Nat:=(148311411,1782854)
private def rt556:Nat×Nat:=(84925202,3221921)
private def rt557:Nat×Nat:=(71323590,3861831)
private def rt558:Nat×Nat:=(128005749,2088424)
private def rt559:Nat×Nat:=(97992570,2775240)
private def rt560:Nat×Nat:=(141220765,1884689)
private def rt561:Nat×Nat:=(113235755,2381092)
private def rt562:Nat×Nat:=(171350243,1522485)
private def rt563:Nat×Nat:=(99134036,2742141)
private def rt564:Nat×Nat:=(79032686,3471438)
private def rt565:Nat×Nat:=(66340222,4160891)
private def rt566:Nat×Nat:=(60136207,4605482)
private def rt567:Nat×Nat:=(178963832,1459408)
private def rt568:Nat×Nat:=(103538849,2614415)
private def rt569:Nat×Nat:=(134947261,1979189)
private def rt570:Nat×Nat:=(146983606,1798021)
private def rt571:Nat×Nat:=(132452996,2016761)
private def rt572:Nat×Nat:=(108963182,2482994)
private def rt573:Nat×Nat:=(117684842,2286645)
private def rt574:Nat×Nat:=(178570242,1462668)
private def rt575:Nat×Nat:=(167688298,1561511)
private def rt576:Nat×Nat:=(103311139,2621018)
private def rt577:Nat×Nat:=(134937656,1979334)
private def rt578:Nat×Nat:=(146977034,1798096)
private def rt579:Nat×Nat:=(145339180,1822652)
private def rt580:Nat×Nat:=(153561371,1722883)
private def rt581:Nat×Nat:=(144265823,1838821)
private def rt582:Nat×Nat:=(152827051,1731271)
private def rt583:Nat×Nat:=(105985701,2554008)
private def rt584:Nat×Nat:=(132320354,2018759)
private def rt585:Nat×Nat:=(117892715,2282653)
private def rt586:Nat×Nat:=(78698448,3487298)
private def rt587:Nat×Nat:=(101058030,2686351)
private def rt588:Nat×Nat:=(141317073,1883239)
private def rt589:Nat×Nat:=(117549201,2289250)
private def rt590:Nat×Nat:=(130064007,2052747)
private def rt591:Nat×Nat:=(65305087,4227422)
private def rt592:Nat×Nat:=(105910334,2555806)
private def rt593:Nat×Nat:=(59664213,4642808)
private def rt594:Nat×Nat:=(135266063,1974387)
private def rt595:Nat×Nat:=(105545421,2564509)
private def rt596:Nat×Nat:=(117302451,2293989)
private def rt597:Nat×Nat:=(83199050,3292342)
private def rt598:Nat×Nat:=(70358983,3914503)
private def rt599:Nat×Nat:=(64189693,4305970)
private def rt600:Nat×Nat:=(207978396,1232349)
private def rt601:Nat×Nat:=(134304205,1988876)
private def rt602:Nat×Nat:=(110095133,2455997)
private def rt603:Nat×Nat:=(139727057,1907190)
private def rt604:Nat×Nat:=(121779249,2208009)
private def rt605:Nat×Nat:=(148773995,1777570)
private def rt606:Nat×Nat:=(121625972,2210953)
private def rt607:Nat×Nat:=(140032279,1902592)
private def rt608:Nat×Nat:=(150194129,1761347)
private def rt609:Nat×Nat:=(133345691,2003314)
private def rt610:Nat×Nat:=(138447724,1926461)
private def rt611:Nat×Nat:=(150249421,1760716)
private def rt612:Nat×Nat:=(152376088,1736423)
private def rt613:Nat×Nat:=(157932991,1672946)
private def rt614:Nat×Nat:=(151302731,1748684)
private def rt615:Nat×Nat:=(157198671,1681334)
private def rt616:Nat×Nat:=(181103710,1441679)
private def rt617:Nat×Nat:=(128578407,2077426)
private def rt618:Nat×Nat:=(109245489,2476261)
private def rt619:Nat×Nat:=(129048581,2068396)
private def rt620:Nat×Nat:=(106339508,2545570)
private def rt621:Nat×Nat:=(191230835,1357777)
private def rt622:Nat×Nat:=(148694770,1778475)
private def rt623:Nat×Nat:=(137806330,1936122)
private def rt624:Nat×Nat:=(187003029,1392804)
private def rt625:Nat×Nat:=(141940409,1873849)
private def rt626:Nat×Nat:=(272888070,913101)
private def rt627:Nat×Nat:=(100553763,2700973)
private def rt628:Nat×Nat:=(91570181,2979138)
private def rt629:Nat×Nat:=(139537357,1910047)
private def rt630:Nat×Nat:=(126018105,2126598)
private def rt631:Nat×Nat:=(159627362,1653591)
private def rt632:Nat×Nat:=(112926315,2388472)
private def rt633:Nat×Nat:=(72289725,3809075)
private def rt634:Nat×Nat:=(38769500,7215822)
private def rt635:Nat×Nat:=(149906321,1764635)
private def rt636:Nat×Nat:=(95002639,2861939)
private def rt637:Nat×Nat:=(50950607,5459269)
private def rt638:Nat×Nat:=(151886716,1742013)
private def rt639:Nat×Nat:=(157621422,1676505)
private def rt640:Nat×Nat:=(145668518,1817691)
private def rt641:Nat×Nat:=(83433154,3282791)
private def rt642:Nat×Nat:=(44745805,6234961)
private def rt643:Nat×Nat:=(150877944,1753536)
private def rt644:Nat×Nat:=(156931286,1684388)
private def rt645:Nat×Nat:=(120251727,2237346)
private def rt646:Nat×Nat:=(227585174,1121595)
private def rt647:Nat×Nat:=(112236251,2404931)
private def rt648:Nat×Nat:=(129852664,2055931)
private def rt649:Nat×Nat:=(124555667,2154686)
private def rt650:Nat×Nat:=(102347976,2648947)
private def rt651:Nat×Nat:=(124482644,2156088)
private def rt652:Nat×Nat:=(113136710,2383454)
private def rt653:Nat×Nat:=(76208151,3605461)
private def rt654:Nat×Nat:=(129500841,2061231)
private def rt655:Nat×Nat:=(89943433,3035498)
private def rt656:Nat×Nat:=(127976445,2088987)
private def rt657:Nat×Nat:=(89215816,3060707)
private def rt658:Nat×Nat:=(55629947,4987007)
private def rt659:Nat×Nat:=(144338784,1837721)
private def rt660:Nat×Nat:=(97025798,2803273)
private def rt661:Nat×Nat:=(117392036,2292269)
private def rt662:Nat×Nat:=(79030913,3471522)
private def rt663:Nat×Nat:=(124294701,2159698)
private def rt664:Nat×Nat:=(78874840,3478928)
private def rt665:Nat×Nat:=(129443738,2062091)
private def rt666:Nat×Nat:=(80058396,3422769)
private def rt667:Nat×Nat:=(63667922,4342713)
private def rt668:Nat×Nat:=(62631428,4415704)
private def rt669:Nat×Nat:=(56435249,4915943)
private def rt670:Nat×Nat:=(70243969,3920783)
private def rt671:Nat×Nat:=(146544080,1804502)
private def rt672:Nat×Nat:=(115263684,2333145)
private def rt673:Nat×Nat:=(120391958,2234653)
private def rt674:Nat×Nat:=(91889157,2968087)
private def rt675:Nat×Nat:=(139659693,1908204)
private def rt676:Nat×Nat:=(149939230,1764259)
private def rt677:Nat×Nat:=(85835405,3184787)
private def rt678:Nat×Nat:=(134794284,1981494)
private def rt679:Nat×Nat:=(121123017,2220612)
private def rt680:Nat×Nat:=(118332135,2274213)
private def rt681:Nat×Nat:=(73848989,3723932)
private def rt682:Nat×Nat:=(30697849,9148902)
private def rt683:Nat×Nat:=(62276039,4440731)
private def rt684:Nat×Nat:=(139445051,1911437)
private def rt685:Nat×Nat:=(129453127,2061949)
private def rt686:Nat×Nat:=(171161891,1524045)
private def rt687:Nat×Nat:=(137800872,1936204)
private def rt688:Nat×Nat:=(84897785,3223039)
private def rt689:Nat×Nat:=(71146155,3871520)
private def rt690:Nat×Nat:=(102265761,2651330)
private def rt691:Nat×Nat:=(137168208,1945734)
private def rt692:Nat×Nat:=(62035368,4457680)
private def rt693:Nat×Nat:=(33284541,8427046)
private def rt694:Nat×Nat:=(50116774,5549576)
private def rt695:Nat×Nat:=(122885658,2186759)
private def rt696:Nat×Nat:=(111685280,2418071)
private def rt697:Nat×Nat:=(70606201,3901004)
private def rt698:Nat×Nat:=(82594801,3316993)
private def rt699:Nat×Nat:=(123621997,2172617)
private def rt700:Nat×Nat:=(122309884,2197818)
private def rt701:Nat×Nat:=(134074127,1992342)
private def rt702:Nat×Nat:=(100626057,2698877)
private def rt703:Nat×Nat:=(141577473,1879316)
private def rt704:Nat×Nat:=(82435016,3323512)
private def rt705:Nat×Nat:=(64995162,4249248)
private def rt706:Nat×Nat:=(63560679,4350266)
private def rt707:Nat×Nat:=(57040435,4862537)
private def rt708:Nat×Nat:=(70460583,3908955)
private def rt709:Nat×Nat:=(146365999,1807185)
private def rt710:Nat×Nat:=(130149572,2051458)
private def rt711:Nat×Nat:=(119645903,2248981)
private def rt712:Nat×Nat:=(68412155,4031889)
private def rt713:Nat×Nat:=(44291060,6299351)
private def rt714:Nat×Nat:=(186369611,1398052)
private def rt715:Nat×Nat:=(156478982,1689555)
private def rt716:Nat×Nat:=(73849015,3723931)
private def rt717:Nat×Nat:=(39798818,7026464)
private def rt718:Nat×Nat:=(59925366,4622155)
private def rt719:Nat×Nat:=(143602490,1848813)
private def rt720:Nat×Nat:=(159893794,1650548)
private def rt721:Nat×Nat:=(142508766,1865288)
private def rt722:Nat×Nat:=(145269235,1823706)
private def rt723:Nat×Nat:=(90869294,3003421)
private def rt724:Nat×Nat:=(126704132,2113423)
private def rt725:Nat×Nat:=(103969341,2602099)
private def rt726:Nat×Nat:=(161584632,1631233)
private def rt727:Nat×Nat:=(143204735,1854804)
private def rt728:Nat×Nat:=(134727666,1982497)
private def rt729:Nat×Nat:=(140106402,1901475)
private def rt730:Nat×Nat:=(149669102,1767345)
private def rt731:Nat×Nat:=(128128626,2086064)
private def rt732:Nat×Nat:=(118414596,2272630)
private def rt733:Nat×Nat:=(129699245,2058242)
private def rt734:Nat×Nat:=(147135463,1796287)
private def rt735:Nat×Nat:=(132596866,2014594)
private def rt736:Nat×Nat:=(119977940,2242604)
private def rt737:Nat×Nat:=(130032668,2053219)
private def rt738:Nat×Nat:=(147932451,1787183)
private def rt739:Nat×Nat:=(143739346,1846751)
private def rt740:Nat×Nat:=(145721394,1816895)
private def rt741:Nat×Nat:=(117163776,2296652)
private def rt742:Nat×Nat:=(156023472,1694758)
private def rt743:Nat×Nat:=(67221813,4106002)
private def rt744:Nat×Nat:=(36066071,7767003)
private def rt745:Nat×Nat:=(54304943,5113967)
private def rt746:Nat×Nat:=(128687699,2075327)
private def rt747:Nat×Nat:=(58814972,4709968)
private def rt748:Nat×Nat:=(96916005,2806457)
private def rt749:Nat×Nat:=(67986492,4058392)
private def rt750:Nat×Nat:=(105696353,2560909)
private def rt751:Nat×Nat:=(187463822,1388987)
private def rt752:Nat×Nat:=(108456486,2495079)
private def rt753:Nat×Nat:=(216674117,1183229)
private def rt754:Nat×Nat:=(196661232,1312787)
private def rt755:Nat×Nat:=(216508680,1184164)
private def rt756:Nat×Nat:=(152181782,1738642)
private def rt757:Nat×Nat:=(183081649,1425292)
private def rt758:Nat×Nat:=(145998525,1812720)
private def rt759:Nat×Nat:=(133514997,2000764)
private def rt760:Nat×Nat:=(190712883,1362069)
private def rt761:Nat×Nat:=(190870003,1360767)
private def rt762:Nat×Nat:=(160337629,1645478)
private def rt763:Nat×Nat:=(131012197,2038464)
private def rt764:Nat×Nat:=(154881749,1707800)
private def rt765:Nat×Nat:=(198934563,1293953)
private def rt766:Nat×Nat:=(139055228,1917310)
private def rt767:Nat×Nat:=(99229680,2739368)
private def rt768:Nat×Nat:=(169711928,1538395)
private def rt769:Nat×Nat:=(125316673,2140070)
private def rt770:Nat×Nat:=(34942494,8020834)
private def rt771:Nat×Nat:=(70887055,3885668)
private def rt772:Nat×Nat:=(124697276,2151966)
private def rt773:Nat×Nat:=(34667047,8086217)
private def rt774:Nat×Nat:=(70328261,3916180)
private def rt775:Nat×Nat:=(143524029,1849994)
private def rt776:Nat×Nat:=(37623605,7438587)
private def rt777:Nat×Nat:=(76326165,3599862)
private def rt778:Nat×Nat:=(239069930,1056721)
private def rt779:Nat×Nat:=(30811435,9114469)
private def rt780:Nat×Nat:=(62506467,4424504)
private def rt781:Nat×Nat:=(52350999,5307915)
private def rt782:Nat×Nat:=(135929368,1964395)
private def rt783:Nat×Nat:=(106203297,2548818)
private def rt784:Nat×Nat:=(129164716,2066294)
private def rt785:Nat×Nat:=(30752352,9132380)
private def rt786:Nat×Nat:=(62386607,4432945)
private def rt787:Nat×Nat:=(139697923,1907628)
private def rt788:Nat×Nat:=(104338955,2593283)
private def rt789:Nat×Nat:=(52141234,5330587)
private def rt790:Nat×Nat:=(105777753,2558968)
private def rt791:Nat×Nat:=(130199093,2050713)
private def rt792:Nat×Nat:=(210973913,1215428)
private def rt793:Nat×Nat:=(240843710,1046701)
private def rt794:Nat×Nat:=(198622153,1296542)
private def rt795:Nat×Nat:=(72289746,3809074)
private def rt796:Nat×Nat:=(47036479,5924794)
private def rt797:Nat×Nat:=(92393443,2950616)
private def rt798:Nat×Nat:=(60117283,4606978)
private def rt799:Nat×Nat:=(82246838,3331189)
private def rt800:Nat×Nat:=(53515226,5191290)
private def rt801:Nat×Nat:=(183391778,1422723)
private def rt802:Nat×Nat:=(113893877,2365396)
private def rt803:Nat×Nat:=(89248416,3059577)
private def rt804:Nat×Nat:=(150962024,1752576)
private def rt805:Nat×Nat:=(141802758,1875923)
private def rt806:Nat×Nat:=(176720818,1477991)
private def rt807:Nat×Nat:=(156089755,1694001)
private def rt808:Nat×Nat:=(97863633,2778979)
private def rt809:Nat×Nat:=(211870634,1210363)
private def rt810:Nat×Nat:=(184499416,1413546)
private def rt811:Nat×Nat:=(169437323,1541532)
private def rt812:Nat×Nat:=(100352906,2706797)
private def rt813:Nat×Nat:=(137250896,1944489)
private def rt814:Nat×Nat:=(162493265,1620854)
private def rt815:Nat×Nat:=(139122215,1916300)
private def rt816:Nat×Nat:=(149839835,1765394)
private def rt817:Nat×Nat:=(211349488,1213307)
private def rt818:Nat×Nat:=(144901287,1829248)
private def rt819:Nat×Nat:=(141768832,1876434)
private def rt820:Nat×Nat:=(179995719,1450859)
private def rt821:Nat×Nat:=(155116400,1705120)
private def rt822:Nat×Nat:=(170411365,1530405)
private def rt823:Nat×Nat:=(161541407,1631727)
private def rt824:Nat×Nat:=(148912385,1775989)
private def rt825:Nat×Nat:=(129979120,2054026)
private def rt826:Nat×Nat:=(136062616,1962388)
private def rt827:Nat×Nat:=(147746658,1789305)
private def rt828:Nat×Nat:=(158257245,1669242)
private def rt829:Nat×Nat:=(69895163,3939830)
private def rt830:Nat×Nat:=(98458301,2761735)
private def rt831:Nat×Nat:=(137990502,1933348)
private def rt832:Nat×Nat:=(149065591,1774239)
private def rt833:Nat×Nat:=(144123449,1840965)
private def rt834:Nat×Nat:=(197739360,1303855)
private def rt835:Nat×Nat:=(144001726,1842799)
private def rt836:Nat×Nat:=(160908281,1638959)
private def rt837:Nat×Nat:=(143776239,1846195)
private def rt838:Nat×Nat:=(152492110,1735097)
private def rt839:Nat×Nat:=(106792908,2534756)
private def rt840:Nat×Nat:=(106793661,2534738)
private def rt841:Nat×Nat:=(147629371,1790645)
private def rt842:Nat×Nat:=(155128170,1704986)
private def rt843:Nat×Nat:=(138694664,1922741)
private def rt844:Nat×Nat:=(142633470,1863409)
private def rt845:Nat×Nat:=(144051479,1842049)
private def rt846:Nat×Nat:=(93178836,2923405)
private def rt847:Nat×Nat:=(76692508,3582479)
private def rt848:Nat×Nat:=(139260550,1914217)
private def rt849:Nat×Nat:=(109370408,2473282)
private def rt850:Nat×Nat:=(135733072,1967352)
private def rt851:Nat×Nat:=(147521206,1791880)
private def rt852:Nat×Nat:=(121682841,2209860)
private def rt853:Nat×Nat:=(160273507,1646210)
private def rt854:Nat×Nat:=(116041967,2318198)
private def rt855:Nat×Nat:=(54169363,5127242)
private def rt856:Nat×Nat:=(89327826,3056826)
private def rt857:Nat×Nat:=(111725026,2417124)
private def rt858:Nat×Nat:=(161923175,1627366)
private def rt859:Nat×Nat:=(111603302,2420027)
private def rt860:Nat×Nat:=(83223753,3291334)
private def rt861:Nat×Nat:=(108446780,2495311)
private def rt862:Nat×Nat:=(135738638,1967268)
private def rt863:Nat×Nat:=(147525014,1791837)
private def rt864:Nat×Nat:=(139894685,1904664)
private def rt865:Nat×Nat:=(95606714,2844422)
private def rt866:Nat×Nat:=(127628292,2095673)
private def rt867:Nat×Nat:=(89437423,3053029)
private def rt868:Nat×Nat:=(138874376,1920034)
private def rt869:Nat×Nat:=(149670280,1767331)
private def rt870:Nat×Nat:=(135342864,1973230)
private def rt871:Nat×Nat:=(144120344,1841012)
private def rt872:Nat×Nat:=(152727523,1732408)
private def rt873:Nat×Nat:=(143738992,1846756)
private def rt874:Nat×Nat:=(152466628,1735388)
private def rt875:Nat×Nat:=(115172556,2334899)
private def rt876:Nat×Nat:=(147359662,1793726)
private def rt877:Nat×Nat:=(154943652,1707093)
private def rt878:Nat×Nat:=(152626418,1733563)
private def rt879:Nat×Nat:=(158104250,1670990)
private def rt880:Nat×Nat:=(154610187,1710902)
private def rt881:Nat×Nat:=(159461415,1655487)
private def rt882:Nat×Nat:=(145210514,1824590)
private def rt883:Nat×Nat:=(189931564,1368542)
private def rt884:Nat×Nat:=(192219405,1349587)
private def rt885:Nat×Nat:=(182668901,1428712)
private def rt886:Nat×Nat:=(191082306,1359008)
private def rt887:Nat×Nat:=(181890972,1435157)
private def rt888:Nat×Nat:=(192575327,1346639)
private def rt889:Nat×Nat:=(118672243,2267681)
private def rt890:Nat×Nat:=(190107523,1367084)
private def rt891:Nat×Nat:=(181224090,1440682)
private def rt892:Nat×Nat:=(200754864,1278872)
private def rt893:Nat×Nat:=(191011799,1359592)
private def rt894:Nat×Nat:=(191307551,1357142)
private def rt895:Nat×Nat:=(191831207,1352803)
private def rt896:Nat×Nat:=(216847796,1182248)
private def rt897:Nat×Nat:=(183391725,1422723)
private def rt898:Nat×Nat:=(151882526,1742061)
private def rt899:Nat×Nat:=(154000803,1717864)
private def rt900:Nat×Nat:=(159067741,1659984)
private def rt901:Nat×Nat:=(168939611,1547217)
private def rt902:Nat×Nat:=(143001063,1857872)
private def rt903:Nat×Nat:=(238087511,1062270)
private def rt904:Nat×Nat:=(155299032,1703034)
private def rt905:Nat×Nat:=(145790224,1815858)
private def rt906:Nat×Nat:=(149733689,1766607)
private def rt907:Nat×Nat:=(110564580,2444800)
private def rt908:Nat×Nat:=(32601969,8606780)
private def rt909:Nat×Nat:=(116547783,2308483)
private def rt910:Nat×Nat:=(83760751,3269426)
private def rt911:Nat×Nat:=(66138884,4173427)
private def rt912:Nat×Nat:=(139649897,1908352)
private def rt913:Nat×Nat:=(230769489,1103608)
private def rt914:Nat×Nat:=(225843892,1131432)
private def rt915:Nat×Nat:=(152431964,1735784)
private def rt916:Nat×Nat:=(133387782,2002680)
private def rt917:Nat×Nat:=(131216270,2035390)
private def rt918:Nat×Nat:=(118234935,2276080)
private def rt919:Nat×Nat:=(110966898,2435205)
private def rt920:Nat×Nat:=(147164959,1795950)
private def rt921:Nat×Nat:=(124775618,2150461)
private def rt922:Nat×Nat:=(184148517,1416453)
private def rt923:Nat×Nat:=(39851798,7016947)
private def rt924:Nat×Nat:=(150082280,1762625)
private def rt925:Nat×Nat:=(156386945,1690607)
private def rt926:Nat×Nat:=(150501128,1757840)
private def rt927:Nat×Nat:=(105431758,2567220)
private def rt928:Nat×Nat:=(150082528,1762622)
private def rt929:Nat×Nat:=(105275686,2570942)
private def rt930:Nat×Nat:=(33387354,8401028)
private def rt931:Nat×Nat:=(67732176,4074226)
private def rt932:Nat×Nat:=(187826077,1385985)
private def rt933:Nat×Nat:=(135375259,1972742)
private def rt934:Nat×Nat:=(105325269,2569760)
private def rt935:Nat×Nat:=(191279489,1357374)
private def rt936:Nat×Nat:=(234384768,1083186)
private def rt937:Nat×Nat:=(116907673,2301571)
private def rt938:Nat×Nat:=(139897594,1904621)
private def rt939:Nat×Nat:=(150101986,1762400)
private def rt940:Nat×Nat:=(170216442,1532632)
private def rt941:Nat×Nat:=(143990447,1842969)
private def rt942:Nat×Nat:=(130866479,2040659)
private def rt943:Nat×Nat:=(107707160,2512951)
private def rt944:Nat×Nat:=(87513754,3119676)
private def rt945:Nat×Nat:=(105467588,2566365)
private def rt946:Nat×Nat:=(149353954,1770945)
private def rt947:Nat×Nat:=(128005162,2088435)
private def rt948:Nat×Nat:=(143817116,1845580)
private def rt949:Nat×Nat:=(152520075,1734778)
private def rt950:Nat×Nat:=(205643794,1245537)
private def rt951:Nat×Nat:=(139901737,1904558)
private def rt952:Nat×Nat:=(137970118,1933655)
private def rt953:Nat×Nat:=(149051646,1774398)
private def rt954:Nat×Nat:=(137153533,1945955)
private def rt955:Nat×Nat:=(148492992,1780779)
private def rt956:Nat×Nat:=(137381248,1942525)
private def rt957:Nat×Nat:=(133163103,2006065)
private def rt958:Nat×Nat:=(119502835,2251729)
private def rt959:Nat×Nat:=(133409961,2002346)
private def rt960:Nat×Nat:=(147618777,1790766)
private def rt961:Nat×Nat:=(146830108,1800194)
private def rt962:Nat×Nat:=(184148569,1416453)
private def rt963:Nat×Nat:=(48118777,5786837)
private def rt964:Nat×Nat:=(127269634,2102562)
private def rt965:Nat×Nat:=(127113562,2105559)
private def rt966:Nat×Nat:=(148890896,1776234)
private def rt967:Nat×Nat:=(147306995,1794327)
private def rt968:Nat×Nat:=(154907621,1707505)
private def rt969:Nat×Nat:=(144128204,1840894)
private def rt970:Nat×Nat:=(136504876,1955726)
private def rt971:Nat×Nat:=(148049224,1785849)
private def rt972:Nat×Nat:=(120948179,2223970)
private def rt973:Nat×Nat:=(203376319,1258345)
private def rt974:Nat×Nat:=(145790240,1815858)
private def rt975:Nat×Nat:=(141574648,1879359)
private def rt976:Nat×Nat:=(151249317,1749294)
private def rt977:Nat×Nat:=(145725765,1816829)
private def rt978:Nat×Nat:=(150425380,1758706)
private def rt979:Nat×Nat:=(156598445,1688191)
private def rt980:Nat×Nat:=(150844228,1753921)
private def rt981:Nat×Nat:=(70913064,3884247)
private def rt982:Nat×Nat:=(101465959,2674522)
private def rt983:Nat×Nat:=(90985704,2999388)
private def rt984:Nat×Nat:=(206377193,1241394)
private def rt985:Nat×Nat:=(152097762,1739602)
private def rt986:Nat×Nat:=(61672475,4483990)
private def rt987:Nat×Nat:=(106955262,2530884)

namespace pk1_26_18_16_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![333826796545,76642631841,27702483513,498065172],
vx0,
vx0,
vx0,
![0,0,0,319883943],
![2600798836056,108768006428,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,458111075190,0,2747330546],
![3900695915753,0,100380091154,0],
![8822048426079,144159329165,53871065132,0],
![28407347073930,646505431023,0,0],
![26838815956500,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx7
  | some i => match i.val with
    | 1 => ![720380379204,55813535777,13372966869,223247218]
    | 3 => ![1434749238540,71754603473,20710816022,147170786]
    | 4 => ![1074197921098,68485859116,17007305449,156904459]
    | 5 => vx7
    | 7 => vx7
    | 9 => ![1372746013707,95003118206,22723640859,446123702]
    | 10 => vx7
    | 12 => ![2263760476137,113679078012,25694307239,276725162]
    | 13 => vx7
    | 15 => ![1971510450935,108008783903,23160218956,309089742]
    | 16 => ![2667826635375,125036205960,29844793779,235244970]
    | 17 => ![2075820135503,108720132155,23763825159,338949550]
    | 18 => vx7
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt2,rt0,rt1,rt0,rt2,rt1,rt751,rt1,rt2,rt752,rt0,rt5,rt0,rt1,rt1,rt2,(297885330,825241),rt0,(116440757,2310539),(75764066,3626533),rt806,rt451,rt127,rt114] [rt14,rt14,rt14,rt14,rt14,rt14,rt204,rt204,rt277,rt277,rt204,rt160,rt160,rt160,rt807,rt160,rt160,rt160,rt807,rt160,rt160,rt808,rt300,rt127,rt114],
quote90 11901 71753820976 6356793214 202924386 1260898 179238472 1457132 [rt1,rt1,rt2,rt0,rt2,rt3,rt1,rt0,rt0,rt13,(158870661,1662235),rt2,rt0,rt2,rt8,rt0,rt0,rt0,rt3,(136544454,1955130),(88844870,3073558),rt0,(211492040,1212502),rt554,rt555] [rt48,rt48,rt48,rt48,rt48,rt48,rt556,rt556,(168856680,1548164),rt2,rt556,rt161,rt161,rt161,rt2,rt161,rt161,rt161,rt0,rt161,rt161,(102889557,2633242),(139787547,1906278),rt554,rt555],
quote90 11901 68485077700 6482555565 223780276 1143088 168389101 1553505 [rt1,rt0,rt3,rt0,rt2,rt809,rt2,rt1,rt0,rt2,(133425952,2002105),rt2,rt1,rt0,rt2,rt1,rt0,rt2,rt5,(126397849,2119305),(82242813,3331353),rt810,rt1,rt323,rt324] [rt49,rt49,rt49,rt49,rt49,rt49,rt557,rt557,(141812611,1875774),(141812611,1875774),rt557,rt162,rt162,rt162,rt811,rt162,rt162,rt162,rt811,rt162,rt162,rt812,rt813,rt323,rt324],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt0,rt0,rt0,rt2,rt0,rt8,rt2,rt2,rt3,rt8,rt78,rt2,rt0,rt8,rt0,rt0,rt2,rt0,rt0,rt227,rt228,rt3,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt17,rt17,rt17,rt2,rt17,rt17,rt17,rt111,rt17,rt17,rt128,rt50,rt26,rt27],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt0,rt0,rt1,rt5,rt117,rt0,rt5,rt278,rt0,rt0,rt78,rt2,rt1,rt0,rt0,rt5,rt1,rt5,rt2,rt227,rt228,rt205,rt1,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt17,rt17,rt17,rt111,rt17,rt17,rt17,rt111,rt17,rt17,rt128,rt50,rt26,rt27],
quote90 11901 95002305360 5310361713 184261188 1415520 0 0 [rt1,rt0,rt0,rt0,rt0,rt0,rt0,rt3,rt5,rt0,(120435613,2233814),rt0,rt2,rt5,rt0,rt2,rt5,(310105938,782288),rt1,(138153708,1930889),(78872252,3479051),(180452609,1447073),(205981225,1243631),(135266776,1974376),(147202196,1795524)] [rt92,rt92,rt92,rt92,rt92,rt92,rt301,rt301,rt558,rt558,rt301,rt163,rt163,rt163,rt814,rt163,rt163,rt163,rt814,rt163,rt163,(98948103,2747532),(140189861,1900218),(135266776,1974376),(147202196,1795524)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt0,rt0,rt1,rt2,rt3,rt0,rt0,rt25,rt0,rt78,rt1,rt5,rt5,rt5,rt2,rt1,rt1,rt3,rt227,rt228,rt205,rt1,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt17,rt17,rt17,rt111,rt17,rt17,rt17,rt111,rt17,rt17,rt128,rt50,rt26,rt27],
quote90 11901 113678295205 4107158969 170456489 1529890 0 0 [rt0,rt0,rt2,rt1,rt0,rt8,rt0,rt1,rt2,rt3,rt3,rt3,rt3,rt3,rt8,rt2,rt0,rt0,rt6,(146292521,1808292),(95187612,2856575),rt0,rt3,(137919315,1934420),(149016890,1774795)] [rt229,rt229,rt229,rt229,rt229,rt229,rt559,rt559,rt2,(194838513,1327888),rt559,rt164,rt164,rt164,rt0,rt164,rt164,rt164,rt0,rt164,rt164,(105326574,2569728),(142224564,1869569),(137919315,1934420),(149016890,1774795)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt5,rt0,rt1,rt117,rt2,rt5,rt2,rt2,rt0,rt78,rt5,rt5,rt0,rt0,rt1,rt0,rt5,rt2,rt227,rt228,rt205,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt17,rt17,rt17,rt111,rt17,rt17,rt17,rt111,rt17,rt17,rt128,rt50,rt26,rt27],
quote90 11901 108007929776 3915469075 212479003 1206927 0 0 [rt1,rt3,rt1,rt0,rt0,rt0,rt6,rt1,rt3,rt8,rt2,rt3,rt2,rt30,rt1,rt3,rt0,rt0,rt0,(139349814,1912872),(89836227,3039212),rt2,rt1,rt127,(148421676,1781594)] [rt560,rt560,rt560,rt560,rt560,rt560,rt30,rt30,(172917584,1509500),rt2,rt30,rt325,rt325,rt325,rt2,rt325,rt325,rt325,rt0,rt325,rt325,(103590897,2612906),(140488887,1895714),rt127,(148421676,1781594)],
quote90 0 125035419978 0 250671290 991188 0 0 [rt5,rt0,rt25,rt2,rt5,rt0,rt0,rt1,rt0,rt2,(211831575,1210584),rt3,rt5,rt0,rt1,rt0,rt2,rt5,rt2,(157663716,1676022),(102586468,2642031),rt1,(219480155,1167379),rt815,rt816] [rt79,rt79,rt79,rt79,rt79,rt79,rt561,rt561,(225146521,1135371),(225146521,1135371),rt561,rt165,rt165,rt165,rt817,rt165,rt165,rt165,rt817,rt165,rt165,(108169373,2501927),(145067363,1826747),rt815,rt816],
quote90 11901 108719300078 4662660242 202924386 1260898 0 0 [rt2,rt3,rt8,rt1,rt2,rt0,rt1,rt30,rt1,rt1,rt3,rt0,rt6,rt3,rt3,rt0,rt3,rt3,rt3,(141003528,1887962),(91746241,2973038),(195909546,1319015),rt1,(137359819,1942848),(148634119,1779167)] [rt818,rt818,rt818,rt818,rt3,rt3,(90902629,3002266),(90902629,3002266),rt0,rt0,(90902629,3002266),rt326,rt326,rt326,(189016362,1376124),rt326,rt326,rt326,(189016362,1376124),rt326,rt326,(103844845,2605542),(140902316,1889486),(137359819,1942848),(148634119,1779167)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt2,rt0,rt1,rt3,rt2,rt5,rt278,rt1,rt0,rt78,rt1,rt5,rt1,rt1,rt1,rt0,rt5,rt1,rt227,rt228,rt205,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt17,rt17,rt17,rt111,rt17,rt17,rt17,rt111,rt17,rt17,rt128,rt50,rt26,rt27],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt1,rt2,rt2,rt0,rt0,rt0,rt278,rt0,rt0,rt78,rt3,rt5,rt0,rt3,rt0,rt0,(302311132,809685),rt0,rt227,rt228,rt205,rt1,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt17,rt17,rt17,rt111,rt17,rt17,rt17,rt111,rt17,rt17,rt128,rt50,rt26,rt27]]
private theorem success : checkAll pk1_26_18_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164921957379228,35744805680703552,33758232786504088,46429473355718768,29430887490508436,41575699684950352,42854524669184488,49090693709516768⟩,⟨17164921579366548,30169295723206184,29232784000548252,39229478836137112,26241736073882156,35913139005572128,36603737766822336,43267461390261528⟩,⟨17164920483838480,26462584657937600,23953093095753188,32041166526673660,22316626007752744,30261801831591992,28560191056090332,35295776136750948⟩,⟨16891737258466850,24300336583804424,23953092503968640,30160218625372724,22316625415968196,28414085931937852,28560190464305784,33729360409929048⟩,⟨15925359031475794,23771143957272588,23168490516254372,29056212007170348,21887134660837532,27678017354630076,27530885229925640,32497462044855880⟩,⟨13168755694499322,23359056313409428,21312910101365896,28395575325756944,18363264755801176,27097219370437984,26240500755647740,31446380468318824⟩,⟨9364605179617090,19733286585773452,18985997779511892,26956558830908388,14892885967500758,25744974399131320,22812473646084732,29439706509473632⟩,⟨6346305769602186,17243835139272052,17950934227027984,25042879870514832,14892884835297970,23139460193599980,22812472513881944,27848551566247400⟩,⟨15416020116,10888434575782228,15630007471826112,23483069860549564,8898958086788944,19783894858344048,20151910367790300,26248335618875888⟩,⟨13875275520,9552430684146576,15630005931081516,22519502382538288,8898956546044348,18448318253604960,20151908827045704,25500306439961280⟩,⟨13746880872,9552430555751928,15630005802686868,22519502254143640,8898956417649700,18448318125210312,20151908698651056,25500306311566632⟩,⟨11133358600,8183025532566323,7925406608543597,21531844554923024,8736279594301084,17079351071093688,16661675069486080,24733575368920100⟩,⟨11030257584,8183025429465307,7925406505442581,16108420904650308,8320266707345664,16655716418538990,16245662182530662,24581111893723984⟩]
private theorem credit : claim92 pk1_26_18_16_0 mn introIndices startCap (flat92 51113524408038656) qs92 = true := by decide +kernel
private theorem amount : price pk1_26_18_16_0 lg 51113524408038656 ≤ 92333416410323256 := by decide +kernel
theorem cert : Cert pk1_26_18_16_0 vx1 92333416410323256 := approve _ lg mn tickets _ success 51113524408038656 qs92 credit amount
theorem total : totalFee pk1_26_18_16_0 92333416410323256 ≤ 95769881489253704 := by decide +kernel
end pk1_26_18_16_0_v
namespace pk1_26_18_18_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![606934013800,97586973766,12682577063,534748284],
![0,0,0,372366447],
![0,99916135697,0,0],
vx0,
![0,0,12545984668,0],
![2353278923316,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,11162016331,104279459446,2609416122],
![4280314947437,446924332060,0,0],
![8994230705496,131373809587,53871065132,0],
![28235164794513,496786196680,0,0],
vx26] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984978308,81563310842,14241182256,515608890]
  | some i => match i.val with
    | 1 => ![720380391037,55813633367,13372966869,223247268]
    | 3 => ![1410649779099,71443636993,21177938529,148024640]
    | 4 => ![1074197921099,68485859116,17007305449,156904459]
    | 5 => ![1074685405938,88507788692,17860609749,437520430]
    | 7 => ![987156799938,83629497393,15318047489,484383870]
    | 9 => ![1234870291908,93982718352,20522781049,382139130]
    | 10 => ![856901864938,81563310842,14241182256,515643658]
    | 12 => ![1882466478168,102349255196,23750808969,300193398]
    | 13 => ![860211695938,81563310842,14241182258,515608890]
    | 15 => ![1610636455938,96989041802,21722301914,330749550]
    | 16 => ![2281462259938,116309745414,28612885379,245451182]
    | 17 => ![1374847155392,91057251453,19300324509,375010526]
    | 18 => ![856901864938,81563310842,14241182256,515643658]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt2,rt1,rt1,rt6,rt206,rt0,rt562,rt1,rt3,rt563,rt0,rt2,rt1,rt3,rt2,rt2,rt1,rt2,(105757556,2559449),(68812865,4006940),rt806,rt451,rt127,rt114] [rt19,rt19,rt19,rt19,rt19,rt19,rt132,rt132,rt230,rt230,rt132,rt166,rt166,rt166,rt819,rt166,rt166,rt166,rt819,rt166,rt166,rt808,rt300,rt127,rt114],
quote90 11901 71442851440 6368757524 250671290 991188 178218116 1465586 [rt1,rt0,rt2,rt0,rt0,rt13,rt0,rt0,rt1,rt6,(147847456,1788153),rt3,rt0,rt2,rt13,rt0,rt2,rt1,rt8,(127141040,2105032),(81452379,3363600),rt0,rt1,(136816372,1951034),(148262329,1783414)] [rt3,rt3,rt3,rt3,rt3,rt3,rt564,rt564,rt2,rt0,rt564,rt327,rt327,rt327,(167808864,1560134),rt327,rt327,rt327,(167808864,1560134),rt327,rt327,(103209504,2623965),(140107494,1901459),(136816372,1951034),(148262329,1783414)],
quote90 11901 68485077700 6482555565 223780276 1143088 168389101 1553505 [rt3,rt1,rt3,rt0,rt1,rt820,rt0,rt2,rt1,(201437184,1273219),(124103501,2163370),rt1,rt1,rt2,rt0,rt0,rt1,rt2,rt25,(115714648,2324484),(75291612,3648951),rt810,(207654205,1234181),rt323,rt324] [rt94,rt94,rt94,rt94,rt94,rt94,rt565,rt565,rt2,rt0,rt565,rt167,rt167,rt167,rt821,rt167,rt167,rt167,rt821,rt167,rt167,rt812,rt813,rt323,rt324],
quote90 11901 88506968367 5595902137 144253066 1839013 0 0 [rt1,rt1,rt1,rt0,rt0,rt8,rt8,rt2,rt6,rt3,(118674619,2267636),rt3,rt0,rt6,rt0,rt2,rt0,rt1,rt2,(118052468,2279584),(73882997,3722075),rt0,(208538458,1229186),(135585747,1969571),(147420416,1793032)] [rt133,rt133,rt133,rt133,rt133,rt133,rt302,rt302,rt822,rt822,rt302,rt328,rt328,rt328,rt2,rt328,rt328,rt328,(152214360,1738270),rt328,rt328,(100937361,2689850),(137835351,1935685),(135585747,1969571),(147420416,1793032)],
quote90 11901 83628645115 5686795874 132504240 2015989 0 0 [rt0,rt2,rt1,rt5,rt0,rt2,rt0,(194448720,1331118),rt0,(182599153,1429290),(112497572,2398698),rt1,rt1,rt0,rt0,rt0,rt5,rt1,rt1,(111086543,2432352),(72280259,3809592),(180883886,1443500),(205903678,1244069),(135325175,1973497),(147242150,1795068)] [rt95,rt95,rt95,rt95,rt95,rt95,rt566,rt566,rt823,rt823,rt566,rt168,rt168,rt168,rt824,rt168,rt168,rt168,rt824,rt168,rt168,(99195880,2740348),(136093870,1961917),(135325175,1973497),(147242150,1795068)],
quote90 11901 93981934159 5351175738 165754379 1583602 0 0 [rt2,rt1,rt0,rt1,rt2,rt0,rt1,rt0,rt1,rt2,rt825,rt0,rt2,rt5,rt1,rt0,rt5,rt0,rt5,(125346088,2139505),(76816140,3576612),(186329815,1398382),(211297185,1213602),rt826,rt827] [rt96,rt96,rt96,rt96,rt96,rt96,rt231,rt231,rt2,rt3,rt231,rt169,rt169,rt169,rt828,rt169,rt169,rt169,rt828,rt169,rt169,(102760766,2636977),(139658756,1908218),rt826,rt827],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt2,rt2,rt1,rt0,rt0,rt84,rt3,rt452,rt5,rt329,rt232,rt1,rt2,rt5,rt1,rt2,rt1,rt2,rt2,rt330,rt829,(178020261,1467225),rt279,rt233,rt234] [rt7,rt7,rt7,rt7,rt7,rt7,rt51,rt51,rt2,rt131,rt51,rt67,rt67,rt67,rt331,rt67,rt67,rt67,rt331,rt67,rt67,rt830,rt235,rt233,rt234],
quote90 11901 102348402100 4604025142 217897260 1176320 0 0 [rt0,rt0,rt1,rt3,rt0,rt3,rt3,rt1,rt0,rt13,(175681040,1486605),rt8,rt13,rt3,rt3,rt0,rt1,rt0,rt6,(134190001,1990596),(88674270,3079469),(200567080,1280428),rt2,rt831,rt832] [rt134,rt134,rt134,rt134,rt134,rt134,rt303,rt303,rt2,rt3,rt303,rt209,rt209,rt209,(182687462,1428558),rt209,rt209,rt209,(182687462,1428558),rt209,(110050887,2457052),(104971744,2578191),(141869734,1874914),rt831,rt832],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt1,rt280,rt3,rt274,rt332,rt210,rt5,rt567,rt1,rt2,rt568,rt5,rt0,rt3,rt0,rt5,rt2,rt1,rt0,rt330,(69955767,3936520),(178093025,1466622),rt279,rt569,rt570] [rt7,rt7,rt7,rt7,rt7,rt7,rt135,rt135,rt236,rt236,rt135,rt170,rt170,rt170,rt833,rt170,rt170,rt170,rt833,rt170,rt170,rt830,rt235,rt569,rt570],
quote90 11901 96988257939 4441805392 199287100 1291033 0 0 [rt0,rt2,rt0,rt0,rt1,rt1,rt2,rt3,rt2,rt8,(156497550,1689343),rt0,rt6,rt3,rt2,rt3,rt0,rt3,rt2,(128632446,2076388),(83696791,3272036),rt2,(212540212,1206581),(137181267,1945538),(148511966,1780563)] [rt571,rt571,rt571,rt571,rt571,rt571,(83656642,3273673),(83656642,3273673),(209785783,1222140),rt0,(83656642,3273673),rt333,rt333,rt333,rt0,rt333,rt333,rt333,rt0,rt333,rt333,(103582355,2613153),(140480345,1895842),(137181267,1945538),(148511966,1780563)],
quote90 7525 116308955800 141387766 250671290 991188 0 0 [rt1,rt0,rt1,rt0,rt5,rt2,rt1,rt5,rt1,rt1,(203838817,1255733),rt1,rt0,rt0,rt1,rt0,rt1,rt1,rt3,(147510757,1792000),(95980277,2833590),(209338915,1224664),(219680713,1166246),(139178307,1915456),(149878210,1764956)] [rt115,rt115,rt115,rt115,rt115,rt115,rt572,rt572,rt0,rt1,rt572,rt171,rt171,rt171,rt834,rt171,rt171,rt171,rt834,rt171,rt171,(108301933,2498765),(145199923,1824750),(139178307,1915456),(149878210,1764956)],
quote90 11901 91056405874 5384591279 177067125 1475122 0 0 [rt6,rt0,rt6,rt1,rt1,rt0,rt1,rt1,rt1,rt0,rt8,rt2,rt8,rt2,rt3,rt1,rt3,rt6,rt30,(121996892,2203829),(79379258,3454994),(189407180,1372886),rt0,(136479325,1956111),(148031743,1786048)] [rt573,rt573,rt573,rt573,rt573,rt573,rt80,rt80,rt0,rt0,rt80,rt334,rt334,rt334,(163537802,1608922),rt334,rt334,rt334,(163537802,1608922),rt334,rt334,(101847468,2663460),(138821457,1920831),(136479325,1956111),(148031743,1786048)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt0,rt2,rt2,rt275,rt2,rt3,rt5,rt452,rt5,rt2,rt232,rt1,rt0,rt5,rt1,rt1,rt0,rt0,rt1,rt330,rt829,(178020261,1467225),rt1,rt233,rt234] [rt7,rt7,rt7,rt7,rt7,rt7,rt51,rt51,rt131,rt131,rt51,rt67,rt67,rt67,rt331,rt67,rt67,rt67,rt331,rt67,rt67,rt830,rt235,rt233,rt234],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt0,rt0,rt5,rt1,rt2,rt211,rt2,rt574,rt0,rt575,rt576,rt1,rt1,rt1,rt3,rt0,rt0,rt1,rt0,rt330,(69896684,3939746),(178022088,1467210),rt279,rt577,rt578] [rt7,rt7,rt7,rt7,rt7,rt7,rt136,rt136,rt237,rt237,rt136,rt172,rt172,rt172,rt835,rt172,rt172,rt172,rt835,rt172,rt172,rt830,rt235,rt577,rt578]]
private theorem success : checkAll pk1_26_18_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163302138835584,28743185862159900,26756612967960440,39427853537175112,22429267671964780,34574079866406700,35852904850640836,42089073890973112⟩,⟨10163299071217284,23167673215056916,22231161492398992,32227856327987844,19240113565732888,28911516497422856,29602115258673068,36265838882112256⟩,⟨10163297975684992,19460962149784108,16951470587599702,25039544018520180,15315003499599252,23260179323438496,21558568547936868,28294153628597460⟩,⟨10163297668384916,17298714360135402,16951470280299626,23158596401703708,15315003192299176,21412463708268832,21558568240636792,26727738186260036⟩,⟨10163296877629644,16789040948540812,16197228088220498,22056764069321936,14947023435550030,20677795089588948,20531437292077252,25496000856306440⟩,⟨6672933799283144,16789040439847796,15442986178203624,21398298170531276,12816594540911288,20179236357684632,19270513400919008,24445593029819572⟩,⟨2075696387577854,16120058506854344,12937256291901122,20081366755153632,11094274426746488,19298130630622620,16370234852899708,22486570618325876⟩,⟨2075691540786004,12748097253802636,12050486037810900,18366109279655472,9845617089362390,17328435366583122,16370230006107858,21018074900114688⟩,⟨9721144492,9550574756928610,10055526560472678,17242506296551660,7100396282521570,15276145319461940,14101887559373052,19695984854143696⟩,⟨9173654084,8378725738789844,10055526012982270,16360667744634384,7100395735031162,14272985380935904,14101887011882644,19009592000546464⟩,⟨8889082094,8378725454217854,10055525728410280,16360667460062394,7100395450459172,14272985096363914,14101886727310654,19009591715974472⟩,⟨5846790302,7177577729511496,5703903564193401,15456780463233060,5920630030125170,13244743678260604,11624527747528268,18306036559923184⟩,⟨4162576696,7177576045297890,5214530846718275,12392102729439468,5638693860990856,12955829329820850,10853220545132434,18170356013962428⟩]
private theorem credit : claim92 pk1_26_18_18_0 mn introIndices startCap (flat92 44111923852696672) qs92 = true := by decide +kernel
private theorem amount : price pk1_26_18_18_0 lg 44111923852696672 ≤ 82893335778445095 := by decide +kernel
theorem cert : Cert pk1_26_18_18_0 vx1 82893335778445095 := approve _ lg mn tickets _ success 44111923852696672 qs92 credit amount
theorem total : totalFee pk1_26_18_18_0 82893335778445095 ≤ 86329800857375543 := by decide +kernel
end pk1_26_18_18_0_v
namespace pk1_26_18_2_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![606934013800,97586973766,25228561730,534748284],
vx0,
vx0,
vx0,
![0,99916135697,0,372366447],
![2353278923316,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,11162016331,116449113206,2278000294],
![7961929583515,542859620376,0,0],
![36386577772170,119352129859,54039964812,0],
![0,563309597618,0,0],
vx27] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984978309,81563335900,14241182570,515609098]
  | some i => match i.val with
    | 1 => ![720380391037,55813559521,13372967290,223247268]
    | 3 => ![1434749259085,71754603473,20710816330,147170786]
    | 4 => ![1074197921100,68485859116,17007305410,156904459]
    | 5 => ![1094237573413,87053543832,17381665242,440708178]
    | 7 => ![987156799939,83445955739,15318047222,489926238]
    | 9 => ![1234870291909,93982718352,20522780725,396309578]
    | 10 => ![856901864939,81563293294,14241182570,515643658]
    | 12 => ![1882466478169,102349287209,23750809350,300193398]
    | 13 => ![860211695939,81563335900,14241182570,515609098]
    | 15 => ![1608518523452,96931560422,21700548182,337700798]
    | 16 => ![2281462259939,116309745414,28612885290,245451182]
    | 17 => ![1389307997924,91138780516,19448863182,391403978]
    | 18 => ![856901864939,81563293294,14241182570,515643658]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt3,rt1,rt5,rt1,rt0,rt206,rt3,rt562,rt2,rt836,rt563,rt2,rt2,rt0,rt1,rt0,rt1,rt0,rt2,(105757556,2559449),(68812865,4006940),rt1,rt753,rt137,rt97] [rt19,rt19,rt19,rt19,rt19,rt19,rt132,rt132,rt230,rt230,rt132,rt166,rt166,rt166,rt819,rt166,rt166,rt166,rt819,rt166,rt166,(106198993,2548921),rt335,rt137,rt97],
quote90 11901 71753820976 6356793214 250671290 991188 179238472 1457132 [rt1,rt1,rt1,rt2,rt1,rt6,rt2,rt0,rt2,rt2,(149548211,1768726),rt13,rt2,rt6,rt6,rt0,rt1,rt0,rt6,(125861253,2129611),(81893669,3345597),rt2,rt0,rt579,rt580] [rt138,rt138,rt138,rt138,rt138,rt138,(79941834,3428300),(79941834,3428300),rt2,rt2,(79941834,3428300),rt336,rt336,rt336,(168718012,1549748),rt336,rt336,rt336,(168718012,1549748),rt336,rt336,(111224917,2429051),(148238592,1783685),rt579,rt580],
quote90 11901 68485077700 6482555565 223780276 1143088 168389101 1553505 [rt0,rt2,rt0,rt2,rt1,rt820,rt0,rt2,rt0,(201437184,1273219),(124103501,2163370),rt3,rt0,rt0,rt0,rt1,rt2,rt3,rt5,(115714648,2324484),(75291612,3648951),rt5,(220440271,1161955),rt581,rt582] [rt94,rt94,rt94,rt94,rt94,rt94,rt565,rt565,rt0,(178206994,1465678),rt565,rt167,rt167,rt167,rt821,rt167,rt167,rt167,rt821,rt167,rt167,(108688266,2489551),(145701940,1817188),rt581,rt582],
quote90 11901 87052669736 5653671189 146877523 1799480 0 0 [rt1,rt0,rt0,rt1,rt0,rt8,rt3,rt0,rt13,rt3,(120054450,2241135),rt3,rt0,rt6,rt0,rt0,rt1,rt3,rt0,(116740291,2304786),(74241017,3702526),rt2,rt3,(144095018,1841393),(152710197,1732606)] [rt583,rt583,rt583,rt583,rt583,rt583,(64175779,4306949),(64175779,4306949),(172392740,1513848),(172392740,1513848),(64175779,4306949),rt337,rt337,rt337,(152951956,1729845),rt337,rt337,rt337,(152951956,1729845),rt337,rt337,(108944677,2483436),(145958351,1813325),(144095018,1841393),(152710197,1732606)],
quote90 11901 83445069613 5694301997 132504240 2015989 0 0 [rt0,rt2,rt1,rt1,rt0,rt2,rt5,rt0,rt3,rt2,(112497572,2398698),rt0,rt1,rt0,rt3,rt1,rt0,rt5,rt2,(111086543,2432352),(72280259,3809592),rt5,rt1,rt837,rt838] [rt95,rt95,rt95,rt95,rt95,rt95,rt566,rt566,rt823,rt823,rt566,rt168,rt168,rt168,rt824,rt168,rt168,rt168,rt824,rt168,rt168,(107531240,2517147),(144544914,1834616),rt837,rt838],
quote90 11901 93981934159 5351175738 165754379 1583602 0 0 [rt0,rt0,rt2,rt2,rt0,rt2,rt1,rt0,rt5,rt1,rt825,rt1,rt1,rt25,rt0,rt2,rt5,rt0,rt1,(125346088,2139505),(76816140,3576612),rt5,(224083250,1141377),(144513680,1835087),(152996618,1729334)] [rt96,rt96,rt96,rt96,rt96,rt96,rt231,rt231,rt2,rt2,rt231,rt169,rt169,rt169,rt828,rt169,rt169,rt169,rt828,rt169,rt169,(110219701,2453026),(148109800,1785157),(144513680,1835087),(152996618,1729334)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt0,rt1,rt1,rt1,rt0,rt84,rt2,rt452,rt0,rt329,rt232,rt1,rt0,rt1,rt1,rt0,rt1,rt0,rt1,rt330,rt829,rt1,rt224,rt173,rt174] [rt7,rt7,rt7,rt7,rt7,rt7,rt51,rt51,rt2,rt3,rt51,rt67,rt67,rt67,rt331,rt67,rt67,rt67,rt331,rt67,rt67,rt839,rt175,rt173,rt174],
quote90 11901 102348402100 4604025142 217897260 1176320 0 0 [rt2,rt0,rt3,rt2,rt1,rt3,rt2,rt2,rt0,rt3,rt0,rt13,rt8,rt13,rt13,rt0,rt1,rt1,rt3,(134190001,1990596),(88674270,3079469),rt0,rt1,(146441566,1806047),(154315551,1714268)] [rt134,rt134,rt134,rt134,rt134,rt134,rt303,rt303,rt0,rt1,rt303,rt209,rt209,rt209,rt0,rt209,rt209,rt209,rt0,rt209,(110050887,2457052),(113307104,2379390),(150320779,1759901),(146441566,1806047),(154315551,1714268)],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt3,rt280,rt0,rt274,rt332,rt210,rt1,rt567,rt0,rt2,rt568,rt5,rt2,rt0,rt1,rt25,rt0,rt1,rt0,rt330,(69955767,3936520),rt1,rt224,rt338,rt339] [rt7,rt7,rt7,rt7,rt7,rt7,rt135,rt135,rt236,rt236,rt135,rt170,rt170,rt170,rt833,rt170,rt170,rt170,rt833,rt170,rt170,rt840,rt175,rt338,rt339],
quote90 11901 96930776535 4444550895 199087527 1292686 0 0 [rt0,rt0,rt0,rt0,rt2,rt1,rt3,rt1,rt13,rt3,rt2,rt1,rt2,rt13,rt2,rt6,rt0,rt0,rt1,(128572848,2077533),(83658013,3273618),rt2,(225303735,1134483),rt137,(153757612,1720641)] [rt584,rt584,rt584,rt584,rt584,rt584,(83576750,3276933),(83576750,3276933),rt0,rt3,(83576750,3276933),rt340,rt340,rt340,rt2,rt340,rt340,rt340,rt0,rt340,rt340,(111902816,2412883),(148916490,1775942),rt137,(153757612,1720641)],
quote90 7525 116308955800 141387766 250671290 991188 0 0 [rt25,rt2,rt5,rt1,rt5,rt1,rt0,rt5,rt1,rt2,(203838817,1255733),rt3,rt2,rt2,rt1,rt5,rt0,rt1,rt2,(147510757,1792000),(95980277,2833590),rt5,(232466778,1094020),rt841,rt842] [rt115,rt115,rt115,rt115,rt115,rt115,rt572,rt572,rt5,rt5,rt572,rt171,rt171,rt171,rt834,rt171,rt171,rt171,rt834,rt171,rt171,(116637293,2306764),(153650968,1721860),rt841,rt842],
quote90 11901 91137991334 5381256657 178429866 1463831 0 0 [rt3,rt0,rt3,rt5,rt2,rt6,rt2,rt0,rt0,rt1,rt13,rt0,rt0,rt0,rt3,rt1,rt3,rt3,rt6,(122403847,2196013),(79644050,3442429),rt5,(222970382,1147663),(144973439,1828161),rt97] [rt585,rt585,rt585,rt585,rt585,rt585,(75307152,3648213),(75307152,3648213),(202294486,1266117),(202294486,1266117),(75307152,3648213),rt341,rt341,rt341,(164083329,1602690),rt341,rt341,rt341,(164083329,1602690),rt341,rt341,(110360566,2449666),(147374240,1793559),(144973439,1828161),rt97],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt2,rt0,rt0,rt275,rt2,rt84,rt0,rt0,rt5,rt3,rt232,rt1,rt3,rt1,rt1,rt25,rt0,rt0,rt1,rt330,rt829,rt5,rt224,rt173,rt174] [rt7,rt7,rt7,rt7,rt7,rt7,rt51,rt51,rt131,rt131,rt51,rt67,rt67,rt67,rt331,rt67,rt67,rt67,rt331,rt67,rt67,rt839,rt175,rt173,rt174],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt1,rt1,rt1,rt3,rt2,rt211,rt3,rt574,rt0,rt575,rt576,rt2,rt0,rt0,rt0,rt2,rt1,rt1,rt0,rt330,(69896684,3939746),rt1,rt224,rt342,rt343] [rt7,rt7,rt7,rt7,rt7,rt7,rt136,rt136,rt237,rt237,rt136,rt172,rt172,rt172,rt835,rt172,rt172,rt172,rt835,rt172,rt172,rt840,rt175,rt342,rt343]]
private theorem success : checkAll pk1_26_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163304493893232,28743188217217552,26756615323018088,39427855892232768,22429270027022436,34574082221464356,35852907205698492,42089076246030768⟩,⟨10163303776897056,23167677920736688,22231166198078772,32227861033667620,19240118271412664,28911521203102636,29602119964352844,36265843587792032⟩,⟨10163302691784786,19460966865883904,16951475303699502,25039548734619976,15315008215699050,23260184039538296,21558573264036664,28294158344697256⟩,⟨10163302492136258,17298719183886748,16951475104050974,23158601225455056,15315008016050522,21412468532020176,21558573064388136,26727743010011384⟩,⟨10163301739864456,16789045810775626,16197232950455314,22056768931556748,14947028297784846,20677799951823764,20531442154312064,25496005718541256⟩,⟨6672938675768964,16789045316333602,15442991054689434,21398303047017084,12816599417397098,20179241234170440,19270518277404820,24445597906305384⟩,⟨5490417726462391,15041177381726058,12937258742048684,20081369205301188,11094276876894098,19298133080770176,16370237303047268,22486573068473424⟩,⟨2075692035679640,12748097748696270,12050486532704578,18366109774549136,9845617584256058,17328435861476802,16370230501001530,21018075395008352⟩,⟨737155025237324,9306865594459100,10055526636627560,17242506372706534,6415351460293137,15502629627327218,14101887635527936,19695984930298572⟩,⟨737154179374932,8255366519244343,10055525790765168,16360667522417272,6415350614430745,14387625325387024,14101886789665544,19009591778329356⟩,⟨737153897676712,8255366237546123,10055525509066948,16360667240719052,6415350332732525,14387625043688804,14101886507967324,19009591496631136⟩,⟨7511685946,7177579394407140,5703905229089045,15456782128128704,5920631695020814,13244745343156248,11624529412423912,18306038224818824⟩,⟨6802437852,7177578685159046,5214533486579431,12392105369300624,5638696500852012,12955831969682006,10853223184993590,18170358653823584⟩]
private theorem credit : claim92 pk1_26_18_2_0 mn introIndices startCap (flat92 44111912328445064) qs92 = true := by decide +kernel
private theorem amount : price pk1_26_18_2_0 lg 44111912328445064 ≤ 84862089886893237 := by decide +kernel
theorem cert : Cert pk1_26_18_2_0 vx1 84862089886893237 := approve _ lg mn tickets _ success 44111912328445064 qs92 credit amount
theorem total : totalFee pk1_26_18_2_0 84862089886893237 ≤ 88298554965823685 := by decide +kernel
end pk1_26_18_2_0_v
namespace pk1_26_26_10_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![606934013800,97586973766,3556482841,534748284],
![0,0,16212630430,0],
![0,40629272753,0,0],
![0,0,0,605766587],
vx0,
![569129253180,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,241467942282,8269669366,1139282327],
![13323885555148,476230905633,161609019533,0],
![2597915923304,0,0,0],
![28814335587439,578271379213,0,0],
vx28] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984978309,81563293294,14241182568,515608665]
  | some i => match i.val with
    | 1 => ![720380428203,55813560425,13372967288,223247388]
    | 3 => ![1401789684100,71329313703,21349670354,148338548]
    | 4 => ![1101685588410,67255410387,16573527418,162084183]
    | 5 => ![1074685405939,87898972298,17860610168,501356145]
    | 7 => ![957996309939,84148071030,15921308228,508996325]
    | 9 => ![1232237976939,93878047008,20667468928,491041245]
    | 10 => ![856901864939,81563293294,14241182568,515626185]
    | 12 => ![1874161439329,100830339520,23176010268,449013685]
    | 13 => ![860211695939,81563293294,14241182568,515608546]
    | 15 => ![1617926939959,95550616768,21177938948,465789085]
    | 16 => ![2052043088950,130544534698,33865924408,437367265]
    | 17 => ![1374847155540,91003954564,19278079028,481704545]
    | 18 => ![856901864939,81563293294,14241182568,515626185]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt3,rt5,rt0,rt754,rt206,rt2,rt562,rt0,rt2,rt563,rt2,(156357616,1690942),rt1,rt2,rt0,rt0,(142106446,1871348),rt0,(90800163,3005816),(36143311,7749842),rt1,rt304,rt98,rt62] [rt19,rt19,rt19,rt19,rt19,rt19,rt132,rt132,rt230,rt230,rt132,rt344,rt344,rt344,(74462748,3690418),rt344,rt344,rt344,(74462748,3690418),rt344,rt344,rt843,rt453,rt98,rt62],
quote90 11901 71328527198 6373156060 202924386 1260898 177842994 1468694 [rt1,rt1,rt0,rt0,rt0,rt8,rt0,rt1,rt0,rt3,(147222194,1795296),rt6,rt0,rt8,rt8,rt1,rt0,rt0,rt8,(112654146,2394964),(48620591,5727247),rt2,rt0,(141083637,1886755),(150913399,1753131)] [rt238,rt238,rt238,rt238,rt238,rt238,rt586,rt586,rt2,rt1,rt586,rt454,rt454,rt454,(100168542,2712143),rt454,rt454,rt454,(100168542,2712143),rt454,(98635502,2756597),(144518740,1835011),(144518740,1835011),(141083637,1886755),(150913399,1753131)],
quote90 11901 67254629015 6529896120 202924386 1260898 164094268 1602565 [rt0,rt0,rt2,rt0,rt0,(184292036,1415264),rt2,rt2,rt1,rt1,(126043363,2126113),rt1,rt0,rt0,rt0,rt0,rt0,rt2,rt5,(99568822,2729533),(43125388,6474227),rt5,(213700773,1200025),(140190231,1900213),(150302189,1760113)] [rt587,rt587,rt587,rt587,rt587,rt587,(67377186,4096328),(67377186,4096328),rt0,rt0,(67377186,4096328),rt93,rt93,rt93,(88847280,3073475),rt93,rt93,rt93,(88847280,3073475),rt93,(87487507,3120585),(141247409,1884288),(141247409,1884288),(140190231,1900213),(150302189,1760113)],
quote90 11901 87898185025 5620084816 144253066 1839013 0 0 [rt0,rt0,rt1,rt2,rt1,rt3,rt2,rt0,rt2,rt6,(118674619,2267636),rt2,rt2,rt2,rt2,rt1,rt5,(162040936,1626021),rt1,(103095075,2627283),(41213443,6780639),rt0,rt1,(139879388,1904895),(150089531,1762542)] [rt133,rt133,rt133,rt133,rt133,rt133,rt302,rt302,rt2,rt822,rt302,rt455,rt455,rt455,(84908276,3222611),rt455,rt455,rt455,(84908276,3222611),rt455,(83608788,3275626),(141205045,1884926),(142128973,1871009),(139879388,1904895),(150089531,1762542)],
quote90 11901 84147287561 5665589375 128590086 2077201 0 0 [rt2,rt2,rt3,(265225954,940031),rt0,rt3,rt5,(190891700,1360587),rt0,rt3,(110439672,2447780),rt2,(169047798,1545981),rt1,rt0,rt0,rt0,(153639986,1721985),rt1,(97781920,2781348),(39076748,7156427),rt5,(213024898,1203843),rt345,rt346] [rt68,rt68,rt68,rt68,rt68,rt68,(59036145,4692477),(59036145,4692477),(158586355,1665483),(158586355,1665483),(59036145,4692477),rt456,rt456,rt456,(80506239,3402199),rt456,rt456,rt456,(80506239,3402199),rt456,(79274123,3459982),(140147100,1900862),(140800684,1891017),rt345,rt346],
quote90 11901 93877236894 5355363544 165401039 1587638 0 0 [rt2,rt3,rt1,rt2,rt2,rt2,rt0,rt3,rt1,rt2,(129793348,2056824),rt0,rt2,rt5,rt0,rt3,(273220113,911933),rt2,rt5,(110785100,2439541),(44098384,6326633),rt5,rt1,rt281,rt282] [rt46,rt46,rt46,rt46,rt46,rt46,(69381761,3971520),(69381761,3971520),(186377356,1397988),rt0,(69381761,3971520),rt347,rt347,rt347,(90851855,3004025),rt347,rt347,rt347,(90851855,3004025),rt347,rt347,rt844,rt845,rt281,rt282],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt1,rt1,rt0,rt0,rt2,rt84,rt2,rt0,rt1,rt329,rt232,rt1,rt2,rt5,(298335889,823657),rt1,rt1,rt3,rt2,rt846,(37225609,7521170),rt5,rt225,rt129,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt51,rt51,rt131,rt131,rt51,rt85,rt85,rt85,rt847,rt85,rt85,rt85,rt847,rt85,(75518759,3638173),rt348,rt176,rt129,rt130],
quote90 11901 100829549096 4670633598 212623876 1206108 0 0 [rt5,rt0,rt0,rt1,rt1,rt3,rt0,rt0,rt0,rt13,rt0,rt6,rt8,rt3,rt2,rt1,rt1,rt2,rt3,(117657816,2287164),(55852642,4967355),rt2,rt2,(142259419,1869044),(151717791,1743942)] [rt588,rt588,rt588,rt588,rt588,rt588,(93597980,2908884),(93597980,2908884),rt1,rt0,(93597980,2908884),rt457,rt457,rt457,(115068074,2337391),rt457,rt457,rt457,(115068074,2337391),rt457,(113307003,2379393),(145769658,1816168),(145769658,1816168),(142259419,1869044),(151717791,1743942)],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt0,rt280,rt1,rt1,rt332,rt210,rt1,rt567,rt0,(168057903,1557289),rt568,rt5,(161301865,1634463),rt0,rt1,rt5,rt2,rt3,rt2,rt846,(37286214,7508594),rt5,rt225,rt283,rt284] [rt7,rt7,rt7,rt7,rt7,rt7,rt135,rt135,rt236,rt236,rt135,rt85,rt85,rt85,(76817366,3576554),rt85,rt85,rt85,(76817366,3576554),rt85,(75641706,3632339),rt848,rt176,rt283,rt284],
quote90 11901 95549828326 4510509592 194292942 1332408 0 0 [rt0,rt0,rt2,rt0,rt1,rt2,rt3,rt0,rt6,rt2,rt2,rt2,rt0,rt8,rt0,rt13,rt0,(201151195,1275589),rt0,(112183647,2406185),(51160735,5436558),rt0,rt1,(141496612,1880534),(151195929,1749904)] [rt3,rt3,rt3,rt3,rt3,rt3,(83931675,3262453),(83931675,3262453),rt0,rt0,(83931675,3262453),rt458,rt458,rt458,(105401769,2567935),rt458,rt458,rt458,(105401769,2567935),rt458,(103788636,2607172),(144401116,1836783),(144401116,1836783),(141496612,1880534),(151195929,1749904)],
quote90 0 130543750966 0 202924386 1260898 0 0 [rt1,rt0,rt5,rt2,rt5,rt1,rt1,rt5,rt1,rt1,(187648346,1387458),rt0,rt3,rt0,rt1,rt5,rt1,rt2,rt0,rt2,(59109834,4686650),rt1,(231620355,1098802),(142788970,1861067),(152080076,1739804)] [rt1,rt1,rt1,rt1,rt1,rt1,(100308475,2708086),(100308475,2708086),rt1,rt5,(100308475,2708086),rt459,rt459,rt459,(121778569,2208022),rt459,rt459,rt459,(121778569,2208022),rt459,(119914796,2243817),(150066110,1762810),(153091517,1728250),(142788970,1861067),(152080076,1739804)],
quote90 11901 91003169657 5386767190 176863041 1476812 0 0 [rt30,rt2,rt6,rt2,rt2,rt6,rt1,rt0,rt1,rt1,rt6,rt2,rt8,rt0,rt0,rt0,rt8,rt6,rt13,(106978553,2530328),(46709704,5967249),rt0,(216503417,1184194),(140772966,1891435),rt62] [rt589,rt589,rt589,rt589,rt589,rt589,rt80,rt80,(200829059,1278258),rt0,rt80,rt460,rt460,rt460,(96231718,2826299),rt460,rt460,rt460,(96231718,2826299),rt460,(94758930,2869006),(143099842,1856384),(143099842,1856384),(140772966,1891435),rt62],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt0,rt1,rt2,rt1,rt0,rt84,rt5,rt452,rt0,rt2,rt232,rt25,(161039688,1637458),rt5,(298335889,823657),rt5,rt0,rt3,rt3,rt846,(37225609,7521170),rt1,rt225,rt129,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt51,rt51,rt131,rt131,rt51,rt85,rt85,rt85,rt847,rt85,rt85,rt85,rt847,rt85,(75518759,3638173),rt348,rt176,rt129,rt130],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt1,rt0,rt5,rt3,rt0,rt211,rt0,rt574,rt0,rt575,rt576,rt1,rt3,rt1,rt0,rt1,rt0,(146367753,1807158),rt2,rt846,(37227131,7520854),rt0,rt225,rt207,rt285] [rt7,rt7,rt7,rt7,rt7,rt7,rt136,rt136,rt237,rt237,rt136,rt85,rt85,rt85,(76695642,3582330),rt85,rt85,rt85,(76695642,3582330),rt85,(75521845,3638026),rt207,rt176,rt207,rt285]]
private theorem success : checkAll pk1_26_26_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163300760833804,28743184484158124,26756611589958664,39427852159173336,22429266293963004,34574078488404924,35852903472639060,42089072512971336⟩,⟨10163298710426552,23167672854266184,22231161131608264,32227855967197116,19240113204942176,28911516136632128,29602114897882340,36265838521321536⟩,⟨10163298296526410,19460962470625528,16951470908441124,25039544339361592,15315003820440682,23260179644279920,21558568868778288,28294153949438880⟩,⟨10163297940371442,17298714632121930,16951470552286156,23158596673690240,15315003464285714,21412463980255360,21558568512623320,26727738458246568⟩,⟨10163297314830784,16789041385741950,16197228525421642,22056764506523076,14947023872751178,20677795526790092,20531437729278392,25496001293507576⟩,⟨6672934064906319,16789040705471014,15442986443826848,21398298436154500,12816594806534490,20179236623307852,19270513666542220,24445593295442796⟩,⟨5490478555818263,15090259693881446,12937251227096050,20081361690348572,11057259830963760,19298125565817556,16370229788094636,22486565553520824⟩,⟨2123790272806321,12785413928356702,12010236626070956,18366105853741072,9872490279011668,17319546202461964,16370226580193452,21018071474200300⟩,⟨6563833380,9550571599617498,10032947046088070,17249967159334240,6258365197411111,15554526905627348,14101884402061930,19695981696832592⟩,⟨5264684028,8378721829819788,10032945746938718,16364441919909282,6258363898261759,14413892268046556,14101883102912578,19009588091576412⟩,⟨5124920978,8378721690056738,10032945607175658,16364441780146232,6258363758498709,14413892128283506,14101882963149528,19009587951813360⟩,⟨3033976898,7177574916698092,5703900751379997,15456777650419656,5920627217311766,13244740865447200,11624524934714864,18306033747109776⟩,⟨2324728804,7177574207449998,5214529008870383,12392100891591576,5638692023142964,12955827491972958,10853218707284542,18170354176114536⟩]
private theorem credit : claim92 pk1_26_26_10_0 mn introIndices startCap (flat92 44111909932206992) qs92 = true := by decide +kernel
private theorem amount : price pk1_26_26_10_0 lg 44111909932206992 ≤ 80293973310916478 := by decide +kernel
theorem cert : Cert pk1_26_26_10_0 vx1 80293973310916478 := approve _ lg mn tickets _ success 44111909932206992 qs92 credit amount
theorem total : totalFee pk1_26_26_10_0 80293973310916478 ≤ 83730438389846926 := by decide +kernel
end pk1_26_26_10_0_v
namespace pk1_26_26_18_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![606934013800,97586973766,3556482841,534748284],
![0,0,8647487819,0],
![0,74576428332,10553075362,0],
![0,0,0,467906491],
vx0,
![1494461502780,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,460340982577,3139425933,0],
![4389173412423,0,90281055724,2944708835],
![37979354455558,154570669154,67201558632,0],
![0,496674410291,0,0],
vx26] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984978309,81563316654,14241182256,515608993]
  | some i => match i.val with
    | 1 => ![720380380651,55813633368,13372966867,223247268]
    | 3 => ![1397865328237,71278692599,21425734107,148477524]
    | 4 => ![1046758386100,69754696789,17440318432,152661752]
    | 5 => ![1094742264939,86860508578,17369305147,419152930]
    | 7 => ![974645137939,83701610718,15576883587,469461898]
    | 9 => ![1234870291909,93982718352,20522781047,351532286]
    | 10 => ![856901864939,81563316654,14241182266,515650990]
    | 12 => ![1882466478169,102349183514,23750809039,300193398]
    | 13 => ![860211695939,81563316654,14241182256,515608993]
    | 15 => ![1504793795599,98208100164,22183644927,323800214]
    | 16 => ![2190864105529,122778244636,30733514584,227882026]
    | 17 => ![1314863947939,90907110516,19237612043,376214942]
    | 18 => ![856901864939,81563316654,14241182256,515650990]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt3,rt1,rt5,rt3,rt754,rt206,rt3,rt562,rt0,rt836,rt563,rt0,rt2,rt0,rt0,rt1,rt2,rt0,rt1,(98986280,2746425),(53087064,5233212),(160233130,1646671),rt451,rt127,rt114] [rt19,rt19,rt19,rt19,rt19,rt19,rt132,rt132,rt230,rt230,rt132,rt177,rt177,rt177,rt849,rt177,rt177,rt177,rt849,rt177,rt177,(88733158,3077429),rt300,rt127,rt114],
quote90 11901 71277890687 6375104261 202924386 1260898 177676845 1470070 [rt0,rt3,rt2,rt2,rt1,rt3,rt0,rt1,rt2,rt3,rt2,rt3,rt0,rt2,rt6,rt2,rt2,rt0,rt6,(121048656,2222040),(65492487,4214225),rt0,(212232887,1208317),(136778313,1951607),(148236291,1783712)] [rt590,rt590,rt590,rt590,rt590,rt590,(78550408,3494322),(78550408,3494322),rt0,rt2,(78550408,3494322),rt461,rt461,rt461,(134928162,1979477),rt461,rt461,rt461,(134928162,1979477),rt461,(98612509,2757264),(94248752,2886337),(140277217,1898902),(136778313,1951607),(148236291,1783712)],
quote90 11901 69753914440 6433738060 229477817 1110904 172676360 1511498 [rt3,rt1,rt2,rt0,rt0,rt0,rt0,rt2,rt1,rt0,(122167061,2200561),rt2,rt2,rt2,rt2,rt0,rt0,rt0,rt1,(110129709,2455172),(59063369,4690324),(167408480,1564707),(208102923,1231646),rt850,rt851] [rt99,rt99,rt99,rt99,rt99,rt99,rt591,rt591,rt2,rt0,rt591,rt178,rt178,rt178,rt852,rt178,rt178,rt178,rt852,rt178,rt178,(91519015,2980911),(137547480,1940021),rt850,rt851],
quote90 11901 86859718842 5661335770 146945252 1798459 0 0 [rt0,rt1,rt1,rt1,rt1,rt3,rt3,rt1,rt13,rt3,(120090059,2240451),rt13,rt1,rt3,rt1,rt1,rt2,rt3,rt2,(109935152,2459813),(58524456,4732943),(166761444,1572098),(208029334,1232062),(135645456,1968672),(147461265,1792565)] [rt592,rt592,rt592,rt592,rt592,rt592,(64194814,4305609),(64194814,4305609),rt3,rt0,(64194814,4305609),rt349,rt349,rt349,(120572568,2231184),rt349,rt349,rt349,(120572568,2231184),rt349,rt349,(91470376,2982596),(137498841,1940754),(135645456,1968672),(147461265,1792565)],
quote90 11901 83700788968 5683846022 130824826 2041287 0 0 [rt1,rt1,rt0,rt1,rt2,rt2,rt1,(192922538,1343762),rt1,rt0,(111614606,2419757),rt3,rt1,rt1,rt1,rt0,rt2,(221457197,1156211),rt1,(105024408,2576935),(56325357,4925640),(164121133,1602259),(206171902,1242554),(135287928,1974058),(147216668,1795359)] [rt100,rt100,rt100,rt100,rt100,rt100,rt593,rt593,rt853,rt853,rt593,rt179,rt179,rt179,rt854,rt179,rt179,rt179,rt854,rt179,rt179,(90242690,3025130),(136271155,1959247),(135287928,1974058),(147216668,1795359)],
quote90 11901 93981934159 5351175738 165754379 1583602 0 0 [rt1,rt1,rt2,rt2,rt2,rt0,rt0,rt2,rt1,rt0,rt825,rt1,rt2,rt5,rt2,rt2,rt1,rt1,rt5,(118574812,2269552),(61090339,4530026),(169842128,1536907),(211297185,1213602),rt826,rt827] [rt96,rt96,rt96,rt96,rt96,rt96,rt231,rt231,rt0,rt2,rt231,rt350,rt350,rt350,(125858821,2129658),rt350,rt350,rt350,(125858821,2129658),rt350,rt350,(93630291,2907764),(139658756,1908218),rt826,rt827],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt2,rt0,rt1,rt2,rt1,rt84,rt1,rt3,rt5,rt329,rt232,rt0,rt0,rt1,(324545826,731535),rt0,rt0,rt0,rt0,rt351,rt855,(161532574,1631828),rt279,rt233,rt234] [rt7,rt7,rt7,rt7,rt7,rt7,rt51,rt51,rt131,rt131,rt51,rt69,rt69,rt69,rt352,rt69,rt69,rt69,rt352,rt69,rt69,rt856,rt235,rt233,rt234],
quote90 11901 102348402100 4604025142 217897260 1176320 0 0 [rt1,rt5,rt3,rt0,rt2,rt3,rt0,rt1,rt0,rt6,(175681040,1486605),rt3,rt30,rt2,rt3,rt0,rt0,rt2,rt8,(127418725,2099698),(72948469,3773105),rt0,rt0,rt831,rt832] [rt134,rt134,rt134,rt134,rt134,rt134,rt303,rt303,rt1,rt2,rt303,rt462,rt462,rt462,(150289038,1760263),rt462,rt462,rt462,rt2,rt462,(109839036,2462105),(95841269,2837621),(141869734,1874914),rt831,rt832],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt0,rt1,rt0,rt274,rt332,rt210,rt5,rt567,rt0,rt2,rt568,rt25,rt0,rt0,rt2,rt5,rt0,rt2,rt0,rt351,(54229967,5121308),(161605337,1630997),rt279,rt569,rt570] [rt7,rt7,rt7,rt7,rt7,rt7,rt135,rt135,rt236,rt236,rt135,rt180,rt180,rt180,rt857,rt180,rt180,rt180,rt857,rt180,rt180,rt856,rt235,rt569,rt570],
quote90 11901 98207314230 4383579193 201985731 1268675 0 0 [rt1,rt2,rt0,rt0,rt1,rt0,rt3,rt2,rt13,rt3,(149028066,1774667),rt0,rt1,rt8,rt3,rt6,rt0,rt2,rt0,(123125124,2182160),(66032908,4180025),rt0,(213018287,1203880),(136866175,1950284),(148296400,1783025)] [rt594,rt594,rt594,rt594,rt594,rt594,(79663788,3441493),(79663788,3441493),rt0,rt0,(79663788,3441493),rt353,rt353,rt353,(136041542,1962706),rt353,rt353,rt353,(136041542,1962706),rt353,rt353,(94767869,2868746),(140796334,1891083),(136866175,1950284),(148296400,1783025)],
quote90 0 122777460037 0 202924386 1260898 0 0 [rt1,rt0,rt25,rt1,rt1,rt2,rt0,rt1,rt2,rt1,(197445168,1306293),rt1,rt0,rt2,rt1,rt5,rt1,rt1,rt2,(146549425,1804422),(78595537,3492181),(190859449,1360854),rt1,(138908598,1919518),(149693692,1767064)] [rt116,rt116,rt116,rt116,rt116,rt116,rt595,rt595,rt1,(283522298,875724),rt595,rt181,rt181,rt181,rt858,rt181,rt181,rt181,rt858,rt181,rt181,(100623944,2698938),(146652409,1802871),(138908598,1919518),(149693692,1767064)],
quote90 11901 90906325675 5390725469 176491783 1479888 0 0 [rt8,rt2,rt3,rt2,rt0,rt6,rt1,rt0,rt0,rt1,rt8,rt1,rt30,rt2,rt2,rt2,rt13,rt8,rt8,(115053802,2337731),(62555102,4421079),rt2,rt3,(136300756,1958801),(147909578,1787444)] [rt596,rt596,rt596,rt596,rt596,rt596,(72498785,3797660),(72498785,3797660),rt2,(194750486,1328618),(72498785,3797660),rt463,rt463,rt463,(128876539,2071700),rt463,rt463,rt463,(128876539,2071700),rt463,(94189668,2888384),(92750038,2938261),(138778503,1921478),(136300756,1958801),(147909578,1787444)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt2,rt2,rt0,rt1,rt0,rt84,rt5,rt452,rt0,rt329,rt232,rt5,rt2,rt5,rt5,rt5,rt0,rt2,rt0,rt351,rt855,(161532574,1631828),rt279,rt233,rt234] [rt7,rt7,rt7,rt7,rt7,rt7,rt51,rt51,rt131,rt131,rt51,rt69,rt69,rt69,rt352,rt69,rt69,rt69,rt352,rt69,rt69,rt856,rt235,rt233,rt234],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt0,rt0,rt5,rt0,rt0,rt211,rt0,rt574,rt2,rt575,rt576,rt0,rt0,rt2,rt1,rt3,rt1,rt0,rt0,rt351,(54170884,5127093),(161534400,1631807),rt279,rt577,rt578] [rt7,rt7,rt7,rt7,rt7,rt7,rt136,rt136,rt237,rt237,rt136,rt182,rt182,rt182,rt859,rt182,rt182,rt182,rt859,rt182,rt182,rt856,rt235,rt577,rt578]]
private theorem success : checkAll pk1_26_26_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163300044360496,28743183767684812,26756610873485352,39427851442700024,22429265577489692,34574077771931612,35852902756165748,42089071796498024⟩,⟨10163297131029388,23167671274869020,22231159552211096,32227854387799948,19240111625544992,28911514557234960,29602113318485172,36265836941924368⟩,⟨10163296819922778,19460960994021896,16951469431837488,25039542862757968,15315002343837038,23260178167676280,21558567392174656,28294152472835248⟩,⟨10163296309472230,17298713001222716,16951468921386940,23158595042791024,15315001833386490,21412462349356144,21558566881724104,26727736827347352⟩,⟨10163295624287864,16789039695199032,16197226834878718,22056762815980156,14947022182208250,20677793836247168,20531436038735472,25495999602964652⟩,⟨6672932546026941,16789039186591584,15442984924947412,21398296917275064,12816593287655078,20179235104428420,19270512147662796,24445591776563360⟩,⟨5490382149308872,15041178390403570,12937250966715474,20081361429967980,11094269101560906,19298125305436968,16370229527714058,22486565293140220⟩,⟨2075690343188723,12748096056205336,12050484840213634,18366108082058200,9845615891765130,17328434168985866,16370228808510588,21018073702517416⟩,⟨779624530294383,9292822864426870,10055525290160458,17242505026239430,8351398789467627,14862546881974532,14101886289060834,19695983583831472⟩,⟨779623983390383,8248258104745879,10055524743256458,16360666474908564,8351398242563627,14063632458689316,14101885742156834,19009590730820648⟩,⟨779623821488509,8248257942844005,10055524581354584,16360666313006690,8351398080661753,14063632296787442,14101885580254960,19009590568918776⟩,⟨6889274938,7177578771996132,5703904606678037,15456781505717696,5920631072609806,13244744720745240,11624528790012904,18306037602407816⟩,⟨4882145244,7177576764866438,5214531566286823,12392103449008016,5638694580559404,12955830049389398,10853221264700982,18170356733530976⟩]
private theorem credit : claim92 pk1_26_26_18_0 mn introIndices startCap (flat92 44111921608679824) qs92 = true := by decide +kernel
private theorem amount : price pk1_26_26_18_0 lg 44111921608679824 ≤ 81318405091000356 := by decide +kernel
theorem cert : Cert pk1_26_26_18_0 vx1 81318405091000356 := approve _ lg mn tickets _ success 44111921608679824 qs92 credit amount
theorem total : totalFee pk1_26_26_18_0 81318405091000356 ≤ 84754870169930804 := by decide +kernel
end pk1_26_26_18_0_v
namespace pk1_26_26_24_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![333826796545,76642631841,2243041425,498065172],
![0,0,10276947106,0],
![0,52188848077,0,0],
![0,0,0,516936234],
![0,0,9723046522,0],
![669266847556,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,566478066894,9430392446,1923823277],
![7192535695997,0,120925063742,0],
![35869087708264,87714903113,29355148559,0],
![0,488362381128,0,0],
![26838815956501,162799642594,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx20
  | some i => match i.val with
    | 1 => ![720380380892,55813633368,13372966868,223247495]
    | 3 => ![1388992434599,71164251829,21597716826,148791836]
    | 4 => ![1048628114098,69665670846,17410815267,152906172]
    | 5 => ![1264476174328,93547719437,15554623792,470108220]
    | 7 => vx20
    | 9 => ![1367713745998,95242611387,21089216118,455903880]
    | 10 => vx20
    | 12 => ![2369721877979,111749420765,24957826298,327527540]
    | 13 => vx20
    | 15 => ![2176429305699,104680751438,22025903337,382500920]
    | 16 => ![2584575028219,133518069890,31793465998,219100482]
    | 17 => ![2066526129958,106747804836,24018903712,366424860]
    | 18 => ![1264476174328,93547719437,15554623792,470108220]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt3,rt1,rt1,rt2,rt0,rt2,rt2,rt751,rt0,rt0,rt752,rt0,(174754060,1494285),rt2,rt2,rt1,rt1,(158826152,1662743),rt1,(101483364,2674018),(40395796,6919229),(206626894,1239984),rt451,rt127,rt114] [rt14,rt14,rt14,rt14,rt14,rt14,rt204,rt204,rt277,rt277,rt204,rt183,rt183,rt183,rt860,rt183,rt183,rt183,rt860,rt183,rt183,(114424881,2352731),rt300,rt127,rt114],
quote90 11901 71163399204 6379509231 250671290 991188 177301175 1473182 [rt0,rt0,rt0,rt0,rt1,rt6,rt2,rt1,rt3,rt6,(155641526,1699121),rt6,rt1,rt8,rt3,rt1,rt2,rt0,rt3,(124016926,2165033),(52638747,5277108),rt6,(212411108,1207310),(136751899,1952005),(148218220,1783918)] [rt239,rt239,rt239,rt239,rt239,rt239,rt597,rt597,(165424574,1587369),rt2,rt597,rt212,rt212,rt212,rt861,rt212,rt212,rt212,rt861,rt212,(106787045,2534896),(119274229,2256120),(140395013,1897128),(136751899,1952005),(148218220,1783918)],
quote90 11901 69664889316 6437163232 229089618 1113097 172384249 1513918 [rt3,rt0,rt0,rt0,rt0,rt755,rt0,rt1,rt0,rt3,(131621450,2029287),rt0,rt0,rt3,rt0,rt1,rt0,rt2,rt25,(112545963,2397544),(46406335,6006663),rt1,rt1,rt862,rt863] [rt81,rt81,rt81,rt81,rt81,rt81,rt598,rt598,rt864,rt864,rt598,rt213,rt213,rt213,rt865,rt213,rt213,rt213,rt865,rt213,(94143491,2889984),(117421006,2291712),(137527272,1940326),rt862,rt863],
quote90 11901 93546918820 5395700367 142702900 1862363 0 0 [rt0,rt0,rt0,rt1,rt2,rt8,rt2,rt3,rt2,rt13,rt78,rt8,rt0,rt6,rt0,rt0,rt0,rt2,rt2,rt240,rt241,rt0,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt86,rt86,rt86,rt101,rt86,rt86,rt86,rt101,rt86,rt242,rt6,rt50,rt26,rt27],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt2,rt1,rt0,rt5,rt0,rt0,rt5,rt3,rt0,rt2,rt78,rt0,rt286,rt0,rt5,rt0,rt0,rt354,rt1,rt240,rt241,rt1,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt31,rt31,rt31,rt101,rt31,rt31,rt31,rt101,rt31,rt242,rt6,rt50,rt26,rt27],
quote90 11901 95241779009 5300782960 183585717 1421116 0 0 [rt2,rt0,rt2,rt1,rt2,rt3,rt2,rt1,rt1,rt0,(120080479,2240635),rt3,rt2,rt5,rt2,rt0,rt5,rt0,rt25,(118718439,2266794),(43411836,6430180),(210248052,1219529),(210407017,1218631),(135251795,1974602),(147191947,1795641)] [rt243,rt243,rt243,rt243,rt243,rt243,rt599,rt599,rt866,rt866,rt599,rt30,rt30,rt30,rt867,rt30,rt30,rt30,rt867,rt30,(88068619,3100452),(115679880,2325152),(139070392,1917081),(135251795,1974602),(147191947,1795641)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt0,rt0,rt3,rt2,rt87,rt2,rt0,rt5,rt0,rt78,rt1,rt286,rt5,rt5,rt2,rt0,rt354,rt1,rt240,rt241,rt1,rt1,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt31,rt31,rt31,rt101,rt31,rt31,rt31,rt101,rt31,rt242,rt6,rt50,rt26,rt27],
quote90 11901 111748588660 4191785178 228970809 1113768 0 0 [rt0,rt2,rt0,rt2,rt0,rt6,rt0,rt0,rt2,rt3,rt3,rt2,rt2,rt2,rt6,rt0,rt0,rt2,rt3,(129317371,2063994),rt60,rt3,rt0,(138234761,1929668),(149232697,1772330)] [rt756,rt756,rt756,rt2,rt756,rt756,(101989914,2659329),(101989914,2659329),rt0,(202786428,1262041),(101989914,2659329),rt464,rt464,rt464,(127237645,2103176),rt464,rt464,rt464,(127237645,2103176),rt464,(125290323,2140576),(120258140,2237223),(141720125,1877167),(138234761,1929668),(149232697,1772330)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt5,rt0,rt5,rt117,rt87,rt5,rt0,rt0,rt0,rt78,rt5,rt286,rt2,rt3,rt5,rt3,rt354,rt1,rt240,rt241,rt600,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt31,rt31,rt31,rt101,rt31,rt31,rt31,rt101,rt31,rt242,rt6,rt50,rt26,rt27],
quote90 11901 104679952461 4074424382 170456489 1529890 0 0 [rt0,rt1,rt3,rt1,rt0,rt0,rt2,rt1,rt2,rt8,(177152864,1474411),rt0,rt2,rt3,rt2,rt2,rt1,rt2,rt2,(121284707,2217507),(58220224,4758425),rt0,(211377678,1213148),(137659331,1938336),rt2] [rt601,rt601,rt601,rt601,rt601,rt601,rt13,rt13,rt0,rt2,rt13,rt465,rt465,rt465,(119945787,2243222),rt465,rt465,rt465,(119945787,2243222),rt465,(118110064,2278478),(118297613,2274876),(139711958,1907417),(137659331,1938336),rt2],
quote90 0 133517243611 0 250671290 991188 0 0 [rt5,rt0,rt5,rt1,rt1,rt2,rt0,rt5,rt3,rt0,rt1,rt2,rt5,rt6,rt2,rt0,rt1,rt1,rt3,(148045151,1785895),(65693778,4201140),rt1,(221499504,1155972),rt868,rt869] [rt139,rt139,rt139,rt139,rt139,rt139,rt602,rt602,(218902025,1170644),rt1,rt602,rt214,rt214,rt214,rt870,rt214,rt214,rt214,rt870,rt214,(133271495,2004432),(126295803,2121265),(146402070,1806641),rt868,rt869],
quote90 11901 106747010606 4743273134 202924386 1260898 0 0 [rt3,rt6,rt6,rt0,rt1,rt0,rt0,rt6,rt2,rt0,rt6,rt2,rt6,rt0,rt2,rt1,rt3,rt6,rt6,(126744982,2112638),(56207785,4936015),rt0,rt1,(137332151,1943265),rt114] [rt603,rt603,rt603,rt603,rt603,rt603,(90552013,3014413),(90552013,3014413),rt0,(180044462,1450455),(90552013,3014413),rt466,rt466,rt466,(115799744,2322850),rt466,rt466,rt466,(115799744,2322850),rt466,(114027474,2362209),(118870923,2263865),(141077027,1886854),(137332151,1943265),rt114],
quote90 11901 93546918820 5610941977 142702900 1862363 0 0 [rt0,rt2,rt1,rt1,rt3,rt0,rt5,rt2,rt0,rt757,rt78,rt25,rt286,rt5,rt25,rt1,rt0,rt2,rt1,rt240,rt241,rt600,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt86,rt86,rt86,rt101,rt86,rt86,rt86,rt101,rt86,rt242,rt6,rt50,rt26,rt27],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt2,rt3,rt1,rt3,rt2,rt0,rt278,rt1,rt0,rt78,rt1,rt286,rt0,rt0,rt2,rt2,rt2,rt2,rt240,rt241,rt600,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt31,rt31,rt31,rt101,rt31,rt31,rt31,rt101,rt31,rt242,rt6,rt50,rt26,rt27]]
private theorem success : checkAll pk1_26_26_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164920928096852,35744804651421172,33758231757221708,46429472326436384,29430886461226056,41575698655667976,42854523639902104,49090692680234384⟩,⟨17164912255890620,30169286399730252,29232774677072332,39229469512661184,26241726750406228,35913129682096196,36603728443346400,43267452066785600⟩,⟨17164911274054968,26462575448154088,23953083885969680,32041157316890152,22316616797969232,30261792621808476,28560181846306844,35295766926967404⟩,⟨16891728046931598,24300327372269168,23953083292433392,30160209413837476,22316616204432944,28414076720402600,28560181252770556,33729351198393780⟩,⟨15925351584566300,23771136510363108,23168483069344896,29056204560260868,21887127213928052,27678009907720596,27530877783016184,32497454597946392⟩,⟨10793286432099286,23443121174434376,22263091153368216,28395570573644296,18363260003688540,27071347045052232,26240496003535096,31446375716206180⟩,⟨9364603478789524,19637205327074336,18985996078684332,26980577019548700,14892884266673204,25744972698303744,22812471945257164,29439704808646064⟩,⟨6152737689904550,17170818438773328,17999319753223294,25061127551910412,14892879640314704,23139454998616700,22812467318898664,27848546371264120⟩,⟨10452976876,10888429612738988,15630002508782872,23483064897506324,8896335991504241,19784755151266352,20151905404747060,26248330655832648⟩,⟨9573949424,9552426382820480,15630001629755420,22519498081212192,8896335112476789,18448751921347848,20151904525719608,25500302138635184⟩,⟨9445235448,9552426254106504,15630001501041444,22519497952498216,8896334983762813,18448751792633872,20151904397005632,25500302009921208⟩,⟨8177151896,8183022576359619,7925403652336893,21531841598716320,8736276638094380,17079348114886984,16661672113279376,24733572412713396⟩,⟨8073919692,8183022473127415,7925403549104689,16108417948312416,8320263751007772,16655713462201098,16245659226192770,24581108937386092⟩]
private theorem credit : claim92 pk1_26_26_24_0 mn introIndices startCap (flat92 51113543697191520) qs92 = true := by decide +kernel
private theorem amount : price pk1_26_26_24_0 lg 51113543697191520 ≤ 88708379395433160 := by decide +kernel
theorem cert : Cert pk1_26_26_24_0 vx1 88708379395433160 := approve _ lg mn tickets _ success 51113543697191520 qs92 credit amount
theorem total : totalFee pk1_26_26_24_0 88708379395433160 ≤ 92144844474363608 := by decide +kernel
end pk1_26_26_24_0_v
namespace pk1_26_26_2_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![606934013800,97586973766,16469822818,534748284],
vx0,
vx0,
![0,0,0,467906491],
![0,0,6287223203,0],
![1494461502780,74576428332,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,600749222151,531703865,1890668906],
![9745005403975,0,130623210931,0],
![5285265865707,97927478935,41805678933,0],
![30177053506539,563346370463,0,0],
vx27] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984978309,81563346019,14241182568,515609222]
  | some i => match i.val with
    | 1 => ![720380380651,55813559280,13372967288,223247268]
    | 3 => ![1401789684100,71329346523,21349670309,148338548]
    | 4 => ![1046758386100,69754696789,17440318508,152661752]
    | 5 => ![1102744796149,87717972650,17173275261,459295562]
    | 7 => ![974645137939,84367039973,15576883521,489955562]
    | 9 => ![1244894483939,92664156312,19971806989,416993522]
    | 10 => ![856901864939,81563293294,14241182568,515650990]
    | 12 => ![1725222640339,104127622903,24398945688,320521102]
    | 13 => ![860211695939,81563346019,14241182568,515609222]
    | 15 => ![1524415642339,97632279209,21896470161,368582842]
    | 16 => ![2190864105529,122778244636,30733514848,227882026]
    | 17 => ![1325291329124,92604039548,19946669848,414590362]
    | 18 => ![856901864939,81563293294,14241182568,515650990]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt3,rt0,rt5,(220873555,1159508),rt2,rt206,rt2,rt562,rt0,rt836,rt563,rt2,rt1,rt2,rt1,rt2,rt0,rt3,rt2,(98986280,2746425),(53087064,5233212),rt1,rt1,rt137,rt97] [rt19,rt19,rt19,rt19,rt19,rt19,rt132,rt132,rt230,rt230,rt132,rt177,rt177,rt177,rt849,rt177,rt177,rt177,rt849,rt177,rt177,(114578641,2349064),rt335,rt137,rt97],
quote90 11901 71328527198 6373156060 250671290 991188 177842994 1468694 [rt0,rt3,rt2,rt3,rt2,rt3,rt1,rt1,rt0,rt3,(147222194,1795296),rt6,rt1,rt6,rt6,rt1,rt0,rt0,rt6,(120840263,2226043),(65564344,4209199),rt0,rt0,(145241060,1824130),(153494244,1723650)] [rt238,rt238,rt238,rt238,rt238,rt238,rt586,rt586,rt0,rt0,rt586,rt467,rt467,rt467,rt3,rt467,rt467,rt467,(135076202,1977247),rt467,(98720705,2754126),(119885477,2244380),(148676163,1778687),(145241060,1824130),(153494244,1723650)],
quote90 11901 69753914440 6433738060 170456489 1529890 172676360 1511498 [rt1,rt0,rt1,rt1,rt1,(175706979,1486390),rt0,rt2,rt2,(198294074,1299260),(122167061,2200561),rt2,rt0,rt2,rt0,rt0,rt0,rt0,rt1,(110129709,2455172),(59063369,4690324),(279075298,891354),rt1,rt287,rt288] [rt99,rt99,rt99,rt99,rt99,rt99,rt591,rt591,rt2,rt0,rt591,rt178,rt178,rt178,rt852,rt178,rt178,rt178,rt852,rt178,rt178,(117364498,2292797),rt758,rt287,rt288],
quote90 11901 87717171373 5627275214 148019432 1786189 0 0 [rt1,rt0,rt3,rt1,rt2,rt13,rt3,rt0,rt6,rt2,(120654819,2229604),rt6,rt0,rt6,rt1,rt2,rt0,rt1,rt1,(109398083,2472622),(58670992,4721355),rt1,rt1,rt871,rt872] [rt140,rt140,rt140,rt140,rt140,rt140,(64496709,4284349),(64496709,4284349),rt0,rt0,(64496709,4284349),rt355,rt355,rt355,(120874463,2225386),rt355,rt355,rt355,(120874463,2225386),rt355,rt355,(117181592,2296310),(145815618,1815475),rt871,rt872],
quote90 11901 84366233679 5656637002 130824826 2041287 0 0 [rt2,rt1,rt2,rt5,rt0,(152335879,1736882),rt1,(192922538,1343762),rt0,rt2,(111614606,2419757),rt0,rt1,rt0,rt0,rt0,rt0,(221457197,1156211),rt2,(105024408,2576935),(56325357,4925640),rt5,(218957968,1170328),rt873,rt874] [rt100,rt100,rt100,rt100,rt100,rt100,rt593,rt593,rt853,rt853,rt593,rt179,rt179,rt179,rt854,rt179,rt179,rt179,rt854,rt179,rt179,(116088173,2317310),(144722199,1831946),rt873,rt874],
quote90 11901 92663368430 5403917304 167099905 1568232 0 0 [rt3,rt1,rt2,rt0,rt0,rt6,rt0,rt2,rt5,rt0,(130686542,2043370),rt2,rt2,rt1,rt2,rt0,rt5,rt0,rt1,(117065295,2298544),(61273891,4515511),rt5,(222266637,1151639),(144543521,1834637),(153017034,1729101)] [rt604,rt604,rt604,rt604,rt604,rt604,(69859223,3941792),(69859223,3941792),rt2,rt0,(69859223,3941792),rt356,rt356,rt356,(126236977,2122395),rt356,rt356,rt356,(126236977,2122395),rt356,rt356,(118690231,2267336),(147732421,1789467),(144543521,1834637),(153017034,1729101)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt0,rt1,rt1,rt1,rt1,rt84,rt0,rt452,rt0,rt329,rt232,rt3,rt1,rt5,(324545826,731535),rt1,rt2,rt3,rt2,rt351,rt855,rt5,rt224,rt173,rt174] [rt7,rt7,rt7,rt7,rt7,rt7,rt51,rt51,rt3,rt131,rt51,rt69,rt69,rt69,rt352,rt69,rt69,rt69,rt352,rt69,rt69,rt875,rt175,rt173,rt174],
quote90 11901 104126735954 4526037298 223843465 1142731 0 0 [rt1,rt1,rt0,rt2,rt2,rt8,rt2,rt1,rt1,rt3,rt2,rt30,rt13,rt2,rt2,rt0,rt2,rt0,rt2,(129194441,2065846),(70069180,3930327),rt0,rt1,(145973453,1813098),(153995299,1717926)] [rt605,rt605,rt605,rt605,rt605,rt605,(87979349,3103545),(87979349,3103545),rt0,rt0,(87979349,3103545),rt468,rt468,rt468,(144357103,1837446),rt468,rt468,rt468,(144357103,1837446),rt468,(105503669,2565505),(122130681,2201259),(150764708,1754830),(145973453,1813098),(153995299,1717926)],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt1,rt280,rt2,rt1,rt1,rt210,rt5,rt567,rt0,(168057903,1557289),rt568,rt25,rt2,rt0,rt2,rt1,rt2,rt1,rt0,rt351,(54229967,5121308),rt1,rt224,rt338,rt339] [rt7,rt7,rt7,rt7,rt7,rt7,rt135,rt135,rt236,rt236,rt135,rt180,rt180,rt180,rt857,rt180,rt180,rt180,rt857,rt180,rt180,rt6,rt175,rt338,rt339],
quote90 11901 97631489027 4411082527 200884972 1277794 0 0 [rt2,rt0,rt1,rt2,rt1,rt1,rt2,rt3,rt6,rt6,(150412811,1758849),rt0,rt0,rt8,rt1,rt6,rt0,rt0,rt0,(122338343,2197271),(66392203,4157655),rt3,(225506762,1133336),(145375653,1822103),(153586323,1722598)] [rt759,rt759,rt759,rt759,rt759,rt3,rt93,rt93,rt1,rt0,rt93,rt469,rt469,rt469,(136781765,1951555),rt469,rt469,rt469,(136781765,1951555),rt469,(99967218,2717981),(120416657,2234178),(149050683,1774409),(145375653,1822103),(153586323,1722598)],
quote90 0 122777460037 0 281958779 881219 0 0 [rt25,rt5,rt1,rt0,rt1,rt0,rt0,rt25,rt0,rt0,(197445168,1306293),rt0,rt3,rt1,rt0,rt5,rt0,rt2,rt2,(146549425,1804422),(78595537,3492181),rt5,(233708250,1087008),rt876,rt877] [rt116,rt116,rt116,rt116,rt116,rt116,rt595,rt595,rt5,rt1,rt595,rt181,rt181,rt181,rt858,rt181,rt181,rt181,rt858,rt181,rt181,(126469427,2117930),(155103454,1705268),rt876,rt877],
quote90 11901 92603210646 5321369116 177891450 1468292 0 0 [rt3,rt2,rt6,rt1,rt0,rt3,rt0,rt0,rt0,rt2,rt8,rt1,rt6,rt0,rt8,rt1,rt6,rt8,rt3,(116996425,2299867),(62746041,4407633),rt0,(223239048,1146146),(144782862,1831032),(153180775,1727231)] [rt606,rt606,rt606,rt606,rt606,rt606,(72892157,3776180),(72892157,3776180),rt2,rt2,(72892157,3776180),rt357,rt357,rt357,(129269911,2064709),rt357,rt357,rt357,(129269911,2064709),rt357,rt357,(118775918,2265690),(147715204,1789664),(144782862,1831032),(153180775,1727231)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt1,rt2,rt0,rt275,rt1,rt84,rt5,rt2,rt1,rt329,rt232,rt5,rt1,rt1,rt1,rt5,rt0,rt2,rt0,rt351,rt855,rt5,rt224,rt173,rt174] [rt7,rt7,rt7,rt7,rt7,rt7,rt51,rt51,rt131,rt131,rt51,rt69,rt69,rt69,rt352,rt69,rt69,rt69,rt352,rt69,rt69,rt875,rt175,rt173,rt174],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt2,rt0,(290636320,850719),rt1,rt2,rt211,rt0,rt574,rt2,rt575,rt576,rt1,rt0,rt0,rt1,rt0,rt1,rt1,rt2,rt351,(54170884,5127093),rt1,rt1,rt342,rt343] [rt7,rt7,rt7,rt7,rt7,rt7,rt136,rt136,rt237,rt237,rt136,rt182,rt182,rt182,rt859,rt182,rt182,rt182,rt859,rt182,rt182,rt6,rt175,rt342,rt343]]
private theorem success : checkAll pk1_26_26_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163311610333864,28743195333658184,26756622439458720,39427863008673400,22429277143463068,34574089337904988,35852914322139124,42089083362471400⟩,⟨10163305823362928,23167679967202560,22231168244544644,32227863080133492,19240120317878536,28911523249568508,29602122010818716,36265845634257904⟩,⟨10163305491942434,19460969666041552,16951478103857150,25039551534777624,15315011015856698,23260186839695944,21558576064194312,28294161144854904⟩,⟨10163305268824642,17298721960575132,16951477880739358,23158604002143440,15315010792738906,21412471308708560,21558575841076520,26727745786699768⟩,⟨10163304593153784,16789048664064954,16197235803744642,22056771784846076,14947031151074174,20677802805113092,20531445007601392,25496008571830584⟩,⟨6672941469323864,16789048109888502,15442993848244334,21398305840571984,12816602210952004,20179244027725340,19270521070959720,24445600699860284⟩,⟨5490393061293900,15041189302388564,12937261878700496,20081372341953000,11094280013545890,19298136217421988,16370240439699080,22486576205125240⟩,⟨2399007067287686,12748100696107958,11969661459067190,18366112721960840,9845620531667758,17328438808888496,16370233448413230,21018078342420048⟩,⟨12617625260,9550577653409378,10055529456953452,17242509193032426,6173205816567417,15582689694951806,14101890455853828,19695987750624464⟩,⟨11933474952,8378728498610712,10055528772803144,16360670504455248,6173205132417109,14428151111613230,14101889771703520,19009594760367332⟩,⟨11763046408,8378728328182168,10055528602374600,16360670334026704,6173204961988565,14428150941184686,14101889601274976,19009594589938788⟩,⟨8626616766,7177580509337960,5703906344019865,15456783243059524,5920632809951634,13244746458087068,11624530527354732,18306039339749648⟩,⟨7917368672,7177579800089866,5214534601510251,12392106484231444,5638697615782832,12955833084612826,10853224299924410,18170359768754404⟩]
private theorem credit : claim92 pk1_26_26_2_0 mn introIndices startCap (flat92 44111919248649552) qs92 = true := by decide +kernel
private theorem amount : price pk1_26_26_2_0 lg 44111919248649552 ≤ 83209328527678660 := by decide +kernel
theorem cert : Cert pk1_26_26_2_0 vx1 83209328527678660 := approve _ lg mn tickets _ success 44111919248649552 qs92 credit amount
theorem total : totalFee pk1_26_26_2_0 83209328527678660 ≤ 86645793606609108 := by decide +kernel
end pk1_26_26_2_0_v
namespace pk1_26_26_8_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![333826796545,76642631841,22243035052,498065172],
vx0,
![0,52188848077,0,516936234],
vx0,
vx0,
![669266847556,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,723298133209,165979320606,509244035],
![13090114248146,0,0,800903169],
![31413786104425,0,0,0],
![0,419785642691,0,0],
vx29] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx30
  | some i => match i.val with
    | 1 => ![720380380892,55813834746,13372967290,223247495]
    | 3 => ![1388992434599,70934772855,21597716826,157434973]
    | 4 => ![1048628114099,69665670846,17410815460,179718953]
    | 5 => ![1264476174328,93547719437,15554624105,470108333]
    | 7 => vx30
    | 9 => ![1367713745998,95242638125,21089215625,463348533]
    | 10 => vx30
    | 12 => ![2467376938438,109499192634,24225349100,391353013]
    | 13 => ![1264476174328,93416145112,15554623793,470108333]
    | 15 => ![2184910219438,104315374992,21868706963,409845373]
    | 16 => ![2584575028219,130639187352,31793465580,383679253]
    | 17 => ![2075385380138,106260164772,23751536760,417016893]
    | 18 => ![1264476174328,93547719437,15554624105,470108333]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt3,rt2,rt2,rt0,rt0,rt3,rt1,rt751,rt1,rt0,rt752,rt0,(174754060,1494285),rt2,rt1,rt0,rt0,(158826152,1662743),rt1,(101483364,2674018),(40395796,6919229),rt5,rt0,rt98,rt62] [rt14,rt14,rt14,rt14,rt14,rt14,rt204,rt204,rt277,rt277,rt204,rt183,rt183,rt183,rt860,rt183,rt183,rt183,rt860,rt183,rt183,(138680750,1922950),rt453,rt98,rt62],
quote90 11901 70933987900 6388335653 250671290 991188 176548428 1479419 [rt0,rt0,rt2,rt1,rt1,rt13,rt0,rt2,rt1,rt6,(155641526,1699121),rt6,rt2,rt6,rt6,rt0,rt1,rt0,rt3,(124016926,2165033),(52638747,5277108),rt1,rt0,(141045540,1887329),(150887335,1753429)] [rt239,rt239,rt239,rt239,rt239,rt239,rt597,rt597,(165424574,1587369),(165424574,1587369),rt597,rt212,rt212,rt212,rt861,rt212,rt212,rt212,rt861,rt212,(106787045,2534896),(144688635,1832452),(144688635,1832452),(141045540,1887329),(150887335,1753429)],
quote90 11901 69664889316 6437163232 170456489 1529890 172384249 1513918 [rt3,rt2,rt2,rt2,rt2,rt755,rt1,(227503775,1122055),rt2,rt1,(131621450,2029287),rt1,rt0,rt2,rt2,rt1,rt0,rt0,rt5,(112545963,2397544),(46406335,6006663),rt5,(214568429,1195124),rt607,rt608] [rt81,rt81,rt81,rt81,rt81,rt81,rt598,rt598,rt864,rt864,rt598,rt213,rt213,rt213,rt865,rt213,rt213,rt213,rt865,rt213,(94143491,2889984),(141656757,1878122),(141820894,1875649),rt607,rt608],
quote90 11901 93546918820 5395700367 142702900 1862363 0 0 [rt1,rt0,rt1,rt0,rt0,rt6,rt6,rt278,rt6,rt8,rt78,rt13,rt2,rt6,rt2,rt1,rt2,rt354,rt1,rt240,rt241,rt1,rt112,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt86,rt86,rt86,rt101,rt86,rt86,rt86,rt101,rt86,rt242,rt15,rt141,rt15,rt28],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt2,rt0,rt2,rt1,rt1,rt2,rt25,rt0,rt2,rt0,rt78,rt2,rt286,rt0,rt1,rt0,rt0,rt354,rt2,rt240,rt241,rt1,rt112,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt31,rt31,rt31,rt101,rt31,rt31,rt31,rt101,rt31,rt242,rt15,rt141,rt15,rt28],
quote90 11901 95241779009 5300782960 183585717 1421116 0 0 [rt2,rt2,rt0,rt1,rt1,rt1,rt2,rt0,rt1,rt0,(120080479,2240635),rt5,rt0,rt1,rt2,rt2,rt5,rt0,rt5,(118718439,2266794),(43411836,6430180),rt5,(216903096,1181936),(139545436,1909925),(149861062,1765152)] [rt243,rt243,rt243,rt243,rt243,rt243,rt599,rt599,rt866,rt866,rt599,rt30,rt30,rt30,rt867,rt30,rt30,rt30,rt867,rt30,(88068619,3100452),(140174086,1900456),(143364013,1852405),(139545436,1909925),(149861062,1765152)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt0,rt0,rt1,rt0,rt87,rt1,rt3,rt5,rt0,rt78,rt0,rt286,rt25,rt1,rt1,rt2,rt2,rt1,rt240,rt241,rt5,rt112,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt31,rt31,rt31,rt101,rt31,rt31,rt31,rt101,rt31,rt242,rt15,rt141,rt15,rt28],
quote90 11901 109498409536 4290465535 222250835 1151728 0 0 [rt2,rt0,rt2,rt1,rt0,rt13,rt2,rt1,rt1,rt6,rt0,rt6,rt6,rt2,rt6,rt2,rt0,rt0,rt8,(127310584,2101775),(63547762,4351175),rt0,rt1,(142819120,1860613),(152100702,1739568)] [rt2,rt2,rt3,rt2,rt2,rt2,(105673894,2561445),(105673894,2561445),rt3,rt2,(105673894,2561445),rt470,rt470,rt470,rt3,rt470,rt470,rt470,(130921625,2039829),rt470,(128917921,2070905),(145512050,1820048),(145512050,1820048),(142819120,1860613),(152100702,1739568)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt5,rt0,rt5,rt0,rt87,rt25,rt278,rt0,rt2,rt78,rt5,rt286,rt0,rt0,rt25,rt0,rt354,rt2,rt240,rt241,rt25,rt1,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt31,rt31,rt31,rt101,rt31,rt31,rt31,rt101,rt31,rt242,rt15,rt141,rt15,rt28],
quote90 11901 104314590455 4091875292 200630269 1279905 0 0 [rt2,rt3,rt1,rt0,rt2,rt3,rt3,rt2,rt3,rt2,rt0,rt2,rt0,rt0,rt3,rt8,rt3,rt0,rt1,(120854032,2225778),rt12,rt2,rt1,(141978220,1873279),rt62] [rt609,rt609,rt609,rt609,rt609,rt609,(95017989,2861494),(95017989,2861494),rt0,rt0,(95017989,2861494),rt471,rt471,rt471,(120265720,2237077),rt471,rt471,rt471,(120265720,2237077),rt471,(118425100,2272428),(143897911,1844362),(143897911,1844362),(141978220,1873279),rt62],
quote90 0 130638405416 0 202924386 1260898 0 0 [rt0,rt0,rt5,rt2,rt25,rt2,rt1,rt1,rt0,rt3,(205956373,1243771),rt0,rt5,rt0,rt1,rt3,rt1,rt2,rt0,(148045151,1785895),(65693778,4201140),rt1,(227995583,1119277),(143168017,1855357),(152339395,1736842)] [rt139,rt139,rt139,rt139,rt139,rt139,rt602,rt602,(218902025,1170644),(218902025,1170644),rt602,rt214,rt214,rt214,rt870,rt214,rt214,rt214,rt870,rt214,(133271495,2004432),(150695691,1755618),(150695691,1755618),(143168017,1855357),(152339395,1736842)],
quote90 11901 106259360028 4763204754 217903936 1176282 0 0 [rt6,rt6,rt13,rt3,rt2,rt0,rt0,rt6,rt1,rt1,rt8,rt0,rt6,rt2,rt8,rt2,rt6,rt8,rt8,(126012469,2126707),(56370007,4921700),rt1,(219661978,1166352),(141652165,1878191),(151302349,1748688)] [rt610,rt610,rt610,rt610,rt610,rt610,(90886223,3002834),(90886223,3002834),rt0,(180708972,1444949),(90886223,3002834),rt472,rt472,rt472,(116133954,2316431),rt472,rt472,rt472,(116133954,2316431),rt472,(114356569,2354360),(145187521,1824937),(145187521,1824937),(141652165,1878191),(151302349,1748688)],
quote90 11901 93546918820 5610941977 142702900 1862363 0 0 [rt0,rt1,rt0,rt5,rt1,rt87,rt1,rt0,rt0,rt0,rt78,rt1,rt286,rt1,rt25,rt5,rt0,rt354,rt0,rt240,rt241,rt1,rt112,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt86,rt86,rt86,rt101,rt86,rt86,rt86,rt101,rt86,rt242,rt15,rt141,rt15,rt28],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt1,rt3,rt2,rt2,rt87,rt2,rt278,rt2,rt757,rt78,rt0,rt286,rt1,rt0,rt2,rt0,rt354,rt2,rt240,rt241,rt5,rt112,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt31,rt31,rt31,rt101,rt31,rt31,rt31,rt101,rt31,rt242,rt15,rt141,rt15,rt28]]
private theorem success : checkAll pk1_26_26_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164909341291426,35744793064615740,33758220170416276,46429460739630952,29430874874420624,41575687068862544,42854512053096672,49090681093428952⟩,⟨17164905098829350,30169279242668980,29232767520011064,39229462355599904,26241719593344956,35913122525034920,36603721286285136,43267444909724320⟩,⟨17164904065402894,26462568239502012,23953076677317608,32041150108238076,22316609589317156,30261785413156408,28560174637654760,35295759718315368⟩,⟨16891720801786228,24300320127123796,23953076047288024,30160202168692104,22316608959287572,28414069475257228,28560174007625176,33729343953248432⟩,⟨15925345940615140,23771130866411920,23168477425393716,29056198916309688,21887121569976868,27678004263769408,27530872139064992,32497448953995224⟩,⟨13359401296651688,23443115523685128,21236637296498284,28395564922895040,18363254352939280,27071341394302980,26240490352785828,31446370065456924⟩,⟨9364599935220444,19637201783505304,18985992535115240,26980573475979620,14892880723104100,25744969154734672,22812468401688080,29439701265076988⟩,⟨5990026259885796,17170816858280890,18039995635112380,25061125971417936,14892878059822208,23139453418124228,22812465738406188,27848544790771652⟩,⟨9243099796,10888428402861908,15630001298905788,23483063687629252,8896334781627190,19784753941389264,20151904194869972,26248329445955576⟩,⟨8831074528,9552425639945584,15630000886880520,22519497338337296,8896334369601922,18448751178472944,20151903782844704,25500301395760288⟩,⟨8715861116,9552425524732172,15630000771667108,22519497223123884,8896334254388510,18448751063259532,20151903667631292,25500301280546876⟩,⟨5944662900,8183020343870623,7925401419847897,21531839366227324,8736274405605384,17079345882397988,16661669880790380,24733570180224400⟩,⟨5838693512,8183020237901235,7925401313878509,16108415713086236,8320261515781592,16655711226974918,16245656990966590,24581106702159912⟩]
private theorem credit : claim92 pk1_26_26_8_0 mn introIndices startCap (flat92 51113571336975576) qs92 = true := by decide +kernel
private theorem amount : price pk1_26_26_8_0 lg 51113571336975576 ≤ 89560487966918279 := by decide +kernel
theorem cert : Cert pk1_26_26_8_0 vx1 89560487966918279 := approve _ lg mn tickets _ success 51113571336975576 qs92 credit amount
theorem total : totalFee pk1_26_26_8_0 89560487966918279 ≤ 92996953045848727 := by decide +kernel
end pk1_26_26_8_0_v
namespace pk1_26_2_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![333826796545,76642631841,7719243417,498065172],
![0,0,7057696911,0],
![0,0,12925543186,0],
vx0,
![0,0,0,319883943],
![2600798836056,108768006428,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,630318032343,0,0],
![11200952003551,0,124896059302,2120875569],
![5307666267219,123283734493,51967536105,0],
![29824037819512,495174068542,0,0],
![26360447061981,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx8
  | some i => match i.val with
    | 1 => ![720380379204,55813535777,13372967066,223247218]
    | 3 => ![1434749238540,71754603473,20710816381,147170786]
    | 4 => ![1074197921097,68485859116,17007305646,156904459]
    | 5 => vx8
    | 7 => vx8
    | 9 => ![1372746013707,95003132313,22723640241,453090459]
    | 10 => vx8
    | 12 => ![2263760476136,113679078012,25694307436,276725162]
    | 13 => vx8
    | 15 => ![2001458688719,106944767790,22999999023,327114359]
    | 16 => ![2667826635375,125036205960,29844793161,235244970]
    | 17 => ![2080757293017,108837953610,23814538456,311470459]
    | 18 => vx8
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt1,rt3,rt0,rt0,rt3,rt1,rt751,rt0,rt2,rt752,rt1,rt5,rt0,rt0,rt0,rt0,rt1,rt0,(116440757,2310539),(75764066,3626533),rt5,(227320630,1123090),rt611,rt289] [rt14,rt14,rt14,rt14,rt14,rt14,rt204,rt204,rt277,rt277,rt204,rt160,rt160,rt160,rt807,rt160,rt160,rt160,rt807,rt160,rt160,(114655357,2347234),(150249559,1760714),rt611,rt289],
quote90 11901 71753820976 6356793214 202924386 1260898 179238472 1457132 [rt2,rt2,rt0,rt1,rt1,rt3,rt1,rt3,rt1,rt3,(158870661,1662235),rt3,rt0,rt2,rt6,rt1,rt1,rt2,rt2,(136544454,1955130),(88844870,3073558),rt1,rt1,rt612,rt613] [rt48,rt48,rt48,rt48,rt48,rt48,rt556,rt556,rt2,(168856680,1548164),rt556,rt161,rt161,rt161,rt3,rt161,rt161,rt161,(183038935,1425646),rt161,rt161,(119681281,2248302),(155275484,1703303),rt612,rt613],
quote90 11901 68485077700 6482555565 223780276 1143088 168389101 1553505 [rt2,rt0,rt3,rt0,rt2,rt809,rt0,(230622803,1104437),rt0,rt1,(133425952,2002105),rt2,rt1,rt0,rt2,rt1,rt3,rt1,rt1,(126397849,2119305),(82242813,3331353),rt5,(231086784,1101816),rt614,rt615] [rt49,rt49,rt49,rt49,rt49,rt49,rt557,rt557,rt3,(141812611,1875774),rt557,rt162,rt162,rt162,rt811,rt162,rt162,rt162,rt811,rt162,rt162,(117144630,2297020),(152738832,1732279),rt614,rt615],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt0,rt0,rt1,rt2,rt0,rt2,rt3,rt0,rt2,rt2,rt78,rt6,rt1,rt3,rt2,rt1,rt0,rt0,rt1,rt227,rt228,rt0,rt1,rt102,rt103] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt17,rt17,rt17,rt111,rt17,rt17,rt17,rt111,rt17,rt17,rt6,rt244,rt102,rt103],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt1,rt2,rt2,rt1,rt0,rt0,rt25,rt2,rt0,rt757,rt78,rt2,rt5,rt0,rt1,rt2,rt1,rt5,rt0,rt227,rt228,(273865017,909667),rt1,rt102,rt103] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt17,rt17,rt17,rt111,rt17,rt17,rt17,rt111,rt17,rt17,rt6,rt244,rt102,rt103],
quote90 11901 95002305360 5310361713 184261188 1415520 0 0 [rt0,rt0,rt2,rt0,rt3,rt0,rt2,rt2,rt1,(195483694,1322543),(120435613,2233814),rt1,rt0,rt25,rt0,rt1,rt1,rt1,rt1,(138153708,1930889),(78872252,3479051),rt1,(235533301,1076698),(150754748,1754943),(156823776,1685617)] [rt92,rt92,rt92,rt92,rt92,rt92,rt301,rt301,rt558,rt558,rt301,rt163,rt163,rt163,rt814,rt163,rt163,rt163,rt814,rt163,rt163,(115780186,2323225),(155677797,1698707),(150754748,1754943),(156823776,1685617)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt0,rt3,rt0,rt0,rt2,rt0,rt278,rt5,rt3,rt78,rt2,rt5,rt1,rt1,rt0,rt2,rt5,rt2,rt227,rt228,rt1,rt358,rt102,rt103] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt17,rt17,rt17,rt111,rt17,rt17,rt17,rt111,rt17,rt17,rt6,rt244,rt102,rt103],
quote90 11901 113678295205 4107158969 202924386 1260898 0 0 [rt1,rt2,rt2,rt3,rt0,rt3,rt0,rt0,rt0,rt6,rt2,rt6,rt8,rt2,rt6,rt0,rt2,rt2,rt2,(146292521,1808292),(95187612,2856575),rt0,(238611712,1059309),(153407287,1724643),(158638470,1664887)] [rt229,rt229,rt229,rt229,rt229,rt229,rt559,rt559,rt0,rt0,rt559,rt164,rt164,rt164,(196106303,1317385),rt164,rt164,rt164,(196106303,1317385),rt164,rt164,(122118298,2201497),(157712500,1675465),(153407287,1724643),(158638470,1664887)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt5,rt0,rt5,rt1,rt3,rt25,rt0,rt0,rt757,rt78,rt25,rt5,rt0,rt1,rt5,rt0,rt5,rt2,rt227,rt228,rt5,rt358,rt102,rt103] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt17,rt17,rt17,rt111,rt17,rt17,rt17,rt111,rt17,rt17,rt6,rt244,rt102,rt103],
quote90 11901 106943985580 3966286602 211009096 1215230 0 0 [rt0,rt3,rt0,rt1,rt1,rt0,rt8,rt1,rt3,rt6,(164804901,1594448),rt0,rt0,rt3,rt3,rt6,rt0,rt0,rt0,(138910855,1919484),(90384609,3020213),rt0,rt1,rt878,rt879] [rt245,rt245,rt245,rt245,rt245,rt245,(88097383,3099456),(88097383,3099456),rt0,rt2,(88097383,3099456),rt359,rt359,rt359,rt3,rt359,rt359,rt359,(186211116,1399365),rt359,rt359,(120272881,2236940),(155867084,1696545),rt878,rt879],
quote90 0 125035419978 0 273805372 909876 0 0 [rt1,rt0,rt5,rt2,rt5,rt0,rt2,rt1,rt0,rt0,(211831575,1210584),rt2,rt1,rt0,rt0,rt1,rt0,rt25,rt1,(157663716,1676022),(102586468,2642031),rt5,rt1,rt880,rt881] [rt79,rt79,rt79,rt79,rt79,rt79,rt561,rt561,rt0,(225146521,1135371),rt561,rt165,rt165,rt165,rt817,rt165,rt165,rt165,rt817,rt165,rt165,(124961096,2146899),(160555299,1642991),rt880,rt881],
quote90 11901 108837169718 4657842586 202924386 1260898 0 0 [rt3,rt8,rt3,rt0,rt0,rt3,rt1,rt6,rt0,rt2,rt3,rt0,rt8,rt0,rt3,rt2,rt3,rt13,rt3,(141142468,1885869),(91836645,2969906),rt1,rt1,(152862489,1730867),rt289] [rt882,rt882,(140257465,1899200),rt882,rt882,(140257465,1899200),(91088880,2995813),(91088880,2995813),rt2,rt0,(91088880,2995813),rt360,rt360,rt360,(189202613,1374581),rt360,rt360,rt360,(189202613,1374581),rt360,rt360,(120830785,2226225),(156424987,1690172),(152862489,1730867),rt289],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt0,rt2,rt5,rt1,rt87,rt5,rt2,rt0,rt0,rt78,rt5,rt1,rt5,rt1,rt1,rt0,rt1,rt1,rt227,rt228,rt5,rt1,rt102,rt103] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt17,rt17,rt17,rt111,rt17,rt17,rt17,rt111,rt17,rt17,rt6,rt244,rt102,rt103],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt3,rt2,rt3,rt0,rt3,rt0,rt278,rt3,rt757,rt78,rt0,rt1,rt0,rt1,rt0,rt2,rt1,rt3,rt227,rt228,rt5,rt358,rt102,rt103] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt17,rt17,rt17,rt111,rt17,rt17,rt17,rt111,rt17,rt17,rt6,rt244,rt102,rt103]]
private theorem success : checkAll pk1_26_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164921836276620,35744805559600944,33758232665401480,46429473234616160,29430887369405828,41575699563847744,42854524548081880,49090693588414160⟩,⟨17164921271632048,30169295415471684,29232783692813760,39229478528402608,26241735766147656,35913138697837628,36603737459087840,43267461082527024⟩,⟨17164920123452464,26462584297551584,23953092735367180,32041166166287644,22316625647366728,30261801471205976,28560190695704320,35295775776364932⟩,⟨16891736898197426,24300336223535000,23953092143699224,30160218265103304,22316625055698772,28414085571668428,28560190104036364,33729360049659624⟩,⟨15925358601821034,23771143527617828,23168490086599616,29056211577515592,21887134231182772,27678016924975316,27530884800270884,32497461615201120⟩,⟨13155125910163698,23359055169158704,21318360413149256,28395574181506316,18363263611550556,27097218226187376,26240499611397100,31446379324068196⟩,⟨9364604476301552,19733285882458068,18985997076196348,26956558127592820,14892885264185212,25744973695815780,22812472942769188,29439705806158096⟩,⟨6346305012829805,17243834382499818,17950933470255618,25042879113742460,14892884078525612,23139459436827628,22812471757109580,27848550809475052⟩,⟨14531682244,10888433691444356,15630006587488226,23483068976211704,8919524449256557,19777094190368448,20151909483452420,26248334734538024⟩,⟨12952987824,9552429761858880,15630005008793806,22519501460250596,8919522870562137,18444875465525328,20151907904758000,25500305517673584⟩,⟨12844553332,9552429653424388,15630004900359314,22519501351816104,8919522762127645,18444875357090836,20151907796323508,25500305409239092⟩,⟨10875231792,8183025274439515,7925406350416789,21531844296796216,8736279336174276,17079350812966880,16661674811359272,24733575110793292⟩,⟨10772139520,8183025171347243,7925406247324517,16108420646532244,8320266449227600,16655716160420926,16245661924412598,24581111635605920⟩]
private theorem credit : claim92 pk1_26_2_0_0 mn introIndices startCap (flat92 51113524459801968) qs92 = true := by decide +kernel
private theorem amount : price pk1_26_2_0_0 lg 51113524459801968 ≤ 95687775465609047 := by decide +kernel
theorem cert : Cert pk1_26_2_0_0 vx1 95687775465609047 := approve _ lg mn tickets _ success 51113524459801968 qs92 credit amount
theorem total : totalFee pk1_26_2_0_0 95687775465609047 ≤ 99124240544539495 := by decide +kernel
end pk1_26_2_0_0_v
namespace pk1_2_2_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![333826796545,76642631841,2243041425,498065172],
![0,0,29305087298,0],
![0,0,0,212304412],
![0,143212504403,0,0],
vx0,
![4209110456290,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,815386154],
![30803803918858,936796120437,232094460455,0],
![870566675432,277535216966,0,0],
![26379602530887,0,0,0],
![25122010101851,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx31
  | some i => match i.val with
    | 1 => ![720380386550,55813700794,13372966611,223247218]
    | 3 => ![1488889238396,71750484742,19661426040,171724525]
    | 4 => ![1106926150236,67020829092,16490827495,185479185]
    | 5 => ![1264476174328,93416248067,15554623677,470107765]
    | 7 => vx31
    | 9 => ![1372746013708,95003203812,22723640590,466209205]
    | 10 => ![1264476174328,93416248067,15554623677,470107765]
    | 12 => ![2391644863137,110251132937,24385955776,429519405]
    | 13 => vx31
    | 15 => ![1971510454815,106015846463,22600251800,444647925]
    | 16 => ![2632635624085,127404626388,30668510650,420841165]
    | 17 => ![2091068050468,107591473488,23278240572,440343845]
    | 18 => ![1264476174328,94004555780,15554623677,470107765]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt1,rt0,rt0,rt0,rt305,rt0,rt751,rt1,rt0,rt752,rt1,rt5,rt0,rt2,rt0,rt2,rt1,rt2,(126976771,2108186),(105213851,2572417),rt1,(288539812,858088),rt883,rt616] [rt14,rt14,rt14,rt14,rt14,rt14,rt204,rt204,rt277,rt277,rt204,rt361,rt361,rt361,rt1,rt361,rt361,rt361,(216762443,1182730),rt361,rt361,rt760,rt760,rt883,rt616],
quote90 11901 71749702134 6356951683 250671290 991188 179224957 1457244 [rt2,rt3,rt1,rt2,rt3,rt13,rt0,rt0,rt1,rt6,rt2,rt6,rt3,rt6,rt6,rt1,rt2,rt0,rt3,(144205427,1839730),(119286011,2255893),rt25,(295056350,835184),rt884,rt885] [rt617,rt617,rt617,rt617,rt617,rt617,rt30,rt30,(172917584,1509500),rt0,rt30,rt184,rt184,rt184,rt0,rt184,rt184,rt184,rt2,rt184,rt184,(194722885,1328846),(195020047,1326384),rt884,rt885],
quote90 11901 67020043970 6538921597 202924386 1260898 163275457 1611919 [rt2,rt0,rt2,rt0,rt1,(205934105,1243897),rt0,rt1,rt0,rt2,(135735648,1967313),rt2,rt3,rt0,rt0,rt3,rt2,rt0,rt1,(135518855,1970579),(112291887,2403604),rt25,(291770756,846732),rt886,rt887] [rt618,rt618,rt618,rt618,rt618,rt618,(72558251,3794413),(72558251,3794413),(144267487,1838795),(144267487,1838795),(72558251,3794413),rt362,rt362,rt362,(231344672,1100359),rt362,rt362,rt362,(231344672,1100359),rt362,rt362,(192729840,1345358),(192848404,1344376),rt886,rt887],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt0,rt2,rt2,rt0,rt2,rt6,rt6,rt0,rt6,rt13,rt78,rt8,rt3,rt6,rt2,rt0,rt0,rt1,rt3,rt619,rt620,rt5,rt5,rt246,rt247] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt34,rt34,rt34,rt0,rt34,rt34,rt34,rt2,rt34,rt34,rt761,rt621,rt246,rt247],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt5,rt3,rt2,rt5,rt0,rt0,rt5,rt0,rt2,rt2,rt78,rt2,rt5,rt0,rt1,rt1,rt0,rt5,rt3,rt619,rt620,rt25,(289323450,855334),rt246,rt247] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt34,rt34,rt34,rt363,rt34,rt34,rt34,rt363,rt34,rt34,rt761,rt621,rt246,rt247],
quote90 11901 95002305360 5310361713 184261188 1415520 0 0 [rt1,rt2,rt0,rt0,rt3,rt2,rt2,rt3,rt5,rt0,(120435613,2233814),rt2,rt0,rt1,rt2,rt1,rt1,rt1,rt5,(148689722,1778532),(108322036,2498286),rt0,(296752483,829222),(190436891,1364355),(181449421,1438815)] [rt92,rt92,rt92,rt92,rt92,rt92,rt301,rt301,rt558,rt558,rt301,rt364,rt364,rt364,(223165953,1146559),rt364,rt364,rt364,(223165953,1146559),rt364,rt364,(191311410,1357110),(196141121,1317097),(190436891,1364355),(181449421,1438815)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt0,rt0,rt0,rt1,rt0,rt2,rt2,rt1,rt0,rt78,rt3,rt5,rt5,rt25,rt0,rt1,rt5,rt3,rt619,rt620,rt5,rt1,rt246,rt247] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt34,rt34,rt34,rt363,rt34,rt34,rt34,rt1,rt34,rt34,rt761,rt621,rt246,rt247],
quote90 11901 110250191175 4257496568 202924386 1260898 0 0 [rt1,rt1,rt0,rt2,rt2,rt3,rt2,rt3,rt1,rt2,(192340972,1348580),rt2,rt6,rt2,rt8,rt1,rt2,rt2,rt13,(153244011,1726508),(126979089,2108142),rt1,rt1,(193470140,1339225),(183524572,1421623)] [rt622,rt622,rt622,rt622,rt622,rt622,(102816944,2635348),(102816944,2635348),rt0,rt0,(102816944,2635348),rt365,rt365,rt365,rt3,rt365,rt365,rt365,rt2,rt365,rt365,(195552557,1321973),(197279693,1307664),(193470140,1339225),(183524572,1421623)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,(272888081,913100),rt2,rt5,rt117,rt2,rt5,rt2,rt2,rt0,rt78,rt5,rt5,rt2,rt1,rt5,rt0,rt5,rt2,rt619,rt620,rt5,(289323450,855334),rt246,rt247] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt34,rt34,rt34,rt1,rt34,rt34,rt34,rt363,rt34,rt34,rt761,rt621,rt246,rt247],
quote90 11901 106014876665 4010663946 207341689 1235946 0 0 [rt1,rt0,rt1,rt0,rt1,rt2,rt6,rt0,rt3,rt6,(162691407,1618590),rt1,rt0,rt6,rt1,rt2,rt2,rt2,rt1,(148351671,1782394),(119286011,2255893),rt5,(296624619,829672),rt884,rt885] [rt623,rt623,rt623,rt623,rt623,rt623,rt30,rt30,rt3,(172917584,1509500),rt30,rt184,rt184,rt184,rt0,rt184,rt184,rt184,rt1,rt184,rt184,(194374519,1331733),(196056608,1317797),rt884,rt885],
quote90 0 127403840250 0 250671290 991188 0 0 [rt5,rt0,rt1,rt0,rt5,rt0,rt0,rt5,rt2,rt0,(209348086,1224612),rt1,rt5,rt0,rt2,rt1,rt1,rt1,rt0,rt0,(131391870,2032745),rt5,(304985509,800285),(194187567,1333281),(184015388,1417556)] [rt624,rt624,rt624,rt624,rt624,rt624,(111908193,2412755),(111908193,2412755),(222506930,1150281),(222506930,1150281),(111908193,2412755),rt366,rt366,rt366,rt1,rt366,rt366,rt366,rt5,rt366,rt366,(198172569,1300266),(201582812,1272013),(194187567,1333281),(184015388,1417556)],
quote90 11901 107590685972 4708789803 202924386 1260898 0 0 [rt6,rt3,rt2,rt0,rt2,rt1,rt2,rt6,rt0,rt0,rt8,rt0,rt30,rt1,rt8,rt0,rt6,rt8,rt0,(150209175,1761175),(121475228,2213848),rt1,rt1,rt888,(182912399,1426694)] [rt625,rt625,rt625,rt625,rt625,rt625,(91477845,2982337),(91477845,2982337),rt0,rt3,(91477845,2982337),rt367,rt367,rt367,(250264267,993487),rt367,rt367,rt367,rt1,rt367,rt367,rt888,rt888,rt888,(182912399,1426694)],
quote90 11901 94003695925 5593798683 142702900 1862363 0 0 [rt2,rt1,rt1,rt626,rt2,rt2,rt5,rt0,rt1,rt2,rt78,rt5,rt5,rt5,rt1,rt5,rt0,rt1,rt1,rt619,rt620,rt1,rt5,rt246,rt247] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt34,rt34,rt34,rt363,rt34,rt34,rt34,rt363,rt34,rt34,(191033650,1359411),rt621,rt246,rt247],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt0,rt2,rt3,rt1,rt87,rt1,rt278,rt2,rt0,rt78,rt2,rt5,rt1,rt1,rt2,rt0,rt5,rt2,rt619,rt620,rt5,(289323450,855334),rt246,rt247] [rt4,rt4,rt4,rt4,rt4,rt4,rt20,rt20,rt29,rt29,rt20,rt34,rt34,rt34,rt363,rt34,rt34,rt34,rt363,rt34,rt34,rt761,rt621,rt246,rt247]]
private theorem success : checkAll pk1_2_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164939053552756,35744822776877076,33758249882677612,46429490451892288,29430904586681960,41575716781123880,42854541765358008,49090710805690288⟩,⟨17164937425168728,30169311569008360,29232799846350436,39229494681939296,26241751919684336,35913154851374304,36603753612624512,43267477236063712⟩,⟨17164937018505328,26462601192604448,23953109630420036,32041183061340512,22316642542419592,30261818366258836,28560207590757200,35295792671417804⟩,⟨16891753804790038,24300353130127608,23953109050291828,30160235171695916,22316641962291384,28414102478261040,28560207010628992,33729376956252244⟩,⟨15925373400540114,23771158326336900,23168504885318684,29056226376234660,21887149029901844,27678031723694388,27530899598989972,32497476413920200⟩,⟨10793308047333566,23359073176530980,22263112768602496,28395592188878576,18363281618922812,27097236233559632,26240517618769376,31446397331440456⟩,⟨9364620174002656,19733301580159148,18986012773897468,26956573825293932,14892900961886344,25744989393516884,22812488640470304,29439721503859200⟩,⟨6149232728590177,17243840774050802,18000209530754306,25042885505293472,14892890470076640,23139465828378640,22812478148660600,27848557201026056⟩,⟨20379251756,10888439539013868,15630012435057752,23483074823781208,8896345917779132,19784765077541232,20151915331021940,26248340582107528⟩,⟨16280980160,9552433089851216,15630008336786156,22519504788242932,8896341819507536,18448758628378580,20151911232750344,25500308845665920⟩,⟨16149621188,9552432958492244,15630008205427184,22519504656883960,8896341688148564,18448758497019608,20151911101391372,25500308714306948⟩,⟨13524792936,8183027924000659,7925408999977933,21531846946357360,8736281985735420,17079353462528024,16661677460920416,24733577760354436⟩,⟨13422566408,8183027821774131,7925408897751405,16108423296959132,8320269099654488,16655718810847814,16245664574839486,24581114286032808⟩]
private theorem credit : claim92 pk1_2_2_0_0 mn introIndices startCap (flat92 51113573222845240) qs92 = true := by decide +kernel
private theorem amount : price pk1_2_2_0_0 lg 51113573222845240 ≤ 117029173326800175 := by decide +kernel
theorem cert : Cert pk1_2_2_0_0 vx1 117029173326800175 := approve _ lg mn tickets _ success 51113573222845240 qs92 credit amount
theorem total : totalFee pk1_2_2_0_0 117029173326800175 ≤ 120465765438101879 := by decide +kernel
end pk1_2_2_0_0_v
namespace pk1_2_2_2_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![606934013800,97586973766,29074206940,534748284],
vx0,
![0,135052331168,0,0],
vx0,
vx0,
![3857774176237,0,0,243724435],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,936374584814,0,701864290],
![31287239317857,0,235993828746,0],
![501450874129,4122198402,0,0],
![26748718332190,261050385497,0,0],
![25122010101851,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984978307,81563357268,14241182256,515609354]
  | some i => match i.val with
    | 1 => ![720380383464,55813700794,13372966602,223247268]
    | 3 => ![1410649779097,71113860866,21177938308,160448212]
    | 4 => ![1106926150235,67020829092,16490827497,171385072]
    | 5 => ![1074685405936,87898972298,17860609482,508290374]
    | 7 => ![1001683585367,84313630108,15017519786,510398614]
    | 9 => ![1234870291907,93982718352,20522780847,502002154]
    | 10 => ![856901864936,81563357268,14241182256,515627938]
    | 12 => ![1893283060936,100059102581,22884136602,478293214]
    | 13 => ![860211695936,81563357268,14241182256,515608546]
    | 15 => ![1702091588936,94327831483,20666979264,485177114]
    | 16 => ![2385447391980,109220806709,26178897712,460570274]
    | 17 => ![1435904365067,89292557608,18519925858,494762014]
    | 18 => ![856901864936,81563357268,14241182256,515627938]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt1,rt2,rt3,rt206,rt0,rt562,rt1,rt836,rt563,rt3,rt2,rt2,rt3,rt0,rt0,rt3,rt0,(116293570,2313365),(96361668,2822531),rt1,(288539812,858088),rt883,rt616] [rt19,rt19,rt19,rt19,rt19,rt19,rt132,rt132,rt230,rt230,rt132,rt368,rt368,rt368,(198525104,1297346),rt368,rt368,rt368,(198525104,1297346),rt368,rt368,rt760,rt760,rt883,rt616],
quote90 11901 71113073854 6381445460 250671290 991188 177136047 1474551 [rt1,rt0,rt0,rt2,rt2,rt8,rt1,rt1,rt1,rt8,rt2,rt13,rt0,rt3,rt6,rt0,rt0,rt0,rt8,(137677054,1938069),(109001183,2482088),rt5,rt1,(191986487,1351517),(182509554,1430032)] [rt3,rt3,rt3,rt3,rt3,rt3,rt564,rt564,rt1,rt1,rt564,rt369,rt369,rt369,rt2,rt369,rt369,rt369,rt0,rt369,rt369,(194314638,1332229),(196058754,1317779),(191986487,1351517),(182509554,1430032)],
quote90 11901 67020043970 6538921597 202924386 1260898 163275457 1611919 [rt2,rt1,rt0,rt2,rt0,(185111129,1408478),rt2,rt0,rt0,rt1,(126413198,2119010),rt3,rt0,rt2,rt1,rt2,rt2,rt1,rt25,(124835654,2149308),(103439705,2617290),rt25,(291770756,846732),rt886,rt887] [rt627,rt627,rt627,rt627,rt627,rt627,(67574883,4084019),(67574883,4084019),(181523613,1438200),rt0,(67574883,4084019),rt370,rt370,rt370,(213107333,1203377),rt370,rt370,rt370,(213107333,1203377),rt370,rt370,(192729840,1345358),(192848404,1344376),rt886,rt887],
quote90 11901 87898185025 5620084816 144253066 1839013 0 0 [rt1,rt2,rt2,rt0,rt0,(167972076,1558269),rt2,rt1,rt8,rt6,(118674619,2267636),rt6,rt2,rt8,rt1,rt0,rt0,rt2,rt2,(128588482,2077232),(101431800,2675513),rt1,rt1,(190755862,1361713),(181667641,1437007)] [rt133,rt133,rt133,rt133,rt133,rt133,rt302,rt302,rt3,rt822,rt302,rt371,rt371,rt371,rt1,rt371,rt371,rt371,rt0,rt371,rt371,rt760,(193786611,1336603),(190755862,1361713),(181667641,1437007)],
quote90 11901 84312679433 5658826753 134454158 1986617 0 0 [rt0,rt0,rt2,rt5,rt0,rt2,rt5,(196220724,1316437),rt2,rt2,(113522758,2374247),rt0,rt5,rt0,rt2,rt0,rt3,rt25,rt0,(120799195,2226831),(100095064,2714274),rt5,(290244012,852098),(190538537,1363513),(181518961,1438239)] [rt628,rt628,rt628,rt628,rt628,rt628,(60684226,4562143),(60684226,4562143),(163013528,1614911),(163013528,1614911),(60684226,4562143),rt372,rt372,rt372,rt1,rt372,rt372,rt372,rt1,rt372,rt372,(191776751,1353255),(191839289,1352736),(190538537,1363513),(181518961,1438239)],
quote90 11901 93981934159 5351175738 165754379 1583602 0 0 [rt5,rt1,rt0,rt0,rt0,rt2,rt1,rt2,rt1,rt0,rt825,rt2,rt2,rt1,rt3,rt0,rt1,rt0,rt0,(135882102,1965107),(104364943,2592664),rt0,(295948946,832047),(191232731,1357762),(181993883,1434304)] [rt96,rt96,rt96,rt96,rt96,rt96,rt231,rt231,rt2,rt0,rt231,rt373,rt373,rt373,(215013516,1192610),rt373,rt373,rt373,(215013516,1192610),rt373,rt373,(192993496,1343174),(195610016,1321497),(191232731,1357762),(181993883,1434304)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt3,rt0,rt0,rt1,rt2,rt84,rt0,rt0,rt5,rt2,rt232,rt0,rt3,rt5,rt1,rt2,rt1,rt3,rt0,rt889,(97443966,2791148),rt1,rt5,rt890,rt891] [rt7,rt7,rt7,rt7,rt7,rt7,rt51,rt51,rt131,rt2,rt51,rt185,rt185,rt185,rt892,rt185,rt185,rt185,rt892,rt185,rt185,rt893,rt894,rt890,rt891],
quote90 11901 100058300417 4704456280 202924386 1260898 0 0 [rt2,rt1,rt0,rt0,rt0,rt13,rt0,rt0,rt2,rt6,rt3,rt3,rt2,rt2,rt3,rt1,rt5,rt1,rt8,(142351570,1867656),(116421136,2310915),rt1,rt5,(193192817,1341523),(183334846,1423194)] [rt629,rt629,rt629,rt629,rt629,rt629,(94319335,2883892),(94319335,2883892),rt3,rt2,(94319335,2883892),rt374,rt374,rt374,rt1,rt374,rt374,rt374,rt0,rt374,rt374,(196156342,1316970),(197227383,1308097),(193192817,1341523),(183334846,1423194)],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt2,rt1,rt2,rt0,rt332,rt210,rt5,rt567,rt0,(168057903,1557289),rt568,rt1,rt2,rt3,rt0,rt1,rt3,rt1,rt2,rt889,(97504571,2789390),rt5,(289439517,854926),(190117376,1367002),(181230831,1440626)] [rt7,rt7,rt7,rt7,rt7,rt7,rt135,rt135,rt236,rt236,rt135,rt375,rt375,rt375,(200879721,1277838),rt375,rt375,rt375,(200879721,1277838),rt375,rt375,rt893,rt894,(190117376,1367002),(181230831,1440626)],
quote90 11901 94327024101 4568914804 189605245 1371245 0 0 [rt0,rt3,rt1,rt0,rt1,rt0,rt8,rt0,rt8,rt8,(162951693,1615617),rt2,rt0,rt3,rt2,rt6,rt0,rt2,rt0,rt3,(112920230,2388618),rt5,rt1,(192623643,1346238),(182945454,1426421)] [rt630,rt630,rt630,rt630,rt630,rt630,(87106740,3133777),(87106740,3133777),rt0,rt1,(87106740,3133777),rt376,rt376,rt376,rt1,rt376,rt376,rt376,rt2,rt376,rt376,(192623643,1346238),(195708782,1320678),(192623643,1346238),(182945454,1426421)],
quote90 11901 109219976441 632910947 240173302 1050488 0 0 [rt5,rt0,rt1,rt3,rt5,rt0,rt0,rt5,rt0,rt0,(211177233,1214280),rt0,rt1,rt0,rt1,rt25,rt0,rt2,rt1,(151378312,1747820),(125433156,2137833),rt5,(301810207,811446),(194657985,1329384),(184337217,1414890)] [rt631,rt631,rt631,rt631,rt631,rt631,(112885973,2389435),(112885973,2389435),rt5,rt5,(112885973,2389435),rt377,rt377,rt377,rt5,rt377,rt377,rt377,rt1,rt377,rt377,(198704630,1295858),(199484068,1289401),(194657985,1329384),(184337217,1414890)],
quote90 11901 89291775509 5456716573 169907505 1536161 0 0 [rt8,rt2,rt3,rt3,rt2,rt8,rt0,rt0,rt1,rt0,rt3,rt5,rt2,rt2,rt6,rt1,rt2,rt8,rt3,(130394828,2047764),(108046079,2504867),rt0,rt1,rt895,rt616] [rt632,rt632,rt632,rt632,rt632,rt632,(77064974,3564805),(77064974,3564805),rt2,rt1,(77064974,3564805),rt378,rt378,rt378,rt1,rt378,rt378,rt378,rt0,rt378,rt378,rt895,rt895,rt895,rt616],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt2,rt3,rt1,rt275,rt3,rt84,rt5,rt452,rt5,rt329,rt232,rt5,rt2,rt25,rt5,rt5,rt2,rt1,rt2,rt889,(97443966,2791148),rt5,rt1,rt890,rt891] [rt7,rt7,rt7,rt7,rt7,rt7,rt51,rt51,rt131,rt131,rt51,rt185,rt185,rt185,rt892,rt185,rt185,rt185,rt892,rt185,rt185,rt893,rt894,rt890,rt891],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt2,rt2,rt1,rt0,rt0,rt211,rt3,rt574,rt2,rt575,rt576,rt0,rt1,rt1,rt0,rt1,rt0,rt2,rt0,rt889,(97445488,2791104),rt1,(289439517,854926),(190107771,1367082),(181224259,1440680)] [rt7,rt7,rt7,rt7,rt7,rt7,rt136,rt136,rt237,rt237,rt136,rt379,rt379,rt379,(200757998,1278846),rt379,rt379,rt379,(200757998,1278846),rt379,rt379,rt893,rt894,(190107771,1367082),(181224259,1440680)]]
private theorem success : checkAll pk1_2_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163314559815892,28743198283140212,26756625388940752,39427865958155424,22429280092945092,34574092287387012,35852917271621148,42089086311953424⟩,⟨10163309381153648,23167683524993280,22231171802335360,32227866637924212,19240123875669292,28911526807359224,29602125568609436,36265849192048624⟩,⟨10163308973959926,19460973148059048,16951481585874640,25039555016795112,15315014497874208,23260190321713440,21558579546211808,28294164626872400⟩,⟨10163308697795648,17298725389546136,16951481309710362,23158607431114444,15315014221709930,21412474737679576,21558579270047532,26727749215670772⟩,⟨10163308298112352,16789052369023518,16197239508703210,22056775489804644,14947034856032756,20677806510071664,20531448712559968,25496012276789144⟩,⟨6672945228654658,16789051869219314,15442997607575148,21398309599902800,12816605970282798,20179247787056160,19270524830290532,24445604459191096⟩,⟨5490477485786337,15041161327418504,12937260890081524,20081371353334036,11094279024926922,19298135228803028,16370239451080112,22486575216506288⟩,⟨2125505307871684,12748103181670260,12038040005874012,18366115207523100,9845623017230024,17328441294450760,16370235933975488,21018080827982320⟩,⟨15063588168,9550580099372286,10055531902916352,17242511638995336,6766968652251149,15386387685537624,14101892901816728,19695990196587376⟩,⟨13874913116,8378730440048876,10055530714241300,16360672445893416,6766967463576097,14328789069465458,14101891713141676,19009596701805496⟩,⟨13764186140,8378730329321900,10055530603514324,16360672335166440,6766967352849121,14328788958738482,14101891602414700,19009596591078520⟩,⟨13285154458,7177585167875652,5703911002557557,15456787901597216,5920637468489326,13244751116624760,11624535185892424,18306043998287336⟩,⟨9021515028,7177580904236222,5214535705656607,12392107588377800,5638698719929188,12955834188759182,10853225404070766,18170360872900760⟩]
private theorem credit : claim92 pk1_2_2_2_0 mn introIndices startCap (flat92 44111948941661024) qs92 = true := by decide +kernel
private theorem amount : price pk1_2_2_2_0 lg 44111948941661024 ≤ 107481026596834895 := by decide +kernel
theorem cert : Cert pk1_2_2_2_0 vx1 107481026596834895 := approve _ lg mn tickets _ success 44111948941661024 qs92 credit amount
theorem total : totalFee pk1_2_2_2_0 107481026596834895 ≤ 110917618708136599 := by decide +kernel
end pk1_2_2_2_0_v
namespace pk1_30_10_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![0,0,2641462410,1213378495],
![0,0,8945894320,0],
![0,127645609781,0,0],
![840461930408,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,167909128072,192477796190,0],
![17889990182035,579328524364,0,454767926],
![30347762448467,514016329410,0,0],
vx0,
![26371851282981,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx9
  | some i => match i.val with
    | 1 => ![720380384171,55813561204,13372966720,223247555]
    | 3 => ![1385615162098,70635016728,21663180526,167208851]
    | 4 => ![1046758386098,69754696789,17440318562,184032431]
    | 5 => vx9
    | 7 => vx9
    | 9 => ![1406093951137,93416142330,22302980573,470107566]
    | 10 => vx9
    | 12 => ![2143651156768,102983983619,26520872112,426457891]
    | 13 => vx9
    | 15 => ![1866828784148,106861824284,23071086861,440202331]
    | 16 => ![2578379180770,130420053114,31938492063,404874711]
    | 17 => ![2042125646572,101217701135,24755292964,434515631]
    | 18 => vx9
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt0,rt3,rt0,rt2,rt2,rt208,rt0,rt380,rt306,rt0,(167718630,1561164),rt1,rt0,rt25,(178282195,1465055),rt2,rt0,rt633,rt634,rt1,(226801536,1126022),rt635,rt381] [rt14,rt14,rt14,rt14,rt14,rt14,rt60,rt60,rt142,rt142,rt60,rt12,rt12,rt12,rt248,rt12,rt12,rt12,rt248,rt12,rt12,(149629577,1767796),(149906459,1764633),rt635,rt381],
quote90 11901 70634125105 6399872640 252272846 985559 175564515 1487570 [rt2,rt2,rt0,rt1,rt1,rt3,rt2,rt762,rt0,rt3,(137053824,1947457),rt30,rt0,rt3,rt6,rt1,rt0,rt0,rt6,rt636,rt637,rt1,rt1,rt638,rt639] [rt63,rt63,rt63,rt63,rt63,rt63,rt307,rt307,rt640,rt640,rt307,rt35,rt35,rt35,rt6,rt35,rt35,rt35,rt8,rt35,rt35,(153989233,1717996),(155584688,1699771),rt638,rt639],
quote90 11901 69753914440 6433738060 229477817 1110904 172676360 1511498 [rt0,rt1,rt0,rt1,rt2,rt896,rt1,rt763,rt1,rt0,(113140157,2383372),rt0,rt0,rt0,rt2,rt0,rt3,rt0,rt5,rt641,rt642,rt25,(231016408,1102213),rt643,rt644] [rt64,rt64,rt64,rt64,rt64,rt64,rt308,rt308,rt645,rt645,rt308,rt36,rt36,rt36,rt249,rt36,rt36,rt36,rt249,rt36,rt36,(152070480,1739914),(152692317,1732810),rt643,rt644],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt1,rt0,rt0,rt5,rt0,rt8,rt3,rt21,rt3,rt2,rt32,rt6,rt2,rt8,rt1,rt1,rt3,rt250,rt1,rt143,rt144,rt1,rt0,rt47,rt104] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt65,rt9,rt9,rt9,rt8,rt9,rt145,rt47,rt251,rt47,rt104],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt1,rt3,rt3,rt5,rt0,rt87,rt76,rt21,rt1,rt77,rt32,rt0,rt382,rt2,rt2,rt0,rt897,rt250,rt2,rt143,rt144,rt5,rt646,rt47,rt104] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt65,rt9,rt9,rt9,rt65,rt9,rt145,rt47,rt251,rt47,rt104],
quote90 11901 93415347954 5373838729 188737436 1378435 0 0 [rt0,rt1,rt2,rt1,rt2,rt0,rt0,rt764,rt5,rt473,rt309,rt2,rt2,rt5,rt1,rt0,(228988729,1113667),(167053438,1568763),rt5,(92850182,2934792),(42488322,6572190),rt5,(234578290,1082093),(150510924,1757729),(156680195,1687257)] [rt4,rt4,rt4,rt4,rt4,rt4,rt91,rt91,rt146,rt146,rt91,rt105,rt105,rt105,rt647,rt105,rt105,rt105,rt647,rt105,rt105,rt47,(155046574,1705918),(150510924,1757729),(156680195,1687257)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt0,rt0,rt0,rt0,rt87,rt3,rt21,rt5,rt77,rt32,rt0,rt382,rt5,rt1,rt3,rt0,rt250,rt2,rt143,rt144,rt5,rt646,rt47,rt104] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt65,rt9,rt9,rt9,rt65,rt9,rt145,rt47,rt251,rt47,rt104],
quote90 11901 102983134061 4576189324 243310682 1032766 0 0 [rt5,rt0,rt2,rt2,rt0,rt6,rt0,rt0,rt2,rt6,(156490301,1689426),rt8,rt3,rt3,rt8,rt0,rt3,rt2,rt0,(104406050,2591683),(55993728,4954905),rt2,(238949162,1057403),(152706623,1732647),(158182348,1670098)] [rt648,rt648,rt648,rt648,rt648,rt648,(107258757,2523645),(107258757,2523645),(166326700,1577064),(166326700,1577064),(107258757,2523645),rt383,rt383,rt383,rt3,rt383,rt383,rt383,rt2,rt383,rt383,(152706623,1732647),(157935541,1672917),(152706623,1732647),(158182348,1670098)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt5,rt2,rt1,rt117,rt87,rt1,rt21,rt5,rt77,rt32,(291849212,846456),rt2,rt5,rt0,rt5,rt897,rt250,rt0,rt143,rt144,rt5,rt1,rt47,rt104] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt65,rt9,rt9,rt9,rt65,rt9,rt145,rt47,rt251,rt47,rt104],
quote90 11901 106861021254 3970249255 211661278 1211546 0 0 [rt2,rt2,rt0,rt1,rt2,rt0,rt2,(160215823,1646869),rt6,rt6,(136954496,1948954),rt2,rt0,rt6,rt2,rt6,rt1,rt2,rt1,(94954584,2863332),(50924835,5462054),rt0,(235374255,1077597),rt898,(157618555,1676538)] [rt252,rt252,rt252,rt252,rt252,rt252,(93868879,2899498),(93868879,2899498),rt3,rt8,(93868879,2899498),rt384,rt384,rt384,(134521966,1985596),rt384,rt384,rt384,(134521966,1985596),rt384,rt384,(153767430,1720529),(155572674,1699908),rt898,(157618555,1676538)],
quote90 0 130419261221 0 250671290 991188 0 0 [rt1,rt0,rt5,rt3,rt1,rt0,rt2,(221795024,1154303),rt1,rt1,rt2,rt0,rt2,rt2,rt0,rt5,rt0,rt0,rt0,(119248844,2256607),(63954030,4322565),rt1,(244563276,1025690),rt899,rt900] [rt70,rt70,rt70,rt70,rt70,rt70,rt310,rt310,rt765,rt765,rt310,rt106,rt106,rt106,rt901,rt106,rt106,rt106,rt901,rt106,rt106,(159915696,1650297),(161646239,1630529),rt899,rt900],
quote90 11901 101216879188 4969304806 227112709 1124264 0 0 [rt6,rt6,rt13,rt1,rt0,rt1,rt0,rt0,rt0,rt0,rt3,rt2,rt3,rt1,rt2,rt0,rt3,rt2,rt6,(99568847,2729533),(54134695,5130637),rt0,rt0,(152404383,1736099),(157975575,1672460)] [rt649,rt649,rt649,rt649,rt649,rt649,rt650,rt650,rt2,(158711526,1664053),rt650,rt93,rt93,rt93,rt902,rt93,rt93,rt93,rt902,rt93,(81511000,3361208),(152223459,1738166),(156726240,1686731),(152404383,1736099),(157975575,1672460)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt0,rt2,rt5,rt0,rt2,rt1,rt21,(293485185,840706),rt77,rt32,rt5,rt0,rt1,rt903,rt5,rt0,rt250,rt1,rt143,rt144,rt25,rt646,rt47,rt104] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt65,rt9,rt9,rt9,rt65,rt9,rt145,rt47,rt251,rt47,rt104],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt0,rt2,rt3,rt0,rt0,rt1,rt21,rt0,rt2,rt32,rt0,rt382,rt1,rt0,rt5,rt3,rt250,rt2,rt143,rt144,rt5,rt646,rt47,rt104] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt65,rt9,rt9,rt9,rt65,rt9,rt145,rt47,rt251,rt47,rt104]]
private theorem success : checkAll pk1_30_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164915702446850,35744799425771164,33758226531571700,46429467100786376,29430881235576048,41575693430017968,42854518414252096,49090687454584376⟩,⟨17164898442300226,30169272586139856,29232760863481940,39229455699070784,26241712936815832,35913115868505796,36603714629756008,43267438253195200⟩,⟨17164898096454610,26462562270553728,23953070708369324,32041144139289792,22316603620368872,30261779444208124,28560168668706476,35295753749367080⟩,⟨16891714871663080,24300314197000648,23953070117164876,30160196238568956,22316603029164424,28414063545134080,28560168077502028,33729338023125280⟩,⟨15925341500743478,23771126426540264,23168472985522060,29056194476438032,21887117130105212,27677999823897752,27530867699193336,32497444514123564⟩,⟨10793276594859880,23296911828681068,22263081316128856,28395560736404932,18363250166449164,27116321671970996,26240486166295728,31446365878966812⟩,⟨6993872688271603,20553322001257300,18985993758443800,26938803411161336,14892881946432680,25744970378063220,22812469625016640,29439702488405540⟩,⟨6993867296633731,17297784490184632,17789033494641128,25029382182157716,14892876554794808,23139451913096804,22812464233378768,27848543285744224⟩,⟨7780085044,10888426939847156,15629999835891040,23483062224614492,8896333318612409,19784752478374520,20151902731855228,26248327982940816⟩,⟨5666449696,9552422475320752,15629997722255692,22519494173712464,8896331204977061,18448748013848120,20151900618219880,25500298231135456⟩,⟨5546559792,9552422355430848,15629997602365788,22519494053822560,8896331085087157,18448747893958216,20151900498329976,25500298111245552⟩,⟨2976691088,8183017375898811,7925398451876085,21531836398255512,8736271437633572,17079342914426176,16661666912818568,24733567212252588⟩,⟨2873633784,8183017272841507,7925398348818781,16108412748026508,8320258550721864,16655708261915190,16245654025906862,24581103737100184⟩]
private theorem credit : claim92 pk1_30_10_0_0 mn introIndices startCap (flat92 51113524781507048) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_10_0_0 lg 51113524781507048 ≤ 91117525061404276 := by decide +kernel
theorem cert : Cert pk1_30_10_0_0 vx1 91117525061404276 := approve _ lg mn tickets _ success 51113524781507048 qs92 credit amount
theorem total : totalFee pk1_30_10_0_0 91117525061404276 ≤ 94553990140334724 := by decide +kernel
end pk1_30_10_0_0_v
namespace pk1_30_10_10_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
vx0,
![0,0,13012793889,0],
![0,65863689609,0,0],
vx16,
![581576239313,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![48789013289,765689780394,176635008280,620844068],
![16937447784527,0,0,70020527],
![28152289909088,0,0,0],
![0,377656125775,0,0],
vx21] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984978307,81563293294,14241182623,515608664]
  | some i => match i.val with
    | 1 => ![720380381832,55813834746,13372966715,223247555]
    | 3 => ![1306015224098,70093494324,23206060043,151731643]
    | 4 => ![1008402037768,69915940320,18045609743,168191362]
    | 5 => ![1070774225987,87761579966,17956416215,501611644]
    | 7 => ![957996309937,84148071030,15921308283,508996324]
    | 9 => ![1232237976937,93878027664,20667468983,491041244]
    | 10 => ![856901864937,81563293294,14241182623,515623264]
    | 12 => ![1651141048937,95550727063,24924191296,463615144]
    | 13 => ![860211695937,81563293294,14241182623,515608546]
    | 15 => ![1833986603327,93651416428,20384341403,451643144]
    | 16 => ![2036530346937,130544534698,34171932487,438381964]
    | 17 => ![1440052517657,86176421326,19192981736,477435504]
    | 18 => ![856901864937,81563293294,14241182623,515623264]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt5,rt2,rt0,rt206,rt474,rt311,rt0,rt475,rt476,rt0,rt651,rt2,rt0,rt5,rt3,rt652,rt0,rt477,rt253,rt1,rt1,rt98,rt62] [rt19,rt19,rt19,rt19,rt19,rt19,rt38,rt38,rt215,rt215,rt38,rt12,rt12,rt12,rt254,rt12,rt12,rt12,rt254,rt12,rt255,(138788632,1921325),rt766,rt98,rt62],
quote90 11901 70092703896 6420703400 250083199 994510 173787999 1502289 [rt3,rt0,rt0,rt2,rt2,rt3,rt3,(161153134,1636162),rt2,rt6,(111187531,2429943),rt3,(170873222,1526437),rt2,rt3,rt1,(244721949,1024794),rt904,rt13,rt767,rt290,rt1,rt0,rt186,rt187] [rt107,rt107,rt107,rt107,rt107,rt107,rt653,rt653,rt2,(159660247,1653215),rt653,rt61,rt61,rt61,rt13,rt61,rt61,rt61,rt8,rt61,rt291,(143168453,1855351),rt905,rt186,rt187],
quote90 11901 69915156494 6427534398 237442172 1065916 173205429 1507115 [rt0,rt2,rt0,rt0,rt1,rt768,rt0,rt769,rt0,(146381936,1806945),(90184495,3027146),rt0,rt2,rt0,rt2,rt2,rt2,(133872609,1995377),rt5,(85091460,3215138),rt770,rt1,rt1,rt385,rt386] [rt71,rt71,rt71,rt71,rt71,rt71,rt312,rt312,rt654,rt654,rt312,rt118,rt118,rt118,rt655,rt118,rt118,rt118,rt655,rt118,rt771,(140942677,1888878),(142255669,1869100),rt385,rt386],
quote90 11901 87760792737 5625542445 143728077 1846921 0 0 [rt0,rt1,rt1,rt3,rt1,rt2,rt6,rt772,rt3,rt3,(89122904,3063926),rt6,(146106448,1811095),rt2,rt0,rt2,rt0,(132789618,2011691),rt2,(84847095,3225107),rt773,rt2,(215133818,1191930),rt387,rt388] [rt72,rt72,rt72,rt72,rt72,rt72,rt313,rt313,rt656,rt656,rt313,rt119,rt119,rt119,rt657,rt119,rt119,rt119,rt657,rt119,rt774,(140830176,1890573),(142194577,1870020),rt387,rt388],
quote90 11901 84147287561 5665589375 128590086 2077201 0 0 [rt0,rt1,rt2,rt1,rt2,rt906,(224243724,1140470),rt907,rt0,(131740381,2027496),(81163975,3375366),rt2,(137172827,1945665),rt1,rt0,rt0,rt0,(124670249,2152485),rt1,(79271456,3460109),rt908,rt5,rt1,rt345,rt346] [rt68,rt68,rt68,rt68,rt68,rt68,rt658,rt658,rt909,rt909,rt658,rt216,rt216,rt216,rt910,rt216,rt216,rt216,rt910,rt216,rt911,(139986736,1903278),(140800668,1891017),rt345,rt346],
quote90 11901 93877236894 5355363544 165401039 1587638 0 0 [rt0,rt1,rt3,rt0,rt1,rt0,rt1,rt775,rt5,rt3,(100517651,2702020),rt1,(158896654,1661938),rt5,rt3,rt3,(227569306,1121685),(144414065,1836587),rt5,(92274636,2954732),rt776,rt1,(217943199,1176061),rt281,rt282] [rt46,rt46,rt46,rt46,rt46,rt46,rt314,rt314,rt659,rt659,rt314,rt120,rt120,rt120,rt660,rt120,rt120,rt120,rt660,rt120,rt777,(142037723,1872383),(144051463,1842049),rt281,rt282],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt1,rt0,rt0,rt2,rt1,rt84,rt0,rt52,rt389,rt217,rt218,rt0,rt3,rt5,rt778,rt0,rt0,rt661,rt3,rt256,rt292,rt1,rt1,rt129,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt39,rt39,rt88,rt88,rt39,rt22,rt22,rt22,rt257,rt22,rt22,rt22,rt257,rt22,rt293,(139230675,1914667),rt912,rt129,rt130],
quote90 11901 95549828326 4902172821 202924386 1260898 0 0 [rt0,rt1,rt1,rt0,rt0,rt3,rt0,(173084603,1508116),rt0,rt2,(130080335,2052501),rt2,rt8,rt6,rt2,rt0,rt1,rt0,rt13,rt8,(45294140,6157319),rt2,rt1,(141595490,1879045),(151263575,1749131)] [rt3,rt3,rt3,rt3,rt3,rt3,(89157316,3062734),(89157316,3062734),rt0,rt2,(89157316,3062734),rt478,rt478,rt478,rt13,rt478,rt478,rt478,(117288119,2294264),rt478,(91887206,2968155),(145170600,1825192),(146967026,1798211),(141595490,1879045),(151263575,1749131)],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt0,rt280,rt2,rt274,rt0,rt210,rt108,rt52,rt913,rt479,rt480,rt5,rt3,rt5,rt0,rt5,(184148453,1416454),(117630317,2287692),rt0,rt256,rt779,rt5,rt225,rt283,rt284] [rt7,rt7,rt7,rt7,rt7,rt7,rt121,rt121,rt219,rt219,rt121,rt22,rt22,rt22,rt662,rt22,rt22,rt22,rt662,rt22,rt780,(139255428,1914294),rt912,rt283,rt284],
quote90 11901 93650626486 4601221812 187012233 1392728 0 0 [rt0,rt3,rt3,rt1,rt1,rt2,rt13,(141557865,1879611),rt6,rt13,(142984038,1858128),rt1,rt1,rt6,rt1,rt6,rt0,rt3,rt0,(91498944,2981606),(48642222,5724678),rt1,(217649803,1177718),(142139819,1870845),(151635969,1744877)] [rt663,rt663,rt663,rt663,rt663,rt663,(98001539,2774980),(98001539,2774980),rt2,rt1,(98001539,2774980),rt481,rt481,rt481,(126132343,2124404),rt481,rt481,rt481,(126132343,2124404),rt481,(98679385,2755324),(143857540,1844971),(143857540,1844971),(142139819,1870845),(151635969,1744877)],
quote90 0 130543750966 0 202924386 1260898 0 0 [rt1,rt1,rt1,rt0,rt5,rt0,rt2,rt1,rt3,rt0,rt2,rt1,rt0,rt0,rt2,rt1,rt2,rt0,rt0,(129273167,2064660),rt781,rt1,(231937462,1097010),rt390,rt391] [rt1,rt1,rt0,rt1,rt0,rt1,rt315,rt315,rt1,rt914,rt315,rt122,rt122,rt122,rt782,rt122,rt122,rt122,rt782,rt122,rt783,(148052833,1785807),(153301095,1725856),rt390,rt391],
quote90 11901 86175633844 5584081848 176082331 1483280 0 0 [rt6,rt2,rt3,rt0,rt2,rt0,rt0,(133284537,2004235),rt0,rt2,rt8,rt3,rt6,rt1,rt3,rt2,rt6,rt3,rt3,(88234946,3094690),(41428898,6744777),rt1,(216415233,1184692),(140967082,1888511),(150833659,1754042)] [rt8,rt8,rt8,rt8,rt8,rt8,(78946975,3475505),(78946975,3475505),(165398233,1587670),(165398233,1587670),(78946975,3475505),rt482,rt482,rt482,(107077778,2527962),rt482,rt482,rt482,(107077778,2527962),rt482,(84045877,3257794),(143041540,1857262),(143041540,1857262),(140967082,1888511),(150833659,1754042)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt0,rt1,rt0,rt275,rt1,rt84,rt108,rt52,rt389,rt217,rt218,rt5,rt784,rt5,rt778,rt5,rt3,rt661,rt0,rt256,rt292,rt5,rt1,rt129,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt39,rt39,rt88,rt88,rt39,rt22,rt22,rt22,rt257,rt22,rt22,rt22,rt257,rt22,rt293,(139230675,1914667),rt912,rt129,rt130],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt2,rt0,rt1,rt2,rt1,rt211,rt108,rt52,rt0,rt483,rt484,rt0,(129171297,2066195),rt1,rt2,rt25,rt0,(117398017,2292154),rt0,rt256,rt785,rt5,rt225,rt207,rt285] [rt7,rt7,rt7,rt7,rt7,rt7,rt123,rt123,rt220,rt220,rt123,rt22,rt22,rt22,rt664,rt22,rt22,rt22,rt664,rt22,rt786,rt207,rt912,rt207,rt285]]
private theorem success : checkAll pk1_30_10_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163308577177488,28743192300501808,26756619406302344,39427859975517024,22429274110306692,34574086304748612,35852911288982748,42089080329315024⟩,⟨10163305242777880,23167679386617512,22231167663959596,32227862499548444,19240119737293488,28911522668983460,29602121430233668,36265845053672856⟩,⟨10163304905001082,19460969079100200,16951477516915798,25039550947836272,15315010428915346,23260186252754592,21558575477252960,28294160557913552⟩,⟨10163304660157194,17298721351907684,16951477272071910,23158603393475992,15315010184071458,21412470700041112,21558575232409072,26727745178032320⟩,⟨10163304026694572,16789048097605742,16197235237285430,22056771218386864,14947030584614962,20677802238653880,20531444441142180,25496008005371384⟩,⟨6672940774355421,16789047414920078,15442993153275910,21398305145603560,12816601515983570,20179243332756916,19270520375991288,24445600004891868⟩,⟨5490496181183100,15114237274126146,12937257989237330,20081368452489840,11039200005925658,19298132327958828,16370236550235914,22486572315662080⟩,⟨2830632429752646,12803632993103706,11819751069967192,18366106723584240,9885611248065462,17315209406851810,16370227450036628,21018072344043456⟩,⟨7430205732,9550572465989850,10021927029123512,17253611664687364,6452260268068923,15490423973848182,14101885268434296,19695982563204936⟩,⟨6373168908,8378722938304668,10021925972086688,16366287339483194,6452259211032099,14381445774997952,14101884211397472,19009589200061288⟩,⟨6109111740,8378722674247500,10021925708029520,16366287075426026,6452258946974931,14381445510940784,14101883947340304,19009588936004120⟩,⟨3052931370,7177574935652564,5703900770334469,15456777669374128,5920627236266238,13244740884401672,11624524953669336,18306033766064248⟩,⟨2343686012,7177574226407206,5214529027827591,12392100910548784,5638692042100172,12955827510930166,10853218726241750,18170354195071744⟩]
private theorem credit : claim92 pk1_30_10_10_0 mn introIndices startCap (flat92 44111970399000136) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_10_10_0 lg 44111970399000136 ≤ 78948245307686392 := by decide +kernel
theorem cert : Cert pk1_30_10_10_0 vx1 78948245307686392 := approve _ lg mn tickets _ success 44111970399000136 qs92 credit amount
theorem total : totalFee pk1_30_10_10_0 78948245307686392 ≤ 82384710386616840 := by decide +kernel
end pk1_30_10_10_0_v
namespace pk1_30_10_2_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
vx0,
![0,110226831761,5270339752,0],
![0,0,7742463488,0],
vx16,
![1127387320925,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,167909128072,192477796190,0],
![17891365515676,578793870450,0,468893206],
![30346387114826,357236084426,0,0],
vx0,
![26371851282980,144952265831,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984978307,81563337281,14241182622,515608953]
  | some i => match i.val with
    | 1 => ![720380384170,55813715018,13372966720,223247555]
    | 3 => ![1385615162098,71009989124,21663180526,153083571]
    | 4 => ![1046758386098,69754696789,17440318562,169907151]
    | 5 => ![1102744796147,88282298998,17173274686,503407733]
    | 7 => ![974645137937,84780050290,15576883633,509767493]
    | 9 => ![1260126449124,90660595665,19134579074,495593813]
    | 10 => ![856901864937,81563293294,14241182622,515619173]
    | 12 => ![1653211556937,103095508660,24033239362,476076533]
    | 13 => ![860211695937,81563337281,14241182622,515608953]
    | 15 => ![1503868027637,95550616768,21552007535,483491873]
    | 16 => ![2190864105527,122778244636,30733514902,449383353]
    | 17 => ![1325037958937,90071570837,19943511922,492370133]
    | 18 => ![856901864937,81563293294,14241182622,515619173]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt1,rt2,rt754,rt206,rt2,rt311,rt1,rt475,rt476,rt2,(167718630,1561164),rt1,rt2,rt5,rt0,rt915,rt1,rt633,rt634,rt1,rt1,rt635,rt381] [rt19,rt19,rt19,rt19,rt19,rt19,rt38,rt38,rt215,rt215,rt38,rt12,rt12,rt12,rt248,rt12,rt12,rt12,rt248,rt12,rt12,(149639863,1767679),(149906459,1764633),rt635,rt381],
quote90 11901 71009094114 6385446000 202924386 1260898 176794867 1477377 [rt1,rt0,rt2,rt3,rt2,rt6,rt0,(150438695,1758554),rt2,rt6,(116805031,2303542),rt8,rt0,rt3,rt6,rt0,rt2,(200325026,1282434),rt13,rt636,rt637,rt1,(235392431,1077494),rt638,rt639] [rt665,rt665,rt665,rt665,rt665,rt665,rt666,rt666,rt2,(167726722,1561072),rt666,rt35,rt35,rt35,rt13,rt35,rt35,rt35,rt6,rt35,rt35,(153945551,1718495),(155584688,1699771),rt638,rt639],
quote90 11901 69753914440 6433738060 229477817 1110904 172676360 1511498 [rt1,rt0,rt0,rt2,rt0,(175706979,1486390),rt0,(121113263,2220800),rt0,(150775560,1754706),(92891364,2933365),rt1,rt2,rt1,rt1,rt0,(205764300,1244856),(175929298,1484548),rt1,rt641,rt642,rt25,(231016408,1102213),rt643,rt644] [rt99,rt99,rt99,rt99,rt99,rt99,rt667,rt667,rt916,rt916,rt667,rt36,rt36,rt36,rt249,rt36,rt36,rt36,rt249,rt36,rt36,(152080766,1739796),(152692317,1732810),rt643,rt644],
quote90 11901 88281427370 5604861294 148019432 1786189 0 0 [rt2,rt0,rt0,rt0,rt3,rt6,rt6,(119258794,2256416),rt13,rt3,(91379122,2985758),rt6,(191874958,1352441),rt8,rt1,rt2,rt0,rt0,rt2,(82701527,3312639),(44353428,6290520),rt2,rt0,(150814152,1754265),(156887643,1684887)] [rt140,rt140,rt140,rt140,rt140,rt140,rt668,rt668,rt917,rt917,rt668,rt188,rt188,rt188,(117163078,2296666),rt188,rt188,rt188,(117163078,2296666),rt188,rt188,(151920507,1741627),(152509410,1734900),(150814152,1754265),(156887643,1684887)],
quote90 11901 84779258160 5639749060 130824826 2041287 0 0 [rt2,rt2,rt0,rt5,rt1,(152335879,1736882),rt1,(108172742,2501847),rt0,(133647462,1998769),(82338909,3327432),rt2,(181727634,1436510),rt0,rt0,rt0,rt0,(165164122,1590345),rt0,(78327852,3504882),(42007793,6648420),rt1,(229085388,1113121),(150432800,1758621),(156626748,1687867)] [rt100,rt100,rt100,rt100,rt100,rt100,rt669,rt669,rt918,rt918,rt669,rt189,rt189,rt189,rt919,rt189,rt189,rt189,rt919,rt189,rt189,(150962479,1752570),(151415991,1747390),(150432800,1758621),(156626748,1687867)],
quote90 11901 90659751963 5484060346 169144488 1544877 0 0 [rt1,rt1,rt3,rt1,rt2,(196956305,1310343),rt0,(132878963,2010345),rt1,rt2,(102485802,2644950),rt0,rt0,rt1,rt5,rt3,(217212008,1180191),rt0,rt5,(88074964,3100232),(47235243,5898971),rt25,rt1,(151282675,1748913),(157208176,1681226)] [rt258,rt258,rt258,rt258,rt258,rt258,rt670,rt670,rt920,rt920,rt670,rt190,rt190,rt190,rt921,rt190,rt190,rt190,rt921,rt190,rt190,(152571104,1734195),(153852769,1719555),(151282675,1748913),(157208176,1681226)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt1,rt0,rt2,rt2,rt1,rt84,rt0,rt52,rt389,rt217,rt218,rt0,rt0,rt1,(239070012,1056720),rt2,rt922,(156687290,1687176),rt0,rt392,rt923,rt1,rt1,rt924,rt925] [rt7,rt7,rt7,rt7,rt7,rt7,rt39,rt39,rt88,rt88,rt39,rt73,rt73,rt73,rt393,rt73,rt73,rt73,rt393,rt73,rt73,(150081906,1762629),rt926,rt924,rt925],
quote90 11901 103094698134 4571296744 220488363 1161684 0 0 [rt0,rt1,rt0,rt1,rt0,rt3,rt0,(166897436,1570545),rt0,rt2,rt3,rt6,rt8,rt6,rt2,rt2,rt0,rt0,rt8,(101495951,2673653),(54433019,5101427),rt3,rt1,(152452884,1735545),(158008757,1672081)] [rt671,rt671,rt671,rt671,rt671,rt671,(89257462,3059264),(89257462,3059264),(178680298,1461757),(186999268,1392835),(89257462,3059264),rt394,rt394,rt394,rt8,rt394,rt394,rt394,rt3,rt394,rt394,(155972717,1695338),(157208016,1681227),(152452884,1735545),(158008757,1672081)],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt2,rt280,rt0,rt1,rt1,rt3,rt108,rt52,rt913,rt479,rt480,rt1,(172662879,1511610),rt5,rt2,rt1,rt922,(156925571,1684454),rt2,rt392,(39912403,7006061),rt0,(227701241,1120940),(150092133,1762512),(156393686,1690530)] [rt7,rt7,rt7,rt7,rt7,rt7,rt121,rt121,rt219,rt219,rt121,rt191,rt191,rt191,rt927,rt191,rt191,rt191,rt927,rt191,rt191,rt928,rt926,(150092133,1762512),(156393686,1690530)],
quote90 11901 95549828326 4510509592 197724770 1303976 0 0 [rt0,rt2,rt1,rt1,rt3,rt2,rt2,(149666661,1767373),rt6,rt3,(119687035,2248191),rt2,rt0,rt3,rt5,rt13,rt3,rt6,rt1,rt13,(51698392,5378449),rt0,rt1,(152008291,1740624),(157704595,1675555)] [rt3,rt3,rt3,rt3,rt3,rt3,(82033728,3339883),(82033728,3339883),rt2,rt0,(82033728,3339883),rt485,rt485,rt485,(136565377,1954815),rt485,rt485,rt485,(136565377,1954815),rt485,(77842641,3527905),(153908798,1718914),(155508542,1700641),(152008291,1740624),(157704595,1675555)],
quote90 0 122777460037 0 281958779 881219 0 0 [rt5,rt3,rt5,rt0,rt5,rt1,rt0,(213427126,1201571),rt0,rt1,(168169471,1556014),rt2,rt2,rt0,rt0,rt5,rt0,rt0,rt0,(119852870,2245006),(64277973,4299753),rt5,(244791741,1024400),(154053470,1717262),(159103772,1659572)] [rt116,rt116,rt116,rt116,rt2,rt116,rt672,rt672,rt1,(241483726,1043086),rt672,rt192,rt192,rt192,rt2,rt192,rt192,rt192,(169795333,1537442),rt192,rt192,(160058290,1648669),(161797246,1628804),(154053470,1717262),(159103772,1659572)],
quote90 11901 90070685530 5424880379 177857433 1468574 0 0 [rt3,rt1,rt3,rt0,rt0,rt8,rt1,(138496548,1925725),rt5,(173784108,1502321),(107066708,2528226),rt1,rt3,rt1,rt3,rt3,rt6,rt3,rt8,(90291217,3023449),(48423836,5750611),rt0,rt1,(151475916,1746705),(157340379,1679715)] [rt6,rt6,rt6,rt6,rt6,rt6,(73383731,3749338),(73383731,3749338),(153742933,1720809),(153742933,1720809),(73383731,3749338),rt395,rt395,rt395,(127915380,2090160),rt395,rt395,rt395,(127915380,2090160),rt395,rt395,(152409964,1736036),(154406833,1713225),(151475916,1746705),(157340379,1679715)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt2,rt0,rt1,rt275,rt1,rt84,rt108,rt52,rt389,rt217,rt218,rt1,rt2,rt1,rt0,rt5,rt922,rt3,rt0,rt392,rt923,rt25,(227701241,1120940),rt924,rt925] [rt7,rt7,rt7,rt7,rt7,rt7,rt39,rt39,rt88,rt88,rt39,rt73,rt73,rt73,rt393,rt73,rt73,rt73,rt393,rt73,rt73,(150081906,1762629),rt926,rt924,rt925],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt3,rt280,rt1,rt0,rt0,rt211,rt108,rt52,(230061891,1107605),rt483,rt484,rt1,(172407282,1513728),rt3,rt0,rt1,rt3,rt2,rt0,rt392,(39853320,7016674),rt1,rt1,rt928,(156387114,1690605)] [rt7,rt7,rt7,rt7,rt7,rt7,rt123,rt123,rt220,rt220,rt123,rt193,rt193,rt193,rt929,rt193,rt193,rt193,rt929,rt193,rt193,rt928,rt926,rt928,(156387114,1690605)]]
private theorem success : checkAll pk1_30_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163317414435232,28743201137759552,26756628243560088,39427868812774768,22429282947564436,34574095142006356,35852920126240492,42089089166572768⟩,⟨10163299767217192,23167673911056824,22231162188398908,32227857023987756,19240114261732800,28911517193422772,29602115954672980,36265839578112168⟩,⟨10163299421371578,19460963595470696,16951472033286294,25039545464206768,15315004945285842,23260180769125088,21558569993623456,28294155074284048⟩,⟨10163299265299898,17298715957050388,16951471877214614,23158597998618696,15315004789214162,21412465305183816,21558569837551776,26727739783175024⟩,⟨10163298573490876,16789042644402046,16197229784081734,22056765765183168,14947025131411266,20677796785450184,20531438987938484,25496002552167680⟩,⟨6672935888280308,16789042528844946,15442988267200778,21398300259528428,12816596629908448,20179238446681784,19270515489916164,24445595118816736⟩,⟨2608442789091125,15951739800289400,12937258578651032,20081369041903536,11094276713496438,19298132917372524,16370237139649616,22486572905075772⟩,⟨2608440203177135,12748101801430368,11917304556747820,18366113827283232,9845621636990102,17328439914210896,16370234553735626,21018079447742448⟩,⟨13815533492,9550578851317610,10055530654861684,17242510390940660,6172094124917480,15583058827775186,14101891653762050,19695988948532700⟩,⟨12594329508,8378729159465268,10055529433657700,16360671165309808,6172092903713496,14428338011128540,14101890432558066,19009595421221888⟩,⟨12422158382,8378728987294142,10055529261486568,16360670993138682,6172092731542370,14428337838957414,14101890260386946,19009595249050760⟩,⟨7283021746,7177579165742940,5703905000424845,15456781899464504,5920631466356614,13244745114492048,11624529183759712,18306037996154624⟩,⟨6573776388,7177578456497582,5214533257917967,12392105140639160,5638696272190548,12955831741020542,10853222956332126,18170358425162120⟩]
private theorem credit : claim92 pk1_30_10_2_0 mn introIndices startCap (flat92 44111956172200112) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_10_2_0 lg 44111956172200112 ≤ 82625666449165690 := by decide +kernel
theorem cert : Cert pk1_30_10_2_0 vx1 82625666449165690 := approve _ lg mn tickets _ success 44111956172200112 qs92 credit amount
theorem total : totalFee pk1_30_10_2_0 82625666449165690 ≤ 86062131528096138 := by decide +kernel
end pk1_30_10_2_0_v
namespace pk1_30_10_8_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![0,0,1992758765,0],
![0,83282467629,0,1213378495],
![0,0,9594588615,0],
![294650848796,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![48789013289,769783714418,8965567650,620844068],
![16936072450886,0,167669440630,55859096],
![28153665242729,3663916745,0,0],
![0,369898275006,0,0],
vx29] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx32
  | some i => match i.val with
    | 1 => ![720380381833,55813834746,13372966923,223247555]
    | 3 => ![1306015224099,69797899864,23206060042,162867633]
    | 4 => ![1048628114099,69665670846,17410815458,179718953]
    | 5 => vx4
    | 7 => vx4
    | 9 => ![1406093951138,93416142330,22302980292,470107566]
    | 10 => vx32
    | 12 => ![2008397912188,102709883937,27369862112,421402733]
    | 13 => vx4
    | 15 => ![2123417946138,104867551878,22106276408,413872053]
    | 16 => ![2430280835472,125181884886,35405033432,393780993]
    | 17 => ![2059553576138,98159520872,25044864672,418053493]
    | 18 => vx32
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt1,rt1,rt0,rt2,rt2,rt208,rt0,rt380,rt306,rt1,rt651,rt3,rt2,rt5,(178282131,1465055),rt652,rt1,rt477,rt253,rt5,rt304,rt98,rt62] [rt14,rt14,rt14,rt14,rt14,rt14,rt60,rt60,rt142,rt142,rt60,rt12,rt12,rt12,rt254,rt12,rt12,rt12,rt254,rt12,rt255,(138778346,1921480),rt766,rt98,rt62],
quote90 11901 69797115542 6432075931 202924386 1260898 172818111 1510324 [rt2,rt2,rt2,rt1,rt0,rt8,rt3,rt2,rt0,rt3,(131436324,2032076),rt8,rt0,rt6,rt8,rt0,rt0,rt2,rt6,rt767,rt290,rt2,rt0,rt186,rt187] [rt40,rt40,rt40,rt40,rt40,rt40,rt316,rt316,rt787,rt3,rt316,rt61,rt61,rt61,rt788,rt61,rt61,rt61,rt8,rt61,rt291,(143158168,1855505),rt905,rt186,rt187],
quote90 11901 69664889316 6437163232 229089618 1113097 172384249 1513918 [rt0,rt1,rt0,rt1,rt0,rt755,rt2,(130807314,2041551),rt1,rt0,(113272095,2380225),rt0,(150484509,1758030),rt3,rt1,rt2,rt1,(136768642,1951753),rt5,(83352298,3286090),(35679071,7852989),rt1,(214568429,1195124),rt607,rt608] [rt81,rt81,rt81,rt81,rt81,rt81,rt317,rt317,rt673,rt673,rt317,rt124,rt124,rt124,rt674,rt124,rt124,rt124,rt674,rt124,(72381331,3804073),(141233231,1884501),(141820878,1875650),rt607,rt608],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt0,rt0,rt5,rt2,rt0,rt6,rt6,rt21,rt6,rt6,rt32,rt13,rt158,rt6,rt0,rt1,rt2,rt147,rt2,rt148,rt53,rt2,rt112,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt13,rt10,rt9,rt9,rt9,rt54,rt9,rt9,rt9,rt54,rt9,rt55,rt15,rt149,rt15,rt28],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt3,rt1,rt0,rt1,rt2,rt0,rt76,rt21,rt1,rt77,rt32,rt0,rt158,rt2,rt2,rt1,rt0,rt147,rt0,rt148,rt53,rt5,rt112,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt54,rt9,rt9,rt9,rt54,rt9,rt55,rt15,rt149,rt15,rt28],
quote90 11901 93415347954 5373838729 188737436 1378435 0 0 [rt2,rt1,rt1,rt1,rt1,rt3,rt1,rt2,rt5,rt473,rt309,rt2,(140570436,1894485),rt25,rt0,rt0,rt1,(127758184,2093179),rt1,(88861351,3072987),rt930,rt5,(218160883,1174831),rt675,rt676] [rt4,rt4,rt4,rt4,rt4,rt4,rt91,rt91,rt146,rt146,rt91,rt125,rt125,rt125,rt677,rt125,rt125,rt125,rt677,rt125,rt931,(140297225,1898601),(144195343,1839882),rt675,rt676],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt3,rt2,rt0,rt1,rt0,rt2,rt2,rt21,rt5,rt77,rt32,rt1,rt158,rt5,(238087429,1062271),rt0,rt2,rt147,rt2,rt148,rt53,rt5,rt1,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt54,rt9,rt9,rt9,rt54,rt9,rt55,rt15,rt149,rt15,rt28],
quote90 11901 102709085939 4588207553 202924386 1260898 0 0 [rt3,rt2,rt2,rt0,rt1,rt6,rt1,rt0,rt0,rt6,rt2,rt3,rt2,rt13,rt6,rt2,rt2,(171120596,1524388),rt6,(106732024,2536208),(44416137,6281641),rt2,rt2,(141452745,1881195),(151165918,1750247)] [rt3,rt3,rt3,rt3,rt3,rt3,(100716563,2696252),(100716563,2696252),(156181685,1692951),rt3,(100716563,2696252),rt486,rt486,rt486,(114968805,2339758),rt486,rt486,rt486,rt13,rt486,(90106021,3029865),(144801711,1830748),(147665810,1790228),(141452745,1881195),(151165918,1750247)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt0,rt2,rt1,rt117,rt0,rt1,rt21,rt0,rt77,rt32,rt5,rt158,rt25,rt2,rt5,rt0,rt147,rt2,rt148,rt53,rt1,rt112,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt54,rt9,rt9,rt9,rt54,rt9,rt55,rt15,rt149,rt15,rt28],
quote90 11901 104866758537 4065501901 170456489 1529890 0 0 [rt1,rt1,rt2,rt0,rt2,rt1,rt2,rt3,rt8,rt2,(155062402,1705737),rt0,(197392672,1306728),rt3,rt2,rt6,rt1,(179401374,1455783),rt2,(92311242,2953464),(46522267,5991601),rt1,(217957045,1175982),(141795158,1876037),(151400175,1747571)] [rt678,rt678,rt678,rt678,rt678,rt678,(106280073,2546987),(106280073,2546987),rt2,rt3,(106280073,2546987),rt487,rt487,rt487,(120532315,2231957),rt487,rt487,rt487,(120532315,2231957),rt487,(94378681,2881836),(144060614,1841912),(144060614,1841912),(141795158,1876037),(151400175,1747571)],
quote90 0 125181093413 0 250671290 991188 0 0 [rt0,rt0,rt5,rt0,rt0,rt0,rt2,(245868226,1018319),rt1,rt0,rt0,rt0,rt1,rt0,rt2,rt1,rt0,rt0,rt0,(128746191,2074203),rt789,rt5,(231738140,1098136),rt294,rt295] [rt74,rt74,rt74,rt74,rt74,rt74,rt679,rt679,rt932,rt932,rt679,rt221,rt221,rt221,rt933,rt221,rt221,rt221,rt933,rt221,rt790,(147956873,1786904),(153169352,1727361),rt294,rt295],
quote90 11901 98158711373 5094300531 229769329 1109258 0 0 [rt2,rt6,rt6,rt0,rt1,rt1,rt0,rt3,rt2,rt1,rt6,rt5,rt2,rt1,rt2,rt0,rt3,rt3,rt13,(100362168,2706529),(45352847,6149007),rt2,(221002214,1158781),(141605034,1878901),(151270105,1749056)] [rt6,rt6,rt6,rt6,rt6,rt6,(103190956,2624503),(103190956,2624503),(160018740,1649120),(160018740,1649120),(103190956,2624503),rt488,rt488,rt488,(117443198,2291286),rt488,rt488,rt488,(117443198,2291286),rt488,(92006303,2964028),(145184292,1824985),(146073346,1811593),(141605034,1878901),(151270105,1749056)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt3,rt2,rt0,rt1,rt0,rt87,rt76,rt21,rt1,rt77,rt32,rt5,rt158,rt1,rt1,rt1,rt2,rt147,rt0,rt148,rt53,rt5,rt0,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt54,rt9,rt9,rt9,rt54,rt9,rt55,rt15,rt149,rt15,rt28],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt0,rt0,rt3,rt117,rt3,rt0,rt21,rt1,rt77,rt32,rt5,rt158,rt2,rt1,rt25,rt3,rt147,rt3,rt148,rt53,rt5,rt1,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt54,rt9,rt9,rt9,rt54,rt9,rt55,rt15,rt149,rt15,rt28]]
private theorem success : checkAll pk1_30_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164906485425708,35744790208750032,33758217314550568,46429457883765248,29430872018554916,41575684212996832,42854509197230968,49090678237563248⟩,⟨17164900745046080,30169274888885716,29232763166227784,39229458001816640,26241715239561688,35913118171251660,36603716932501872,43267440555941056⟩,⟨17164899712154200,26462563886253320,23953072324068908,32041145754989380,22316605236068464,30261781059907712,28560170284406052,35295755365066668⟩,⟨16891716448770722,24300315774108296,23953071694272512,30160197815676596,22316604606272068,28414065122241724,28560169654609656,33729339600232920⟩,⟨15925341765367326,23771126691164120,23168473250145904,29056194741061880,21887117394729064,27678000088521608,27530867963817172,32497444778747412⟩,⟨10793276871843028,23296912105664260,22263081593112048,28395561013388124,18363250443432384,27116321948954200,26240486443278900,31446366155950008⟩,⟨7331917333767560,20446516848925196,18985994035426972,26938803688144520,14892882223415854,25744970655046416,22812469901999816,29439702765388732⟩,⟨7331914325227200,17297787150265404,17704525062593612,25029384842238408,14892879214875494,23139454573177504,22812466893459456,27848545945824928⟩,⟨585869249819198,10694737359114520,15630002387329586,23483064776053064,8980322638058381,19756987975900428,20151905283293780,26248330534379384⟩,⟨585867720083182,9454383914127544,15630000857593570,22519497309050360,8980321108322365,18434696220662320,20151903753557764,25500301366473348⟩,⟨585867596102602,9454383790146964,15630000733612990,22519497185069780,8980320984341785,18434696096681740,20151903629577184,25500301242492768⟩,⟨5528013044,8183019927220767,7925401003198041,21531838949577468,8736273988955528,17079345465748132,16661669464140524,24733569763574544⟩,⟨5424955740,8183019824163463,7925400900140737,16108415299348464,8320261102043820,16655710813237146,16245656577228818,24581106288422140⟩]
private theorem credit : claim92 pk1_30_10_8_0 mn introIndices startCap (flat92 51113568489780944) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_10_8_0 lg 51113568489780944 ≤ 87428023456045942 := by decide +kernel
theorem cert : Cert pk1_30_10_8_0 vx1 87428023456045942 := approve _ lg mn tickets _ success 51113568489780944 qs92 credit amount
theorem total : totalFee pk1_30_10_8_0 87428023456045942 ≤ 90864488534976390 := by decide +kernel
end pk1_30_10_8_0_v
namespace pk1_30_12_12_0_v
private def lg : Ledger := ⟨vx1,![867039903889,46172425747,2699214416,231852765],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,284356559],
vx0,
![0,271668182,0,0],
vx0,
![0,119162975729,10313579473,1405159523],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![32837645206,326117195344,1440399293,667487835],
![16939239442823,444722937395,175194608987,0],
![695630204649,0,0,0],
![27454868046144,543911696997,0,0],
![26707074473191,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx10
  | some i => match i.val with
    | 1 => ![720380379527,55813574724,13372966924,223247554]
    | 3 => ![1298610944098,69451828326,23349572639,172567681]
    | 4 => ![998537379785,69399555887,18201280783,192213441]
    | 5 => vx10
    | 7 => vx10
    | 9 => ![1706058732446,102652703816,23368794559,434509586]
    | 10 => vx10
    | 12 => ![2350373885987,114030794502,28417792077,392325806]
    | 13 => vx10
    | 15 => ![2096881878987,109512036850,24894120799,408923086]
    | 16 => ![2772480387827,145079623180,36237751619,364689466]
    | 17 => ![2285797729914,112683292220,27177073240,396553966]
    | 18 => vx10
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt1,rt0,rt0,rt3,rt2,rt0,(111612310,2419812),rt1,rt3,(112026836,2409925),rt5,(125746219,2131820),rt3,rt1,rt3,rt2,(114285116,2356065),rt2,rt477,rt253,rt25,rt304,rt98,rt62] [rt194,rt194,rt194,rt194,rt194,rt194,(77270039,3555075),(77270039,3555075),rt194,rt194,(125945753,2127988),rt12,rt12,rt12,(125945753,2127988),rt12,rt12,rt12,(125945753,2127988),rt12,rt255,(138802031,1921123),rt766,rt98,rt62],
quote90 11901 69451042409 6445390826 247419310 1009557 171682573 1519732 [rt0,rt5,rt2,rt0,rt1,rt3,rt2,rt0,rt2,rt3,rt2,rt0,(171550287,1520828),rt3,rt6,rt1,rt2,(155914386,1696005),rt3,(99622866,2727966),(40256508,6944249),rt3,rt0,(140776475,1891382),(150703259,1755531)] [rt396,rt396,rt396,rt396,rt396,rt396,(117587989,2288505),(117587989,2288505),rt396,rt396,rt6,rt489,rt489,rt489,rt2,rt489,rt489,rt489,rt13,rt489,(81667476,3354825),(143126479,1855983),(145888520,1814377),(140776475,1891382),(150703259,1755531)],
quote90 11901 69398769912 6447401969 239490478 1054345 171511056 1521153 [rt0,rt0,rt3,rt0,rt2,(240235499,1050137),rt0,(145142268,1825618),rt1,(213697282,1200045),(131656829,2028754),rt1,rt3,rt1,rt1,rt2,rt0,(134310818,1988776),rt1,(85517956,3197738),(34761863,8063711),rt25,(215387564,1190497),(139883160,1904838),(150092111,1762513)] [rt6,rt6,rt6,rt6,rt6,rt6,(100483087,2703023),(100483087,2703023),rt6,rt6,(148014699,1786243),rt490,rt490,rt490,(148014699,1786243),rt490,rt490,rt490,(148014699,1786243),rt490,(70520613,3905677),(140882301,1889788),(142362293,1867494),(139883160,1904838),(150092111,1762513)],
quote90 11901 102374920065 5045025991 152672610 1733036 0 0 [rt0,rt3,rt0,rt2,rt1,rt2,rt3,rt259,rt2,rt3,rt260,rt13,rt791,rt30,rt2,rt0,rt2,rt680,rt1,rt681,rt682,rt2,rt1,rt150,rt261] [rt18,rt18,rt18,rt18,rt18,rt18,rt262,rt262,rt18,rt18,rt159,rt23,rt23,rt23,rt8,rt23,rt23,rt23,rt159,rt23,rt683,rt150,rt684,rt150,rt261],
quote90 11901 102374920065 4920289250 152672610 1733036 0 0 [rt2,rt1,rt1,rt1,rt2,rt3,rt1,rt259,rt0,rt0,rt260,rt0,rt791,rt2,rt1,rt0,rt2,rt680,rt0,rt681,rt682,rt5,rt792,rt150,rt261] [rt18,rt18,rt18,rt18,rt18,rt18,rt262,rt262,rt18,rt18,rt159,rt23,rt23,rt23,rt159,rt23,rt23,rt23,rt159,rt23,rt683,rt150,rt684,rt150,rt261],
quote90 11901 102651815961 5004387460 214392539 1196117 0 0 [rt2,rt2,rt0,rt0,rt0,rt5,rt0,(162283236,1623253),rt2,rt0,(120399344,2234511),rt2,(135144068,1976225),rt0,rt1,rt2,(227583573,1121605),(122826401,2187897),rt1,(85431082,3201282),(31840920,8815033),rt25,(217945387,1176048),(139408275,1911991),(149767226,1766224)] [rt8,rt8,rt8,rt8,rt8,rt8,(82104455,3336997),(82104455,3336997),rt934,rt934,(135358514,1972994),rt491,rt491,rt491,(135358514,1972994),rt491,rt491,rt491,(135358514,1972994),rt491,(64594961,4277430),(139689300,1907758),(144052909,1842028),(139408275,1911991),(149767226,1766224)],
quote90 11901 102374920065 5279618403 152672610 1733036 0 0 [rt2,rt2,rt0,rt1,rt2,rt935,rt2,rt259,rt2,rt2,rt260,rt2,rt3,rt1,rt1,rt2,rt2,rt680,rt0,rt681,rt682,rt5,rt792,rt150,rt261] [rt18,rt18,rt18,rt18,rt18,rt18,rt262,rt262,rt18,rt18,rt159,rt23,rt23,rt23,rt159,rt23,rt23,rt23,rt159,rt23,rt683,rt150,rt684,rt150,rt261],
quote90 11901 114030007470 4091734822 202924386 1260898 0 0 [rt1,rt5,rt0,rt1,rt1,rt8,rt0,rt0,rt2,rt3,rt3,rt2,rt3,rt6,rt3,rt2,rt0,(169213374,1544090),rt13,(106113291,2550965),(43638969,6395253),rt0,rt1,(141326393,1883098),(151079477,1751234)] [rt492,rt492,rt492,rt492,rt492,rt492,(114268061,2356471),(114268061,2356471),rt6,rt492,rt13,rt493,rt493,rt493,rt6,rt493,rt493,rt493,rt3,rt493,(88529398,3084488),(144507978,1835173),(147511126,1791995),(141326393,1883098),(151079477,1751234)],
quote90 11901 102374920065 5279618403 152672610 1733036 0 0 [rt3,rt1,rt2,rt1,(244725282,1024775),rt935,rt936,rt259,rt1,rt2,rt260,rt1,rt791,rt1,(236446468,1071540),rt0,rt0,rt680,rt0,rt681,rt682,rt0,rt792,rt150,rt261] [rt18,rt18,rt18,rt18,rt18,rt18,rt262,rt262,rt18,rt18,rt159,rt23,rt23,rt23,rt159,rt23,rt23,rt23,rt159,rt23,rt683,rt150,rt684,rt150,rt261],
quote90 11901 109511247610 3843665597 228386356 1117070 0 0 [rt0,rt0,rt2,rt0,rt0,rt3,rt3,(172875778,1509846),rt13,rt2,(147980363,1786635),rt0,(166102800,1579622),rt3,rt2,rt3,rt0,(150963409,1752560),rt1,(96459396,2819697),(38997278,7171789),rt0,(219526036,1167120),(140571751,1894466),(150563200,1757131)] [rt685,rt685,rt685,rt685,rt685,rt685,rt8,rt8,rt6,rt3,rt3,rt494,rt494,rt494,rt3,rt494,rt494,rt494,rt13,rt494,(79112904,3467632),(142612172,1863730),(145097653,1826290),(140571751,1894466),(150563200,1757131)],
quote90 0 145078830755 0 202924386 1260898 0 0 [rt5,rt2,rt5,rt1,rt25,rt0,rt2,rt5,rt0,rt1,rt0,rt5,rt0,rt1,rt1,rt0,rt1,(199602614,1288419),rt0,(127537837,2097411),(51368159,5414140),rt5,rt1,(142582999,1864169),(151939164,1741414)] [rt686,rt686,rt686,rt686,rt686,rt686,rt0,rt0,rt0,rt2,rt1,rt495,rt495,rt495,(219968289,1164621),rt495,rt495,rt495,rt0,rt495,(104209433,2596373),(147664812,1790240),(152867263,1730812),(142582999,1864169),(151939164,1741414)],
quote90 11901 112682497803 4500673457 249330875 998759 0 0 [rt3,rt3,rt6,rt1,rt0,rt1,rt2,rt30,rt2,rt0,rt3,rt1,rt6,rt0,rt6,rt2,rt6,rt6,rt8,(102714060,2638331),(42456517,6577081),rt2,(221891790,1153756),(141134151,1885994),rt62] [rt397,rt397,rt397,rt397,rt397,rt397,(111187270,2429949),(111187270,2429949),rt397,rt397,rt0,rt496,rt496,rt496,rt0,rt496,rt496,rt496,rt0,rt496,(86130585,3172745),(144025029,1842448),(146661319,1802736),(141134151,1885994),rt62],
quote90 11901 102374920065 5279618403 152672610 1733036 0 0 [rt2,rt2,rt1,(291952954,846092),rt0,rt0,rt936,rt259,rt1,rt3,rt260,rt0,rt791,rt1,rt1,rt0,rt0,rt680,rt5,rt681,rt682,rt5,rt792,rt150,rt261] [rt18,rt18,rt18,rt18,rt18,rt18,rt262,rt262,rt18,rt18,rt159,rt23,rt23,rt23,rt159,rt23,rt23,rt23,rt159,rt23,rt683,rt150,rt684,rt150,rt261],
quote90 11901 102374920065 5279618403 152672610 1733036 0 0 [rt0,rt1,rt0,rt3,rt0,rt3,rt1,rt259,rt0,(188274153,1382273),rt260,rt1,rt791,rt2,rt1,rt2,rt0,rt680,rt2,rt681,rt682,rt5,rt792,rt150,rt261] [rt18,rt18,rt18,rt18,rt18,rt18,rt262,rt262,rt18,rt18,rt159,rt23,rt23,rt23,rt159,rt23,rt23,rt23,rt159,rt23,rt683,rt150,rt684,rt150,rt261]]
private theorem success : checkAll pk1_30_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23696204270006528,42276087993330848,40289515099131384,52960755668346056,35962169803135728,48106981997577648,49385806981811776,55621976022144064⟩,⟨23696200234394668,36700574378234304,35764062655576380,45760757491165232,32773014728910272,42444417660600240,43135016421850448,49798740045289648⟩,⟨23696200023050640,32233854464239924,30484372634965356,38572446065885824,28847905546964900,36793081370804144,35091470595302504,41827055675963104⟩,⟨21174451038591312,30248350771791600,30484369975351748,36691496096755832,28847902887351292,34945363403320940,35091467935688896,40260637881312144⟩,⟨19646160344537184,29600212490305348,29449931951676260,35509470151339980,27754054762801520,34159141106439724,34005056076095040,39023170768889600⟩,⟨15354979549768016,29005850521189104,28224459906422360,34770812349349132,23507744302923592,32678807343171756,32582754623834716,37947941579879200⟩,⟨13162757644604750,23899778411937032,24547460718814616,33123675598454052,19617550556207492,31163531682775128,28709318199603260,35661577088840632⟩,⟨11281828384553262,21321890642769080,23164373796186188,31064582716074832,19617548892016756,28391417999851372,28709316535412524,33992385061965860⟩,⟨7950369072,11904960767908372,20787864472214652,29116044059768728,11355876376587572,23488682175306872,25717290016458848,32149855379411612⟩,⟨5739792072,10444228150271336,20787862261637652,28094179323111476,11355874166010572,21999992136666156,25717287805881848,31360581345159424⟩,⟨5586852344,10444227997331608,20787862108697924,28094179170171748,11355874013070844,21999991983726428,25717287652942120,31360581192219696⟩,⟨5430234692,8946979173477417,10459510335504926,27046769924321840,11355873856453192,20474086803343464,21815378761723424,30551577416334980⟩,⟨5328613932,8946979071856657,10459510233884166,19406483977126892,10815118115488694,19925176814586224,21274623020758924,30384681719856452⟩]
private theorem credit : claim92 pk1_30_12_12_0 mn introIndices startCap (flat92 57644816065330032) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_12_12_0 lg 57644816065330032 ≤ 94090400360629816 := by decide +kernel
theorem cert : Cert pk1_30_12_12_0 vx1 94090400360629816 := approve _ lg mn tickets _ success 57644816065330032 qs92 credit amount
theorem total : totalFee pk1_30_12_12_0 94090400360629816 ≤ 97625252782731504 := by decide +kernel
end pk1_30_12_12_0_v
namespace pk1_30_14_12_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx33,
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
![331300261463,314147112087,11089303434,137047673],
![16936072450886,446294583888,170289207230,55859096],
![696970887739,0,0,0],
![27456694354990,533205344765,0,0],
vx28] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx4
  | some i => match i.val with
    | 1 => ![720380381581,55813574724,13372966923,223247552]
    | 3 => ![1306015224099,69797901022,23206060042,162867633]
    | 4 => ![1003385927154,69653358604,18124768022,182681293]
    | 5 => ![1264476174328,93416142330,15554623824,470108333]
    | 7 => vx4
    | 9 => ![1397556164006,93416261123,22772253576,470107566]
    | 10 => ![1264476174328,93416142330,15554623824,470108333]
    | 12 => ![1952447063038,105975499639,27381968608,425065873]
    | 13 => vx4
    | 15 => ![1769080922138,104067097056,23777412392,437071453]
    | 16 => ![2430280886654,136485785397,35405033432,393780993]
    | 17 => ![2071808146271,105772425829,23859491303,417250493]
    | 18 => vx4
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt1,rt2,rt5,rt0,rt3,rt3,rt208,rt1,rt687,rt688,(232712413,1092633),(102103743,2656029),rt2,(189844333,1369264),rt1,(146231440,1809212),(92797527,2936616),rt1,(59293802,4672101),rt253,rt1,rt304,rt98,rt62] [rt14,rt14,rt14,rt14,rt14,rt14,rt689,rt689,rt14,rt14,(95446018,2849082),rt38,rt38,rt38,rt690,rt38,rt38,rt38,rt690,rt38,rt255,(138778346,1921480),rt766,rt98,rt62],
quote90 11901 69797115542 6432075931 248856049 1001441 172818111 1510324 [rt1,rt0,rt2,rt2,rt2,rt8,rt6,rt0,rt0,rt2,(126226977,2122587),rt2,rt2,rt6,rt6,rt2,rt2,(134959849,1979000),rt3,(86233783,3168535),rt290,rt1,rt2,rt186,rt187] [rt40,rt40,rt40,rt40,rt40,rt40,rt937,rt937,rt40,rt40,rt8,rt126,rt126,rt126,rt3,rt126,rt126,rt126,rt8,rt126,rt291,(143158168,1855505),rt905,rt186,rt187],
quote90 11901 69652575373 6437637002 238483730 1060032 172343845 1514253 [rt1,rt1,rt2,rt0,rt2,(224715031,1137808),rt0,(135765318,1966867),rt5,(170218455,1532609),(104869944,2580619),rt0,(124521795,2155336),rt2,rt3,rt2,(178338203,1464591),(113172293,2382606),rt1,(72312435,3807835),(34850644,8042636),rt5,(215308276,1190945),rt938,rt939] [rt195,rt195,rt195,rt195,rt195,rt195,(93991353,2895255),(93991353,2895255),rt195,rt195,(117899643,2282520),rt497,rt497,rt497,(124719386,2151541),rt497,rt497,rt497,(124719386,2151541),rt497,(70700720,3895842),(140894877,1889598),(142309887,1868283),rt938,rt939],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt1,rt3,rt0,rt0,rt1,rt3,rt3,rt21,rt8,rt13,rt56,rt2,rt263,rt3,rt0,rt2,rt318,rt264,rt0,rt265,rt53,rt0,rt1,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt4,rt4,rt151,rt24,rt24,rt24,rt113,rt24,rt24,rt24,rt113,rt24,rt55,rt15,rt149,rt15,rt28],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt1,rt0,rt0,rt1,rt0,rt3,rt1,rt21,rt0,rt82,rt56,rt0,rt263,rt3,rt0,rt1,rt318,rt264,rt1,rt265,rt53,rt5,rt112,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt4,rt4,rt151,rt24,rt24,rt24,rt113,rt24,rt24,rt24,rt113,rt24,rt55,rt15,rt149,rt15,rt28],
quote90 11901 93415347954 5373838729 187591429 1387929 0 0 [rt3,rt1,rt0,rt2,rt0,rt2,rt0,(158140591,1670575),rt0,(160086615,1648345),(98627815,2756820),rt1,(117515224,2289903),rt1,rt1,rt3,(200108740,1284225),(106804333,2534484),rt5,(74287039,3700013),(33231019,8440590),rt5,rt1,(139634276,1908587),(149921841,1764458)] [rt4,rt4,rt4,rt4,rt4,rt4,(77512433,3543574),(77512433,3543574),(104827193,2581639),(104827193,2581639),(110881954,2437231),rt498,rt498,rt498,(117701697,2286321),rt498,rt498,rt498,(117701697,2286321),rt498,(67415023,4093972),(140233373,1899563),(144516763,1835041),(139634276,1908587),(149921841,1764458)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt3,rt0,rt2,rt0,rt3,rt87,rt0,rt21,rt5,rt82,rt56,rt0,rt263,rt0,rt398,rt1,rt3,rt264,rt0,rt265,rt53,rt1,rt1,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt4,rt4,rt151,rt24,rt24,rt24,rt113,rt24,rt24,rt24,rt113,rt24,rt55,rt15,rt149,rt15,rt28],
quote90 11901 105974711527 4444995355 250671290 991188 0 0 [rt3,rt0,rt0,rt1,rt2,rt6,rt0,rt2,rt1,rt2,(137787367,1936408),rt3,rt30,rt3,rt6,rt1,rt0,(146753278,1801351),rt8,(93769296,2902948),(43391622,6433288),rt1,rt1,(141286180,1883704),(151051965,1751548)] [rt266,rt266,rt266,rt266,rt266,rt266,rt6,rt6,rt3,(146448169,1805947),rt13,rt499,rt499,rt499,rt13,rt499,rt499,rt499,rt6,rt499,(88027611,3101873),(144383269,1837051),(147674102,1790134),(141286180,1883704),(151051965,1751548)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt0,rt0,rt5,rt117,rt0,rt76,rt21,rt2,rt82,rt56,rt793,rt263,rt0,rt398,rt1,rt2,rt264,rt0,rt265,rt53,rt25,rt112,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt4,rt4,rt151,rt24,rt24,rt24,rt113,rt24,rt24,rt24,rt113,rt24,rt55,rt15,rt149,rt15,rt28],
quote90 11901 104066307926 4103734094 218141328 1174941 0 0 [rt0,rt0,rt1,rt2,rt2,rt3,rt8,rt2,rt6,rt6,(124846918,2149092),rt1,rt2,rt3,rt1,rt8,rt3,(133551970,2000207),rt0,(83893800,3263998),(40034005,6984217),rt3,(219688792,1166200),(140740301,1891927),(150678511,1755814)] [rt500,rt500,rt500,rt500,rt500,rt500,(110810155,2438943),(110810155,2438943),rt500,rt3,rt6,rt501,rt501,rt501,rt13,rt501,rt501,rt501,rt2,rt501,(81216089,3373240),(143011917,1857709),(145205228,1824670),(140740301,1891927),(150678511,1755814)],
quote90 0 136484993862 0 202924386 1260898 0 0 [rt1,rt0,rt5,rt0,rt5,rt2,rt0,(245868226,1018319),rt0,rt1,rt0,rt1,rt0,rt0,rt5,rt3,rt1,rt3,rt0,(115750294,2323800),rt789,rt1,(231738140,1098136),rt294,rt295] [rt74,rt74,rt74,rt74,rt74,rt74,rt940,rt940,rt0,rt0,(192818218,1344626),rt222,rt222,rt222,(199637961,1288126),rt222,rt222,rt222,rt0,rt222,rt790,(147956873,1786904),(153169352,1727361),rt294,rt295],
quote90 11901 105771640082 4783139209 202924386 1260898 0 0 [rt3,rt2,rt3,rt0,rt3,rt0,rt2,rt6,rt2,rt0,(146210877,1809521),rt2,rt6,rt2,rt8,rt1,rt8,rt2,rt2,(84118673,3254824),(45577243,6117233),rt3,(219773848,1165720),(141641516,1878351),rt62] [rt691,rt691,rt691,rt691,rt691,rt691,(114709030,2345954),(114709030,2345954),(155401150,1701867),(155401150,1701867),rt3,rt502,rt502,rt502,(147612131,1790842),rt502,rt502,rt502,(147612131,1790842),rt502,(92461531,2948257),(145261446,1823823),(145261446,1823823),(141641516,1878351),rt62],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt2,rt2,rt626,rt2,rt0,rt76,rt21,rt0,rt82,rt56,rt793,rt263,rt0,rt398,rt2,rt318,rt264,rt1,rt265,rt53,rt1,rt112,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt4,rt4,rt151,rt24,rt24,rt24,rt113,rt24,rt24,rt24,rt113,rt24,rt55,rt15,rt149,rt15,rt28],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt2,rt0,rt0,rt0,rt0,rt76,rt21,rt2,rt82,rt56,rt793,rt263,rt2,rt398,rt0,rt318,rt264,rt0,rt265,rt53,rt5,rt112,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt4,rt4,rt151,rt24,rt24,rt24,rt113,rt24,rt24,rt24,rt113,rt24,rt55,rt15,rt149,rt15,rt28]]
private theorem success : checkAll pk1_30_14_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164903745069060,35744787468393380,33758214574193916,46429455143408592,29430869278198264,41575681472640184,42854506456874312,49090675497206592⟩,⟨17164897872025468,30169272015865100,29232760293207176,39229455128796032,26241712366541076,35913115298231044,36603714059481248,43267437682920448⟩,⟨17164897430741168,26462561604840288,23953070042655876,32041143473576352,22316602954655432,30261778778494676,28560168002993040,35295753083653644⟩,⟨16891714199886858,24300313525224428,23953069445388648,30160195566792736,22316602357388204,28414062873357860,28560167405725812,33729337351349064⟩,⟨15925339516483470,23771124442280256,23168471001262040,29056192492178016,21887115145845200,27677997839637744,27530865714933328,32497442529863556⟩,⟨10793274138734368,23296909372555476,22263078860003280,28395558280279360,18363247710323608,27116319215845428,26240483710170164,31446363422841240⟩,⟨7359450592793168,20437814073450408,18985991286883596,26938800939601112,14892879474872428,25744967906503028,22812467153456432,29439700016845320⟩,⟨7359448486648992,17297785304118132,17697639214554158,25029382996091192,14892877368728252,23139452727030292,22812465047312256,27848544099677704⟩,⟨8485376388,10888427645138500,15630000541182382,23483062929905836,8896334023903755,19784753183665864,20151903437146576,26248328688232160⟩,⟨6534413384,9552423343284440,15629998590219378,22519495041676152,8896332072940751,18448748881811804,20151901486183572,25500299099099144⟩,⟨6371739216,9552423180610272,15629998427545210,22519494879001984,8896331910266583,18448748719137636,20151901323509404,25500298936424976⟩,⟨5682906148,8183020082113871,7925401158091145,21531839104470572,8736274143848632,17079345620641236,16661669619033628,24733569918467648⟩,⟨5576954248,8183019976161971,7925401052139245,16108415451346972,8320261254042328,16655710965235654,16245656729227326,24581106440420648⟩]
private theorem credit : claim92 pk1_30_14_12_0 mn introIndices startCap (flat92 51113515558203688) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_14_12_0 lg 51113515558203688 ≤ 86253003458670201 := by decide +kernel
theorem cert : Cert pk1_30_14_12_0 vx1 86253003458670201 := approve _ lg mn tickets _ success 51113515558203688 qs92 credit amount
theorem total : totalFee pk1_30_14_12_0 86253003458670201 ≤ 89689468537600649 := by decide +kernel
end pk1_30_14_12_0_v
namespace pk1_30_14_4_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx33,
vx0,
![0,22721389003,7088305936,0],
vx0,
vx0,
![553259406124,162276355439,0,1794107003],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,726721156530,937452769,0],
![18251009147291,0,195635146224,0],
![30347762448467,514016329410,404247991,0],
vx0,
![26371851282980,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx11
  | some i => match i.val with
    | 1 => ![720380391387,55813537934,13372966804,223247337]
    | 3 => ![1385615162099,70635016728,21663180534,167208851]
    | 4 => ![1046758386099,69754696789,17440318562,184032431]
    | 5 => vx11
    | 7 => vx11
    | 9 => ![1372746013708,95003094660,22723640478,464733251]
    | 10 => vx11
    | 12 => ![2128629911138,105975572625,26333675698,427203951]
    | 13 => vx11
    | 15 => ![1866828778676,106861824284,23071086969,440202331]
    | 16 => ![2578379173856,130420053114,31938492063,404874711]
    | 17 => ![2052376138138,102709892313,24445940864,430989731]
    | 18 => vx11
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt1,rt1,rt2,rt0,rt2,rt1,rt208,rt3,rt687,rt688,(235341025,1077785),(139120803,1916322),rt1,(191988727,1351498),rt2,(147883203,1787745),(126440678,2118482),(216700130,1183082),(59963558,4619135),(32158884,8726084),rt0,(226801536,1126022),rt635,rt381] [rt14,rt14,rt14,rt14,rt14,rt14,rt689,rt689,rt14,rt14,(95446018,2849082),rt399,rt399,rt399,(105224549,2572162),rt399,rt399,rt399,(105224549,2572162),rt399,rt399,(149629577,1767796),(149906459,1764633),rt635,rt381],
quote90 11901 70634125105 6399872640 250671290 991188 175564515 1487570 [rt0,rt0,rt2,rt1,rt0,rt8,rt1,rt762,rt2,rt2,(131844477,2025928),rt8,rt2,rt0,rt6,rt2,rt1,rt2,rt8,(82676473,3313661),(44339991,6292423),rt0,(235392431,1077494),rt638,rt639] [rt63,rt63,rt63,rt63,rt63,rt63,(111002952,2434345),(111002952,2434345),rt63,rt63,rt3,rt400,rt400,rt400,rt8,rt400,rt400,rt400,rt6,rt400,rt400,(153989233,1717996),(155584688,1699771),rt638,rt639],
quote90 11901 69753914440 6433738060 229477817 1110904 172676360 1511498 [rt1,rt0,rt0,rt0,rt1,rt896,rt0,rt763,rt2,(175186665,1490701),(107930810,2507617),rt5,(164974571,1592510),rt1,rt1,rt0,(175365308,1489221),(149938012,1764273),rt1,(71106987,3873658),(38135189,7338442),rt1,(231016408,1102213),rt643,rt644] [rt64,rt64,rt64,rt64,rt64,rt64,(90700730,3009261),(90700730,3009261),rt64,rt64,(121340811,2216429),rt401,rt401,rt401,(124779124,2150394),rt401,rt401,rt401,(124779124,2150394),rt401,rt401,(152070480,1739914),(152692317,1732810),rt643,rt644],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt3,rt2,rt0,rt2,rt0,rt3,rt3,rt21,rt8,rt3,rt56,rt2,rt941,rt8,rt2,rt2,rt2,rt3,rt0,rt692,rt693,rt0,rt3,rt47,rt104] [rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt4,rt4,rt151,rt41,rt41,rt41,rt8,rt41,rt41,rt41,rt276,rt41,rt694,rt47,rt251,rt47,rt104],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt1,rt0,rt0,rt0,rt117,rt3,rt76,rt21,rt1,rt82,rt56,(243472322,1031853),rt941,rt2,rt794,rt1,rt3,rt942,rt3,rt692,rt693,rt5,rt1,rt47,rt104] [rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt4,rt4,rt151,rt41,rt41,rt41,rt276,rt41,rt41,rt41,rt276,rt41,rt694,rt47,rt251,rt47,rt104],
quote90 11901 95002305360 5310361713 184261188 1415520 0 0 [rt1,rt1,rt0,rt1,rt2,rt2,rt3,rt3,rt2,(157244656,1680809),(96876912,2807591),rt2,(152566956,1734242),rt2,rt1,rt0,(201432035,1273262),(138661285,1923244),rt5,(81676509,3354456),(35267070,7944529),rt5,(235014207,1079631),(150411648,1758863),(156612276,1688033)] [rt92,rt92,rt92,rt92,rt92,rt92,(85686815,3190849),(85686815,3190849),rt92,rt92,(108913507,2484179),rt402,rt402,rt402,rt3,rt402,rt402,rt402,(143326603,1852968),rt402,rt402,(150523446,1757585),(155334697,1702626),(150411648,1758863),(156612276,1688033)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt1,rt2,rt2,rt0,rt0,rt3,rt21,rt0,rt82,rt56,rt0,rt3,rt0,rt794,rt2,rt2,rt942,rt1,rt692,rt693,rt25,rt646,rt47,rt104] [rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt4,rt4,rt151,rt41,rt41,rt41,rt276,rt41,rt41,rt41,rt276,rt41,rt694,rt47,rt251,rt47,rt104],
quote90 11901 105974711527 4444995355 202924386 1260898 0 0 [rt2,rt0,rt2,rt2,rt2,rt8,rt3,(182872689,1427023),rt0,rt2,(150220879,1761042),rt6,rt8,rt8,rt8,rt2,rt2,(193080581,1342453),rt3,(91567017,2979248),(49108057,5669360),rt0,rt1,(152661905,1733158),(158151755,1670447)] [rt266,rt266,rt266,rt266,rt266,rt266,rt6,rt6,(159663206,1653182),(159663206,1653182),rt3,rt403,rt403,rt403,rt3,rt403,rt403,rt403,rt6,rt403,rt403,(153524977,1723299),(157807324,1674381),(152661905,1733158),(158151755,1670447)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt5,rt1,rt1,rt1,rt0,rt0,rt21,rt0,rt82,rt56,rt1,rt941,rt0,rt794,rt3,(152992733,1729379),rt3,rt2,rt692,rt693,rt25,rt1,rt47,rt104] [rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt4,rt4,rt151,rt41,rt41,rt41,rt276,rt41,rt41,rt41,rt276,rt41,rt694,rt47,rt251,rt47,rt104],
quote90 11901 106861021254 3970249255 211661278 1211546 0 0 [rt2,rt0,rt0,rt2,rt1,rt1,rt2,(160215823,1646869),rt6,rt3,(131745149,2027424),rt0,rt2,rt6,rt0,rt3,rt0,rt2,rt0,(82628418,3315621),(44314219,6296072),rt0,(235374255,1077597),rt898,rt381] [rt252,rt252,rt252,rt252,rt252,rt252,(110918625,2436356),(110918625,2436356),rt8,rt13,rt8,rt404,rt404,rt404,rt3,rt404,rt404,rt404,rt3,rt404,rt404,(153767430,1720529),(155572674,1699908),rt898,rt381],
quote90 0 130419261221 0 250671290 991188 0 0 [rt5,rt0,rt5,rt0,rt1,rt0,rt0,rt1,rt0,rt0,(181960420,1434581),rt5,rt2,rt0,rt5,rt1,rt2,rt0,rt3,(106922678,2531661),(57343414,4835801),rt0,(244563276,1025690),rt899,rt900] [rt70,rt70,rt70,rt70,rt70,rt70,(153550379,1723009),(153550379,1723009),rt3,rt0,(187628773,1387620),rt405,rt405,rt405,(187628773,1387620),rt405,rt405,rt405,rt0,rt405,rt405,(159915696,1650297),(161646239,1630529),rt899,rt900],
quote90 11901 102709085939 4908314215 202924386 1260898 0 0 [rt6,rt6,rt6,rt0,rt1,rt2,rt1,rt6,rt2,rt0,rt6,rt0,rt6,rt0,rt6,rt2,rt3,rt6,rt6,(86395141,3161952),(47711774,5837059),rt0,(236798974,1069549),(152434898,1735751),(157996452,1672221)] [rt3,rt3,rt3,rt3,rt3,rt3,rt943,rt943,(153943597,1718517),rt2,(151606894,1745209),rt503,rt503,rt503,(151606894,1745209),rt503,rt503,rt503,rt3,rt503,(71839962,3833635),(152631657,1733503),(156514355,1689151),(152434898,1735751),(157996452,1672221)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt3,rt0,rt3,rt1,rt2,rt0,rt1,rt21,rt0,rt82,rt56,rt2,rt3,rt1,rt794,rt0,rt2,rt942,rt1,rt692,rt693,rt1,rt646,rt47,rt104] [rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt4,rt4,rt151,rt41,rt41,rt41,rt276,rt41,rt41,rt41,rt276,rt41,rt694,rt47,rt251,rt47,rt104],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt0,rt2,rt2,rt1,rt2,rt2,rt21,rt1,rt82,rt56,(243472322,1031853),rt941,rt2,rt794,rt0,rt2,rt942,rt2,rt692,rt693,rt5,rt1,rt47,rt104] [rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt4,rt4,rt151,rt41,rt41,rt41,rt276,rt41,rt41,rt41,rt276,rt41,rt694,rt47,rt251,rt47,rt104]]
private theorem success : checkAll pk1_30_14_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164917170650026,35744800893974340,33758227999774876,46429468568989552,29430882703779224,41575694898221144,42854519882455272,49090688922787552⟩,⟨17164899906335770,30169274050175400,29232762327517484,39229457163106328,26241714400851376,35913117332541340,36603716093791552,43267439717230744⟩,⟨17164899560485938,26462563734585056,23953072172400652,32041145603321120,22316605084400200,30261780908239452,28560170132737804,35295755213398408⟩,⟨16891716334994856,24300315660332424,23953071580496652,30160197701900732,22316604492496200,28414065008465856,28560169540833804,33729339486457056⟩,⟨15925342962328894,23771127888125680,23168474447107476,29056195938023448,21887118591690628,27678001285483168,27530869160778752,32497445975708980⟩,⟨10793277803231608,23359042932429048,22263082524500584,28395561944776660,18363251374820892,27097205989457728,26240487374667456,31446367087338540⟩,⟨6930977525789597,20502189778821012,18985994965034608,26956556016431076,14892883153023488,25744971584654028,22812470831607448,29439703694996348⟩,⟨6930971043774749,17243826974982774,17804757703123164,25042871706225472,14892876671008640,23139452029310636,22812464349592600,27848543401958056⟩,⟨7894329532,10888427054091644,15629999950135528,23483062338858980,8896333432856896,19784752592619008,20151902846099716,26248328097185304⟩,⟨5760449152,9552422569320208,15629997816255148,22519494267711920,8896331298976516,18448748107847576,20151900712219336,25500298325134912⟩,⟨5645786236,9552422454657292,15629997701592232,22519494153049004,8896331184313600,18448747993184660,20151900597556420,25500298210471996⟩,⟨2979498820,8183017378706543,7925398454683817,21531836401063244,8736271440441304,17079342917233908,16661666915626300,24733567215060320⟩,⟨2876389044,8183017275596767,7925398351574041,16108412750781768,8320258553477124,16655708264670450,16245654028662122,24581103739855444⟩]
private theorem credit : claim92 pk1_30_14_4_0 mn introIndices startCap (flat92 51113520783371496) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_14_4_0 lg 51113520783371496 ≤ 89763339533529266 := by decide +kernel
theorem cert : Cert pk1_30_14_4_0 vx1 89763339533529266 := approve _ lg mn tickets _ success 51113520783371496 qs92 credit amount
theorem total : totalFee pk1_30_14_4_0 89763339533529266 ≤ 93199804612459714 := by decide +kernel
end pk1_30_14_4_0_v
namespace pk1_30_14_8_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx34,
vx0,
![0,105250608867,1558192438,0],
![0,0,8658467574,0],
![0,0,0,1454832458],
![286832546512,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![130423756545,323780401742,178005695648,555745365],
![16936072450886,447919076335,0,0],
![28153665242729,0,0,0],
![0,369309634490,0,0],
vx29] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx22
  | some i => match i.val with
    | 1 => ![720380386609,55813834745,13372966923,223247288]
    | 3 => ![1306015224099,69797899864,23206060042,162867634]
    | 4 => ![1003385927154,69653358604,18124768022,182681294]
    | 5 => ![1264476174328,93416142330,15554624103,470108334]
    | 7 => vx22
    | 9 => ![1406093951138,93416142330,22302980292,470107566]
    | 10 => vx22
    | 12 => ![1965727667603,102709934444,27604957328,424195714]
    | 13 => ![1264476174328,93416142330,15554624103,470108334]
    | 15 => ![1904241626668,102709876872,23266126232,428222394]
    | 16 => ![2430280834623,125181884886,35405033432,393780994]
    | 17 => ![2036170192138,100913332680,24935027412,419583574]
    | 18 => vx22
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt1,rt2,rt0,rt305,rt2,rt208,(263816144,944986),rt687,rt688,rt5,(118016014,2280285),rt5,rt0,rt0,rt2,(107259478,2523628),rt0,(68534391,4024278),rt253,rt5,rt304,rt98,rt62] [rt14,rt14,rt14,rt14,rt14,rt14,rt319,rt319,rt14,rt14,rt319,rt152,rt152,rt152,rt944,rt152,rt152,rt152,rt944,rt152,rt255,(138778346,1921480),rt766,rt98,rt62],
quote90 11901 69797115542 6432075931 248856049 1001441 172818111 1510324 [rt1,rt3,rt0,rt1,rt2,rt3,rt3,rt0,rt3,rt2,(126226977,2122587),rt3,(164406592,1598998),rt8,rt0,rt1,rt2,(149421801,1770170),rt6,(95474372,2848260),rt290,rt0,rt2,rt186,rt187] [rt40,rt40,rt40,rt40,rt40,rt40,(105065570,2575954),(105065570,2575954),rt40,rt40,rt8,rt223,rt223,rt223,(121914286,2205415),rt223,rt223,rt223,(121914286,2205415),rt223,rt291,(143158168,1855505),rt905,rt186,rt187],
quote90 11901 69652575373 6437637002 238483730 1060032 172343845 1514253 [rt0,rt1,rt0,rt2,rt0,(224715031,1137808),rt5,(135765318,1966867),rt0,(170218455,1532609),(104869944,2580619),rt5,rt3,rt0,rt0,rt1,(201127494,1275785),(127634244,2095559),(294721468,836361),(81553024,3359494),(34850644,8042636),rt5,(215308276,1190945),rt938,rt939] [rt195,rt195,rt195,rt195,rt195,rt195,(87288951,3127464),(87288951,3127464),rt195,rt195,(87288951,3127464),rt504,rt504,rt504,(104137667,2598084),rt504,rt504,rt504,(104137667,2598084),rt504,(70700720,3895842),(140894877,1889598),(142309887,1868283),rt938,rt939],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt0,rt0,rt1,rt2,rt2,rt13,rt6,rt21,rt2,rt3,rt56,rt8,rt695,rt13,rt3,rt2,rt0,rt696,rt2,rt697,rt53,rt1,rt112,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt4,rt13,rt33,rt42,rt42,rt42,rt267,rt42,rt42,rt42,rt267,rt42,rt55,rt15,rt149,rt15,rt28],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt0,rt2,rt0,rt5,rt3,rt0,rt76,rt21,rt1,rt82,rt56,rt0,rt695,rt3,rt0,rt0,rt2,rt696,rt0,rt697,rt53,rt1,rt1,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt4,rt4,rt33,rt42,rt42,rt42,rt267,rt42,rt42,rt42,rt267,rt42,rt55,rt15,rt149,rt15,rt28],
quote90 11901 93415347954 5373838729 188737436 1378435 0 0 [rt1,rt2,rt1,rt3,rt1,rt2,rt0,rt2,rt0,rt2,(99230338,2739348),rt2,(134103805,1991895),rt3,rt1,rt0,(219727265,1165983),(121880953,2206056),rt1,(84773482,3228110),rt930,rt1,rt1,rt675,rt676] [rt4,rt4,rt4,rt4,rt4,rt4,rt698,rt698,rt945,rt945,rt698,rt505,rt505,rt505,(99443517,2733167),rt505,rt505,rt505,(99443517,2733167),rt505,rt931,(140297225,1898601),(144195343,1839882),rt675,rt676],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt2,rt0,rt2,rt2,rt2,rt0,rt21,rt5,rt82,rt56,rt2,rt695,rt1,(226063856,1130189),rt0,(174130261,1499453),rt696,rt2,rt697,rt53,rt5,rt1,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt4,rt4,rt33,rt42,rt42,rt42,rt267,rt42,rt42,rt42,rt267,rt42,rt55,rt15,rt149,rt15,rt28],
quote90 11901 102709085939 4588207553 202924386 1260898 0 0 [rt0,rt2,rt1,rt0,rt2,rt3,rt1,rt2,rt0,rt3,(138724604,1922290),rt3,rt3,rt2,rt6,rt0,rt0,rt2,rt6,(103620813,2612038),(43634804,6395894),rt0,rt1,(141325716,1883108),(151079013,1751239)] [rt3,rt3,rt3,rt3,rt3,rt3,(115468024,2329221),(115468024,2329221),(147444317,1792759),rt2,rt6,rt506,rt506,rt506,(132316740,2018814),rt506,rt506,rt506,rt6,rt506,(88520948,3084781),(144482591,1835555),(147826834,1788389),(141325716,1883108),(151079013,1751239)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt5,rt1,rt1,rt117,rt0,rt1,rt21,rt5,rt82,rt56,rt1,rt695,rt5,rt2,rt0,rt0,rt696,rt0,rt697,rt53,rt5,rt112,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt4,rt4,rt33,rt42,rt42,rt42,rt267,rt42,rt42,rt42,rt267,rt42,rt55,rt15,rt149,rt15,rt28],
quote90 11901 102709085939 4168559547 213450626 1201438 0 0 [rt1,rt0,rt0,rt3,rt3,rt1,rt6,(161570260,1631397),rt6,rt6,(134385428,1987652),rt1,rt2,rt2,rt2,rt8,rt0,(157744712,1675097),rt0,(91733604,2973476),(42508932,6569021),rt0,rt1,(141142673,1885866),(150953787,1752670)] [rt3,rt3,rt3,rt3,rt3,rt3,(111856291,2413993),(111856291,2413993),rt6,rt3,(111856291,2413993),rt507,rt507,rt507,(128705008,2074994),rt507,rt507,rt507,(128705008,2074994),rt507,(86236917,3168407),(144022751,1842482),(144855032,1829945),(141142673,1885866),(150953787,1752670)],
quote90 0 125181093413 0 250671290 991188 0 0 [rt5,rt3,rt5,rt1,rt5,rt0,rt1,rt0,rt5,rt3,rt2,rt1,rt0,rt1,rt1,rt0,rt0,rt0,rt2,(124990884,2146327),rt789,rt1,(231738140,1098136),rt294,rt295] [rt74,rt74,rt74,rt74,rt74,rt74,(142756157,1861561),(142756157,1861561),rt74,rt74,(142756157,1861561),rt508,rt508,rt508,(159604873,1653848),rt508,rt508,rt508,(159604873,1653848),rt508,rt790,(147956873,1786904),(153169352,1727361),rt294,rt295],
quote90 11901 100912550513 4981743556 228761650 1114950 0 0 [rt2,rt8,rt6,rt1,rt0,rt1,rt0,rt13,rt0,rt2,rt8,rt1,rt8,rt2,rt8,rt1,rt3,rt3,rt2,(96305937,2824147),(44924675,6209634),rt1,(220888393,1159424),(141535422,1879949),(151222481,1749600)] [rt699,rt699,rt699,rt699,rt699,rt699,(119605856,2249750),(119605856,2249750),(152728030,1732402),rt2,(119605856,2249750),rt509,rt509,rt509,(136454572,1956484),rt509,rt509,rt509,(136454572,1956484),rt509,(91137681,2994122),(145009414,1827620),(145998115,1812726),(141535422,1879949),(151222481,1749600)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt3,rt0,rt5,rt1,rt87,rt76,rt21,rt5,rt82,rt56,rt5,rt695,rt5,rt1,rt1,rt2,rt696,rt0,rt697,rt53,rt5,rt1,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt4,rt4,rt33,rt42,rt42,rt42,rt267,rt42,rt42,rt42,rt267,rt42,rt55,rt15,rt149,rt15,rt28],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt1,rt0,rt1,rt0,rt0,rt3,rt21,rt1,rt82,rt56,rt5,rt695,rt1,rt2,rt2,rt6,rt696,rt0,rt697,rt53,rt25,rt1,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt4,rt4,rt33,rt42,rt42,rt42,rt267,rt42,rt42,rt42,rt267,rt42,rt55,rt15,rt149,rt15,rt28]]
private theorem success : checkAll pk1_30_14_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164910289272940,35744794012597264,33758221118397800,46429461687612480,29430875822402148,41575688016844064,42854513001078200,49090682041410480⟩,⟨17164904545852124,30169278689691760,29232766967033828,39229461802622688,26241719040367732,35913121972057704,36603720733307912,43267444356747104⟩,⟨17164904104567824,26462568278666944,23953076716482532,32041150147403004,22316609628482088,30261785452321336,28560174676819676,35295759757480292⟩,⟨16891720841184346,24300320166521920,23953076086686136,30160202208090220,22316608998685692,28414069514655348,28560174047023280,33729343992646544⟩,⟨15925346252536226,23771131178333020,23168477737314804,29056199228230780,21887121881897964,27678004575690508,27530872450986072,32497449265916312⟩,⟨10793281359011948,23296916592833160,22263086080280948,28395565500557024,18363254930601256,27116326436123096,26240490930447808,31446370643118908⟩,⟨9364600905193420,19804287906065704,18985993505088208,26938803157805752,14892881693077072,25744970124707648,22812469371661048,29439702235049964⟩,⟨7435686156188472,17297785176315140,17678579637415462,25029382868288144,14892877240925216,23139452599227240,22812464919509192,27848543971874664⟩,⟨8357573340,10888427517335452,15630000413379322,23483062802102800,8896333896100704,19784753055862816,20151903309343516,26248328560429120⟩,⟨6135942784,9552422944813840,15629998191748766,22519494643205556,8896331674470148,18448748483341208,20151901087712960,25500298700628544⟩,⟨6012604048,9552422821475104,15629998068410030,22519494519866820,8896331551131412,18448748360002472,20151900964374224,25500298577289808⟩,⟨5531339408,8183019930547131,7925401006524405,21531838952903832,8736273992281892,17079345469074496,16661669467466888,24733569766900908⟩,⟨5428282104,8183019827489827,7925400903467101,16108415302674828,8320261105370184,16655710816563510,16245656580555182,24581106291748504⟩]
private theorem credit : claim92 pk1_30_14_8_0 mn introIndices startCap (flat92 51113570949484072) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_14_8_0 lg 51113570949484072 ≤ 86855975950517689 := by decide +kernel
theorem cert : Cert pk1_30_14_8_0 vx1 86855975950517689 := approve _ lg mn tickets _ success 51113570949484072 qs92 credit amount
theorem total : totalFee pk1_30_14_8_0 86855975950517689 ≤ 90292441029448137 := by decide +kernel
end pk1_30_14_8_0_v
namespace pk1_30_18_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![0,164341282658,3880802583,0],
![0,0,0,1213378495],
vx0,
![1291938176952,0,7706561881,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,529847930853,128664863964,0],
![9144780401149,0,0,1584841937],
![6640520211057,132613261976,54039964812,0],
![29752458726472,400337558525,0,0],
![26577749408260,161759557615,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx17
  | some i => match i.val with
    | 1 => ![720380386105,55813734191,13372967288,223247555]
    | 3 => ![1434749249845,69078160550,20710816328,154519344]
    | 4 => ![1074197921099,68485859116,17007305408,156904459]
    | 5 => ![1264476174328,93416212851,15554623811,470108540]
    | 7 => vx17
    | 9 => ![1406093951138,93416212851,22302980331,470108540]
    | 10 => vx17
    | 12 => ![2280825672138,109499246441,25869598314,294948022]
    | 13 => vx17
    | 15 => ![2006526688048,107065768266,23052056691,310719082]
    | 16 => ![2667826645860,125036205960,29844793510,235244970]
    | 17 => ![2090055617728,107453149332,23910047498,308208570]
    | 18 => vx17
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt3,rt0,rt0,rt0,rt0,rt305,rt0,rt208,rt1,rt3,rt306,rt0,rt1,rt0,rt0,rt1,rt0,rt3,rt3,rt795,rt796,rt1,rt753,rt137,rt97] [rt14,rt14,rt14,rt14,rt14,rt14,rt60,rt60,rt142,rt142,rt60,rt12,rt12,rt12,rt296,rt12,rt12,rt12,rt296,rt12,rt12,(106198993,2548921),rt335,rt137,rt97],
quote90 11901 69077374201 6459767419 202924386 1260898 170456489 1529890 [rt1,rt2,rt1,rt0,rt0,rt6,rt2,rt3,rt1,rt6,(140521306,1895225),rt8,rt0,rt6,rt6,rt0,rt2,rt1,rt2,rt797,rt798,rt2,rt0,rt579,rt580] [rt48,rt48,rt48,rt48,rt48,rt48,rt320,rt320,rt946,rt946,rt320,rt44,rt44,rt44,rt6,rt44,rt44,rt44,rt2,rt44,rt44,(111224917,2429051),(148238592,1783685),rt579,rt580],
quote90 11901 68485077700 6482555565 170456489 1529890 168389101 1553505 [rt0,rt1,rt0,rt0,rt0,rt809,rt1,rt947,rt0,rt0,(115076597,2337188),rt2,rt2,rt0,rt2,rt1,rt2,rt1,rt1,rt799,rt800,rt5,(220440271,1161955),rt581,rt582] [rt49,rt49,rt49,rt49,rt49,rt49,rt321,rt321,rt700,rt700,rt321,rt45,rt45,rt45,rt297,rt45,rt45,rt45,rt297,rt45,rt45,(108688266,2489551),(145701940,1817188),rt581,rt582],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt0,rt1,rt0,rt2,rt0,rt13,rt3,rt21,rt6,rt6,rt32,rt8,rt0,rt6,rt2,rt0,rt0,rt298,rt1,rt153,rt154,rt0,rt1,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt11,rt11,rt11,rt66,rt11,rt11,rt11,rt8,rt11,rt11,rt510,rt155,rt58,rt59],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt2,rt0,rt1,rt626,rt2,rt0,rt76,rt21,rt0,rt77,rt32,rt0,rt1,rt1,rt2,rt2,rt0,rt298,rt0,rt153,rt154,rt5,rt226,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt11,rt11,rt11,rt66,rt11,rt11,rt11,rt66,rt11,rt11,rt510,rt155,rt58,rt59],
quote90 11901 93415347954 5373838729 188737436 1378435 0 0 [rt0,rt0,rt0,rt0,rt1,rt1,rt0,rt764,(324541741,731549),rt2,rt309,rt3,rt0,rt1,rt0,rt0,(228988781,1113667),rt0,rt1,(92850204,2934791),(50755300,5480378),rt5,(224450870,1139300),rt948,rt949] [rt4,rt4,rt4,rt4,rt4,rt4,rt91,rt91,rt146,rt146,rt91,rt109,rt109,rt109,rt701,rt109,rt109,rt109,rt701,rt109,rt109,rt510,(148352782,1782381),rt948,rt949],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt3,rt0,rt1,rt1,rt2,rt2,rt2,rt21,rt1,rt77,rt32,rt2,rt0,rt25,rt0,rt2,rt801,rt298,rt0,rt153,rt154,rt5,rt226,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt11,rt11,rt11,rt66,rt11,rt11,rt11,rt66,rt11,rt11,rt510,rt155,rt58,rt59],
quote90 11901 109498409536 4290465535 237335695 1066517 0 0 [rt2,rt1,rt0,rt0,rt0,rt6,rt0,rt2,rt0,rt13,(166170926,1578844),rt6,rt6,rt3,rt2,rt0,rt0,rt1,rt6,(102621760,2641008),(66772507,4133977),rt2,rt1,(146421182,1806354),(154301606,1714427)] [rt2,rt2,rt2,rt2,rt2,rt2,rt802,rt802,rt0,rt0,rt8,rt196,rt196,rt196,rt3,rt196,rt196,rt196,rt6,rt196,rt196,(113018197,2386281),(150795671,1754476),(146421182,1806354),(154301606,1714427)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt5,rt1,rt1,rt117,rt2,rt1,rt21,(293485185,840706),rt3,rt32,(291849295,846456),rt2,rt5,rt1,rt5,rt0,rt0,rt0,rt153,rt154,rt0,rt226,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt11,rt11,rt11,rt66,rt11,rt11,rt11,rt66,rt11,rt11,rt510,rt155,rt58,rt59],
quote90 11901 107064979962 3960507507 211486688 1212532 0 0 [rt2,rt1,rt0,rt1,rt0,rt0,rt8,rt2,rt6,rt2,(146813205,1800448),rt2,rt1,rt3,rt1,rt6,rt2,rt0,rt0,(94902468,2864843),(61749821,4477873),rt1,(225227115,1134916),(145604597,1818654),(153742952,1720809)] [rt156,rt156,rt156,rt156,rt156,rt156,rt702,rt702,rt2,rt6,rt702,rt197,rt197,rt197,rt2,rt197,rt197,rt197,(163117020,1613729),rt197,rt197,(111852173,2414091),(148865848,1776520),(145604597,1818654),(153742952,1720809)],
quote90 0 125035419978 0 273805372 909876 0 0 [rt25,rt0,rt5,rt1,rt1,rt2,rt0,(207255449,1236433),rt0,rt0,rt0,rt0,rt2,rt0,rt0,rt25,rt2,rt1,rt0,(113512705,2374487),(73858881,3723392),rt5,(232266220,1095153),(147573279,1791285),(155089795,1705424)] [rt79,rt79,rt79,rt79,rt79,rt79,rt322,rt322,rt950,rt950,rt322,rt110,rt110,rt110,rt0,rt110,rt110,rt110,rt0,rt110,rt110,(116504733,2309310),(153518407,1723374),(147573279,1791285),(155089795,1705424)],
quote90 11901 107452343706 4714444232 219358159 1168068 0 0 [rt3,rt3,rt3,rt0,rt0,rt1,rt0,rt8,rt3,rt0,rt2,rt2,rt6,rt2,rt3,rt0,rt2,rt3,rt30,(97253126,2796682),(63279316,4370079),rt5,rt1,(145853262,1814908),(153913072,1718866)] [rt703,rt703,rt703,rt703,rt703,rt703,(104666338,2585475),(104666338,2585475),(162306622,1622986),(162306622,1622986),(104666338,2585475),rt406,rt406,rt406,(167157302,1567576),rt406,rt406,rt406,(167157302,1567576),rt406,rt406,(112216560,2405400),(149453513,1769807),(145853262,1814908),(153913072,1718866)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt2,rt2,rt5,rt2,rt0,rt76,rt21,rt5,rt3,rt32,(291849295,846456),rt1,rt5,rt1,rt5,rt2,rt298,rt0,rt153,rt154,rt5,rt226,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt11,rt11,rt11,rt66,rt11,rt11,rt11,rt66,rt11,rt11,rt510,rt155,rt58,rt59],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt0,rt0,rt2,rt1,rt2,rt0,rt21,rt1,rt77,rt32,rt0,rt0,rt0,rt0,rt1,rt801,rt0,rt0,rt153,rt154,rt5,rt226,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt11,rt11,rt11,rt66,rt11,rt11,rt11,rt66,rt11,rt11,rt510,rt155,rt58,rt59]]
private theorem success : checkAll pk1_30_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164924889358438,35744808612682764,33758235718483300,46429476287697976,29430890422487648,41575702616929568,42854527601163696,49090696641495976⟩,⟨17164924630528746,30169298774368376,29232787051710460,39229481887299312,26241739125044352,35913142056734324,36603740817984528,43267464441423728⟩,⟨17164923545955266,26462587720054384,23953096157869976,32041169588790452,22316629069869528,30261804893708776,28560194118207124,35295779198867744⟩,⟨16891740316616648,24300339641954220,23953095562118440,30160221683522524,22316628474117992,28414088990087648,28560193522455588,33729363468078852⟩,⟨15925360849897382,23771145775694164,23168492334675952,29056213825591928,21887136479259112,27678019173051656,27530887048347224,32497463863277468⟩,⟨10793295685366286,23296930919187488,22263100406635244,28395579826911324,18363269256955556,27116340762477400,26240505256802120,31446384969473232⟩,⟨9364607974117938,19804294974990208,18986000574012716,26938810226730260,14892888762001574,25744977193632136,22812476440585556,29439709303974476⟩,⟨6443725847105916,17297793027879484,17926579529141538,25029390719852488,14892885092489554,23139460450791568,22812472771073536,27848551823439000⟩,⟨431938747419877,10745635358901648,15630007415714562,23483069804438036,8958259985456795,19764288849836060,20151910311678748,26248335562764348⟩,⟨431938357448645,9480150722122836,15630007025743330,22519503477200116,8958259595485563,18438395347671052,20151909921707516,25500307534623104⟩,⟨431938229815493,9480150594489684,15630006898110178,22519503349566964,8958259467852411,18438395220037900,20151909794074364,25500307406989952⟩,⟨12924524644,8183027323732367,7925408399709641,21531846346089068,8736281385467128,17079352862259732,16661676860652124,24733577160086144⟩,⟨12819665868,8183027218873591,7925408294850865,16108422694058592,8320268496753948,16655718207947274,16245663971938946,24581113683132268⟩]
private theorem credit : claim92 pk1_30_18_0_0 mn introIndices startCap (flat92 51113567872577344) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_18_0_0 lg 51113567872577344 ≤ 91215347203836316 := by decide +kernel
theorem cert : Cert pk1_30_18_0_0 vx1 91215347203836316 := approve _ lg mn tickets _ success 51113567872577344 qs92 credit amount
theorem total : totalFee pk1_30_18_0_0 91215347203836316 ≤ 94651812282766764 := by decide +kernel
end pk1_30_18_0_0_v
namespace pk1_30_18_16_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![0,0,3880802583,0],
vx0,
![0,0,7706561881,0],
![1291938176952,164341282658,0,1213378495],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,433893548780,116495210204,0],
![5469566930429,0,0,1916834214],
![37229395500008,144609430595,53871065132,0],
![0,646055329593,0,0],
![26838815956501,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx12
  | some i => match i.val with
    | 1 => ![720380386105,55813566986,13372966868,223247555]
    | 3 => ![1434749249845,71754603473,20710816074,147170786]
    | 4 => ![1074197921099,68485859116,17007305448,156904459]
    | 5 => vx12
    | 7 => vx12
    | 9 => ![1406093951138,93416193260,22302980668,470108583]
    | 10 => vx12
    | 12 => ![2280825672138,109499259113,25869598314,294948022]
    | 13 => vx12
    | 15 => ![2006526688048,107065768266,23052056691,310719082]
    | 16 => ![2667826645860,125036205960,29844793778,235244970]
    | 17 => ![2083018468852,108891980521,23837764451,298883694]
    | 18 => vx12
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt2,rt1,rt1,rt3,rt2,rt0,rt208,rt0,rt380,rt306,rt2,rt2,rt0,rt2,rt5,rt0,rt0,rt0,rt795,rt796,rt806,rt451,rt127,rt114] [rt14,rt14,rt14,rt14,rt14,rt14,rt60,rt60,rt142,rt142,rt60,rt12,rt12,rt12,rt296,rt12,rt12,rt12,rt296,rt12,rt12,rt808,rt300,rt127,rt114],
quote90 11901 71753820976 6356793214 202924386 1260898 179238472 1457132 [rt2,rt0,rt2,rt1,rt2,rt6,rt0,(153723987,1721026),rt2,rt3,(140521306,1895225),rt8,rt0,rt3,rt2,rt1,rt1,rt2,rt3,rt797,rt798,rt2,(211492040,1212502),rt554,rt555] [rt48,rt48,rt48,rt48,rt48,rt48,rt320,rt320,rt946,rt2,rt320,rt44,rt44,rt44,rt3,rt44,rt44,rt44,rt3,rt44,rt44,(102889557,2633242),(139787547,1906278),rt554,rt555],
quote90 11901 68485077700 6482555565 202924386 1260898 168389101 1553505 [rt1,rt2,rt0,rt1,rt3,rt1,rt1,rt947,rt0,rt0,(115076597,2337188),rt1,rt0,rt1,rt0,rt1,rt3,rt0,rt1,rt799,rt800,rt810,(207654205,1234181),rt323,rt324] [rt49,rt49,rt49,rt49,rt49,rt49,rt321,rt321,rt700,rt700,rt321,rt45,rt45,rt45,rt297,rt45,rt45,rt45,rt297,rt45,rt45,rt812,rt813,rt323,rt324],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt3,rt1,rt5,rt1,rt1,rt30,rt3,rt21,rt3,rt2,rt32,rt6,rt0,rt8,rt1,rt0,rt801,rt298,rt0,rt153,rt154,rt3,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt11,rt11,rt11,rt8,rt11,rt11,rt11,rt66,rt11,rt11,rt128,rt50,rt26,rt27],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt3,rt0,rt0,rt5,rt1,rt0,rt76,rt21,rt1,rt77,rt32,rt2,rt1,rt1,rt0,rt1,rt0,rt298,rt2,rt153,rt154,rt205,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt11,rt11,rt11,rt66,rt11,rt11,rt11,rt66,rt11,rt11,rt128,rt50,rt26,rt27],
quote90 11901 93415347954 5373838729 188737436 1378435 0 0 [rt1,rt2,rt3,rt0,rt0,rt0,rt0,rt2,(324541741,731549),rt473,rt309,rt0,rt0,rt1,rt1,rt0,(228988781,1113667),(199557128,1288795),rt5,(92850204,2934791),(50755300,5480378),(181185758,1440999),(211664805,1211526),rt407,rt408] [rt4,rt4,rt4,rt4,rt4,rt4,rt91,rt91,rt146,rt146,rt91,rt109,rt109,rt109,rt701,rt109,rt109,rt109,rt701,rt109,rt109,rt128,rt951,rt407,rt408],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt0,rt0,rt3,rt1,rt0,rt2,rt21,rt1,rt77,rt32,rt1,rt0,rt5,(238087579,1062270),rt3,rt3,rt0,rt0,rt153,rt154,rt205,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt11,rt11,rt11,rt66,rt11,rt11,rt11,rt66,rt11,rt11,rt128,rt50,rt26,rt27],
quote90 11901 109498409536 4290465535 237335695 1066517 0 0 [rt5,rt0,rt3,rt1,rt3,rt2,rt0,rt2,rt2,rt3,(166170926,1578844),rt8,rt3,rt6,rt3,rt1,rt2,rt1,rt8,(102621760,2641008),(66772507,4133977),(200416548,1281675),rt0,rt952,rt953] [rt2,rt2,rt2,rt2,rt2,rt2,rt802,rt802,(176615813,1478861),rt0,rt802,rt196,rt196,rt196,rt3,rt196,rt196,rt196,rt0,rt196,rt196,(104098574,2599017),(142344626,1867760),rt952,rt953],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt3,rt5,rt0,rt626,rt117,rt87,rt76,rt21,rt5,rt77,rt32,rt5,rt0,rt5,rt0,rt5,rt0,rt0,rt0,rt153,rt154,rt205,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt11,rt11,rt11,rt66,rt11,rt11,rt11,rt66,rt11,rt11,rt128,rt50,rt26,rt27],
quote90 11901 107064979962 3960507507 211486688 1212532 0 0 [rt0,rt1,rt2,rt1,rt2,rt1,rt6,rt2,rt2,rt8,(146813205,1800448),rt0,rt0,rt0,rt5,rt6,rt2,rt2,rt0,(94902468,2864843),(61749821,4477873),rt0,rt1,rt954,rt955] [rt156,rt156,rt156,rt156,rt156,rt156,rt702,rt702,rt6,rt8,rt702,rt197,rt197,rt197,rt3,rt197,rt197,rt197,rt2,rt197,rt197,(103254280,2622666),(140414803,1896830),rt954,rt955],
quote90 0 125035419978 0 250671290 991188 0 0 [rt25,rt2,rt1,rt0,rt5,rt3,rt1,(207255449,1236433),rt1,rt0,(193482220,1339125),rt0,rt1,rt0,rt2,rt5,rt2,rt2,rt0,(113512705,2374487),(73858881,3723392),(208924683,1227004),(219480155,1167379),rt815,rt816] [rt79,rt79,rt79,rt79,rt79,rt79,rt322,rt322,rt950,rt950,rt322,rt110,rt110,rt110,rt0,rt110,rt110,rt110,rt0,rt110,rt110,(108169373,2501927),(145067363,1826747),rt815,rt816],
quote90 11901 108891153956 4655636102 202924386 1260898 0 0 [rt3,rt8,rt3,rt2,rt0,rt1,rt0,rt6,rt0,rt2,rt6,rt1,rt3,rt3,rt8,rt2,rt6,rt2,rt8,(97055092,2802424),(63150462,4379153),(196067800,1317704),rt0,rt956,rt2] [rt268,rt268,rt268,rt268,rt268,rt268,(104325959,2593593),(104325959,2593593),(161778795,1629015),(161778795,1629015),(104325959,2593593),rt409,rt409,rt409,(166816923,1571464),rt409,rt409,rt409,(166816923,1571464),rt409,rt409,(103906194,2603763),(140952959,1888723),rt956,rt2],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt0,rt0,rt5,rt1,rt2,rt1,rt21,rt5,rt77,rt32,rt5,rt1,rt5,rt1,rt5,rt0,rt3,rt3,rt153,rt154,rt205,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt11,rt11,rt11,rt66,rt11,rt11,rt11,rt66,rt11,rt11,rt128,rt50,rt26,rt27],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt0,rt1,rt0,rt1,rt0,rt1,rt21,rt1,rt2,rt32,rt0,rt0,rt0,rt0,rt5,rt3,rt298,rt0,rt153,rt154,rt205,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt11,rt11,rt11,rt66,rt11,rt11,rt11,rt66,rt11,rt11,rt128,rt50,rt26,rt27]]
private theorem success : checkAll pk1_30_18_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164921084465366,35744804807789692,33758231913590228,46429472482804904,29430886617594576,41575698812036496,42854523796270624,49090692836602904⟩,⟨17164920580998322,30169294724837952,29232783002180036,39229477837768896,26241735075513928,35913138007203900,36603736768454112,43267460391893312⟩,⟨17164919485733322,26462583659832440,23953092097648032,32041165528568508,22316625009647584,30261800833486832,28560190057985188,35295775138645788⟩,⟨16891736256391848,24300335581729420,23953091501893640,30160217623297724,22316624413893192,28414084929862848,28560189462230796,33729359407854048⟩,⟨15925358017845072,23771142943641860,23168489502623648,29056210993539624,21887133647206808,27678016340999352,27530884216294928,32497461031225164⟩,⟨10793292942648982,23296928176470096,22263097663917904,28395577084193984,18363266514238240,27116338019760056,26240502514084784,31446382226755880⟩,⟨9364606919538256,19804293920410524,18985999519433052,26938809172150568,14892887707421918,25744976139052480,22812475386005892,29439708249394792⟩,⟨6443724059489049,17297791240262576,17926577741524642,25029388932235580,14892883304872674,23139458663174684,22812470983456648,27848550035822104⟩,⟨227447827800746,10813240584290436,15630005930227156,23483068318950612,8928943581090356,19773979235488240,20151908826191344,26248334077276936⟩,⟨227447437829506,9514369917449296,15630005540255916,22519501991712692,8928943191119116,18443299624118492,20151908436220104,25500306049135684⟩,⟨227447301540494,9514369781160284,15630005403966904,22519501855423680,8928943054830104,18443299487829480,20151908299931092,25500305912846672⟩,⟨11152700468,8183025551908191,7925406627885465,21531844574264892,8736279613642952,17079351090435556,16661675088827948,24733575388261968⟩,⟨11049302096,8183025448509819,7925406524487093,16108420923694820,8320266726390176,16655716437583502,16245662201575174,24581111912768496⟩]
private theorem credit : claim92 pk1_30_18_16_0 mn introIndices startCap (flat92 51113531436598472) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_18_16_0 lg 51113531436598472 ≤ 89236937052707884 := by decide +kernel
theorem cert : Cert pk1_30_18_16_0 vx1 89236937052707884 := approve _ lg mn tickets _ success 51113531436598472 qs92 credit amount
theorem total : totalFee pk1_30_18_16_0 89236937052707884 ≤ 92673402131638332 := by decide +kernel
end pk1_30_18_16_0_v
namespace pk1_30_18_2_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
vx0,
![0,0,12496138299,0],
vx0,
![0,146922504638,516672675,0],
![1578863567468,0,0,935081087],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,529533948424,0,0],
![9151181566508,0,128664863964,1596182422],
![6209524265632,120343371754,54039964812,0],
![30177053506539,562318355723,0,0],
vx27] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984978307,81563335901,14241182568,515609097]
  | some i => match i.val with
    | 1 => ![720380386105,55813566986,13372967288,223247555]
    | 3 => ![1434749249845,71754603473,20710816328,147170786]
    | 4 => ![1074197921098,68485859116,17007305408,156904459]
    | 5 => ![1121956160867,85866458154,16702679881,456901037]
    | 7 => ![987156799937,83445955740,15318047220,489926237]
    | 9 => ![1264604741576,90071472128,18888433420,404770277]
    | 10 => ![856901864937,81563293294,14241182568,515635377]
    | 12 => ![1832772220937,103018313580,24004034031,296379086]
    | 13 => ![860211695937,81563335901,14241182568,515609097]
    | 15 => ![1613663571282,95990856508,21753397260,336440817]
    | 16 => ![2281462259937,116309745414,28612885288,250902706]
    | 17 => ![1396030321772,90071511340,19517913201,399533257]
    | 18 => ![856901864937,81563293294,14241182568,515635377]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt5,rt2,rt2,rt206,rt474,rt311,rt0,rt475,rt476,rt0,rt2,rt0,rt0,rt0,rt3,rt0,rt2,rt795,rt796,rt5,rt1,rt137,rt97] [rt19,rt19,rt19,rt19,rt19,rt19,rt38,rt38,rt215,rt215,rt38,rt12,rt12,rt12,rt296,rt12,rt12,rt12,rt296,rt12,rt12,(106198993,2548921),rt335,rt137,rt97],
quote90 11901 71753820976 6356793214 202924386 1260898 179238472 1457132 [rt2,rt0,rt0,rt0,rt0,rt3,rt3,(143825053,1845460),rt2,rt6,(120272514,2236947),rt2,rt0,rt6,rt3,rt2,rt1,rt3,rt2,rt797,rt798,rt0,rt0,rt579,rt580] [rt138,rt138,rt138,rt138,rt138,rt138,rt704,rt704,rt0,rt0,rt704,rt44,rt44,rt44,rt2,rt44,rt44,rt44,rt2,rt44,rt44,(111224917,2429051),(148238592,1783685),rt579,rt580],
quote90 11901 68485077700 6482555565 223780276 1143088 168389101 1553505 [rt2,rt0,rt1,rt0,rt0,rt820,rt1,(118106228,2278552),rt3,(153918670,1718802),(94827804,2867008),rt0,rt0,rt2,rt1,rt0,rt2,rt0,rt1,rt799,rt800,rt5,(220440271,1161955),rt581,rt582] [rt94,rt94,rt94,rt94,rt94,rt94,rt705,rt705,rt3,rt3,rt705,rt45,rt45,rt45,rt297,rt45,rt45,rt45,rt297,rt45,rt45,(108688266,2489551),(145701940,1817188),rt581,rt582],
quote90 11901 85865673438 5700822200 150598136 1756732 0 0 [rt0,rt1,rt2,rt0,rt3,rt3,rt3,(115990774,2319181),rt2,rt6,(92734897,2938786),rt6,rt0,rt8,rt3,rt0,rt0,rt1,rt0,(81412248,3365237),(52972186,5244460),rt0,rt0,(144177536,1840150),(152766650,1731961)] [rt269,rt269,rt269,rt269,rt269,rt269,rt706,rt706,rt957,rt957,rt706,rt198,rt198,rt198,rt3,rt198,rt198,rt198,rt6,rt198,rt198,(108479618,2494527),(145493293,1820331),(144177536,1840150),(152766650,1731961)],
quote90 11901 83445069613 5694301997 132504240 2015989 0 0 [rt0,rt1,rt2,rt0,rt0,(154291433,1714544),rt1,(106375268,2544717),rt1,(135080639,1977180),(83221875,3291410),rt5,rt1,rt0,rt0,rt0,rt0,(198568577,1296985),rt0,(77618733,3538530),(50503873,5507552),rt1,(218689744,1171844),rt837,rt838] [rt95,rt95,rt95,rt95,rt95,rt95,rt707,rt707,rt958,rt958,rt707,rt199,rt199,rt199,rt959,rt199,rt199,rt199,rt959,rt199,rt199,(107531240,2517147),(144544914,1834616),rt837,rt838],
quote90 11901 90070685530 5507622528 169745599 1538010 0 0 [rt1,rt0,rt3,rt2,rt0,(197656254,1304544),rt2,(131169614,2036093),rt5,(166861638,1570954),(102801841,2635786),rt0,rt2,rt1,rt2,rt2,rt1,rt1,rt5,(87400612,3123596),(55584224,4991042),rt1,(222389626,1150944),(144602199,1833754),(153057177,1728643)] [rt6,rt6,rt6,rt6,rt6,rt6,rt708,rt708,rt960,rt960,rt708,rt200,rt200,rt200,rt961,rt200,rt200,rt200,rt961,rt200,rt200,(109976710,2458821),(146990384,1797944),(144602199,1833754),(153057177,1728643)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt1,rt2,rt0,rt0,rt0,rt84,rt108,rt52,rt1,rt217,rt218,rt0,rt0,rt5,(239070080,1056720),rt0,rt962,rt0,rt0,rt410,rt963,rt5,rt224,rt173,rt174] [rt7,rt7,rt7,rt7,rt7,rt7,rt39,rt39,rt88,rt88,rt39,rt75,rt75,rt75,rt411,rt75,rt75,rt75,rt411,rt75,rt75,rt839,rt175,rt173,rt174],
quote90 11901 103017525958 4574681087 220220425 1163197 0 0 [rt2,rt0,rt0,rt3,rt1,rt8,rt1,(166694622,1572862),rt0,rt0,(142898334,1859419),rt8,rt3,rt6,rt2,rt0,rt2,rt0,rt13,(101415958,2675972),(65987932,4182826),rt1,rt3,(146293626,1808275),(154214341,1715424)] [rt709,rt709,rt709,rt709,rt709,rt709,(97942797,2776683),(97942797,2776683),rt1,rt2,(97942797,2776683),rt412,rt412,rt412,rt6,rt412,rt412,rt412,rt3,rt412,rt412,(113480546,2375254),(150494220,1757919),(146293626,1808275),(154214341,1715424)],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt0,rt1,rt0,rt274,rt332,rt210,rt108,rt52,rt1,rt479,rt480,rt1,rt0,rt1,rt2,rt5,rt0,(189429260,1372703),rt2,rt410,(48179382,5779640),rt1,rt224,rt338,rt339] [rt7,rt7,rt7,rt7,rt7,rt7,rt121,rt121,rt219,rt219,rt121,rt201,rt201,rt201,rt964,rt201,rt201,rt201,rt964,rt201,rt201,rt840,rt175,rt338,rt339],
quote90 11901 95990057491 4489482777 199572381 1288669 0 0 [rt1,rt0,rt0,rt2,rt2,rt1,rt3,(151065199,1751397),rt3,rt3,(127435493,2099376),rt0,rt1,rt8,rt0,rt3,rt0,rt1,rt1,(95249829,2854771),(61975838,4461872),rt2,rt1,(145641343,1818101),(153768091,1720522)] [rt710,rt710,rt710,rt710,rt710,rt710,(87344536,3125539),(87344536,3125539),rt2,(182991583,1426038),(87344536,3125539),rt413,rt413,rt413,rt2,rt413,rt413,rt413,(163714061,1606909),rt413,rt413,(111939014,2412020),(148952688,1775528),(145641343,1818101),(153768091,1720522)],
quote90 7525 116308955800 141387766 250671290 991188 0 0 [rt25,rt2,rt1,rt5,rt5,rt0,rt2,(198700532,1295892),rt3,rt0,rt0,rt1,rt0,rt1,rt1,rt1,rt2,rt0,rt0,(114042947,2361840),(74203892,3704553),rt1,(232466778,1094020),rt841,rt842] [rt115,rt115,rt115,rt115,rt0,rt115,rt711,rt711,(250664715,991225),(250664715,991225),rt711,rt202,rt202,rt202,rt3,rt202,rt202,rt202,rt0,rt202,rt202,(116637293,2306764),(153650968,1721860),rt841,rt842],
quote90 11901 90070685530 5424880379 179063353 1458583 0 0 [rt8,rt1,rt3,rt0,rt0,rt6,rt2,(135541005,1970245),rt2,(181916114,1434948),(112076759,2408735),rt0,rt8,rt2,rt13,rt2,rt8,rt6,rt8,(89125216,3063846),(57990757,4778675),rt1,rt1,(144993451,1827860),(153324846,1725585)] [rt6,rt6,rt6,rt6,rt6,rt6,(76817629,3576542),(76817629,3576542),(160937138,1638629),rt2,(76817629,3576542),rt414,rt414,rt414,rt3,rt414,rt414,rt414,(153187154,1727158),rt414,rt414,(110127118,2455234),(147421535,1793019),(144993451,1827860),(153324846,1725585)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt0,rt0,rt1,rt0,rt0,rt84,rt108,rt52,rt1,rt217,rt218,rt1,rt2,rt5,rt1,rt1,rt962,rt0,rt1,rt410,rt963,rt5,rt1,rt173,rt174] [rt7,rt7,rt7,rt7,rt7,rt7,rt39,rt39,rt88,rt88,rt39,rt75,rt75,rt75,rt411,rt75,rt75,rt75,rt411,rt75,rt75,rt839,rt175,rt173,rt174],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt0,rt0,rt5,rt1,rt2,rt211,rt0,rt52,rt2,rt483,rt484,rt2,rt0,rt0,rt3,rt5,rt0,rt0,rt1,rt410,(48120298,5786656),rt5,rt224,rt342,rt343] [rt7,rt7,rt7,rt7,rt7,rt7,rt123,rt123,rt220,rt220,rt123,rt203,rt203,rt203,rt965,rt203,rt203,rt203,rt965,rt203,rt203,rt840,rt175,rt342,rt343]]
private theorem success : checkAll pk1_30_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163304448062116,28743188171386436,26756615277186976,39427855846401648,22429269981191316,34574082175633236,35852907159867372,42089076200199648⟩,⟨10163303812549104,23167677956388740,22231166233730816,32227861069319668,19240118307064712,28911521238754680,29602120000004888,36265843623444080⟩,⟨10163302727979846,19460966902078968,16951475339894560,25039548770815040,15315008251894110,23260184075733352,21558573300231728,28294158380892320⟩,⟨10163302503772406,17298719195522896,16951475115687120,23158601237091200,15315008027686670,21412468543656328,21558573076024288,26727743021647528⟩,⟨10163301751794856,16789045822706026,16197232962385714,22056768943487148,14947028309715244,20677799963754164,20531442166242460,25496005730471644⟩,⟨8149586924510457,16789044737105426,14852330944273380,21398302467788908,12816598838168918,20179240654942264,19270517698176636,24445597327077200⟩,⟨5490448161858153,15041165501616340,12937257021605748,20081367484858260,11094275156451164,19298131360327248,16370235582604332,22486571348030504⟩,⟨2174313227131923,12748101359000622,12025835747721912,18366113384853464,9845621194560394,17328439471781126,16370234111305848,21018079005312684⟩,⟨13408248936,9550578444033054,10055530247577122,17242509983656104,6348908330855171,15524601344282466,14101891246477496,19695988541248144⟩,⟨11653128640,8378728218264400,10055528492456826,16360670224108940,6348906575734875,14398747685674158,14101889491357200,19009594480021020⟩,⟨11371496524,8378727936632284,10055528210824710,16360669942476824,6348906294102759,14398747404042042,14101889209725084,19009594198388904⟩,⟨7508494306,7177579391215500,5703905225897405,15456782124937064,5920631691829174,13244745339964610,11624529409232272,18306038221627184⟩,⟨6799248948,7177578681970142,5214533483390527,12392105366111720,5638696497663108,12955831966493104,10853223181804686,18170358650634680⟩]
private theorem credit : claim92 pk1_30_18_2_0 mn introIndices startCap (flat92 44111915168741864) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_18_2_0 lg 44111915168741864 ≤ 82731347568963575 := by decide +kernel
theorem cert : Cert pk1_30_18_2_0 vx1 82731347568963575 := approve _ lg mn tickets _ success 44111915168741864 qs92 credit amount
theorem total : totalFee pk1_30_18_2_0 82731347568963575 ≤ 86167812647894023 := by decide +kernel
end pk1_30_18_2_0_v
namespace pk1_30_22_16_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx34,
vx0,
![0,0,2085279369,0],
![0,0,7330553812,0],
![0,195671217894,0,0],
![1154347399837,0,0,1533244474],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,422194961180,0,0],
![5680974148516,0,118666741486,1717464400],
![37229395500008,144609430595,53871065132,0],
![0,483255686999,0,0],
![26838815956501,162799642594,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx13
  | some i => match i.val with
    | 1 => ![720380397372,55813633368,13372966869,223247288]
    | 3 => ![1434749241331,71754603473,20710815978,147170786]
    | 4 => ![1074197921099,68485859116,17007305449,156904459]
    | 5 => vx13
    | 7 => vx13
    | 9 => ![1406093951138,93416193259,22302980669,470108583]
    | 10 => vx13
    | 12 => ![2280825672138,109499259112,25869598507,294948022]
    | 13 => vx13
    | 15 => ![2006526682030,107065768266,23052056609,310719082]
    | 16 => ![2637073668138,127105943448,30564630451,229281274]
    | 17 => ![2083018483007,108891980520,23837764491,298883694]
    | 18 => vx13
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt1,rt5,rt1,rt1,rt305,(208428304,1229808),rt208,rt1,rt687,rt688,(260368200,957105),rt0,(318608449,752403),rt1,rt2,(163609738,1608100),(169715551,1538353),rt1,(66340345,4160884),(43165403,6468074),rt806,rt451,rt127,rt114] [rt14,rt14,rt14,rt14,rt14,rt14,rt319,rt319,rt14,rt14,rt319,rt415,rt415,rt415,(116414563,2311042),rt415,rt415,rt415,(116414563,2311042),rt415,rt415,rt808,rt300,rt127,rt114],
quote90 11901 71753820976 6356793214 250671290 991188 179238472 1457132 [rt0,rt0,rt1,rt3,rt1,rt3,rt0,(153723987,1721026),rt0,rt2,(135311960,1973696),rt8,rt3,rt6,rt2,rt2,rt0,rt2,rt3,(86444042,3159957),(56246206,4932625),rt0,rt0,rt554,rt555] [rt48,rt48,rt48,rt48,rt48,rt48,(106424256,2543548),(106424256,2543548),(143817167,1845579),(143817167,1845579),(112627494,2395599),rt416,rt416,rt416,rt8,rt416,rt416,rt416,rt6,rt416,rt416,(102889557,2633242),(139787547,1906278),rt554,rt555],
quote90 11901 68485077700 6482555565 223780276 1143088 168389101 1553505 [rt0,rt2,rt3,rt0,rt0,rt809,rt0,rt947,rt2,rt2,(109867250,2461432),rt1,rt3,rt1,rt1,rt1,rt0,(195188361,1324990),rt5,(76297437,3601225),(49644150,5605700),rt810,(207654205,1234181),rt323,rt324] [rt49,rt49,rt49,rt49,rt49,rt49,(88618915,3081387),(88618915,3081387),(116773098,2304156),(116773098,2304156),(91448481,2983355),rt417,rt417,rt417,(133887344,1995155),rt417,rt417,rt417,(133887344,1995155),rt417,rt417,rt812,rt813,rt323,rt324],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt0,rt0,rt1,rt1,rt0,rt3,rt3,rt21,rt8,rt3,rt56,rt6,(191605148,1354676),rt3,rt0,rt0,rt2,rt0,rt1,rt712,rt713,rt2,rt1,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt4,rt4,rt33,rt37,rt37,rt37,rt6,rt37,rt37,rt37,rt8,rt37,rt37,rt128,rt50,rt26,rt27],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt0,rt5,rt2,rt0,rt0,rt87,rt1,rt21,rt0,rt82,rt56,rt1,(191605148,1354676),rt2,rt2,rt1,(168719269,1549734),(174141353,1499361),rt0,rt712,rt713,rt205,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt4,rt4,rt33,rt37,rt37,rt37,rt299,rt37,rt37,rt37,rt299,rt37,rt37,rt128,rt50,rt26,rt27],
quote90 11901 93415347954 5373838729 188737436 1378435 0 0 [rt2,rt2,rt2,rt2,rt2,rt0,rt1,rt764,rt0,(161064593,1637174),(99230338,2739348),rt1,rt0,rt1,rt2,rt1,rt1,rt2,rt5,(86900803,3141323),(46884224,5944575),(181185758,1440999),(211664805,1211526),rt407,rt408] [rt4,rt4,rt4,rt4,rt4,rt4,rt698,rt698,rt945,rt945,rt698,rt418,rt418,rt418,(150401861,1758974),rt418,rt418,rt418,(150401861,1758974),rt418,rt418,rt128,rt951,rt407,rt408],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt1,rt3,rt1,rt2,rt2,rt0,rt21,rt5,rt82,rt56,rt0,(191605148,1354676),rt5,(219039059,1169870),rt0,(168719269,1549734),(174141353,1499361),rt3,rt712,rt713,rt205,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt4,rt4,rt33,rt37,rt37,rt37,rt299,rt37,rt37,rt37,rt299,rt37,rt37,rt128,rt50,rt26,rt27],
quote90 11901 109498409536 4290465535 237335695 1066517 0 0 [rt2,rt2,rt2,rt1,rt0,rt6,rt1,rt0,rt3,rt3,(160961579,1638350),rt2,rt13,rt6,rt13,rt0,rt0,rt2,rt2,(96672359,2813522),(62901431,4396690),rt2,rt0,rt952,rt953] [rt2,rt2,rt2,rt2,rt2,rt2,(124372986,2158194),(124372986,2158194),rt0,rt3,rt3,rt419,rt419,rt419,rt2,rt419,rt419,rt419,rt6,rt419,rt419,(104098574,2599017),(142344626,1867760),rt952,rt953],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt5,rt2,rt5,rt117,rt0,rt76,rt21,rt1,rt82,rt56,rt5,rt2,rt0,rt0,rt1,rt2,rt3,rt1,rt712,rt713,rt205,rt1,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt4,rt4,rt33,rt37,rt37,rt37,rt299,rt37,rt37,rt37,rt299,rt37,rt37,rt128,rt50,rt26,rt27],
quote90 11901 107064979962 3960507507 211486688 1212532 0 0 [rt0,rt1,rt1,rt0,rt2,rt2,rt2,(160083668,1648379),rt8,rt6,(141603858,1878919),rt0,rt3,rt8,rt0,rt2,rt2,rt1,rt0,(88953067,3069810),(57878745,4788560),rt0,rt1,rt954,rt955] [rt156,rt156,rt156,rt156,rt156,rt156,(110827112,2438539),(110827112,2438539),rt2,rt3,(117864583,2283193),rt420,rt420,rt420,(156095541,1693935),rt420,rt420,rt420,(156095541,1693935),rt420,rt420,(103254280,2622666),(140414803,1896830),rt954,rt955],
quote90 0 127105154482 0 202924386 1260898 0 0 [rt5,rt0,rt5,rt5,rt1,rt2,rt1,rt1,rt5,rt3,(186102582,1400264),rt1,rt0,rt5,rt0,rt2,rt1,rt3,rt2,(109535459,2469345),(69424686,3968847),(208248584,1230823),(220226099,1163165),(139030664,1917680),(149777202,1766110)] [rt714,rt714,rt714,rt714,rt714,rt714,rt2,rt2,(197800300,1303350),(197800300,1303350),rt2,rt421,rt421,rt421,rt0,rt421,rt421,rt421,(192213681,1349635),rt421,rt421,(108662412,2490168),(145560401,1819320),(139030664,1917680),(149777202,1766110)],
quote90 11901 108891153956 4655636102 218695017 1171814 0 0 [rt3,rt2,rt3,rt1,rt0,rt0,rt2,rt6,rt1,rt0,rt8,rt0,rt3,rt3,rt3,rt2,rt2,rt2,rt3,(91105691,2995231),(59279386,4673241),(196067800,1317704),rt1,rt956,(148648780,1779000)] [rt268,rt268,rt268,rt268,rt268,rt268,(114604554,2348446),(114604554,2348446),rt2,(156242008,1692262),(122357756,2196898),rt422,rt422,rt422,(159872982,1650785),rt422,rt422,rt422,(159872982,1650785),rt422,rt422,(103906194,2603763),(140952959,1888723),rt956,(148648780,1779000)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt0,rt5,rt1,rt0,rt0,rt76,rt21,rt5,rt82,rt56,rt1,rt0,rt5,(219039059,1169870),rt1,rt2,(174141353,1499361),rt2,rt712,rt713,rt205,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt4,rt4,rt33,rt37,rt37,rt37,rt299,rt37,rt37,rt37,rt299,rt37,rt37,rt128,rt50,rt26,rt27],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt3,rt1,rt0,rt2,rt2,rt0,rt0,rt21,(277297369,897603),rt82,rt56,rt5,rt0,rt1,rt2,rt1,(168719269,1549734),rt0,rt0,rt712,rt713,rt205,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt4,rt4,rt33,rt37,rt37,rt37,rt299,rt37,rt37,rt37,rt299,rt37,rt37,rt128,rt50,rt26,rt27]]
private theorem success : checkAll pk1_30_22_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164920940199026,35744804663523344,33758231769323884,46429472338538560,29430886473328228,41575698667770144,42854523652004280,49090692692336560⟩,⟨17164920560762002,30169294704601632,29232782981943716,39229477817532560,26241735055277608,35913137986967576,36603736748217792,43267460371656984⟩,⟨17164919465229714,26462583639328832,23953092077144428,32041165508064896,22316624989143976,30261800812983220,28560190037481584,35295775118142172⟩,⟨16891736245448782,24300335570786352,23953091490950580,30160217612354660,22316624402950128,28414084918919784,28560189451287736,33729359396910976⟩,⟨15925358030832612,23771142956629408,23168489515611196,29056211006527168,21887133660194352,27678016353986900,27530884229282480,32497461044212704⟩,⟨10793292955641080,23296928189462256,22263097676910012,28395577097186080,18363266527230336,27116338032752164,26240502527076892,31446382239747988⟩,⟨9364606968006204,19804293968878448,18985999567900996,26938809220618528,14892887755889866,25744976187520412,22812475434473836,29439708297862740⟩,⟨6443724055639468,17297791236412988,17926577737675070,25029388928386020,14892883301023102,23139458659325104,22812470979607072,27848550031972532⟩,⟨227447850878162,10813240607367852,15630005953304572,23483068342028032,8928943604167772,19773979258565656,20151908849268756,26248334100354352⟩,⟨227447488668462,9514369968288252,15630005591094872,22519502042551652,8928943241958072,18443299674957448,20151908487059056,25500306099974640⟩,⟨227447318672722,9514369798292512,15630005421099132,22519501872555912,8928943071962332,18443299504961708,20151908317063316,25500305929978900⟩,⟨11114234404,8183025513442127,7925406589419401,21531844535798828,8736279575176888,17079351051969492,16661675050361884,24733575349795904⟩,⟨11011553124,8183025410760847,7925406486738121,16108420885945848,8320266688641204,16655716399834530,16245662163826202,24581111875019524⟩]
private theorem credit : claim92 pk1_30_22_16_0 mn introIndices startCap (flat92 51113542850281912) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_22_16_0 lg 51113542850281912 ≤ 88528935064751786 := by decide +kernel
theorem cert : Cert pk1_30_22_16_0 vx1 88528935064751786 := approve _ lg mn tickets _ success 51113542850281912 qs92 credit amount
theorem total : totalFee pk1_30_22_16_0 88528935064751786 ≤ 91965400143682234 := by decide +kernel
end pk1_30_22_16_0_v
namespace pk1_30_24_0_0_v
private def lg : Ledger := ⟨vx1,![867039903889,46172425747,2699214416,231852765],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,28655187013,0,289159330],
vx0,
![0,0,3682338122,0],
![0,135142599050,6631250702,1400356751],
vx0,
![529859713530,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,167909128072,131391518,0],
![10533830888529,420393293750,141066840705,1280819445],
![5353501323625,110193903885,41506604287,0],
![30101903373069,400998098524,0,0],
![26577749408260,170894263354,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx18
  | some i => match i.val with
    | 1 => ![720380385716,55813734191,13372967288,223248452]
    | 3 => ![1385615162098,71120681220,21663180526,148911521]
    | 4 => ![1046758386098,69754696789,17440318535,152661752]
    | 5 => vx18
    | 7 => vx18
    | 9 => ![1706058732660,102652689769,23368794504,436064277]
    | 10 => vx18
    | 12 => ![2522430596987,114653640788,27724362864,326259137]
    | 13 => vx18
    | 15 => ![2246409545987,111861377977,24284563779,351806217]
    | 16 => ![2922951080987,136117014858,32715683871,237322522]
    | 17 => ![2321446780067,113427258276,25219683519,337480697]
    | 18 => ![1643633473847,102375762383,16641322052,438597377]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt1,rt0,rt0,rt0,rt0,rt0,(111612310,2419812),rt1,(181835083,1435620),(112026836,2409925),rt3,rt3,rt0,rt2,rt5,rt2,rt3,rt2,rt633,rt634,rt1,rt753,rt137,rt97] [rt194,rt194,rt194,rt194,rt194,rt194,(76783412,3578165),(76783412,3578165),rt194,rt194,(76783412,3578165),rt12,rt12,rt12,rt248,rt12,rt12,rt12,rt248,rt12,rt12,(114699367,2346185),rt335,rt137,rt97],
quote90 11901 71119819265 6381185936 250671290 991188 177158180 1474367 [rt0,rt1,rt2,rt0,rt2,rt8,rt3,(169183239,1544434),rt1,rt3,(158973528,1661060),rt13,rt1,rt3,rt6,rt0,rt2,(200325026,1282434),rt6,rt636,rt637,rt1,rt0,rt423,rt424] [rt511,rt511,rt511,rt3,rt511,rt511,(108960767,2483052),(108960767,2483052),rt511,rt511,(108960767,2483052),rt35,rt35,rt35,rt3,rt35,rt35,rt35,rt6,rt35,rt35,(120040867,2241396),rt966,rt423,rt424],
quote90 11901 69753914440 6433738060 229477817 1110904 172676360 1511498 [rt1,rt2,rt0,rt0,rt0,(231488807,1099545),rt1,(139857808,1905220),rt2,rt2,(135059862,1977493),rt3,rt0,rt3,rt1,rt0,rt1,rt3,rt5,rt641,rt642,rt1,(220888989,1159421),rt287,rt288] [rt425,rt425,rt425,rt425,rt425,rt425,(92570293,2944489),(92570293,2944489),rt425,rt425,(92570293,2944489),rt36,rt36,rt36,rt249,rt36,rt36,rt36,rt249,rt36,rt36,(117569344,2288863),rt758,rt287,rt288],
quote90 11901 102374920065 5045025991 152672610 1733036 0 0 [rt0,rt2,rt1,rt2,rt1,rt8,rt8,rt259,rt8,rt3,rt260,rt3,rt0,rt8,rt0,rt0,rt0,rt715,rt0,rt716,rt717,rt1,rt2,rt270,rt271] [rt18,rt18,rt18,rt18,rt18,rt18,rt157,rt157,rt18,rt13,rt157,rt23,rt23,rt23,rt272,rt23,rt23,rt23,rt272,rt23,rt718,rt6,rt719,rt270,rt271],
quote90 11901 102374920065 4920289250 152672610 1733036 0 0 [rt0,rt1,rt2,rt1,rt2,rt935,rt936,rt259,rt0,rt0,rt260,rt0,(172171504,1515681),rt2,rt0,rt0,(182127742,1433195),rt715,rt0,rt716,rt717,rt5,rt0,rt270,rt271] [rt18,rt18,rt18,rt18,rt18,rt18,rt157,rt157,rt18,rt18,rt157,rt23,rt23,rt23,rt272,rt23,rt23,rt23,rt272,rt23,rt718,rt6,rt719,rt270,rt271],
quote90 11901 102651815961 5004387460 214392539 1196117 0 0 [rt1,rt0,rt0,rt3,rt3,rt1,rt2,(162283236,1623253),rt5,(195424824,1323031),(120399344,2234511),rt1,rt0,rt5,rt0,rt1,rt1,(160973249,1638217),rt5,(92280446,2954531),(40941888,6825840),rt1,rt1,(143565698,1849367),(152348071,1736743)] [rt8,rt8,rt8,rt8,rt8,rt8,(82521946,3319965),(82521946,3319965),rt934,rt934,(82521946,3319965),rt426,rt426,rt426,(108151224,2502360),rt426,rt426,rt426,(108151224,2502360),rt426,rt426,(115263661,2333146),(148210348,1784008),(143565698,1849367),(152348071,1736743)],
quote90 11901 102374920065 5279618403 152672610 1733036 0 0 [rt0,rt0,rt0,rt0,rt2,rt0,rt2,rt259,rt5,rt0,rt260,rt2,rt0,rt5,(236446550,1071540),rt0,rt0,rt715,rt2,rt716,rt717,rt5,(217263900,1179898),rt270,rt271] [rt18,rt18,rt18,rt18,rt18,rt18,rt157,rt157,rt18,rt18,rt157,rt23,rt23,rt23,rt272,rt23,rt23,rt23,rt272,rt23,rt718,rt6,rt719,rt270,rt271],
quote90 11901 114652792563 4064422928 250671290 991188 0 0 [rt0,rt0,rt0,rt0,rt2,rt3,rt1,rt2,rt0,rt3,rt2,rt3,rt3,rt3,rt3,rt0,rt0,rt0,rt13,(104213510,2596275),(55890467,4964017),rt1,rt0,(145996027,1812758),(154010743,1717750)] [rt2,rt2,rt2,rt2,rt2,rt2,(122009794,2203581),(122009794,2203581),(155724811,1698170),(155724811,1698170),rt30,rt427,rt427,rt427,rt3,rt427,rt427,rt427,rt3,rt427,rt427,(119179608,2257937),(151193614,1749930),(145996027,1812758),(154010743,1717750)],
quote90 11901 102374920065 5279618403 152672610 1733036 0 0 [rt0,rt1,rt0,rt1,(244725282,1024775),rt2,rt0,rt259,rt1,rt0,rt260,rt1,(172171504,1515681),rt1,rt0,rt5,rt3,rt715,rt2,rt716,rt717,rt1,(217263900,1179898),rt270,rt271] [rt18,rt18,rt18,rt18,rt18,rt18,rt157,rt157,rt18,rt18,rt157,rt23,rt23,rt23,rt272,rt23,rt23,rt23,rt272,rt23,rt718,rt6,rt719,rt270,rt271],
quote90 11901 111860582474 3731453521 222794091 1148659 0 0 [rt0,rt0,rt0,rt0,rt0,rt6,rt3,(168642744,1550608),rt6,rt8,rt3,rt1,rt2,rt13,rt2,rt0,rt1,rt2,rt2,(94789403,2868122),(50836247,5471629),rt0,(225184358,1135157),(145174316,1825136),(153448582,1724172)] [rt512,rt512,rt512,rt512,rt512,rt512,(108658675,2490257),(108658675,2490257),rt6,rt512,(108658675,2490257),rt428,rt428,rt428,(134287954,1989121),rt428,rt428,rt428,(134287954,1989121),rt428,rt428,(118268503,2275435),(148837587,1776843),(145174316,1825136),(153448582,1724172)],
quote90 0 136116133245 0 202924386 1260898 0 0 [rt0,rt2,rt1,rt2,rt5,rt1,rt0,rt1,rt1,rt0,(206277408,1241958),rt5,rt0,rt0,rt2,rt1,rt0,rt1,rt2,(117888362,2282736),(63224393,4373947),rt0,(233921270,1085804),(147188371,1795682),(154826467,1708432)] [rt429,rt429,rt429,rt429,rt429,rt429,(141382939,1882246),(141382939,1882246),rt429,rt429,rt3,rt430,rt430,rt430,rt2,rt430,rt430,rt430,(167012218,1569234),rt430,rt430,(126183146,2123429),(154612327,1710878),(147188371,1795682),(154826467,1708432)],
quote90 11901 113426383760 4470268793 231373171 1100198 0 0 [rt6,rt3,rt13,rt3,rt0,rt0,rt0,rt3,rt3,rt2,rt3,rt2,rt6,rt0,rt6,rt0,rt3,rt8,rt8,(97351374,2793833),(52210252,5323127),rt0,(226153394,1129683),(145397701,1821771),(153601407,1722426)] [rt431,rt431,rt431,rt431,rt431,rt431,(112288217,2403691),(112288217,2403691),rt431,rt431,(112288217,2403691),rt432,rt432,rt432,rt3,rt432,rt432,rt432,(137917496,1934448),rt432,rt432,(118779428,2265623),(149478080,1769527),(145397701,1821771),(153601407,1722426)],
quote90 11901 102374920065 5279618403 152672610 1733036 0 0 [rt0,rt0,rt0,rt5,rt3,rt2,rt936,rt259,rt25,rt0,rt260,rt5,(172171504,1515681),rt1,(236446550,1071540),rt5,rt0,rt715,rt2,rt716,rt717,rt1,rt1,rt270,rt271] [rt18,rt18,rt18,rt18,rt18,rt18,rt157,rt157,rt18,rt18,rt157,rt23,rt23,rt23,rt272,rt23,rt23,rt23,rt272,rt23,rt718,rt6,rt719,rt270,rt271],
quote90 11901 102374920065 5279618403 152672610 1733036 0 0 [rt0,rt0,rt3,rt0,rt1,rt935,rt1,rt259,rt2,rt3,rt260,rt2,rt0,rt0,rt2,rt5,rt0,rt715,rt3,rt716,rt717,rt5,(217263900,1179898),rt270,rt271] [rt18,rt18,rt18,rt18,rt18,rt18,rt157,rt157,rt18,rt18,rt157,rt23,rt23,rt23,rt272,rt23,rt23,rt23,rt272,rt23,rt718,rt6,rt719,rt270,rt271]]
private theorem success : checkAll pk1_30_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23696231258698188,42276114982022512,40289542087823048,52960782657037720,35962196791827392,48107008986269312,49385833970503440,55622003010835728⟩,⟨23696220364593296,36700594508432928,35764082785775012,45760777621363856,32773034859108904,42444437790798880,43135036552049088,49798760175488272⟩,⟨23696220025964460,32233874467153752,30484392637879172,38572466068799648,28847925549878724,36793101373717968,35091490598216328,41827075678876928⟩,⟨21174467653182800,30248367386383088,30484386589943228,36691512711347312,28847919501942780,34945380017912428,35091484550280384,40260654495903632⟩,⟨19646173679361616,29600225825129780,29449945286500684,35509483486164408,27754068097625952,34159154441264156,34005069410919472,39023184103714040⟩,⟨15354992949847920,29005863921268872,28224473306502252,34770825749429036,23507757703003512,32678820743251696,32582768023914612,37947954979959104⟩,⟨13162766684206260,23899787451538748,24547469758416116,33123684638055520,19617559595808984,31163540722376648,28709327239204760,35661586128442140⟩,⟨10842692493411996,21321895592354084,23274163955952552,31064587665659640,19617553841601584,28391422949436216,28709321484997360,33992390011550704⟩,⟨12184186444,11904965001725744,20787868706032020,29116048293586108,11355880610404944,23488686409124244,25717294250276212,32149859613228984⟩,⟨11415788392,10444233826267656,20787867937633968,28094184999107800,11355879842006892,21999997812662476,25717293481878160,31360587021155744⟩,⟨11162944608,10444233573423872,20787867684790184,28094184746264016,11355879589163108,21999997559818692,25717293229034376,31360586768311960⟩,⟨10553990160,8946984297232885,10459515459260394,27046775048077308,11355878980208660,20474091927098932,21815383885478892,30551582540090448⟩,⟨10452343176,8946984195585901,10459515357613410,19406489100856136,10815123239217938,19925181938315468,21274628144488168,30384686843585696⟩]
private theorem credit : claim92 pk1_30_24_0_0 mn introIndices startCap (flat92 57644878980058656) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_24_0_0 lg 57644878980058656 ≤ 97737579940420003 := by decide +kernel
theorem cert : Cert pk1_30_24_0_0 vx1 97737579940420003 := approve _ lg mn tickets _ success 57644878980058656 qs92 credit amount
theorem total : totalFee pk1_30_24_0_0 97737579940420003 ≤ 101272432362521691 := by decide +kernel
end pk1_30_24_0_0_v
namespace pk1_30_26_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![0,0,2584064792,0],
![0,0,9003291938,0],
![0,0,0,1213378495],
![840461930408,127645609781,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,588127288194,141011162671,0],
![10524631381656,0,0,1290379237],
![5712145477094,111029577512,41693673839,0],
![29752458726472,400337558525,0,0],
![26577749408261,161759557615,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx23
  | some i => match i.val with
    | 1 => ![720380384171,55813734191,13372967288,223247555]
    | 3 => ![1385615162098,71120624036,21663180526,148911521]
    | 4 => ![1046758386098,69754696789,17440318508,152661752]
    | 5 => ![1264476174328,93416190273,15554623718,470108220]
    | 7 => ![1264476174328,93416190273,15554623718,470108220]
    | 9 => ![1406093951137,93416190273,22302980238,470108220]
    | 10 => vx23
    | 12 => ![2131704090898,115063372204,26371987098,272044620]
    | 13 => vx23
    | 15 => ![1899927021137,107808160830,23371451185,338426440]
    | 16 => ![2578379180770,130420053114,31938492377,219732046]
    | 17 => ![2072978625148,108860402587,23824168318,328799200]
    | 18 => vx23
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt1,rt1,rt1,rt2,rt2,rt208,rt0,rt380,rt306,rt1,rt2,rt0,rt1,rt1,(178282195,1465055),rt915,rt0,rt633,rt634,rt5,rt1,rt137,rt97] [rt14,rt14,rt14,rt14,rt14,rt14,rt60,rt60,rt142,rt142,rt60,rt12,rt12,rt12,rt248,rt12,rt12,rt12,rt248,rt12,rt12,(114615961,2348174),rt335,rt137,rt97],
quote90 11901 71119819265 6381185936 202924386 1260898 177158180 1474367 [rt0,rt0,rt0,rt1,rt1,rt3,rt0,rt762,rt0,rt6,(137053824,1947457),rt6,rt1,rt3,rt8,rt2,rt1,rt0,rt6,rt636,rt637,rt3,rt1,rt423,rt424] [rt63,rt63,rt63,rt63,rt63,rt63,rt307,rt307,rt640,rt640,rt307,rt35,rt35,rt35,rt6,rt35,rt35,rt35,rt6,rt35,rt35,(119983721,2242493),rt966,rt423,rt424],
quote90 11901 69753914440 6433738060 202924386 1260898 172676360 1511498 [rt0,rt2,rt1,rt1,rt1,rt896,rt1,rt763,rt3,rt3,(113140157,2383372),rt0,(193572398,1338378),rt1,rt2,rt1,rt0,(175929298,1484548),rt5,rt641,rt642,rt1,(220888989,1159421),rt287,rt288] [rt64,rt64,rt64,rt64,rt64,rt64,rt308,rt308,rt645,rt645,rt308,rt36,rt36,rt36,rt249,rt36,rt36,rt36,rt249,rt36,rt36,(117441214,2291324),rt758,rt287,rt288],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt2,rt2,rt1,rt1,rt2,rt3,rt6,rt21,rt2,rt8,rt32,rt8,rt0,rt3,rt1,rt0,rt0,rt250,rt2,rt143,rt144,rt1,rt0,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt65,rt9,rt9,rt9,rt65,rt9,rt145,rt6,rt155,rt58,rt59],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt2,rt0,rt1,rt5,rt0,rt0,rt76,rt21,rt0,rt77,rt32,rt0,rt382,rt3,rt1,rt0,rt0,rt250,rt0,rt143,rt144,rt1,rt1,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt65,rt9,rt9,rt9,rt65,rt9,rt145,rt6,rt155,rt58,rt59],
quote90 11901 93415347954 5373838729 188737436 1378435 0 0 [rt2,rt1,rt2,rt0,rt0,rt0,rt5,rt764,rt5,rt2,rt309,rt0,rt0,rt5,rt0,rt2,rt1,(167053438,1568763),rt1,(92850182,2934792),(42488322,6572190),rt1,(224450870,1139300),rt948,rt949] [rt4,rt4,rt4,rt4,rt4,rt4,rt91,rt91,rt146,rt146,rt91,rt105,rt105,rt105,rt647,rt105,rt105,rt105,rt647,rt105,rt105,rt6,(148352782,1782381),rt948,rt949],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt1,rt0,rt1,rt0,rt87,rt0,rt21,rt5,rt2,rt32,rt0,rt382,rt1,rt903,rt0,rt0,rt2,rt1,rt143,rt144,rt5,rt226,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt65,rt9,rt9,rt9,rt65,rt9,rt145,rt6,rt155,rt58,rt59],
quote90 11901 115062502248 4046455337 241944761 1040482 0 0 [rt0,rt0,rt2,rt0,rt1,rt3,rt3,rt2,rt2,rt6,(155647177,1699057),rt8,rt3,rt2,rt6,rt0,rt0,rt1,rt8,(103998145,2601412),(55774965,4974210),rt2,rt0,(145977249,1813041),(153997896,1717897)] [rt720,rt720,rt720,rt720,rt720,rt720,(106680879,2537428),(106680879,2537428),(165430581,1587301),rt2,(106680879,2537428),rt433,rt433,rt433,rt3,rt433,rt433,rt433,rt3,rt433,rt433,(122236826,2199221),(151139773,1750545),(145977249,1813041),(153997896,1717897)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt5,rt1,rt1,rt117,rt87,rt76,rt21,rt5,rt77,rt32,rt1,rt0,rt1,rt0,rt5,rt897,rt2,rt0,rt143,rt144,rt5,rt226,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt65,rt9,rt9,rt9,rt65,rt9,rt145,rt6,rt155,rt58,rt59],
quote90 11901 107807329779 3925050401 214416914 1195980 0 0 [rt2,rt1,rt2,rt2,rt0,rt0,rt6,(162301686,1623042),rt6,rt13,(139290283,1913769),rt0,rt1,rt3,rt1,rt6,rt0,(202606569,1263531),rt0,(95777500,2839470),(51530894,5396552),rt1,(225558094,1133046),(145287251,1823434),(153525845,1723289)] [rt721,rt721,rt721,rt721,rt721,rt721,(95469832,2848392),(95469832,2848392),rt6,rt3,(95469832,2848392),rt513,rt513,rt513,(136122919,1961480),rt513,rt513,rt513,(136122919,1961480),rt513,(77590439,3539872),(119869446,2244688),(149084611,1774021),(145287251,1823434),(153525845,1723289)],
quote90 0 130419261221 0 293013616 842364 0 0 [rt5,rt0,rt5,rt1,rt1,rt0,rt0,(221795024,1154303),rt0,rt2,(187169767,1391423),rt0,rt2,rt0,rt0,rt25,rt0,rt1,rt0,(119248844,2256607),(63954030,4322565),rt5,(234435856,1082898),rt967,rt968] [rt70,rt70,rt70,rt70,rt70,rt70,rt310,rt310,rt765,rt765,rt310,rt106,rt106,rt106,rt901,rt106,rt106,rt106,rt3,rt106,rt106,(126395137,2119357),(154952447,1706993),rt967,rt968],
quote90 11901 108859552905 4656927724 218570280 1172518 0 0 [rt13,rt3,rt3,rt2,rt1,rt0,rt0,rt6,rt0,rt2,rt13,rt0,rt3,rt1,rt6,rt0,rt8,rt3,rt6,(97017820,2803505),(54699643,5075322),rt0,(226027231,1130396),(145802424,1815674),rt97] [rt722,rt722,rt722,rt722,rt722,rt722,(103840331,2605673),(103840331,2605673),(161025728,1637618),(161025728,1637618),(103840331,2605673),rt514,rt514,rt514,(144493418,1835392),rt514,rt514,rt514,(144493418,1835392),rt514,(82361646,3326505),(120212789,2238094),(149394691,1770479),(145802424,1815674),rt97],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt1,rt2,rt0,rt1,rt0,rt1,rt21,rt1,rt77,rt32,rt5,rt0,rt25,rt903,rt5,rt2,rt2,rt1,rt143,rt144,rt5,rt226,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt65,rt9,rt9,rt9,rt65,rt9,rt145,rt6,rt155,rt58,rt59],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt1,rt2,rt1,rt0,rt87,rt1,rt21,rt2,rt2,rt32,rt2,rt2,rt1,rt0,rt1,rt3,rt2,rt0,rt143,rt144,rt1,rt226,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt65,rt9,rt9,rt9,rt65,rt9,rt145,rt6,rt155,rt58,rt59]]
private theorem success : checkAll pk1_30_26_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164927314648668,35744811037972988,33758238143773524,46429478712988200,29430892847777872,41575705042219792,42854530026453920,49090699066786200⟩,⟨17164922971714364,30169297115553996,29232785392896076,39229480228484928,26241737466229972,35913140397919940,36603739159170144,43267462782609344⟩,⟨17164922640302304,26462586814401424,23953095252217016,32041168683137488,22316628164216568,30261803988055812,28560193212554180,35295778293214740⟩,⟨16891739421806746,24300338747144316,23953094667308540,30160220788712624,22316627579308092,28414088095277748,28560192627645704,33729362573268928⟩,⟨15925361976142760,23771146901939568,23168493460921356,29056214951837328,21887137605504512,27678020299297056,27530888174592644,32497464989522852⟩,⟨10793296914567636,23296932148388768,22263101635836548,28395581056112628,18363270486156884,27116341991678696,26240506486003432,31446386198674512⟩,⟨9364612449846570,19804299450718760,18986005049741384,26938814702458908,14892893237730224,25744981669360804,22812480916314224,29439713779703112⟩,⟨6621462071253232,17297793902812676,17882146566771312,25029391594785760,14892885967422824,23139461325724848,22812473646006824,27848552698372268⟩,⟨16519866520,10888435679628632,15630008575672520,23483070964395968,8896342058393887,19784761218155996,20151911471636712,26248336722722292⟩,⟨14396281676,9552431205152732,15630006452087676,22519502903544444,8896339934809043,18448756743680096,20151909348051868,25500306960967432⟩,⟨14266250200,9552431075121256,15630006322056200,22519502773512968,8896339804777567,18448756613648620,20151909218020392,25500306830935956⟩,⟨9743332604,8183024142540327,7925405218517601,21531843164897028,8736278204275088,17079349681067692,16661673679460084,24733573978894104⟩,⟨9638473832,8183024037681555,7925405113658829,16108419512866556,8320265315561912,16655715026755238,16245660790746910,24581110501940232⟩]
private theorem credit : claim92 pk1_30_26_0_0 mn introIndices startCap (flat92 51113570270311944) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_26_0_0 lg 51113570270311944 ≤ 89981573670666054 := by decide +kernel
theorem cert : Cert pk1_30_26_0_0 vx1 89981573670666054 := approve _ lg mn tickets _ success 51113570270311944 qs92 credit amount
theorem total : totalFee pk1_30_26_0_0 89981573670666054 ≤ 93418038749596502 := by decide +kernel
end pk1_30_26_0_0_v
namespace pk1_30_26_10_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
vx0,
![0,0,11185392158,0],
vx16,
![0,65863689609,1827401732,0],
![581576239313,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![48789013289,326117195344,176635008280,690864594],
![13677486182872,393000042684,0,0],
![2639646599312,123459844,0,0],
![28772604911431,424105208297,0,0],
vx21] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984978307,81563293294,14241182568,515608665]
  | some i => match i.val with
    | 1 => ![720380428201,55813834746,13372967288,223247555]
    | 3 => ![1301251051098,70875576537,23126066774,149584383]
    | 4 => ![1008402037768,69915940320,18045609688,168191363]
    | 5 => ![1070774225987,87761579966,17956416828,501611645]
    | 7 => ![1007239872677,82523688118,14902574270,505771185]
    | 9 => ![1232237976937,93878027664,20667468928,491041245]
    | 10 => ![856901864937,81563293294,14241182568,515626185]
    | 12 => ![1655517292937,103269330658,24200069398,463327525]
    | 13 => ![860211695937,81563293294,14241182568,515608546]
    | 15 => ![1731252238826,94597063570,20779487815,458369365]
    | 16 => ![2036530346937,130544534698,34171932486,438381965]
    | 17 => ![1439908435698,86187721324,19193088680,477444265]
    | 18 => ![856901864937,81563293294,14241182568,515626185]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt5,rt2,rt2,rt206,rt474,rt311,rt1,rt475,rt476,rt1,rt651,rt1,rt0,rt5,rt0,rt652,rt0,rt477,rt253,rt5,rt304,rt98,rt62] [rt19,rt19,rt19,rt19,rt19,rt19,rt38,rt38,rt215,rt215,rt38,rt12,rt12,rt12,rt254,rt12,rt12,rt12,rt254,rt12,rt255,rt843,rt453,rt98,rt62],
quote90 11901 70874741385 6390615116 253236814 982170 176354028 1481029 [rt2,rt0,rt2,rt1,rt3,rt2,rt2,(160597627,1642508),rt2,rt6,(110851315,2437962),rt8,rt2,rt8,rt13,rt1,rt0,(154956038,1706952),rt3,(99010521,2745722),(40304848,6935566),rt2,rt2,(140784334,1891263),(150708636,1755470)] [rt3,rt3,rt3,rt3,rt3,rt3,(75977707,3616396),(75977707,3616396),rt2,(159177456,1658730),(75977707,3616396),rt515,rt515,rt515,(104108511,2598780),rt515,rt515,rt515,(104108511,2598780),rt515,(81765541,3350824),(143961037,1843412),(145735450,1816683),(140784334,1891263),(150708636,1755470)],
quote90 11901 69915156494 6427534398 202924386 1260898 173205429 1507115 [rt1,rt1,rt2,rt1,rt0,rt768,rt1,rt769,rt5,(146381936,1806945),(90184495,3027146),rt0,rt2,rt3,rt0,rt1,rt1,rt3,rt5,(85091460,3215138),rt770,rt1,(215226246,1191408),rt385,rt386] [rt71,rt71,rt71,rt71,rt71,rt71,rt312,rt312,rt654,rt654,rt312,rt118,rt118,rt118,rt655,rt118,rt118,rt118,rt655,rt118,rt771,(141305968,1883406),(142255685,1869100),rt385,rt386],
quote90 11901 87760792737 5625542445 143728077 1846921 0 0 [rt3,rt2,rt3,rt1,rt1,rt13,rt30,rt772,rt6,rt6,(89122904,3063926),rt6,(146106448,1811095),rt3,rt0,rt1,rt2,(132789618,2011691),rt2,(84847095,3225107),rt773,rt1,(215133818,1191930),rt387,rt388] [rt72,rt72,rt72,rt72,rt72,rt72,rt313,rt313,rt656,rt656,rt313,rt119,rt119,rt119,rt657,rt119,rt119,rt119,rt657,rt119,rt774,(141169585,1885460),(142194594,1870020),rt387,rt388],
quote90 11901 82522900834 5732008074 135199962 1975383 0 0 [rt2,rt0,rt0,rt1,rt0,(157430403,1678687),rt1,(103490041,2615830),rt2,(137381112,1942527),(84639174,3233590),rt1,(141073617,1886906),rt0,rt0,rt1,rt3,(128215503,2084396),rt1,(76480405,3592543),(33503668,8371593),rt1,(211969215,1209806),(139678604,1907919),(149952167,1764111)] [rt723,rt723,rt723,rt723,rt723,rt723,(58011855,4776813),(58011855,4776813),(121538012,2212642),(121538012,2212642),(58011855,4776813),rt60,rt60,rt60,(86142659,3172253),rt60,rt60,rt60,(86142659,3172253),rt60,(67968140,4059534),(140102921,1901528),(140102921,1901528),(139678604,1907919),(149952167,1764111)],
quote90 11901 93877236894 5355363544 165401039 1587638 0 0 [rt0,rt3,rt2,rt2,rt3,(192597333,1346456),rt0,rt775,rt5,rt2,(100517651,2702020),rt0,(158896654,1661938),rt5,rt1,rt0,(227569306,1121685),(144414065,1836587),rt25,(92274636,2954732),rt776,rt5,(217943199,1176061),rt281,rt282] [rt46,rt46,rt46,rt46,rt46,rt46,rt314,rt314,rt659,rt659,rt314,rt120,rt120,rt120,rt660,rt120,rt120,rt120,rt660,rt120,rt777,rt844,rt845,rt281,rt282],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt0,rt0,rt2,rt0,rt0,rt84,rt0,rt52,rt389,rt217,rt218,rt0,rt784,rt0,rt778,rt1,(184148453,1416454),rt661,rt0,rt256,rt292,rt5,rt225,rt129,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt39,rt39,rt88,rt88,rt39,rt22,rt22,rt22,rt257,rt22,rt22,rt22,rt257,rt22,rt293,rt348,rt176,rt129,rt130],
quote90 11901 103268548125 4563672649 222018915 1153038 0 0 [rt1,rt2,rt0,rt2,rt3,rt6,rt0,(168055979,1557311),rt1,rt3,(130389171,2047849),rt6,rt8,rt3,rt3,rt0,rt2,rt0,rt13,(101952994,2660400),(45374272,6145973),rt2,rt1,(141608518,1878848),(151272488,1749029)] [rt2,rt2,rt2,rt2,rt2,rt2,(89368992,3055400),(89368992,3055400),rt0,rt2,(89368992,3055400),rt516,rt516,rt516,rt8,rt516,rt516,rt516,(117499796,2290199),rt516,(92049769,2962523),(146471068,1805602),(146471068,1805602),(141608518,1878848),(151272488,1749029)],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt2,rt1,rt1,rt274,rt332,rt210,rt108,rt52,rt1,rt479,rt480,rt5,(129426893,2062344),rt25,rt0,rt0,rt3,(117630317,2287692),rt1,rt256,rt779,rt5,rt225,rt283,rt284] [rt7,rt7,rt7,rt7,rt7,rt7,rt121,rt121,rt219,rt219,rt121,rt22,rt22,rt22,rt662,rt22,rt22,rt22,rt662,rt22,rt780,rt848,rt176,rt283,rt284],
quote90 11901 94596274176 4556054522 190637432 1362694 0 0 [rt0,rt0,rt0,rt3,rt2,rt2,rt30,(144301940,1838276),rt13,rt6,(135733917,1967340),rt0,(198425685,1298169),rt3,rt2,rt2,rt2,rt0,rt1,(92581538,2944099),(46761056,5960578),rt2,rt0,(141833980,1875452),(151426734,1747267)] [rt724,rt724,rt724,rt724,rt724,rt724,(93032292,2928482),(93032292,2928482),rt2,(194907743,1327315),(93032292,2928482),rt80,rt80,rt80,(121163095,2219843),rt80,rt80,rt80,(121163095,2219843),rt80,(94863107,2865985),rt969,rt969,(141833980,1875452),(151426734,1747267)],
quote90 0 130543750966 0 202924386 1260898 0 0 [rt1,rt2,rt1,rt0,rt5,rt1,rt0,(237305028,1066690),rt2,rt3,(157277877,1680429),rt1,rt1,rt2,rt0,rt1,rt0,rt0,rt2,(129273167,2064660),rt781,rt5,(231937462,1097010),rt390,rt391] [rt1,rt1,rt1,rt1,rt2,rt1,rt315,rt315,rt1,rt914,rt315,rt122,rt122,rt122,rt3,rt122,rt122,rt122,rt782,rt122,rt783,(149925464,1764416),(153301111,1725856),rt390,rt391],
quote90 11901 86186882763 5583622074 176083312 1483272 0 0 [rt2,rt0,rt0,rt3,rt2,rt6,rt1,(133285279,2004224),rt0,rt0,rt6,rt1,rt13,rt0,rt6,rt1,rt3,rt3,rt3,(88235239,3094680),(41426262,6745216),rt0,(216415344,1184691),(140966653,1888517),(150833366,1754045)] [rt725,rt725,rt725,rt725,rt725,rt725,(78940011,3475836),(78940011,3475836),(165383644,1587837),rt3,(78940011,3475836),rt517,rt517,rt517,(107070815,2528128),rt517,rt517,rt517,(107070815,2528128),rt517,(84040529,3258012),(143041629,1857261),(143041629,1857261),(140966653,1888517),(150833366,1754045)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt1,rt0,rt0,rt1,rt0,rt84,rt108,rt52,rt1,rt217,rt218,rt5,rt784,rt5,rt1,rt5,rt3,rt661,rt1,rt256,rt292,rt5,rt225,rt129,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt39,rt39,rt88,rt88,rt39,rt22,rt22,rt22,rt257,rt22,rt22,rt22,rt257,rt22,rt293,rt348,rt176,rt129,rt130],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt0,rt2,(290636320,850719),rt3,rt1,rt211,rt0,rt52,rt0,rt483,rt484,rt3,(129171297,2066195),rt0,rt2,rt5,rt2,(117398017,2292154),rt0,rt256,rt785,rt1,rt225,rt207,rt285] [rt7,rt7,rt7,rt7,rt7,rt7,rt123,rt123,rt220,rt220,rt123,rt22,rt22,rt22,rt664,rt22,rt22,rt22,rt664,rt22,rt786,rt207,rt176,rt207,rt285]]
private theorem success : checkAll pk1_30_26_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163301023725016,28743184747049336,26756611852849868,39427852422064552,22429266556854216,34574078751296136,35852903735530276,42089072775862544⟩,⟨10163292888433264,23167667032272896,22231155309614976,32227850145203824,19240107382948872,28911510314638840,29602109075889044,36265832699328240⟩,⟨10163292565357306,19460956739456432,16951465177272020,25039538608192496,15314998089271570,23260173913110816,21558563137609176,28294148218269776⟩,⟨10163292249042522,17298708940793008,16951464860957236,23158590982361320,15314997772956786,21412458288926440,21558562821294392,26727732766917648⟩,⟨10163291707059092,16789035777970256,16197222917649948,22056758898751388,14947018264979480,20677789919018400,20531432121506696,25495995685735896⟩,⟨6672928457139447,16789035097704160,15442980836059994,21398292828387652,12816589198767644,20179231015541004,19270508058775360,24445587687675948⟩,⟨2563452402351578,16039030467362018,12937251163538506,20081361626791036,11039193180226970,19298125502260024,16370229724537092,22486565489963296⟩,⟨2563451576029738,12803634441282428,11886548093621198,18366108171762880,9885612696244094,17315210855030482,16370228898215252,21018073792222116⟩,⟨557366778903455,9366304572085628,10021928480773734,17253613116337618,6451825274192194,15490569719733878,14101886720084520,19695984014855192⟩,⟨557365911111095,8285452441326130,10021927612981374,16366288980377910,6451824406399834,14381520453715546,14101885852292166,19009590840956004⟩,⟨557365647128275,8285452177343310,10021927348998554,16366288716395090,6451824142417014,14381520189732726,14101885588309346,19009590576973184⟩,⟨3033962906,7177574916684100,5703900751366005,15456777650405664,5920627217297774,13244740865433208,11624524934700872,18306033747095784⟩,⟨2324717548,7177574207438742,5214529008859127,12392100891580320,5638692023131708,12955827491961702,10853218707273286,18170354176103280⟩]
private theorem credit : claim92 pk1_30_26_10_0 mn introIndices startCap (flat92 44111964009016096) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_26_10_0 lg 44111964009016096 ≤ 79056770281877427 := by decide +kernel
theorem cert : Cert pk1_30_26_10_0 vx1 79056770281877427 := approve _ lg mn tickets _ success 44111964009016096 qs92 credit amount
theorem total : totalFee pk1_30_26_10_0 79056770281877427 ≤ 82493235360807875 := by decide +kernel
end pk1_30_26_10_0_v
namespace pk1_30_26_16_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![0,0,1273410856,0],
vx0,
![0,127645609781,0,1213378495],
![840461930408,0,10313945874,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,447533444927,103164724438,2348435959],
![5171084221423,0,0,0],
![9661819704684,167665207326,67201558633,0],
![28317534750875,483255686999,0,0],
![26838815956500,162799642594,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx24
  | some i => match i.val with
    | 1 => ![720380384171,55813633368,13372966867,223248178]
    | 3 => ![1385615162099,71120602567,21663180940,148911521]
    | 4 => ![1046758386099,69754696789,17440318305,152661752]
    | 5 => ![1264476174328,93422468377,15554623727,470107566]
    | 7 => vx24
    | 9 => ![1406093951138,93416149004,22302980214,470107658]
    | 10 => vx24
    | 12 => ![2152126829944,109499211064,26626496797,294948022]
    | 13 => vx24
    | 15 => ![1909205704648,108073403280,23485590160,304188602]
    | 16 => ![2578379205489,130420053114,31938492177,219732046]
    | 17 => ![2042125648881,104842189283,24755292964,325130254]
    | 18 => ![1264476174328,93422468377,15554623727,470107566]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt2,rt2,rt1,rt1,rt2,rt0,rt208,rt0,rt380,rt306,rt1,rt2,rt0,rt0,rt25,rt0,rt915,rt1,rt633,rt634,(160233130,1646671),rt451,rt127,rt114] [rt14,rt14,rt14,rt14,rt14,rt14,rt60,rt60,rt142,rt142,rt60,rt12,rt12,rt12,rt248,rt12,rt12,rt12,rt248,rt12,rt12,(88733158,3077429),rt300,rt127,rt114],
quote90 11901 71119819265 6381185936 250671290 991188 177158180 1474367 [rt0,rt0,rt2,rt0,rt0,rt2,rt2,rt762,rt0,rt6,(137053824,1947457),rt3,rt1,rt6,rt2,rt0,rt2,rt0,rt6,rt636,rt637,(174858172,1493422),rt1,(136741844,1952157),(148211342,1783997)] [rt63,rt63,rt63,rt63,rt63,rt63,rt307,rt307,rt640,rt640,rt307,rt35,rt35,rt35,rt3,rt35,rt35,rt35,rt3,rt35,rt35,(94411387,2880703),(140439851,1896452),(136741844,1952157),(148211342,1783997)],
quote90 11901 69753914440 6433738060 229477817 1110904 172676360 1511498 [rt2,rt1,rt2,rt0,rt0,rt896,rt5,rt763,rt0,rt2,(113140157,2383372),rt0,rt0,rt0,rt0,rt2,rt2,(175929298,1484548),rt1,rt641,rt642,(167408480,1564707),(208102923,1231646),rt850,rt851] [rt64,rt64,rt64,rt64,rt64,rt64,rt308,rt308,rt645,rt645,rt308,rt36,rt36,rt36,rt249,rt36,rt36,rt36,rt249,rt36,rt36,(91519015,2980911),(137547480,1940021),rt850,rt851],
quote90 11901 93421645907 5400676578 142702900 1862363 0 0 [rt1,rt1,rt0,rt1,rt0,rt2,rt6,rt21,rt6,rt6,rt32,rt6,rt382,rt6,rt0,rt0,rt0,rt2,rt1,rt143,rt144,rt726,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt13,rt10,rt9,rt9,rt9,rt65,rt9,rt9,rt9,rt8,rt9,rt145,(89251110,3059484),rt50,rt26,rt27],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt0,rt0,rt2,rt5,rt1,rt0,rt0,rt21,rt2,rt77,rt32,rt2,rt382,rt1,rt0,rt0,rt0,rt250,rt2,rt143,rt144,rt726,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt65,rt9,rt9,rt9,rt65,rt9,rt145,rt803,rt50,rt26,rt27],
quote90 11901 93415347954 5373838729 188737436 1378435 0 0 [rt2,rt1,rt1,rt0,rt0,rt1,rt0,rt2,rt5,rt473,rt309,rt3,rt0,rt1,rt0,rt1,(228988729,1113667),rt2,rt5,(92850182,2934792),(42488322,6572190),(164698071,1595668),(207470864,1235216),rt407,rt408] [rt4,rt4,rt4,rt4,rt4,rt4,rt91,rt91,rt146,rt146,rt91,rt105,rt105,rt105,rt647,rt105,rt105,rt105,rt647,rt105,rt105,rt803,rt951,rt407,rt408],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt1,rt2,rt2,rt0,rt0,rt0,rt21,rt5,rt3,rt32,rt0,rt382,rt5,rt903,rt0,rt0,rt250,rt0,rt143,rt144,rt726,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt65,rt9,rt9,rt9,rt65,rt9,rt145,rt803,rt50,rt26,rt27],
quote90 11901 109498409536 4290465535 244279716 1027292 0 0 [rt0,rt0,rt1,rt1,rt3,rt3,rt0,rt0,rt0,rt8,(157088443,1682593),rt6,rt8,rt6,rt6,rt1,rt0,rt1,rt3,(104695433,2584781),(56148926,4941209),rt0,rt0,(137586983,1939426),(148789530,1777392)] [rt2,rt2,rt2,rt2,rt2,rt2,(107668726,2513867),(107668726,2513867),rt2,(166962439,1569802),(107668726,2513867),rt434,rt434,rt434,rt3,rt434,rt434,rt434,rt13,rt434,rt434,(95892441,2836137),(142863050,1859951),(137586983,1939426),(148789530,1777392)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt3,rt5,rt0,rt1,rt117,rt0,rt76,rt21,rt5,rt2,rt32,rt5,rt0,rt25,rt0,rt5,rt2,rt250,rt0,rt143,rt144,rt726,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt65,rt9,rt9,rt9,rt65,rt9,rt145,rt803,rt50,rt26,rt27],
quote90 11901 108072615960 3912379447 215464059 1190065 0 0 [rt0,rt1,rt2,rt3,rt1,rt0,rt8,(163094317,1613988),rt8,rt6,(139945093,1903905),rt0,rt0,rt2,rt0,rt6,rt2,rt2,rt1,(96090209,2830403),(51700796,5378189),rt0,(212890307,1204603),(136863810,1950320),rt2] [rt727,rt727,rt727,rt727,rt727,rt727,(95918640,2835378),(95918640,2835378),rt3,rt2,(95918640,2835378),rt518,rt518,rt518,(136571727,1954719),rt518,rt518,rt518,(136571727,1954719),rt518,(77846261,3527734),(94683279,2871283),(140711744,1892357),(136863810,1950320),rt2],
quote90 0 130419261221 0 202924386 1260898 0 0 [rt5,rt1,rt1,rt1,rt5,rt1,rt1,rt1,rt2,rt2,rt2,rt2,rt2,rt1,rt0,rt1,rt3,rt2,rt0,(119248844,2256607),(63954030,4322565),(190470512,1364077),(221649791,1155123),(138855931,1920312),(149657661,1767475)] [rt70,rt70,rt70,rt70,rt70,rt70,rt310,rt310,rt0,rt765,rt310,rt106,rt106,rt106,rt2,rt106,rt106,rt106,rt901,rt106,rt106,(100472938,2703317),(146501403,1805145),(138855931,1920312),(149657661,1767475)],
quote90 11901 104841365298 4821162096 202924386 1260898 0 0 [rt3,rt6,rt3,rt2,rt2,rt0,rt3,rt6,rt0,rt0,rt3,rt0,rt3,rt0,rt3,rt2,rt6,rt6,rt2,(99568847,2729533),(54134695,5130637),(178681093,1461750),rt0,(137259511,1944359),rt114] [rt728,rt728,rt728,rt728,rt728,rt728,rt650,rt650,(158711526,1664053),(158711526,1664053),rt650,rt93,rt93,rt93,rt902,rt93,rt93,rt93,rt902,rt93,(81511000,3361208),(94137028,2890208),(141581403,1879257),(137259511,1944359),rt114],
quote90 11901 93421645907 5615643593 142702900 1862363 0 0 [rt1,rt2,rt1,rt5,rt0,rt87,rt76,rt21,rt5,rt77,rt32,rt5,rt2,rt5,rt1,rt5,rt897,rt250,rt3,rt143,rt144,rt726,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt65,rt9,rt9,rt9,rt65,rt9,rt145,(89251110,3059484),rt50,rt26,rt27],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt1,rt2,rt1,rt2,rt0,rt0,rt21,rt0,rt2,rt32,rt0,rt0,rt1,rt2,rt1,rt0,rt2,rt1,rt143,rt144,rt726,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt65,rt9,rt9,rt9,rt65,rt9,rt145,rt803,rt50,rt26,rt27]]
private theorem success : checkAll pk1_30_26_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164897870217106,35744781593541420,33758208699341956,46429449268556632,29430863403346304,41575675597788224,42854500582022352,49090669622354632⟩,⟨17164895771602614,30169269915442244,29232758192784328,39229453028373168,26241710266118220,35913113197808184,36603711959058400,43267435582497584⟩,⟨17164895494445798,26462559668544916,23953068106360512,32041141537280980,22316601018360060,30261776842199312,28560166066697672,35295751147358252⟩,⟨16891712274900908,24300311600238476,23953067520402704,30160193641806784,22316600432402252,28414060948371908,28560165480739864,33729335426363100⟩,⟨15925338651531758,23771123577328548,23168470136310344,29056191627226316,21887114280893496,27677996974686036,27530864849981628,32497441664911848⟩,⟨10793273761438886,23296908995260064,22263078482707872,28395557902983948,18363247333028172,27116318838550012,26240483332874736,31446363045545840⟩,⟨9364595688327966,19804282689200228,18985988288222748,26938797940940276,14892876476211586,25744964907842184,22812464154795580,29439697018184496⟩,⟨6756711218302562,17297782966391412,17848320609482282,25029380658364416,14892875031001470,23139450389303512,22812462709585464,27848541761950936⟩,⟨6247341340,10888425407103452,15629998303147322,23483060691870800,8896331785868705,19784750945630816,20151901199111516,26248326450197120⟩,⟨5687254552,9552422496125608,15629997743060534,22519494194517324,8896331225781917,18448748034652976,20151900639024728,25500298251940312⟩,⟨5544995112,9552422353866168,15629997600801094,22519494052257884,8896331083522477,18448747892393536,20151900496765288,25500298109680872⟩,⟨3437820580,8183017837028303,7925398913005577,21531836859385004,8736271898763064,17079343375555668,16661667373948060,24733567673382080⟩,⟨3335156800,8183017734364523,7925398810341797,16108413209549524,8320259012244880,16655708723438206,16245654487429878,24581104198623200⟩]
private theorem credit : claim92 pk1_30_26_16_0 mn introIndices startCap (flat92 51113524297122480) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_26_16_0 lg 51113524297122480 ≤ 88081221439937574 := by decide +kernel
theorem cert : Cert pk1_30_26_16_0 vx1 88081221439937574 := approve _ lg mn tickets _ success 51113524297122480 qs92 credit amount
theorem total : totalFee pk1_30_26_16_0 88081221439937574 ≤ 91517686518868022 := by decide +kernel
end pk1_30_26_16_0_v
namespace pk1_30_26_24_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![0,0,908033028,0],
![0,0,10679314352,1213378495],
![0,83282467629,0,0],
![294650848796,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![48789013289,326117195344,141011143861,620844068],
![7778373037041,240623001819,0,669535170],
![35869087708264,92821597241,29355148559,0],
![0,646055329593,0,0],
![26838815956500,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx14
  | some i => match i.val with
    | 1 => ![720380381833,55813574724,13372966868,223247555]
    | 3 => ![1306015224099,70093520431,23206059858,151731643]
    | 4 => ![1048628114099,69665670846,17410815215,152906172]
    | 5 => vx14
    | 7 => vx14
    | 9 => ![1406093951138,93416174496,22302980668,470108219]
    | 10 => vx14
    | 12 => ![2012625760138,111225281802,27082365886,331603859]
    | 13 => vx14
    | 15 => ![1965896563528,106892413605,22977463512,365300659]
    | 16 => ![2584575022063,130639227574,31793465998,219100482]
    | 17 => ![2074974938278,102709924644,24330891425,397829459]
    | 18 => vx14
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt3,rt1,rt2,rt1,rt1,rt305,(208428304,1229808),rt208,rt2,rt380,rt306,rt1,rt651,rt2,rt0,rt1,rt0,rt652,rt1,rt477,rt253,rt1,rt1,rt127,rt114] [rt14,rt14,rt14,rt14,rt14,rt14,rt60,rt60,rt142,rt142,rt60,rt12,rt12,rt12,rt254,rt12,rt12,rt12,rt254,rt12,rt255,(114424881,2352731),rt300,rt127,rt114],
quote90 11901 70092703896 6420703400 250083199 994510 173787999 1502289 [rt0,rt5,rt0,rt1,rt0,rt0,rt0,rt0,rt1,rt6,(131436324,2032076),rt13,(170873222,1526437),rt3,rt8,rt2,rt0,rt904,rt2,rt767,rt290,rt1,(214077785,1197895),rt970,rt971] [rt40,rt40,rt40,rt40,rt40,rt40,rt316,rt316,rt787,rt787,rt316,rt61,rt61,rt61,rt8,rt61,rt61,rt61,rt788,rt61,rt291,(118977265,2261823),(141496618,1880534),rt970,rt971],
quote90 11901 69664889316 6437163232 202924386 1260898 172384249 1513918 [rt2,rt1,rt0,rt0,rt0,rt755,rt2,(130807314,2041551),rt1,rt2,(113272095,2380225),rt0,(150484509,1758030),rt1,rt1,rt2,rt0,(136768642,1951753),rt1,(83352298,3286090),(35679071,7852989),(213843346,1199220),(208072350,1231819),rt862,rt863] [rt81,rt81,rt81,rt81,rt81,rt81,rt317,rt317,rt673,rt673,rt317,rt124,rt124,rt124,rt674,rt124,rt124,rt124,rt674,rt124,(72381331,3804073),(117421006,2291712),(137527272,1940326),rt862,rt863],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt0,rt0,rt2,rt5,rt3,rt6,rt6,rt21,rt3,rt2,rt32,rt8,rt158,rt6,rt0,rt0,rt0,rt147,rt0,rt148,rt53,rt0,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt54,rt9,rt9,rt9,rt54,rt9,rt55,rt6,rt50,rt26,rt27],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt0,rt0,rt2,rt5,rt2,rt87,rt76,rt21,rt2,rt2,rt32,rt2,rt158,rt0,rt2,rt1,rt0,rt147,rt2,rt148,rt53,rt600,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt54,rt9,rt9,rt9,rt54,rt9,rt55,rt6,rt50,rt26,rt27],
quote90 11901 93415347954 5373838729 188737436 1378435 0 0 [rt0,rt2,rt2,rt1,rt2,rt0,rt0,rt2,rt1,rt473,rt309,rt2,(140570436,1894485),rt5,rt0,rt0,(228988666,1113667),(127758184,2093179),rt1,(88861351,3072987),rt930,(211091835,1214762),(211664805,1211526),rt407,rt408] [rt4,rt4,rt4,rt4,rt4,rt4,rt91,rt91,rt146,rt146,rt91,rt125,rt125,rt125,rt677,rt125,rt125,rt125,rt677,rt125,rt931,rt6,rt951,rt407,rt408],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt1,rt0,rt2,rt2,rt87,rt1,rt21,rt5,rt77,rt32,rt0,rt158,rt5,(238087429,1062271),rt0,rt3,rt147,rt1,rt148,rt53,rt1,rt1,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt54,rt9,rt9,rt9,rt54,rt9,rt55,rt6,rt50,rt26,rt27],
quote90 11901 111224448890 4214771037 248462003 1003667 0 0 [rt2,rt0,rt1,rt5,rt2,rt13,rt6,(188071927,1383948),rt0,rt6,(147243624,1795051),rt6,rt6,rt2,rt6,rt2,rt1,(171424982,1521866),rt8,(105944364,2554994),(44493554,6270679),rt2,rt2,(137171690,1945682),(148505414,1780638)] [rt804,rt804,rt804,rt2,rt804,rt804,(100921067,2690322),(100921067,2690322),rt3,(156498811,1689329),rt30,rt519,rt519,rt519,rt30,rt519,rt519,rt519,rt6,rt519,(90263076,3024424),(120112767,2240015),(143175289,1855248),(137171690,1945682),(148505414,1780638)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt1,rt0,rt5,rt117,rt0,rt76,rt21,rt5,rt3,rt32,rt5,rt158,rt25,rt2,rt5,rt0,rt147,rt2,rt148,rt53,rt1,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt54,rt9,rt9,rt9,rt54,rt9,rt55,rt6,rt50,rt26,rt27],
quote90 11901 106891607337 3968788362 210802347 1216398 0 0 [rt1,rt0,rt1,rt1,rt3,rt0,rt3,rt2,rt6,rt13,(143945864,1843640),rt3,(184914745,1410105),rt8,rt0,rt3,rt2,(168060744,1557256),rt1,rt13,(43637895,6395418),rt0,rt1,(137032578,1947777),rt2] [rt729,rt729,rt729,rt729,rt729,rt729,(98660776,2755864),(98660776,2755864),rt13,rt3,(98660776,2755864),rt520,rt520,rt520,(112913018,2388790),rt520,rt520,rt520,(112913018,2388790),rt520,(88527219,3084564),(118911028,2263095),(140363712,1897599),(137032578,1947777),rt2],
quote90 0 130638405416 0 250671290 991188 0 0 [rt1,rt2,rt1,rt3,rt5,rt1,rt3,(220787896,1159992),rt3,rt0,(187607018,1387800),rt0,rt0,rt0,rt2,rt25,rt3,rt0,rt1,(118851486,2264239),(54966514,5049192),rt1,rt1,rt868,rt869] [rt139,rt139,rt139,rt139,rt139,rt139,(128586216,2077276),(128586216,2077276),(199399298,1290103),(199399298,1290103),(128586216,2077276),rt521,rt521,rt521,(142838458,1860321),rt521,rt521,rt521,(142838458,1860321),rt521,(111509335,2422268),(125497341,2136600),(146402070,1806641),rt868,rt869],
quote90 11901 102709085939 4908314215 223219117 1146258 0 0 [rt3,rt2,rt30,rt0,rt3,rt3,rt2,rt3,rt2,rt0,rt13,rt3,rt3,rt3,rt6,rt0,rt2,rt6,rt3,(98406078,2763249),(45635228,6109023),rt0,rt1,(137357303,1942886),rt2] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt3,(161175462,1635907),rt8,rt522,rt522,rt522,(118189132,2276960),rt522,rt522,rt522,(118189132,2276960),rt522,(92579165,2944181),(117750981,2285375),(141290717,1883636),(137357303,1942886),rt2],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt0,rt0,rt5,rt0,rt2,rt1,rt21,rt5,rt77,rt32,rt1,rt158,rt25,rt1,rt25,rt0,rt147,rt0,rt148,rt53,rt600,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt54,rt9,rt9,rt9,rt54,rt9,rt55,rt6,rt50,rt26,rt27],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt2,rt2,rt0,rt1,rt87,rt0,rt21,rt5,rt77,rt32,rt2,rt158,rt1,rt0,rt5,(183391662,1422724),rt147,rt2,rt148,rt53,rt600,rt83,rt26,rt27] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt54,rt9,rt9,rt9,rt54,rt9,rt55,rt6,rt50,rt26,rt27]]
private theorem success : checkAll pk1_30_26_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164921798006078,35744805521330404,33758232627130940,46429473196345616,29430887331135288,41575699525577208,42854524509811336,49090693550143616⟩,⟨17164915568876734,30169289712716364,29232777990058448,39229472825647304,26241730063392340,35913132995082312,36603731756332520,43267455379771720⟩,⟨17164914600935838,26462578775034956,23953087212850548,32041160643771024,22316620124850100,30261795948689348,28560185173187716,35295770253848324⟩,⟨16891731379875252,24300330705212824,23953086625377044,30160212746781128,22316619537376596,28414080053346252,28560184585714212,33729354531337468⟩,⟨15925354934230692,23771139860027464,23168486419009252,29056207909925228,21887130563592412,27678013257384956,27530881132680536,32497457947610776⟩,⟨10793289944598404,23296925178419544,22263094665867352,28395574086143432,18363263516187676,27116335021709504,26240499516034228,31446379228705340⟩,⟨9364607017473204,19804294018345528,18985999617367980,26938809270085504,14892887805356840,25744976236987408,22812475483940820,29439708347329736⟩,⟨7038619347495841,17297791087731336,17777853728858816,25029388779704284,14892883152341364,23139458510643384,22812470830925344,27848549883290816⟩,⟨407311258660834,10753775674879206,15630006037877198,23483068426600672,8954728291018768,19765454637895240,20151908933841384,26248334184926992⟩,⟨407309921974854,9484269501847412,15630004701191218,22519501152648004,8954726954332788,18438983810794968,20151907597155404,25500305210070992⟩,⟨407309797914810,9484269377787368,15630004577131174,22519501028587960,8954726830272744,18438983686734924,20151907473095360,25500305086010948⟩,⟨8149491872,8183022548699595,7925403624676869,21531841571056296,8736276610434356,17079348087226960,16661672085619352,24733572385053372⟩,⟨8046714408,8183022445922131,7925403521899405,16108417921107132,8320263723802488,16655713434995814,16245659198987486,24581108910180808⟩]
private theorem credit : claim92 pk1_30_26_24_0 mn introIndices startCap (flat92 51113533582334304) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_26_24_0 lg 51113533582334304 ≤ 86684441673844648 := by decide +kernel
theorem cert : Cert pk1_30_26_24_0 vx1 86684441673844648 := approve _ lg mn tickets _ success 51113533582334304 qs92 credit amount
theorem total : totalFee pk1_30_26_24_0 86684441673844648 ≤ 90120906752775096 := by decide +kernel
end pk1_30_26_24_0_v
namespace pk1_30_26_26_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
vx0,
![0,0,13012793889,0],
![0,65863689609,0,0],
vx0,
![581576239313,0,0,935081087],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![48789013289,566230408349,8777649972,620844068],
![7780657868361,0,132121488795,683547010],
![7471419935317,85909274160,29467153653,0],
![28395382941628,490677798894,0,0],
vx26] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984978306,81563330243,14241182327,515609221]
  | some i => match i.val with
    | 1 => ![720380381832,55813633369,13372966869,223247555]
    | 3 => ![1306015224097,70093556134,23206059646,151731643]
    | 4 => ![1008402037767,69915940320,18045609375,152219069]
    | 5 => ![1070774225986,90738081392,17956416409,444254641]
    | 7 => ![957996309936,85712444398,15921307911,483341761]
    | 9 => ![1232237976936,96021937659,20667468586,403161481]
    | 10 => ![856901864936,81563293294,14241182327,515644261]
    | 12 => ![1699072718656,104547651647,24545742871,336857041]
    | 13 => ![860211695936,81563330243,14241182327,515609221]
    | 15 => ![1726809143266,95156169508,21013105079,409895001]
    | 16 => ![2036530346936,130782389544,34171932689,250902706]
    | 17 => ![1375117755556,91343650460,19420003967,439546141]
    | 18 => ![856901864936,81563293294,14241182327,515644261]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt2,rt1,rt2,rt0,rt206,rt474,rt311,rt0,rt475,rt476,rt3,rt651,rt0,rt1,rt5,rt2,rt652,rt0,rt477,rt253,(206677126,1239700),rt1,rt127,rt114] [rt19,rt19,rt19,rt19,rt19,rt19,rt38,rt38,rt215,rt215,rt38,rt12,rt12,rt12,rt254,rt12,rt12,rt12,rt254,rt12,rt255,(114452698,2352068),rt300,rt127,rt114],
quote90 11901 70092703896 6420703400 170456489 1529890 173787999 1502289 [rt1,rt1,rt2,rt3,rt0,rt6,rt0,rt2,rt0,rt3,(111187531,2429943),rt6,(170873222,1526437),rt8,rt13,rt2,rt0,rt904,rt2,rt767,rt290,rt2,rt1,rt970,rt971] [rt107,rt107,rt107,rt107,rt107,rt107,rt653,rt653,(159660247,1653215),(159660247,1653215),rt653,rt61,rt61,rt61,rt8,rt61,rt61,rt61,rt788,rt61,rt291,(118835872,2264539),(141496618,1880534),rt970,rt971],
quote90 11901 69915156494 6427534398 237442172 1065916 173205429 1507115 [rt2,rt0,rt0,rt3,rt1,rt768,rt0,rt769,rt2,(146381936,1806945),(90184495,3027146),rt2,(147298046,1794429),rt0,rt1,rt0,rt2,(133872609,1995377),rt5,(85091460,3215138),rt770,(213009220,1203931),rt1,(135618886,1969072),(147443087,1792773)] [rt71,rt71,rt71,rt71,rt71,rt71,rt312,rt312,rt654,rt654,rt312,rt118,rt118,rt118,rt655,rt118,rt118,rt118,rt655,rt118,rt771,(117779081,2284835),(137962063,1933776),(135618886,1969072),(147443087,1792773)],
quote90 11901 90737291083 5507307108 143728077 1846921 0 0 [rt3,rt3,rt1,rt0,rt0,rt6,rt6,rt772,rt2,rt8,(89122904,3063926),rt6,(146106448,1811095),rt6,rt0,rt0,rt0,(132789618,2011691),rt0,(84847095,3225107),rt773,rt0,(207374568,1235760),(135574104,1969747),(147412450,1793123)] [rt72,rt72,rt72,rt72,rt72,rt72,rt313,rt313,rt656,rt656,rt313,rt119,rt119,rt119,rt657,rt119,rt119,rt119,rt657,rt119,rt774,(117717990,2286008),(137900972,1934696),(135574104,1969747),(147412450,1793123)],
quote90 11901 85711581785 5601627767 128590086 2077201 0 0 [rt1,rt0,rt0,(265225954,940031),rt3,rt906,rt0,rt907,rt2,(131740381,2027496),(81163975,3375366),rt1,(137172827,1945665),rt0,rt0,rt2,rt3,(124670249,2152485),rt3,(79271456,3460109),rt908,(210199108,1219805),rt1,(135238365,1974804),(147182760,1795746)] [rt68,rt68,rt68,rt68,rt68,rt68,rt658,rt658,rt909,rt909,rt658,rt216,rt216,rt216,rt910,rt216,rt216,rt216,rt910,rt216,rt911,(116324080,2312780),(136507062,1955693),(135238365,1974804),(147182760,1795746)],
quote90 11901 96021136688 5269609282 165401039 1587638 0 0 [rt1,rt0,rt1,rt0,rt2,rt0,rt2,rt775,rt5,rt2,(100517651,2702020),rt2,(158896654,1661938),rt5,rt0,rt1,rt1,(144414065,1836587),rt5,(92274636,2954732),rt776,rt1,rt1,(136054779,1962506),(147741297,1789366)] [rt46,rt46,rt46,rt46,rt46,rt46,rt314,rt314,rt659,rt659,rt314,rt120,rt120,rt120,rt660,rt120,rt120,rt120,rt660,rt120,rt777,(119183495,2257862),(139757857,1906726),(136054779,1962506),(147741297,1789366)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt0,rt1,rt1,rt0,rt0,rt84,rt108,rt52,rt389,rt217,rt218,rt2,rt784,rt1,rt778,rt0,rt2,rt661,rt0,rt256,rt292,(207976569,1232360),rt279,rt233,rt234] [rt7,rt7,rt7,rt7,rt7,rt7,rt39,rt39,rt88,rt88,rt39,rt22,rt22,rt22,rt257,rt22,rt22,rt22,rt257,rt22,rt293,(115172298,2334905),rt235,rt233,rt234],
quote90 11901 104546789461 4507616085 202924386 1260898 0 0 [rt1,rt0,rt0,rt3,rt0,rt8,rt1,rt0,rt0,rt8,(133462951,2001548),rt8,rt8,rt30,rt6,rt0,rt1,rt0,rt2,(102900045,2632938),(46171816,6037132),rt0,rt2,(137444541,1941572),(148692080,1778505)] [rt730,rt730,rt730,rt730,rt730,rt730,(91475767,2982409),(91475767,2982409),(191646738,1354332),(191646738,1354332),(91475767,2982409),rt523,rt523,rt523,(119606571,2249737),rt523,rt523,rt523,rt30,rt523,(93667728,2906467),(121548135,2212448),(142414209,1866712),(137444541,1941572),(148692080,1778505)],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt2,rt1,rt2,rt274,rt332,rt210,rt108,rt52,rt913,rt479,rt480,rt1,(129426893,2062344),rt1,rt0,rt5,rt0,(117630317,2287692),rt0,rt256,rt779,(208049333,1231949),rt279,rt569,rt570] [rt7,rt7,rt7,rt7,rt7,rt7,rt121,rt121,rt219,rt219,rt121,rt22,rt22,rt22,rt662,rt22,rt22,rt22,rt662,rt22,rt780,rt6,rt235,rt569,rt570],
quote90 11901 95155356156 4529350900 192780708 1344937 0 0 [rt1,rt2,rt0,rt0,rt0,rt1,rt30,(145924281,1813839),rt2,rt8,(135420355,1972063),rt0,rt0,rt6,rt1,rt3,rt1,rt2,rt0,(93221584,2921924),(46679697,5971148),rt1,(211805293,1210732),(137527112,1940328),(148748570,1777860)] [rt731,rt731,rt731,rt731,rt731,rt731,(92817375,2935928),(92817375,2935928),rt2,rt0,(92817375,2935928),rt524,rt524,rt524,rt972,rt524,rt524,rt524,rt972,rt524,rt13,(118943366,2262474),(139994594,1903160),(137527112,1940328),(148748570,1777860)],
quote90 0 130781584339 0 202924386 1260898 0 0 [rt5,rt0,rt1,rt2,rt5,rt2,rt1,(237305028,1066690),rt2,rt1,rt2,rt0,rt1,rt0,rt0,rt1,rt0,rt3,rt2,(129273167,2064660),rt781,(233910447,1085866),rt1,(138449148,1926439),(149379367,1770654)] [rt973,rt973,rt973,rt0,rt0,rt973,rt315,rt315,rt914,rt914,rt315,rt122,rt122,rt122,rt782,rt122,rt122,rt122,rt782,rt122,rt783,(128824508,2072699),(149007490,1774902),(138449148,1926439),(149379367,1770654)],
quote90 11901 91342817824 5372884836 178165103 1466025 0 0 [rt6,rt1,rt3,rt3,rt0,rt6,rt0,(134861080,1980487),rt1,rt3,rt8,rt1,rt3,rt3,rt6,rt2,rt8,rt8,rt13,(88856924,3073141),(40239878,6947236),rt0,rt1,(136480131,1956099),(148032294,1786042)] [rt732,rt732,rt732,rt732,rt732,rt732,(75806086,3624539),(75806086,3624539),(158817899,1662838),(158817899,1662838),(75806086,3624539),rt525,rt525,rt525,rt8,rt525,rt525,rt525,rt8,rt525,(81633739,3356201),(117885936,2282783),(138903429,1919596),(136480131,1956099),(148032294,1786042)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt2,rt0,rt0,rt275,rt0,rt84,rt108,rt52,rt389,rt217,rt218,rt5,rt784,rt5,rt778,rt1,rt0,rt661,rt0,rt256,rt292,(207976569,1232360),rt279,rt233,rt234] [rt7,rt7,rt7,rt7,rt7,rt7,rt39,rt39,rt88,rt88,rt39,rt22,rt22,rt22,rt257,rt22,rt22,rt22,rt257,rt22,rt293,(115172298,2334905),rt235,rt233,rt234],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt2,rt0,rt5,rt0,rt2,rt211,rt2,rt52,rt0,rt483,rt484,rt2,(129171297,2066195),rt0,rt0,rt5,rt3,(117398017,2292154),rt3,rt256,rt785,rt1,rt1,rt577,rt578] [rt7,rt7,rt7,rt7,rt7,rt7,rt123,rt123,rt220,rt220,rt123,rt22,rt22,rt22,rt664,rt22,rt22,rt22,rt664,rt22,rt786,rt6,rt235,rt577,rt578]]
private theorem success : checkAll pk1_30_26_26_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163314090063972,28743197813388292,26756624919188832,39427865488403504,22429279623193172,34574091817635092,35852916801869228,42089085842201504⟩,⟨10163303880920836,23167678024760468,22231166302102548,32227861137691400,19240118375436480,28911521307126412,29602120068376624,36265843691815816⟩,⟨10163303641510276,19460967815609396,16951476253424990,25039549684345460,15315009165424558,23260184989263792,21558574213762160,28294159294422748⟩,⟨10163303374050414,17298720065800902,16951475985965128,23158602107369208,15315008897964696,21412469413934344,21558573946302296,26727743891925536⟩,⟨10163302794212360,16789046865123526,16197234004803218,22056769985904652,14947029352132764,20677801006171672,20531443208659976,25496006772889152⟩,⟨6672939559340493,16789046199905110,15442991938260944,21398303930588596,12816600300968620,20179242117741956,19270519160976336,24445598789876892⟩,⟨2415053078577084,16085932074359590,12937262337273900,20081372800526396,11039204353962280,19298136675995392,16370240898272484,22486576663698644⟩,⟨2415045779096132,12803639141858598,11923655418574950,18366112872339136,9885617396820356,17315215555606722,16370233598791532,21018078492798352⟩,⟨370334049107883,9428145536982418,10021932730118158,17253617365682000,6273828470605393,15549423296782050,14101890969428940,19695988264199576⟩,⟨370332414512675,8316755989764567,10021931095522950,16366292462919450,6273826836010185,14411311867563940,14101889334833732,19009594323497544⟩,⟨370332135439581,8316755710691473,10021930816449856,16366292183846356,6273826556937091,14411311588490846,14101889055760638,19009594044424448⟩,⟨7269689890,7177579152411084,5703904987092989,15456781886132648,5920631453024758,13244745101160192,11624529170427856,18306037982822768⟩,⟨6560445900,7177578443167094,5214533244587479,12392105127308672,5638696258860060,12955831727690054,10853222943001638,18170358411831632⟩]
private theorem credit : claim92 pk1_30_26_26_0 mn introIndices startCap (flat92 44111937190925488) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_26_26_0 lg 44111937190925488 ≤ 78209797307219840 := by decide +kernel
theorem cert : Cert pk1_30_26_26_0 vx1 78209797307219840 := approve _ lg mn tickets _ success 44111937190925488 qs92 credit amount
theorem total : totalFee pk1_30_26_26_0 78209797307219840 ≤ 81646262386150288 := by decide +kernel
end pk1_30_26_26_0_v
namespace pk1_30_26_2_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
vx0,
![0,0,8869826550,0],
vx0,
vx16,
![1127387320925,110226831761,4142976689,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,167909128072,140899157577,0],
![10526916212976,419708371309,0,1304391077],
![35462319372246,99302468513,41805678933,0],
![0,412574456338,0,0],
![26577749408260,149396924548,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984978307,81563346019,14241182569,515609222]
  | some i => match i.val with
    | 1 => ![720380384170,55813734190,13372967289,223247555]
    | 3 => ![1385615162098,71120643641,21663180527,148911521]
    | 4 => ![1046758386098,69754696789,17440318509,152661752]
    | 5 => ![1102744796147,87717972650,17173275262,459295562]
    | 7 => ![974645137937,84367039973,15576883522,489955562]
    | 9 => ![1260126449124,91834913947,19134579402,421627562]
    | 10 => ![856901864937,81563293294,14241182569,515635502]
    | 12 => ![1702908612937,103358663476,24624496871,316189282]
    | 13 => ![860211695937,81563346019,14241182569,515609222]
    | 15 => ![1558531535937,97051467675,21745896469,373898702]
    | 16 => ![2190864105527,122778244636,30733514849,294948022]
    | 17 => ![1353524480879,91957274026,19676392379,420509202]
    | 18 => ![856901864937,81563293294,14241182569,515635502]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt2,rt5,rt1,rt754,rt206,rt474,rt311,rt1,rt475,rt476,rt2,(167718630,1561164),rt1,rt0,rt1,rt0,rt915,rt3,rt633,rt634,(272450947,914637),rt753,rt137,rt97] [rt19,rt19,rt19,rt19,rt19,rt19,rt38,rt38,rt215,rt215,rt38,rt12,rt12,rt12,rt248,rt12,rt12,rt12,rt248,rt12,rt12,(114578641,2349064),rt335,rt137,rt97],
quote90 11901 71119819265 6381185936 254218655 978719 177158180 1474367 [rt1,rt2,rt1,rt0,rt1,rt3,rt2,(150438695,1758554),rt3,rt6,(116805031,2303542),rt3,rt3,rt6,rt13,rt2,rt1,(200325026,1282434),rt6,rt636,rt637,rt1,rt0,rt423,rt424] [rt733,rt733,rt733,rt733,rt733,rt733,rt666,rt666,(167726722,1561072),(167726722,1561072),rt666,rt35,rt35,rt35,rt3,rt35,rt35,rt35,rt6,rt35,rt35,(119817375,2245688),rt966,rt423,rt424],
quote90 11901 69753914440 6433738060 229477817 1110904 172676360 1511498 [rt0,rt1,rt0,rt2,rt3,(175706979,1486390),rt0,(121113263,2220800),rt2,(150775560,1754706),(92891364,2933365),rt1,(193572398,1338378),rt0,rt1,rt0,rt0,rt2,rt1,rt641,rt642,rt5,(220888989,1159421),rt287,rt288] [rt99,rt99,rt99,rt99,rt99,rt99,rt667,rt667,rt916,rt916,rt667,rt36,rt36,rt36,rt249,rt36,rt36,rt36,rt249,rt36,rt36,(117364498,2292797),rt758,rt287,rt288],
quote90 11901 87717171373 5627275214 148019432 1786189 0 0 [rt0,rt1,rt0,rt1,rt2,rt2,rt2,(119258794,2256416),rt3,rt13,(91379122,2985758),rt8,(191874958,1352441),rt6,rt1,rt2,rt2,(174386571,1497329),rt0,(82701527,3312639),(44353428,6290520),rt5,rt3,rt871,rt872] [rt140,rt140,rt140,rt140,rt140,rt140,rt668,rt668,rt917,rt917,rt668,rt188,rt188,rt188,(117163078,2296666),rt188,rt188,rt188,rt8,rt188,rt188,(117181592,2296310),(145815618,1815475),rt871,rt872],
quote90 11901 84366233679 5656637002 130824826 2041287 0 0 [rt0,rt1,rt1,rt5,rt3,rt2,(219392671,1167873),(108172742,2501847),rt0,(133647462,1998769),(82338909,3327432),rt1,(181727634,1436510),rt0,rt2,rt1,rt0,(165164122,1590345),rt0,(78327852,3504882),(42007793,6648420),rt5,rt1,rt873,rt874] [rt100,rt100,rt100,rt100,rt100,rt100,rt669,rt669,rt918,rt918,rt669,rt189,rt189,rt189,rt919,rt189,rt189,rt189,rt919,rt189,rt189,(116088173,2317310),(144722199,1831946),rt873,rt874],
quote90 11901 91834087059 5437087890 169144488 1544877 0 0 [rt1,rt1,rt2,rt2,rt3,rt2,rt2,(132878963,2010345),rt5,(166348662,1576813),(102485802,2644950),rt0,rt0,rt5,rt0,rt0,(217212008,1180191),rt3,rt5,(88074964,3100232),(47235243,5898971),(281834680,881655),rt1,(144588867,1833954),(153048056,1728747)] [rt258,rt258,rt258,rt258,rt258,rt258,rt670,rt670,rt920,rt920,rt670,rt190,rt190,rt190,rt921,rt190,rt190,rt190,rt921,rt190,rt190,(118524951,2270510),(147158977,1796018),(144588867,1833954),(153048056,1728747)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt1,rt0,rt1,rt1,rt2,rt3,rt2,rt52,rt389,rt217,rt218,rt2,rt3,rt5,(239070012,1056720),rt0,rt0,(156687290,1687176),rt2,rt392,rt923,rt1,rt1,rt173,rt174] [rt7,rt7,rt7,rt7,rt7,rt7,rt39,rt39,rt88,rt88,rt39,rt73,rt73,rt73,rt393,rt73,rt73,rt73,rt393,rt73,rt73,rt875,rt175,rt173,rt174],
quote90 11901 103357809570 4559758138 225912744 1131043 0 0 [rt0,rt1,rt1,rt2,rt1,rt2,rt2,rt0,rt2,rt2,(133733650,1997470),rt13,rt8,rt2,rt2,rt0,rt1,rt0,rt8,(103115835,2626681),rt152,rt5,rt2,(145907024,1814099),(153949853,1718446)] [rt734,rt734,rt734,rt734,rt734,rt734,(91661304,2975981),(91661304,2975981),rt0,rt3,(91661304,2975981),rt526,rt526,rt526,rt8,rt526,rt526,rt526,rt6,rt526,(83330386,3286984),(122285168,2198292),(150919195,1753065),(145907024,1814099),(153949853,1718446)],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt2,rt280,rt3,rt274,rt0,rt210,rt108,rt52,rt0,rt479,rt480,rt5,(172662879,1511610),rt1,rt0,rt5,rt922,(156925571,1684454),rt2,rt392,(39912403,7006061),rt5,rt224,rt338,rt339] [rt7,rt7,rt7,rt7,rt7,rt7,rt121,rt121,rt219,rt219,rt121,rt191,rt191,rt191,rt927,rt191,rt191,rt191,rt927,rt191,rt191,rt6,rt175,rt338,rt339],
quote90 11901 97050604589 4438827507 199503564 1289239 0 0 [rt0,rt0,rt2,rt1,rt1,rt0,rt6,(151013109,1751992),rt2,rt3,(123544730,2174101),rt0,rt2,rt2,rt0,rt0,rt1,rt1,rt1,(95229257,2855368),(52699336,5271175),rt1,rt1,(145477215,1820573),(153655806,1721804)] [rt735,rt735,rt735,rt735,rt735,rt735,(84677799,3232014),(84677799,3232014),rt0,rt0,(84677799,3232014),rt527,rt527,rt527,rt3,rt527,rt527,rt527,(139209449,1914986),rt527,(79349769,3456393),(120227113,2237819),(148947551,1775587),(145477215,1820573),(153655806,1721804)],
quote90 0 122777460037 0 250671290 991188 0 0 [rt5,rt2,rt1,rt0,rt1,rt2,rt0,rt1,rt0,rt1,(168169471,1556014),rt1,rt2,rt1,rt2,rt5,rt2,rt2,rt2,(119852870,2245006),(64277973,4299753),rt0,(234664322,1081607),rt876,rt877] [rt116,rt116,rt116,rt116,rt2,rt116,rt672,rt672,(241483726,1043086),rt1,rt672,rt192,rt192,rt192,(169795333,1537442),rt192,rt192,rt192,rt2,rt192,rt192,(126469427,2117930),(155103454,1705268),rt876,rt877],
quote90 11901 91956395255 5347806239 180517291 1446537 0 0 [rt6,rt0,rt3,rt5,rt1,rt3,rt0,rt3,rt5,rt3,(109077052,2480278),rt0,rt3,rt1,rt6,rt5,rt6,rt8,rt3,(89559384,3048804),(48945454,5688669),rt0,rt1,(144866912,1829766),(153238276,1726574)] [rt736,rt736,rt736,rt736,rt736,rt736,rt80,rt80,(156629695,1687834),rt3,rt80,rt528,rt528,rt528,(129293274,2064357),rt528,rt528,rt528,(129293274,2064357),rt528,(73697522,3732203),(118564860,2269744),(147530082,1791779),(144866912,1829766),(153238276,1726574)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt2,rt2,rt3,rt275,rt1,rt84,rt108,rt52,rt1,rt217,rt218,rt0,rt2,rt5,rt1,rt1,rt0,rt2,rt1,rt392,rt923,rt5,rt224,rt173,rt174] [rt7,rt7,rt7,rt7,rt7,rt7,rt39,rt39,rt88,rt88,rt39,rt73,rt73,rt73,rt393,rt73,rt73,rt73,rt393,rt73,rt73,rt875,rt175,rt173,rt174],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt0,rt3,rt5,rt0,rt1,rt211,rt2,rt52,rt0,rt483,rt484,rt0,rt0,rt2,rt2,rt5,rt3,(156693271,1687107),rt2,rt392,(39853320,7016674),rt5,rt224,rt342,rt343] [rt7,rt7,rt7,rt7,rt7,rt7,rt123,rt123,rt220,rt220,rt123,rt193,rt193,rt193,rt929,rt193,rt193,rt193,rt929,rt193,rt193,rt6,rt175,rt342,rt343]]
private theorem success : checkAll pk1_30_26_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163318158658864,28743201881983184,26756628987783720,39427869556998400,22429283691788068,34574095886229988,35852920870464124,42089089910796400⟩,⟨10163311569197088,23167685713036720,22231173990378804,32227868825967652,19240126063712696,28911528995402668,29602127756652876,36265851380092064⟩,⟨10163311237517738,19460975411616856,16951483849432454,25039557280352928,15315016761432002,23260192585271248,21558581809769616,28294166890430208⟩,⟨10163311014289066,17298727706039556,16951483626203782,23158609747607864,15315016538203330,21412477054172984,21558581586540944,26727751532164192⟩,⟨10163310338480028,16789054409391198,16197241549070886,22056777530172320,14947036896400418,20677808550439336,20531450752927636,25496014317156840⟩,⟨6672947638840084,16789054279404722,15443000017760554,21398312010088204,12816608380468224,20179250197241560,19270527240475940,24445606869376512⟩,⟨5490457235579689,15041174575337802,12937266095327272,20081376558579776,11094284230172666,19298140434048764,16370244656325856,22486580421752012⟩,⟨2478836709276959,12748106274329298,11949711021346548,18366118300182176,9845626109889104,17328444387109836,16370239026634570,21018083920641392⟩,⟨670779567295437,9328821308390336,10055535034847988,17242514770926962,6233125785943147,15562886841377048,14101896033748364,19695993328519000⟩,⟨670776342624909,8266481673769514,10055531810177460,16360673541829564,6233122561272619,14418127658984570,14101892809077836,19009597797741648⟩,⟨670776172165581,8266481503310186,10055531639718132,16360673371370236,6233122390813291,14418127488525242,14101892638618508,19009597627282320⟩,⟨8626992706,7177580509713900,5703906344395805,15456783243435464,5920632810327574,13244746458463008,11624530527730672,18306039340125584⟩,⟨7917747348,7177579800468542,5214534601888927,12392106484610120,5638697616161508,12955833084991502,10853224300303086,18170359769133080⟩]
private theorem credit : claim92 pk1_30_26_2_0 mn introIndices startCap (flat92 44111961114992432) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_26_2_0 lg 44111961114992432 ≤ 81497425400123480 := by decide +kernel
theorem cert : Cert pk1_30_26_2_0 vx1 81497425400123480 := approve _ lg mn tickets _ success 44111961114992432 qs92 credit amount
theorem total : totalFee pk1_30_26_2_0 81497425400123480 ≤ 84933890479053928 := by decide +kernel
end pk1_30_26_2_0_v
namespace pk1_30_26_8_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![0,0,1580155711,0],
vx0,
![0,0,10007191669,0],
![294650848796,83282467629,0,1213378495],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![48789013289,730650025476,9011267041,620844068],
![13675951589190,0,167623741239,55859096],
![31413786104425,0,0,0],
![0,574967098521,0,0],
vx28] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1264476174328,93416142330,15554623740,470108333]
  | some i => match i.val with
    | 1 => ![720380381833,55813551367,13372967288,223247555]
    | 3 => ![1306015224099,69797899864,23206059988,162867633]
    | 4 => ![1048628114099,69665670846,17410815458,179718953]
    | 5 => vx4
    | 7 => vx4
    | 9 => ![1406093951138,93416142330,22302980240,470107566]
    | 10 => vx4
    | 12 => ![2085155362648,102709876872,26946959210,416377413]
    | 13 => ![1264476174328,93416142330,15554623740,470108333]
    | 15 => ![2132015479468,103052529066,22204934325,413308493]
    | 16 => ![2430280835472,125181927980,35405033378,393780993]
    | 17 => ![2049346668138,102709876872,24537372998,418722173]
    | 18 => vx4
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt0,rt2,rt2,rt305,rt3,rt208,rt0,rt380,rt306,rt1,rt651,rt3,rt1,rt5,rt0,rt652,rt5,rt477,rt253,rt5,rt1,rt98,rt62] [rt14,rt14,rt14,rt14,rt14,rt14,rt60,rt60,rt142,rt142,rt60,rt12,rt12,rt12,rt254,rt12,rt12,rt12,rt254,rt12,rt255,(138680750,1922950),rt453,rt98,rt62],
quote90 11901 69797115542 6432075931 202924386 1260898 172818111 1510324 [rt1,rt2,rt0,rt0,rt0,rt6,rt1,rt2,rt2,rt3,rt3,rt6,rt0,rt6,rt3,rt0,rt1,rt904,rt3,rt767,rt290,rt0,rt1,rt186,rt187] [rt40,rt40,rt40,rt40,rt40,rt40,rt316,rt316,rt787,rt787,rt316,rt61,rt61,rt61,rt788,rt61,rt61,rt61,rt788,rt61,rt291,(143990318,1842971),rt974,rt186,rt187],
quote90 11901 69664889316 6437163232 229089618 1113097 172384249 1513918 [rt1,rt0,rt0,rt1,rt1,rt755,rt3,(130807314,2041551),rt1,rt2,(113272095,2380225),rt0,(150484509,1758030),rt1,rt0,rt0,(205564892,1245983),(136768642,1951753),rt5,(83352298,3286090),(35679071,7852989),rt1,(214568429,1195124),rt607,rt608] [rt81,rt81,rt81,rt81,rt81,rt81,rt317,rt317,rt673,rt673,rt317,rt124,rt124,rt124,rt674,rt124,rt124,rt124,rt674,rt124,(72381331,3804073),(141656757,1878122),(141820894,1875649),rt607,rt608],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt2,rt1,rt1,rt0,rt117,rt3,rt2,rt21,rt0,rt6,rt32,rt3,rt158,rt8,rt3,rt1,rt0,rt147,rt2,rt148,rt53,rt1,rt112,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt54,rt9,rt9,rt9,rt54,rt9,rt55,rt15,rt141,rt15,rt28],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt0,rt0,rt3,rt5,rt1,rt0,rt76,rt21,rt2,rt77,rt32,rt1,rt158,rt1,rt2,rt1,(183391662,1422724),rt147,rt1,rt148,rt53,rt1,rt112,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt54,rt9,rt9,rt9,rt54,rt9,rt55,rt15,rt141,rt15,rt28],
quote90 11901 93415347954 5373838729 188737436 1378435 0 0 [rt1,rt0,rt0,rt0,rt2,rt0,rt5,rt764,rt5,rt473,rt309,rt1,(140570436,1894485),rt5,rt3,rt2,(228988666,1113667),(127758184,2093179),rt5,(88861351,3072987),rt930,rt5,(218160883,1174831),rt675,rt676] [rt4,rt4,rt4,rt4,rt4,rt4,rt91,rt91,rt146,rt146,rt91,rt125,rt125,rt125,rt677,rt125,rt125,rt125,rt677,rt125,rt931,(140522056,1895214),(144195359,1839882),rt675,rt676],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt0,rt3,rt0,rt2,rt0,rt2,rt21,rt5,rt2,rt32,rt1,rt158,rt1,rt1,rt2,rt2,rt147,rt1,rt148,rt53,rt5,rt112,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt54,rt9,rt9,rt9,rt54,rt9,rt55,rt15,rt141,rt15,rt28],
quote90 11901 102709085939 4588207553 247219739 1010685 0 0 [rt0,rt1,rt1,rt0,rt0,rt0,rt1,rt2,rt3,rt6,(152362151,1736582),rt3,rt3,rt2,rt6,rt3,rt2,rt0,rt2,(105573387,2563842),(45821642,6082628),rt2,rt3,(141681251,1877753),(151322247,1748461)] [rt3,rt3,rt3,rt3,rt3,rt3,(104429316,2591128),(104429316,2591128),(161939070,1627184),(161939070,1627184),rt8,rt529,rt529,rt529,rt6,rt529,rt529,rt529,rt6,rt529,(92957338,2931079),(146678662,1802475),(147376166,1793537),(141681251,1877753),(151322247,1748461)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt5,rt2,rt626,rt1,rt2,rt76,rt21,rt5,rt3,rt32,rt5,rt158,rt1,rt1,rt25,rt2,rt147,rt2,rt148,rt53,rt1,rt1,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt54,rt9,rt9,rt9,rt54,rt9,rt55,rt15,rt141,rt15,rt28],
quote90 11901 103051747179 4152192903 203714923 1256433 0 0 [rt2,rt2,rt0,rt0,rt0,rt0,rt3,rt2,rt0,rt3,rt2,rt0,rt3,rt2,rt3,rt3,rt1,rt0,rt3,(92581538,2944099),(46679697,5971148),rt0,(218059281,1175405),(141820753,1875651),(151417685,1747371)] [rt737,rt737,rt737,rt737,rt737,rt737,(106695937,2537069),(106695937,2537069),rt13,rt30,(106695937,2537069),rt80,rt80,rt80,rt972,rt80,rt80,rt80,rt972,rt80,rt13,rt969,rt969,(141820753,1875651),(151417685,1747371)],
quote90 0 125181093413 0 250671290 991188 0 0 [rt1,rt2,rt25,rt0,rt1,rt1,rt2,rt1,rt1,rt2,rt0,rt0,rt2,rt1,rt1,rt5,rt0,rt0,rt1,(128746191,2074203),rt789,rt5,rt1,rt294,rt295] [rt74,rt74,rt74,rt74,rt74,rt74,rt679,rt679,rt932,rt932,rt679,rt221,rt221,rt221,rt933,rt221,rt221,rt221,rt933,rt221,rt790,(149807690,1765762),(153169368,1727361),rt294,rt295],
quote90 11901 102709085939 4908314215 225113443 1135558 0 0 [rt13,rt3,rt2,rt1,rt1,rt1,rt1,rt2,rt2,rt1,rt3,rt2,rt13,rt0,rt13,rt2,rt6,rt8,rt6,(98971780,2746846),(45165947,6175471),rt1,rt1,rt975,rt976] [rt3,rt3,rt3,rt3,rt3,rt3,(102697246,2638819),(102697246,2638819),(159253140,1657866),(159253140,1657866),(102697246,2638819),rt530,rt530,rt530,(116949488,2300768),rt530,rt530,rt530,(116949488,2300768),rt530,(91627144,2977165),rt977,rt977,rt975,rt976],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt2,rt2,rt5,rt2,rt2,rt76,rt21,rt5,rt77,rt32,rt5,rt158,rt25,(238087429,1062271),rt5,rt0,rt147,rt5,rt148,rt53,rt5,rt112,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt54,rt9,rt9,rt9,rt54,rt9,rt55,rt15,rt141,rt15,rt28],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt2,rt0,rt0,rt1,rt3,rt0,rt21,rt0,rt77,rt32,rt2,rt3,rt0,rt1,rt5,rt0,rt147,rt2,rt148,rt53,rt0,rt1,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt9,rt9,rt9,rt54,rt9,rt9,rt9,rt54,rt9,rt55,rt15,rt141,rt15,rt28]]
private theorem success : checkAll pk1_30_26_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164909898925186,35744793622249504,33758220728050044,46429461297264720,29430875432054388,41575687626496304,42854512610730440,49090681651062720⟩,⟨17164904186618314,30169278330457944,29232766607800028,39229461443388872,26241718681133920,35913121612823888,36603720374074104,43267443997513296⟩,⟨17164903153726434,26462567327825552,23953075765641148,32041149196561616,22316608677640696,30261784501479940,28560173725978308,35295758806638904⟩,⟨16891719890342954,24300319215680524,23953075135844752,30160201257248832,22316608047844300,28414068563813956,28560173096181912,33729343041805160⟩,⟨15925345206939568,23771130132736352,23168476691718140,29056198182634112,21887120836301296,27678003530093844,27530871405389428,32497448220319652⟩,⟨10793280315702932,23296915549524080,22263085036971864,28395564457247932,18363253887292196,27116325392814012,26240489887138740,31446369599809836⟩,⟨9364599722794412,19804286723666684,18985992322689208,26938801975406728,14892880510678072,25744968942308624,22812468189262048,29439701052650948⟩,⟨7145238831341039,17297785798544456,17751192246413990,25029383490517460,14892877863154548,23139453221456556,22812465541738524,27848544594103980⟩,⟨9098947976,10888428258710088,15630001154753964,23483063543477424,8896334637475352,19784753797237452,20151904050718152,26248329301803744⟩,⟨8745843672,9552425554714728,15630000801649660,22519497253106440,8896334284371048,18448751093242092,20151903697613848,25500301310529432⟩,⟨8623607188,9552425432478244,15630000679413194,22519497130869956,8896334162134564,18448750971005608,20151903575377372,25500301188292948⟩,⟨5516212920,8183019915420643,7925400991397917,21531838937777344,8736273977155404,17079345453948008,16661669452340400,24733569751774420⟩,⟨5410261020,8183019809468743,7925400885446017,16108415284653744,8320261087349100,16655710798542426,16245656562534098,24581106273727420⟩]
private theorem credit : claim92 pk1_30_26_8_0 mn introIndices startCap (flat92 51113517545020192) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_26_8_0 lg 51113517545020192 ≤ 87536506568199653 := by decide +kernel
theorem cert : Cert pk1_30_26_8_0 vx1 87536506568199653 := approve _ lg mn tickets _ success 51113517545020192 qs92 credit amount
theorem total : totalFee pk1_30_26_8_0 87536506568199653 ≤ 90972971647130101 := by decide +kernel
end pk1_30_26_8_0_v
namespace pk1_30_2_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![0,0,3434819765,1213378495],
vx0,
![0,0,8152544699,0],
![1291938176952,164341282658,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,69156709910,141011178351,0],
![12769823018228,536943796023,0,1290379237],
![35131704086730,618457803035,51967536105,0],
vx0,
![26360447061980,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx15
  | some i => match i.val with
    | 1 => ![720380386105,55813566986,13372967067,223247555]
    | 3 => ![1434749249845,71754603473,20710816382,147170786]
    | 4 => ![1074197921099,68485859116,17007305647,156904459]
    | 5 => vx15
    | 7 => vx15
    | 9 => ![1406093951138,93416203391,22302980331,470108220]
    | 10 => vx15
    | 12 => ![2279093915138,109923460696,25851808536,293099280]
    | 13 => vx15
    | 15 => ![2001458683408,106944767790,22999999023,327114360]
    | 16 => ![2667826645860,125036205960,29844793196,235244970]
    | 17 => ![2084398221508,108277266668,23851936790,310752140]
    | 18 => vx15
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt0,rt0,rt0,rt305,rt1,rt208,rt0,rt380,rt306,rt3,rt1,rt0,rt2,rt5,rt0,(184935653,1409932),rt0,rt795,rt796,rt5,(227320630,1123090),rt611,rt289] [rt14,rt14,rt14,rt14,rt14,rt14,rt60,rt60,rt142,rt142,rt60,rt12,rt12,rt12,rt296,rt12,rt12,rt12,rt296,rt12,rt12,(114655357,2347234),(150249559,1760714),rt611,rt289],
quote90 11901 71753820976 6356793214 202924386 1260898 179238472 1457132 [rt0,rt1,rt2,rt2,rt0,rt6,rt0,(153723987,1721026),rt3,rt8,(140521306,1895225),rt2,rt1,rt6,rt2,rt1,rt0,rt3,rt13,rt797,rt798,rt2,(234924619,1080137),rt612,rt613] [rt48,rt48,rt48,rt48,rt48,rt48,rt320,rt320,rt946,rt2,rt320,rt44,rt44,rt44,rt6,rt44,rt44,rt44,rt3,rt44,rt44,(119681281,2248302),(155275484,1703303),rt612,rt613],
quote90 11901 68485077700 6482555565 223780276 1143088 168389101 1553505 [rt2,rt0,rt5,rt0,rt1,rt1,rt0,rt947,rt1,rt2,(115076597,2337188),rt0,rt0,rt0,rt2,rt2,(202838588,1261609),rt3,rt5,rt799,rt800,rt1,rt1,rt614,rt615] [rt49,rt49,rt49,rt49,rt49,rt49,rt321,rt321,rt700,rt700,rt321,rt45,rt45,rt45,rt297,rt45,rt45,rt45,rt297,rt45,rt45,(117144630,2297020),(152738832,1732279),rt614,rt615],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt0,rt2,rt2,rt1,rt2,rt2,rt3,rt21,rt6,rt8,rt32,rt2,rt0,rt3,rt2,rt0,rt0,rt0,rt0,rt153,rt154,rt1,rt0,rt102,rt103] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt11,rt11,rt11,rt66,rt11,rt11,rt11,rt66,rt11,rt11,rt6,rt244,rt102,rt103],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt0,rt1,rt1,rt5,rt2,rt2,rt76,rt21,rt1,rt77,rt32,rt2,(208351601,1230241),rt1,rt0,rt2,rt0,rt298,rt2,rt153,rt154,rt5,rt358,rt102,rt103] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt11,rt11,rt11,rt66,rt11,rt11,rt11,rt66,rt11,rt11,rt6,rt244,rt102,rt103],
quote90 11901 93415347954 5373838729 188737436 1378435 0 0 [rt1,rt0,rt2,rt1,rt1,rt2,rt0,rt2,rt5,rt473,rt309,rt2,rt2,rt5,rt0,rt0,rt1,rt2,rt5,(92850204,2934791),(50755300,5480378),rt5,rt1,(150854024,1753809),(156891695,1684841)] [rt4,rt4,rt4,rt4,rt4,rt4,rt91,rt91,rt146,rt146,rt91,rt109,rt109,rt109,rt701,rt109,rt109,rt109,rt701,rt109,rt109,rt6,(155389674,1701998),(150854024,1753809),(156891695,1684841)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt1,rt0,rt2,rt0,rt0,rt2,rt21,rt1,rt77,rt32,rt3,rt2,rt25,(238087579,1062270),rt0,rt0,rt2,rt1,rt153,rt154,rt5,rt358,rt102,rt103] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt11,rt11,rt11,rt66,rt11,rt11,rt11,rt66,rt11,rt11,rt6,rt244,rt102,rt103],
quote90 11901 109922616842 4271862159 237172485 1067439 0 0 [rt0,rt0,rt2,rt1,rt3,rt3,rt0,rt3,rt1,rt0,(166048701,1580240),rt2,rt30,rt3,rt3,rt0,rt1,rt0,rt6,(102573021,2642421),(66740794,4135951),rt1,(238774926,1058387),(153452934,1724122),(158669699,1664531)] [rt738,rt738,rt738,rt738,rt738,rt738,(113810104,2367394),(113810104,2367394),(176485906,1479937),rt0,(113810104,2367394),rt435,rt435,rt435,rt13,rt435,rt435,rt435,rt3,rt435,rt435,(121485940,2213642),(157820378,1674232),(153452934,1724122),(158669699,1664531)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt5,rt2,rt5,rt117,rt0,rt76,rt21,rt5,rt77,rt32,rt5,rt0,rt5,rt0,rt25,rt801,rt298,rt2,rt153,rt154,rt5,rt358,rt102,rt103] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt11,rt11,rt11,rt66,rt11,rt11,rt11,rt66,rt11,rt11,rt6,rt244,rt102,rt103],
quote90 11901 106943985580 3966286602 211009096 1215230 0 0 [rt0,rt0,rt1,rt1,rt1,rt0,rt3,(159722157,1652508),rt8,rt13,(146455546,1805836),rt0,rt0,rt6,rt2,rt2,rt0,rt0,rt0,(94759844,2868979),(61657021,4485212),rt1,(235819683,1075081),rt878,rt879] [rt245,rt245,rt245,rt245,rt245,rt245,(100380917,2705985),(100380917,2705985),rt6,rt6,(100380917,2705985),rt436,rt436,rt436,(162871881,1616529),rt436,rt436,rt436,(162871881,1616529),rt436,rt436,(120272881,2236940),(155867084,1696545),rt878,rt879],
quote90 0 125035419978 0 273805372 909876 0 0 [rt1,rt1,rt5,rt2,rt1,rt1,rt0,rt1,rt0,rt0,rt3,rt1,rt0,rt2,rt0,rt1,rt1,rt1,rt1,(113512705,2374487),(73858881,3723392),rt5,rt0,rt880,rt881] [rt79,rt79,rt79,rt79,rt79,rt79,rt322,rt322,rt1,rt1,rt322,rt110,rt110,rt110,(195104055,1325688),rt110,rt110,rt110,rt0,rt110,rt110,(124961096,2146899),(160555299,1642991),rt880,rt881],
quote90 11901 108276396520 4680762928 218825038 1171079 0 0 [rt30,rt2,rt6,rt0,rt0,rt0,rt1,(165638392,1584927),rt0,rt3,rt3,rt3,rt2,rt0,rt8,rt2,rt3,rt2,rt8,(97093920,2801298),(63175726,4377374),rt5,(236702520,1070094),(152873328,1730743),rt289] [rt739,rt739,rt739,rt739,rt739,rt739,(104392697,2592002),(104392697,2592002),(161882285,1627833),rt2,(104392697,2592002),rt437,rt437,rt437,rt2,rt437,rt437,rt437,(166883660,1570702),rt437,rt437,(120856400,2225733),(156450603,1689879),(152873328,1730743),rt289],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt5,rt1,rt626,rt1,rt87,rt76,rt21,rt5,rt77,rt32,rt5,rt1,rt5,rt1,rt5,rt801,rt298,rt0,rt153,rt154,rt5,rt358,rt102,rt103] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt11,rt11,rt11,rt66,rt11,rt11,rt11,rt66,rt11,rt11,rt6,rt244,rt102,rt103],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt1,rt0,rt1,rt0,rt2,rt0,rt21,rt1,rt2,rt32,rt2,rt1,rt0,rt2,rt5,rt2,rt0,rt0,rt153,rt154,(273865017,909667),rt358,rt102,rt103] [rt4,rt4,rt4,rt4,rt4,rt4,rt10,rt10,rt16,rt16,rt10,rt11,rt11,rt11,rt66,rt11,rt11,rt11,rt66,rt11,rt11,rt6,rt244,rt102,rt103]]
private theorem success : checkAll pk1_30_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164926529631666,35744810252955980,33758237358756516,46429477927971192,29430892062760864,41575704257202784,42854529241436912,49090698281769192⟩,⟨17164925866045882,30169300009885512,29232788287227596,39229483122816440,26241740360561488,35913143292251452,36603742053501664,43267465676940856⟩,⟨17164924717590570,26462588891689688,23953097329505284,32041170760425752,22316630241504832,30261806065344084,28560195289842436,35295780370503040⟩,⟨16891741488251952,24300340813589520,23953096733753748,30160222855157828,22316629645753296,28414090161722952,28560194694090900,33729364639714152⟩,⟨15925363180033982,23771148105830768,23168494664812564,29056216155728536,21887138809395716,27678021503188256,27530889378483840,32497466193414068⟩,⟨10793298058640512,23296933292461672,22263102779909460,28395582200185536,18363271630229788,27116343135751608,26240507630076336,31446387342747416⟩,⟨9364612476037422,19804299476909612,18986005075932236,26938814728649760,14892893263921076,25744981695551656,22812480942505076,29439713805893964⟩,⟨6433841311258789,17297795413055768,17929053644573786,25029393105028852,14892887477665916,23139462835967940,22812475156249916,27848554208615360⟩,⟨267545939100990,10799989039891060,15630009975127388,23483072363850836,8934695376768207,19772083003600760,20151912871091580,26248338122177160⟩,⟨267544365568082,9507663159512746,15630008401594480,22519504853051248,8934693803235299,18442340616959564,20151911297558672,25500308910474236⟩,⟨267544248076502,9507663042021166,15630008284102900,22519504735559668,8934693685743719,18442340499467984,20151911180067092,25500308792982656⟩,⟨10895035976,8183025294243699,7925406370220973,21531844316600400,8736279355978460,17079350832771064,16661674831163456,24733575130597476⟩,⟨10791637616,8183025190845339,7925406266822613,16108420666030340,8320266468725696,16655716179919022,16245661943910694,24581111655104016⟩]
private theorem credit : claim92 pk1_30_2_0_0 mn introIndices startCap (flat92 51113537056385680) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_2_0_0 lg 51113537056385680 ≤ 92591301675918293 := by decide +kernel
theorem cert : Cert pk1_30_2_0_0 vx1 92591301675918293 := approve _ lg mn tickets _ success 51113537056385680 qs92 credit amount
theorem total : totalFee pk1_30_2_0_0 92591301675918293 ≤ 96027766754848741 := by decide +kernel
end pk1_30_2_0_0_v
namespace pk1_30_2_2_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
vx0,
![0,0,12496138299,0],
![0,146922504638,516672675,0],
vx16,
![1578863567468,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,69156709910,140899173257,0],
![12772107849548,536434007209,0,1304391077],
![4787621742544,462114466916,52079541199,0],
![30341797512866,0,0,0],
![26360447061981,144490491866,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984978308,81563359138,14241182622,515609222]
  | some i => match i.val with
    | 1 => ![720380386105,55813797064,13372966801,223247555]
    | 3 => ![1434749249845,71754603473,20710816382,147170786]
    | 4 => ![1074197921098,68485859116,17007305381,156904459]
    | 5 => ![1121956160868,85972079709,16702679881,468334422]
    | 7 => ![987156799937,83492066903,15318047421,494926862]
    | 9 => ![1264604741576,90071472128,18888432758,430127682]
    | 10 => ![856901864937,81563293294,14241182622,515631122]
    | 12 => ![1822480369937,102738971750,23898319042,330136662]
    | 13 => ![860211695937,81563359138,14241182622,515609222]
    | 15 => ![1603069163937,95550616768,21644572522,373421282]
    | 16 => ![2281462259937,116309745414,28612885342,294948022]
    | 17 => ![1387247240594,90852710812,19427695578,415997802]
    | 18 => ![856901864937,81563293294,14241182622,515631122]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt1,rt1,rt0,rt754,rt206,rt0,rt311,rt2,rt475,rt476,rt1,rt2,rt0,rt2,rt5,rt0,(184935653,1409932),rt3,rt795,rt796,(272450985,914637),(227320630,1123090),rt611,rt289] [rt19,rt19,rt19,rt19,rt19,rt19,rt38,rt38,rt215,rt215,rt38,rt12,rt12,rt12,rt296,rt12,rt12,rt12,rt296,rt12,rt12,(114578641,2349064),(150249559,1760714),rt611,rt289],
quote90 11901 71753820976 6356793214 250671290 991188 179238472 1457132 [rt0,rt0,rt2,rt0,rt2,rt6,rt1,(143825053,1845460),rt0,rt3,(120272514,2236947),rt6,rt1,rt3,rt13,rt2,rt2,rt0,rt2,rt797,rt798,rt1,(234924619,1080137),rt612,rt613] [rt138,rt138,rt138,rt138,rt138,rt138,rt704,rt704,rt0,rt0,rt704,rt44,rt44,rt44,rt3,rt44,rt44,rt44,rt3,rt44,rt44,(119604565,2249775),(155275484,1703303),rt612,rt613],
quote90 11901 68485077700 6482555565 223780276 1143088 168389101 1553505 [rt1,rt2,rt0,rt2,rt2,rt820,rt1,(118106228,2278552),rt1,(153918670,1718802),(94827804,2867008),rt0,rt0,rt3,rt0,rt2,rt0,rt2,rt1,rt799,rt800,rt1,rt1,rt614,rt615] [rt94,rt94,rt94,rt94,rt94,rt94,rt705,rt705,(136168422,1960794),(136168422,1960794),rt705,rt45,rt45,rt45,rt297,rt45,rt45,rt45,rt297,rt45,rt45,(117067914,2298494),(152738832,1732279),rt614,rt615],
quote90 11901 85971212139 5696629890 150598136 1756732 0 0 [rt2,rt0,rt2,rt2,rt0,rt6,rt3,(115990774,2319181),rt3,rt13,(92734897,2938786),rt6,rt0,rt6,rt1,rt0,rt0,rt0,rt2,(81412248,3365237),(52972186,5244460),rt1,rt2,(151214444,1749692),(157138270,1682024)] [rt269,rt269,rt269,rt269,rt269,rt269,rt706,rt706,rt957,rt957,rt706,rt198,rt198,rt198,rt6,rt198,rt198,rt198,rt3,rt198,rt198,(116859266,2302501),(152530185,1734662),(151214444,1749692),(157138270,1682024)],
quote90 11901 83491241057 5692414117 132504240 2015989 0 0 [rt1,rt0,rt0,rt5,rt1,(154291433,1714544),(215747090,1188466),(106375268,2544717),rt0,(135080639,1977180),(83221875,3291410),rt0,rt0,rt3,rt0,rt2,rt2,(198568577,1296985),rt2,(77618733,3538530),(50503873,5507552),rt5,(229336258,1111704),(150813147,1754276),(156863730,1685160)] [rt95,rt95,rt95,rt95,rt95,rt95,rt707,rt707,rt958,rt958,rt707,rt199,rt199,rt199,rt959,rt199,rt199,rt199,rt959,rt199,rt199,(115910888,2320715),(151581806,1745496),(150813147,1754276),(156863730,1685160)],
quote90 11901 90070685530 5507622528 169745599 1538010 0 0 [rt1,rt0,rt0,rt3,rt0,rt0,rt0,(131169614,2036093),(319452215,749438),(166861638,1570954),(102801841,2635786),rt1,rt0,rt5,rt0,rt1,(215548910,1189585),rt1,rt5,(87400612,3123596),(55584224,4991042),rt5,(233036139,1090804),(151639107,1744841),(157428797,1678705)] [rt6,rt6,rt6,rt6,rt6,rt6,rt708,rt708,rt960,rt960,rt708,rt200,rt200,rt200,rt961,rt200,rt200,rt200,rt961,rt200,rt200,(118221800,2276332),(154027276,1717561),(151639107,1744841),(157428797,1678705)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt0,rt0,rt1,rt1,rt0,rt84,rt3,rt52,rt1,rt217,rt218,rt0,rt0,rt5,rt1,rt2,rt0,(189190979,1374677),rt0,rt410,rt963,rt5,rt1,rt978,rt979] [rt7,rt7,rt7,rt7,rt7,rt7,rt39,rt39,rt88,rt88,rt39,rt75,rt75,rt75,rt411,rt75,rt75,rt75,rt411,rt75,rt75,(115172688,2334896),rt980,rt978,rt979],
quote90 11901 102738183218 4586931508 219250561 1168676 0 0 [rt2,rt1,rt1,rt1,rt0,rt6,rt2,rt2,rt0,rt13,(142172025,1870360),rt3,rt2,rt2,rt2,rt0,rt3,rt1,rt6,(101126327,2684371),(65799479,4194559),rt5,rt1,(153299896,1725870),(158565000,1665727)] [rt740,rt740,rt740,rt740,rt740,rt740,(97444984,2791118),(97444984,2791118),rt1,rt2,(97444984,2791118),rt438,rt438,rt438,rt6,rt438,rt438,rt438,rt8,rt438,rt438,(121787786,2207845),(157458705,1678364),(153299896,1725870),(158565000,1665727)],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt2,rt280,rt0,rt274,rt1,rt210,rt108,rt52,rt913,rt479,rt480,rt5,rt2,rt5,rt2,rt5,rt962,(189429260,1372703),rt0,rt410,(48179382,5779640),(273865017,909667),(228220336,1118008),(150435233,1758593),(156605186,1688114)] [rt7,rt7,rt7,rt7,rt7,rt7,rt121,rt121,rt219,rt219,rt121,rt201,rt201,rt201,rt964,rt201,rt201,rt201,rt964,rt201,rt201,rt6,rt980,(150435233,1758593),(156605186,1688114)],
quote90 11901 95549828326 4510509592 198573986 1296941 0 0 [rt0,rt1,rt2,rt0,rt1,rt0,rt6,(150309470,1760030),rt2,rt3,(126687819,2113736),rt0,rt1,rt8,rt2,rt6,rt1,rt1,rt0,(94951679,2863416),(61781841,4475533),rt2,(235892242,1074671),(152646711,1733331),(158118134,1670831)] [rt3,rt3,rt3,rt3,rt3,rt3,(86832078,3144127),(86832078,3144127),rt2,(181917956,1434933),(86832078,3144127),rt439,rt439,rt439,rt2,rt439,rt439,rt439,(163201604,1612762),rt439,rt439,(120244124,2237492),(155915043,1695997),(152646711,1733331),(158118134,1670831)],
quote90 7525 116308955800 141387766 250671290 991188 0 0 [rt5,rt3,rt5,rt3,rt1,rt1,rt1,(198700532,1295892),rt5,rt0,(174563120,1495867),rt0,rt5,rt0,rt0,rt5,rt0,rt2,rt3,(114042947,2361840),(74203892,3704553),rt1,rt1,(154666279,1710262),(159499790,1655048)] [rt115,rt115,rt115,rt115,rt2,rt115,rt711,rt711,(250664715,991225),rt1,rt711,rt202,rt202,rt202,rt2,rt202,rt202,rt202,rt0,rt202,rt202,(125016941,2145826),(160687860,1641477),(154666279,1710262),(159499790,1655048)],
quote90 11901 90851899161 5392950031 178235667 1465440 0 0 [rt8,rt1,rt3,rt0,rt0,rt3,rt3,(134914493,1979683),rt1,rt0,(111456924,2423518),rt0,rt8,rt1,rt6,rt1,rt6,rt2,rt8,(88878044,3072409),(57829930,4792867),(282312107,879977),(233594961,1087648),(152004212,1740671),(157678578,1675852)] [rt741,rt741,rt741,rt741,rt741,rt741,(76392793,3596700),(76392793,3596700),(160047083,1648797),(160047083,1648797),(76392793,3596700),rt440,rt440,rt440,(152762318,1732011),rt440,rt440,rt440,(152762318,1732011),rt440,rt440,(118725715,2266654),(154396634,1713342),(152004212,1740671),(157678578,1675852)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt2,rt2,rt0,rt275,rt1,rt84,rt108,rt52,rt1,rt217,rt218,rt5,rt0,rt5,(239070080,1056720),rt5,rt962,rt0,rt3,rt410,rt963,rt5,(228220336,1118008),rt978,rt979] [rt7,rt7,rt7,rt7,rt7,rt7,rt39,rt39,rt88,rt88,rt39,rt75,rt75,rt75,rt411,rt75,rt75,rt75,rt411,rt75,rt75,(115172688,2334896),rt980,rt978,rt979],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt3,rt0,rt5,rt1,rt0,rt211,rt3,rt52,rt2,rt483,rt484,rt2,rt1,rt2,rt1,rt25,rt2,rt2,rt3,rt410,(48120298,5786656),rt5,(228220336,1118008),(150425628,1758703),(156598614,1688189)] [rt7,rt7,rt7,rt7,rt7,rt7,rt123,rt123,rt220,rt220,rt123,rt203,rt203,rt203,rt965,rt203,rt203,rt203,rt965,rt203,rt203,rt6,rt980,(150425628,1758703),(156598614,1688189)]]
private theorem success : checkAll pk1_30_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163306896285828,28743190619610148,26756617725410688,39427858294625360,22429272429415028,34574084623856948,35852909608091084,42089078648423360⟩,⟨10163306232700052,23167680376539684,22231168653881764,32227863489470616,19240120727215696,28911523658905628,29602122420155840,36265846043595032⟩,⟨10163305155347602,19460969329446720,16951477767262316,25039551198182784,15315010679261884,23260186503101120,21558575727599488,28294160808260072⟩,⟨10163304931137324,17298721622887812,16951477543052038,23158603664456120,15315010455051606,21412470971021252,21558575503389208,26727745449012448⟩,⟨10163304150186848,16789048221098014,16197235360777706,22056771341879140,14947030708107252,20677802362146160,20531444564634464,25496008128863640⟩,⟨6672941422560837,16789048063125454,15442993801481288,21398305793808940,12816602164188964,20179243980962300,19270521024196680,24445600653097236⟩,⟨5490467400274133,15041162105540862,12937259059918688,20081369523171184,11094277194764082,19298133398640180,16370237620917272,22486573386343432⟩,⟨2208627952879374,12748102197276560,12017258114129998,18366114223129416,9845622032836350,17328440310057078,16370234949581812,21018079843588632⟩,⟨13935456908,9550578971241026,10055530774785102,17242510510864074,6356699521085801,15522026182899266,14101891773685476,19695989068456112⟩,⟨12563479336,8378729128615096,10055529402807530,16360671134459632,6356698149108229,14397444852416976,14101890401707904,19009595390371716⟩,⟨12280103132,8378728845238892,10055529119431326,16360670851083428,6356697865732025,14397444569040772,14101890118331700,19009595106995512⟩,⟨9695833366,7177581578554560,5703907413236465,15456784312276124,5920633879168234,13244747527303668,11624531596571332,18306040408966248⟩,⟨8986588008,7177580869309202,5214535670729587,12392107553450780,5638698685002168,12955834153832162,10853225369143746,18170360837973740⟩]
private theorem credit : claim92 pk1_30_2_2_0 mn introIndices startCap (flat92 44111961583637232) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_2_2_0 lg 44111961583637232 ≤ 84099304916215623 := by decide +kernel
theorem cert : Cert pk1_30_2_2_0 vx1 84099304916215623 := approve _ lg mn tickets _ success 44111961583637232 qs92 credit amount
theorem total : totalFee pk1_30_2_2_0 84099304916215623 ≤ 87535769995146071 := by decide +kernel
end pk1_30_2_2_0_v
namespace pk1_30_30_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx34,
vx0,
![0,0,287059388,0],
vx0,
![0,157434967228,8694299129,1575783884],
![705164311279,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,197828056990,143617160883,0],
![10733745441757,380141221393,0,1048470013],
![35464604203566,112262538571,41693673839,0],
![0,560864155081,0,0],
![26577749408261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx25
  | some i => match i.val with
    | 1 => ![720380386662,55813545078,13372967289,223247375]
    | 3 => ![1385615162098,71120624035,21663180423,148911521]
    | 4 => ![1046758386098,69754696789,17440318509,152661752]
    | 5 => ![1264476174328,93416190272,15554623719,470108220]
    | 7 => vx25
    | 9 => ![1397745779548,93416190272,22761836918,470108220]
    | 10 => ![1264476174328,93416190272,15554623719,470108220]
    | 12 => ![2139392140137,115311156057,26317167109,269777240]
    | 13 => vx25
    | 15 => ![1893749477818,107631554059,23406573799,340042660]
    | 16 => ![2578379185061,130420053114,31938492378,219732046]
    | 17 => ![2040282153478,102564524492,24810932435,386403500]
    | 18 => vx25
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt3,rt0,rt0,rt305,rt2,rt208,rt1,rt687,rt688,rt1,(151153828,1750385),rt5,rt0,rt2,(160674098,1641634),(137376956,1942590),rt3,(65150004,4238343),(34940414,8021327),(272633365,913996),rt753,rt137,rt97] [rt14,rt14,rt14,rt14,rt14,rt14,rt319,rt319,rt14,rt14,rt319,rt441,rt441,rt441,(112086814,2408495),rt441,rt441,rt441,(112086814,2408495),rt441,rt441,(114615961,2348174),rt335,rt137,rt97],
quote90 11901 71119819265 6381185936 202924386 1260898 177158180 1474367 [rt0,rt0,rt1,rt1,rt0,rt3,rt3,rt762,rt3,rt6,(131844477,2025928),rt3,rt0,rt3,rt13,rt2,rt0,(185270018,1407162),rt3,(87862918,3107579),(47121521,5913746),rt0,rt2,rt423,rt424] [rt63,rt63,rt63,rt63,rt63,rt63,(109741320,2464435),(109741320,2464435),rt63,rt63,rt30,rt442,rt442,rt442,(151163096,1750279),rt442,rt442,rt442,rt6,rt442,rt442,(119983721,2242493),rt966,rt423,rt424],
quote90 11901 69753914440 6433738060 229477817 1110904 172676360 1511498 [rt0,rt2,rt0,rt1,rt0,rt1,rt2,rt763,rt1,rt2,(107930810,2507617),rt0,(177007596,1475615),rt1,rt0,rt2,rt2,rt2,rt1,(76293433,3601415),(40916719,6830029),rt5,rt1,rt287,rt288] [rt64,rt64,rt64,rt64,rt64,rt64,(89836676,3039197),(89836676,3039197),rt64,rt64,(89836676,3039197),rt443,rt443,rt443,(131258452,2034755),rt443,rt443,rt443,(131258452,2034755),rt443,rt443,(117441214,2291324),rt758,rt287,rt288],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt3,rt0,rt3,rt1,rt2,rt3,rt6,rt21,rt6,rt3,rt56,rt8,rt742,rt13,rt0,rt0,(165783629,1583268),rt805,rt0,rt743,rt744,rt0,rt2,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt4,rt4,rt33,rt43,rt43,rt43,rt273,rt43,rt43,rt43,rt273,rt43,rt745,rt6,rt155,rt58,rt59],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt0,rt1,rt0,rt1,rt0,rt0,rt0,rt21,rt2,rt82,rt56,rt0,rt742,rt1,rt2,rt1,(165783629,1583268),rt805,rt0,rt743,rt744,rt1,rt226,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt4,rt4,rt33,rt43,rt43,rt43,rt273,rt43,rt43,rt43,rt273,rt43,rt745,rt6,rt155,rt58,rt59],
quote90 11901 93415347954 5373838729 187616868 1387719 0 0 [rt3,rt0,rt0,rt0,rt3,rt0,rt0,(158068254,1671401),rt1,rt2,(98641190,2756432),rt2,(166580321,1574167),rt0,rt2,rt0,rt1,rt2,rt5,rt30,(38506371,7266688),rt1,rt1,(143792264,1845954),(152503072,1734972)] [rt4,rt4,rt4,rt4,rt4,rt4,(82104420,3336999),(82104420,3336999),(104841408,2581300),(104841408,2581300),(82104420,3336999),rt444,rt444,rt444,(123526196,2174457),rt444,rt444,rt444,(123526196,2174457),rt444,rt444,rt6,(148667067,1778791),(143792264,1845954),(152503072,1734972)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt1,rt0,rt1,rt0,rt0,rt2,rt21,rt5,rt82,rt56,rt0,rt742,rt1,(215227878,1191399),rt1,rt2,rt805,rt0,rt743,rt744,rt5,rt1,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt4,rt4,rt33,rt43,rt43,rt43,rt273,rt43,rt43,rt43,rt273,rt43,rt745,rt6,rt155,rt58,rt59],
quote90 11901 115310295329 4035588509 202924386 1260898 0 0 [rt2,rt1,rt0,rt1,rt2,rt13,rt5,rt0,rt0,rt8,(150980382,1752366),rt13,rt6,rt6,rt2,rt0,rt1,rt1,rt8,(96708233,2812482),(52086653,5336486),rt0,rt0,(146000136,1812696),(154013554,1717718)] [rt445,rt445,rt445,rt445,rt445,rt445,(125669174,2133300),(125669174,2133300),rt445,rt445,(125669174,2133300),rt531,rt531,rt531,rt3,rt531,rt531,rt531,rt8,rt531,(78427249,3500166),(122317682,2197668),(151102225,1750974),(146000136,1812696),(154013554,1717718)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt5,rt0,rt1,rt117,rt0,rt76,rt21,rt5,rt82,rt56,rt1,rt742,rt5,rt0,rt2,rt2,rt3,rt2,rt743,rt744,rt1,rt226,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt4,rt4,rt33,rt43,rt43,rt43,rt273,rt43,rt43,rt43,rt273,rt43,rt745,rt6,rt155,rt58,rt59],
quote90 11901 107630707558 3933486468 202924386 1260898 0 0 [rt0,rt0,rt0,rt0,rt0,rt1,rt30,(162545590,1620256),rt8,rt6,(133644977,1998806),rt2,rt0,rt6,rt2,rt8,rt0,rt3,rt2,(88734004,3077399),(47588691,5853050),rt1,(225594490,1132840),(145268861,1823711),rt97] [rt446,rt446,rt446,rt446,rt446,rt446,(111239974,2428692),(111239974,2428692),rt446,rt446,(111239974,2428692),rt447,rt447,rt447,(152661750,1733160),rt447,rt447,rt447,rt3,rt447,rt447,(119811814,2245795),(149108668,1773747),(145268861,1823711),rt97],
quote90 0 130419261221 0 250671290 991188 0 0 [rt1,rt3,rt5,rt0,rt5,rt0,rt1,rt1,rt5,rt0,rt2,rt1,rt1,rt25,rt2,rt0,rt0,rt3,rt0,(112109123,2407963),(60124944,4606372),(300548803,815879),(234435856,1082898),rt967,rt968] [rt70,rt70,rt70,rt70,rt70,rt70,(151455542,1746938),(151455542,1746938),rt70,rt70,rt2,rt448,rt448,rt448,(192877318,1344137),rt448,rt448,rt448,(192877318,1344137),rt448,rt448,(126395137,2119357),(154952447,1706993),rt967,rt968],
quote90 11901 102563709581 4914256146 227623164 1121381 0 0 [rt13,rt8,rt2,rt1,rt0,rt1,rt0,rt8,rt0,rt1,(143986026,1843035),rt2,rt13,rt6,rt2,rt0,rt6,rt3,rt6,(92581563,2944098),(50271850,5532629),rt0,rt1,(145705087,1817140),rt97] [rt746,rt746,rt746,rt746,rt746,rt746,(119283246,2255946),(119283246,2255946),(153036453,1728879),(153036453,1728879),(119847391,2245112),rt80,rt80,rt80,(161269167,1634837),rt80,rt80,rt80,(161269167,1634837),rt80,(75694687,3629825),(118158441,2277549),(150070557,1762759),(145705087,1817140),rt97],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt1,rt0,rt5,rt0,rt87,rt76,rt21,rt1,rt82,rt56,rt5,rt742,rt5,(215227878,1191399),rt0,rt3,rt805,rt0,rt743,rt744,rt1,rt226,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt4,rt4,rt33,rt43,rt43,rt43,rt273,rt43,rt43,rt43,rt273,rt43,rt745,rt6,rt155,rt58,rt59],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt2,rt1,rt0,rt117,rt87,rt1,rt21,rt5,rt82,rt56,rt1,rt742,rt5,rt2,rt0,rt3,rt805,rt3,rt743,rt744,rt5,rt226,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt33,rt33,rt4,rt4,rt33,rt43,rt43,rt43,rt273,rt43,rt43,rt43,rt273,rt43,rt745,rt6,rt155,rt58,rt59]]
private theorem success : checkAll pk1_30_30_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164931056252202,35744814779576516,33758241885377052,46429482454591728,29430896589381400,41575708783823320,42854533768057448,49090702808389728⟩,⟨17164926766978658,30169300910818288,29232789188160372,39229484023749216,26241741261494264,35913144193184228,36603742954434440,43267466577873632⟩,⟨17164926435299306,26462590609398424,23953099047214020,32041172478134488,22316631959213568,30261807783052820,28560197007551172,35295782088211772⟩,⟨16891743216687152,24300342542024720,23953098462188948,30160224583593028,22316631374188496,28414091890158152,28560196422526100,33729366368149352⟩,⟨15925365695120214,23771150620917000,23168497179898796,29056218670814768,21887141324481948,27678024018274488,27530891893570072,32497468708500300⟩,⟨13106729585938436,23296930239755008,21337725895200972,28395579147478880,18363268577523128,27116340083044944,26240504577369680,31446384290040760⟩,⟨9364610653068766,19804297653940952,18986003252963576,26938812905681100,14892891440952416,25744979872582996,22812479119536416,29439711982925304⟩,⟨6594528048722912,17297792644046088,17888878498945656,25029390336019172,14892884708656236,23139460066958260,22812472387240236,27848551439605680⟩,⟨15260784332,10888434420546444,15630007316590332,23483069705313780,8896340799311697,19784759959073808,20151910212554524,26248335463640104⟩,⟨12484790976,9552429293662032,15630004540596976,22519500992053744,8896338023318341,18448754832189400,20151907436561168,25500305049476732⟩,⟨12351483204,9552429160354260,15630004407289204,22519500858745972,8896337890010569,18448754698881628,20151907303253396,25500304916168960⟩,⟨9743706808,8183024142914531,7925405218891805,21531843165271232,8736278204649292,17079349681441896,16661673679834288,24733573979268308⟩,⟨9638839288,8183024038047011,7925405114024285,16108419513232012,8320265315927368,16655715027120694,16245660791112366,24581110502305688⟩]
private theorem credit : claim92 pk1_30_30_0_0 mn introIndices startCap (flat92 51113536606643320) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_30_0_0 lg 51113536606643320 ≤ 89335474498768792 := by decide +kernel
theorem cert : Cert pk1_30_30_0_0 vx1 89335474498768792 := approve _ lg mn tickets _ success 51113536606643320 qs92 credit amount
theorem total : totalFee pk1_30_30_0_0 89335474498768792 ≤ 92771939577699240 := by decide +kernel
end pk1_30_30_0_0_v
namespace pk1_30_30_10_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![144364331335,45684389393,0,486881543],
vx0,
![0,0,5704235289,0],
vx0,
![0,0,5937871233,1223008859],
![547674551378,97584386925,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![130423756545,323780401742,178005695648,499886270],
![13677486182872,397855510761,0,70020527],
![31412251510743,0,0,0],
![0,419373200064,0,0],
vx21] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984978307,81563293294,14241182568,515608664]
  | some i => match i.val with
    | 1 => ![720380428201,55813834746,13372967288,223247400]
    | 3 => ![1306015224098,70093494324,23206059988,151731643]
    | 4 => ![1008402037768,69915940320,18045609688,168191362]
    | 5 => ![1070774225987,87761579966,17956416828,501611644]
    | 7 => ![957996309937,84148071030,15921308228,508996324]
    | 9 => ![1232237976937,93878027664,20667468928,491041244]
    | 10 => ![856901864937,81563293294,14241182568,515626184]
    | 12 => ![1625057314818,95550659732,25067901794,465321884]
    | 13 => ![860211695937,81563293294,14241182568,515608546]
    | 15 => ![1506333396327,95550616768,21729340403,473094924]
    | 16 => ![2036530346937,132361602900,34171932374,438381964]
    | 17 => ![1336172365937,90071472128,19849521448,484236184]
    | 18 => ![856901864937,81563293294,14241182568,515626184]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt5,rt0,rt0,rt206,rt474,rt311,(206613950,1240057),(107922063,2507825),(66489739,4151582),rt1,(118016014,2280285),rt5,rt1,rt0,(169020730,1546290),(107259478,2523628),rt1,(68534391,4024278),rt253,rt5,rt304,rt98,rt62] [rt19,rt19,rt19,rt19,rt19,rt19,rt152,rt152,(95476247,2848206),(95476247,2848206),rt152,rt152,rt152,rt152,rt944,rt152,rt152,rt152,rt944,rt152,rt255,rt843,rt453,rt98,rt62],
quote90 11901 70092703896 6420703400 250083199 994510 173787999 1502289 [rt0,rt1,rt2,rt2,rt0,rt2,rt0,(161153134,1636162),rt0,rt8,(107818931,2510285),rt6,(164406592,1598998),rt13,rt13,rt0,rt2,(149421801,1770170),rt3,(95474372,2848260),rt290,rt2,rt0,rt186,rt187] [rt107,rt107,rt107,rt107,rt107,rt107,(89743554,3042423),(89743554,3042423),(154823091,1708470),(154823091,1708470),(89743554,3042423),rt223,rt223,rt223,rt30,rt223,rt223,rt223,(121914286,2205415),rt223,rt291,(144004231,1842761),rt974,rt186,rt187],
quote90 11901 69915156494 6427534398 237442172 1065916 173205429 1507115 [rt0,rt2,rt0,rt3,rt2,rt768,rt0,rt769,rt2,(140914232,1889307),(86815895,3144787),rt1,(140831416,1890554),rt0,rt0,rt0,rt3,(127995377,2088623),rt1,(81336152,3368341),rt770,rt1,(215226246,1191408),rt385,rt386] [rt71,rt71,rt71,rt71,rt71,rt71,(72261586,3810612),(72261586,3810612),(124663685,2152611),(124663685,2152611),(72261586,3810612),rt532,rt532,rt532,(104432318,2591057),rt532,rt532,rt532,(104432318,2591057),rt532,rt771,(141305968,1883406),(142255685,1869100),rt385,rt386],
quote90 11901 87760792737 5625542445 143728077 1846921 0 0 [rt0,rt2,rt2,rt2,rt2,rt6,rt8,rt772,rt3,rt3,(85754305,3188096),rt6,(139639817,1908504),rt2,rt0,rt1,rt2,(126912387,2109423),rt3,(81091787,3378311),rt773,rt0,rt1,rt387,rt388] [rt72,rt72,rt72,rt72,rt72,rt72,(71377966,3858862),(71377966,3858862),(123139289,2181888),(123139289,2181888),(71377966,3858862),rt533,rt533,rt533,(103548699,2614129),rt533,rt533,rt533,(103548699,2614129),rt533,rt774,(141169585,1885460),(142194594,1870020),rt387,rt388],
quote90 11901 84147287561 5665589375 128590086 2077201 0 0 [rt0,rt2,rt0,rt5,rt0,rt906,(224243724,1140470),rt907,rt0,(126272677,2121709),(77795375,3530148),rt0,(130706196,2043074),rt0,rt0,rt1,rt0,(118793018,2265362),rt3,(75516148,3638296),rt908,rt5,rt1,rt345,rt346] [rt68,rt68,rt68,rt68,rt68,rt68,(64753317,4266279),(64753317,4266279),(111710628,2417467),(111710628,2417467),(64753317,4266279),rt534,rt534,rt534,(96924049,2806224),rt534,rt534,rt534,(96924049,2806224),rt534,rt911,(140147100,1900862),(140800684,1891017),rt345,rt346],
quote90 11901 93877236894 5355363544 165401039 1587638 0 0 [rt0,rt0,rt3,rt1,rt3,(192597333,1346456),rt0,rt775,rt3,(157686377,1675763),(97149052,2799699),rt0,(152430023,1735807),rt0,rt1,rt0,(218307905,1174000),rt3,rt1,(88519328,3084837),rt776,rt5,(217943199,1176061),rt281,rt282] [rt46,rt46,rt46,rt46,rt46,rt46,(80862433,3387668),(80862433,3387668),(139501628,1910585),(139501628,1910585),(80862433,3387668),rt535,rt535,rt535,(113033166,2385924),rt535,rt535,rt535,(113033166,2385924),rt535,rt777,rt844,rt845,rt281,rt282],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt0,rt2,rt2,rt1,rt0,rt84,rt2,rt52,(219575897,1166838),(114692564,2346347),(70660980,3898012),rt2,(122698086,2190362),rt1,(227046357,1124639),rt1,rt6,(111514804,2422137),rt0,rt981,rt292,rt1,rt1,rt129,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt747,rt747,rt982,rt982,rt747,rt89,rt89,rt89,rt983,rt89,rt89,rt89,rt983,rt89,rt293,rt348,rt176,rt129,rt130],
quote90 11901 95549828326 4902172821 202924386 1260898 0 0 [rt2,rt1,rt1,rt0,rt0,rt6,rt0,(174082593,1499848),rt3,rt3,(124870968,2148630),rt13,rt2,rt2,rt6,rt3,rt1,(166817579,1571457),rt13,(100575309,2700348),(44816522,6224948),rt0,rt0,(141517839,1880214),(151210451,1749738)] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt2,rt3,rt8,rt536,rt536,rt536,rt13,rt536,rt536,rt536,rt3,rt536,(90918273,3001724),(146194908,1809762),(147065474,1797086),(141517839,1880214),(151210451,1749738)],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt1,rt1,rt0,rt274,rt1,rt210,rt108,rt52,rt1,(115071685,2337305),(70894552,3885258),rt5,(122960263,2185327),rt25,rt0,rt2,(174887052,1493183),(111753085,2416454),rt0,rt981,rt779,rt5,rt1,rt283,rt284] [rt7,rt7,rt7,rt7,rt7,rt7,(59009387,4694593),(59009387,4694593),(101801359,2664797),(101801359,2664797),(59009387,4694593),rt89,rt89,rt89,(91180119,2992652),rt89,rt89,rt89,(91180119,2992652),rt89,rt780,rt848,rt176,rt283,rt284],
quote90 11901 95549828326 4510509592 199351676 1290498 0 0 [rt1,rt2,rt0,rt1,rt3,rt0,rt8,(150898138,1753305),rt6,rt6,(116492428,2309546),rt0,rt0,rt6,rt2,rt2,rt2,rt3,rt0,(91428566,2984045),(42642569,6548471),rt1,rt1,(141164399,1885538),(150968651,1752500)] [rt3,rt3,rt3,rt3,rt3,rt3,(96962976,2805095),(96962976,2805095),(167277839,1566199),rt2,(96962976,2805095),rt537,rt537,rt537,rt3,rt537,rt537,rt537,rt3,rt537,(86508024,3157347),(144778788,1831094),(144778788,1831094),(141164399,1885538),(150968651,1752500)],
quote90 0 132360818231 0 273359750 911443 0 0 [rt1,rt0,rt5,rt0,rt5,rt0,rt1,(237305028,1066690),rt5,rt0,(153909278,1718909),rt5,rt2,rt5,rt1,rt0,rt2,rt2,rt1,(125517859,2136206),rt781,rt5,(231937462,1097010),rt390,rt391] [rt1,rt984,rt984,rt984,rt984,rt1,(128107052,2086479),(128107052,2086479),rt1,rt1,(128107052,2086479),rt538,rt538,rt538,rt3,rt538,rt538,rt538,(160277785,1646161),rt538,rt783,(149925464,1764416),(153301111,1725856),rt390,rt391],
quote90 11901 90070685530 5424880379 179351966 1456192 0 0 [rt3,rt0,rt2,rt0,rt1,rt8,rt3,(137843836,1935557),rt1,rt3,rt8,rt0,rt6,rt0,rt3,rt1,rt13,rt6,rt3,(86278375,3166716),(39526748,7075336),rt0,(217095585,1180849),(140657831,1893169),(150622091,1756459)] [rt6,rt6,rt6,rt6,rt6,rt6,rt30,rt30,(150034098,1763175),(150034098,1763175),rt30,rt539,rt539,rt539,(119138335,2258730),rt539,rt539,rt539,(119138335,2258730),rt539,(80187027,3416665),(143491241,1850488),(143491241,1850488),(140657831,1893169),(150622091,1756459)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt0,rt0,rt1,rt275,rt0,rt84,rt108,rt52,rt1,(114692564,2346347),(70660980,3898012),rt1,(122698086,2190362),rt1,(227046357,1124639),rt2,rt0,(111514804,2422137),rt5,rt981,rt292,rt25,rt225,rt129,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt747,rt747,rt982,rt982,rt747,rt89,rt89,rt89,rt983,rt89,rt89,rt89,rt983,rt89,rt293,rt348,rt176,rt129,rt130],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt1,rt2,rt5,rt1,rt2,rt3,rt3,rt52,(219594115,1166735),(114702080,2346120),(70666842,3897692),rt5,(122704666,2190235),rt5,rt0,rt1,rt0,(111520785,2421995),rt3,rt981,rt785,rt1,rt225,rt207,rt285] [rt7,rt7,rt7,rt7,rt7,rt7,(58819852,4709582),(58819852,4709582),(101474378,2674278),(101474378,2674278),(58819852,4709582),rt89,rt89,rt89,(90990584,2999219),rt89,rt89,rt89,(90990584,2999219),rt89,rt786,rt207,rt176,rt207,rt285]]
private theorem success : checkAll pk1_30_30_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163301780320776,28743185503645096,26756612609445632,39427853178660312,22429267313449980,34574079507891900,35852904492126036,42089073532458312⟩,⟨10163298474513792,23167672618353424,22231160895695508,32227855731284356,19240112969029400,28911515900719372,29602114661969580,36265838285408768⟩,⟨10163298151437830,19460962325536952,16951470763352546,25039544194273016,15315003675352094,23260179499191344,21558568723689704,28294153804350304⟩,⟨10163297835123046,17298714526873536,16951470447037762,23158596568441848,15315003359037310,21412463875006968,21558568407374920,26727738352998168⟩,⟨10163297209588344,16789041280499514,16197228420179202,22056764401280636,14947023767508734,20677795421547652,20531437624035952,25496001188265148⟩,⟨6672933959668792,16789040600233410,15442986338589242,21398298330916892,12816594701296912,20179236518070248,19270513561304632,24445593190205200⟩,⟨5490478454333959,15114233842745992,12937251125611756,20081361588864256,11039193142300142,19298125464333244,16370229686610340,22486565452036492⟩,⟨2894066738318597,12803631791108272,11803890990331472,18366105521588848,9885610046070078,17315208204856434,16370226248041244,21018071142048060⟩,⟨6231681940,9550571267466058,10021925830599728,17253610466163566,6197012342504808,15574810468754044,14101884069910514,19695981364681144⟩,⟨5625985588,8378722191121348,10021925224903376,16366286592299872,6197011736808456,14424159786217296,14101883464214162,19009588452877968⟩,⟨5370328842,8378721935464602,10021924969246630,16366286336643126,6197011481151710,14424159530560550,14101883208557416,19009588197221224⟩,⟨3031485218,7177574914206412,5703900748888317,15456777647927976,5920627214820086,13244740862955520,11624524932223184,18306033744618096⟩,⟨2322239860,7177574204961054,5214529006381439,12392100889102632,5638692020654020,12955827489484014,10853218704795598,18170354173625592⟩]
private theorem credit : claim92 pk1_30_30_10_0 mn introIndices startCap (flat92 44111963945911712) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_30_10_0 lg 44111963945911712 ≤ 78561535406630947 := by decide +kernel
theorem cert : Cert pk1_30_30_10_0 vx1 78561535406630947 := approve _ lg mn tickets _ success 44111963945911712 qs92 credit amount
theorem total : totalFee pk1_30_30_10_0 78561535406630947 ≤ 81998000485561395 := by decide +kernel
end pk1_30_30_10_0_v
namespace pk1_30_30_12_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx33,
vx0,
![0,0,672122684,0],
![0,1247677142,0,0],
![0,13062812730,6171722312,1823135472],
![85956041594,117777699769,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![331300261463,712439883288,181378510663,192906768],
![13675951589190,0,0,0],
![2579547317550,4435472429,0,0],
![28834238786875,414500467196,0,0],
![26707074473191,162271217829,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx19
  | some i => match i.val with
    | 1 => ![720380381581,55813834745,13372967289,223247552]
    | 3 => ![1306015224098,69797901022,23206059989,162867634]
    | 4 => ![1017399724050,70386943165,17903619586,181762954]
    | 5 => vx19
    | 7 => vx19
    | 9 => ![1397590386031,93820838338,22690950609,461393594]
    | 10 => vx19
    | 12 => ![1940299987137,108962423220,27178010840,425861574]
    | 13 => vx19
    | 15 => ![1804967621137,105093133428,23536453939,434720854]
    | 16 => ![2430280834623,136485785397,35405033379,393780994]
    | 17 => ![2049346668137,102709934026,24537372999,418722174]
    | 18 => ![1264476174328,93416142330,15554623824,470108334]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt2,rt1,rt0,rt305,rt0,rt208,rt2,rt687,rt688,rt1,(102103743,2656029),rt2,(189844333,1369264),rt0,(146231440,1809212),(92797527,2936616),rt2,(59293802,4672101),rt253,rt5,rt304,rt98,rt62] [rt14,rt14,rt14,rt14,rt14,rt14,rt689,rt689,rt14,rt14,(95446018,2849082),rt38,rt38,rt38,rt690,rt38,rt38,rt38,rt690,rt38,rt255,(138680750,1922950),rt453,rt98,rt62],
quote90 11901 69797115542 6432075931 202924386 1260898 172818111 1510324 [rt2,rt3,rt0,rt2,rt1,rt6,rt0,rt2,rt2,rt8,(126226977,2122587),rt6,rt2,rt6,rt13,rt0,(212671257,1205841),(134959849,1979000),rt13,(86233783,3168535),rt290,rt0,rt0,rt186,rt187] [rt40,rt40,rt40,rt40,rt40,rt40,rt937,rt937,rt40,rt40,(141910208,1874304),rt126,rt126,rt126,rt3,rt126,rt126,rt126,rt8,rt126,rt291,(143990318,1842971),rt974,rt186,rt187],
quote90 11901 70386159933 6409412907 235573885 1076469 174750890 1494311 [rt0,rt1,rt0,rt1,rt0,(222173097,1152167),rt3,(134229566,1990000),rt0,(171823702,1518562),(105858921,2557032),rt0,(125631888,2134016),rt1,rt1,rt2,rt0,(114181207,2358543),rt5,(71706550,3840919),(35107251,7981725),rt5,rt1,(139939313,1903992),(150130527,1762074)] [rt449,rt449,rt449,rt449,rt449,rt449,(92928140,2932091),(92928140,2932091),rt449,rt449,(119011498,2261166),rt540,rt540,rt540,(125831241,2130187),rt540,rt540,rt540,(125831241,2130187),rt540,(71221293,3867417),(141373631,1882387),(142158431,1870565),(139939313,1903992),(150130527,1762074)],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt0,rt0,rt0,rt1,rt0,rt3,rt8,rt21,rt6,rt6,rt56,rt8,rt263,rt6,rt398,rt0,rt318,rt264,rt0,rt265,rt53,rt1,rt112,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt13,rt4,rt151,rt24,rt24,rt24,rt13,rt24,rt24,rt24,rt113,rt24,rt55,rt15,rt141,rt15,rt28],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt2,rt1,rt0,rt5,rt2,rt87,rt1,rt21,rt1,rt82,rt56,rt0,rt263,rt0,rt3,rt0,rt318,rt264,rt0,rt265,rt53,rt1,rt112,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt4,rt4,rt151,rt24,rt24,rt24,rt113,rt24,rt24,rt24,rt113,rt24,rt55,rt15,rt141,rt15,rt28],
quote90 11901 93820012839 5357652460 187596019 1387891 0 0 [rt2,rt0,rt2,rt0,rt1,rt1,rt0,rt2,rt2,(160090531,1648300),(98630228,2756750),rt1,(117517932,2289851),rt1,rt3,rt0,(199559392,1288777),(106806794,2534425),rt1,(74288751,3699919),(33231645,8440432),rt0,(218562925,1172560),(139634378,1908586),(149921911,1764457)] [rt748,rt748,rt748,rt748,rt748,rt748,rt93,rt93,(104829758,2581578),(104829758,2581578),(110884666,2437166),rt541,rt541,rt541,(117704409,2286269),rt541,rt541,rt541,(117704409,2286269),rt541,(67416294,4093893),(140444959,1896376),(144461092,1835879),(139634378,1908586),(149921911,1764457)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt0,rt0,rt0,rt0,rt87,rt1,rt21,rt2,rt82,rt56,rt1,rt263,rt1,rt0,rt0,rt318,rt264,rt2,rt265,rt53,rt1,rt112,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt4,rt4,rt151,rt24,rt24,rt24,rt113,rt24,rt24,rt24,rt113,rt24,rt55,rt15,rt141,rt15,rt28],
quote90 11901 108961632382 4314005599 202924386 1260898 0 0 [rt3,rt1,rt0,rt2,rt3,rt6,rt0,rt0,rt0,rt6,(136930118,1949321),rt6,rt6,rt13,rt8,rt3,rt0,(145878749,1814524),rt3,(93210508,2922308),(43169194,6467491),rt0,rt2,(141250018,1884249),(151027226,1751831)] [rt450,rt450,rt450,rt450,rt450,rt450,(121196171,2219207),(121196171,2219207),rt450,rt450,rt2,rt542,rt542,rt542,rt8,rt542,rt542,rt542,rt2,rt542,(87576377,3117506),(145365352,1822258),(147534421,1791729),(141250018,1884249),(151027226,1751831)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt5,rt2,rt1,rt117,rt0,rt76,rt21,rt1,rt82,rt56,rt793,rt263,rt1,rt398,rt0,rt318,rt264,rt2,rt265,rt53,rt1,rt112,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt4,rt4,rt151,rt24,rt24,rt24,rt113,rt24,rt24,rt24,rt113,rt24,rt55,rt15,rt141,rt15,rt28],
quote90 11901 105092343653 4054727202 202924386 1260898 0 0 [rt0,rt2,rt0,rt1,rt3,rt1,rt3,rt3,rt2,rt2,(127379497,2100452),rt3,(149787984,1765987),rt6,rt3,rt3,rt0,(136135602,1961289),rt0,(83233639,3290931),(40691125,6867579),rt0,(219439094,1167611),(140847135,1890317),(150751600,1754979)] [rt543,rt543,rt543,rt543,rt543,rt543,(113155965,2382995),(113155965,2382995),rt3,rt543,rt13,rt544,rt544,rt544,rt3,rt544,rt544,rt544,rt3,rt544,(82549174,3318854),(144138382,1840740),(145040204,1827156),(140847135,1890317),(150751600,1754979)],
quote90 0 136484993862 0 250671290 991188 0 0 [rt1,rt2,rt1,rt0,rt1,rt0,rt0,(245868226,1018319),rt0,rt5,rt0,rt1,(199321678,1290746),rt2,rt5,rt1,rt0,rt0,rt3,(115750294,2323800),rt789,rt5,rt1,rt294,rt295] [rt74,rt74,rt74,rt74,rt74,rt74,rt940,rt940,rt2,rt2,(192818218,1344626),rt222,rt222,rt222,(199637961,1288126),rt222,rt222,rt222,rt0,rt222,rt790,(149807690,1765762),(153169368,1727361),rt294,rt295],
quote90 11901 102709085939 4908314215 225113443 1135558 0 0 [rt13,rt6,rt8,rt0,rt0,rt0,rt2,rt6,rt0,rt0,rt8,rt1,rt8,rt3,rt6,rt2,rt6,rt2,rt8,(85975883,3179056),(45165947,6175471),rt2,(220476316,1161752),rt975,rt976] [rt3,rt3,rt3,rt3,rt3,rt3,rt943,rt943,rt2,(153716354,1721113),rt3,rt545,rt545,rt545,(150871178,1753613),rt545,rt545,rt545,(150871178,1753613),rt545,(91627144,2977165),rt977,rt977,rt975,rt976],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt0,rt2,rt5,rt0,rt0,rt76,rt21,rt2,rt82,rt56,rt0,rt263,rt2,rt398,rt2,rt318,rt264,(221766958,1154461),rt265,rt53,rt5,rt1,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt4,rt4,rt151,rt24,rt24,rt24,rt113,rt24,rt24,rt24,rt113,rt24,rt55,rt15,rt141,rt15,rt28],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt2,rt3,rt0,rt1,rt3,rt2,rt21,rt0,rt82,rt56,rt793,rt263,rt0,rt398,rt3,rt2,rt264,rt1,rt265,rt53,rt5,rt112,rt15,rt28] [rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt4,rt4,rt151,rt24,rt24,rt24,rt113,rt24,rt24,rt24,rt113,rt24,rt55,rt15,rt141,rt15,rt28]]
private theorem success : checkAll pk1_30_30_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164913277042870,35744797000367196,33758224106167732,46429464675382408,29430878810172080,41575691004614000,42854515988848128,49090685029180408⟩,⟨17164907428519706,30169281572359344,29232769849701420,39229464685290272,26241721923035320,35913124854725284,36603723615975488,43267447239414688⟩,⟨17164907115089654,26462571289188780,23953079727004368,32041153157924844,22316612639003920,30261788462843168,28560177687341512,35295762768002120⟩,⟨16891723851589584,24300323176927152,23953079097091376,30160205218495464,22316612009090928,28414072525060588,28560177057428520,33729347003051780⟩,⟨15925349166309544,23771134092106336,23168480651088124,29056202142004100,21887124795671280,27678007489463828,27530875364759400,32497452179689612⟩,⟨10793284171267420,23300413432063420,22263088892536400,28395568312812484,18363257742856720,27115254163155540,26240493742703264,31446373455374368⟩,⟨9364603574182250,19800297401369084,18985996174077040,26939804120215952,14892884362065890,25744972793696464,22812472040649880,29439704904038792⟩,⟨7289720799405475,17294754461687772,17715075632923320,25030145203257100,14892880965974890,23139456324276908,22812468644558880,27848547696924348⟩,⟨12082294804,10888431242056916,15630004138100782,23483066526824264,8896337620822147,19784756780584288,20151907034064972,26248332285150576⟩,⟨11334178192,9552428143049248,15630003389984170,22519499841440964,8896336872705535,18448753681576616,20151906285948360,25500303898863952⟩,⟨11212551252,9552428021422308,15630003268357224,22519499719814024,8896336751078595,18448753559949676,20151906164321436,25500303777237012⟩,⟨5684251868,8183020083459591,7925401159436865,21531839105816292,8736274145194352,17079345621986956,16661669620379348,24733569919813368⟩,⟨5580739824,8183019979947547,7925401055924821,16108415455132548,8320261257827904,16655710969021230,16245656733012902,24581106444206224⟩]
private theorem credit : claim92 pk1_30_30_12_0 mn introIndices startCap (flat92 51113575582911560) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_30_12_0 lg 51113575582911560 ≤ 86361597540163955 := by decide +kernel
theorem cert : Cert pk1_30_30_12_0 vx1 86361597540163955 := approve _ lg mn tickets _ success 51113575582911560 qs92 credit amount
theorem total : totalFee pk1_30_30_12_0 86361597540163955 ≤ 89798062619094403 := by decide +kernel
end pk1_30_30_12_0_v
namespace pk1_30_30_14_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,21289353248,0,353035080],
vx0,
![0,131612712725,158406414,0],
vx0,
![0,0,0,1719693919],
![491162377794,0,8110885092,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![331300261463,314147112087,6086244471,137047673],
![13677486182872,391895837328,175292266193,70020527],
![31412251510743,5243736025,0,0],
![0,420089137472,0,0],
vx21] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984978308,81563293294,14241182568,515608664]
  | some i => match i.val with
    | 1 => ![720380428202,55813834746,13372967288,223247552]
    | 3 => ![1306015224099,70093494324,23206059988,151731643]
    | 4 => ![1008402037769,69915940320,18045609688,168191362]
    | 5 => ![1070774225988,87761579966,17956416828,501611644]
    | 7 => ![957996309938,84148071030,15921308228,508996324]
    | 9 => ![1232237976938,93878027664,20667468928,491041244]
    | 10 => ![856901864938,81563293294,14241182568,515626184]
    | 12 => ![1518705272001,103269330658,24953847951,472286084]
    | 13 => ![860211695938,81563293294,14241182568,515608546]
    | 15 => ![1357658525938,95550616768,22405039748,482828744]
    | 16 => ![2036530346938,130544534698,34171932379,438381964]
    | 17 => ![1261422969678,86786336226,21157500408,489130104]
    | 18 => ![856901864938,81563293294,14241182568,515626184]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt3,rt1,rt5,rt0,rt2,rt206,rt474,rt311,rt0,(91385484,2985537),(56301713,4927727),(232712413,1092633),(102103743,2656029),rt0,(189844333,1369264),rt2,(146231440,1809212),(92797527,2936616),rt0,(59293802,4672101),rt253,rt5,rt304,rt98,rt62] [rt19,rt19,rt19,rt19,rt19,rt19,(63296991,4368835),(63296991,4368835),rt19,rt19,(63296991,4368835),rt38,rt38,rt38,rt690,rt38,rt38,rt38,rt690,rt38,rt255,rt843,rt453,rt98,rt62],
quote90 11901 70092703896 6420703400 250083199 994510 173787999 1502289 [rt2,rt1,rt2,rt0,rt0,rt2,rt6,(161153134,1636162),rt0,rt2,(97630905,2785727),rt3,(148494321,1780764),rt3,rt6,rt2,rt1,(134959849,1979000),rt3,(86233783,3168535),rt290,rt1,rt2,rt186,rt187] [rt107,rt107,rt107,rt107,rt107,rt107,(109761181,2463962),(109761181,2463962),(140193548,1900163),(140193548,1900163),(109761181,2463962),rt126,rt126,rt126,rt3,rt126,rt126,rt126,rt2,rt126,rt291,(144004231,1842761),rt974,rt186,rt187],
quote90 11901 69915156494 6427534398 202924386 1260898 173205429 1507115 [rt0,rt0,rt1,rt1,rt1,rt768,rt2,rt769,rt1,(124377653,2158104),(76627869,3585546),rt0,(124919145,2147705),rt1,rt2,rt3,rt2,(113533426,2373993),rt1,(72095563,3819678),rt770,rt5,(215226246,1191408),rt385,rt386] [rt71,rt71,rt71,rt71,rt71,rt71,(86148596,3172010),(86148596,3172010),rt71,rt71,(86148596,3172010),rt546,rt546,rt546,(125117366,2143898),rt546,rt546,rt546,(125117366,2143898),rt546,rt771,(141305968,1883406),(142255685,1869100),rt385,rt386],
quote90 11901 87760792737 5625542445 143728077 1846921 0 0 [rt0,rt1,rt1,rt0,rt0,rt8,rt6,rt772,rt13,rt6,(75566278,3635918),rt8,(123727546,2170590),rt0,rt3,rt1,rt2,(112450435,2399822),rt0,(71851198,3833021),rt773,rt2,(215133818,1191930),rt387,rt388] [rt72,rt72,rt72,rt72,rt72,rt72,(84955107,3220701),(84955107,3220701),rt72,rt72,(84955107,3220701),rt547,rt547,rt547,rt6,rt547,rt547,rt547,(123923877,2166820),rt547,rt774,(141169585,1885460),(142194594,1870020),rt387,rt388],
quote90 11901 84147287561 5665589375 128590086 2077201 0 0 [rt2,rt1,rt0,rt5,rt0,rt906,(224243724,1140470),rt907,rt2,(109736099,2464560),(67607349,4081998),rt2,(114793926,2343929),rt1,rt3,rt1,(163449962,1609925),(104331067,2593472),rt2,(66275559,4164917),rt908,rt5,(213024898,1203843),rt345,rt346] [rt68,rt68,rt68,rt68,rt68,rt68,(76007310,3614991),(76007310,3614991),rt68,rt68,(76007310,3614991),rt548,rt548,rt548,(114976080,2339585),rt548,rt548,rt548,(114976080,2339585),rt548,rt911,(140147100,1900862),(140800684,1891017),rt345,rt346],
quote90 11901 93877236894 5355363544 165401039 1587638 0 0 [rt3,rt0,rt1,rt2,rt1,rt2,rt0,rt775,rt1,(141149798,1885758),(86961025,3138866),rt2,(136517753,1955532),rt3,rt0,rt2,(195518615,1322254),(124074882,2163919),rt1,(79278739,3459763),rt776,rt5,rt1,rt281,rt282] [rt46,rt46,rt46,rt46,rt46,rt46,(97765609,2781821),(97765609,2781821),rt46,rt46,(97765609,2781821),rt549,rt549,rt549,(136734379,1952269),rt549,rt549,rt549,(136734379,1952269),rt549,rt777,rt844,rt845,rt281,rt282],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt2,rt0,rt0,rt1,rt1,rt84,rt108,rt52,rt2,(98155986,2770501),(60472953,4578851),rt2,(106785815,2534925),rt0,(197460260,1306168),rt2,rt985,(97052853,2802489),rt1,rt986,rt292,rt1,rt1,rt129,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt749,rt749,rt7,rt7,rt749,rt90,rt90,rt90,rt987,rt90,rt90,rt90,rt987,rt90,rt293,rt348,rt176,rt129,rt130],
quote90 11901 103268548125 4563672649 203853054 1255652 0 0 [rt0,rt1,rt3,rt1,rt2,rt6,rt1,rt2,rt0,rt6,(107177505,2525583),rt6,rt8,rt3,rt6,rt1,rt0,(144698893,1832297),rt13,(91022244,2998122),(42869110,6513636),rt1,rt1,(141201230,1884984),(150993848,1752212)] [rt2,rt2,rt2,rt2,rt2,rt2,(119970361,2242750),(119970361,2242750),rt3,(153123441,1727886),rt8,rt550,rt550,rt550,rt2,rt550,rt550,rt550,rt13,rt550,rt30,(145230684,1824286),(146987355,1797978),(141201230,1884984),(150993848,1752212)],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt2,rt280,rt1,rt274,rt1,rt210,rt108,rt52,(188642869,1379218),(98535106,2759508),(60706526,4560379),rt1,(107047992,2528672),rt0,(197460260,1306168),rt0,rt985,(97291134,2795579),rt0,rt986,rt779,rt5,rt1,rt283,rt284] [rt7,rt7,rt7,rt7,rt7,rt7,(68249085,4042042),(68249085,4042042),(87171816,3131523),(87171816,3131523),(68249085,4042042),rt90,rt90,rt90,(107217856,2524621),rt90,rt90,rt90,(107217856,2524621),rt90,rt780,rt848,rt176,rt283,rt284],
quote90 11901 95549828326 4510509592 182236033 1432298 0 0 [rt1,rt0,rt2,rt2,rt2,rt0,rt6,(155590494,1699704),rt3,rt8,(95812169,2838465),rt5,(146452853,1805877),rt3,rt3,rt6,rt0,(133104451,2006948),rt2,(84039207,3258066),(39920183,7004663),rt1,rt1,(140721796,1892205),(150665851,1755959)] [rt3,rt3,rt3,rt3,rt3,rt3,(107716474,2512729),(107716474,2512729),(137581926,1939502),(137581926,1939502),rt8,rt551,rt551,rt551,rt6,rt551,rt551,rt551,rt8,rt551,(80985181,3382660),(143770578,1846281),(145241596,1824122),(140721796,1892205),(150665851,1755959)],
quote90 0 130543750966 0 202924386 1260898 0 0 [rt5,rt2,rt0,rt1,rt1,rt0,rt5,rt0,rt1,rt0,(143721251,1847024),rt1,rt2,rt0,rt25,rt0,rt1,rt0,rt0,(116277270,2313679),rt781,rt25,rt0,rt390,rt391] [rt1,rt0,rt1,rt1,rt1,rt1,(161578081,1631308),(161578081,1631308),rt2,rt0,(161578081,1631308),rt552,rt552,rt552,(200546851,1280596),rt552,rt552,rt552,rt3,rt552,rt783,(149925464,1764416),(153301111,1725856),rt390,rt391],
quote90 11901 86785543546 5559153162 169318496 1542889 0 0 [rt8,rt0,rt2,rt0,rt1,rt3,rt1,(146927025,1798734),rt1,(144492875,1835400),(89020663,3067468),rt0,rt8,rt1,rt3,rt2,rt6,(126176038,2123565),rt3,(80621291,3397505),(38158013,7334030),rt1,(218451004,1173192),(140435304,1896521),rt62] [rt750,rt750,rt750,rt750,rt750,rt750,(100081148,2714678),(100081148,2714678),(127829631,2091807),(127829631,2091807),(100081148,2714678),rt553,rt553,rt553,(139049918,1917389),rt553,rt553,rt553,(139049918,1917389),rt553,(77410305,3548420),(142898072,1859423),(144387117,1836993),(140435304,1896521),rt62],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt1,rt2,rt1,rt275,rt1,rt84,rt108,rt52,rt3,(98155986,2770501),(60472953,4578851),rt3,(106785815,2534925),rt0,(197460260,1306168),rt2,rt985,(97052853,2802489),(222875919,1148197),rt986,rt292,rt5,rt225,rt129,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt749,rt749,rt7,rt7,rt749,rt90,rt90,rt90,rt987,rt90,rt90,rt90,rt987,rt90,rt293,rt348,rt176,rt129,rt130],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt0,rt3,rt1,(237260475,1066942),rt0,rt211,rt108,rt52,rt0,(98165502,2770225),(60478816,4578387),(242048065,1039898),(106792396,2534768),rt0,rt0,rt0,rt985,(97058834,2802315),rt2,rt986,rt785,rt1,rt1,rt207,rt285] [rt7,rt7,rt7,rt7,rt7,rt7,(67993084,4057981),(67993084,4057981),(86844835,3143606),(86844835,3143606),(67993084,4057981),rt90,rt90,rt90,(106961854,2530727),rt90,rt90,rt90,(106961854,2530727),rt90,rt786,rt207,rt176,rt207,rt285]]
private theorem success : checkAll pk1_30_30_14_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163295186119360,28743178909443680,26756606015244216,39427846584458896,22429260719248564,34574072913690484,35852897897924620,42089066938256896⟩,⟨10163291880303664,23167666024143296,22231154301485380,32227849137074228,19240106374819272,28911509306509244,29602108067759452,36265831691198640⟩,⟨10163291557223488,19460955731322608,16951464169138204,25039537600058676,15314997081137752,23260172904977000,21558562129475364,28294147210135960⟩,⟨10163291240905848,17298707932656338,16951463852820564,23158589974224648,15314996764820112,21412457280789768,21558561813157724,26727731758780972⟩,⟨10163290615368164,16789034686279334,16197221825959022,22056757807060456,14947017173288554,20677788827327472,20531431029815772,25495994594044976⟩,⟨6672927365446157,16789034006010814,15442979744366646,21398291736694296,12816588107074306,20179229923847652,19270506967082024,24445586595982604⟩,⟨2896177909544620,15933904100559220,12937250071844378,20081360535096888,11039192088532750,19298124410565876,16370228632842962,22486564398269128⟩,⟨2896175483543912,12803631749909320,11803363752526408,18366105480389868,9885610004871076,17315208163657448,16370226206842254,21018071100849080⟩,⟨6190482564,9550571226266682,10021925789400344,17253610424964196,6099392243628850,15607084813970194,14101884028711128,19695981323481768⟩,⟨5640390552,8378722205526312,10021925239308332,16366286606704838,6099391693536838,14440496218437526,14101883478619116,19009588467282932⟩,⟨5384361348,8378721949497108,10021924983279128,16366286350675634,6099391437507634,14440495962408322,14101883222589912,19009588211253728⟩,⟨3031492218,7177574914213412,5703900748895317,15456777647934976,5920627214827086,13244740862962520,11624524932230184,18306033744625096⟩,⟨2322245492,7177574204966686,5214529006387071,12392100889108264,5638692020659652,12955827489489646,10853218704801230,18170354173631224⟩]
private theorem credit : claim92 pk1_30_30_14_0 mn introIndices startCap (flat92 44111958155559520) qs92 = true := by decide +kernel
private theorem amount : price pk1_30_30_14_0 lg 44111958155559520 ≤ 77877000283076550 := by decide +kernel
theorem cert : Cert pk1_30_30_14_0 vx1 77877000283076550 := approve _ lg mn tickets _ success 44111958155559520 qs92 credit amount
theorem total : totalFee pk1_30_30_14_0 77877000283076550 ≤ 81313465362006998 := by decide +kernel
end pk1_30_30_14_0_v

end
end Band78A1.Early80

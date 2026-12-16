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

section Prof_pk2_21_20_20_0
def pk2_21_20_20_0 : Profile := ⟨HS264, ML510, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_21_20_20_0_seedTab (i : ℕ) : Mass := ML511.getD i (fun _ => 0)
private theorem pk2_21_20_20_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_20_0.cutWeight 0) i k = pk2_21_20_20_0_seedTab i k := running_eq_table_fast 25 (pk2_21_20_20_0.cutWeight 0) pk2_21_20_20_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_20_20_0_seedLimit_eq : pk2_21_20_20_0.seedLimit = (47798023885090 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_20_0.cutWeight 0) pk2_21_20_20_0.history pk2_21_20_20_0_seedTab pk2_21_20_20_0_seedRun]; decide +kernel
private def pk2_21_20_20_0_pointTab (i : ℕ) : Mass := ML512.getD i (fun _ => 0)
private theorem pk2_21_20_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_20_0.cutWeight 2) i k = pk2_21_20_20_0_pointTab i k := running_eq_table_fast 25 (pk2_21_20_20_0.cutWeight 2) pk2_21_20_20_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_20_20_0_pointLimit_eq : pk2_21_20_20_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_20_0.cutWeight 2) (fun _ => pk2_21_20_20_0.initialMass) pk2_21_20_20_0_pointTab pk2_21_20_20_0_pointRun]; decide +kernel
theorem pk2_21_20_20_0_valid : pk2_21_20_20_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_20_20_0 W62 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_20_20_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_20_20_0

section Prof_pk2_21_21_17_0
def pk2_21_21_17_0 : Profile := ⟨HS265, ML513, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_21_21_17_0_seedTab (i : ℕ) : Mass := ML490.getD i (fun _ => 0)
private theorem pk2_21_21_17_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_17_0.cutWeight 0) i k = pk2_21_21_17_0_seedTab i k := running_eq_table_fast 25 (pk2_21_21_17_0.cutWeight 0) pk2_21_21_17_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_21_17_0_seedLimit_eq : pk2_21_21_17_0.seedLimit = (11237890262 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_17_0.cutWeight 0) pk2_21_21_17_0.history pk2_21_21_17_0_seedTab pk2_21_21_17_0_seedRun]; decide +kernel
private def pk2_21_21_17_0_pointTab (i : ℕ) : Mass := ML491.getD i (fun _ => 0)
private theorem pk2_21_21_17_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_17_0.cutWeight 2) i k = pk2_21_21_17_0_pointTab i k := running_eq_table_fast 25 (pk2_21_21_17_0.cutWeight 2) pk2_21_21_17_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_21_17_0_pointLimit_eq : pk2_21_21_17_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_17_0.cutWeight 2) (fun _ => pk2_21_21_17_0.initialMass) pk2_21_21_17_0_pointTab pk2_21_21_17_0_pointRun]; decide +kernel
theorem pk2_21_21_17_0_valid : pk2_21_21_17_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_21_17_0 W61 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_21_17_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_21_17_0

section Prof_pk2_21_21_21_0
def pk2_21_21_21_0 : Profile := ⟨HS266, ML514, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_21_21_21_0_seedTab (i : ℕ) : Mass := ML511.getD i (fun _ => 0)
private theorem pk2_21_21_21_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_21_0.cutWeight 0) i k = pk2_21_21_21_0_seedTab i k := running_eq_table_fast 25 (pk2_21_21_21_0.cutWeight 0) pk2_21_21_21_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_21_21_0_seedLimit_eq : pk2_21_21_21_0.seedLimit = (47432516619046 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_21_0.cutWeight 0) pk2_21_21_21_0.history pk2_21_21_21_0_seedTab pk2_21_21_21_0_seedRun]; decide +kernel
private def pk2_21_21_21_0_pointTab (i : ℕ) : Mass := ML512.getD i (fun _ => 0)
private theorem pk2_21_21_21_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_21_0.cutWeight 2) i k = pk2_21_21_21_0_pointTab i k := running_eq_table_fast 25 (pk2_21_21_21_0.cutWeight 2) pk2_21_21_21_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_21_21_0_pointLimit_eq : pk2_21_21_21_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_21_0.cutWeight 2) (fun _ => pk2_21_21_21_0.initialMass) pk2_21_21_21_0_pointTab pk2_21_21_21_0_pointRun]; decide +kernel
theorem pk2_21_21_21_0_valid : pk2_21_21_21_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_21_21_0 W62 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_21_21_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_21_21_0

section Prof_pk2_21_21_4_0
def pk2_21_21_4_0 : Profile := ⟨HS267, ML515, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_21_21_4_0_seedTab (i : ℕ) : Mass := ML493.getD i (fun _ => 0)
private theorem pk2_21_21_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_4_0.cutWeight 0) i k = pk2_21_21_4_0_seedTab i k := running_eq_table_fast 25 (pk2_21_21_4_0.cutWeight 0) pk2_21_21_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_21_4_0_seedLimit_eq : pk2_21_21_4_0.seedLimit = (47577299280016 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_4_0.cutWeight 0) pk2_21_21_4_0.history pk2_21_21_4_0_seedTab pk2_21_21_4_0_seedRun]; decide +kernel
private def pk2_21_21_4_0_pointTab (i : ℕ) : Mass := ML494.getD i (fun _ => 0)
private theorem pk2_21_21_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_4_0.cutWeight 2) i k = pk2_21_21_4_0_pointTab i k := running_eq_table_fast 25 (pk2_21_21_4_0.cutWeight 2) pk2_21_21_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_21_4_0_pointLimit_eq : pk2_21_21_4_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_4_0.cutWeight 2) (fun _ => pk2_21_21_4_0.initialMass) pk2_21_21_4_0_pointTab pk2_21_21_4_0_pointRun]; decide +kernel
theorem pk2_21_21_4_0_valid : pk2_21_21_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_21_4_0 W59 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_21_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_21_4_0

section Prof_pk2_21_5_0_0
def pk2_21_5_0_0 : Profile := ⟨HS268, ML516, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_21_5_0_0_seedTab (i : ℕ) : Mass := ML496.getD i (fun _ => 0)
private theorem pk2_21_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_0_0.cutWeight 0) i k = pk2_21_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_5_0_0.cutWeight 0) pk2_21_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_5_0_0_seedLimit_eq : pk2_21_5_0_0.seedLimit = (11265565358 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_0_0.cutWeight 0) pk2_21_5_0_0.history pk2_21_5_0_0_seedTab pk2_21_5_0_0_seedRun]; decide +kernel
private def pk2_21_5_0_0_pointTab (i : ℕ) : Mass := ML497.getD i (fun _ => 0)
private theorem pk2_21_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_0_0.cutWeight 2) i k = pk2_21_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_5_0_0.cutWeight 2) pk2_21_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_5_0_0_pointLimit_eq : pk2_21_5_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_0_0.cutWeight 2) (fun _ => pk2_21_5_0_0.initialMass) pk2_21_5_0_0_pointTab pk2_21_5_0_0_pointRun]; decide +kernel
theorem pk2_21_5_0_0_valid : pk2_21_5_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_5_0_0 W61 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_5_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_5_0_0

section Prof_pk2_21_5_4_0
def pk2_21_5_4_0 : Profile := ⟨HS269, ML517, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_21_5_4_0_seedTab (i : ℕ) : Mass := ML499.getD i (fun _ => 0)
private theorem pk2_21_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_4_0.cutWeight 0) i k = pk2_21_5_4_0_seedTab i k := running_eq_table_fast 25 (pk2_21_5_4_0.cutWeight 0) pk2_21_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_5_4_0_seedLimit_eq : pk2_21_5_4_0.seedLimit = (47572524929710 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_4_0.cutWeight 0) pk2_21_5_4_0.history pk2_21_5_4_0_seedTab pk2_21_5_4_0_seedRun]; decide +kernel
private def pk2_21_5_4_0_pointTab (i : ℕ) : Mass := ML500.getD i (fun _ => 0)
private theorem pk2_21_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_4_0.cutWeight 2) i k = pk2_21_5_4_0_pointTab i k := running_eq_table_fast 25 (pk2_21_5_4_0.cutWeight 2) pk2_21_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_5_4_0_pointLimit_eq : pk2_21_5_4_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_4_0.cutWeight 2) (fun _ => pk2_21_5_4_0.initialMass) pk2_21_5_4_0_pointTab pk2_21_5_4_0_pointRun]; decide +kernel
theorem pk2_21_5_4_0_valid : pk2_21_5_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_5_4_0 W59 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_5_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_5_4_0

section Prof_pk2_24_16_0_0
def pk2_24_16_0_0 : Profile := ⟨HS270, ML518, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_24_16_0_0_seedTab (i : ℕ) : Mass := ML519.getD i (fun _ => 0)
private theorem pk2_24_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_16_0_0.cutWeight 0) i k = pk2_24_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_24_16_0_0.cutWeight 0) pk2_24_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_16_0_0_seedLimit_eq : pk2_24_16_0_0.seedLimit = 4849577703 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_16_0_0.cutWeight 0) pk2_24_16_0_0.history pk2_24_16_0_0_seedTab pk2_24_16_0_0_seedRun]; decide +kernel
private def pk2_24_16_0_0_pointTab (i : ℕ) : Mass := ML520.getD i (fun _ => 0)
private theorem pk2_24_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_16_0_0.cutWeight 2) i k = pk2_24_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_24_16_0_0.cutWeight 2) pk2_24_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_16_0_0_pointLimit_eq : pk2_24_16_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_16_0_0.cutWeight 2) (fun _ => pk2_24_16_0_0.initialMass) pk2_24_16_0_0_pointTab pk2_24_16_0_0_pointRun]; decide +kernel
theorem pk2_24_16_0_0_valid : pk2_24_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_24_16_0_0 W63 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_24_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_24_16_0_0

section Prof_pk2_24_24_8_0
def pk2_24_24_8_0 : Profile := ⟨HS271, ML521, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_24_24_8_0_seedTab (i : ℕ) : Mass := ML519.getD i (fun _ => 0)
private theorem pk2_24_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_24_8_0.cutWeight 0) i k = pk2_24_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_24_24_8_0.cutWeight 0) pk2_24_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_24_8_0_seedLimit_eq : pk2_24_24_8_0.seedLimit = (24118494223 / 5 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_24_8_0.cutWeight 0) pk2_24_24_8_0.history pk2_24_24_8_0_seedTab pk2_24_24_8_0_seedRun]; decide +kernel
private def pk2_24_24_8_0_pointTab (i : ℕ) : Mass := ML520.getD i (fun _ => 0)
private theorem pk2_24_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_24_8_0.cutWeight 2) i k = pk2_24_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_24_24_8_0.cutWeight 2) pk2_24_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_24_8_0_pointLimit_eq : pk2_24_24_8_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_24_8_0.cutWeight 2) (fun _ => pk2_24_24_8_0.initialMass) pk2_24_24_8_0_pointTab pk2_24_24_8_0_pointRun]; decide +kernel
theorem pk2_24_24_8_0_valid : pk2_24_24_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_24_24_8_0 W64 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_24_24_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_24_24_8_0

section Prof_pk2_24_8_0_0
def pk2_24_8_0_0 : Profile := ⟨HS272, ML522, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_24_8_0_0_seedTab (i : ℕ) : Mass := ML523.getD i (fun _ => 0)
private theorem pk2_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_0_0.cutWeight 0) i k = pk2_24_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_24_8_0_0.cutWeight 0) pk2_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_8_0_0_seedLimit_eq : pk2_24_8_0_0.seedLimit = (304787594677 / 63 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_0_0.cutWeight 0) pk2_24_8_0_0.history pk2_24_8_0_0_seedTab pk2_24_8_0_0_seedRun]; decide +kernel
private def pk2_24_8_0_0_pointTab (i : ℕ) : Mass := ML524.getD i (fun _ => 0)
private theorem pk2_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_0_0.cutWeight 2) i k = pk2_24_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_24_8_0_0.cutWeight 2) pk2_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_8_0_0_pointLimit_eq : pk2_24_8_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_0_0.cutWeight 2) (fun _ => pk2_24_8_0_0.initialMass) pk2_24_8_0_0_pointTab pk2_24_8_0_0_pointRun]; decide +kernel
theorem pk2_24_8_0_0_valid : pk2_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_24_8_0_0 W65 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_24_8_0_0

section Prof_pk2_24_8_8_0
def pk2_24_8_8_0 : Profile := ⟨HS273, ML525, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_24_8_8_0_seedTab (i : ℕ) : Mass := ML523.getD i (fun _ => 0)
private theorem pk2_24_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_8_0.cutWeight 0) i k = pk2_24_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_24_8_8_0.cutWeight 0) pk2_24_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_8_8_0_seedLimit_eq : pk2_24_8_8_0.seedLimit = (24116921333 / 5 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_8_0.cutWeight 0) pk2_24_8_8_0.history pk2_24_8_8_0_seedTab pk2_24_8_8_0_seedRun]; decide +kernel
private def pk2_24_8_8_0_pointTab (i : ℕ) : Mass := ML524.getD i (fun _ => 0)
private theorem pk2_24_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_8_0.cutWeight 2) i k = pk2_24_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_24_8_8_0.cutWeight 2) pk2_24_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_8_8_0_pointLimit_eq : pk2_24_8_8_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_8_0.cutWeight 2) (fun _ => pk2_24_8_8_0.initialMass) pk2_24_8_8_0_pointTab pk2_24_8_8_0_pointRun]; decide +kernel
theorem pk2_24_8_8_0_valid : pk2_24_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_24_8_8_0 W64 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_24_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_24_8_8_0

section Prof_pk2_25_16_16_0
def pk2_25_16_16_0 : Profile := ⟨HS274, ML526, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_25_16_16_0_seedTab (i : ℕ) : Mass := ML527.getD i (fun _ => 0)
private theorem pk2_25_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_16_16_0.cutWeight 0) i k = pk2_25_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_25_16_16_0.cutWeight 0) pk2_25_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_16_16_0_seedLimit_eq : pk2_25_16_16_0.seedLimit = 4781896637 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_16_16_0.cutWeight 0) pk2_25_16_16_0.history pk2_25_16_16_0_seedTab pk2_25_16_16_0_seedRun]; decide +kernel
private def pk2_25_16_16_0_pointTab (i : ℕ) : Mass := ML528.getD i (fun _ => 0)
private theorem pk2_25_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_16_16_0.cutWeight 2) i k = pk2_25_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_25_16_16_0.cutWeight 2) pk2_25_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_16_16_0_pointLimit_eq : pk2_25_16_16_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_16_16_0.cutWeight 2) (fun _ => pk2_25_16_16_0.initialMass) pk2_25_16_16_0_pointTab pk2_25_16_16_0_pointRun]; decide +kernel
theorem pk2_25_16_16_0_valid : pk2_25_16_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_16_16_0 W63 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_16_16_0

section Prof_pk2_25_24_0_0
def pk2_25_24_0_0 : Profile := ⟨HS275, ML529, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_25_24_0_0_seedTab (i : ℕ) : Mass := ML519.getD i (fun _ => 0)
private theorem pk2_25_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_0_0.cutWeight 0) i k = pk2_25_24_0_0_seedTab i k := running_eq_table_fast 25 (pk2_25_24_0_0.cutWeight 0) pk2_25_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_24_0_0_seedLimit_eq : pk2_25_24_0_0.seedLimit = (300533735263 / 63 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_0_0.cutWeight 0) pk2_25_24_0_0.history pk2_25_24_0_0_seedTab pk2_25_24_0_0_seedRun]; decide +kernel
private def pk2_25_24_0_0_pointTab (i : ℕ) : Mass := ML520.getD i (fun _ => 0)
private theorem pk2_25_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_0_0.cutWeight 2) i k = pk2_25_24_0_0_pointTab i k := running_eq_table_fast 25 (pk2_25_24_0_0.cutWeight 2) pk2_25_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_24_0_0_pointLimit_eq : pk2_25_24_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_0_0.cutWeight 2) (fun _ => pk2_25_24_0_0.initialMass) pk2_25_24_0_0_pointTab pk2_25_24_0_0_pointRun]; decide +kernel
theorem pk2_25_24_0_0_valid : pk2_25_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_24_0_0 W65 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_24_0_0

section Prof_pk2_25_24_24_0
def pk2_25_24_24_0 : Profile := ⟨HS276, ML530, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_25_24_24_0_seedTab (i : ℕ) : Mass := ML527.getD i (fun _ => 0)
private theorem pk2_25_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_24_0.cutWeight 0) i k = pk2_25_24_24_0_seedTab i k := running_eq_table_fast 25 (pk2_25_24_24_0.cutWeight 0) pk2_25_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_24_24_0_seedLimit_eq : pk2_25_24_24_0.seedLimit = (23780088893 / 5 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_24_0.cutWeight 0) pk2_25_24_24_0.history pk2_25_24_24_0_seedTab pk2_25_24_24_0_seedRun]; decide +kernel
private def pk2_25_24_24_0_pointTab (i : ℕ) : Mass := ML528.getD i (fun _ => 0)
private theorem pk2_25_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_24_0.cutWeight 2) i k = pk2_25_24_24_0_pointTab i k := running_eq_table_fast 25 (pk2_25_24_24_0.cutWeight 2) pk2_25_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_24_24_0_pointLimit_eq : pk2_25_24_24_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_24_0.cutWeight 2) (fun _ => pk2_25_24_24_0.initialMass) pk2_25_24_24_0_pointTab pk2_25_24_24_0_pointRun]; decide +kernel
theorem pk2_25_24_24_0_valid : pk2_25_24_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_24_24_0 W66 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_24_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_24_24_0

section Prof_pk2_25_24_8_0
def pk2_25_24_8_0 : Profile := ⟨HS277, ML531, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_25_24_8_0_seedTab (i : ℕ) : Mass := ML519.getD i (fun _ => 0)
private theorem pk2_25_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_8_0.cutWeight 0) i k = pk2_25_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_25_24_8_0.cutWeight 0) pk2_25_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_24_8_0_seedLimit_eq : pk2_25_24_8_0.seedLimit = (23779313443 / 5 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_8_0.cutWeight 0) pk2_25_24_8_0.history pk2_25_24_8_0_seedTab pk2_25_24_8_0_seedRun]; decide +kernel
private def pk2_25_24_8_0_pointTab (i : ℕ) : Mass := ML520.getD i (fun _ => 0)
private theorem pk2_25_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_8_0.cutWeight 2) i k = pk2_25_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_25_24_8_0.cutWeight 2) pk2_25_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_24_8_0_pointLimit_eq : pk2_25_24_8_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_8_0.cutWeight 2) (fun _ => pk2_25_24_8_0.initialMass) pk2_25_24_8_0_pointTab pk2_25_24_8_0_pointRun]; decide +kernel
theorem pk2_25_24_8_0_valid : pk2_25_24_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_24_8_0 W64 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_24_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_24_8_0

section Prof_pk2_25_25_24_0
def pk2_25_25_24_0 : Profile := ⟨HS278, ML532, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_25_25_24_0_seedTab (i : ℕ) : Mass := ML527.getD i (fun _ => 0)
private theorem pk2_25_25_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_24_0.cutWeight 0) i k = pk2_25_25_24_0_seedTab i k := running_eq_table_fast 25 (pk2_25_25_24_0.cutWeight 0) pk2_25_25_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_25_24_0_seedLimit_eq : pk2_25_25_24_0.seedLimit = (23564264813 / 5 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_24_0.cutWeight 0) pk2_25_25_24_0.history pk2_25_25_24_0_seedTab pk2_25_25_24_0_seedRun]; decide +kernel
private def pk2_25_25_24_0_pointTab (i : ℕ) : Mass := ML528.getD i (fun _ => 0)
private theorem pk2_25_25_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_24_0.cutWeight 2) i k = pk2_25_25_24_0_pointTab i k := running_eq_table_fast 25 (pk2_25_25_24_0.cutWeight 2) pk2_25_25_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_25_24_0_pointLimit_eq : pk2_25_25_24_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_24_0.cutWeight 2) (fun _ => pk2_25_25_24_0.initialMass) pk2_25_25_24_0_pointTab pk2_25_25_24_0_pointRun]; decide +kernel
theorem pk2_25_25_24_0_valid : pk2_25_25_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_25_24_0 W67 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_25_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_25_24_0

section Prof_pk2_25_25_8_0
def pk2_25_25_8_0 : Profile := ⟨HS279, ML533, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_25_25_8_0_seedTab (i : ℕ) : Mass := ML519.getD i (fun _ => 0)
private theorem pk2_25_25_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_8_0.cutWeight 0) i k = pk2_25_25_8_0_seedTab i k := running_eq_table_fast 25 (pk2_25_25_8_0.cutWeight 0) pk2_25_25_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_25_8_0_seedLimit_eq : pk2_25_25_8_0.seedLimit = (23563489363 / 5 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_8_0.cutWeight 0) pk2_25_25_8_0.history pk2_25_25_8_0_seedTab pk2_25_25_8_0_seedRun]; decide +kernel
private def pk2_25_25_8_0_pointTab (i : ℕ) : Mass := ML520.getD i (fun _ => 0)
private theorem pk2_25_25_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_8_0.cutWeight 2) i k = pk2_25_25_8_0_pointTab i k := running_eq_table_fast 25 (pk2_25_25_8_0.cutWeight 2) pk2_25_25_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_25_8_0_pointLimit_eq : pk2_25_25_8_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_8_0.cutWeight 2) (fun _ => pk2_25_25_8_0.initialMass) pk2_25_25_8_0_pointTab pk2_25_25_8_0_pointRun]; decide +kernel
theorem pk2_25_25_8_0_valid : pk2_25_25_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_25_8_0 W68 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_25_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_25_8_0

section Prof_pk2_28_0_0_0
def pk2_28_0_0_0 : Profile := ⟨HS280, ML534, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_28_0_0_0_seedTab (i : ℕ) : Mass := ML535.getD i (fun _ => 0)
private theorem pk2_28_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_0_0_0.cutWeight 0) i k = pk2_28_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_0_0_0.cutWeight 0) pk2_28_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_0_0_0_seedLimit_eq : pk2_28_0_0_0.seedLimit = (12720722119 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_0_0_0.cutWeight 0) pk2_28_0_0_0.history pk2_28_0_0_0_seedTab pk2_28_0_0_0_seedRun]; decide +kernel
private def pk2_28_0_0_0_pointTab (i : ℕ) : Mass := ML536.getD i (fun _ => 0)
private theorem pk2_28_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_0_0_0.cutWeight 2) i k = pk2_28_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_0_0_0.cutWeight 2) pk2_28_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_0_0_0_pointLimit_eq : pk2_28_0_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_0_0_0.cutWeight 2) (fun _ => pk2_28_0_0_0.initialMass) pk2_28_0_0_0_pointTab pk2_28_0_0_0_pointRun]; decide +kernel
theorem pk2_28_0_0_0_valid : pk2_28_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_0_0_0 W69 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_0_0_0

section Prof_pk2_28_12_0_0
def pk2_28_12_0_0 : Profile := ⟨HS281, ML537, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_28_12_0_0_seedTab (i : ℕ) : Mass := ML538.getD i (fun _ => 0)
private theorem pk2_28_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_0_0.cutWeight 0) i k = pk2_28_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_12_0_0.cutWeight 0) pk2_28_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_12_0_0_seedLimit_eq : pk2_28_12_0_0.seedLimit = (11172977573 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_0_0.cutWeight 0) pk2_28_12_0_0.history pk2_28_12_0_0_seedTab pk2_28_12_0_0_seedRun]; decide +kernel
private def pk2_28_12_0_0_pointTab (i : ℕ) : Mass := ML539.getD i (fun _ => 0)
private theorem pk2_28_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_0_0.cutWeight 2) i k = pk2_28_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_12_0_0.cutWeight 2) pk2_28_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_12_0_0_pointLimit_eq : pk2_28_12_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_0_0.cutWeight 2) (fun _ => pk2_28_12_0_0.initialMass) pk2_28_12_0_0_pointTab pk2_28_12_0_0_pointRun]; decide +kernel
theorem pk2_28_12_0_0_valid : pk2_28_12_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_12_0_0 W70 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_12_0_0

section Prof_pk2_28_12_12_0
def pk2_28_12_12_0 : Profile := ⟨HS282, ML540, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_28_12_12_0_seedTab (i : ℕ) : Mass := ML541.getD i (fun _ => 0)
private theorem pk2_28_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_12_0.cutWeight 0) i k = pk2_28_12_12_0_seedTab i k := running_eq_table_fast 25 (pk2_28_12_12_0.cutWeight 0) pk2_28_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_12_12_0_seedLimit_eq : pk2_28_12_12_0.seedLimit = (47143332801355 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_12_0.cutWeight 0) pk2_28_12_12_0.history pk2_28_12_12_0_seedTab pk2_28_12_12_0_seedRun]; decide +kernel
private def pk2_28_12_12_0_pointTab (i : ℕ) : Mass := ML542.getD i (fun _ => 0)
private theorem pk2_28_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_12_0.cutWeight 2) i k = pk2_28_12_12_0_pointTab i k := running_eq_table_fast 25 (pk2_28_12_12_0.cutWeight 2) pk2_28_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_12_12_0_pointLimit_eq : pk2_28_12_12_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_12_0.cutWeight 2) (fun _ => pk2_28_12_12_0.initialMass) pk2_28_12_12_0_pointTab pk2_28_12_12_0_pointRun]; decide +kernel
theorem pk2_28_12_12_0_valid : pk2_28_12_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_12_12_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_12_12_0

section Prof_pk2_28_16_0_0
def pk2_28_16_0_0 : Profile := ⟨HS283, ML543, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_28_16_0_0_seedTab (i : ℕ) : Mass := ML544.getD i (fun _ => 0)
private theorem pk2_28_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_16_0_0.cutWeight 0) i k = pk2_28_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_16_0_0.cutWeight 0) pk2_28_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_16_0_0_seedLimit_eq : pk2_28_16_0_0.seedLimit = (12721665853 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_16_0_0.cutWeight 0) pk2_28_16_0_0.history pk2_28_16_0_0_seedTab pk2_28_16_0_0_seedRun]; decide +kernel
private def pk2_28_16_0_0_pointTab (i : ℕ) : Mass := ML545.getD i (fun _ => 0)
private theorem pk2_28_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_16_0_0.cutWeight 2) i k = pk2_28_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_16_0_0.cutWeight 2) pk2_28_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_16_0_0_pointLimit_eq : pk2_28_16_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_16_0_0.cutWeight 2) (fun _ => pk2_28_16_0_0.initialMass) pk2_28_16_0_0_pointTab pk2_28_16_0_0_pointRun]; decide +kernel
theorem pk2_28_16_0_0_valid : pk2_28_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_16_0_0 W71 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_16_0_0

section Prof_pk2_28_20_20_0
def pk2_28_20_20_0 : Profile := ⟨HS284, ML546, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_28_20_20_0_seedTab (i : ℕ) : Mass := ML547.getD i (fun _ => 0)
private theorem pk2_28_20_20_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_20_0.cutWeight 0) i k = pk2_28_20_20_0_seedTab i k := running_eq_table_fast 25 (pk2_28_20_20_0.cutWeight 0) pk2_28_20_20_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_20_20_0_seedLimit_eq : pk2_28_20_20_0.seedLimit = (47710670521633 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_20_0.cutWeight 0) pk2_28_20_20_0.history pk2_28_20_20_0_seedTab pk2_28_20_20_0_seedRun]; decide +kernel
private def pk2_28_20_20_0_pointTab (i : ℕ) : Mass := ML548.getD i (fun _ => 0)
private theorem pk2_28_20_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_20_0.cutWeight 2) i k = pk2_28_20_20_0_pointTab i k := running_eq_table_fast 25 (pk2_28_20_20_0.cutWeight 2) pk2_28_20_20_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_20_20_0_pointLimit_eq : pk2_28_20_20_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_20_0.cutWeight 2) (fun _ => pk2_28_20_20_0.initialMass) pk2_28_20_20_0_pointTab pk2_28_20_20_0_pointRun]; decide +kernel
theorem pk2_28_20_20_0_valid : pk2_28_20_20_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_20_20_0 W72 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_20_20_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_20_20_0

section Prof_pk2_28_20_4_0
def pk2_28_20_4_0 : Profile := ⟨HS285, ML549, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_28_20_4_0_seedTab (i : ℕ) : Mass := ML550.getD i (fun _ => 0)
private theorem pk2_28_20_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_4_0.cutWeight 0) i k = pk2_28_20_4_0_seedTab i k := running_eq_table_fast 25 (pk2_28_20_4_0.cutWeight 0) pk2_28_20_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_20_4_0_seedLimit_eq : pk2_28_20_4_0.seedLimit = (47708316720703 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_4_0.cutWeight 0) pk2_28_20_4_0.history pk2_28_20_4_0_seedTab pk2_28_20_4_0_seedRun]; decide +kernel
private def pk2_28_20_4_0_pointTab (i : ℕ) : Mass := ML551.getD i (fun _ => 0)
private theorem pk2_28_20_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_4_0.cutWeight 2) i k = pk2_28_20_4_0_pointTab i k := running_eq_table_fast 25 (pk2_28_20_4_0.cutWeight 2) pk2_28_20_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_20_4_0_pointLimit_eq : pk2_28_20_4_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_4_0.cutWeight 2) (fun _ => pk2_28_20_4_0.initialMass) pk2_28_20_4_0_pointTab pk2_28_20_4_0_pointRun]; decide +kernel
theorem pk2_28_20_4_0_valid : pk2_28_20_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_20_4_0 W73 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_20_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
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
def pk2_28_24_0_0 : Profile := ⟨HS286, ML552, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_28_24_0_0_seedTab (i : ℕ) : Mass := ML553.getD i (fun _ => 0)
private theorem pk2_28_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_0_0.cutWeight 0) i k = pk2_28_24_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_24_0_0.cutWeight 0) pk2_28_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_24_0_0_seedLimit_eq : pk2_28_24_0_0.seedLimit = (12683741059 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_0_0.cutWeight 0) pk2_28_24_0_0.history pk2_28_24_0_0_seedTab pk2_28_24_0_0_seedRun]; decide +kernel
private def pk2_28_24_0_0_pointTab (i : ℕ) : Mass := ML554.getD i (fun _ => 0)
private theorem pk2_28_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_0_0.cutWeight 2) i k = pk2_28_24_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_24_0_0.cutWeight 2) pk2_28_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_24_0_0_pointLimit_eq : pk2_28_24_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_0_0.cutWeight 2) (fun _ => pk2_28_24_0_0.initialMass) pk2_28_24_0_0_pointTab pk2_28_24_0_0_pointRun]; decide +kernel
theorem pk2_28_24_0_0_valid : pk2_28_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_24_0_0 W69 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_24_0_0

section Prof_pk2_28_24_24_0
def pk2_28_24_24_0 : Profile := ⟨HS287, ML555, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_28_24_24_0_seedTab (i : ℕ) : Mass := ML556.getD i (fun _ => 0)
private theorem pk2_28_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_24_0.cutWeight 0) i k = pk2_28_24_24_0_seedTab i k := running_eq_table_fast 25 (pk2_28_24_24_0.cutWeight 0) pk2_28_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_24_24_0_seedLimit_eq : pk2_28_24_24_0.seedLimit = (12647260837 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_24_0.cutWeight 0) pk2_28_24_24_0.history pk2_28_24_24_0_seedTab pk2_28_24_24_0_seedRun]; decide +kernel
private def pk2_28_24_24_0_pointTab (i : ℕ) : Mass := ML557.getD i (fun _ => 0)
private theorem pk2_28_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_24_0.cutWeight 2) i k = pk2_28_24_24_0_pointTab i k := running_eq_table_fast 25 (pk2_28_24_24_0.cutWeight 2) pk2_28_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_24_24_0_pointLimit_eq : pk2_28_24_24_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_24_0.cutWeight 2) (fun _ => pk2_28_24_24_0.initialMass) pk2_28_24_24_0_pointTab pk2_28_24_24_0_pointRun]; decide +kernel
theorem pk2_28_24_24_0_valid : pk2_28_24_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_24_24_0 W69 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_24_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_24_24_0

section Prof_pk2_28_24_8_0
def pk2_28_24_8_0 : Profile := ⟨HS288, ML558, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_28_24_8_0_seedTab (i : ℕ) : Mass := ML553.getD i (fun _ => 0)
private theorem pk2_28_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_8_0.cutWeight 0) i k = pk2_28_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_28_24_8_0.cutWeight 0) pk2_28_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_24_8_0_seedLimit_eq : pk2_28_24_8_0.seedLimit = (12646795567 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_8_0.cutWeight 0) pk2_28_24_8_0.history pk2_28_24_8_0_seedTab pk2_28_24_8_0_seedRun]; decide +kernel
private def pk2_28_24_8_0_pointTab (i : ℕ) : Mass := ML554.getD i (fun _ => 0)
private theorem pk2_28_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_8_0.cutWeight 2) i k = pk2_28_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_28_24_8_0.cutWeight 2) pk2_28_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_24_8_0_pointLimit_eq : pk2_28_24_8_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_8_0.cutWeight 2) (fun _ => pk2_28_24_8_0.initialMass) pk2_28_24_8_0_pointTab pk2_28_24_8_0_pointRun]; decide +kernel
theorem pk2_28_24_8_0_valid : pk2_28_24_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_24_8_0 W50 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_24_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_24_8_0

section Prof_pk2_28_28_12_0
def pk2_28_28_12_0 : Profile := ⟨HS289, ML559, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_28_28_12_0_seedTab (i : ℕ) : Mass := ML560.getD i (fun _ => 0)
private theorem pk2_28_28_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_12_0.cutWeight 0) i k = pk2_28_28_12_0_seedTab i k := running_eq_table_fast 25 (pk2_28_28_12_0.cutWeight 0) pk2_28_28_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_28_12_0_seedLimit_eq : pk2_28_28_12_0.seedLimit = (47148107151661 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_12_0.cutWeight 0) pk2_28_28_12_0.history pk2_28_28_12_0_seedTab pk2_28_28_12_0_seedRun]; decide +kernel
private def pk2_28_28_12_0_pointTab (i : ℕ) : Mass := ML561.getD i (fun _ => 0)
private theorem pk2_28_28_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_12_0.cutWeight 2) i k = pk2_28_28_12_0_pointTab i k := running_eq_table_fast 25 (pk2_28_28_12_0.cutWeight 2) pk2_28_28_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_28_12_0_pointLimit_eq : pk2_28_28_12_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_12_0.cutWeight 2) (fun _ => pk2_28_28_12_0.initialMass) pk2_28_28_12_0_pointTab pk2_28_28_12_0_pointRun]; decide +kernel
theorem pk2_28_28_12_0_valid : pk2_28_28_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_28_12_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_28_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_28_12_0

section Prof_pk2_28_28_24_0
def pk2_28_28_24_0 : Profile := ⟨HS290, ML562, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_28_28_24_0_seedTab (i : ℕ) : Mass := ML563.getD i (fun _ => 0)
private theorem pk2_28_28_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_24_0.cutWeight 0) i k = pk2_28_28_24_0_seedTab i k := running_eq_table_fast 25 (pk2_28_28_24_0.cutWeight 0) pk2_28_28_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_28_24_0_seedLimit_eq : pk2_28_28_24_0.seedLimit = (11133629549 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_24_0.cutWeight 0) pk2_28_28_24_0.history pk2_28_28_24_0_seedTab pk2_28_28_24_0_seedRun]; decide +kernel
private def pk2_28_28_24_0_pointTab (i : ℕ) : Mass := ML564.getD i (fun _ => 0)
private theorem pk2_28_28_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_24_0.cutWeight 2) i k = pk2_28_28_24_0_pointTab i k := running_eq_table_fast 25 (pk2_28_28_24_0.cutWeight 2) pk2_28_28_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_28_24_0_pointLimit_eq : pk2_28_28_24_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_24_0.cutWeight 2) (fun _ => pk2_28_28_24_0.initialMass) pk2_28_28_24_0_pointTab pk2_28_28_24_0_pointRun]; decide +kernel
theorem pk2_28_28_24_0_valid : pk2_28_28_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_28_24_0 W70 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_28_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_28_24_0

section Prof_pk2_28_28_28_0
def pk2_28_28_28_0 : Profile := ⟨HS291, ML565, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_28_28_28_0_seedTab (i : ℕ) : Mass := ML566.getD i (fun _ => 0)
private theorem pk2_28_28_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_28_0.cutWeight 0) i k = pk2_28_28_28_0_seedTab i k := running_eq_table_fast 25 (pk2_28_28_28_0.cutWeight 0) pk2_28_28_28_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_28_28_0_seedLimit_eq : pk2_28_28_28_0.seedLimit = (47150460952591 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_28_0.cutWeight 0) pk2_28_28_28_0.history pk2_28_28_28_0_seedTab pk2_28_28_28_0_seedRun]; decide +kernel
private def pk2_28_28_28_0_pointTab (i : ℕ) : Mass := ML567.getD i (fun _ => 0)
private theorem pk2_28_28_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_28_0.cutWeight 2) i k = pk2_28_28_28_0_pointTab i k := running_eq_table_fast 25 (pk2_28_28_28_0.cutWeight 2) pk2_28_28_28_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_28_28_0_pointLimit_eq : pk2_28_28_28_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_28_0.cutWeight 2) (fun _ => pk2_28_28_28_0.initialMass) pk2_28_28_28_0_pointTab pk2_28_28_28_0_pointRun]; decide +kernel
theorem pk2_28_28_28_0_valid : pk2_28_28_28_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_28_28_0 W74 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_28_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_28_28_0

section Prof_pk2_28_8_0_0
def pk2_28_8_0_0 : Profile := ⟨HS292, ML568, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_28_8_0_0_seedTab (i : ℕ) : Mass := ML569.getD i (fun _ => 0)
private theorem pk2_28_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_0_0.cutWeight 0) i k = pk2_28_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_8_0_0.cutWeight 0) pk2_28_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_8_0_0_seedLimit_eq : pk2_28_8_0_0.seedLimit = (12682797325 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_0_0.cutWeight 0) pk2_28_8_0_0.history pk2_28_8_0_0_seedTab pk2_28_8_0_0_seedRun]; decide +kernel
private def pk2_28_8_0_0_pointTab (i : ℕ) : Mass := ML570.getD i (fun _ => 0)
private theorem pk2_28_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_0_0.cutWeight 2) i k = pk2_28_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_8_0_0.cutWeight 2) pk2_28_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_8_0_0_pointLimit_eq : pk2_28_8_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_0_0.cutWeight 2) (fun _ => pk2_28_8_0_0.initialMass) pk2_28_8_0_0_pointTab pk2_28_8_0_0_pointRun]; decide +kernel
theorem pk2_28_8_0_0_valid : pk2_28_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_8_0_0 W69 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_8_0_0

section Prof_pk2_28_8_8_0
def pk2_28_8_8_0 : Profile := ⟨HS293, ML571, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_28_8_8_0_seedTab (i : ℕ) : Mass := ML569.getD i (fun _ => 0)
private theorem pk2_28_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_8_0.cutWeight 0) i k = pk2_28_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_28_8_8_0.cutWeight 0) pk2_28_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_8_8_0_seedLimit_eq : pk2_28_8_8_0.seedLimit = (12645851833 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_8_0.cutWeight 0) pk2_28_8_8_0.history pk2_28_8_8_0_seedTab pk2_28_8_8_0_seedRun]; decide +kernel
private def pk2_28_8_8_0_pointTab (i : ℕ) : Mass := ML570.getD i (fun _ => 0)
private theorem pk2_28_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_8_0.cutWeight 2) i k = pk2_28_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_28_8_8_0.cutWeight 2) pk2_28_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_8_8_0_pointLimit_eq : pk2_28_8_8_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_8_0.cutWeight 2) (fun _ => pk2_28_8_8_0.initialMass) pk2_28_8_8_0_pointTab pk2_28_8_8_0_pointRun]; decide +kernel
theorem pk2_28_8_8_0_valid : pk2_28_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_8_8_0 W50 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_8_8_0

section Prof_pk2_29_0_0_0
def pk2_29_0_0_0 : Profile := ⟨HS294, ML572, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_29_0_0_0_seedTab (i : ℕ) : Mass := ML535.getD i (fun _ => 0)
private theorem pk2_29_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_0_0_0.cutWeight 0) i k = pk2_29_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_0_0_0.cutWeight 0) pk2_29_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_0_0_0_seedLimit_eq : pk2_29_0_0_0.seedLimit = (12557403211 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_0_0_0.cutWeight 0) pk2_29_0_0_0.history pk2_29_0_0_0_seedTab pk2_29_0_0_0_seedRun]; decide +kernel
private def pk2_29_0_0_0_pointTab (i : ℕ) : Mass := ML536.getD i (fun _ => 0)
private theorem pk2_29_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_0_0_0.cutWeight 2) i k = pk2_29_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_0_0_0.cutWeight 2) pk2_29_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_0_0_0_pointLimit_eq : pk2_29_0_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_0_0_0.cutWeight 2) (fun _ => pk2_29_0_0_0.initialMass) pk2_29_0_0_0_pointTab pk2_29_0_0_0_pointRun]; decide +kernel
theorem pk2_29_0_0_0_valid : pk2_29_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_0_0_0 W75 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_0_0_0

section Prof_pk2_29_12_0_0
def pk2_29_12_0_0 : Profile := ⟨HS295, ML573, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_29_12_0_0_seedTab (i : ℕ) : Mass := ML538.getD i (fun _ => 0)
private theorem pk2_29_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_0_0.cutWeight 0) i k = pk2_29_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_12_0_0.cutWeight 0) pk2_29_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_12_0_0_seedLimit_eq : pk2_29_12_0_0.seedLimit = (11105141417 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_0_0.cutWeight 0) pk2_29_12_0_0.history pk2_29_12_0_0_seedTab pk2_29_12_0_0_seedRun]; decide +kernel
private def pk2_29_12_0_0_pointTab (i : ℕ) : Mass := ML539.getD i (fun _ => 0)
private theorem pk2_29_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_0_0.cutWeight 2) i k = pk2_29_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_12_0_0.cutWeight 2) pk2_29_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_12_0_0_pointLimit_eq : pk2_29_12_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_0_0.cutWeight 2) (fun _ => pk2_29_12_0_0.initialMass) pk2_29_12_0_0_pointTab pk2_29_12_0_0_pointRun]; decide +kernel
theorem pk2_29_12_0_0_valid : pk2_29_12_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_12_0_0 W76 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_12_0_0

section Prof_pk2_29_12_4_0
def pk2_29_12_4_0 : Profile := ⟨HS296, ML574, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_29_12_4_0_seedTab (i : ℕ) : Mass := ML575.getD i (fun _ => 0)
private theorem pk2_29_12_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_4_0.cutWeight 0) i k = pk2_29_12_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_12_4_0.cutWeight 0) pk2_29_12_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_12_4_0_seedLimit_eq : pk2_29_12_4_0.seedLimit = (47093368903195 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_4_0.cutWeight 0) pk2_29_12_4_0.history pk2_29_12_4_0_seedTab pk2_29_12_4_0_seedRun]; decide +kernel
private def pk2_29_12_4_0_pointTab (i : ℕ) : Mass := ML576.getD i (fun _ => 0)
private theorem pk2_29_12_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_4_0.cutWeight 2) i k = pk2_29_12_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_12_4_0.cutWeight 2) pk2_29_12_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_12_4_0_pointLimit_eq : pk2_29_12_4_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_4_0.cutWeight 2) (fun _ => pk2_29_12_4_0.initialMass) pk2_29_12_4_0_pointTab pk2_29_12_4_0_pointRun]; decide +kernel
theorem pk2_29_12_4_0_valid : pk2_29_12_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_12_4_0 W74 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_12_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_12_4_0

section Prof_pk2_29_12_8_0
def pk2_29_12_8_0 : Profile := ⟨HS297, ML577, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_29_12_8_0_seedTab (i : ℕ) : Mass := ML578.getD i (fun _ => 0)
private theorem pk2_29_12_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_8_0.cutWeight 0) i k = pk2_29_12_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_12_8_0.cutWeight 0) pk2_29_12_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_12_8_0_seedLimit_eq : pk2_29_12_8_0.seedLimit = (11064384389 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_8_0.cutWeight 0) pk2_29_12_8_0.history pk2_29_12_8_0_seedTab pk2_29_12_8_0_seedRun]; decide +kernel
private def pk2_29_12_8_0_pointTab (i : ℕ) : Mass := ML579.getD i (fun _ => 0)
private theorem pk2_29_12_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_8_0.cutWeight 2) i k = pk2_29_12_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_12_8_0.cutWeight 2) pk2_29_12_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_12_8_0_pointLimit_eq : pk2_29_12_8_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_8_0.cutWeight 2) (fun _ => pk2_29_12_8_0.initialMass) pk2_29_12_8_0_pointTab pk2_29_12_8_0_pointRun]; decide +kernel
theorem pk2_29_12_8_0_valid : pk2_29_12_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_12_8_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_12_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_12_8_0

section Prof_pk2_29_13_12_0
def pk2_29_13_12_0 : Profile := ⟨HS298, ML580, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_29_13_12_0_seedTab (i : ℕ) : Mass := ML541.getD i (fun _ => 0)
private theorem pk2_29_13_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_12_0.cutWeight 0) i k = pk2_29_13_12_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_12_0.cutWeight 0) pk2_29_13_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_12_0_seedLimit_eq : pk2_29_13_12_0.seedLimit = (46581778884007 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_12_0.cutWeight 0) pk2_29_13_12_0.history pk2_29_13_12_0_seedTab pk2_29_13_12_0_seedRun]; decide +kernel
private def pk2_29_13_12_0_pointTab (i : ℕ) : Mass := ML542.getD i (fun _ => 0)
private theorem pk2_29_13_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_12_0.cutWeight 2) i k = pk2_29_13_12_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_12_0.cutWeight 2) pk2_29_13_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_12_0_pointLimit_eq : pk2_29_13_12_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_12_0.cutWeight 2) (fun _ => pk2_29_13_12_0.initialMass) pk2_29_13_12_0_pointTab pk2_29_13_12_0_pointRun]; decide +kernel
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
def pk2_29_13_13_0 : Profile := ⟨HS299, ML581, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_29_13_13_0_seedTab (i : ℕ) : Mass := ML541.getD i (fun _ => 0)
private theorem pk2_29_13_13_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_13_0.cutWeight 0) i k = pk2_29_13_13_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_13_0.cutWeight 0) pk2_29_13_13_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_13_0_seedLimit_eq : pk2_29_13_13_0.seedLimit = (46434642422107 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_13_0.cutWeight 0) pk2_29_13_13_0.history pk2_29_13_13_0_seedTab pk2_29_13_13_0_seedRun]; decide +kernel
private def pk2_29_13_13_0_pointTab (i : ℕ) : Mass := ML542.getD i (fun _ => 0)
private theorem pk2_29_13_13_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_13_0.cutWeight 2) i k = pk2_29_13_13_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_13_0.cutWeight 2) pk2_29_13_13_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_13_0_pointLimit_eq : pk2_29_13_13_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_13_0.cutWeight 2) (fun _ => pk2_29_13_13_0.initialMass) pk2_29_13_13_0_pointTab pk2_29_13_13_0_pointRun]; decide +kernel
theorem pk2_29_13_13_0_valid : pk2_29_13_13_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_13_13_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_13_13_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_13_13_0

section Prof_pk2_29_13_5_0
def pk2_29_13_5_0 : Profile := ⟨HS300, ML582, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_29_13_5_0_seedTab (i : ℕ) : Mass := ML575.getD i (fun _ => 0)
private theorem pk2_29_13_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_5_0.cutWeight 0) i k = pk2_29_13_5_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_5_0.cutWeight 0) pk2_29_13_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_5_0_seedLimit_eq : pk2_29_13_5_0.seedLimit = (46727861637151 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_5_0.cutWeight 0) pk2_29_13_5_0.history pk2_29_13_5_0_seedTab pk2_29_13_5_0_seedRun]; decide +kernel
private def pk2_29_13_5_0_pointTab (i : ℕ) : Mass := ML576.getD i (fun _ => 0)
private theorem pk2_29_13_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_5_0.cutWeight 2) i k = pk2_29_13_5_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_5_0.cutWeight 2) pk2_29_13_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_5_0_pointLimit_eq : pk2_29_13_5_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_5_0.cutWeight 2) (fun _ => pk2_29_13_5_0.initialMass) pk2_29_13_5_0_pointTab pk2_29_13_5_0_pointRun]; decide +kernel
theorem pk2_29_13_5_0_valid : pk2_29_13_5_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_13_5_0 W74 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_13_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_13_5_0

section Prof_pk2_29_13_8_0
def pk2_29_13_8_0 : Profile := ⟨HS301, ML583, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_29_13_8_0_seedTab (i : ℕ) : Mass := ML578.getD i (fun _ => 0)
private theorem pk2_29_13_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_8_0.cutWeight 0) i k = pk2_29_13_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_8_0.cutWeight 0) pk2_29_13_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_8_0_seedLimit_eq : pk2_29_13_8_0.seedLimit = (11021219573 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_8_0.cutWeight 0) pk2_29_13_8_0.history pk2_29_13_8_0_seedTab pk2_29_13_8_0_seedRun]; decide +kernel
private def pk2_29_13_8_0_pointTab (i : ℕ) : Mass := ML579.getD i (fun _ => 0)
private theorem pk2_29_13_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_8_0.cutWeight 2) i k = pk2_29_13_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_8_0.cutWeight 2) pk2_29_13_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_8_0_pointLimit_eq : pk2_29_13_8_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_8_0.cutWeight 2) (fun _ => pk2_29_13_8_0.initialMass) pk2_29_13_8_0_pointTab pk2_29_13_8_0_pointRun]; decide +kernel
theorem pk2_29_13_8_0_valid : pk2_29_13_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_13_8_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_13_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_13_8_0

section Prof_pk2_29_16_0_0
def pk2_29_16_0_0 : Profile := ⟨HS302, ML584, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_29_16_0_0_seedTab (i : ℕ) : Mass := ML544.getD i (fun _ => 0)
private theorem pk2_29_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_0_0.cutWeight 0) i k = pk2_29_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_16_0_0.cutWeight 0) pk2_29_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_16_0_0_seedLimit_eq : pk2_29_16_0_0.seedLimit = (12558346945 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_0_0.cutWeight 0) pk2_29_16_0_0.history pk2_29_16_0_0_seedTab pk2_29_16_0_0_seedRun]; decide +kernel
private def pk2_29_16_0_0_pointTab (i : ℕ) : Mass := ML545.getD i (fun _ => 0)
private theorem pk2_29_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_0_0.cutWeight 2) i k = pk2_29_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_16_0_0.cutWeight 2) pk2_29_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_16_0_0_pointLimit_eq : pk2_29_16_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_0_0.cutWeight 2) (fun _ => pk2_29_16_0_0.initialMass) pk2_29_16_0_0_pointTab pk2_29_16_0_0_pointRun]; decide +kernel
theorem pk2_29_16_0_0_valid : pk2_29_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_16_0_0 W77 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_16_0_0

section Prof_pk2_29_16_16_0
def pk2_29_16_16_0 : Profile := ⟨HS303, ML585, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_29_16_16_0_seedTab (i : ℕ) : Mass := ML586.getD i (fun _ => 0)
private theorem pk2_29_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_16_0.cutWeight 0) i k = pk2_29_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_16_16_0.cutWeight 0) pk2_29_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_16_16_0_seedLimit_eq : pk2_29_16_16_0.seedLimit = (12558812215 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_16_0.cutWeight 0) pk2_29_16_16_0.history pk2_29_16_16_0_seedTab pk2_29_16_16_0_seedRun]; decide +kernel
private def pk2_29_16_16_0_pointTab (i : ℕ) : Mass := ML587.getD i (fun _ => 0)
private theorem pk2_29_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_16_0.cutWeight 2) i k = pk2_29_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_16_16_0.cutWeight 2) pk2_29_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_16_16_0_pointLimit_eq : pk2_29_16_16_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_16_0.cutWeight 2) (fun _ => pk2_29_16_16_0.initialMass) pk2_29_16_16_0_pointTab pk2_29_16_16_0_pointRun]; decide +kernel
theorem pk2_29_16_16_0_valid : pk2_29_16_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_16_16_0 W77 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_16_16_0

section Prof_pk2_29_17_0_0
def pk2_29_17_0_0 : Profile := ⟨HS304, ML588, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_29_17_0_0_seedTab (i : ℕ) : Mass := ML544.getD i (fun _ => 0)
private theorem pk2_29_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_0_0.cutWeight 0) i k = pk2_29_17_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_17_0_0.cutWeight 0) pk2_29_17_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_17_0_0_seedLimit_eq : pk2_29_17_0_0.seedLimit = (12428852497 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_0_0.cutWeight 0) pk2_29_17_0_0.history pk2_29_17_0_0_seedTab pk2_29_17_0_0_seedRun]; decide +kernel
private def pk2_29_17_0_0_pointTab (i : ℕ) : Mass := ML545.getD i (fun _ => 0)
private theorem pk2_29_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_0_0.cutWeight 2) i k = pk2_29_17_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_17_0_0.cutWeight 2) pk2_29_17_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_17_0_0_pointLimit_eq : pk2_29_17_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_0_0.cutWeight 2) (fun _ => pk2_29_17_0_0.initialMass) pk2_29_17_0_0_pointTab pk2_29_17_0_0_pointRun]; decide +kernel
theorem pk2_29_17_0_0_valid : pk2_29_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_17_0_0 W77 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_17_0_0

section Prof_pk2_29_17_16_0
def pk2_29_17_16_0 : Profile := ⟨HS305, ML589, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_29_17_16_0_seedTab (i : ℕ) : Mass := ML586.getD i (fun _ => 0)
private theorem pk2_29_17_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_16_0.cutWeight 0) i k = pk2_29_17_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_17_16_0.cutWeight 0) pk2_29_17_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_17_16_0_seedLimit_eq : pk2_29_17_16_0.seedLimit = (12429317767 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_16_0.cutWeight 0) pk2_29_17_16_0.history pk2_29_17_16_0_seedTab pk2_29_17_16_0_seedRun]; decide +kernel
private def pk2_29_17_16_0_pointTab (i : ℕ) : Mass := ML587.getD i (fun _ => 0)
private theorem pk2_29_17_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_16_0.cutWeight 2) i k = pk2_29_17_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_17_16_0.cutWeight 2) pk2_29_17_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_17_16_0_pointLimit_eq : pk2_29_17_16_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_16_0.cutWeight 2) (fun _ => pk2_29_17_16_0.initialMass) pk2_29_17_16_0_pointTab pk2_29_17_16_0_pointRun]; decide +kernel
theorem pk2_29_17_16_0_valid : pk2_29_17_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_17_16_0 W77 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_17_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_17_16_0

section Prof_pk2_29_17_1_0
def pk2_29_17_1_0 : Profile := ⟨HS306, ML590, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_29_17_1_0_seedTab (i : ℕ) : Mass := ML544.getD i (fun _ => 0)
private theorem pk2_29_17_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_1_0.cutWeight 0) i k = pk2_29_17_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_17_1_0.cutWeight 0) pk2_29_17_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_17_1_0_seedLimit_eq : pk2_29_17_1_0.seedLimit = (12341600197 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_1_0.cutWeight 0) pk2_29_17_1_0.history pk2_29_17_1_0_seedTab pk2_29_17_1_0_seedRun]; decide +kernel
private def pk2_29_17_1_0_pointTab (i : ℕ) : Mass := ML545.getD i (fun _ => 0)
private theorem pk2_29_17_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_1_0.cutWeight 2) i k = pk2_29_17_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_17_1_0.cutWeight 2) pk2_29_17_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_17_1_0_pointLimit_eq : pk2_29_17_1_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_1_0.cutWeight 2) (fun _ => pk2_29_17_1_0.initialMass) pk2_29_17_1_0_pointTab pk2_29_17_1_0_pointRun]; decide +kernel
theorem pk2_29_17_1_0_valid : pk2_29_17_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_17_1_0 W77 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_17_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_17_1_0

section Prof_pk2_29_1_0_0
def pk2_29_1_0_0 : Profile := ⟨HS307, ML591, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_29_1_0_0_seedTab (i : ℕ) : Mass := ML535.getD i (fun _ => 0)
private theorem pk2_29_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_0_0.cutWeight 0) i k = pk2_29_1_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_1_0_0.cutWeight 0) pk2_29_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_1_0_0_seedLimit_eq : pk2_29_1_0_0.seedLimit = (12427908763 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_0_0.cutWeight 0) pk2_29_1_0_0.history pk2_29_1_0_0_seedTab pk2_29_1_0_0_seedRun]; decide +kernel
private def pk2_29_1_0_0_pointTab (i : ℕ) : Mass := ML536.getD i (fun _ => 0)
private theorem pk2_29_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_0_0.cutWeight 2) i k = pk2_29_1_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_1_0_0.cutWeight 2) pk2_29_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_1_0_0_pointLimit_eq : pk2_29_1_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_0_0.cutWeight 2) (fun _ => pk2_29_1_0_0.initialMass) pk2_29_1_0_0_pointTab pk2_29_1_0_0_pointRun]; decide +kernel
theorem pk2_29_1_0_0_valid : pk2_29_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_1_0_0 W75 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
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

private def quote90 (z x y q t f n : Nat) (v w : List (Nat × Nat)) : Ticket :=
  ⟨z,x,y,q,t,f,n,v.map Prod.fst,v.map Prod.snd,w.map Prod.fst,w.map Prod.snd⟩
private def vx0:Vec:=![0,0,0,0]
private def vx1:Vec:=![5000000000000,1490000000000,0,0]
private def vx2:Vec:=![1084449304248,96917869424,19167021195,511242020]
private def vx3:Vec:=![2920077379647,133719825844,25025492395,385188738]
private def vx4:Vec:=![2100982432599,120120187074,22681078415,428171374]
private def vx5:Vec:=![1084449304248,96917869424,19167021036,511240987]
private def vx6:Vec:=![1274378048633,64777183808,9030107129,236839137]
private def vx7:Vec:=![343931239283,40709889848,5378091280,350476357]
private def vx8:Vec:=![2100982432599,120120187074,22681077790,428172121]
private def vx9:Vec:=![2041572150103,78686179438,11466561500,181672945]
private def vx10:Vec:=![1084449304250,96917869424,19167020993,511240894]
private def vx11:Vec:=![1084449338232,96917869424,19167021270,511240894]
private def vx12:Vec:=![1084449304248,96917869424,19167021067,511240894]
private def vx13:Vec:=![1084449304247,96917869424,19167020992,511240894]
private def vx14:Vec:=![0,0,0,1688140894]
private def vx15:Vec:=![2100982432599,120120187074,22681077806,428172121]
private def vx16:Vec:=![1608657269209,110083855006,21087696924,462457300]
private def vx17:Vec:=![585363813149,51513487354,11046669243,249721356]
private def vx18:Vec:=![1084449304248,96917869424,19167021194,511242021]
private def vx19:Vec:=![2100982432599,120120187074,22681078041,428172470]
private def vx20:Vec:=![1608657345969,110083855006,21087697273,462457575]
private def vx21:Vec:=![2100982539383,120120187074,22681078244,428171946]
private def vx22:Vec:=![1608657269208,110083855006,21087696924,462457300]
private def vx23:Vec:=![819854348243,54481825271,7374171184,283150308]
private def vx24:Vec:=![1608657345969,110083855006,21087697102,462456684]
private def vx25:Vec:=![1084449304250,96917869424,19167020954,511241266]
private def vx26:Vec:=![1084449304250,96917869424,19167020954,511241664]
private def vx27:Vec:=![0,361068772691,0,0]
private def vx28:Vec:=![2920077246690,133719825844,25025492540,385188054]
private def vx29:Vec:=![2920077234070,133719825844,25025492849,385188193]
private def vx30:Vec:=![2920077234070,133719825844,25025492849,385189141]
private def vx31:Vec:=![2920077234070,133719825844,25025492850,385189141]
private def vx32:Vec:=![179759210212,7773885989,3942132359,0]
private def vx33:Vec:=![2100982432597,120120187074,22681078415,428171374]
private def vx34:Vec:=![2100982558884,120120187074,22681078008,428171391]
private def vx35:Vec:=![1084449304248,96917869424,19167021099,511241399]
private def vx36:Vec:=![2100982558884,120120187074,22681078007,428171391]
private def vx37:Vec:=![1608657269209,110083855006,21087696757,462457113]
private def vx38:Vec:=![2100982432597,120120187074,22681078012,428171374]
private def vx39:Vec:=![2100982432598,120120187074,22681078012,428171374]
private def vx40:Vec:=![24615451164691,0,0,0]
private def vx41:Vec:=![585363808968,51513329367,11046669198,249721381]
private def vx42:Vec:=![24732343923641,0,0,0]
private def vx43:Vec:=![1608657269208,110083941814,21087696929,462457622]
private def vx44:Vec:=![2920077246689,133719825844,25025492463,385188054]
private def vx45:Vec:=![585363808968,51513487353,11046669224,249721862]
private def vx46:Vec:=![0,0,0,1292328533]
private def vx47:Vec:=![585363824751,51513496084,11046669678,249721296]
private def vx48:Vec:=![0,0,0,2271037592]
private def vx49:Vec:=![179759210212,153652191553,3942132359,0]
private def vx50:Vec:=![585363813086,51513496085,11046669256,249721292]
private def vx51:Vec:=![1608657269209,110083855006,21087696757,462457367]
private def vx52:Vec:=![343931239282,40709889848,5378091280,350476357]
private def vx53:Vec:=![0,15075345559,7588887604,0]
private def vx54:Vec:=![3370576572068,133719825844,25025492395,385188054]
private def vx55:Vec:=![2920077313868,133719825844,25025492481,385188434]
private def vx56:Vec:=![0,0,0,5275]
private def vx57:Vec:=![17700784218660,0,0,0]
private def vx58:Vec:=![0,377166625382,1703219087,0]
private def vx59:Vec:=![24830758742340,264661888331,0,0]
private def vx60:Vec:=![635935335966,51513242366,12004901500,249721137]
private def vx61:Vec:=![2100982432599,120120187074,22681077811,428172121]
private def vx62:Vec:=![2215789662099,120120187074,22681077806,428172121]
private def vx63:Vec:=![24124151304235,222022960914,0,0]
private def vx64:Vec:=![1836142588247,96917869424,19222675278,511240894]
private def vx65:Vec:=![15955587327360,390113521440,23616880425,0]
private def vx66:Vec:=![2100982432600,120120187074,22681077790,428171521]
private def vx67:Vec:=![0,0,0,1572034737]
private def vx68:Vec:=![32096558840,4100793499,1886679773,0]
private def vx69:Vec:=![1323144806247,96917869424,19167021195,511242020]
private def vx70:Vec:=![2223130164500,152700245494,41068157612,423413355]
private def vx71:Vec:=![1351720515247,96917869424,19167021195,511242020]
private def vx72:Vec:=![585363810839,51513487353,11046669345,249721297]
private def vx73:Vec:=![2215789662099,120120187074,22681078415,428171374]
private def vx74:Vec:=![0,145878305565,0,1688140894]
private def rt0:Nat×Nat:=(170456489,1529432)
private def rt1:Nat×Nat:=(202924386,1260521)
private def rt2:Nat×Nat:=(146945252,1797921)
private def rt3:Nat×Nat:=(119374000,2253529)
private def rt4:Nat×Nat:=(131713000,2027301)
private def rt5:Nat×Nat:=(100879000,2690737)
private def rt6:Nat×Nat:=(129133709,2066143)
private def rt7:Nat×Nat:=(250671290,990891)
private def rt8:Nat×Nat:=(110987800,2433978)
private def rt9:Nat×Nat:=(61343716,4508640)
private def rt10:Nat×Nat:=(105667150,2560839)
private def rt11:Nat×Nat:=(118490570,2270491)
private def rt12:Nat×Nat:=(48510778,5738570)
private def rt13:Nat×Nat:=(86446050,3158930)
private def rt14:Nat×Nat:=(75148287,3654658)
private def rt15:Nat×Nat:=(115173309,2334183)
private def rt16:Nat×Nat:=(129587591,2059308)
private def rt17:Nat×Nat:=(96951714,2804582)
private def rt18:Nat×Nat:=(49497555,5621426)
private def rt19:Nat×Nat:=(64376210,4291551)
private def rt20:Nat×Nat:=(61487852,4497245)
private def rt21:Nat×Nat:=(103864726,2604186)
private def rt22:Nat×Nat:=(55343022,5010828)
private def rt23:Nat×Nat:=(69359666,3971707)
private def rt24:Nat×Nat:=(155349796,1701945)
private def rt25:Nat×Nat:=(56279097,4928248)
private def rt26:Nat×Nat:=(67188489,4106848)
private def rt27:Nat×Nat:=(103936890,2602094)
private def rt28:Nat×Nat:=(131280914,2033808)
private def rt29:Nat×Nat:=(94698056,2869912)
private def rt30:Nat×Nat:=(55090460,5035549)
private def rt31:Nat×Nat:=(85050751,3215836)
private def rt32:Nat×Nat:=(80504319,3401260)
private def rt33:Nat×Nat:=(45278992,6157622)
private def rt34:Nat×Nat:=(47169337,5905766)
private def rt35:Nat×Nat:=(115880741,2320600)
private def rt36:Nat×Nat:=(119429695,2252460)
private def rt37:Nat×Nat:=(108242860,2499426)
private def rt38:Nat×Nat:=(110517393,2445194)
private def rt39:Nat×Nat:=(327800896,719879)
private def rt40:Nat×Nat:=(140122065,1900671)
private def rt41:Nat×Nat:=(70061033,3929597)
private def rt42:Nat×Nat:=(189589031,1370969)
private def rt43:Nat×Nat:=(120836510,2225449)
private def rt44:Nat×Nat:=(107809332,2509763)
private def rt45:Nat×Nat:=(135832674,1965264)
private def rt46:Nat×Nat:=(114118583,2359331)
private def rt47:Nat×Nat:=(96773197,2809757)
private def rt48:Nat×Nat:=(120896593,2224295)
private def rt49:Nat×Nat:=(42192205,6615745)
private def rt50:Nat×Nat:=(118711525,2266249)
private def rt51:Nat×Nat:=(171407430,1521556)
private def rt52:Nat×Nat:=(144975611,1827582)
private def rt53:Nat×Nat:=(113477671,2374612)
private def rt54:Nat×Nat:=(127486174,2097775)
private def rt55:Nat×Nat:=(119167928,2257486)
private def rt56:Nat×Nat:=(144436227,1835704)
private def rt57:Nat×Nat:=(56715303,4889766)
private def rt58:Nat×Nat:=(114234265,2356572)
private def rt59:Nat×Nat:=(128522965,2077869)
private def rt60:Nat×Nat:=(46163630,6036390)
private def rt61:Nat×Nat:=(123889376,2166834)
private def rt62:Nat×Nat:=(116888423,2301252)
private def rt63:Nat×Nat:=(127205141,2103171)
private def rt64:Nat×Nat:=(47792514,5824826)
private def rt65:Nat×Nat:=(125797078,2130206)
private def rt66:Nat×Nat:=(114118759,2359326)
private def rt67:Nat×Nat:=(234534827,1082015)
private def rt68:Nat×Nat:=(89431776,3052311)
private def rt69:Nat×Nat:=(110808894,2438244)
private def rt70:Nat×Nat:=(107347440,2520776)
private def rt71:Nat×Nat:=(123573380,2172901)
private def rt72:Nat×Nat:=(111933515,2411429)
private def rt73:Nat×Nat:=(126889145,2109238)
private def rt74:Nat×Nat:=(45597945,6112473)
private def rt75:Nat×Nat:=(86012098,3176629)
private def rt76:Nat×Nat:=(132277775,2018797)
private def rt77:Nat×Nat:=(107953076,2506336)
private def rt78:Nat×Nat:=(108220118,2499969)
private def rt79:Nat×Nat:=(124170409,2161438)
private def rt80:Nat×Nat:=(118754111,2265431)
private def rt81:Nat×Nat:=(136110724,1961077)
private def rt82:Nat×Nat:=(55404429,5005411)
private def rt83:Nat×Nat:=(131786450,2026195)
private def rt84:Nat×Nat:=(242387251,1037672)
private def rt85:Nat×Nat:=(107416810,2519122)
private def rt86:Nat×Nat:=(132200786,2019956)
private def rt87:Nat×Nat:=(132102446,2021437)
private def rt88:Nat×Nat:=(85827269,3184167)
private def rt89:Nat×Nat:=(113935509,2363696)
private def rt90:Nat×Nat:=(77866847,3525702)
private def rt91:Nat×Nat:=(85269659,3206908)
private def rt92:Nat×Nat:=(75945505,3616842)
private def rt93:Nat×Nat:=(90390503,3019106)
private def rt94:Nat×Nat:=(62865044,4397937)
private def rt95:Nat×Nat:=(120786666,2226406)
private def rt96:Nat×Nat:=(58375516,4743302)
private def rt97:Nat×Nat:=(120771639,2226695)
private def rt98:Nat×Nat:=(114058500,2360763)
private def rt99:Nat×Nat:=(108065610,2503653)
private def rt100:Nat×Nat:=(124064705,2163468)
private def rt101:Nat×Nat:=(90314766,3021729)
private def rt102:Nat×Nat:=(176886977,1476172)
private def rt103:Nat×Nat:=(113516095,2373696)
private def rt104:Nat×Nat:=(128031640,2087302)
private def rt105:Nat×Nat:=(137542915,1939510)
private def rt106:Nat×Nat:=(114058676,2360759)
private def rt107:Nat×Nat:=(82479151,3320718)
private def rt108:Nat×Nat:=(216044245,1186432)
private def rt109:Nat×Nat:=(44400114,6282030)
private def rt110:Nat×Nat:=(44175398,6313839)
private def rt111:Nat×Nat:=(85455699,3199321)
private def rt112:Nat×Nat:=(48639013,5723347)
private def rt113:Nat×Nat:=(206802805,1238619)
private def rt114:Nat×Nat:=(98974225,2745953)
private def rt115:Nat×Nat:=(119625952,2248692)
private def rt116:Nat×Nat:=(42575870,6556766)
private def rt117:Nat×Nat:=(84830077,3224837)
private def rt118:Nat×Nat:=(162196031,1623763)
private def rt119:Nat×Nat:=(260701977,955646)
private def rt120:Nat×Nat:=(192921777,1343366)
private def rt121:Nat×Nat:=(152563013,1733769)
private def rt122:Nat×Nat:=(114388773,2352888)
private def rt123:Nat×Nat:=(128628669,2075839)
private def rt124:Nat×Nat:=(128553391,2077285)
private def rt125:Nat×Nat:=(129439579,2061537)
private def rt126:Nat×Nat:=(166399867,1575757)
private def rt127:Nat×Nat:=(47250297,5895251)
private def rt128:Nat×Nat:=(54626596,5080954)
private def rt129:Nat×Nat:=(57022588,4862657)
private def rt130:Nat×Nat:=(114838128,2342174)
private def rt131:Nat×Nat:=(118853219,2263528)
private def rt132:Nat×Nat:=(55240629,5020851)
private def rt133:Nat×Nat:=(50718999,5482661)
private def rt134:Nat×Nat:=(123987716,2164946)
private def rt135:Nat×Nat:=(113977987,2362683)
private def rt136:Nat×Nat:=(128347636,2081235)
private def rt137:Nat×Nat:=(79262130,3459516)
private def rt138:Nat×Nat:=(74715698,3675506)
private def rt139:Nat×Nat:=(111933691,2411425)
private def rt140:Nat×Nat:=(108677765,2489057)
private def rt141:Nat×Nat:=(137512115,1939974)
private def rt142:Nat×Nat:=(50134267,5545839)
private def rt143:Nat×Nat:=(41068794,6802681)
private def rt144:Nat×Nat:=(47387367,5877448)
private def rt145:Nat×Nat:=(61187795,4520967)
private def rt146:Nat×Nat:=(113884811,2364904)
private def rt147:Nat×Nat:=(127380470,2099805)
private def rt148:Nat×Nat:=(200115478,1283785)
private def rt149:Nat×Nat:=(42064572,6636983)
private def rt150:Nat×Nat:=(48383145,5753722)
private def rt151:Nat×Nat:=(127303481,2101283)
private def rt152:Nat×Nat:=(169744416,1537564)
private def rt153:Nat×Nat:=(73524424,3740536)
private def rt154:Nat×Nat:=(70225614,3920612)
private def rt155:Nat×Nat:=(162464168,1620701)
private def rt156:Nat×Nat:=(112498308,2397963)
private def rt157:Nat×Nat:=(45305498,6153870)
private def rt158:Nat×Nat:=(119250878,2255893)
private def rt159:Nat×Nat:=(161935556,1626738)
private def rt160:Nat×Nat:=(152033214,1739819)
private def rt161:Nat×Nat:=(134003331,1992812)
private def rt162:Nat×Nat:=(94136084,2889376)
private def rt163:Nat×Nat:=(111101811,2431260)
private def rt164:Nat×Nat:=(108540520,2492329)
private def rt165:Nat×Nat:=(139711414,1906855)
private def rt166:Nat×Nat:=(107497990,2517186)
private def rt167:Nat×Nat:=(123676377,2170923)
private def rt168:Nat×Nat:=(101121183,2683717)
private def rt169:Nat×Nat:=(112697047,2393224)
private def rt170:Nat×Nat:=(126992142,2107261)
private def rt171:Nat×Nat:=(159090413,1659228)
private def rt172:Nat×Nat:=(119475057,2251589)
private def rt173:Nat×Nat:=(182263437,1431643)
private def rt174:Nat×Nat:=(125897133,2128285)
private def rt175:Nat×Nat:=(142547411,1864148)
private def rt176:Nat×Nat:=(136151760,1960459)
private def rt177:Nat×Nat:=(220310519,1162340)
private def rt178:Nat×Nat:=(230767477,1103289)
private def rt179:Nat×Nat:=(131889447,2024644)
private def rt180:Nat×Nat:=(227243238,1123191)
private def rt181:Nat×Nat:=(65656774,4202187)
private def rt182:Nat×Nat:=(60583424,4568748)
private def rt183:Nat×Nat:=(45062886,6188212)
private def rt184:Nat×Nat:=(85802821,3185164)
private def rt185:Nat×Nat:=(69798756,3944377)
private def rt186:Nat×Nat:=(57550930,4816047)
private def rt187:Nat×Nat:=(44673180,6243376)
private def rt188:Nat×Nat:=(85650396,3191380)
private def rt189:Nat×Nat:=(64159409,4306814)
private def rt190:Nat×Nat:=(127291922,2101505)
private def rt191:Nat×Nat:=(62190866,4445399)
private def rt192:Nat×Nat:=(86967603,3137659)
private def rt193:Nat×Nat:=(154200159,1715073)
private def rt194:Nat×Nat:=(131753181,2026696)
private def rt195:Nat×Nat:=(111933707,2411425)
private def rt196:Nat×Nat:=(105131842,2573603)
private def rt197:Nat×Nat:=(93809910,2900673)
private def rt198:Nat×Nat:=(96084443,2829723)
private def rt199:Nat×Nat:=(287649271,860961)
private def rt200:Nat×Nat:=(231334608,1100087)
private def rt201:Nat×Nat:=(128363578,2080929)
private def rt202:Nat×Nat:=(103963963,2601449)
private def rt203:Nat×Nat:=(113666645,2370106)
private def rt204:Nat×Nat:=(128134637,2085325)
private def rt205:Nat×Nat:=(99034360,2744210)
private def rt206:Nat×Nat:=(106286850,2546064)
private def rt207:Nat×Nat:=(89417759,3052797)
private def rt208:Nat×Nat:=(120713327,2227814)
private def rt209:Nat×Nat:=(122545421,2192638)
private def rt210:Nat×Nat:=(63207608,4373821)
private def rt211:Nat×Nat:=(64276688,4298557)
private def rt212:Nat×Nat:=(171743910,1518769)
private def rt213:Nat×Nat:=(54121413,5130402)
private def rt214:Nat×Nat:=(76005755,3613984)
private def rt215:Nat×Nat:=(89152671,3061978)
private def rt216:Nat×Nat:=(76736362,3579327)
private def rt217:Nat×Nat:=(114358110,2353619)
private def rt218:Nat×Nat:=(224412996,1139173)
private def rt219:Nat×Nat:=(108189455,2500700)
private def rt220:Nat×Nat:=(162039792,1625547)
private def rt221:Nat×Nat:=(114008848,2361947)
private def rt222:Nat×Nat:=(114118775,2359326)
private def rt223:Nat×Nat:=(114008832,2361947)
private def rt224:Nat×Nat:=(107134233,2525860)
private def rt225:Nat×Nat:=(55258679,5019084)
private def rt226:Nat×Nat:=(117226889,2294754)
private def rt227:Nat×Nat:=(162850891,1616285)
private def rt228:Nat×Nat:=(43097224,6476620)
private def rt229:Nat×Nat:=(85033994,3216520)
private def rt230:Nat×Nat:=(162110635,1624738)
private def rt231:Nat×Nat:=(126877003,2109471)
private def rt232:Nat×Nat:=(137315032,1942941)
private def rt233:Nat×Nat:=(244324513,1026732)
private def rt234:Nat×Nat:=(113935317,2363700)
private def rt235:Nat×Nat:=(43817006,6365971)
private def rt236:Nat×Nat:=(86719329,3147785)
private def rt237:Nat×Nat:=(46839081,5948661)
private def rt238:Nat×Nat:=(87901350,3105318)
private def rt239:Nat×Nat:=(120629104,2229431)
private def rt240:Nat×Nat:=(132383479,2017205)
private def rt241:Nat×Nat:=(104929328,2578431)
private def rt242:Nat×Nat:=(171829305,1518062)
private def rt243:Nat×Nat:=(198233575,1299372)
private def rt244:Nat×Nat:=(120005602,2241402)
private def rt245:Nat×Nat:=(139838443,1904942)
private def rt246:Nat×Nat:=(186502644,1396532)
private def rt247:Nat×Nat:=(147048846,1796738)
private def rt248:Nat×Nat:=(100440834,2703439)
private def rt249:Nat×Nat:=(140451243,1895714)
private def rt250:Nat×Nat:=(124212219,2160635)
private def rt251:Nat×Nat:=(51805666,5365249)
private def rt252:Nat×Nat:=(126170088,2123044)
private def rt253:Nat×Nat:=(61557684,4491724)
private def rt254:Nat×Nat:=(60496322,4575634)
private def rt255:Nat×Nat:=(120427683,2233298)
private def rt256:Nat×Nat:=(126093585,2124513)
private def rt257:Nat×Nat:=(72267781,3809134)
private def rt258:Nat×Nat:=(59209131,4677398)
private def rt259:Nat×Nat:=(97416175,2791119)
private def rt260:Nat×Nat:=(119173417,2257380)
private def rt261:Nat×Nat:=(80634411,3395954)
private def rt262:Nat×Nat:=(97136963,2799212)
private def rt263:Nat×Nat:=(96699858,2811883)
private def rt264:Nat×Nat:=(48327573,5760319)
private def rt265:Nat×Nat:=(127205434,2103166)
private def rt266:Nat×Nat:=(87216685,3129032)
private def rt267:Nat×Nat:=(90586843,3012305)
private def rt268:Nat×Nat:=(154963273,1706359)
private def rt269:Nat×Nat:=(85847969,3183322)
private def rt270:Nat×Nat:=(74816299,3670406)
private def rt271:Nat×Nat:=(91944442,2965284)
private def rt272:Nat×Nat:=(83222879,3290385)
private def rt273:Nat×Nat:=(90625691,3010960)
private def rt274:Nat×Nat:=(165755826,1583112)
private def rt275:Nat×Nat:=(81301537,3368746)
private def rt276:Nat×Nat:=(112697223,2393220)
private def rt277:Nat×Nat:=(113935493,2363696)
private def rt278:Nat×Nat:=(82405813,3323709)
private def rt279:Nat×Nat:=(114846420,2341977)
private def rt280:Nat×Nat:=(144075350,1841139)
private def rt281:Nat×Nat:=(51798125,5366064)
private def rt282:Nat×Nat:=(124618127,2152842)
private def rt283:Nat×Nat:=(45914316,6068771)
private def rt284:Nat×Nat:=(87539648,3117846)
private def rt285:Nat×Nat:=(146531838,1804147)
private def rt286:Nat×Nat:=(56827661,4879854)
private def rt287:Nat×Nat:=(221500971,1155618)
private def rt288:Nat×Nat:=(109528125,2468782)
private def rt289:Nat×Nat:=(42441075,6577487)
private def rt290:Nat×Nat:=(46905026,5940096)
private def rt291:Nat×Nat:=(123461076,2175057)
private def rt292:Nat×Nat:=(47515602,5860792)
private def rt293:Nat×Nat:=(84872372,3223112)
private def rt294:Nat×Nat:=(62851653,4398880)
private def rt295:Nat×Nat:=(129948961,2053866)
private def rt296:Nat×Nat:=(202458650,1264378)
private def rt297:Nat×Nat:=(142455724,1865528)
private def rt298:Nat×Nat:=(131753062,2026698)
private def rt299:Nat×Nat:=(43728430,6379588)
private def rt300:Nat×Nat:=(45416534,6138152)
private def rt301:Nat×Nat:=(87344951,3124589)
private def rt302:Nat×Nat:=(48511380,5738498)
private def rt303:Nat×Nat:=(91003811,2997863)
private def rt304:Nat×Nat:=(119061543,2259528)
private def rt305:Nat×Nat:=(45826852,6080131)
private def rt306:Nat×Nat:=(120623159,2229545)
private def rt307:Nat×Nat:=(154462743,1712075)
private def rt308:Nat×Nat:=(120998558,2222338)
private def rt309:Nat×Nat:=(144943208,1828070)
private def rt310:Nat×Nat:=(171305305,1522402)
private def rt311:Nat×Nat:=(149144842,1772803)
private def rt312:Nat×Nat:=(160175614,1646836)
private def rt313:Nat×Nat:=(79216054,3461702)
private def rt314:Nat×Nat:=(168723687,1549220)
private def rt315:Nat×Nat:=(80404011,3405351)
private def rt316:Nat×Nat:=(109349242,2473047)
private def rt317:Nat×Nat:=(117354555,2292303)
private def rt318:Nat×Nat:=(187979436,1384301)
private def rt319:Nat×Nat:=(148774638,1777031)
private def rt320:Nat×Nat:=(46304022,6018155)
private def rt321:Nat×Nat:=(87692073,3112567)
private def rt322:Nat×Nat:=(114008656,2361952)
private def rt323:Nat×Nat:=(95670800,2841714)
private def rt324:Nat×Nat:=(181245478,1440074)
private def rt325:Nat×Nat:=(204160991,1253538)
private def rt326:Nat×Nat:=(237707199,1064100)
private def rt327:Nat×Nat:=(149030069,1774114)
private def rt328:Nat×Nat:=(152161672,1738352)
private def rt329:Nat×Nat:=(166340010,1576441)
private def rt330:Nat×Nat:=(160763393,1640123)
private def rt331:Nat×Nat:=(134034250,1992346)
private def rt332:Nat×Nat:=(95461588,2847779)
private def rt333:Nat×Nat:=(134593536,1983924)
private def rt334:Nat×Nat:=(179488629,1454625)
private def rt335:Nat×Nat:=(173777242,1501928)
private def rt336:Nat×Nat:=(112697239,2393220)
private def rt337:Nat×Nat:=(236336051,1071843)
private def rt338:Nat×Nat:=(171654514,1519510)
private def rt339:Nat×Nat:=(194110451,1333521)
private def rt340:Nat×Nat:=(108620962,2490411)
private def rt341:Nat×Nat:=(93425685,2913981)
private def rt342:Nat×Nat:=(156936272,1683828)
private def rt343:Nat×Nat:=(132691560,2012565)
private def rt344:Nat×Nat:=(111452771,2422892)
private def rt345:Nat×Nat:=(48187954,5776893)
private def rt346:Nat×Nat:=(200511376,1280507)
private def rt347:Nat×Nat:=(241781641,1041092)
private def rt348:Nat×Nat:=(115299844,2331753)
private def rt349:Nat×Nat:=(129251964,2064362)
private def rt350:Nat×Nat:=(115591236,2326158)
private def rt351:Nat×Nat:=(130220147,2049782)
private def rt352:Nat×Nat:=(114576045,2348423)
private def rt353:Nat×Nat:=(128756788,2073379)
private def rt354:Nat×Nat:=(98853238,2749461)
private def rt355:Nat×Nat:=(108535777,2492442)
private def rt356:Nat×Nat:=(153472723,1723380)
private def rt357:Nat×Nat:=(101127771,2683526)
private def rt358:Nat×Nat:=(110810310,2438210)
private def rt359:Nat×Nat:=(130219193,2049796)
private def rt360:Nat×Nat:=(147763060,1788582)
private def rt361:Nat×Nat:=(140756686,1891114)
private def rt362:Nat×Nat:=(89621676,3045734)
private def rt363:Nat×Nat:=(203153523,1259227)
private def rt364:Nat×Nat:=(127434362,2098770)
private def rt365:Nat×Nat:=(65729272,4197674)
private def rt366:Nat×Nat:=(51482601,5400156)
private def rt367:Nat×Nat:=(135509943,1970124)
private def rt368:Nat×Nat:=(56383406,4919046)
private def rt369:Nat×Nat:=(48976093,5683330)
private def rt370:Nat×Nat:=(128912435,2070391)
private def rt371:Nat×Nat:=(122966995,2184544)
private def rt372:Nat×Nat:=(131662108,2028068)
private def rt373:Nat×Nat:=(108026309,2504590)
private def rt374:Nat×Nat:=(126711930,2112641)
private def rt375:Nat×Nat:=(162536195,1619879)
private def rt376:Nat×Nat:=(153768714,1720000)
private def rt377:Nat×Nat:=(153432749,1723837)
private def rt378:Nat×Nat:=(153228448,1726170)
private def rt379:Nat×Nat:=(193307508,1340172)
private def rt380:Nat×Nat:=(124977489,2145942)
private def rt381:Nat×Nat:=(55423060,5003767)
private def rt382:Nat×Nat:=(114212506,2357091)
private def rt383:Nat×Nat:=(115519293,2327540)
private def rt384:Nat×Nat:=(88129698,3097409)
private def rt385:Nat×Nat:=(108519925,2492820)
private def rt386:Nat×Nat:=(124375518,2157500)
private def rt387:Nat×Nat:=(108604995,2490792)
private def rt388:Nat×Nat:=(124433717,2156383)
private def rt389:Nat×Nat:=(211733730,1210774)
private def rt390:Nat×Nat:=(190111395,1366643)
private def rt391:Nat×Nat:=(143249064,1853582)
private def rt392:Nat×Nat:=(118862075,2263358)
private def rt393:Nat×Nat:=(151064608,1750880)
private def rt394:Nat×Nat:=(101113627,2683936)
private def rt395:Nat×Nat:=(115517897,2327566)
private def rt396:Nat×Nat:=(153582205,1722130)
private def rt397:Nat×Nat:=(128403688,2080159)
private def rt398:Nat×Nat:=(201494248,1272366)
private def rt399:Nat×Nat:=(129325491,2063255)
private def rt400:Nat×Nat:=(44338360,6290771)
private def rt401:Nat×Nat:=(86923246,3139468)
private def rt402:Nat×Nat:=(106675962,2536786)
private def rt403:Nat×Nat:=(133006774,2007819)
private def rt404:Nat×Nat:=(133974957,1993239)
private def rt405:Nat×Nat:=(133498935,2000407)
private def rt406:Nat×Nat:=(68687674,4013534)
private def rt407:Nat×Nat:=(132511598,2015276)
private def rt408:Nat×Nat:=(176993870,1475287)
private def rt409:Nat×Nat:=(218081742,1174926)
private def rt410:Nat×Nat:=(163494967,1608930)
private def rt411:Nat×Nat:=(127691283,2093837)
private def rt412:Nat×Nat:=(114162929,2358273)
private def rt413:Nat×Nat:=(128736085,2073777)
private def rt414:Nat×Nat:=(117508422,2289348)
private def rt415:Nat×Nat:=(129524247,2060262)
private def rt416:Nat×Nat:=(127749482,2092720)
private def rt417:Nat×Nat:=(114341321,2354020)
private def rt418:Nat×Nat:=(128596205,2076463)
private def rt419:Nat×Nat:=(98196483,2768499)
private def rt420:Nat×Nat:=(120268115,2236362)
private def rt421:Nat×Nat:=(132650929,2013177)
private def rt422:Nat×Nat:=(115981485,2318666)
private def rt423:Nat×Nat:=(191832705,1352386)
private def rt424:Nat×Nat:=(166202740,1578008)
private def rt425:Nat×Nat:=(120940939,2223444)
private def rt426:Nat×Nat:=(132733323,2011937)
private def rt427:Nat×Nat:=(152377705,1735885)
private def rt428:Nat×Nat:=(113543247,2373048)
private def rt429:Nat×Nat:=(170464090,1529369)
private def rt430:Nat×Nat:=(110265033,2451211)
private def rt431:Nat×Nat:=(65657812,4202122)
private def rt432:Nat×Nat:=(137438679,1941079)
private def rt433:Nat×Nat:=(90599780,3011857)
private def rt434:Nat×Nat:=(150577643,1756441)
private def rt435:Nat×Nat:=(141502302,1879886)
private def rt436:Nat×Nat:=(178259691,1464803)
private def rt437:Nat×Nat:=(149483152,1768940)
private def rt438:Nat×Nat:=(183464881,1421692)
private def rt439:Nat×Nat:=(181127651,1441050)
private def rt440:Nat×Nat:=(117122653,2296755)
private def rt441:Nat×Nat:=(95880077,2835647)
private def rt442:Nat×Nat:=(163230225,1611953)
private def rt443:Nat×Nat:=(182238122,1431852)
private def rt444:Nat×Nat:=(182032357,1433556)
private def rt445:Nat×Nat:=(174050027,1499669)
private def rt446:Nat×Nat:=(91833804,2969116)
private def rt447:Nat×Nat:=(93750651,2902726)
private def rt448:Nat×Nat:=(98563207,2757868)
private def rt449:Nat×Nat:=(180796279,1443794)
private def rt450:Nat×Nat:=(90853435,3003072)
private def rt451:Nat×Nat:=(188054669,1383677)
private def rt452:Nat×Nat:=(195868078,1318964)
private def rt453:Nat×Nat:=(95323678,2851776)
private def rt454:Nat×Nat:=(90043381,3031128)
private def rt455:Nat×Nat:=(147775555,1788440)
private def rt456:Nat×Nat:=(70396152,3911303)
private def rt457:Nat×Nat:=(193374971,1339613)
private def rt458:Nat×Nat:=(238265599,1060947)
private def rt459:Nat×Nat:=(186489355,1396642)
private def rt460:Nat×Nat:=(171673066,1519356)
private def rt461:Nat×Nat:=(70065625,3929346)
private def rt462:Nat×Nat:=(269957996,923123)
private def rt463:Nat×Nat:=(117811062,2283538)
private def rt464:Nat×Nat:=(132813763,2010725)
private def rt465:Nat×Nat:=(133828888,1995439)
private def rt466:Nat×Nat:=(132591162,2014077)
private def rt467:Nat×Nat:=(132588588,2014116)
private def rt468:Nat×Nat:=(132646787,2013240)
private def rt469:Nat×Nat:=(165295826,1588365)
private def rt470:Nat×Nat:=(135834184,1965241)
private def rt471:Nat×Nat:=(81737718,3350956)
private def rt472:Nat×Nat:=(50242266,5534170)
private def rt473:Nat×Nat:=(87828627,3107837)
private def rt474:Nat×Nat:=(88932151,3069616)
private def rt475:Nat×Nat:=(114875633,2341280)
private def rt476:Nat×Nat:=(97386941,2791966)
private def rt477:Nat×Nat:=(117435649,2290746)
private def rt478:Nat×Nat:=(54908301,5053380)
private def rt479:Nat×Nat:=(89653649,3044627)
private def rt480:Nat×Nat:=(86737776,3147032)
private def rt481:Nat×Nat:=(114211201,2357122)
private def rt482:Nat×Nat:=(169808888,1536827)
private def rt483:Nat×Nat:=(81167542,3374211)
private def rt484:Nat×Nat:=(114277510,2355541)
private def rt485:Nat×Nat:=(125087923,2143822)
private def rt486:Nat×Nat:=(126009726,2126123)
private def rt487:Nat×Nat:=(118118086,2277643)
private def rt488:Nat×Nat:=(166795037,1571244)
private def rt489:Nat×Nat:=(120495274,2232001)
private def rt490:Nat×Nat:=(167584212,1562232)
private def rt491:Nat×Nat:=(74761624,3672999)
private def rt492:Nat×Nat:=(48163246,5779827)
private def rt493:Nat×Nat:=(90535507,3014083)
private def rt494:Nat×Nat:=(131630831,2028539)
private def rt495:Nat×Nat:=(126772901,2111470)
private def rt496:Nat×Nat:=(125463545,2136610)
private def rt497:Nat×Nat:=(136405739,1956634)
private def rt498:Nat×Nat:=(138637984,1923019)
private def rt499:Nat×Nat:=(119771475,2245898)
private def rt500:Nat×Nat:=(241833203,1040800)
private def rt501:Nat×Nat:=(114163105,2358269)
private def rt502:Nat×Nat:=(131569864,2029457)
private def rt503:Nat×Nat:=(129260158,2064238)
private def rt504:Nat×Nat:=(66670999,4139058)
private def rt505:Nat×Nat:=(109131189,2478246)
private def rt506:Nat×Nat:=(124793704,2149471)
private def rt507:Nat×Nat:=(109422581,2471298)
private def rt508:Nat×Nat:=(125761887,2130882)
private def rt509:Nat×Nat:=(108407390,2495503)
private def rt510:Nat×Nat:=(124298528,2158978)
private def rt511:Nat×Nat:=(122545350,2192639)
private def rt512:Nat×Nat:=(63207571,4373823)
private def rt513:Nat×Nat:=(149311513,1770900)
private def rt514:Nat×Nat:=(199847725,1286003)
private def rt515:Nat×Nat:=(232040709,1096099)
private def rt516:Nat×Nat:=(135678737,1967582)
private def rt517:Nat×Nat:=(301210822,813309)
private def rt518:Nat×Nat:=(158471145,1666300)
private def rt519:Nat×Nat:=(98314625,2765074)
private def rt520:Nat×Nat:=(165191463,1589557)
private def rt521:Nat×Nat:=(117315430,2293054)
private def rt522:Nat×Nat:=(50709618,5483674)
private def rt523:Nat×Nat:=(46636174,5975015)
private def rt524:Nat×Nat:=(86418180,3160067)
private def rt525:Nat×Nat:=(107700760,2512352)
private def rt526:Nat×Nat:=(201041417,1276117)
private def rt527:Nat×Nat:=(55550888,4992490)
private def rt528:Nat×Nat:=(51924813,5352376)
private def rt529:Nat×Nat:=(88486720,3085044)
private def rt530:Nat×Nat:=(113038999,2385071)
private def rt531:Nat×Nat:=(55914376,4960423)
private def rt532:Nat×Nat:=(90047154,3030998)
private def rt533:Nat×Nat:=(46930771,5936752)
private def rt534:Nat×Nat:=(86533405,3155367)
private def rt535:Nat×Nat:=(148409597,1781199)
private def rt536:Nat×Nat:=(220950223,1158728)
private def rt537:Nat×Nat:=(162904956,1615668)
private def rt538:Nat×Nat:=(190173725,1366127)
private def rt539:Nat×Nat:=(199983899,1284875)
private def rt540:Nat×Nat:=(187484926,1388396)
private def rt541:Nat×Nat:=(230943613,1102295)
private def rt542:Nat×Nat:=(127919392,2089458)
private def rt543:Nat×Nat:=(55944414,4957773)
private def rt544:Nat×Nat:=(114416423,2352229)
private def rt545:Nat×Nat:=(116605960,2306676)
private def rt546:Nat×Nat:=(88893230,3070964)
private def rt547:Nat×Nat:=(125257960,2140557)
private def rt548:Nat×Nat:=(147889038,1787144)
private def rt549:Nat×Nat:=(59483364,4655717)
private def rt550:Nat×Nat:=(115800609,2322138)
private def rt551:Nat×Nat:=(123982260,2165051)
private def rt552:Nat×Nat:=(109569173,2467803)
private def rt553:Nat×Nat:=(125420981,2137427)
private def rt554:Nat×Nat:=(90351431,3020459)
private def rt555:Nat×Nat:=(149551392,1768160)
private def rt556:Nat×Nat:=(59777961,4632427)
private def rt557:Nat×Nat:=(115915834,2319926)
private def rt558:Nat×Nat:=(124596292,2153261)
private def rt559:Nat×Nat:=(137310111,1943015)
private def rt560:Nat×Nat:=(58399012,4741445)
private def rt561:Nat×Nat:=(119607364,2249049)
private def rt562:Nat×Nat:=(121722124,2208445)
private def rt563:Nat×Nat:=(101838978,2662909)
private def rt564:Nat×Nat:=(108849065,2484973)
private def rt565:Nat×Nat:=(124600693,2153177)
private def rt566:Nat×Nat:=(255714329,973171)
private def rt567:Nat×Nat:=(109472425,2470110)
private def rt568:Nat×Nat:=(125615818,2133686)
private def rt569:Nat×Nat:=(108523689,2492731)
private def rt570:Nat×Nat:=(124378092,2157451)
private def rt571:Nat×Nat:=(114112786,2359469)
private def rt572:Nat×Nat:=(96849292,2807552)
private def rt573:Nat×Nat:=(114688580,2345740)
private def rt574:Nat×Nat:=(128833778,2071901)
private def rt575:Nat×Nat:=(114773650,2343712)
private def rt576:Nat×Nat:=(128891977,2070784)
private def rt577:Nat×Nat:=(104101782,2598163)
private def rt578:Nat×Nat:=(90525748,3014421)
private def rt579:Nat×Nat:=(129546183,2059931)
private def rt580:Nat×Nat:=(188326823,1381423)
private def rt581:Nat×Nat:=(130467986,2046050)
private def rt582:Nat×Nat:=(317087710,757522)
private def rt583:Nat×Nat:=(163271746,1611479)
private def rt584:Nat×Nat:=(119043518,2259874)
private def rt585:Nat×Nat:=(131293962,2033612)
private def rt586:Nat×Nat:=(146894680,1798683)
private def rt587:Nat×Nat:=(162327394,1622263)
private def rt588:Nat×Nat:=(165442029,1586695)
private def rt589:Nat×Nat:=(85333227,3204316)
private def rt590:Nat×Nat:=(171568831,1520219)
private def rt591:Nat×Nat:=(172448431,1512934)
private def rt592:Nat×Nat:=(94901972,2864001)
private def rt593:Nat×Nat:=(112844617,2389706)
private def rt594:Nat×Nat:=(107439494,2518581)
private def rt595:Nat×Nat:=(151617600,1744565)
private def rt596:Nat×Nat:=(109617888,2466641)
private def rt597:Nat×Nat:=(112177904,2405602)
private def rt598:Nat×Nat:=(108953456,2482484)
private def rt599:Nat×Nat:=(119536751,2250404)
private def rt600:Nat×Nat:=(132351015,2017694)
private def rt601:Nat×Nat:=(120852982,2225133)
private def rt602:Nat×Nat:=(259448410,960051)
private def rt603:Nat×Nat:=(111011717,2433408)
private def rt604:Nat×Nat:=(194270525,1332196)
private def rt605:Nat×Nat:=(57258645,4841832)
private def rt606:Nat×Nat:=(200234171,1282802)
private def rt607:Nat×Nat:=(121760379,2207711)
private def rt608:Nat×Nat:=(125604984,2133894)
private def rt609:Nat×Nat:=(135463063,1970830)
private def rt610:Nat×Nat:=(139250915,1913789)
private def rt611:Nat×Nat:=(162259059,1623044)
private def rt612:Nat×Nat:=(186999130,1392420)
private def rt613:Nat×Nat:=(160423949,1644000)
private def rt614:Nat×Nat:=(164843484,1593530)
private def rt615:Nat×Nat:=(90938203,3000136)
private def rt616:Nat×Nat:=(129158616,2065768)
private def rt617:Nat×Nat:=(46904938,5940107)
private def rt618:Nat×Nat:=(73820687,3724363)
private def rt619:Nat×Nat:=(193440927,1339067)
private def rt620:Nat×Nat:=(183626344,1420354)
private def rt621:Nat×Nat:=(109576854,2467620)
private def rt622:Nat×Nat:=(125420320,2137440)
private def rt623:Nat×Nat:=(135487386,1970464)
private def rt624:Nat×Nat:=(69882937,3939318)
private def rt625:Nat×Nat:=(112282970,2403097)
private def rt626:Nat×Nat:=(211303118,1213206)
private def rt627:Nat×Nat:=(121569356,2211378)
private def rt628:Nat×Nat:=(106114315,2550178)
private def rt629:Nat×Nat:=(319451754,749215)
private def rt630:Nat×Nat:=(128109469,2085808)
private def rt631:Nat×Nat:=(129077652,2067219)
private def rt632:Nat×Nat:=(127614293,2095315)
private def rt633:Nat×Nat:=(139635272,1908001)
private def rt634:Nat×Nat:=(214454381,1195410)
private def rt635:Nat×Nat:=(105828090,2557002)
private def rt636:Nat×Nat:=(105624264,2561862)
private def rt637:Nat×Nat:=(93143108,2923768)
private def rt638:Nat×Nat:=(132290219,2018609)
private def rt639:Nat×Nat:=(148215932,1783411)
private def rt640:Nat×Nat:=(48042204,5794196)
private def rt641:Nat×Nat:=(133633390,1998383)
private def rt642:Nat×Nat:=(124862849,2148143)
private def rt643:Nat×Nat:=(134815899,1980575)
private def rt644:Nat×Nat:=(135635533,1968233)
private def rt645:Nat×Nat:=(127916458,2089514)
private def rt646:Nat×Nat:=(114982546,2338731)
private def rt647:Nat×Nat:=(128931583,2070023)
private def rt648:Nat×Nat:=(117904222,2281749)
private def rt649:Nat×Nat:=(129934472,2054084)
private def rt650:Nat×Nat:=(136814825,1950474)
private def rt651:Nat×Nat:=(127693857,2093788)
private def rt652:Nat×Nat:=(108098703,2502864)
private def rt653:Nat×Nat:=(124087345,2163033)
private def rt654:Nat×Nat:=(84214662,3249936)

namespace pk2_21_20_20_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1219068011228,259836514650,21546318338,0],
vx0,
![0,0,26785939266,0],
![0,0,0,2019597497],
![0,0,0,1267458830],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3227673857522,186622703412,0,0],
![22948664819000,244948530424,45845824650,0],
vx0,
![7734377170310,747079009871,24118531673,0],
vx40] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx10
  | some i => match i.val with
    | 1 => ![635935335966,51513246026,12004901819,249721207]
    | 3 => vx41
    | 4 => vx41
    | 5 => ![1323144806249,96917869424,19167020993,511240894]
    | 7 => vx10
    | 9 => vx10
    | 10 => vx10
    | 12 => vx10
    | 13 => vx10
    | 15 => ![1836467139249,97005635766,19213035889,509907094]
    | 16 => ![3187990302249,155575666221,24106641794,400800354]
    | 17 => ![1351720515249,96917869424,19167020993,511240894]
    | 18 => vx10
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt0,rt0,rt2,rt310,rt0,rt304,rt2,rt1,rt1,rt2,rt0,rt2,rt0,rt1,rt0,rt0,rt6,rt542,rt543,rt544,(126343161,2119721),rt166,rt167] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt2,rt2,rt2,rt127,rt127,rt127,rt0,rt127,rt127,rt127,rt2,rt127,rt545,rt546,rt546,rt166,rt167],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt7,rt7,rt0,rt0,rt155,rt200,rt156,rt0,rt1,rt0,rt6,rt0,rt2,rt0,rt2,rt2,rt0,rt2,rt380,rt381,rt382,rt547,rt70,rt71] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt2,rt0,rt6,rt60,rt60,rt60,rt2,rt60,rt60,rt60,rt514,rt60,rt383,rt384,rt384,rt70,rt71],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt39,rt1,rt2,rt2,rt6,rt155,rt200,rt156,rt0,rt0,rt0,rt2,rt0,rt2,rt1,rt2,rt0,rt2,rt2,rt380,rt381,rt382,rt547,rt70,rt71] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt2,rt0,rt0,rt60,rt60,rt60,rt0,rt60,rt60,rt60,rt2,rt60,rt383,rt384,rt384,rt70,rt71],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt0,rt0,rt1,rt0,rt6,rt177,rt2,rt28,rt2,rt2,rt1,rt1,rt39,rt2,rt0,rt7,rt39,rt1,rt1,rt548,rt549,rt550,rt201,rt385,rt386] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt1,rt0,rt128,rt128,rt128,rt1,rt128,rt128,rt128,rt2,rt128,rt551,rt101,rt101,rt385,rt386],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt0,rt1,rt0,rt1,rt2,rt42,rt0,rt28,rt0,rt0,rt2,rt1,rt39,rt0,rt1,rt1,rt7,rt2,rt0,rt161,rt129,rt130,rt201,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt1,rt0,rt18,rt18,rt18,rt1,rt18,rt18,rt18,rt1,rt18,rt131,rt101,rt101,rt44,rt61],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt2,rt0,rt0,rt2,rt1,rt42,rt1,rt28,rt0,rt0,rt1,rt2,rt6,rt0,rt0,rt1,rt0,rt7,rt1,rt161,rt129,rt130,rt201,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt6,(214280675,1196391),rt0,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt0,rt18,rt131,rt101,rt101,rt44,rt61],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt6,rt0,rt6,rt2,rt2,rt6,rt6,rt28,rt2,rt0,rt6,rt1,rt2,rt6,rt2,rt2,rt1,rt7,rt2,rt161,rt129,rt130,rt201,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt2,rt1,rt0,rt18,rt18,rt18,rt2,rt18,rt18,rt18,rt0,rt18,rt131,rt101,rt101,rt44,rt61],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt15,rt27,rt6,rt2,rt2,rt42,rt27,rt28,rt0,rt27,rt15,rt2,rt15,rt2,rt27,rt0,rt27,rt2,rt6,rt15,rt129,rt130,rt201,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt0,rt1,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt6,rt18,rt131,rt101,rt101,rt44,rt61],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt1,rt1,rt0,rt1,rt42,rt1,rt28,rt6,rt0,rt0,rt0,rt2,rt6,rt2,rt1,rt0,rt1,rt1,rt161,rt129,rt130,rt201,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt2,(214280675,1196391),rt1,rt18,rt18,rt18,rt6,rt18,rt18,rt18,rt1,rt18,rt131,rt101,rt101,rt44,rt61],
quote90 12055 97004847189 4524568099 176266313 1481313 0 0 [rt0,rt6,rt1,rt0,rt1,rt1,rt0,(131596083,2029062),rt1,rt0,rt0,rt1,rt2,rt2,rt0,rt1,rt0,rt6,rt6,(177750725,1469018),(64775348,4263452),(117870457,2282397),(128415690,2079929),rt552,rt553] [rt168,rt168,rt168,rt168,rt168,rt168,rt168,rt168,rt0,rt0,rt1,rt181,rt181,rt181,rt2,rt181,rt181,rt181,rt0,rt181,(135012437,1977616),rt554,rt554,rt552,rt553],
quote90 0 155574885402 0 221161779 1157533 0 0 [rt0,rt1,rt15,rt2,rt2,rt7,rt6,(165113932,1590442),rt2,rt0,rt1,rt0,rt1,rt1,rt2,rt0,rt0,rt0,rt0,rt0,(78708577,3485774),(123320148,2177763),(133957712,1993499),(113468461,2374832),(128173574,2084577)] [rt231,rt231,rt231,rt231,rt231,rt231,rt231,rt231,rt0,rt0,rt0,rt29,rt29,rt29,rt2,rt29,rt29,rt29,rt1,rt29,(164053719,1602549),(94250719,2885406),(94250719,2885406),(113468461,2374832),(128173574,2084577)],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt1,rt6,rt1,rt1,rt0,rt177,rt1,rt28,rt2,rt6,rt2,rt0,rt1,rt1,rt0,rt2,rt2,rt1,rt6,rt555,rt556,rt557,rt201,rt387,rt388] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt1,rt0,rt2,rt132,rt132,rt132,rt2,rt132,rt132,rt132,rt0,rt132,rt558,rt101,rt101,rt387,rt388],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt1,rt0,rt0,rt2,rt7,rt42,rt7,rt28,rt2,rt0,rt0,rt0,rt6,rt0,rt0,rt2,rt6,rt1,rt0,rt161,rt129,rt130,rt201,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt2,rt1,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt1,rt18,rt131,rt101,rt101,rt44,rt61],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt6,rt15,rt15,rt27,rt2,rt42,rt2,rt28,rt0,rt1,rt27,rt0,rt15,rt0,rt2,rt2,rt1,rt1,rt2,rt6,rt129,rt130,rt201,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt0,rt2,rt18,rt18,rt18,rt1,rt18,rt18,rt18,rt0,rt18,rt131,rt101,rt101,rt44,rt61]]
private theorem success : checkAll pk2_21_20_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_20_0 lg mn ≤ 92574746192061855 := by decide +kernel
theorem cert : Cert pk2_21_20_20_0 vx1 92574746192061855 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_20_0 92574746192061855 ≤ 95569943605426482 := by decide +kernel
end pk2_21_20_20_0_v

namespace pk2_21_21_17_0_v
private def lg : Ledger := ⟨vx1,vx23,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![955142664790,62198441500,23000052639,0],
![0,0,1742344269,0],
vx0,
![0,165116505421,0,2809084639],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,28516360901,0],
![3304343439000,432929555888,56128390942,0],
![23997922259001,0,0,0],
vx0,
![6396452386310,558746988654,6913385273,0],
![24615451164691,219495266894,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1608657345969,110083855006,21087697102,462456791]
  | some i => match i.val with
    | 1 => ![635935335965,51513242147,12004901818,249721136]
    | 3 => ![585363815615,51513461115,11046669174,249721558]
    | 4 => ![585363815615,51513461115,11046669174,249721558]
    | 5 => ![1909629010959,110083855006,21087697102,462456684]
    | 7 => vx24
    | 9 => vx24
    | 10 => vx24
    | 12 => ![1608657345969,110083855006,22247152440,462456684]
    | 13 => vx24
    | 15 => ![2408055385950,110083855946,21087697102,462456684]
    | 16 => ![4328933140208,171721500250,24535419394,392568034]
    | 17 => ![1800332005209,110083855006,21087697102,462456684]
    | 18 => vx24
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt2,rt0,rt0,(222747895,1148576),rt0,rt426,rt1,rt7,rt2,rt1,rt1,rt2,rt1,rt1,rt0,rt2,rt0,(140252013,1898714),(58920366,4700227),(119811281,2245133),(145828038,1814745),rt166,rt167] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt329,rt329,rt329,rt251,rt251,rt251,rt329,rt251,rt251,rt251,rt329,rt251,(122808791,2187581),(102602510,2640776),(102602510,2640776),rt166,rt167],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt39,rt39,rt1,rt0,rt1,rt389,rt7,rt252,rt2,rt1,rt1,rt2,rt0,rt0,rt7,rt0,rt0,rt0,rt2,rt559,rt560,rt561,(144742837,1831087),rt70,rt71] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt227,rt227,rt227,rt133,rt133,rt133,rt227,rt133,rt133,rt133,rt2,rt133,rt562,rt563,rt563,rt70,rt71],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt0,rt1,rt1,rt0,rt1,rt0,rt252,rt1,rt0,rt0,rt0,rt0,rt0,rt1,rt6,rt0,rt0,rt0,rt559,rt560,rt561,(144742837,1831087),rt70,rt71] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt227,rt227,rt227,rt133,rt133,rt133,rt227,rt133,rt133,rt133,rt227,rt133,rt562,rt563,rt563,rt70,rt71],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt2,rt0,rt0,rt1,rt2,rt84,rt0,rt56,rt0,rt6,rt0,rt0,rt2,rt1,rt0,rt6,rt1,rt1,rt1,(166653376,1572862),(63599123,4346258),(121641278,2209997),rt360,rt564,rt565] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt0,rt0,rt0,rt253,rt253,rt253,(197652238,1304187),rt253,rt253,rt253,(197652238,1304187),rt253,(132560809,2014534),rt202,rt202,rt564,rt565],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt1,rt1,rt2,rt2,rt0,rt1,rt2,rt56,rt1,rt1,rt2,rt0,rt1,rt2,rt0,rt1,rt7,rt0,rt0,rt311,rt254,rt255,rt360,rt77,rt134] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt2,rt0,rt0,rt30,rt30,rt30,rt2,rt30,rt30,rt30,rt0,rt30,rt256,rt202,rt202,rt77,rt134],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt1,rt6,rt0,rt1,rt0,rt1,rt0,rt56,rt0,rt7,rt1,rt2,rt0,rt2,rt1,rt0,rt0,rt0,rt2,rt311,rt254,rt255,rt360,rt77,rt134] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt102,rt102,rt102,rt30,rt30,rt30,rt102,rt30,rt30,rt30,rt102,rt30,rt256,rt202,rt202,rt77,rt134],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt1,rt6,rt6,rt2,rt1,rt84,rt1,rt56,rt0,rt1,rt0,rt2,rt2,rt0,rt7,rt2,rt6,rt2,rt0,rt311,rt254,rt255,rt360,rt77,rt134] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt102,rt102,rt102,rt30,rt30,rt30,rt102,rt30,rt30,rt30,rt2,rt30,rt256,rt202,rt202,rt77,rt134],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt0,rt0,rt0,rt0,rt6,rt566,rt0,rt427,rt0,rt7,rt6,rt0,rt2,rt2,rt7,rt7,rt1,rt0,rt6,rt311,rt254,rt255,(149076146,1773587),rt77,rt134] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt102,rt102,rt102,rt30,rt30,rt30,rt102,rt30,rt30,rt30,rt0,rt30,rt256,(104887832,2579421),(104887832,2579421),rt77,rt134],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt1,rt0,rt6,rt2,rt1,rt2,rt0,rt56,rt6,rt6,rt0,rt15,rt0,rt15,rt6,rt0,rt6,rt0,rt0,rt311,rt254,rt255,rt360,rt77,rt134] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt6,rt6,rt30,rt30,rt30,rt15,rt30,rt30,rt30,rt15,rt30,rt256,rt202,rt202,rt77,rt134],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt0,rt6,rt0,rt0,rt2,rt1,rt0,rt56,rt2,rt1,rt2,rt0,rt2,rt0,rt7,rt0,rt2,rt1,rt0,(195648518,1320782),(68737540,4010430),(123651062,2171410),rt360,rt567,rt568] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt515,rt1,rt1,rt257,rt257,rt257,rt1,rt257,rt257,rt257,rt515,rt257,(143270906,1853253),rt202,rt202,rt567,rt568],
quote90 0 171720719431 0 225095521 1135319 0 0 [rt0,rt0,rt15,rt0,rt0,rt7,rt2,(168050766,1556904),rt6,rt1,rt2,rt0,rt0,rt0,rt1,rt2,rt0,rt1,rt2,rt2,(88540402,3083184),(131396537,2032067),(151667615,1743994),(112219614,2404608),(129527993,2060205)] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt0,rt0,rt0,rt428,rt428,rt428,rt1,rt428,rt428,rt428,rt0,rt428,(184546372,1412734),(106711152,2535947),(106711152,2535947),(112219614,2404608),(129527993,2060205)],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt1,rt1,rt2,rt1,rt1,rt84,rt0,rt56,rt2,rt39,rt1,rt0,rt1,rt6,rt7,rt1,rt1,rt1,rt2,(160295204,1645470),(62472350,4425583),(121200565,2218459),rt360,rt569,rt570] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt390,rt390,rt390,rt258,rt258,rt258,rt390,rt258,rt258,rt258,rt0,rt258,(130212256,2049901),rt202,rt202,rt569,rt570],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt0,rt7,rt2,rt0,rt0,rt1,rt1,rt56,rt0,rt7,rt0,rt0,rt0,rt2,rt39,rt1,rt0,rt0,rt0,rt311,rt254,rt255,rt360,rt77,rt134] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt102,rt102,rt102,rt30,rt30,rt30,rt102,rt30,rt30,rt30,rt6,rt30,rt256,rt202,rt202,rt77,rt134],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt6,rt6,rt27,rt6,rt0,rt84,rt2,rt56,rt1,rt2,rt571,rt2,rt2,rt0,rt1,rt1,rt0,rt0,rt2,rt2,rt254,rt255,rt360,rt77,rt134] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt0,rt0,rt102,rt30,rt30,rt30,rt2,rt30,rt30,rt30,rt2,rt30,rt256,rt202,rt202,rt77,rt134]]
private theorem success : checkAll pk2_21_21_17_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_17_0 lg mn ≤ 99341684632557251 := by decide +kernel
theorem cert : Cert pk2_21_21_17_0 vx1 99341684632557251 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_17_0 99341684632557251 ≤ 102175659323624094 := by decide +kernel
end pk2_21_21_17_0_v

namespace pk2_21_21_21_0_v
private def lg : Ledger := ⟨vx1,vx52,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1096987901073,77069370963,29964557942,0],
![122080110156,0,0,0],
vx0,
![0,182767143688,0,2019597497],
vx0,
vx0,
vx0,
vx0,
![0,0,20531527148,0],
vx0,
vx0,
![0,0,0,1267458830],
![3227673857523,431571233835,0,0],
![22948664819001,0,43681997165,0],
vx0,
![7734377170310,747079009871,24118531673,0],
vx40] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1084449304247,96917869424,19167020992,511240995]
  | some i => match i.val with
    | 1 => ![635935335964,51513246026,12004901818,249721207]
    | 3 => vx41
    | 4 => vx41
    | 5 => ![1323144806246,96917869424,19167020992,511240894]
    | 7 => vx13
    | 9 => vx13
    | 10 => vx13
    | 12 => vx13
    | 13 => vx13
    | 15 => ![1836467139246,97005635766,19213035888,509907094]
    | 16 => ![3314486141246,102719278190,21882940030,443495634]
    | 17 => ![1351720515246,96917869424,19167020992,511240894]
    | 18 => vx13
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt0,rt2,rt0,rt0,rt0,rt304,rt2,rt2,rt1,rt1,rt1,rt0,rt1,rt0,rt1,rt2,rt2,rt542,rt543,rt544,(126343161,2119721),rt166,rt167] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,(193195743,1341097),rt2,rt0,rt127,rt127,rt127,rt0,rt127,rt127,rt127,rt1,rt127,rt545,rt546,rt546,rt166,rt167],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt39,rt7,rt1,rt6,rt1,rt155,rt0,rt156,rt0,rt6,rt0,rt1,rt0,rt2,rt0,rt6,rt0,rt1,rt0,rt380,rt381,rt382,rt547,rt70,rt71] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt0,rt6,rt0,rt60,rt60,rt60,rt2,rt60,rt60,rt60,rt2,rt60,rt383,rt384,rt384,rt70,rt71],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt2,rt1,rt2,rt155,rt1,rt156,rt0,rt0,rt0,rt0,rt6,rt0,rt1,rt0,rt6,rt2,rt1,rt380,rt381,rt382,rt547,rt70,rt71] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt0,rt2,rt0,rt60,rt60,rt60,rt0,rt60,rt60,rt60,rt0,rt60,rt383,rt384,rt384,rt70,rt71],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt1,rt0,rt0,rt2,rt6,rt177,rt0,rt28,rt1,rt0,rt7,rt0,rt7,rt1,rt0,rt0,rt7,rt2,rt2,rt548,rt549,rt550,rt201,rt385,rt386] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt1,rt1,rt1,rt128,rt128,rt128,rt1,rt128,rt128,rt128,rt0,rt128,rt551,rt101,rt101,rt385,rt386],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt1,rt1,rt0,rt0,rt1,rt42,rt0,rt28,rt1,rt0,rt0,rt6,rt7,rt1,rt1,rt2,rt7,rt1,rt1,rt161,rt129,rt130,rt201,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt2,rt1,rt1,rt18,rt18,rt18,rt1,rt18,rt18,rt18,rt0,rt18,rt131,rt101,rt101,rt44,rt61],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt2,rt0,rt0,rt0,rt0,rt42,rt7,rt28,rt7,rt0,rt0,rt1,rt6,rt0,rt2,rt0,rt1,rt0,rt0,rt161,rt129,rt130,rt201,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt1,rt2,rt6,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt0,rt18,rt131,rt101,rt101,rt44,rt61],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt0,rt0,rt0,rt6,rt1,rt0,rt0,rt28,rt1,rt0,rt2,rt0,rt1,rt2,rt0,rt6,rt0,rt0,rt1,rt161,rt129,rt130,rt201,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt1,rt2,rt18,rt18,rt18,rt1,rt18,rt18,rt18,rt6,rt18,rt131,rt101,rt101,rt44,rt61],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt6,rt6,rt192,rt6,rt27,rt2,rt6,rt28,rt0,rt6,rt27,rt2,rt15,rt0,rt15,rt0,rt6,rt29,rt27,rt161,rt129,rt130,rt201,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt2,rt0,rt18,rt18,rt18,rt2,rt18,rt18,rt18,rt0,rt18,rt131,rt101,rt101,rt44,rt61],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt1,rt2,rt0,rt2,rt0,rt42,rt0,rt28,rt1,rt1,rt7,rt0,rt1,rt6,rt1,rt1,rt1,rt1,rt2,rt161,rt129,rt130,rt201,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt0,rt2,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt2,rt18,rt131,rt101,rt101,rt44,rt61],
quote90 12055 97004847189 4524568099 170456489 1529432 0 0 [rt0,rt1,rt1,rt0,rt0,(220839423,1159354),rt6,(131596083,2029062),rt0,rt1,rt0,rt1,rt0,rt2,rt0,rt1,rt0,rt0,rt0,(177750725,1469018),(64775348,4263452),(117870457,2282397),(128415690,2079929),rt552,rt553] [rt168,rt168,rt168,rt168,rt168,rt168,rt168,rt168,rt0,rt1,rt2,rt181,rt181,rt181,rt0,rt181,rt181,rt181,rt2,rt181,(135012437,1977616),rt554,rt554,rt552,rt553],
quote90 12055 102718487359 1177662405 200760845 1278440 0 0 [rt0,rt1,rt27,rt0,rt0,(251527975,987881),rt1,(149883097,1764372),rt1,rt0,rt2,rt1,rt0,rt2,rt1,rt0,rt0,rt1,rt0,rt0,(80012657,3423915),(123830211,2167970),(131439364,2031422),(111696587,2417079),(128431203,2079631)] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt1,rt0,rt1,rt259,rt259,rt259,rt0,rt259,rt259,rt259,rt1,rt259,(166771838,1571509),(92478845,2946775),(92478845,2946775),(111696587,2417079),(128431203,2079631)],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt0,rt1,rt0,rt1,rt1,rt177,rt1,rt28,rt0,rt2,rt1,rt0,rt2,rt2,rt0,rt2,rt1,rt0,rt6,rt555,rt556,rt557,rt201,rt387,rt388] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt2,rt0,rt1,rt132,rt132,rt132,rt2,rt132,rt132,rt132,rt2,rt132,rt558,rt101,rt101,rt387,rt388],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt7,rt1,rt2,rt0,(294877202,835564),rt42,rt1,rt28,rt2,rt1,rt0,rt2,rt0,rt0,rt0,rt1,rt1,rt1,rt0,rt161,rt129,rt130,rt201,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt0,rt6,rt18,rt18,rt18,rt6,rt18,rt18,rt18,rt0,rt18,rt131,rt101,rt101,rt44,rt61],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt6,rt2,rt29,rt15,rt2,rt42,rt2,rt28,rt0,rt2,(103720478,2608368),rt0,rt6,rt1,rt0,rt1,rt2,rt0,rt6,rt161,rt129,rt130,rt201,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt2,rt0,rt2,rt18,rt18,rt18,rt1,rt18,rt18,rt18,rt2,rt18,rt131,rt101,rt101,rt44,rt61]]
private theorem success : checkAll pk2_21_21_21_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_21_0 lg mn ≤ 88367450864288778 := by decide +kernel
theorem cert : Cert pk2_21_21_21_0 vx1 88367450864288778 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_21_0 88367450864288778 ≤ 91201425555355621 := by decide +kernel
end pk2_21_21_21_0_v

namespace pk2_21_21_4_0_v
private def lg : Ledger := ⟨vx1,vx52,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1219068011228,53403766429,50496085089,0],
![0,206432748222,0,0],
vx0,
![0,0,0,2932747994],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3227673857522,186622703412,0,0],
![22948664819000,244948530424,54625111789,0],
vx0,
![9806490071360,747079009871,20917079074,0],
vx42] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx25
  | some i => match i.val with
    | 1 => ![635935335967,51513246026,12004901819,249721207]
    | 3 => ![585363808968,51513329366,11046669198,249721207]
    | 4 => ![585363808968,51513329366,11046669198,249721207]
    | 5 => ![1323144806249,96917871159,19167020960,511241266]
    | 7 => vx25
    | 9 => vx25
    | 10 => vx25
    | 12 => ![1084449304250,96917871159,19167020954,511241266]
    | 13 => vx25
    | 15 => ![1836467139249,97005635766,19213035710,509907201]
    | 16 => ![3314486141249,102719278190,21882939924,443495634]
    | 17 => ![1351720515249,96917871159,19167020960,511241266]
    | 18 => ![1084449304250,96917869424,19167020973,511241266]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt0,rt0,rt2,rt310,rt0,rt304,rt0,rt1,rt0,rt2,rt6,rt0,rt2,rt6,rt0,rt2,rt6,rt542,rt543,rt544,(138736269,1921539),rt203,rt204] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt2,rt0,rt2,rt127,rt127,rt127,rt0,rt127,rt127,rt127,rt6,rt127,rt545,(97612824,2785418),(97612824,2785418),rt203,rt204],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt39,rt1,rt1,rt155,rt200,rt156,rt2,rt15,rt2,rt2,rt0,rt0,rt1,rt2,rt1,rt2,rt1,rt380,rt381,rt382,(137651068,1937881),rt103,rt104] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt0,rt0,rt6,rt60,rt60,rt60,rt514,rt60,rt60,rt60,rt0,rt60,rt383,rt572,rt572,rt103,rt104],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt0,rt7,rt1,rt2,rt155,rt200,rt156,rt1,rt0,rt0,rt1,rt6,rt0,rt1,rt0,rt0,rt1,rt1,rt380,rt381,rt382,(137651068,1937881),rt103,rt104] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt2,rt514,rt0,rt60,rt60,rt60,rt2,rt60,rt60,rt60,rt0,rt60,rt383,rt572,rt572,rt103,rt104],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt6,rt0,rt0,rt7,rt6,rt177,rt0,rt28,rt0,rt0,rt1,rt2,rt7,rt1,rt1,rt0,rt7,rt2,rt1,rt548,rt549,rt550,rt361,rt573,rt574] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt1,rt6,rt2,rt128,rt128,rt128,rt6,rt128,rt128,rt128,rt2,rt128,rt551,rt205,rt205,rt573,rt574],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt2,rt6,rt7,rt0,rt0,rt42,rt0,rt28,rt0,rt0,rt1,rt0,rt7,rt1,rt2,rt2,rt7,rt0,rt7,rt161,rt129,rt130,rt361,rt135,rt136] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt2,rt0,(214280675,1196391),rt18,rt18,rt18,rt2,rt18,rt18,rt18,rt0,rt18,rt131,rt205,rt205,rt135,rt136],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt0,rt1,rt2,rt0,rt6,rt42,rt0,rt28,rt6,rt0,rt1,rt1,rt1,rt0,rt1,rt1,rt0,rt0,rt1,rt161,rt129,rt130,rt361,rt135,rt136] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt1,rt1,rt18,rt18,rt18,rt2,rt18,rt18,rt18,rt1,rt18,rt131,rt205,rt205,rt135,rt136],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt0,rt2,rt1,rt6,rt1,rt42,rt7,rt28,rt0,rt1,rt0,rt1,rt6,rt6,rt1,rt1,rt0,rt1,rt0,rt161,rt129,rt130,rt361,rt135,rt136] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt2,rt2,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt6,rt18,rt131,rt205,rt205,rt135,rt136],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt2,rt15,rt29,rt15,rt6,rt42,rt15,rt28,rt1,rt27,rt0,rt0,rt15,rt0,rt15,rt0,rt2,rt2,rt6,rt29,rt129,rt130,rt361,rt135,rt136] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt1,rt0,rt2,rt18,rt18,rt18,rt2,rt18,rt18,rt18,rt0,rt18,rt131,rt205,rt205,rt135,rt136],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt2,rt2,rt1,rt6,rt42,rt7,rt28,rt2,rt0,rt0,rt2,rt0,rt0,rt6,rt2,rt1,rt1,rt2,rt161,rt129,rt130,rt361,rt135,rt136] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt2,rt2,rt0,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt0,rt18,rt131,rt205,rt205,rt135,rt136],
quote90 12055 97004847189 4524568099 176266313 1481313 0 0 [rt0,rt1,rt6,rt1,rt0,(220839423,1159354),rt0,(131596083,2029062),rt1,rt0,rt2,rt2,rt6,rt6,rt6,rt1,rt1,rt0,rt0,(177750725,1469018),(64775348,4263452),(117870457,2282397),(140808798,1890329),(115737828,2323344),(129879241,2054916)] [rt168,rt168,rt168,rt168,rt168,rt168,rt168,rt168,rt0,rt1,rt2,rt181,rt181,rt181,rt0,rt181,rt181,rt181,rt1,rt181,(135012437,1977616),(99071025,2743147),(99071025,2743147),(115737828,2323344),(129879241,2054916)],
quote90 12055 102718487359 1177662405 200760845 1278440 0 0 [rt0,rt1,rt15,rt7,rt2,rt7,rt0,(149883097,1764372),rt2,rt0,rt2,rt0,rt6,rt1,rt0,rt1,rt0,rt2,rt0,rt2,(80012657,3423915),(123830211,2167970),(143832472,1844796),(117865242,2282497),(132889463,2009585)] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt0,rt1,rt0,rt259,rt259,rt259,rt1,rt259,rt259,rt259,rt0,rt259,(166771838,1571509),(101198439,2681477),(101198439,2681477),(117865242,2282497),(132889463,2009585)],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt0,rt0,rt1,rt1,rt0,rt177,rt7,rt28,rt1,rt0,rt2,rt1,rt0,rt0,rt1,rt0,rt0,rt0,rt6,rt555,rt556,rt557,rt361,rt575,rt576] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt1,rt2,rt0,rt132,rt132,rt132,rt0,rt132,rt132,rt132,rt6,rt132,rt558,rt205,rt205,rt575,rt576],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt2,rt1,rt2,rt7,rt42,rt462,rt28,rt2,rt2,rt0,rt2,rt1,rt2,rt0,rt1,rt0,rt2,rt1,rt161,rt129,rt130,rt361,rt135,rt136] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt1,rt1,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt0,rt18,rt131,rt205,rt205,rt135,rt136],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt15,rt2,rt2,rt27,rt0,rt42,rt1,rt28,rt2,rt1,rt15,rt0,rt2,rt1,rt1,rt0,rt0,rt1,rt2,rt161,rt129,rt130,rt361,rt135,rt136] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt0,rt2,rt18,rt18,rt18,rt6,rt18,rt18,rt18,rt0,rt18,rt131,rt205,rt205,rt135,rt136]]
private theorem success : checkAll pk2_21_21_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_4_0 lg mn ≤ 91814777146434152 := by decide +kernel
theorem cert : Cert pk2_21_21_4_0 vx1 91814777146434152 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_4_0 91814777146434152 ≤ 94713652711274395 := by decide +kernel
end pk2_21_21_4_0_v

namespace pk2_21_5_0_0_v
private def lg : Ledger := ⟨vx1,![819854348242,54481825271,7374171184,283150308],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![955142664791,62198441500,23000052639,0],
vx0,
vx0,
![0,165116505421,0,2359656548],
vx0,
![0,0,106432105775,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3304343439000,182789935702,0,0],
![23997922259001,270651779042,0,0],
![10317488275832,0,0,0],
![0,757730096693,1130302283,0],
![24727032645169,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1608657269208,110083941814,21087696701,462457622]
  | some i => match i.val with
    | 1 => ![635935335965,51513339025,12004901488,249721136]
    | 3 => ![585363815615,51513339025,11046669174,249721136]
    | 4 => ![585363815615,51513339025,11046669174,249721136]
    | 5 => ![1909628924209,110083941814,21087696929,462457622]
    | 7 => ![1608657269208,110083941814,21087696701,462457622]
    | 9 => vx43
    | 10 => vx43
    | 12 => ![1608657269208,110083941814,22247152750,545284144]
    | 13 => vx43
    | 15 => ![2408055385949,110083941814,21087696929,462457622]
    | 16 => ![4176371584207,123415687318,27217337398,392568034]
    | 17 => ![1800332005208,110083941814,21087696929,462457622]
    | 18 => vx43
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt7,rt0,rt0,rt0,rt1,(222747895,1148576),rt6,rt426,rt2,rt1,rt0,rt1,rt1,rt0,rt1,rt0,rt2,rt6,rt0,(140252013,1898714),(58920366,4700227),(119811281,2245133),(168529068,1551442),(119170866,2257429),rt179] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt329,rt329,rt329,rt251,rt251,rt251,rt329,rt251,rt251,rt251,rt329,rt251,(122808791,2187581),rt463,rt463,(119170866,2257429),rt179],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt7,rt0,rt0,rt389,rt1,rt252,rt2,rt1,rt1,rt2,rt0,rt7,rt1,rt2,rt1,rt1,rt2,rt559,rt560,rt561,(167443867,1563835),rt50,rt83] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt227,rt227,rt227,rt133,rt133,rt133,rt227,rt133,rt133,rt133,rt6,rt133,rt562,rt463,rt463,rt50,rt83],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt2,rt2,rt2,rt0,rt389,rt1,rt252,rt6,rt1,rt1,rt1,rt6,rt2,rt1,rt0,rt0,rt2,rt0,rt559,rt560,rt561,(167443867,1563835),rt50,rt83] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt227,rt227,rt227,rt133,rt133,rt133,rt227,rt133,rt133,rt133,rt2,rt133,rt562,rt463,rt463,rt50,rt83],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt1,rt0,rt2,rt2,rt2,rt0,rt0,rt56,rt2,rt0,rt6,rt0,rt1,rt1,rt2,rt1,rt7,rt0,rt7,(166653376,1572862),(63599123,4346258),(121641278,2209997),rt429,(120521941,2231489),rt464] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt2,(197652238,1304187),rt0,rt253,rt253,rt253,rt0,rt253,rt253,rt253,rt0,rt253,(132560809,2014534),rt115,rt115,(120521941,2231489),rt464],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt1,rt0,rt2,rt2,rt1,rt84,rt6,rt56,rt0,rt0,rt0,rt0,rt0,rt1,rt2,rt2,rt7,rt1,rt7,rt311,rt254,rt255,rt0,rt115,rt86] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt0,rt0,rt0,rt30,rt30,rt30,rt0,rt30,rt30,rt30,rt2,rt30,rt256,rt115,rt115,rt115,rt86],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt0,rt0,rt2,rt2,rt1,rt84,rt0,rt56,rt6,rt1,rt1,rt1,rt1,rt1,rt1,rt2,rt0,rt2,rt0,rt311,rt254,rt255,rt429,rt115,rt86] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt102,rt102,rt102,rt30,rt30,rt30,rt2,rt30,rt30,rt30,rt0,rt30,rt256,rt115,rt115,rt115,rt86],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt0,rt6,rt2,rt1,rt1,rt84,rt1,rt56,rt0,rt1,rt2,rt0,rt1,rt0,rt1,rt0,rt1,rt1,rt1,rt311,rt254,rt255,rt429,rt115,rt86] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt102,rt102,rt102,rt30,rt30,rt30,rt102,rt30,rt30,rt30,rt102,rt30,rt256,rt115,rt115,rt115,rt86],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt27,rt2,rt27,rt15,rt15,rt6,rt27,rt427,rt2,rt6,rt27,rt2,rt6,rt1,rt6,rt6,rt6,rt29,rt29,rt6,rt254,rt255,(171777177,1518494),rt115,rt86] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt29,rt29,rt15,rt30,rt30,rt30,rt27,rt30,rt30,rt30,rt27,rt30,rt256,rt115,rt115,rt115,rt86],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt0,rt0,rt1,rt0,rt1,rt84,rt1,rt56,rt2,rt1,rt0,rt0,rt2,rt0,rt1,rt2,rt1,rt1,rt1,rt311,rt254,rt255,rt429,rt115,rt86] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt102,rt102,rt102,rt30,rt30,rt30,rt102,rt30,rt30,rt30,rt0,rt30,rt256,rt115,rt115,rt115,rt86],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt1,rt7,rt6,rt1,rt0,rt84,rt0,rt56,rt0,rt39,rt0,rt6,rt2,rt2,rt1,rt0,rt1,rt0,rt1,(195648518,1320782),(68737540,4010430),(123651062,2171410),rt429,rt43,rt465] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt515,rt515,rt1,rt257,rt257,rt257,rt515,rt257,rt257,rt257,rt0,rt257,(143270906,1853253),rt115,rt115,rt43,rt465],
quote90 0 123414895312 0 249700269 996375 0 0 [rt0,rt0,rt6,rt2,rt2,rt7,rt0,(186420064,1397216),rt1,rt0,rt0,rt2,rt0,rt1,rt0,rt7,rt0,rt1,rt1,rt0,rt192,(130781369,2041331),(177405925,1471874),(125720686,2131673),(137430347,1941205)] [rt391,rt391,rt391,rt391,rt391,rt391,rt391,rt391,rt1,rt1,rt6,rt430,rt430,rt430,rt2,rt430,rt430,rt430,rt2,rt430,rt0,(124820223,2148962),(124820223,2148962),(125720686,2131673),(137430347,1941205)],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt6,rt6,rt0,rt1,rt0,rt84,rt1,rt56,rt0,rt1,rt0,rt6,rt2,rt0,rt1,rt0,rt2,rt0,rt0,(160295204,1645470),(62472350,4425583),(121200565,2218459),rt429,(120196565,2237736),rt466] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt390,rt390,rt390,rt258,rt258,rt258,rt390,rt258,rt258,rt258,rt0,rt258,(130212256,2049901),rt115,rt115,(120196565,2237736),rt466],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt1,rt2,rt2,rt1,rt1,rt84,rt1,rt56,rt2,rt1,rt0,rt0,rt2,rt2,rt7,rt0,rt1,rt6,rt6,rt311,rt254,rt255,rt429,rt115,rt86] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt102,rt102,rt102,rt30,rt30,rt30,rt102,rt30,rt30,rt30,rt2,rt30,rt256,rt115,rt115,rt115,rt86],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt15,rt15,rt6,rt15,rt0,rt1,rt1,rt56,rt2,rt0,rt2,rt0,rt6,rt1,rt0,rt1,rt2,rt0,rt0,rt311,rt254,rt255,rt0,rt115,rt86] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt2,rt102,rt0,rt30,rt30,rt30,rt0,rt30,rt30,rt30,rt102,rt30,rt256,rt115,rt115,rt115,rt86]]
private theorem success : checkAll pk2_21_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_5_0_0 lg mn ≤ 104100419087122885 := by decide +kernel
theorem cert : Cert pk2_21_5_0_0 vx1 104100419087122885 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_5_0_0 104100419087122885 ≤ 106999294651963128 := by decide +kernel
end pk2_21_5_0_0_v

namespace pk2_21_5_4_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1219068011228,259836514650,19388623368,0],
![0,0,2157694971,0],
![0,0,1802106943,0],
![0,0,0,2019597497],
![0,0,90874666637,0],
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,664476869],
vx0,
![3227673857522,431571233835,0,0],
![22948664819000,0,0,0],
![11551686962660,0,0,0],
![0,747079009871,18335448683,0],
![24830758742341,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx26
  | some i => match i.val with
    | 1 => ![635935335966,51513246026,12004901818,249721207]
    | 3 => ![585363808968,51513329368,11046669198,249721381]
    | 4 => ![585363808968,51513329368,11046669198,249721381]
    | 5 => ![1323144806249,96917869424,19167020960,511241664]
    | 7 => vx26
    | 9 => vx26
    | 10 => ![1084449304250,96917869424,19167020973,511241664]
    | 12 => vx26
    | 13 => vx26
    | 15 => ![1836515306992,97002897272,19211600070,510178679]
    | 16 => ![3187990302249,108191913946,24106641793,400800354]
    | 17 => ![1351720515249,96917869424,19167020960,511241664]
    | 18 => ![1084449304250,96917869424,19167020973,511241664]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt2,rt2,rt15,rt310,rt1,rt304,rt0,rt0,rt6,rt6,rt0,rt0,rt1,rt0,rt2,rt6,rt2,rt542,rt543,rt544,(149044191,1773952),rt392,rt179] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt0,rt0,rt1,rt127,rt127,rt127,rt0,rt127,rt127,rt127,rt1,rt127,rt545,(104865314,2579958),(104865314,2579958),rt392,rt179],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt7,rt1,rt7,rt155,rt200,rt156,rt6,rt0,rt2,rt6,rt0,rt2,rt6,rt0,rt0,rt2,rt2,rt380,rt381,rt382,(147958990,1786345),rt50,rt83] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt0,rt2,rt0,rt60,rt60,rt60,rt6,rt60,rt60,rt60,rt514,rt60,rt383,rt577,rt577,rt50,rt83],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt1,rt0,rt0,rt155,rt0,rt156,rt0,rt0,rt1,rt0,rt0,rt0,rt0,rt2,rt1,rt0,rt2,rt380,rt381,rt382,(147958990,1786345),rt50,rt83] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt0,rt514,rt2,rt60,rt60,rt60,rt0,rt60,rt60,rt60,rt0,rt60,rt383,rt577,rt577,rt50,rt83],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt2,rt1,rt1,rt2,rt1,rt177,rt0,rt28,rt6,rt0,rt1,rt0,rt7,rt1,rt1,rt2,rt0,rt0,rt2,rt548,rt549,rt550,rt393,(119884010,2243737),rt467] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt6,rt2,rt128,rt128,rt128,rt0,rt128,rt128,rt128,rt0,rt128,rt551,rt206,rt206,(119884010,2243737),rt467],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt6,rt0,rt0,rt0,rt0,rt42,rt1,rt28,rt1,rt1,rt1,rt0,rt7,rt2,rt1,rt0,rt39,rt0,rt6,rt161,rt129,rt130,rt393,rt260,rt87] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt1,rt0,rt6,rt18,rt18,rt18,rt2,rt18,rt18,rt18,rt0,rt18,rt131,rt206,rt206,rt260,rt87],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt1,rt2,rt2,rt6,rt0,rt42,rt2,rt28,rt0,rt0,rt0,rt2,rt7,rt2,rt2,rt2,rt7,rt0,rt1,rt161,rt129,rt130,rt393,rt260,rt87] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt2,rt6,rt1,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt0,rt18,rt131,rt206,rt206,rt260,rt87],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt6,rt1,rt0,rt0,rt6,rt42,rt462,rt28,rt2,rt0,rt1,rt1,rt6,rt0,rt1,rt6,rt2,rt0,rt2,rt161,rt129,rt130,rt393,rt260,rt87] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt2,rt0,rt2,rt18,rt18,rt18,rt1,rt18,rt18,rt18,rt1,rt18,rt131,rt206,rt206,rt260,rt87],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt6,rt7,rt0,rt0,rt1,rt42,rt7,rt28,rt0,rt1,rt0,rt0,rt2,rt0,rt1,rt0,rt0,rt2,rt0,rt161,rt129,rt130,rt393,rt260,rt87] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt1,rt1,rt0,rt18,rt18,rt18,rt1,rt18,rt18,rt18,rt6,rt18,rt131,rt206,rt206,rt260,rt87],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt2,rt1,rt0,rt2,rt0,rt42,rt2,rt28,rt29,rt6,rt0,rt6,rt2,rt27,rt6,rt0,rt15,rt2,rt0,rt161,rt129,rt130,rt2,rt260,rt87] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt15,rt15,rt18,rt18,rt18,rt27,rt18,rt18,rt18,rt6,rt18,rt131,rt206,rt206,rt260,rt87],
quote90 12055 97002109139 4524699688 176253142 1481422 0 0 [rt6,rt0,rt1,rt2,rt2,(220822922,1159447),rt0,(131586250,2029210),rt0,rt0,rt6,rt2,rt1,rt1,rt2,rt1,rt6,rt2,rt6,(177753537,1468995),(64775846,4263416),(117870652,2282394),(151115094,1750303),(120932114,2223613),(133634149,1998371)] [rt394,rt394,rt394,rt394,rt394,rt394,rt394,rt394,rt1,rt0,rt0,rt431,rt431,rt431,rt0,rt431,rt431,rt431,rt1,rt431,(135013475,1977600),(106322371,2545217),(106322371,2545217),(120932114,2223613),(133634149,1998371)],
quote90 12055 108191131996 758135324 170456489 1529432 0 0 [rt2,rt7,rt2,rt7,rt0,rt7,rt6,(165113932,1590442),rt1,rt1,rt1,rt2,rt2,rt1,rt1,rt0,rt1,rt6,rt0,rt1,(78708577,3485774),(123320148,2177763),(156658742,1686997),(124832546,2148725),(136386644,1956922)] [rt231,rt231,rt231,rt231,rt231,rt231,rt231,rt231,rt1,rt1,rt1,rt29,rt29,rt29,rt2,rt29,rt29,rt29,rt1,rt29,(164053719,1602549),(110222803,2452218),(110222803,2452218),(124832546,2148725),(136386644,1956922)],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt2,rt0,rt0,rt0,rt2,rt177,rt1,rt28,rt6,rt1,rt0,rt1,rt0,rt2,rt0,rt2,rt2,rt0,rt2,rt555,rt556,rt557,rt393,(119969080,2242104),rt468] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt1,rt1,rt1,rt132,rt132,rt132,rt0,rt132,rt132,rt132,rt0,rt132,rt558,rt206,rt206,(119969080,2242104),rt468],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt1,rt2,rt0,rt1,rt0,rt42,rt462,rt28,rt0,rt2,rt6,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt161,rt129,rt130,rt393,rt260,rt87] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt1,rt0,rt0,rt18,rt18,rt18,rt1,rt18,rt18,rt18,rt1,rt18,rt131,rt206,rt206,rt260,rt87],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt27,rt29,rt27,rt15,rt1,rt42,rt0,rt28,rt2,rt1,(103720478,2608368),rt2,rt27,rt0,rt0,rt1,rt0,rt1,rt7,rt161,rt129,rt130,rt393,rt260,rt87] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt2,rt1,rt0,rt18,rt18,rt18,rt2,rt18,rt18,rt18,rt0,rt18,rt131,rt206,rt206,rt260,rt87]]
private theorem success : checkAll pk2_21_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_5_4_0 lg mn ≤ 92792844439595925 := by decide +kernel
theorem cert : Cert pk2_21_5_4_0 vx1 92792844439595925 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_5_4_0 92792844439595925 ≤ 95691720004436168 := by decide +kernel
end pk2_21_5_4_0_v

namespace pk2_24_16_0_0_v
private def lg : Ledger := ⟨vx1,![2041572150102,78686179438,11466561500,181672945],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![294032092543,119433597968,2894127949,0],
![0,0,3486608914,0],
![0,0,5505834184,0],
![0,0,0,1070037745],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1473665351388,663315651046,28930846662,184729643],
![17780971077000,0,55515507598,1915583314],
vx0,
![15955587327360,655737509342,23616880425,0],
vx42] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx44
  | some i => match i.val with
    | 1 => ![635935335966,51513250886,12004901990,249721209]
    | 3 => ![585363808968,51513383228,11046669354,249721623]
    | 4 => ![585363808968,51513383228,11046669354,249721623]
    | 5 => ![3370576572068,133719825844,25025492463,385188054]
    | 7 => ![2920077246689,133719825844,25025492463,385188103]
    | 9 => ![2920077246689,133719825844,26205347960,385188054]
    | 10 => vx44
    | 12 => ![3044274327069,135625334212,27459390725,369159654]
    | 13 => vx44
    | 15 => ![3823181845068,133719825844,25025492463,385188054]
    | 16 => ![5416674718068,297938434402,55367526940,352393383]
    | 17 => vx44
    | 18 => ![2920077246689,133719825844,25371485077,385188054]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt6,rt2,rt0,rt1,rt1,rt330,rt0,rt1,rt2,rt1,rt0,rt0,rt0,rt1,rt0,rt1,rt1,(93047412,2927083),rt305,rt362,rt516,rt203,rt204] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt331,rt331,rt331,rt261,rt261,rt261,rt331,rt261,rt261,rt261,rt331,rt261,rt306,rt332,rt332,rt203,rt204],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt39,rt7,rt7,rt0,rt1,rt7,rt1,rt193,rt1,rt0,rt0,rt0,rt2,rt0,rt0,rt1,rt0,rt1,rt2,rt578,rt157,rt207,rt333,rt103,rt104] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt194,rt194,rt194,rt137,rt137,rt137,rt194,rt137,rt137,rt137,rt194,rt137,rt158,rt29,rt29,rt103,rt104],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt39,rt2,rt2,rt1,rt1,rt1,rt7,rt193,rt0,rt0,(175509162,1487584),rt0,rt0,rt6,rt0,rt2,rt6,rt1,rt2,rt578,rt157,rt207,rt333,rt103,rt104] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt194,rt194,rt194,rt137,rt137,rt137,rt194,rt137,rt137,rt137,rt194,rt137,rt158,rt29,rt29,rt103,rt104],
quote90 12055 133719044191 3190935090 229591604 1109930 0 0 [rt2,rt0,rt1,rt2,rt7,rt7,rt0,rt51,rt2,rt0,rt0,rt6,rt1,rt1,rt1,rt2,rt7,rt2,rt39,rt262,(52971894,5242920),(92416309,2948941),rt432,rt395,rt579] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt469,rt469,rt31,rt31,rt31,rt469,rt31,rt31,rt31,rt2,rt31,(139429985,1911093),rt263,rt263,rt395,rt579],
quote90 12055 133719044191 3535312433 229591604 1109930 0 0 [rt0,rt1,rt2,rt1,rt2,rt1,rt2,rt51,rt2,rt2,rt470,rt2,rt0,rt2,rt0,rt2,rt1,rt1,rt2,rt262,rt264,rt433,rt432,rt122,rt123] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt52,rt52,rt31,rt31,rt31,rt52,rt31,rt31,rt31,rt52,rt31,rt265,rt263,rt263,rt122,rt123],
quote90 12055 133719044191 3140774356 202924386 1260521 0 0 [rt0,rt2,rt0,rt0,rt0,rt517,rt1,rt334,rt6,rt7,rt0,rt7,rt0,rt1,rt2,rt0,rt0,rt0,rt0,(100241844,2709207),rt264,rt433,(138774868,1920958),rt122,rt123] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt52,rt52,rt52,rt266,rt266,rt266,rt52,rt266,rt266,rt266,rt52,rt266,rt265,(97639982,2784631),(97639982,2784631),rt122,rt123],
quote90 12055 133719044191 3711264466 229591604 1109930 0 0 [rt0,rt2,rt0,rt2,rt2,rt199,rt0,rt51,rt0,rt1,rt0,rt1,rt0,rt2,rt1,rt6,rt1,rt2,rt2,rt262,rt264,rt433,rt432,rt122,rt123] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt52,rt52,rt52,rt31,rt31,rt31,rt52,rt31,rt31,rt31,rt52,rt31,rt265,rt263,rt263,rt122,rt123],
quote90 12055 135624550159 2815168041 251920946 986500 0 0 [rt1,rt6,rt0,rt1,rt0,(315625114,762661),rt2,(188077967,1383485),rt0,rt1,rt0,rt0,rt0,rt2,rt0,rt1,rt0,rt1,rt2,(103541958,2613543),(49607955,5608320),(91100575,2994512),(140195076,1899571),(114758506,2344073),(128881616,2070983)] [rt232,rt232,rt232,rt232,rt232,rt232,rt232,rt232,rt434,rt434,rt434,rt267,rt267,rt267,rt434,rt267,rt267,rt267,rt434,rt267,rt6,(98639219,2755665),(98639219,2755665),(114758506,2344073),(128881616,2070983)],
quote90 12055 133719044191 3816409988 229591604 1109930 0 0 [rt1,rt2,rt1,rt2,rt2,rt0,rt0,rt51,rt2,rt6,rt0,rt15,rt2,rt15,rt15,rt1,rt15,rt2,rt0,rt262,rt264,rt433,rt432,rt122,rt123] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt52,rt52,rt52,rt31,rt31,rt31,rt6,rt31,rt31,rt31,rt52,rt31,rt265,rt263,rt263,rt122,rt123],
quote90 12055 133719044191 2760109868 229591604 1109930 0 0 [rt0,rt6,rt7,rt0,rt2,rt7,rt1,rt0,rt0,rt7,rt580,rt7,rt2,rt1,rt1,rt1,rt2,rt2,rt6,rt262,(57637929,4808372),(94241331,2885731),rt432,rt395,rt581] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt2,rt2,rt31,rt31,rt31,(185711042,1403088),rt31,rt31,rt31,rt0,rt31,(151711688,1743491),rt263,rt263,rt395,rt581],
quote90 0 297937653583 0 202924386 1260521 0 0 [rt0,rt6,rt6,rt1,rt2,rt7,rt0,rt7,rt0,rt1,rt2,rt2,rt2,rt0,rt6,rt6,rt0,rt0,rt0,(176984421,1475365),(74065689,3710989),(100666705,2696891),(171801119,1518295),(121821113,2206545),(133713389,1997178)] [rt233,rt233,rt233,rt233,rt233,rt233,rt233,rt233,rt7,rt0,rt1,rt268,rt268,rt268,rt7,rt268,rt268,rt268,rt1,rt268,(194952021,1326551),(120876778,2224676),(120876778,2224676),(121821113,2206545),(133713389,1997178)],
quote90 12055 133719044191 3455305080 229591604 1109930 0 0 [rt1,rt1,rt0,rt0,rt2,rt199,rt1,rt51,rt1,rt2,rt580,rt0,rt0,rt2,rt0,rt0,rt1,rt0,rt0,rt262,rt264,rt433,rt432,rt122,rt123] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt52,rt52,rt52,rt31,rt31,rt31,rt52,rt31,rt31,rt31,rt52,rt31,rt265,rt263,rt263,rt122,rt123],
quote90 12055 133719044191 3816409988 232765847 1092004 0 0 [rt0,rt2,rt0,rt2,rt7,rt7,rt1,rt335,rt0,rt0,(190092091,1366803),rt6,rt2,rt0,rt2,rt0,rt0,rt0,rt2,(98047469,2772818),rt264,rt433,(137830517,1935179),rt122,rt123] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt52,rt52,rt52,rt269,rt269,rt269,rt52,rt269,rt269,rt269,rt52,rt269,rt265,(96975549,2803892),(96975549,2803892),rt122,rt123],
quote90 12055 133719044191 3816409988 229591604 1109930 0 0 [rt6,rt27,rt15,rt15,rt0,rt1,rt2,rt51,rt0,rt2,rt580,rt2,rt2,rt2,rt2,rt2,rt1,rt2,rt0,rt262,rt264,rt433,rt432,rt122,rt123] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt52,rt52,rt52,rt31,rt31,rt31,rt52,rt31,rt31,rt31,rt6,rt31,rt265,rt263,rt263,rt122,rt123]]
private theorem success : checkAll pk2_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_16_0_0 lg mn ≤ 127174840549325823 := by decide +kernel
theorem cert : Cert pk2_24_16_0_0 vx1 127174840549325823 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_16_0_0 127174840549325823 ≤ 130321413655863994 := by decide +kernel
end pk2_24_16_0_0_v

namespace pk2_24_24_8_0_v
private def lg : Ledger := ⟨vx1,vx9,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx53,
![0,587487264,0,0],
vx0,
![0,51520297834,0,1292328533],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1502923527930,750235604506,110374780227,72832333],
![16907999857001,0,0,1229788412],
![16787284036942,0,0,5754],
vx27,
![24477427305059,259999250504,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx3
  | some i => match i.val with
    | 1 => ![635935335965,51513252454,12004901819,249721335]
    | 3 => vx45
    | 4 => vx45
    | 5 => vx54
    | 7 => vx3
    | 9 => ![2920077379647,133719825844,26205347760,385188738]
    | 10 => ![2920077379647,133719825844,25025492364,385188738]
    | 12 => ![2920077379647,137290021091,29418167984,457500735]
    | 13 => vx3
    | 15 => ![3823181845068,133719846987,25025492416,385188054]
    | 16 => ![4789701106068,230339957985,66389251842,241192587]
    | 17 => vx3
    | 18 => ![2920077379647,133719825844,25371485281,404964895]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt6,rt2,rt7,rt6,rt1,rt0,rt330,rt2,rt0,rt518,rt2,rt1,rt0,rt1,rt1,rt0,rt0,rt0,rt471,rt228,rt229,rt312,rt169,rt170] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt97,rt97,rt97,rt23,rt23,rt23,rt97,rt23,rt23,rt23,rt97,rt23,rt2,rt336,rt336,rt169,rt170],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt7,rt7,rt2,rt7,rt7,rt7,rt193,rt0,rt0,rt396,rt1,rt0,rt1,rt1,rt1,rt0,rt0,rt1,rt313,rt116,rt117,rt171,rt72,rt73] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt23,rt23,rt23,rt11,rt23,rt23,rt23,rt11,rt23,rt0,rt195,rt195,rt72,rt73],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt2,rt0,rt0,rt1,rt582,rt193,rt6,rt1,rt396,rt1,rt1,rt1,rt0,rt2,rt0,rt1,rt0,rt313,rt116,rt117,rt171,rt72,rt73] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt23,rt23,rt23,rt11,rt23,rt23,rt23,rt11,rt23,rt6,rt195,rt195,rt72,rt73],
quote90 12055 133719044191 3190935090 229591604 1109930 0 0 [rt0,rt2,rt1,rt0,rt1,rt7,rt0,rt51,rt1,rt0,rt126,rt0,rt1,rt6,rt6,rt1,rt337,rt1,(322914599,737048),rt88,rt472,rt473,rt159,rt234,rt397] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt160,rt160,rt160,rt14,rt14,rt14,rt160,rt14,rt14,rt14,rt160,rt14,rt0,rt89,rt89,rt234,rt397],
quote90 12055 133719044191 3535312433 229591604 1109930 0 0 [rt1,rt2,rt0,rt2,rt2,rt1,rt0,rt51,rt2,rt0,rt126,rt6,rt6,rt2,rt1,rt0,rt337,rt0,rt7,rt88,rt74,rt75,rt159,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt0,rt89,rt89,rt53,rt54],
quote90 12055 133719044191 3140774356 240415961 1048804 0 0 [rt0,rt0,rt1,rt0,rt2,rt517,rt0,rt334,rt2,rt0,(172419535,1513173),rt2,rt1,rt0,rt2,rt0,rt1,rt2,rt1,rt474,rt74,rt75,rt583,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt90,rt90,rt90,rt4,rt90,rt90,rt90,rt4,rt90,rt0,rt475,rt475,rt53,rt54],
quote90 12055 133719044191 3711264466 170456489 1529432 0 0 [rt1,rt1,rt2,rt0,rt1,rt1,rt2,rt51,rt7,rt0,rt126,rt2,rt1,rt7,rt7,rt1,rt6,rt1,rt2,rt88,rt74,rt75,rt159,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt0,rt89,rt89,rt53,rt54],
quote90 12055 137289238958 2736903756 202924386 1260521 0 0 [rt6,rt27,rt15,rt6,rt6,rt2,rt15,rt398,rt1,rt2,rt15,rt1,rt29,rt2,rt15,rt2,rt15,rt15,rt6,rt476,rt74,rt75,(166910274,1569928),rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt91,rt91,rt91,rt4,rt91,rt91,rt91,rt4,rt91,rt0,rt477,rt477,rt53,rt54],
quote90 12055 133719044191 3816409988 229591604 1109930 0 0 [rt0,rt0,rt2,rt0,rt1,rt199,rt6,rt51,rt0,rt0,rt470,rt0,rt0,rt2,rt2,rt6,rt1,rt1,rt2,rt88,rt74,rt75,rt159,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt2,rt89,rt89,rt53,rt54],
quote90 12055 133719044191 2760109868 202924386 1260521 0 0 [rt2,rt1,rt1,rt6,rt0,rt1,rt0,rt51,rt0,rt0,rt126,rt1,rt6,rt1,rt7,rt2,rt2,rt2,rt0,rt88,rt478,rt479,rt159,rt234,rt399] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt2,rt338,rt14,rt14,rt14,rt0,rt14,rt14,rt14,rt338,rt14,rt1,rt89,rt89,rt234,rt399],
quote90 0 230339165913 0 170456489 1529432 0 0 [rt0,rt0,rt6,rt0,rt0,rt7,rt0,(451705762,486645),rt0,rt7,(208228188,1230570),rt2,rt1,rt2,rt0,rt0,rt0,rt2,rt0,(194679268,1328810),(64872416,4256618),(93550903,2909644),rt1,rt584,rt585] [rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt1,rt108,rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt108,rt0,rt2,rt586,rt586,rt584,rt585],
quote90 12055 133719044191 3455305080 229591604 1109930 0 0 [rt0,rt0,rt0,rt7,rt2,rt7,rt2,rt51,rt1,rt2,rt2,rt2,rt1,rt2,rt2,rt0,rt6,rt6,rt0,rt88,rt74,rt75,rt159,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt0,rt89,rt89,rt53,rt54],
quote90 12055 133719044191 3816409988 232765847 1092004 0 0 [rt6,rt2,rt0,rt0,rt1,(291626196,846987),rt7,rt335,rt0,rt0,rt6,rt0,rt0,rt6,rt2,rt2,rt1,rt0,rt1,rt480,rt74,rt75,rt587,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt92,rt92,rt92,rt4,rt92,rt92,rt92,rt4,rt92,rt2,rt481,rt481,rt53,rt54],
quote90 12055 133719044191 3816409988 229591604 1109930 0 0 [rt2,rt2,rt15,rt6,rt2,rt7,rt1,rt51,rt2,rt0,rt126,rt0,rt15,rt1,rt1,rt6,rt0,rt0,rt6,rt88,rt74,rt75,rt2,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt2,rt89,rt89,rt53,rt54]]
private theorem success : checkAll pk2_24_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_24_8_0 lg mn ≤ 124269160304876226 := by decide +kernel
theorem cert : Cert pk2_24_24_8_0 vx1 124269160304876226 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_24_8_0 124269160304876226 ≤ 127415733411414397 := by decide +kernel
end pk2_24_24_8_0_v

namespace pk2_24_8_0_0_v
private def lg : Ledger := ⟨vx1,vx9,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,7322334007,3860840716,0],
![0,89328461432,3878891156,0],
![0,0,2173681230,0],
![0,0,0,1163777433],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1623313719930,432800923445,36369551093,149105761],
![17256144161000,272151105213,80186884970,1099869987],
![18720987465752,0,0,0],
![0,636883934260,221218,0],
![24479766135249,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2920077313868,133719825844,25025492428,385188434]
  | some i => match i.val with
    | 1 => ![635935335966,51513263387,12004901817,249721209]
    | 3 => ![585363808968,51513468655,11046669228,249722079]
    | 4 => ![585363808968,51513468655,11046669228,249722079]
    | 5 => ![3370576572069,133719840133,25025492428,385188054]
    | 7 => vx55
    | 9 => ![2920077313868,133719825844,26205347787,385188434]
    | 10 => vx55
    | 12 => ![2920077313868,134518514173,29418167867,404964895]
    | 13 => ![2920077313868,133719825844,25025492428,385188434]
    | 15 => ![3823181845069,133719825844,25025492481,385188054]
    | 16 => ![5037982621069,288319090255,62024646657,299769539]
    | 17 => vx55
    | 18 => ![2920077313868,133719825844,25371484882,385188434]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt0,rt1,rt2,rt7,rt1,rt330,rt6,rt0,(170330969,1530865),rt0,rt0,rt2,rt2,rt0,rt1,rt0,rt0,(87854891,3106927),rt400,rt401,rt482,rt172,rt179] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt97,rt97,rt97,rt270,rt270,rt270,rt97,rt270,rt270,rt270,rt97,rt270,rt435,rt172,rt172,rt172,rt179],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt7,rt7,rt0,rt7,rt7,rt1,rt193,rt2,rt2,rt588,rt1,rt0,rt2,rt1,rt0,rt6,rt2,rt0,rt589,rt235,rt236,rt314,rt50,rt83] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt138,rt138,rt138,rt11,rt138,rt138,rt138,rt11,rt138,rt245,rt50,rt50,rt50,rt83],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt0,rt0,rt2,rt0,rt7,rt7,rt193,rt6,rt2,rt588,rt0,rt6,rt7,rt1,rt0,rt0,rt2,rt1,rt589,rt235,rt236,rt314,rt50,rt83] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt138,rt138,rt138,rt11,rt138,rt138,rt138,rt11,rt138,rt245,rt50,rt50,rt50,rt83],
quote90 12055 133719044191 3190935090 229591604 1109930 0 0 [rt0,rt0,rt1,rt6,rt6,rt1,rt7,rt51,rt0,rt0,rt0,rt1,rt0,rt2,rt0,rt6,(253180439,982075),rt1,rt7,rt271,(51483402,5400069),(89717879,3042402),rt0,rt208,(133300993,2003388)] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt160,rt2,rt160,rt32,rt32,rt32,rt2,rt32,rt32,rt32,rt2,rt32,(164305128,1599678),rt208,rt208,rt208,(133300993,2003388)],
quote90 12055 133719044191 3535312433 229591604 1109930 0 0 [rt0,rt0,rt0,rt0,rt6,rt1,rt0,rt51,rt1,rt0,rt436,rt0,rt6,rt0,rt2,rt1,rt7,rt0,rt7,rt271,rt237,rt238,rt590,rt239,rt240] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt32,rt32,rt4,rt32,rt32,rt32,rt4,rt32,rt2,rt208,rt208,rt239,rt240],
quote90 12055 133719044191 3140774356 240415961 1048804 0 0 [rt6,rt0,rt6,rt1,rt2,rt517,rt0,rt334,rt0,rt0,rt0,rt2,rt1,rt1,rt2,rt2,rt6,rt1,rt0,(95049323,2859729),rt237,rt238,(172905020,1509152),rt239,rt240] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt272,rt272,rt272,rt4,rt272,rt272,rt272,rt4,rt272,rt437,(121653451,2209764),(121653451,2209764),rt239,rt240],
quote90 12055 133719044191 3711264466 202924386 1260521 0 0 [rt0,rt1,rt7,rt0,rt0,rt2,rt0,rt51,rt7,rt2,rt436,rt1,rt0,rt7,rt7,rt0,rt0,rt6,rt0,rt271,rt237,rt238,rt590,rt239,rt240] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt32,rt32,rt4,rt32,rt32,rt32,rt4,rt32,rt437,rt208,rt208,rt239,rt240],
quote90 12055 134517712286 2867205319 250671290 990891 0 0 [rt192,rt27,rt192,rt6,rt27,rt2,rt27,rt398,rt0,rt2,rt6,rt0,rt6,rt2,rt6,rt1,rt15,rt15,rt6,(103504114,2614640),rt237,rt238,rt0,rt239,rt240] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt273,rt273,rt273,rt4,rt273,rt273,rt273,rt4,rt273,rt2,(124213467,2160611),(124213467,2160611),rt239,rt240],
quote90 12055 133719044191 3816409988 229591604 1109930 0 0 [rt1,rt2,rt0,rt2,rt2,rt199,rt0,rt51,rt0,rt2,rt0,rt6,rt0,rt1,rt0,rt2,rt2,rt2,rt0,rt271,rt237,rt238,rt0,rt239,rt240] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt32,rt32,rt4,rt32,rt32,rt32,rt4,rt32,rt2,rt208,rt208,rt239,rt240],
quote90 12055 133719044191 2760109868 229591604 1109930 0 0 [rt0,rt1,rt2,rt0,rt2,rt1,rt0,rt51,rt2,rt7,rt436,rt7,rt6,rt1,rt7,rt6,rt0,rt1,rt0,rt271,(56149437,4939686),(91542901,2979192),rt590,rt208,(134222796,1989507)] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt591,rt591,rt32,rt32,rt32,rt6,rt32,rt32,rt32,rt2,rt32,rt2,rt208,rt208,rt208,(134222796,1989507)],
quote90 0 288318309436 0 250671290 990891 0 0 [rt0,rt0,rt15,rt2,rt1,rt7,rt6,rt1,rt1,rt2,rt0,rt1,rt6,rt6,rt1,rt1,rt0,rt1,rt0,(189310636,1373275),(68673157,4014438),(96441291,2819379),(213470477,1200967),(126934082,2108375),(136696932,1952249)] [rt180,rt180,rt180,rt180,rt180,rt180,rt180,rt180,rt180,rt1,rt1,rt274,rt274,rt274,rt180,rt274,rt274,rt274,rt1,rt274,rt1,(150194725,1760814),(150194725,1760814),(126934082,2108375),(136696932,1952249)],
quote90 12055 133719044191 3455305080 229591604 1109930 0 0 [rt2,rt1,rt2,rt0,rt2,rt199,rt0,rt51,rt0,rt0,rt0,rt1,rt1,rt0,rt1,rt0,rt1,rt0,rt2,rt271,rt237,rt238,rt590,rt239,rt240] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt32,rt32,rt4,rt32,rt32,rt32,rt4,rt32,rt437,rt208,rt208,rt239,rt240],
quote90 12055 133719044191 3816409988 232765847 1092004 0 0 [rt6,rt1,rt2,rt6,rt39,rt7,rt39,rt335,rt6,rt6,rt0,rt1,rt2,rt0,rt1,rt0,rt0,rt0,rt1,(92854948,2933749),rt237,rt238,(171960668,1516974),rt239,rt240] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt275,rt275,rt275,rt4,rt275,rt275,rt275,rt4,rt275,rt2,(120989018,2222521),(120989018,2222521),rt239,rt240],
quote90 12055 133719044191 3816409988 202924386 1260521 0 0 [rt29,rt6,rt15,rt15,rt2,rt199,rt0,rt51,rt0,rt6,rt2,rt0,rt29,rt0,rt1,rt6,rt1,rt0,rt6,rt271,rt237,rt238,rt2,rt239,rt240] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt32,rt32,rt4,rt32,rt32,rt32,rt4,rt32,rt6,rt208,rt208,rt239,rt240]]
private theorem success : checkAll pk2_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_8_0_0 lg mn ≤ 126712601357173473 := by decide +kernel
theorem cert : Cert pk2_24_8_0_0 vx1 126712601357173473 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_8_0_0 126712601357173473 ≤ 129859174463711644 := by decide +kernel
end pk2_24_8_0_0_v

namespace pk2_24_8_8_0_v
private def lg : Ledger := ⟨vx1,vx9,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,67183130656,2894127949,0],
![0,0,4467135004,0],
![0,0,227624653,0],
vx46,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1502923527930,479581674134,51629579006,72832333],
![16907999857001,270653930373,58745201221,1229788891],
vx56,
![16787284036942,621068023195,0,0],
![24477427305059,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx3
  | some i => match i.val with
    | 1 => ![635935335965,51513252455,12004901817,249721335]
    | 3 => ![585363808968,51513487353,11046669224,249721383]
    | 4 => ![585363808968,51513487353,11046669224,249721383]
    | 5 => ![3370576572068,133719825844,25025492395,385188103]
    | 7 => vx3
    | 9 => ![2920077379647,133719825844,26205347758,385188738]
    | 10 => vx3
    | 12 => ![2920077379647,137290021092,29418167982,385188738]
    | 13 => vx3
    | 15 => ![3823181845068,133719825844,25025492414,385188054]
    | 16 => ![4526249212070,244770346376,71020536519,352393383]
    | 17 => vx3
    | 18 => ![2920077379647,133719825844,25371485289,404964895]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt0,rt1,rt0,rt1,rt0,rt330,rt2,rt1,rt518,rt1,rt1,rt2,rt0,rt0,rt0,rt0,rt2,rt471,rt228,rt229,rt312,rt169,rt170] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt97,rt97,rt97,rt23,rt23,rt23,rt97,rt23,rt23,rt23,rt97,rt23,rt438,rt276,rt276,rt169,rt170],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt39,rt1,rt2,rt1,rt1,rt7,rt193,rt2,rt2,rt396,rt0,rt0,rt0,rt0,rt1,rt2,rt2,rt0,rt313,rt116,rt117,rt171,rt72,rt73] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt23,rt23,rt23,rt11,rt23,rt23,rt23,rt11,rt23,rt324,rt139,rt139,rt72,rt73],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt0,rt6,rt0,rt0,rt7,rt1,rt193,rt0,rt2,rt396,rt0,rt0,rt6,rt0,rt0,rt1,rt1,rt0,rt313,rt116,rt117,rt171,rt72,rt73] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt23,rt23,rt23,rt11,rt23,rt23,rt23,rt11,rt23,rt324,rt139,rt139,rt72,rt73],
quote90 12055 133719044191 3190935090 229591604 1109930 0 0 [rt0,rt2,rt6,rt2,rt2,rt7,rt0,rt51,rt1,rt1,rt470,rt1,rt0,rt6,rt0,rt0,rt337,rt0,rt1,rt88,rt472,rt473,rt159,rt234,rt397] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt160,rt160,rt14,rt14,rt14,rt6,rt14,rt14,rt14,rt160,rt14,rt0,rt277,rt277,rt234,rt397],
quote90 12055 133719044191 3535312433 229591604 1109930 0 0 [rt0,rt1,rt0,rt0,rt0,rt7,rt1,rt51,rt0,rt0,rt2,rt2,rt6,rt0,rt7,rt0,rt1,rt2,rt2,rt88,rt74,rt75,rt159,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt339,rt277,rt277,rt53,rt54],
quote90 12055 133719044191 3140774356 240415961 1048804 0 0 [rt7,rt1,rt2,rt0,rt0,rt1,rt0,rt334,rt2,rt7,rt2,rt1,rt2,rt7,rt1,rt2,rt0,rt7,rt6,rt474,rt74,rt75,rt583,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt90,rt90,rt90,rt4,rt90,rt90,rt90,rt4,rt90,rt6,(114875617,2341280),(114875617,2341280),rt53,rt54],
quote90 12055 133719044191 3711264466 229591604 1109930 0 0 [rt7,rt0,rt0,rt2,rt0,rt199,rt1,rt51,rt0,rt1,rt126,rt2,rt2,rt6,rt2,rt0,rt1,rt1,rt2,rt88,rt74,rt75,rt159,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt2,rt277,rt277,rt53,rt54],
quote90 12055 137289238958 2736903756 269891377 923357 0 0 [rt2,rt1,rt0,rt6,rt0,rt39,rt1,rt398,rt2,rt1,rt0,rt0,rt2,rt1,rt0,rt0,rt2,rt6,rt1,rt476,rt74,rt75,(166910274,1569928),rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt91,rt91,rt91,rt4,rt91,rt91,rt91,rt4,rt91,rt2,(117435633,2290746),(117435633,2290746),rt53,rt54],
quote90 12055 133719044191 3816409988 229591604 1109930 0 0 [rt1,rt0,rt0,rt0,rt1,rt2,rt2,rt51,rt6,rt27,rt2,rt0,rt6,rt6,rt27,rt1,rt2,rt0,rt2,rt88,rt74,rt75,rt159,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt0,rt277,rt277,rt53,rt54],
quote90 12055 133719044191 2760109868 229591604 1109930 0 0 [rt0,rt2,rt0,rt2,rt0,rt1,rt2,rt51,rt6,rt1,rt2,rt7,rt6,rt0,rt7,rt0,rt0,rt1,rt2,rt88,rt478,rt479,rt159,rt234,rt399] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt0,rt338,rt14,rt14,rt14,rt0,rt14,rt14,rt14,rt0,rt14,rt2,rt277,rt277,rt234,rt399],
quote90 0 244769543432 0 250671290 990891 0 0 [rt2,rt1,rt6,rt0,rt2,rt7,rt0,rt1,rt1,rt1,rt2,rt0,rt2,rt0,rt2,rt0,rt6,rt1,rt2,rt1,(62156419,4447824),(92488598,2946437),rt1,(118259225,2274933),(130757400,2041692)] [rt325,rt325,rt325,rt325,rt325,rt325,rt325,rt325,rt1,rt325,rt1,rt439,rt439,rt439,rt325,rt439,rt439,rt439,rt325,rt439,(264599873,941950),(150584931,1756358),(150584931,1756358),(118259225,2274933),(130757400,2041692)],
quote90 12055 133719044191 3455305080 229591604 1109930 0 0 [rt2,rt1,rt1,rt1,rt1,rt199,rt2,rt51,rt2,rt1,rt126,rt2,rt6,rt1,rt6,rt0,rt2,rt2,rt2,rt88,rt74,rt75,rt159,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt2,rt277,rt277,rt53,rt54],
quote90 12055 133719044191 3816409988 232765847 1092004 0 0 [rt1,rt0,rt2,rt2,rt7,rt7,rt7,rt335,rt0,rt0,rt6,rt1,rt0,rt0,rt0,rt0,rt2,rt0,rt2,rt480,rt74,rt75,rt587,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt92,rt92,rt92,rt4,rt92,rt92,rt92,rt4,rt92,rt339,(114211185,2357123),(114211185,2357123),rt53,rt54],
quote90 12055 133719044191 3816409988 229591604 1109930 0 0 [rt2,rt6,rt6,rt2,rt0,rt7,rt0,rt51,rt2,rt1,rt126,rt0,rt6,rt2,rt2,rt1,rt0,rt0,rt2,rt88,rt74,rt75,rt159,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt0,rt277,rt277,rt53,rt54]]
private theorem success : checkAll pk2_24_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_8_8_0 lg mn ≤ 124211107384164088 := by decide +kernel
theorem cert : Cert pk2_24_8_8_0 vx1 124211107384164088 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_8_8_0 124211107384164088 ≤ 127357680490702259 := by decide +kernel
end pk2_24_8_8_0_v

namespace pk2_25_16_16_0_v
private def lg : Ledger := ⟨vx1,vx9,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![294032092542,119433597968,7361262952,0],
![0,0,4525308095,0],
vx0,
![0,0,0,1070037745],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1473665351388,390876206315,28930846662,2772288479],
![19090484699017,236287566018,37576456769,0],
vx0,
![12573960804294,448189766995,33814269229,0],
![24615451164691,243699621061,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx28
  | some i => match i.val with
    | 1 => ![635935335965,51513250886,12004901708,249721209]
    | 3 => ![585363842950,51513399081,11046669530,249722046]
    | 4 => ![585363842950,51513399081,11046669530,249722046]
    | 5 => ![3370576572068,133719825844,25025492540,385188054]
    | 7 => vx28
    | 9 => ![2920077246690,133719825844,26205347764,385188054]
    | 10 => vx28
    | 12 => ![3044274361053,135625334212,27459390692,404964895]
    | 13 => vx28
    | 15 => ![3823181849053,133719825844,25025492540,385188054]
    | 16 => ![5416674718068,297938434402,55367527140,247062983]
    | 17 => vx28
    | 18 => ![2920077246690,133719825844,25371484948,385188054]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt1,rt1,rt1,rt7,rt0,rt330,rt0,rt0,rt2,rt0,rt1,rt0,rt0,rt0,rt2,rt0,rt0,(93047412,2927083),rt305,rt592,(115362711,2330546),rt166,rt167] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt331,rt331,rt331,rt261,rt261,rt261,rt331,rt261,rt261,rt261,rt331,rt261,rt306,rt483,rt483,rt166,rt167],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt0,rt1,rt1,rt7,rt1,rt7,rt193,rt2,rt0,rt0,rt1,rt6,rt2,rt1,rt2,rt0,rt6,rt0,rt578,rt157,rt29,rt484,rt70,rt71] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt194,rt194,rt194,rt137,rt137,rt137,rt194,rt137,rt137,rt137,rt194,rt137,rt158,rt315,rt315,rt70,rt71],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt39,rt6,rt1,rt1,rt2,rt7,rt7,rt193,rt7,rt1,rt0,rt2,rt2,rt0,rt1,rt6,rt1,rt1,rt1,rt578,rt157,rt29,rt484,rt70,rt71] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt194,rt194,rt194,rt137,rt137,rt137,rt194,rt137,rt137,rt137,rt194,rt137,rt158,rt315,rt315,rt70,rt71],
quote90 12055 133719044191 3190935090 229591604 1109930 0 0 [rt1,rt2,rt1,rt2,rt0,rt199,rt2,rt51,rt2,rt2,rt2,rt2,rt2,rt2,rt6,rt2,rt7,rt2,rt7,rt262,(52971894,5242920),(97696606,2782989),rt440,rt316,rt485] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt469,rt469,rt469,rt31,rt31,rt31,rt2,rt31,rt31,rt31,rt2,rt31,(139429985,1911093),rt278,rt278,rt316,rt485],
quote90 12055 133719044191 3535312433 229591604 1109930 0 0 [rt2,rt2,rt1,rt2,rt0,rt1,rt2,rt51,rt7,rt0,rt2,rt1,rt2,rt2,rt0,rt0,(267478685,931835),rt6,rt1,rt262,rt264,rt441,rt440,rt78,rt79] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt52,rt52,rt52,rt31,rt31,rt31,rt52,rt31,rt31,rt31,rt52,rt31,rt265,rt278,rt278,rt78,rt79],
quote90 12055 133719044191 3140774356 202924386 1260521 0 0 [rt0,rt0,rt0,rt2,rt0,rt1,rt0,rt334,rt2,rt39,rt0,rt1,rt0,rt7,rt0,rt1,rt0,rt2,rt1,(100241844,2709207),rt264,rt441,(118458843,2271100),rt78,rt79] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt52,rt52,rt52,rt266,rt266,rt266,rt52,rt266,rt266,rt266,rt52,rt266,rt265,(83345936,3285366),(83345936,3285366),rt78,rt79],
quote90 12055 133719044191 3711264466 229591604 1109930 0 0 [rt1,rt2,rt0,rt1,rt1,rt7,rt0,rt51,rt0,rt0,rt2,rt2,rt0,rt1,rt0,rt0,rt0,rt2,rt0,rt262,rt264,rt441,rt440,rt78,rt79] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt52,rt52,rt52,rt31,rt31,rt31,rt52,rt31,rt31,rt31,rt52,rt31,rt265,rt278,rt278,rt78,rt79],
quote90 12055 135624550159 2815168041 250671290 990891 0 0 [rt2,rt15,rt29,rt15,rt2,rt2,rt2,(188077967,1383485),rt2,rt15,rt6,rt0,rt2,rt0,rt15,rt2,rt27,rt15,rt15,(103541958,2613543),(49607955,5608320),(96380872,2821130),(119879050,2243832),(108589851,2491153),(124423356,2156581)] [rt232,rt232,rt232,rt232,rt232,rt232,rt232,rt232,rt2,rt6,rt434,rt267,rt267,rt267,rt434,rt267,rt267,rt267,rt6,rt267,(130575591,2044430),(84345174,3244613),(84345174,3244613),(108589851,2491153),(124423356,2156581)],
quote90 12055 133719044191 3816409988 229591604 1109930 0 0 [rt6,rt0,rt0,rt2,rt0,rt7,rt7,rt51,rt2,rt0,rt580,rt6,rt0,rt0,rt1,rt0,rt2,rt1,rt2,rt262,rt264,rt441,rt440,rt78,rt79] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt52,rt52,rt52,rt31,rt31,rt31,rt52,rt31,rt31,rt31,rt52,rt31,rt265,rt278,rt278,rt78,rt79],
quote90 12055 133719044191 2760109868 229591604 1109930 0 0 [rt6,rt0,rt1,rt1,rt0,rt1,rt0,rt51,rt2,rt7,rt0,rt7,rt0,rt1,rt1,rt2,rt2,rt0,rt6,rt262,(57637929,4808372),(99521628,2730085),rt440,rt316,rt486] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt2,rt0,rt31,rt31,rt31,rt2,rt31,rt31,rt31,(185711042,1403088),rt31,(151711688,1743491),rt278,rt278,rt316,rt486],
quote90 0 297937653583 0 250671290 990891 0 0 [rt2,rt2,rt15,rt1,rt0,rt7,rt2,rt7,rt2,rt1,rt1,rt1,rt0,rt6,rt2,rt0,rt6,rt0,rt1,(176984421,1475365),(74065689,3710989),(105947001,2554167),(151485093,1746078),(115652458,2324983),(129255129,2064314)] [rt233,rt233,rt233,rt233,rt233,rt233,rt233,rt233,rt1,(257587124,966591),rt1,rt268,rt268,rt268,rt7,rt268,rt268,rt268,rt7,rt268,(194952021,1326551),(106582733,2539009),(106582733,2539009),(115652458,2324983),(129255129,2064314)],
quote90 12055 133719044191 3455305080 229591604 1109930 0 0 [rt7,rt0,rt2,rt0,rt2,rt7,rt0,rt51,rt2,rt0,rt2,rt0,rt1,rt0,rt0,rt0,rt1,rt0,rt2,rt262,rt264,rt441,rt440,rt78,rt79] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt52,rt52,rt52,rt31,rt31,rt31,rt52,rt31,rt31,rt31,rt52,rt31,rt265,rt278,rt278,rt78,rt79],
quote90 12055 133719044191 3816409988 232765847 1092004 0 0 [rt6,rt1,rt0,rt7,rt7,rt7,rt1,rt335,rt2,rt6,rt0,rt2,rt1,rt2,rt0,rt0,rt2,rt1,rt2,(98047469,2772818),rt264,rt441,(117514491,2289232),rt78,rt79] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt52,rt52,rt52,rt269,rt269,rt269,rt52,rt269,rt269,rt269,rt52,rt269,rt265,(82681504,3312465),(82681504,3312465),rt78,rt79],
quote90 12055 133719044191 3816409988 229591604 1109930 0 0 [rt15,rt2,rt29,rt6,rt1,rt7,rt1,rt51,rt2,rt6,rt0,rt2,rt2,rt6,rt0,rt0,rt0,rt0,rt1,rt262,rt264,rt441,rt440,rt78,rt79] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt52,rt52,rt52,rt31,rt31,rt31,rt52,rt31,rt31,rt31,rt52,rt31,rt265,rt278,rt278,rt78,rt79]]
private theorem success : checkAll pk2_25_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_16_16_0 lg mn ≤ 122172255805525561 := by decide +kernel
theorem cert : Cert pk2_25_16_16_0 vx1 122172255805525561 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_16_16_0 122172255805525561 ≤ 125167453218890188 := by decide +kernel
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
private def lg : Ledger := ⟨vx1,vx9,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,15075345559,7361262952,0],
![0,81575449880,0,0],
![0,0,2552150149,0],
![0,0,0,1163777433],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1623313719930,704952028658,39039241690,1403914524],
![17256144161000,0,70154205317,0],
vx0,
![16624797967360,636883934260,842945625,0],
vx42] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx29
  | some i => match i.val with
    | 1 => ![635935335966,51513263387,12004901549,249721209]
    | 3 => ![585363808968,51513468655,11046669229,249721838]
    | 4 => ![585363808968,51513468655,11046669229,249721838]
    | 5 => ![3370576572069,133719825844,25025492849,385188054]
    | 7 => vx29
    | 9 => ![2920077234070,133719825844,26205347344,385188193]
    | 10 => vx29
    | 12 => ![2920077234070,134518514173,29418167789,457500735]
    | 13 => vx29
    | 15 => ![3823181845069,133719836141,25025492849,385188054]
    | 16 => ![5037982721940,206896040096,62024646211,299769539]
    | 17 => vx29
    | 18 => ![2920077234070,133719825844,25371485054,385188193]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt6,rt1,rt0,rt7,rt1,rt330,rt6,rt0,(170330969,1530865),rt0,rt2,rt1,rt0,rt2,rt6,rt0,rt0,(87854891,3106927),rt400,rt401,(161470282,1632051),rt203,rt204] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt97,rt97,rt97,rt270,rt270,rt270,rt97,rt270,rt270,rt270,rt97,rt270,rt435,(113608149,2371501),(113608149,2371501),rt203,rt204],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt7,rt0,rt2,rt7,rt7,rt1,rt193,rt1,rt0,rt588,rt2,rt1,rt0,rt1,rt0,rt1,rt0,rt0,rt589,rt235,rt236,(160385081,1644444),rt103,rt104] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt138,rt138,rt138,rt11,rt138,rt138,rt138,rt11,rt138,rt245,rt593,rt593,rt103,rt104],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt0,rt2,rt0,rt7,rt7,rt193,rt2,rt0,rt588,rt2,rt2,rt0,rt0,rt0,rt0,rt2,rt1,rt589,rt235,rt236,(160385081,1644444),rt103,rt104] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt138,rt138,rt138,rt11,rt138,rt138,rt138,rt11,rt138,rt245,rt593,rt593,rt103,rt104],
quote90 12055 133719044191 3190935090 229591604 1109930 0 0 [rt2,rt0,rt0,rt0,rt0,rt1,rt2,rt51,rt0,rt0,rt436,rt6,rt1,rt2,rt2,rt0,rt7,rt0,rt1,rt271,(51483402,5400069),(89717879,3042402),rt442,rt395,rt579] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt160,rt160,rt160,rt32,rt32,rt32,rt160,rt32,rt32,rt32,rt160,rt32,rt2,rt279,rt279,rt395,rt579],
quote90 12055 133719044191 3535312433 229591604 1109930 0 0 [rt1,rt0,rt0,rt0,rt2,rt7,rt1,rt51,rt2,rt6,rt436,rt0,rt0,rt1,rt1,rt1,rt1,rt1,rt0,rt271,rt237,rt238,rt442,rt122,rt123] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt32,rt32,rt4,rt32,rt32,rt32,rt4,rt32,rt2,rt279,rt279,rt122,rt123],
quote90 12055 133719044191 3140774356 240415961 1048804 0 0 [rt0,rt1,rt1,rt0,rt1,rt7,rt1,rt334,rt1,rt7,rt0,rt7,rt1,rt7,rt1,rt2,rt0,rt1,rt0,(95049323,2859729),rt237,rt238,(164566414,1596694),rt122,rt123] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt272,rt272,rt272,rt4,rt272,rt272,rt272,rt4,rt272,rt6,(115786543,2322408),(115786543,2322408),rt122,rt123],
quote90 12055 133719044191 3711264466 229591604 1109930 0 0 [rt2,rt2,rt2,rt1,rt1,rt7,rt6,rt51,rt1,rt2,rt470,rt0,rt2,rt6,rt2,rt1,rt1,rt6,rt6,rt271,rt237,rt238,rt442,rt122,rt123] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt32,rt32,rt4,rt32,rt32,rt32,rt4,rt32,rt437,rt279,rt279,rt122,rt123],
quote90 12055 134517712286 2867205319 202924386 1260521 0 0 [rt0,rt29,rt15,rt2,rt6,rt0,rt27,rt398,rt0,rt15,rt15,rt1,rt15,rt0,rt2,rt0,rt15,rt6,rt6,(103504114,2614640),rt237,rt238,(168204942,1555144),rt122,rt123] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt273,rt273,rt273,rt4,rt273,rt273,rt273,rt4,rt273,rt437,(118346559,2273256),(118346559,2273256),rt122,rt123],
quote90 12055 133719044191 3816409988 229591604 1109930 0 0 [rt2,rt0,rt2,rt7,rt1,rt199,rt2,rt51,rt6,rt0,rt436,rt2,rt2,rt1,rt2,rt0,rt1,rt1,rt0,rt271,rt237,rt238,rt442,rt122,rt123] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt32,rt32,rt4,rt32,rt32,rt32,rt4,rt32,rt437,rt279,rt279,rt122,rt123],
quote90 12055 133719044191 2760109868 229591604 1109930 0 0 [rt2,rt1,rt2,rt0,rt1,rt0,rt6,rt51,rt1,rt7,rt436,rt7,rt2,rt0,(311954478,775559),rt0,rt0,rt2,rt2,rt271,(56149437,4939686),(91542901,2979192),rt442,rt395,rt581] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt2,rt591,rt32,rt32,rt32,rt2,rt32,rt32,rt32,rt591,rt32,rt0,rt279,rt279,rt395,rt581],
quote90 0 206895237233 0 250671290 990891 0 0 [rt2,rt2,rt6,rt2,rt2,rt1,rt0,rt7,rt0,rt0,rt0,rt1,rt2,rt2,rt0,rt1,rt0,rt0,rt1,(189310636,1373275),(68673157,4014438),(96441291,2819379),rt1,(120693752,2228190),(132942122,2008792)] [rt180,rt180,rt180,rt180,rt180,rt180,rt180,rt180,rt180,rt180,rt1,rt274,rt274,rt274,rt180,rt274,rt274,rt274,rt180,rt274,rt0,(144327817,1837337),(144327817,1837337),(120693752,2228190),(132942122,2008792)],
quote90 12055 133719044191 3455305080 229591604 1109930 0 0 [rt0,rt0,rt1,rt2,rt0,rt199,rt2,rt51,rt0,rt0,rt470,rt0,rt0,rt1,rt1,rt0,rt1,rt1,rt1,rt271,rt237,rt238,rt442,rt122,rt123] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt32,rt32,rt4,rt32,rt32,rt32,rt4,rt32,rt2,rt279,rt279,rt122,rt123],
quote90 12055 133719044191 3816409988 232765847 1092004 0 0 [rt0,rt0,rt6,rt2,rt7,rt1,rt7,rt335,rt6,rt1,rt0,rt6,rt1,rt2,rt2,rt2,rt1,rt0,rt1,(92854948,2933749),rt237,rt238,(163622062,1607479),rt122,rt123] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt275,rt275,rt275,rt4,rt275,rt275,rt275,rt4,rt275,rt2,(115122111,2335403),(115122111,2335403),rt122,rt123],
quote90 12055 133719044191 3816409988 229591604 1109930 0 0 [rt6,rt15,rt15,rt27,rt6,rt7,rt0,rt51,rt1,rt0,rt0,rt0,rt27,rt0,rt0,rt0,rt0,rt1,rt1,rt271,rt237,rt238,rt442,rt122,rt123] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt32,rt32,rt32,rt4,rt32,rt32,rt32,rt4,rt32,rt437,rt279,rt279,rt122,rt123]]
private theorem success : checkAll pk2_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_0_0 lg mn ≤ 121997234930919808 := by decide +kernel
theorem cert : Cert pk2_25_24_0_0 vx1 121997234930919808 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_0_0 121997234930919808 ≤ 124992432344284435 := by decide +kernel
end pk2_25_24_0_0_v

namespace pk2_25_24_24_0_v
private def lg : Ledger := ⟨vx1,vx9,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,5181182243,2894127949,0],
![0,62001948414,4694759656,0],
vx0,
vx46,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1502923527930,479581674134,55454826844,1459949131],
![16907999857001,270653930373,48321459480,0],
![15021219562310,0,0,0],
![0,377368402134,842969779,0],
![24615451164691,243699621061,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx30
  | some i => match i.val with
    | 1 => ![635935335965,51513252454,12004901727,249721335]
    | 3 => ![585363808968,51513487352,11046669244,249721531]
    | 4 => ![585363808968,51513487352,11046669244,249721531]
    | 5 => ![3370576572068,133719826849,25025492849,385188054]
    | 7 => vx30
    | 9 => ![2920077234070,133719825844,26205347783,385189141]
    | 10 => vx30
    | 12 => ![2920077234070,137290021091,29418167718,404964895]
    | 13 => vx30
    | 15 => ![3823181845068,133719826849,25025492849,385188054]
    | 16 => ![4498833759069,246271996558,71502480563,287800799]
    | 17 => vx30
    | 18 => ![2920077234070,133719825844,25371485054,385189141]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt6,rt2,rt0,rt7,rt1,rt330,rt1,rt0,rt6,rt2,rt0,rt6,rt0,rt2,rt0,rt1,rt0,rt471,rt228,rt229,(152702801,1732172),rt166,rt167] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt97,rt97,rt97,rt23,rt23,rt23,rt97,rt23,rt23,rt23,rt97,rt23,rt438,rt594,rt594,rt166,rt167],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt39,rt7,rt1,rt1,rt7,(258772699,962425),rt7,rt193,rt0,rt2,rt396,rt0,rt0,rt2,rt0,rt0,rt2,rt0,rt0,rt313,rt116,rt117,rt595,rt70,rt71] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt23,rt23,rt23,rt11,rt23,rt23,rt23,rt11,rt23,rt0,rt402,rt402,rt70,rt71],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt0,rt0,rt0,rt1,rt1,rt1,rt193,rt0,rt6,rt2,rt0,rt1,rt1,rt0,rt2,rt1,rt1,rt0,rt313,rt116,rt117,rt595,rt70,rt71] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt23,rt23,rt23,rt11,rt23,rt23,rt23,rt11,rt23,rt0,rt402,rt402,rt70,rt71],
quote90 12055 133719044191 3190935090 229591604 1109930 0 0 [rt1,rt0,rt2,rt0,rt1,rt7,rt1,rt0,rt0,rt0,rt126,rt1,rt0,rt0,rt0,rt0,rt1,rt1,rt7,rt88,rt472,rt473,rt307,rt316,rt485] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt160,rt160,rt14,rt14,rt14,rt2,rt14,rt14,rt14,rt160,rt14,rt1,rt140,rt140,rt316,rt485],
quote90 12055 133719044191 3535312433 229591604 1109930 0 0 [rt0,rt2,rt0,rt1,rt2,rt7,rt0,rt51,rt0,rt1,rt2,rt1,rt1,rt1,rt0,rt0,rt337,rt6,rt1,rt88,rt74,rt75,rt307,rt78,rt79] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt6,rt140,rt140,rt78,rt79],
quote90 12055 133719044191 3140774356 202924386 1260521 0 0 [rt2,rt2,rt0,rt0,rt1,rt7,rt0,rt334,rt0,rt1,rt2,rt1,rt0,rt7,rt0,rt1,rt0,rt2,rt2,rt474,rt74,rt75,(155798933,1696816),rt78,rt79] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt90,rt90,rt90,rt4,rt90,rt90,rt90,rt4,rt90,rt0,rt596,rt596,rt78,rt79],
quote90 12055 133719044191 3711264466 229591604 1109930 0 0 [rt0,rt0,rt6,rt2,rt2,rt199,rt1,rt51,rt1,rt6,rt126,rt2,rt1,rt0,rt2,rt0,rt2,rt1,rt0,rt88,rt74,rt75,rt307,rt78,rt79] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt339,rt140,rt140,rt78,rt79],
quote90 12055 137289238958 2736903756 202924386 1260521 0 0 [rt6,rt6,rt15,rt15,rt6,rt2,rt2,rt398,rt0,rt15,rt6,rt0,rt15,rt0,rt29,rt0,rt6,rt2,rt29,rt476,rt74,rt75,rt2,rt78,rt79] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt6,rt4,rt4,rt91,rt91,rt91,rt4,rt91,rt91,rt91,rt4,rt91,rt339,rt597,rt597,rt78,rt79],
quote90 12055 133719044191 3816409988 229591604 1109930 0 0 [rt1,rt1,rt0,rt2,rt1,rt199,rt1,rt51,rt0,rt1,rt126,rt2,rt1,rt1,rt1,rt1,rt0,rt2,rt0,rt88,rt74,rt75,rt307,rt78,rt79] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt339,rt140,rt140,rt78,rt79],
quote90 12055 133719044191 2760109868 202924386 1260521 0 0 [rt6,rt0,rt2,rt2,rt2,rt7,rt1,rt51,rt1,rt1,rt126,rt7,rt2,rt0,(291199786,848485),rt0,rt0,rt0,rt1,rt88,rt478,rt479,rt307,rt316,rt486] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt338,rt338,rt14,rt14,rt14,rt338,rt14,rt14,rt14,rt0,rt14,rt6,rt140,rt140,rt316,rt486],
quote90 0 246271209227 0 250671290 990891 0 0 [rt6,rt2,rt2,rt0,rt1,rt7,rt1,rt7,rt0,rt0,(177829349,1468367),rt0,rt0,rt2,rt0,rt6,rt0,rt1,rt2,rt1,(61873784,4467722),(92378052,2950266),(207098064,1236952),(112920057,2387907),(127385799,2099703)] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt443,rt443,rt443,rt1,rt443,rt443,rt443,rt1,rt443,rt7,(145711221,1816504),(145711221,1816504),(112920057,2387907),(127385799,2099703)],
quote90 12055 133719044191 3455305080 229591604 1109930 0 0 [rt2,rt1,rt0,rt0,rt2,rt199,rt1,rt51,rt1,rt0,rt126,rt0,rt2,rt2,rt1,rt0,rt0,rt1,rt0,rt88,rt74,rt75,rt307,rt78,rt79] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt339,rt140,rt140,rt78,rt79],
quote90 12055 133719044191 3816409988 232765847 1092004 0 0 [rt1,rt2,rt0,rt0,rt7,rt7,rt7,rt335,rt6,rt0,(168165135,1555598),rt6,rt2,rt0,rt0,rt2,rt6,rt0,rt6,rt480,rt74,rt75,(154854581,1707600),rt78,rt79] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt92,rt92,rt92,rt4,rt92,rt92,rt92,rt4,rt92,rt0,rt598,rt598,rt78,rt79],
quote90 12055 133719044191 3816409988 229591604 1109930 0 0 [rt6,rt27,rt27,rt2,rt2,rt7,rt2,rt51,rt0,rt2,rt126,rt1,rt27,rt0,rt1,rt0,rt0,rt6,rt0,rt88,rt74,rt75,rt2,rt78,rt79] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt2,rt140,rt140,rt78,rt79]]
private theorem success : checkAll pk2_25_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_24_0 lg mn ≤ 119626710191120414 := by decide +kernel
theorem cert : Cert pk2_25_24_24_0 vx1 119626710191120414 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_24_0 119626710191120414 ≤ 122621907604485041 := by decide +kernel
end pk2_25_24_24_0_v

namespace pk2_25_24_8_0_v
private def lg : Ledger := ⟨vx1,vx9,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx53,
![0,587487264,0,0],
vx0,
![0,51520297834,0,1292328533],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1502923527930,750235604506,110374780227,72832333],
![16907999857001,0,0,1229788412],
![16787284036942,0,0,5754],
vx27,
![24477427305059,259999250504,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx3
  | some i => match i.val with
    | 1 => ![635935335965,51513252454,12004901819,249721335]
    | 3 => vx45
    | 4 => vx45
    | 5 => vx54
    | 7 => vx3
    | 9 => ![2920077379647,133719825844,26205347760,385188738]
    | 10 => ![2920077379647,133719825844,25025492364,385188738]
    | 12 => ![2920077379647,137290021091,29418167984,457500735]
    | 13 => vx3
    | 15 => ![3823181845068,133719846987,25025492416,385188054]
    | 16 => ![4789701106068,230339957985,66389251842,241192587]
    | 17 => vx3
    | 18 => ![2920077379647,133719825844,25371485281,404964895]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt6,rt2,rt7,rt6,rt1,rt0,rt330,rt2,rt0,rt518,rt2,rt1,rt0,rt1,rt1,rt0,rt0,rt0,rt471,rt228,rt229,rt312,rt169,rt170] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt97,rt97,rt97,rt23,rt23,rt23,rt97,rt23,rt23,rt23,rt97,rt23,rt2,rt336,rt336,rt169,rt170],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt7,rt7,rt2,rt7,rt7,rt7,rt193,rt0,rt0,rt396,rt1,rt0,rt1,rt1,rt1,rt0,rt0,rt1,rt313,rt116,rt117,rt171,rt72,rt73] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt23,rt23,rt23,rt11,rt23,rt23,rt23,rt11,rt23,rt0,rt195,rt195,rt72,rt73],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt2,rt0,rt0,rt1,rt582,rt193,rt6,rt1,rt396,rt1,rt1,rt1,rt0,rt2,rt0,rt1,rt0,rt313,rt116,rt117,rt171,rt72,rt73] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt23,rt23,rt23,rt11,rt23,rt23,rt23,rt11,rt23,rt6,rt195,rt195,rt72,rt73],
quote90 12055 133719044191 3190935090 229591604 1109930 0 0 [rt0,rt2,rt1,rt0,rt1,rt7,rt0,rt51,rt1,rt0,rt126,rt0,rt1,rt6,rt6,rt1,rt337,rt1,(322914599,737048),rt88,rt472,rt473,rt159,rt234,rt397] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt160,rt160,rt160,rt14,rt14,rt14,rt160,rt14,rt14,rt14,rt160,rt14,rt0,rt89,rt89,rt234,rt397],
quote90 12055 133719044191 3535312433 229591604 1109930 0 0 [rt1,rt2,rt0,rt2,rt2,rt1,rt0,rt51,rt2,rt0,rt126,rt6,rt6,rt2,rt1,rt0,rt337,rt0,rt7,rt88,rt74,rt75,rt159,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt0,rt89,rt89,rt53,rt54],
quote90 12055 133719044191 3140774356 240415961 1048804 0 0 [rt0,rt0,rt1,rt0,rt2,rt517,rt0,rt334,rt2,rt0,(172419535,1513173),rt2,rt1,rt0,rt2,rt0,rt1,rt2,rt1,rt474,rt74,rt75,rt583,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt90,rt90,rt90,rt4,rt90,rt90,rt90,rt4,rt90,rt0,rt475,rt475,rt53,rt54],
quote90 12055 133719044191 3711264466 170456489 1529432 0 0 [rt1,rt1,rt2,rt0,rt1,rt1,rt2,rt51,rt7,rt0,rt126,rt2,rt1,rt7,rt7,rt1,rt6,rt1,rt2,rt88,rt74,rt75,rt159,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt0,rt89,rt89,rt53,rt54],
quote90 12055 137289238958 2736903756 202924386 1260521 0 0 [rt6,rt27,rt15,rt6,rt6,rt2,rt15,rt398,rt1,rt2,rt15,rt1,rt29,rt2,rt15,rt2,rt15,rt15,rt6,rt476,rt74,rt75,(166910274,1569928),rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt91,rt91,rt91,rt4,rt91,rt91,rt91,rt4,rt91,rt0,rt477,rt477,rt53,rt54],
quote90 12055 133719044191 3816409988 229591604 1109930 0 0 [rt0,rt0,rt2,rt0,rt1,rt199,rt6,rt51,rt0,rt0,rt470,rt0,rt0,rt2,rt2,rt6,rt1,rt1,rt2,rt88,rt74,rt75,rt159,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt2,rt89,rt89,rt53,rt54],
quote90 12055 133719044191 2760109868 202924386 1260521 0 0 [rt2,rt1,rt1,rt6,rt0,rt1,rt0,rt51,rt0,rt0,rt126,rt1,rt6,rt1,rt7,rt2,rt2,rt2,rt0,rt88,rt478,rt479,rt159,rt234,rt399] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt2,rt338,rt14,rt14,rt14,rt0,rt14,rt14,rt14,rt338,rt14,rt1,rt89,rt89,rt234,rt399],
quote90 0 230339165913 0 170456489 1529432 0 0 [rt0,rt0,rt6,rt0,rt0,rt7,rt0,(451705762,486645),rt0,rt7,(208228188,1230570),rt2,rt1,rt2,rt0,rt0,rt0,rt2,rt0,(194679268,1328810),(64872416,4256618),(93550903,2909644),rt1,rt584,rt585] [rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt1,rt108,rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt108,rt0,rt2,rt586,rt586,rt584,rt585],
quote90 12055 133719044191 3455305080 229591604 1109930 0 0 [rt0,rt0,rt0,rt7,rt2,rt7,rt2,rt51,rt1,rt2,rt2,rt2,rt1,rt2,rt2,rt0,rt6,rt6,rt0,rt88,rt74,rt75,rt159,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt0,rt89,rt89,rt53,rt54],
quote90 12055 133719044191 3816409988 232765847 1092004 0 0 [rt6,rt2,rt0,rt0,rt1,(291626196,846987),rt7,rt335,rt0,rt0,rt6,rt0,rt0,rt6,rt2,rt2,rt1,rt0,rt1,rt480,rt74,rt75,rt587,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt92,rt92,rt92,rt4,rt92,rt92,rt92,rt4,rt92,rt2,rt481,rt481,rt53,rt54],
quote90 12055 133719044191 3816409988 229591604 1109930 0 0 [rt2,rt2,rt15,rt6,rt2,rt7,rt1,rt51,rt2,rt0,rt126,rt0,rt15,rt1,rt1,rt6,rt0,rt0,rt6,rt88,rt74,rt75,rt2,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt2,rt89,rt89,rt53,rt54]]
private theorem success : checkAll pk2_25_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_8_0 lg mn ≤ 120372793401744896 := by decide +kernel
theorem cert : Cert pk2_25_24_8_0 vx1 120372793401744896 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_8_0 120372793401744896 ≤ 123367990815109523 := by decide +kernel
end pk2_25_24_8_0_v

namespace pk2_25_25_24_0_v
private def lg : Ledger := ⟨vx1,![2041572150102,78686179438,11466561500,181672945],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx53,
![0,52107785098,0,0],
vx0,
vx46,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1502923527930,479581674134,51283586508,1459949131],
![16907999857001,270653930373,52492699816,0],
![15021219562310,0,0,0],
![0,621068023195,842969779,0],
vx40] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx31
  | some i => match i.val with
    | 1 => ![635935335966,51513252454,12004901728,249721335]
    | 3 => ![585363808968,51513487352,11046669245,249721531]
    | 4 => ![585363808968,51513487352,11046669245,249721531]
    | 5 => ![3370576572068,133719825844,25025492850,385188054]
    | 7 => vx31
    | 9 => ![2920077234070,133719825844,26205347784,385189141]
    | 10 => vx31
    | 12 => ![2920077234070,137290021091,29418167718,404964895]
    | 13 => vx31
    | 15 => ![3823181845068,133719836141,25025492850,385188054]
    | 16 => ![4789701106068,230339957985,66389252455,299769539]
    | 17 => vx31
    | 18 => ![2920077234070,133719825844,25371485055,385189141]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt0,rt2,rt2,rt1,rt2,rt330,rt2,rt1,rt518,rt0,rt0,rt1,rt1,rt1,rt2,rt1,rt0,rt471,rt228,rt229,(152702801,1732172),rt166,rt167] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt97,rt97,rt97,rt23,rt23,rt23,rt97,rt23,rt23,rt23,rt97,rt23,rt0,rt594,rt594,rt166,rt167],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt39,rt39,rt1,rt6,rt7,rt7,rt1,rt193,rt0,rt0,rt2,rt0,rt0,rt0,rt1,rt0,rt0,rt2,rt6,rt313,rt116,rt117,rt595,rt70,rt71] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt23,rt23,rt23,rt11,rt23,rt23,rt23,rt11,rt23,rt0,rt402,rt402,rt70,rt71],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt39,rt0,rt6,rt2,rt2,rt7,rt582,rt193,rt0,rt0,rt6,rt6,rt6,rt2,rt1,rt2,rt0,rt1,rt2,rt313,rt116,rt117,rt595,rt70,rt71] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt23,rt23,rt23,rt11,rt23,rt23,rt23,rt11,rt23,rt0,rt402,rt402,rt70,rt71],
quote90 12055 133719044191 3190935090 229591604 1109930 0 0 [rt1,rt1,rt1,rt2,rt1,rt7,rt1,rt51,rt1,rt0,rt2,rt2,rt2,rt2,rt0,rt1,rt337,rt6,(322914599,737048),rt88,rt472,rt473,rt307,rt316,rt485] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt160,rt4,rt14,rt14,rt14,rt2,rt14,rt14,rt14,rt160,rt14,rt0,rt140,rt140,rt316,rt485],
quote90 12055 133719044191 3535312433 229591604 1109930 0 0 [rt1,rt0,rt2,rt0,rt2,rt7,rt0,rt51,rt2,rt1,rt126,rt0,rt0,rt0,rt1,rt2,rt337,rt0,rt2,rt88,rt74,rt75,rt307,rt78,rt79] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt0,rt140,rt140,rt78,rt79],
quote90 12055 133719044191 3140774356 240415961 1048804 0 0 [rt0,rt0,rt2,rt6,rt1,rt7,rt0,rt334,rt0,rt7,(172419535,1513173),rt39,rt0,rt7,rt0,rt1,rt2,rt2,rt2,rt474,rt74,rt75,(155798933,1696816),rt78,rt79] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt90,rt90,rt90,rt4,rt90,rt90,rt90,rt4,rt90,rt339,rt596,rt596,rt78,rt79],
quote90 12055 133719044191 3711264466 229591604 1109930 0 0 [rt2,rt1,rt1,rt0,rt2,rt199,rt1,rt51,rt0,rt6,rt126,rt0,rt2,rt0,rt2,rt0,rt2,rt2,rt0,rt88,rt74,rt75,rt307,rt78,rt79] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt0,rt140,rt140,rt78,rt79],
quote90 12055 137289238958 2736903756 250671290 990891 0 0 [rt6,rt15,rt15,rt6,rt2,rt2,rt6,rt398,rt1,rt27,rt6,rt0,rt2,rt1,rt6,rt0,rt6,rt6,rt2,rt476,rt74,rt75,rt2,rt78,rt79] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt91,rt91,rt91,rt4,rt91,rt91,rt91,rt4,rt91,rt0,rt597,rt597,rt78,rt79],
quote90 12055 133719044191 3816409988 229591604 1109930 0 0 [rt2,rt0,rt1,rt2,rt1,rt199,rt2,rt51,rt1,rt0,rt126,rt2,rt2,rt1,rt2,rt0,rt1,rt6,rt0,rt88,rt74,rt75,rt307,rt78,rt79] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt0,rt140,rt140,rt78,rt79],
quote90 12055 133719044191 2760109868 229591604 1109930 0 0 [rt1,rt0,rt2,rt7,rt0,rt7,rt0,rt51,rt0,rt1,rt2,rt7,rt1,rt2,rt7,rt2,rt0,rt0,rt0,rt88,rt478,rt479,rt307,rt316,rt486] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt2,rt0,rt14,rt14,rt14,rt2,rt14,rt14,rt14,rt2,rt14,rt0,rt140,rt140,rt316,rt486],
quote90 0 230339165913 0 250671290 990891 0 0 [rt1,rt2,rt29,rt2,rt1,rt1,rt2,rt7,rt6,rt6,rt0,rt0,rt0,rt2,rt0,rt0,rt2,rt1,rt1,(194679268,1328810),(64872416,4256618),(93550903,2909644),(201307318,1273914),(113785965,2367261),(127978197,2088328)] [rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt0,rt0,rt0,rt108,rt0,rt0,rt0,rt108,rt0,rt1,(141636936,1877858),(141636936,1877858),(113785965,2367261),(127978197,2088328)],
quote90 12055 133719044191 3455305080 229591604 1109930 0 0 [rt0,rt0,rt6,rt0,rt0,rt7,rt2,rt51,rt1,rt0,rt126,rt0,rt0,rt2,rt2,rt2,rt6,rt0,rt0,rt88,rt74,rt75,rt307,rt78,rt79] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt0,rt140,rt140,rt78,rt79],
quote90 12055 133719044191 3816409988 232765847 1092004 0 0 [rt0,rt1,rt1,rt1,rt39,rt7,rt1,rt335,rt2,rt1,(168165135,1555598),rt1,rt0,rt0,rt0,rt1,rt1,rt1,rt0,rt480,rt74,rt75,(154854581,1707600),rt78,rt79] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt92,rt92,rt92,rt4,rt92,rt92,rt92,rt4,rt92,rt339,rt598,rt598,rt78,rt79],
quote90 12055 133719044191 3816409988 202924386 1260521 0 0 [rt6,rt15,rt29,rt6,rt0,rt7,rt0,rt51,rt0,rt6,rt126,rt0,rt6,rt2,rt1,rt2,rt2,rt0,rt0,rt88,rt74,rt75,rt307,rt78,rt79] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt0,rt140,rt140,rt78,rt79]]
private theorem success : checkAll pk2_25_25_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_25_24_0 lg mn ≤ 117147413276438708 := by decide +kernel
theorem cert : Cert pk2_25_25_24_0 vx1 117147413276438708 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_25_24_0 117147413276438708 ≤ 120046288841278951 := by decide +kernel
end pk2_25_25_24_0_v

namespace pk2_25_25_8_0_v
private def lg : Ledger := ⟨vx1,vx9,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,15075345559,7361262952,0],
vx0,
![0,52107785098,227624653,0],
vx46,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1502923527930,479581674134,55454826844,72832333],
![16907999857001,270653930373,54919953383,1229788412],
![16787284036942,0,0,0],
![0,621068023195,0,5754],
![24477427305059,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx3
  | some i => match i.val with
    | 1 => ![635935335965,51513252454,12004901818,249721335]
    | 3 => ![585363808968,51513487352,11046669224,249721862]
    | 4 => ![585363808968,51513487352,11046669224,249721862]
    | 5 => vx54
    | 7 => vx3
    | 9 => ![2920077379647,133719825844,26205347759,385188738]
    | 10 => vx3
    | 12 => ![2920077379647,137290021091,29418167718,510011291]
    | 13 => vx3
    | 15 => ![3823181845068,133719836141,25025492415,385188054]
    | 16 => ![4503913627080,245993740037,71413178605,299769539]
    | 17 => vx3
    | 18 => ![2920077379647,133719825844,25371485280,385188738]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt2,rt1,rt0,rt7,rt6,rt330,rt0,rt1,rt518,rt2,rt6,rt2,rt6,rt6,rt2,rt0,rt2,rt471,rt228,rt229,rt312,rt169,rt170] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt97,rt97,rt97,rt23,rt23,rt23,rt97,rt23,rt23,rt23,rt97,rt23,rt438,rt336,rt336,rt169,rt170],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt7,rt39,rt6,rt7,rt7,rt7,rt193,rt0,rt0,rt2,rt0,rt6,rt2,rt6,rt0,rt0,rt2,rt2,rt313,rt116,rt117,rt171,rt72,rt73] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt23,rt23,rt23,rt11,rt23,rt23,rt23,rt11,rt23,rt324,rt195,rt195,rt72,rt73],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt6,rt7,rt2,rt1,rt582,rt193,rt2,rt6,rt396,rt0,rt2,rt6,rt0,rt0,rt2,rt0,rt0,rt313,rt116,rt117,rt171,rt72,rt73] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt23,rt23,rt23,rt11,rt23,rt23,rt23,rt11,rt23,rt0,rt195,rt195,rt72,rt73],
quote90 12055 133719044191 3190935090 229591604 1109930 0 0 [rt0,rt0,rt1,rt1,rt0,rt7,rt0,rt51,rt0,rt0,rt126,rt0,rt1,rt1,rt2,rt0,rt337,rt0,rt1,rt88,rt472,rt473,rt159,rt234,rt397] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt2,rt14,rt14,rt14,rt160,rt14,rt14,rt14,rt6,rt14,rt1,rt89,rt89,rt234,rt397],
quote90 12055 133719044191 3535312433 229591604 1109930 0 0 [rt0,rt2,rt0,rt0,rt7,rt199,rt2,rt51,rt6,rt2,rt126,rt0,rt0,rt0,rt0,rt2,rt337,rt6,rt1,rt88,rt74,rt75,rt159,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt0,rt89,rt89,rt53,rt54],
quote90 12055 133719044191 3140774356 240415961 1048804 0 0 [rt1,rt2,rt0,rt2,rt0,rt517,rt1,rt334,rt0,rt2,rt0,rt2,rt0,rt0,rt0,rt2,rt1,rt1,rt0,rt474,rt74,rt75,rt583,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt90,rt90,rt90,rt4,rt90,rt90,rt90,rt4,rt90,rt6,rt475,rt475,rt53,rt54],
quote90 12055 133719044191 3711264466 229591604 1109930 0 0 [rt2,rt0,rt0,rt2,rt2,rt1,rt0,rt51,rt7,rt2,rt126,rt6,rt6,rt1,rt1,rt1,rt0,rt0,rt2,rt88,rt74,rt75,rt159,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt0,rt89,rt89,rt53,rt54],
quote90 12055 137289238958 2736903756 250671290 990891 0 0 [rt6,rt15,rt15,rt15,rt15,rt0,rt15,rt398,rt6,rt27,rt27,rt0,rt2,rt6,rt6,rt6,rt6,rt27,rt6,rt476,rt74,rt75,rt2,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt91,rt91,rt91,rt4,rt91,rt91,rt91,rt4,rt91,rt2,rt477,rt477,rt53,rt54],
quote90 12055 133719044191 3816409988 229591604 1109930 0 0 [rt0,rt1,rt0,rt2,rt0,rt199,rt1,rt51,rt2,rt1,rt2,rt0,rt2,rt1,rt0,rt0,rt2,rt0,rt2,rt88,rt74,rt75,rt159,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt0,rt89,rt89,rt53,rt54],
quote90 12055 133719044191 2760109868 229591604 1109930 0 0 [rt0,rt2,rt0,rt1,rt1,rt7,rt0,rt51,rt0,rt7,rt126,rt7,rt6,rt0,rt1,rt0,rt1,rt1,rt0,rt88,rt478,rt479,rt159,rt234,rt399] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt2,rt338,rt14,rt14,rt14,rt338,rt14,rt14,rt14,rt2,rt14,rt6,rt89,rt89,rt234,rt399],
quote90 0 245992958194 0 327800896 719879 0 0 [rt2,rt1,rt1,rt2,rt6,rt39,rt6,rt39,rt2,rt2,rt0,rt0,rt1,rt0,rt1,rt2,rt1,rt0,rt2,(207900128,1232423),(61926155,4464035),(92398535,2949557),(214469742,1195324),(118192732,2276210),(130711910,2042377)] [rt363,rt363,rt363,rt363,rt363,rt363,rt363,rt363,rt363,rt0,rt1,rt444,rt444,rt444,rt1,rt444,rt444,rt444,rt1,rt444,rt1,(150897809,1752785),(150897809,1752785),(118192732,2276210),(130711910,2042377)],
quote90 12055 133719044191 3455305080 229591604 1109930 0 0 [rt0,rt0,rt6,rt1,rt0,rt7,rt0,rt51,rt2,rt0,rt2,rt6,rt1,rt0,rt0,rt0,rt0,rt1,rt0,rt88,rt74,rt75,rt159,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt0,rt89,rt89,rt53,rt54],
quote90 12055 133719044191 3816409988 232765847 1092004 0 0 [rt2,rt2,rt2,rt0,rt7,rt1,rt7,rt335,rt1,rt0,rt2,rt2,rt1,rt0,rt0,rt2,rt0,rt6,rt1,rt480,rt74,rt75,rt587,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt92,rt92,rt92,rt4,rt92,rt92,rt92,rt4,rt92,rt339,rt481,rt481,rt53,rt54],
quote90 12055 133719044191 3816409988 229591604 1109930 0 0 [rt29,rt6,rt27,rt6,rt1,rt7,rt6,rt51,rt1,rt1,rt126,rt1,rt15,rt2,rt1,rt2,rt1,rt0,rt1,rt88,rt74,rt75,rt159,rt53,rt54] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt4,rt14,rt339,rt89,rt89,rt53,rt54]]
private theorem success : checkAll pk2_25_25_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_25_8_0 lg mn ≤ 117893496598355794 := by decide +kernel
theorem cert : Cert pk2_25_25_8_0 vx1 117893496598355794 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_25_8_0 117893496598355794 ≤ 120792372163196037 := by decide +kernel
end pk2_25_25_8_0_v

namespace pk2_28_0_0_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx32,
vx0,
![0,145878305565,0,0],
vx14,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,370566608360,32188142220,0],
![17780971077000,272439444732,91073031086,710529995],
vx57,
vx58,
vx59] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx8
  | some i => match i.val with
    | 1 => vx60
    | 3 => vx47
    | 4 => vx47
    | 5 => ![2458921017599,120120196095,22681077969,428172121]
    | 7 => vx8
    | 9 => vx15
    | 10 => vx61
    | 12 => ![2136943523259,120120187074,24467302692,443495634]
    | 13 => vx15
    | 15 => ![2934299073599,120120196095,22681078243,428172121]
    | 16 => ![4127812991036,259583415836,46787480511,352393383]
    | 17 => vx62
    | 18 => vx8
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt1,rt1,rt2,rt0,rt1,rt2,rt280,rt39,rt7,rt364,rt7,rt0,rt7,rt0,rt0,rt0,rt1,rt0,rt365,rt305,rt362,(167880238,1558852),rt392,rt179] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt80,rt80,rt80,rt57,rt57,rt57,rt80,rt57,rt57,rt57,rt80,rt57,rt306,rt487,rt487,rt392,rt179],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt7,rt7,rt0,rt7,rt178,rt7,rt141,rt7,rt0,rt209,rt1,rt2,rt7,rt0,rt0,rt445,rt0,rt0,rt210,rt157,rt207,rt488,rt50,rt83] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt35,rt35,rt35,rt22,rt22,rt22,rt35,rt22,rt22,rt22,rt35,rt22,rt158,rt317,rt317,rt50,rt83],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt2,rt1,rt6,rt0,rt178,rt7,rt141,rt0,rt0,rt209,rt7,rt6,rt1,rt0,rt0,rt2,rt0,rt6,rt210,rt157,rt207,rt488,rt50,rt83] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt35,rt35,rt35,rt22,rt22,rt22,rt35,rt22,rt22,rt22,rt35,rt22,rt158,rt317,rt317,rt50,rt83],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt0,rt0,rt0,rt2,rt1,rt1,rt0,rt24,rt0,rt1,rt45,rt0,rt2,rt0,rt6,rt2,rt120,rt0,rt7,rt41,rt366,rt446,rt152,rt489,rt403] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt40,rt40,rt40,rt9,rt9,rt9,rt6,rt9,rt9,rt9,rt40,rt9,rt367,rt36,rt36,rt489,rt403],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt7,rt0,rt2,rt2,rt0,rt1,rt2,rt24,rt0,rt1,rt45,rt1,rt2,rt1,rt0,rt7,rt120,rt0,rt6,rt41,rt64,rt93,rt152,rt36,rt76] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt6,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt36,rt36,rt36,rt76],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt1,rt6,rt1,rt2,rt0,rt119,rt1,rt24,rt7,rt0,rt45,rt7,rt0,rt1,rt2,rt0,rt0,rt2,rt0,rt41,rt64,rt93,rt152,rt36,rt76] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt36,rt36,rt36,rt76],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt0,rt0,rt1,rt0,rt2,rt1,rt6,rt24,rt7,rt7,rt45,rt39,rt0,rt7,rt326,rt1,rt6,rt0,rt0,rt41,rt64,rt93,rt152,rt36,rt76] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt36,rt36,rt36,rt76],
quote90 12055 120119401129 3544132756 224470595 1138848 0 0 [rt27,rt6,rt2,rt27,rt15,rt2,rt2,rt490,rt2,rt15,rt6,rt0,rt6,rt1,rt15,rt2,rt15,rt15,rt2,rt491,rt492,rt493,(171767321,1518575),rt599,rt600] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt15,rt94,rt94,rt94,rt494,rt94,rt94,rt94,rt15,rt94,rt495,rt601,rt601,rt599,rt600],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt1,rt0,rt0,rt0,rt119,rt1,rt24,rt1,rt6,rt45,rt7,rt6,rt1,rt1,rt0,rt0,rt1,rt2,rt41,rt64,rt93,rt152,rt36,rt76] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt36,rt36,rt36,rt76],
quote90 12055 120119401129 3413699054 202924386 1260521 0 0 [rt1,rt2,rt1,rt2,rt1,rt7,rt0,rt24,rt1,rt1,rt45,rt1,rt0,rt2,rt326,rt0,rt2,rt0,rt1,rt41,rt368,rt447,rt152,rt95,rt404] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt40,rt40,rt40,rt9,rt9,rt9,rt40,rt9,rt9,rt9,rt40,rt9,rt6,rt36,rt36,rt95,rt404],
quote90 0 259582635017 0 250671290 990891 0 0 [rt2,rt2,rt15,rt1,rt2,rt39,rt1,rt1,rt2,rt1,rt2,rt2,rt15,rt2,rt2,rt0,rt0,rt1,rt2,rt405,rt406,rt448,(197044985,1309216),rt496,rt497] [rt67,rt67,rt67,rt67,rt67,rt1,rt67,rt67,rt1,rt1,rt0,rt62,rt62,rt62,rt6,rt62,rt62,rt62,rt0,rt62,rt449,rt498,rt498,rt496,rt497],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt1,rt0,rt2,rt6,rt2,rt119,rt0,rt24,rt7,rt6,rt45,rt7,rt0,rt1,rt0,rt15,rt0,rt1,rt0,rt41,rt369,rt450,rt152,rt499,rt407] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt81,rt9,rt9,rt9,rt81,rt9,rt9,rt9,rt81,rt9,rt370,rt36,rt36,rt499,rt407],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt2,rt0,rt0,rt0,rt7,rt7,rt24,rt1,rt0,rt45,rt7,rt0,rt7,rt1,rt2,rt120,rt1,rt1,rt41,rt64,rt93,rt152,rt36,rt76] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt36,rt36,rt36,rt76],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt15,rt15,rt6,rt2,rt1,rt7,rt0,rt24,rt1,rt2,rt371,rt6,rt15,rt0,rt2,rt6,rt0,rt0,rt0,rt41,rt64,rt93,rt152,rt36,rt76] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt3,rt9,rt9,rt9,rt27,rt9,rt9,rt9,rt16,rt9,rt65,rt36,rt36,rt36,rt76]]
private theorem success : checkAll pk2_28_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_0_0_0 lg mn ≤ 113117456801843411 := by decide +kernel
theorem cert : Cert pk2_28_0_0_0 vx1 113117456801843411 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_0_0_0 113117456801843411 ≤ 116264029908381582 := by decide +kernel
end pk2_28_0_0_0_v

namespace pk2_28_12_0_0_v
private def lg : Ledger := ⟨vx1,![819854348242,54481825271,7374171184,283150308],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![118562779198,6669290916,3337462288,0],
vx0,
![0,133152771329,0,0],
![0,0,0,1874024548],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2726468742593,413834010806,49552988178,0],
![17256144161000,272151105213,77671789013,456462357],
![18880359583690,0,0,0],
![0,612679580093,221219,0],
![24320394017311,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx16
  | some i => match i.val with
    | 1 => ![635935335966,51513242147,12004901819,249721136]
    | 3 => ![585363814152,51513468655,11046669234,249721245]
    | 4 => ![585363814152,51513468655,11046669234,249721245]
    | 5 => ![1909628924209,110083864082,21087696924,462457300]
    | 7 => vx16
    | 9 => vx16
    | 10 => vx16
    | 12 => ![1608657269209,110083855006,22247152440,545284144]
    | 13 => vx16
    | 15 => ![2408055373209,110083864082,21087696924,462457300]
    | 16 => ![3210435244869,166041182420,44197775131,347555775]
    | 17 => ![1800332005209,110083864082,21087696924,462457300]
    | 18 => vx16
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt1,rt0,rt1,rt0,rt1,rt426,rt0,rt7,(115900658,2320217),rt0,rt2,rt6,(202826170,1261335),rt0,(164612536,1596168),(182512431,1429580),rt0,(59780309,4632241),rt400,rt401,rt482,rt172,rt179] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt340,rt340,rt340,rt281,rt281,rt281,rt340,rt281,rt281,rt281,rt340,rt281,rt435,rt172,rt172,rt172,rt179],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt7,rt7,rt0,rt7,rt389,rt602,rt252,rt0,(247253394,1010192),rt603,rt2,rt0,rt2,rt604,rt0,rt2,(176649771,1478137),rt0,rt605,rt235,rt236,rt314,rt50,rt83] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt196,rt196,rt196,rt142,rt142,rt142,rt196,rt142,rt142,rt142,rt196,rt142,rt245,rt50,rt50,rt50,rt83],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt39,rt0,rt0,rt6,rt0,rt1,rt602,rt252,rt0,rt1,rt603,rt2,rt2,rt1,rt604,rt2,rt2,rt2,rt1,rt605,rt235,rt236,rt314,rt50,rt83] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt196,rt196,rt196,rt142,rt142,rt142,rt196,rt142,rt142,rt142,rt196,rt142,rt245,rt50,rt50,rt50,rt83],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt0,rt0,rt2,rt1,rt0,rt1,rt6,rt56,rt2,rt0,rt282,rt6,rt1,rt2,rt1,rt0,rt408,rt0,rt500,rt211,(49017117,5678460),(88753243,3075813),rt212,rt43,rt464] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt124,rt124,rt124,rt25,rt25,rt25,rt124,rt25,rt25,rt25,rt124,rt25,(156434177,1689561),rt43,rt43,rt43,rt464],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt0,rt0,rt2,rt1,rt0,rt1,rt6,rt56,rt0,rt2,rt15,rt1,rt1,rt0,rt1,rt1,rt408,rt606,rt500,rt211,rt283,rt284,rt212,rt43,rt86] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt55,rt55,rt55,rt25,rt25,rt25,rt55,rt25,rt25,rt25,rt55,rt25,rt285,rt43,rt43,rt43,rt86],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt1,rt0,rt2,rt2,rt0,rt84,rt7,rt56,rt0,rt0,rt282,rt1,rt2,rt0,rt2,rt2,rt408,rt0,rt0,rt211,rt283,rt284,rt212,rt43,rt86] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt55,rt55,rt55,rt25,rt25,rt25,rt55,rt25,rt25,rt25,rt55,rt25,rt285,rt43,rt43,rt43,rt86],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt1,rt0,rt1,rt1,rt1,rt84,rt7,rt56,rt1,rt1,rt282,rt0,rt0,rt1,rt409,rt2,rt408,rt6,rt2,rt211,rt283,rt284,rt212,rt43,rt86] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt55,rt55,rt55,rt25,rt25,rt25,rt55,rt25,rt25,rt25,rt55,rt25,rt285,rt43,rt43,rt43,rt86],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt27,rt15,rt6,rt0,rt29,rt15,rt6,rt427,rt0,rt29,rt6,rt0,rt6,rt0,rt2,rt0,rt15,rt15,rt29,(67327887,4098171),rt283,rt284,rt6,rt43,rt86] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt29,rt55,rt27,rt286,rt286,rt286,rt15,rt286,rt286,rt286,rt55,rt286,rt285,rt607,rt607,rt43,rt86],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt6,rt1,rt0,rt1,rt1,rt84,rt7,rt56,rt0,rt1,rt282,rt2,rt0,rt1,rt409,rt0,rt0,rt0,rt500,rt211,rt283,rt284,rt212,rt43,rt86] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt55,rt55,rt55,rt25,rt25,rt25,rt55,rt25,rt25,rt25,rt55,rt25,rt285,rt43,rt43,rt43,rt86],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt2,rt1,rt0,rt1,rt2,rt1,rt0,rt56,rt0,rt7,rt282,rt0,rt0,rt2,rt409,rt1,rt0,rt1,rt2,rt211,(54155534,5127062),(90763027,3006203),rt212,rt43,rt465] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt124,rt124,rt124,rt25,rt25,rt25,rt124,rt25,rt25,rt25,rt124,rt25,rt0,rt43,rt43,rt43,rt465],
quote90 0 166040392635 0 250671290 990891 0 0 [rt0,rt2,rt29,rt2,rt6,rt7,rt6,(302724434,807990),rt0,rt2,rt1,rt0,rt0,rt1,rt2,rt6,rt0,rt1,rt6,(125092683,2143730),(62427490,4428741),(93998430,2894144),(197916139,1302001),rt608,rt609] [rt1,rt287,rt287,rt287,rt287,rt287,rt287,rt287,rt0,rt1,rt0,rt288,rt288,rt288,rt1,rt288,rt288,rt288,rt1,rt288,(199232302,1291100),rt610,rt610,rt608,rt609],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt0,rt0,rt6,rt0,rt0,rt84,rt1,rt56,rt0,rt7,rt282,rt0,rt2,rt0,rt409,rt6,rt2,rt0,rt6,rt211,(47890344,5812224),(88312530,3091077),rt212,rt43,rt466] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt124,rt124,rt124,rt25,rt25,rt25,rt124,rt25,rt25,rt25,rt124,rt25,(152838172,1730626),rt43,rt43,rt43,rt466],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt0,rt6,rt0,rt2,rt7,rt84,(297009767,828070),rt56,rt1,rt1,rt282,rt1,rt0,rt0,rt1,rt0,rt0,rt2,rt0,rt211,rt283,rt284,rt212,rt43,rt86] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt55,rt55,rt55,rt25,rt25,rt25,rt55,rt25,rt25,rt25,rt55,rt25,rt285,rt43,rt43,rt43,rt86],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt15,rt6,rt15,rt15,rt1,rt84,rt2,rt56,rt2,rt0,rt571,rt2,rt15,rt1,rt0,rt2,rt2,rt606,rt0,rt211,rt283,rt284,rt212,rt43,rt86] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt55,rt55,rt55,rt25,rt25,rt25,rt55,rt25,rt25,rt25,rt55,rt25,rt285,rt43,rt43,rt43,rt86]]
private theorem success : checkAll pk2_28_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_12_0_0 lg mn ≤ 103284042140859214 := by decide +kernel
theorem cert : Cert pk2_28_12_0_0 vx1 103284042140859214 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_12_0_0 103284042140859214 ≤ 106430615247397385 := by decide +kernel
end pk2_28_12_0_0_v

namespace pk2_28_12_12_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![32096558840,123541411704,1886679773,0],
vx0,
vx0,
vx48,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3168467879911,461199682675,66959851829,0],
![16907999857001,270653930373,55205606450,178686502],
![17140560037766,0,0,0],
vx27,
vx63] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1084449304248,96917869424,19167021099,511242021]
  | some i => match i.val with
    | 1 => ![635935335964,51513246026,12004901818,249721207]
    | 3 => vx17
    | 4 => vx17
    | 5 => ![1323144806247,96917869424,19167021194,511242021]
    | 7 => vx18
    | 9 => vx18
    | 10 => vx18
    | 12 => vx18
    | 13 => vx18
    | 15 => vx64
    | 16 => ![2223130164500,152700245494,41068157611,423413356]
    | 17 => ![1351720515247,96917869424,19167021194,511242021]
    | 18 => vx18
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt2,rt2,rt0,rt310,rt1,rt304,rt0,rt2,rt519,rt2,rt520,rt0,(172050613,1516229),rt0,rt6,rt521,rt0,rt522,rt228,rt229,rt312,rt169,rt170] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt162,rt162,rt162,rt109,rt109,rt109,rt162,rt109,rt109,rt109,rt162,rt109,rt0,rt276,rt276,rt169,rt170],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt0,(298631954,822370),rt7,rt1,rt7,rt155,rt200,rt156,rt0,rt1,rt341,rt2,rt342,rt0,rt410,rt2,rt343,rt344,rt0,rt345,rt116,rt117,rt171,rt72,rt73] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt68,rt68,rt68,rt49,rt49,rt49,rt68,rt49,rt49,rt49,rt68,rt49,rt2,rt139,rt139,rt72,rt73],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt1,rt2,rt0,rt155,rt200,rt156,rt0,rt0,rt341,(204900171,1249364),rt342,rt2,rt410,rt1,rt343,rt344,rt0,rt345,rt116,rt117,rt171,rt72,rt73] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt68,rt68,rt68,rt49,rt49,rt49,rt68,rt49,rt49,rt49,rt68,rt49,rt0,rt139,rt139,rt72,rt73],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt0,rt0,rt2,rt2,rt1,rt177,rt0,rt28,rt1,rt0,rt85,rt0,rt346,rt2,rt0,rt0,rt121,(157111190,1681830),rt0,rt82,rt523,rt524,rt118,rt46,rt411] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt69,rt69,rt69,rt12,rt12,rt12,rt69,rt12,rt12,rt12,rt69,rt12,rt0,rt66,rt66,rt46,rt411],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt1,rt0,rt0,rt0,rt0,rt42,rt2,rt28,rt7,rt0,rt85,rt1,rt173,rt6,rt318,rt0,rt121,rt125,rt0,rt82,rt110,rt111,rt118,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt0,rt66,rt66,rt46,rt63],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt1,rt2,rt1,rt2,rt1,rt42,rt1,rt28,rt1,rt1,rt85,rt2,rt173,rt1,rt0,rt2,rt121,rt125,rt2,rt82,rt110,rt111,rt118,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt451,rt66,rt66,rt46,rt63],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt0,rt1,rt2,rt0,rt6,rt42,rt462,rt28,rt6,rt2,rt85,rt1,rt173,rt2,rt6,rt1,rt2,rt125,rt2,rt82,rt110,rt111,rt118,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt0,rt66,rt66,rt46,rt63],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt2,rt0,rt0,rt6,rt1,rt42,rt7,rt28,rt1,rt0,rt85,rt2,rt173,rt0,rt2,rt2,rt121,rt125,rt0,rt82,rt110,rt111,rt118,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt2,rt66,rt66,rt46,rt63],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt2,rt6,rt0,rt2,rt2,rt0,rt1,rt28,rt27,rt6,rt85,rt15,rt6,rt15,rt15,rt0,rt27,rt125,rt2,rt82,rt110,rt111,rt118,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt0,rt66,rt66,rt46,rt63],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt2,rt0,rt6,rt0,rt1,rt1,rt2,rt372,rt0,rt0,rt525,rt2,rt526,rt0,rt2,rt1,rt6,rt2,rt1,rt527,rt528,rt529,rt611,rt412,rt413] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt163,rt163,rt163,rt112,rt112,rt112,rt163,rt112,rt112,rt112,rt163,rt112,rt1,rt501,rt501,rt412,rt413],
quote90 0 152699463548 0 250671290 990891 0 0 [rt1,rt2,rt0,rt0,rt0,rt7,rt0,rt7,rt0,rt2,rt2,rt0,rt7,rt0,rt2,rt0,rt2,rt1,rt2,rt530,rt531,rt532,rt612,rt414,rt415] [rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt0,rt0,rt2,rt114,rt114,rt114,rt0,rt114,rt114,rt114,rt0,rt114,rt6,rt502,rt502,rt414,rt415],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt2,rt1,rt0,rt1,rt2,rt177,rt1,rt28,rt0,rt0,rt85,rt2,rt346,rt2,rt318,rt1,rt121,rt613,rt0,rt82,rt533,rt534,rt118,rt46,rt416] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt69,rt69,rt69,rt12,rt12,rt12,rt69,rt12,rt12,rt12,rt69,rt12,rt0,rt66,rt66,rt46,rt416],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt1,rt0,rt1,rt1,rt42,rt7,rt28,rt2,rt0,rt85,rt1,rt173,rt0,rt0,rt0,rt121,rt125,(208452428,1229304),rt82,rt110,rt111,rt118,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt451,rt66,rt66,rt46,rt63],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt6,rt192,rt27,rt6,rt0,rt42,rt0,rt28,rt0,rt0,rt27,rt0,rt27,rt0,rt318,rt0,rt121,rt125,rt1,rt82,rt110,rt111,rt2,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt451,rt66,rt66,rt46,rt63]]
private theorem success : checkAll pk2_28_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_12_12_0 lg mn ≤ 91135866986717885 := by decide +kernel
theorem cert : Cert pk2_28_12_12_0 vx1 91135866986717885 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_12_12_0 91135866986717885 ≤ 94282440093256056 := by decide +kernel
end pk2_28_12_12_0_v

namespace pk2_28_16_0_0_v
private def lg : Ledger := ⟨vx1,![1274378048632,64777183808,9030107129,236839137],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx49,
vx0,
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
![2355132335189,643006053091,37786592410,0],
![17780971077001,0,57040654908,1427043617],
vx0,
vx65,
![24732343923641,251714992273,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2100982432597,120120187074,22681078415,428171491]
  | some i => match i.val with
    | 1 => ![635935335965,51513242366,12004901991,249721137]
    | 3 => ![585363824752,51513481148,11046669355,249721622]
    | 4 => ![585363824752,51513481148,11046669355,249721622]
    | 5 => ![2458921017598,120120187074,22681078415,428171374]
    | 7 => vx33
    | 9 => vx33
    | 10 => vx33
    | 12 => ![2136943523258,120120187074,24467302462,562503619]
    | 13 => vx33
    | 15 => ![2934299073598,120120187074,22681078415,428171374]
    | 16 => ![4127812991036,177119938072,46787480568,392568034]
    | 17 => ![2215789662098,120120187074,22681078415,428171374]
    | 18 => vx33
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt1,rt0,rt2,rt1,rt347,rt1,rt280,rt7,rt2,rt364,rt39,rt6,rt7,rt0,rt2,rt2,rt0,rt1,rt365,rt305,rt362,rt516,rt203,rt204] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt80,rt80,rt80,rt57,rt57,rt57,rt80,rt57,rt57,rt57,rt80,rt57,rt306,rt332,rt332,rt203,rt204],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt0,rt0,(308873439,786385),rt178,rt0,rt141,rt7,rt0,rt209,rt7,rt6,rt1,rt0,rt2,rt0,rt0,rt0,rt210,rt157,rt207,rt333,rt103,rt104] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt35,rt35,rt35,rt22,rt22,rt22,rt35,rt22,rt22,rt22,rt35,rt22,rt158,rt29,rt29,rt103,rt104],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt39,rt2,rt2,rt1,rt2,rt178,rt1,rt141,rt1,rt6,rt209,rt7,rt2,rt1,rt0,rt0,rt445,rt6,rt6,rt210,rt157,rt207,rt333,rt103,rt104] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt35,rt35,rt35,rt22,rt22,rt22,rt35,rt22,rt22,rt22,rt35,rt22,rt158,rt29,rt29,rt103,rt104],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt0,rt1,rt0,rt1,rt0,rt7,rt0,rt24,rt2,rt1,rt45,rt0,rt0,rt1,rt0,rt1,rt120,rt1,rt7,rt41,rt366,rt446,rt105,rt348,rt349] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt40,rt40,rt40,rt9,rt9,rt9,rt40,rt9,rt9,rt9,rt40,rt9,rt367,rt47,rt47,rt348,rt349],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt2,rt0,rt0,rt0,rt0,rt7,rt0,rt24,rt0,rt0,rt45,rt0,rt0,rt1,rt0,rt0,rt120,rt0,rt0,rt41,rt64,rt93,rt105,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt6,rt9,rt65,rt47,rt47,rt58,rt59],
quote90 12055 120119401129 3756965054 202924386 1260521 0 0 [rt1,rt1,rt6,rt1,rt0,rt7,rt0,rt24,rt1,rt7,rt45,rt7,rt2,rt7,rt0,rt0,rt120,rt2,rt0,rt41,rt64,rt93,rt105,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt47,rt47,rt58,rt59],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt1,rt0,rt0,rt0,rt1,rt119,rt1,rt24,rt7,rt2,rt45,rt0,rt1,rt1,rt1,rt2,rt0,rt1,rt1,rt41,rt64,rt93,rt105,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt47,rt47,rt58,rt59],
quote90 12055 120119401129 3544132756 202924386 1260521 0 0 [rt15,rt6,rt27,rt27,rt192,rt0,rt2,rt490,rt0,rt15,rt29,rt6,rt6,rt0,rt2,rt0,rt27,rt29,rt29,rt491,rt492,rt493,(139565819,1909047),rt417,rt418] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt15,rt6,rt6,rt94,rt94,rt94,rt15,rt94,rt94,rt94,rt6,rt94,rt495,rt419,rt419,rt417,rt418],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt2,rt2,rt0,rt1,rt0,rt119,rt7,rt24,rt1,rt0,rt45,rt1,rt0,rt1,rt6,rt0,rt0,rt2,rt2,rt41,rt64,rt93,rt105,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt47,rt47,rt58,rt59],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt2,rt2,rt1,rt2,rt2,rt0,rt2,rt24,rt0,rt7,rt45,rt1,rt1,rt2,rt326,rt0,rt0,rt0,rt2,rt41,rt368,rt447,rt105,rt350,rt351] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt40,rt40,rt40,rt9,rt9,rt9,rt40,rt9,rt9,rt9,rt40,rt9,rt535,rt47,rt47,rt350,rt351],
quote90 0 177119145742 0 250671290 990891 0 0 [rt1,rt2,rt2,rt1,rt2,rt39,rt0,rt7,rt1,rt6,rt0,rt1,rt0,rt0,rt1,rt1,rt2,rt6,rt0,rt405,rt406,rt448,rt614,rt420,rt421] [rt67,rt67,rt67,rt67,rt67,rt1,rt67,rt67,(244748419,1024338),rt0,rt6,rt62,rt62,rt62,rt1,rt62,rt62,rt62,rt2,rt62,rt449,rt422,rt422,rt420,rt421],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt7,rt6,rt0,rt0,rt0,rt119,rt7,rt24,rt1,rt1,rt45,rt7,rt0,rt7,rt2,rt1,rt0,rt1,rt0,rt41,rt369,rt450,rt105,rt352,rt353] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt81,rt9,rt9,rt9,rt81,rt9,rt9,rt9,rt81,rt9,rt370,rt47,rt47,rt352,rt353],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt2,rt1,rt2,rt2,rt0,rt7,rt7,rt24,rt1,rt0,rt45,rt7,rt2,rt7,rt2,rt2,rt2,rt0,rt0,rt41,rt64,rt93,rt105,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt47,rt47,rt58,rt59],
quote90 12055 120119401129 4366222676 202924386 1260521 0 0 [rt27,rt15,rt15,rt29,rt1,rt119,rt0,rt24,rt1,rt1,rt371,rt0,rt27,rt0,rt0,rt0,rt120,rt6,rt1,rt41,rt64,rt93,rt105,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt3,rt3,rt9,rt9,rt9,rt6,rt9,rt9,rt9,rt15,rt9,rt65,rt47,rt47,rt58,rt59]]
private theorem success : checkAll pk2_28_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_16_0_0 lg mn ≤ 112261526114492262 := by decide +kernel
theorem cert : Cert pk2_28_16_0_0 vx1 112261526114492262 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_16_0_0 112261526114492262 ≤ 115408099221030433 := by decide +kernel
end pk2_28_16_0_0_v

namespace pk2_28_20_20_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![82805968191,3960647502,1399133443,0],
![0,217795606768,0,0],
vx0,
![501366216900,0,0,2352167719],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,1721716015],
vx0,
![2881166169660,326529839603,41812904525,0],
![19090484699017,236287566018,33008235482,0],
![12573960804294,0,0,0],
![0,448189766995,42076340478,0],
![24615451164691,205723331472,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx11
  | some i => match i.val with
    | 1 => ![635935335964,51513251486,12004901818,249721207]
    | 3 => ![585363842949,51513399081,11046669296,249721453]
    | 4 => ![585363842949,51513399081,11046669296,249721453]
    | 5 => ![1323144806247,96917869424,19167021270,511240894]
    | 7 => vx11
    | 9 => vx11
    | 10 => vx11
    | 12 => vx11
    | 13 => vx11
    | 15 => vx64
    | 16 => ![2543544507249,195319576992,35435513427,299769539]
    | 17 => ![1351720515247,96917869424,19167021270,511240894]
    | 18 => vx11
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt2,rt2,rt2,rt310,rt0,rt304,rt0,rt0,(95827144,2837182),rt1,rt2,rt1,(167697520,1560938),rt0,(136102328,1961203),(180597283,1445442),(185961591,1401013),(49426602,5629849),rt305,rt592,(106005892,2552763),rt166,rt167] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt354,rt354,rt354,rt289,rt289,rt289,rt354,rt289,rt289,rt289,rt354,rt289,rt306,(74584219,3682684),(74584219,3682684),rt166,rt167],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt7,rt1,rt0,rt7,rt155,rt200,rt156,rt6,rt0,rt615,rt1,(169751311,1537485),rt1,(159141875,1658641),rt2,rt616,rt0,rt0,rt617,rt157,rt29,(104920691,2578637),rt70,rt71] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt197,rt197,rt197,rt143,rt143,rt143,rt197,rt143,rt143,rt143,rt197,rt143,rt158,rt618,rt618,rt70,rt71],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt0,rt2,rt1,rt0,rt155,rt200,rt156,rt2,(202544204,1263670),rt615,rt0,(169751311,1537485),rt0,(159141875,1658641),rt0,rt616,rt2,rt2,rt617,rt157,rt29,(104920691,2578637),rt70,rt71] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt197,rt197,rt197,rt143,rt143,rt143,rt197,rt143,rt143,rt143,rt197,rt143,rt158,rt618,rt618,rt70,rt71],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt1,rt2,rt1,rt0,rt0,rt177,rt2,rt28,rt0,rt1,rt241,rt0,rt452,rt0,rt0,rt2,rt327,rt6,rt2,rt213,(49365802,5637067),(96286159,2823876),rt373,rt385,rt386] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt37,rt37,rt37,rt144,rt144,rt144,rt37,rt144,rt144,rt144,rt37,rt144,(129938209,2054028),rt214,rt214,rt385,rt386],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt0,rt0,rt1,rt0,rt0,rt42,rt6,rt28,rt0,rt0,rt241,rt0,rt452,rt0,rt2,rt1,rt327,rt6,rt2,rt213,rt290,rt453,rt373,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt37,rt37,rt37,rt33,rt33,rt33,rt37,rt33,rt33,rt33,rt37,rt33,rt291,rt214,rt214,rt44,rt61],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt0,rt2,rt0,rt2,rt7,rt42,rt2,rt28,rt2,rt0,rt241,rt0,rt452,rt1,rt0,rt1,rt327,rt619,rt0,rt213,rt290,rt453,rt373,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt37,rt37,rt37,rt33,rt33,rt33,rt37,rt33,rt33,rt33,rt37,rt33,rt291,rt214,rt214,rt44,rt61],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt0,rt0,rt1,rt6,rt0,rt42,rt7,rt28,rt1,rt0,rt241,rt0,rt0,rt1,rt620,rt0,rt327,rt2,rt0,rt213,rt290,rt453,rt373,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt37,rt37,rt37,rt33,rt33,rt33,rt37,rt33,rt33,rt33,rt37,rt33,rt291,rt214,rt214,rt44,rt61],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt27,rt2,rt2,rt15,rt15,rt2,rt6,rt28,rt1,rt29,rt241,rt0,rt15,rt0,rt29,rt0,rt15,rt27,rt29,rt213,rt290,rt453,rt373,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt37,rt37,rt37,rt33,rt33,rt33,rt37,rt33,rt33,rt33,rt37,rt33,rt291,rt214,rt214,rt44,rt61],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt1,rt6,rt2,rt0,rt42,rt1,rt28,rt0,rt2,rt241,rt1,rt0,rt2,rt2,rt6,rt327,rt0,rt2,rt213,rt290,rt453,rt373,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt37,rt37,rt37,rt33,rt33,rt33,rt37,rt33,rt33,rt33,rt37,rt33,rt291,rt214,rt214,rt44,rt61],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt2,rt2,rt1,rt0,rt2,rt536,rt0,rt372,rt2,rt1,(105213279,2571661),rt1,rt0,rt0,rt6,rt1,(149433360,1769508),rt2,rt1,(54267871,5116066),(54654441,5078228),(98354699,2763912),(108089337,2503087),rt621,rt622] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt355,rt355,rt355,rt292,rt292,rt292,rt355,rt292,rt292,rt292,rt355,rt292,(143858700,1844401),(76050101,3611880),(76050101,3611880),rt621,rt622],
quote90 0 195318796173 0 250671290 990891 0 0 [rt0,rt0,rt6,rt2,rt2,rt1,rt7,rt1,rt0,rt2,rt0,rt1,rt0,rt2,rt2,rt1,rt0,rt2,rt1,(96933235,2805118),(61947245,4462550),(101207126,2681225),(126450422,2117662),(112153041,2406195),(126861057,2109778)] [rt246,rt246,rt246,rt246,rt246,rt246,rt0,rt246,(193866504,1335542),rt0,(193866504,1335542),rt293,rt293,rt293,rt6,rt293,rt293,rt293,(193866504,1335542),rt293,(163054456,1613960),(88968697,3068350),(88968697,3068350),(112153041,2406195),(126861057,2109778)],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt2,rt0,rt2,rt1,rt0,rt177,rt7,rt28,rt0,rt0,rt241,rt0,rt2,rt2,rt0,rt2,rt2,rt0,rt1,rt213,(49660399,5602094),(96401384,2820536),rt373,rt387,rt388] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt37,rt37,rt37,rt144,rt144,rt144,rt37,rt144,rt144,rt144,rt37,rt144,(130713632,2042351),rt214,rt214,rt387,rt388],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt0,rt1,rt2,rt7,rt42,rt0,rt28,rt1,rt0,rt241,rt0,rt452,rt6,rt620,rt0,rt6,rt619,rt1,rt213,rt290,rt453,rt373,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt37,rt37,rt37,rt33,rt33,rt33,rt37,rt33,rt33,rt33,rt37,rt33,rt291,rt214,rt214,rt44,rt61],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt29,rt27,rt15,rt29,rt2,rt42,rt7,rt28,rt0,rt0,rt27,rt2,rt27,rt2,rt2,rt0,rt2,rt6,rt1,rt213,rt290,rt453,rt373,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt37,rt37,rt37,rt33,rt33,rt33,rt37,rt33,rt33,rt33,rt37,rt33,rt291,rt214,rt214,rt44,rt61]]
private theorem success : checkAll pk2_28_20_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_20_20_0 lg mn ≤ 92355285724694662 := by decide +kernel
theorem cert : Cert pk2_28_20_20_0 vx1 92355285724694662 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_20_20_0 92355285724694662 ≤ 95501858831232833 := by decide +kernel
end pk2_28_20_20_0_v

namespace pk2_28_20_4_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![82805968191,3960647502,1399133443,0],
vx0,
![501366216900,0,0,0],
![0,217795606768,0,2352167719],
vx0,
![0,0,0,985401789],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2881166169661,598969284335,41812904525,0],
![17780971077000,0,49507639107,0],
vx0,
![15955587327360,617761219752,33318598877,0],
vx42] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx12
  | some i => match i.val with
    | 1 => ![635935335964,51513251486,12004901927,249721207]
    | 3 => ![585363808968,51513383227,11046669287,249721890]
    | 4 => ![585363808968,51513383227,11046669287,249721890]
    | 5 => ![1323144806247,96917869424,19167021121,511240894]
    | 7 => vx12
    | 9 => vx12
    | 10 => vx12
    | 12 => vx12
    | 13 => vx12
    | 15 => ![1836142588247,96917869424,19222675595,511240894]
    | 16 => ![2543544507248,140715501730,35435513650,404964895]
    | 17 => ![1351720515247,96917869424,19167021121,511240894]
    | 18 => vx12
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt1,rt2,rt2,rt6,rt310,rt0,rt304,rt6,rt0,(95827144,2837182),rt1,(178877333,1459688),rt0,(167697520,1560938),rt1,(136102328,1961203),(180597283,1445442),rt0,(49426602,5629849),rt305,rt362,(124691513,2151433),rt203,rt204] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt354,rt354,rt354,rt289,rt289,rt289,rt354,rt289,rt289,rt289,rt354,rt289,rt306,(87731135,3111214),(87731135,3111214),rt203,rt204],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt7,rt7,rt2,rt7,rt155,rt200,rt156,rt2,(202544204,1263670),rt615,rt0,rt2,rt1,(159141875,1658641),rt7,rt616,(171383511,1521754),rt2,rt617,rt157,rt207,(123606312,2172269),rt103,rt104] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt197,rt197,rt197,rt143,rt143,rt143,rt197,rt143,rt143,rt143,rt197,rt143,rt158,rt192,rt192,rt103,rt104],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt39,rt0,rt2,rt0,rt0,rt155,rt200,rt156,rt0,(202544204,1263670),rt615,rt1,(169751311,1537485),rt0,rt6,rt6,rt616,rt2,rt2,rt617,rt157,rt207,(123606312,2172269),rt103,rt104] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt197,rt197,rt197,rt143,rt143,rt143,rt197,rt143,rt143,rt143,rt197,rt143,rt158,rt192,rt192,rt103,rt104],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt0,rt1,rt0,rt2,rt2,rt177,rt0,rt28,rt0,rt0,rt241,rt0,rt452,rt2,rt2,rt0,rt327,rt2,rt2,rt213,(49365802,5637067),(91005862,2997792),rt374,rt573,rt574] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt37,rt37,rt37,rt144,rt144,rt144,rt37,rt144,rt144,rt144,rt37,rt144,(129938209,2054028),rt215,rt215,rt573,rt574],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt0,rt0,rt2,rt2,rt0,rt42,rt2,rt28,rt1,rt0,rt241,rt2,rt452,rt6,rt2,rt0,rt327,rt6,rt1,rt213,rt290,rt454,rt374,rt135,rt136] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt37,rt37,rt37,rt33,rt33,rt33,rt37,rt33,rt33,rt33,rt37,rt33,rt291,rt215,rt215,rt135,rt136],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt0,rt0,rt6,rt0,rt0,rt42,rt6,rt28,rt1,rt0,rt241,rt1,rt452,rt6,rt2,rt2,rt327,rt619,rt1,rt213,rt290,rt454,rt374,rt135,rt136] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt37,rt37,rt37,rt33,rt33,rt33,rt37,rt33,rt33,rt33,rt37,rt33,rt291,rt215,rt215,rt135,rt136],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt7,rt0,rt2,rt2,rt2,rt42,rt7,rt28,rt6,rt1,rt241,rt1,rt0,rt1,rt0,rt0,rt2,rt2,rt1,rt213,rt290,rt454,rt374,rt135,rt136] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt37,rt37,rt37,rt33,rt33,rt33,rt37,rt33,rt33,rt33,rt37,rt33,rt291,rt215,rt215,rt135,rt136],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt15,rt15,rt15,rt15,rt2,rt0,rt0,rt28,rt0,rt2,rt241,rt0,rt15,rt2,rt15,rt2,rt2,rt15,rt29,rt213,rt290,rt454,rt374,rt135,rt136] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt37,rt37,rt37,rt33,rt33,rt33,rt37,rt33,rt33,rt33,rt37,rt33,rt291,rt215,rt215,rt135,rt136],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt2,rt1,rt1,rt1,rt42,rt462,rt28,rt0,rt0,rt241,rt0,rt0,rt2,rt6,rt2,rt327,rt619,rt2,rt213,rt290,rt454,rt374,rt135,rt136] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt37,rt37,rt37,rt33,rt33,rt33,rt37,rt33,rt33,rt33,rt37,rt33,rt291,rt215,rt215,rt135,rt136],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt0,rt6,rt2,rt2,rt0,rt1,rt0,rt372,rt1,rt2,(105213279,2571661),rt6,(196398118,1314574),rt0,rt2,rt2,(149433360,1769508),(198286538,1298933),rt2,(54267871,5116066),(54654441,5078228),(93074402,2926148),(126774959,2111431),(115745509,2323196),(129878580,2054926)] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt355,rt355,rt355,rt292,rt292,rt292,rt355,rt292,rt292,rt292,rt355,rt292,(143858700,1844401),(89197017,3060442),(89197017,3060442),(115745509,2323196),(129878580,2054926)],
quote90 0 140714714524 0 202924386 1260521 0 0 [rt2,rt7,rt15,rt0,rt2,rt7,rt0,(242708944,1035855),rt0,rt0,rt6,rt1,rt1,rt2,rt1,rt7,rt2,rt0,rt0,(96933235,2805118),(61947245,4462550),(95926829,2834292),(145136044,1825166),(118321696,2273733),(131319317,2033230)] [rt246,rt246,rt246,rt246,rt246,rt246,rt246,rt246,rt0,rt2,rt0,rt293,rt293,rt293,rt0,rt293,rt293,rt293,rt2,rt293,(163054456,1613960),(102115613,2654890),(102115613,2654890),(118321696,2273733),(131319317,2033230)],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt1,rt0,rt0,rt6,rt7,rt177,rt7,rt28,rt0,rt2,rt241,rt6,rt2,rt2,rt620,rt7,rt327,(197751401,1303366),rt0,rt213,(49660399,5602094),(91121087,2993802),rt374,rt575,rt576] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt37,rt37,rt37,rt144,rt144,rt144,rt37,rt144,rt144,rt144,rt37,rt144,(130713632,2042351),rt215,rt215,rt575,rt576],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt1,rt0,rt2,rt1,rt7,rt42,rt1,rt28,rt0,rt1,rt241,rt2,rt2,rt6,rt0,rt2,rt6,rt2,rt0,rt213,rt290,rt454,rt374,rt135,rt136] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt37,rt37,rt37,rt33,rt33,rt33,rt37,rt33,rt33,rt33,rt37,rt33,rt291,rt215,rt215,rt135,rt136],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt2,rt15,rt6,rt6,rt0,rt42,rt0,rt28,rt0,rt1,rt27,rt0,rt15,rt2,rt620,rt2,rt327,rt2,rt0,rt213,rt290,rt454,rt374,rt135,rt136] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt37,rt37,rt37,rt33,rt33,rt33,rt37,rt33,rt33,rt33,rt37,rt33,rt291,rt215,rt215,rt135,rt136]]
private theorem success : checkAll pk2_28_20_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_20_4_0 lg mn ≤ 93462397853799260 := by decide +kernel
theorem cert : Cert pk2_28_20_4_0 vx1 93462397853799260 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_20_4_0 93462397853799260 ≤ 96608970960337431 := by decide +kernel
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
private def lg : Ledger := ⟨vx1,![1274378048633,64777183808,9030107130,236839137],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,13651916129,6478757368,0],
vx0,
![0,101758299201,0,0],
![0,0,0,1475541057],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2390507821400,700101604397,36614132919,0],
![17256144161000,0,77745556186,1053790992],
![16624797967360,0,0,0],
![0,622974938631,1547813629,0],
![24732343923640,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx66
  | some i => match i.val with
    | 1 => ![635935335967,51513242366,12004901480,249721137]
    | 3 => ![585363822991,51513468655,11046669604,249721459]
    | 4 => ![585363822991,51513468655,11046669604,249721459]
    | 5 => ![2458921017600,120120187074,22681077832,428171374]
    | 7 => ![2100982432600,120120187074,22681077832,428171521]
    | 9 => vx66
    | 10 => ![2100982432600,120120187074,22681077806,428171521]
    | 12 => ![2139620769600,120120187074,24425078262,494398724]
    | 13 => ![2100982432600,120120187074,22681077806,428171521]
    | 15 => ![2934299073600,120120187847,22681078243,428171374]
    | 16 => ![3949668857600,171303804778,49919123044,290087636]
    | 17 => ![2215789662100,120120187074,22681077875,428171374]
    | 18 => vx66
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt2,rt0,rt0,rt347,rt0,rt280,rt7,rt1,(140376326,1896842),rt0,rt2,rt39,rt2,rt1,rt2,rt0,rt6,(72404601,3801665),rt400,rt401,(160672017,1641167),rt203,rt204] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt164,rt164,rt164,rt294,rt294,rt294,rt164,rt294,rt294,rt294,rt164,rt294,rt435,(113046501,2384892),(113046501,2384892),rt203,rt204],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt39,rt7,rt7,rt1,rt7,rt178,rt7,rt141,rt39,rt0,rt623,rt7,rt2,rt1,rt0,rt0,(192431368,1347428),rt1,rt1,rt624,rt235,rt236,(159586816,1653560),rt103,rt104] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt145,rt145,rt145,rt10,rt145,rt145,rt145,rt10,rt145,rt245,rt625,rt625,rt103,rt104],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt39,rt0,rt0,rt0,rt0,rt178,rt7,rt141,rt7,rt0,rt623,rt7,rt2,rt7,rt0,rt2,(192431368,1347428),rt1,rt2,rt624,rt235,rt236,(159586816,1653560),rt103,rt104] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt145,rt145,rt145,rt10,rt145,rt145,rt145,rt10,rt145,rt245,rt625,rt625,rt103,rt104],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt0,rt6,rt7,rt0,rt0,rt7,rt6,rt24,rt2,rt0,rt319,rt0,rt0,rt2,rt0,rt1,rt626,rt0,rt1,rt216,(49994109,5562478),(89135374,3062577),rt375,rt348,rt349] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt165,rt165,rt165,rt26,rt26,rt26,rt165,rt26,rt26,rt26,rt165,rt26,rt2,rt217,rt217,rt348,rt349],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt0,rt2,rt1,rt0,rt2,rt7,rt1,rt24,rt0,rt6,rt319,rt0,rt1,rt2,rt2,rt0,rt626,rt0,rt2,rt216,rt320,rt321,rt375,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt26,rt3,rt26,rt26,rt26,rt3,rt26,rt455,rt217,rt217,rt58,rt59],
quote90 12055 120119401129 3756965054 202924386 1260521 0 0 [rt0,rt0,rt2,rt0,rt2,rt7,rt2,rt24,rt0,rt1,rt319,rt7,rt0,rt1,rt2,rt0,rt0,rt2,rt0,rt216,rt320,rt321,rt375,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt26,rt3,rt26,rt26,rt26,rt3,rt26,rt455,rt217,rt217,rt58,rt59],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt7,rt1,rt2,rt2,rt2,rt119,rt7,rt24,rt1,rt2,rt2,rt1,rt0,rt1,rt6,rt1,rt1,rt0,rt1,rt216,rt320,rt321,rt375,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt26,rt3,rt26,rt26,rt26,rt3,rt26,rt2,rt217,rt217,rt58,rt59],
quote90 12055 120119401129 3544132756 170456489 1529432 0 0 [rt0,rt15,rt6,rt6,rt15,rt2,rt15,(167295004,1565535),rt0,rt29,rt6,rt0,rt6,rt0,rt27,rt0,rt27,rt27,rt15,(81325837,3367755),(46702355,5966419),(87847873,3107170),rt2,(114349291,2353830),(128601658,2076358)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt27,rt627,rt627,rt456,rt456,rt456,rt627,rt456,rt456,rt456,rt627,rt456,(149046801,1773923),(115747752,2323153),(115747752,2323153),(114349291,2353830),(128601658,2076358)],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt0,rt0,rt0,rt2,rt119,rt7,rt24,rt7,rt0,rt319,rt7,rt0,rt1,rt0,rt6,rt0,rt2,rt0,rt216,rt320,rt321,rt375,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt26,rt3,rt26,rt26,rt26,rt3,rt26,rt2,rt217,rt217,rt58,rt59],
quote90 12055 120119401129 3413699054 202924386 1260521 0 0 [rt0,rt0,rt0,rt1,rt6,rt7,rt1,rt24,rt1,rt1,rt319,rt7,rt1,rt1,rt1,rt0,rt2,rt0,rt2,rt216,(54894914,5054690),(91052221,2996187),rt375,rt350,rt351] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt356,rt356,rt356,rt26,rt26,rt26,rt356,rt26,rt26,rt26,rt356,rt26,rt2,rt217,rt217,rt350,rt351],
quote90 0 171303023664 0 250671290 990891 0 0 [rt0,rt0,rt2,rt2,rt1,rt7,rt1,rt39,rt7,rt0,(176421309,1480029),rt7,rt6,rt7,rt15,rt0,rt2,rt0,rt0,(148415427,1781133),(65362644,4222106),(95146454,2856914),(193383358,1339543),(119737782,2246545),(132288110,2018641)] [rt218,rt218,rt218,rt218,rt218,rt218,rt218,rt218,rt218,rt1,rt1,rt295,rt295,rt295,rt218,rt295,rt295,rt295,rt218,rt295,rt6,(136061732,1961815),(136061732,1961815),(119737782,2246545),(132288110,2018641)],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt2,rt0,rt0,rt2,rt6,rt7,rt0,rt24,rt0,rt1,rt2,rt0,rt6,rt0,rt0,rt0,rt6,rt0,rt2,rt216,(47487601,5864429),(88155005,3096533),rt375,rt352,rt353] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt174,rt174,rt174,rt26,rt26,rt26,rt174,rt26,rt26,rt26,rt174,rt26,(151552851,1745304),rt217,rt217,rt352,rt353],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt2,rt1,rt0,rt1,rt1,rt7,rt7,rt24,rt7,rt0,rt319,rt7,rt6,rt7,rt2,rt0,rt0,rt1,rt0,rt216,rt320,rt321,rt375,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt26,rt3,rt26,rt26,rt26,rt3,rt26,rt6,rt217,rt217,rt58,rt59],
quote90 12055 120119401129 4366222676 170456489 1529432 0 0 [rt192,rt2,rt2,rt6,rt1,rt7,rt0,rt24,rt0,rt0,rt6,rt1,rt27,rt2,rt2,rt2,rt0,rt2,rt1,rt216,rt320,rt321,rt375,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt26,rt15,rt26,rt26,rt26,rt27,rt26,rt455,rt217,rt217,rt58,rt59]]
private theorem success : checkAll pk2_28_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_0_0 lg mn ≤ 111201287783089941 := by decide +kernel
theorem cert : Cert pk2_28_24_0_0 vx1 111201287783089941 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_0_0 111201287783089941 ≤ 114347860889628112 := by decide +kernel
end pk2_28_24_0_0_v

namespace pk2_28_24_24_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,81747123126,5258220766,0],
vx0,
vx0,
vx67,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2270117629400,749580607665,107838539528,1141883018],
![16907999857001,0,0,0],
vx0,
![15021219562310,377368402134,1547837783,0],
![24615451164690,229790625432,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx19
  | some i => match i.val with
    | 1 => ![635935335966,51513242366,12004901738,249721137]
    | 3 => ![585363808968,51513487355,11046669605,249722208]
    | 4 => ![585363808968,51513487355,11046669605,249722208]
    | 5 => ![2458921017599,120120187074,22681078041,428171374]
    | 7 => vx19
    | 9 => vx19
    | 10 => vx19
    | 12 => ![2100982432599,120120187074,25034462886,545284144]
    | 13 => vx19
    | 15 => ![2934299073599,120120187074,22681078243,428171374]
    | 16 => ![3571469348319,180285070559,56567587199,352393383]
    | 17 => ![2215789662099,120120187074,22681078041,428171374]
    | 18 => vx19
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt2,rt1,rt0,rt347,rt1,rt280,rt1,rt2,rt6,rt7,rt1,rt39,rt6,rt0,rt2,rt1,rt1,(69192663,3982102),rt228,rt229,(151904536,1741288),rt166,rt167] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt164,rt164,rt164,rt182,rt182,rt182,rt164,rt182,rt182,rt182,rt164,rt182,rt2,(106877846,2531973),(106877846,2531973),rt166,rt167],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt7,rt1,rt0,rt1,rt1,rt1,rt141,rt7,rt2,rt503,rt7,rt1,rt39,rt2,rt1,rt0,rt0,rt2,rt504,rt116,rt117,(150819335,1753681),rt70,rt71] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt96,rt96,rt96,rt10,rt96,rt96,rt96,rt10,rt96,rt324,rt628,rt628,rt70,rt71],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt2,rt0,rt2,rt1,rt178,(282771451,878100),rt141,rt1,rt0,rt503,rt7,rt1,rt7,rt0,rt1,(183586900,1420681),rt1,rt0,rt504,rt116,rt117,(150819335,1753681),rt70,rt71] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt96,rt96,rt96,rt10,rt96,rt96,rt96,rt10,rt96,rt324,rt628,rt628,rt70,rt71],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt2,rt0,rt1,rt0,rt2,rt119,rt0,rt24,rt0,rt2,rt175,rt1,rt0,rt0,rt0,rt0,rt296,rt0,rt7,rt153,(48752973,5709818),(87246122,3128012),rt376,rt505,rt506] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt165,rt165,rt165,rt19,rt19,rt19,rt165,rt19,rt19,rt19,rt165,rt19,rt1,rt219,rt219,rt505,rt506],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt1,rt1,rt1,rt2,rt1,rt7,rt0,rt24,rt2,rt2,rt175,rt1,rt2,rt0,rt1,rt0,rt296,rt2,rt0,rt153,rt183,rt184,rt376,rt99,rt100] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt19,rt19,rt19,rt3,rt19,rt19,rt19,rt3,rt19,rt0,rt219,rt219,rt99,rt100],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt0,rt0,rt0,rt0,rt1,rt7,rt0,rt24,rt6,rt7,rt175,rt7,rt6,rt7,rt1,rt0,rt2,rt1,rt0,rt153,rt183,rt184,rt376,rt99,rt100] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt19,rt19,rt19,rt3,rt19,rt19,rt19,rt3,rt19,rt423,rt219,rt219,rt99,rt100],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt1,rt2,rt0,rt2,rt0,rt119,rt629,rt24,rt1,rt2,rt175,rt7,rt0,rt7,rt6,rt1,rt0,rt1,rt0,rt153,rt183,rt184,rt376,rt99,rt100] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt19,rt19,rt19,rt3,rt19,rt19,rt19,rt3,rt19,rt0,rt219,rt219,rt99,rt100],
quote90 12055 120119401129 3544132756 229673898 1109465 0 0 [rt6,rt15,rt15,rt15,rt6,rt6,rt15,(171468869,1521047),rt0,rt15,rt2,rt0,rt0,rt0,rt6,rt1,rt6,rt6,rt15,(79717541,3437914),rt183,rt184,(156433929,1689564),rt99,rt100] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt15,rt3,rt29,rt185,rt185,rt185,rt3,rt185,rt185,rt185,rt15,rt185,rt0,(110064662,2455989),(110064662,2455989),rt99,rt100],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt2,rt2,rt1,rt1,rt119,rt7,rt24,rt7,rt1,rt175,rt1,rt7,rt7,rt0,rt0,rt6,rt0,rt0,rt153,rt183,rt184,rt376,rt99,rt100] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt19,rt19,rt19,rt3,rt19,rt19,rt19,rt3,rt19,rt423,rt219,rt219,rt99,rt100],
quote90 12055 120119401129 3413699054 202924386 1260521 0 0 [rt0,rt2,rt0,rt1,rt6,rt1,rt0,rt24,rt2,rt1,rt175,rt1,rt0,rt1,(249457988,997743),rt2,rt2,rt6,rt1,rt153,(53653778,5176175),(89162969,3061622),rt376,rt507,rt508] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt247,rt247,rt247,rt19,rt19,rt19,rt247,rt19,rt19,rt19,rt247,rt19,rt2,rt219,rt219,rt507,rt508],
quote90 0 180284289740 0 250671290 990891 0 0 [rt1,rt0,rt27,rt2,rt1,rt7,rt2,rt39,rt0,rt0,rt2,rt1,rt0,rt1,rt0,rt0,rt6,rt1,rt1,rt2,(60222544,4597278),(91732203,2972635),(192145281,1349798),(112443232,2399276),(127059586,2105966)] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt2,rt0,rt2,rt297,rt297,rt297,rt0,rt297,rt297,rt297,rt0,rt297,rt7,(135190658,1974932),(135190658,1974932),(112443232,2399276),(127059586,2105966)],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt2,rt0,rt1,rt0,rt2,rt119,rt7,rt24,rt7,rt6,rt175,rt39,rt0,rt7,rt0,rt2,rt2,rt6,rt2,rt153,(46246465,6025631),(86265753,3166283),rt376,rt509,rt510] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt174,rt174,rt174,rt19,rt19,rt19,rt174,rt19,rt19,rt19,rt174,rt19,(196871200,1310656),rt219,rt219,rt509,rt510],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt2,rt2,rt0,rt2,rt1,rt1,rt7,rt24,rt1,rt1,rt175,rt7,rt0,rt7,rt0,rt1,rt296,rt2,rt2,rt153,rt183,rt184,rt376,rt99,rt100] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt19,rt19,rt19,rt3,rt19,rt19,rt19,rt3,rt19,rt423,rt219,rt219,rt99,rt100],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt6,rt2,rt2,rt27,rt0,rt7,rt1,rt24,rt0,rt0,rt6,rt2,rt15,rt0,rt0,rt1,rt2,rt0,rt0,rt153,rt183,rt184,rt376,rt99,rt100] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt19,rt19,rt19,rt3,rt19,rt19,rt19,rt29,rt19,rt423,rt219,rt219,rt99,rt100]]
private theorem success : checkAll pk2_28_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_24_0 lg mn ≤ 109053061342610072 := by decide +kernel
theorem cert : Cert pk2_28_24_24_0 vx1 109053061342610072 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_24_0 109053061342610072 ≤ 112199634449148243 := by decide +kernel
end pk2_28_24_24_0_v

namespace pk2_28_24_8_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,10613328139,5258220766,0],
![0,71133794988,0,0],
vx0,
vx67,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2270117629400,478926677293,115141901435,967748348],
![16907999857001,270653930373,0,0],
![16975947153635,0,0,0],
![0,361068772691,0,5754],
![24288764188366,246090254874,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2100982558884,120120187074,22681078008,428171491]
  | some i => match i.val with
    | 1 => ![635935335965,51513242366,12004901820,249721137]
    | 3 => ![585363808968,51513487353,11046669295,249721863]
    | 4 => ![585363808968,51513487353,11046669295,249721863]
    | 5 => ![2458921017599,120120187074,22681078244,428171374]
    | 7 => vx34
    | 9 => vx34
    | 10 => vx34
    | 12 => ![2100982558884,120120187074,25034462853,428171391]
    | 13 => vx34
    | 15 => ![2934299073599,120120187074,22681078244,428171374]
    | 16 => ![3571469235600,180285070559,56567587044,352393383]
    | 17 => ![2215789572600,120120187074,22681078244,428171374]
    | 18 => vx34
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt0,rt2,rt0,rt347,rt1,rt280,rt1,rt0,(134149099,1990617),rt7,rt6,rt7,rt0,rt2,rt6,rt1,rt0,(69192663,3982102),rt228,rt229,rt312,rt169,rt170] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt164,rt164,rt164,rt182,rt182,rt182,rt164,rt182,rt182,rt182,rt164,rt182,rt0,rt336,rt336,rt169,rt170],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt7,rt1,rt1,rt7,rt178,rt1,rt141,rt1,rt2,rt503,rt7,rt2,rt1,rt2,rt1,rt0,rt0,rt0,rt504,rt116,rt117,rt171,rt72,rt73] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt96,rt96,rt96,rt10,rt96,rt96,rt96,rt10,rt96,rt6,rt195,rt195,rt72,rt73],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt1,rt0,rt1,rt178,rt1,rt141,rt1,rt0,rt503,rt1,rt2,rt7,rt0,rt2,rt0,rt0,rt1,rt504,rt116,rt117,rt171,rt72,rt73] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt96,rt96,rt96,rt10,rt96,rt96,rt96,rt10,rt96,rt324,rt195,rt195,rt72,rt73],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt1,rt1,rt7,rt1,rt1,rt1,rt7,rt24,rt6,rt1,rt175,rt0,rt0,rt0,rt0,rt2,rt296,rt0,rt7,rt153,(48752973,5709818),(87246122,3128012),rt220,rt322,rt630] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt165,rt165,rt165,rt19,rt19,rt19,rt165,rt19,rt19,rt19,rt165,rt19,rt0,rt221,rt221,rt322,rt630],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt0,rt0,rt7,rt2,rt0,rt0,rt1,rt24,rt2,rt0,rt175,rt2,rt1,rt0,rt0,rt0,rt296,rt2,rt2,rt153,rt183,rt184,rt220,rt146,rt147] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt19,rt19,rt19,rt3,rt19,rt19,rt19,rt3,rt19,rt0,rt221,rt221,rt146,rt147],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt0,rt2,rt2,rt0,rt0,rt1,rt2,rt24,rt1,rt7,rt175,rt7,rt0,rt7,rt0,rt2,rt2,rt0,rt1,rt153,rt183,rt184,rt220,rt146,rt147] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt19,rt19,rt19,rt3,rt19,rt19,rt19,rt3,rt19,rt423,rt221,rt221,rt146,rt147],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt0,rt6,rt2,rt0,rt2,rt7,rt1,rt24,rt39,rt0,rt175,rt7,rt1,rt1,rt0,rt0,rt296,rt0,rt0,rt153,rt183,rt184,rt220,rt146,rt147] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt19,rt19,rt19,rt3,rt19,rt19,rt19,rt3,rt19,rt423,rt221,rt221,rt146,rt147],
quote90 12055 120119401129 3544132756 229673898 1109465 0 0 [rt2,rt2,rt1,rt1,rt6,(287752375,860598),rt0,(171468869,1521047),rt7,rt2,rt2,rt7,rt6,rt7,rt6,rt0,rt2,rt0,rt0,(79717541,3437914),rt183,rt184,(164705007,1595112),rt146,rt147] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt185,rt185,rt185,rt3,rt185,rt185,rt185,rt3,rt185,rt6,(115884055,2320536),(115884055,2320536),rt146,rt147],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt2,rt0,rt0,rt2,rt0,rt0,rt2,rt24,rt6,rt6,rt175,rt6,rt1,rt15,rt29,rt0,rt27,rt0,rt0,rt153,rt183,rt184,rt220,rt146,rt147] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt19,rt19,rt19,rt15,rt19,rt19,rt19,rt15,rt19,rt0,rt221,rt221,rt146,rt147],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt6,rt0,rt6,rt1,rt0,rt1,rt1,rt24,rt0,rt7,rt175,rt0,rt0,rt1,rt1,rt0,rt296,rt2,rt1,rt153,(53653778,5176175),(89162969,3061622),rt220,rt322,rt631] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt247,rt247,rt247,rt19,rt19,rt19,rt247,rt19,rt19,rt19,rt247,rt19,rt0,rt221,rt221,rt322,rt631],
quote90 0 180284289740 0 250671290 990891 0 0 [rt1,rt1,rt0,rt1,rt2,rt7,rt0,rt7,rt1,rt1,rt2,rt7,rt0,rt7,rt0,rt1,rt1,rt0,rt0,(162699448,1618014),(60222544,4597278),(91732203,2972635),(200416359,1281293),(118262432,2274871),(130375351,2047445)] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt297,rt297,rt297,rt1,rt297,rt297,rt297,rt1,rt297,rt2,(141010050,1887299),(141010050,1887299),(118262432,2274871),(130375351,2047445)],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt2,rt0,rt0,rt1,rt0,rt1,rt0,rt24,rt0,rt0,rt175,rt0,rt2,rt0,rt6,rt1,rt296,rt1,rt0,rt153,(46246465,6025631),(86265753,3166283),rt220,rt322,rt632] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt174,rt174,rt174,rt19,rt19,rt19,rt15,rt19,rt19,rt19,rt174,rt19,rt0,rt221,rt221,rt322,rt632],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt0,rt2,rt0,rt1,rt7,rt1,rt24,rt7,rt1,rt175,rt1,rt2,rt7,rt0,rt0,rt6,(243563924,1031027),rt1,rt153,rt183,rt184,rt220,rt146,rt147] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt19,rt19,rt19,rt3,rt19,rt19,rt19,rt3,rt19,rt423,rt221,rt221,rt146,rt147],
quote90 12055 120119401129 4366222676 202924386 1260521 0 0 [rt6,rt6,rt27,rt2,rt2,rt1,rt0,rt24,rt2,rt0,rt371,rt2,rt15,rt1,rt0,rt2,rt296,rt0,rt1,rt153,rt183,rt184,rt220,rt146,rt147] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt19,rt19,rt19,rt3,rt19,rt19,rt19,rt15,rt19,rt0,rt221,rt221,rt146,rt147]]
private theorem success : checkAll pk2_28_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_8_0 lg mn ≤ 109791900086083369 := by decide +kernel
theorem cert : Cert pk2_28_24_8_0 vx1 109791900086083369 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_8_0 109791900086083369 ≤ 112938473192621540 := by decide +kernel
end pk2_28_24_8_0_v

namespace pk2_28_28_12_0_v
private def lg : Ledger := ⟨vx1,vx52,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx68,
vx0,
vx0,
![0,119440618206,0,2271037592],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3168467879911,461199682675,122165458278,178680749],
![16907999857001,270653930373,0,0],
![17140560037766,0,0,0],
![0,361068772691,0,5754],
vx63] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx2
  | some i => match i.val with
    | 1 => ![635935335965,51513246026,12004901819,249721207]
    | 3 => ![585363813150,51513487353,11046669243,249721356]
    | 4 => ![585363813150,51513487353,11046669243,249721356]
    | 5 => vx69
    | 7 => vx2
    | 9 => vx2
    | 10 => vx2
    | 12 => vx2
    | 13 => vx2
    | 15 => ![1836142588247,96917872789,19222675278,511240894]
    | 16 => vx70
    | 17 => vx71
    | 18 => vx2
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt1,rt0,rt0,rt310,rt0,rt304,rt0,rt6,rt519,rt0,rt520,rt0,rt2,rt0,rt633,rt521,(189081260,1375175),rt522,rt228,rt229,rt312,rt169,rt170] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt162,rt162,rt162,rt109,rt109,rt109,rt162,rt109,rt109,rt109,rt162,rt109,rt0,rt336,rt336,rt169,rt170],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt7,rt7,rt0,rt1,rt155,rt1,rt156,rt1,rt1,rt341,rt0,rt342,rt2,rt410,rt1,rt343,rt344,rt0,rt345,rt116,rt117,rt171,rt72,rt73] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt68,rt68,rt68,rt49,rt49,rt49,rt68,rt49,rt49,rt49,rt68,rt49,rt2,rt195,rt195,rt72,rt73],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt0,rt1,rt0,rt0,rt155,rt200,rt156,rt0,rt0,rt341,rt1,rt342,rt0,rt410,rt1,rt343,rt344,rt2,rt345,rt116,rt117,rt171,rt72,rt73] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt68,rt68,rt68,rt49,rt49,rt49,rt68,rt49,rt49,rt49,rt68,rt49,rt0,rt195,rt195,rt72,rt73],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt6,rt0,rt0,rt2,rt0,rt177,rt2,rt28,rt0,rt1,rt85,rt1,rt346,rt1,rt0,rt1,rt121,rt2,rt1,rt82,rt523,rt524,rt118,rt46,rt411] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt69,rt69,rt69,rt12,rt12,rt12,rt69,rt12,rt12,rt12,rt69,rt12,(198530194,1296915),rt222,rt222,rt46,rt411],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt1,rt1,rt1,rt0,rt2,rt42,rt1,rt28,rt2,rt0,rt85,rt2,rt173,rt2,rt0,rt2,rt121,rt125,rt0,rt82,rt110,rt111,rt118,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt0,rt222,rt222,rt46,rt63],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt1,rt1,rt15,rt0,rt0,rt42,rt0,rt28,rt6,rt0,rt85,rt2,rt173,rt2,rt0,rt1,rt121,rt125,rt6,rt82,rt110,rt111,rt118,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt0,rt222,rt222,rt46,rt63],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt0,rt0,rt2,rt0,rt1,rt42,rt7,rt28,rt0,rt0,rt85,rt1,rt173,rt0,rt2,rt0,rt121,rt125,rt2,rt82,rt110,rt111,rt118,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt0,rt222,rt222,rt46,rt63],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt6,rt2,rt15,rt6,rt6,rt42,rt15,rt28,rt0,rt6,rt85,rt2,rt15,rt0,rt2,rt0,rt15,rt27,rt6,rt82,rt110,rt111,rt118,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt451,rt222,rt222,rt46,rt63],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt1,rt2,rt2,rt0,rt0,rt42,rt7,rt28,rt0,rt0,rt85,rt0,rt173,rt6,rt318,rt0,rt121,rt125,rt1,rt82,rt110,rt111,rt118,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt2,rt222,rt222,rt46,rt63],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt1,rt0,rt2,rt2,rt0,rt536,rt0,rt372,rt0,rt2,rt525,rt2,rt526,rt0,rt2,rt1,(152966305,1729163),rt1,rt1,rt527,rt528,rt529,rt611,rt412,rt413] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt163,rt163,rt163,rt112,rt112,rt112,rt163,rt112,rt112,rt112,rt163,rt112,rt1,(114163121,2358269),(114163121,2358269),rt412,rt413],
quote90 0 152699463548 0 202924386 1260521 0 0 [rt1,rt0,rt15,rt2,rt7,rt7,rt1,rt7,rt6,rt2,rt6,rt1,rt0,rt0,rt2,rt2,rt0,rt1,rt0,rt530,rt531,rt532,rt612,rt414,rt415] [rt113,rt113,rt1,rt1,rt113,rt1,rt113,rt113,rt0,rt0,rt0,rt114,rt114,rt114,rt1,rt114,rt114,rt114,rt6,rt114,rt1,(131569880,2029457),(131569880,2029457),rt414,rt415],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt2,rt1,rt0,rt6,rt0,rt177,rt7,rt28,rt1,rt2,rt85,rt2,rt346,rt6,rt318,rt1,rt121,rt613,rt2,rt82,rt533,rt534,rt118,rt46,rt416] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt69,rt69,rt69,rt12,rt12,rt12,rt69,rt12,rt12,rt12,rt69,rt12,rt0,rt222,rt222,rt46,rt416],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt2,rt0,rt0,rt2,rt7,rt42,rt7,rt28,rt0,rt0,rt85,rt1,rt173,rt1,rt318,rt2,rt2,rt125,rt2,rt82,rt110,rt111,rt118,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt6,rt222,rt222,rt46,rt63],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt29,rt2,rt15,rt15,rt2,rt42,rt0,rt28,rt1,rt0,rt85,rt0,rt27,rt1,rt318,rt0,rt121,rt6,rt1,rt82,rt110,rt111,rt118,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt2,rt222,rt222,rt46,rt63]]
private theorem success : checkAll pk2_28_28_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_12_0 lg mn ≤ 91194272302154941 := by decide +kernel
theorem cert : Cert pk2_28_28_12_0 vx1 91194272302154941 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_12_0 91194272302154941 ≤ 94340845408693112 := by decide +kernel
end pk2_28_28_12_0_v

namespace pk2_28_28_24_0_v
private def lg : Ledger := ⟨vx1,vx23,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,93465248876,5598054239,0],
vx0,
vx0,
![0,0,0,1641829722],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2724641329790,748157840453,61383455886,1041170093],
![16907999857001,0,47411974685,0],
vx0,
![15021219562310,377368402134,1907049214,0],
![24615451164691,219495266894,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx20
  | some i => match i.val with
    | 1 => ![635935335965,51513242147,12004901703,249721136]
    | 3 => ![585363810839,51513487354,11046669345,249721297]
    | 4 => ![585363810839,51513487354,11046669345,249721297]
    | 5 => ![1909629010959,110083855006,21087697273,462457575]
    | 7 => vx20
    | 9 => vx20
    | 10 => vx20
    | 12 => ![1608657345969,110083855006,22247152868,462457575]
    | 13 => vx20
    | 15 => ![2408055373210,110083855006,21087697273,462457575]
    | 16 => ![2900473822989,153485015390,49646663129,404964895]
    | 17 => ![1800332005209,110083855006,21087697273,462457575]
    | 18 => vx20
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt0,rt2,rt0,rt1,rt0,rt426,rt0,rt7,(127434290,2098771),rt0,rt6,rt1,(223010027,1147096),rt1,rt0,(168767616,1548718),rt0,(65729235,4197677),rt228,rt229,(151497728,1745934),rt166,rt167] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt248,rt248,rt248,rt186,rt186,rt186,rt248,rt186,rt186,rt186,rt248,rt186,rt2,(106591622,2538797),(106591622,2538797),rt166,rt167],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt39,rt2,(283397501,875900),rt1,rt7,rt252,rt1,rt7,rt511,rt0,rt1,rt6,rt634,rt2,rt0,rt537,rt2,rt512,rt116,rt117,(150412527,1758326),rt70,rt71] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt22,rt22,rt22,rt17,rt22,rt22,rt22,rt17,rt22,rt324,rt635,rt635,rt70,rt71],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt0,rt2,rt0,rt0,rt0,rt389,rt602,rt252,rt0,rt7,rt511,rt2,rt2,rt0,rt1,rt2,rt2,rt537,rt1,rt512,rt116,rt117,(150412527,1758326),rt70,rt71] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt22,rt22,rt22,rt17,rt22,rt22,rt22,rt17,rt22,rt0,rt635,rt635,rt70,rt71],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt0,rt0,rt0,rt1,rt2,rt1,rt0,rt56,rt6,rt0,rt176,rt2,rt1,rt15,rt2,rt0,rt457,rt1,rt1,rt154,(47775981,5826974),(86863991,3141885),rt377,rt564,rt565] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt298,rt298,rt298,rt20,rt20,rt20,rt298,rt20,rt20,rt20,rt298,rt20,rt0,rt77,rt77,rt564,rt565],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt0,rt0,rt0,rt0,rt1,rt84,rt0,rt56,rt2,rt0,rt176,rt2,rt0,rt0,rt1,rt1,rt457,rt2,rt1,rt154,rt187,rt188,rt377,rt77,rt134] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt20,rt8,rt20,rt20,rt20,rt8,rt20,rt0,rt77,rt77,rt77,rt134],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt0,rt0,rt0,rt0,rt1,rt84,rt0,rt56,rt1,rt1,rt176,rt2,rt0,rt6,rt1,rt2,rt0,rt0,rt2,rt154,rt187,rt188,rt377,rt77,rt134] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt20,rt8,rt20,rt20,rt20,rt8,rt20,rt538,rt77,rt77,rt77,rt134],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt2,rt6,rt1,rt6,rt2,rt0,rt1,rt56,rt0,(303247124,806154),rt176,rt1,rt0,rt0,rt1,rt2,rt2,rt2,rt0,rt154,rt187,rt188,rt377,rt77,rt134] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt20,rt8,rt20,rt20,rt20,rt8,rt20,rt2,rt77,rt77,rt77,rt134],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt0,rt1,rt2,rt0,rt1,rt566,rt1,rt427,rt7,rt7,(142067350,1871377),rt2,rt1,rt6,(248617882,1002487),rt0,(201776824,1270026),rt0,rt2,(73276813,3754053),rt187,rt188,(154745836,1708842),rt77,rt134] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt189,rt189,rt189,rt8,rt189,rt189,rt189,rt8,rt189,rt2,(108876945,2484308),(108876945,2484308),rt77,rt134],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt6,rt0,rt2,rt1,rt2,rt1,rt1,rt56,rt6,rt29,rt176,rt6,rt1,rt6,rt192,rt0,rt2,rt0,rt2,rt154,rt187,rt188,rt377,rt77,rt134] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt20,rt8,rt20,rt20,rt20,rt8,rt20,rt2,rt77,rt77,rt77,rt134],
quote90 12055 110083071808 3896037913 170456489 1529432 0 0 [rt0,rt2,rt2,rt0,rt0,rt84,rt0,rt56,rt0,rt7,rt176,rt2,rt2,rt1,rt458,rt0,rt457,rt2,rt2,rt154,(52914398,5248548),(88873775,3071638),rt377,rt567,rt568] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt249,rt249,rt249,rt20,rt20,rt20,rt249,rt20,rt20,rt20,rt249,rt20,rt1,rt77,rt77,rt567,rt568],
quote90 0 153484231393 0 250671290 990891 0 0 [rt0,rt0,rt15,rt2,rt0,rt7,rt0,(293414498,840703),rt1,rt2,rt6,rt0,rt1,rt1,rt1,rt0,rt0,rt7,rt0,(145380788,1821480),(57990876,4777235),(90859333,3002868),(185775859,1402551),(111798798,2414642),(126618707,2114431)] [rt148,rt148,rt148,rt148,rt148,rt148,rt148,rt148,rt0,rt2,rt148,rt190,rt190,rt190,rt2,rt190,rt190,rt190,rt148,rt190,(246867158,1012373),(130709224,2042417),(130709224,2042417),(111798798,2414642),(126618707,2114431)],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt0,rt1,rt2,rt0,rt2,rt84,rt0,rt56,rt6,rt1,rt176,rt2,rt2,rt6,rt458,rt1,rt2,(208709936,1227850),rt0,rt154,(46649208,5973322),(86423278,3159859),rt377,rt569,rt570] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt250,rt250,rt250,rt20,rt20,rt20,rt250,rt20,rt20,rt20,rt250,rt20,(198585676,1296456),rt77,rt77,rt569,rt570],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt0,rt0,rt6,rt0,rt7,rt84,rt7,rt56,rt0,rt1,rt176,rt2,rt2,rt2,rt458,rt2,rt2,rt459,rt1,rt154,rt187,rt188,rt377,rt77,rt134] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt20,rt8,rt20,rt20,rt20,rt8,rt20,rt2,rt77,rt77,rt77,rt134],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt2,rt15,rt6,rt2,rt1,rt84,rt0,rt56,rt2,rt0,rt176,rt0,rt15,rt0,rt1,rt2,rt0,rt0,rt0,rt154,rt187,rt188,rt377,rt77,rt134] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt20,rt8,rt20,rt20,rt20,rt8,rt20,rt6,rt77,rt77,rt77,rt134]]
private theorem success : checkAll pk2_28_28_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_24_0 lg mn ≤ 100338940216775492 := by decide +kernel
theorem cert : Cert pk2_28_28_24_0 vx1 100338940216775492 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_24_0 100338940216775492 ≤ 103485513323313663 := by decide +kernel
end pk2_28_28_24_0_v

namespace pk2_28_28_28_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx68,
![0,119440618206,0,0],
vx0,
vx48,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3168467879911,461199682675,60562048642,0],
![16907999857001,270653930373,53685034274,367479284],
vx0,
![15021219562310,583091733605,2162851238,0],
vx40] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx35
  | some i => match i.val with
    | 1 => ![635935335964,51513246026,12004901714,249721207]
    | 3 => ![585363813149,51513487353,11046669243,249721356]
    | 4 => ![585363813149,51513487353,11046669243,249721356]
    | 5 => ![1323144806247,96917869424,19167021099,511241399]
    | 7 => vx35
    | 9 => vx35
    | 10 => ![1084449304248,96917869424,19167021151,511241399]
    | 12 => ![1084449304248,96917869424,19167021151,511241399]
    | 13 => vx35
    | 15 => ![1836142588247,96917872789,19222675375,511240894]
    | 16 => ![2223130164500,152700245494,41068157449,409807279]
    | 17 => ![1351720515247,96917869424,19167021099,511241399]
    | 18 => vx35
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt2,rt0,rt0,rt0,rt310,rt0,rt304,rt0,rt2,rt519,rt1,rt520,rt2,rt2,rt2,rt633,rt521,rt6,rt522,rt228,rt229,(151208031,1749242),rt166,rt167] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt162,rt162,rt162,rt109,rt109,rt109,rt162,rt109,rt109,rt109,rt162,rt109,rt438,(106387796,2543657),(106387796,2543657),rt166,rt167],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt7,rt0,(252688579,983803),rt155,rt1,rt156,rt0,rt1,rt341,rt0,rt342,rt6,rt410,rt1,rt343,rt344,rt2,rt345,rt116,rt117,(150122830,1761635),rt70,rt71] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt68,rt68,rt68,rt49,rt49,rt49,rt68,rt49,rt49,rt49,rt68,rt49,rt324,rt636,rt636,rt70,rt71],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt0,rt0,rt2,rt155,rt200,rt156,rt2,rt2,rt341,rt2,rt342,rt1,rt410,rt1,rt343,rt344,(179632213,1453435),rt345,rt116,rt117,(150122830,1761635),rt70,rt71] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt68,rt68,rt68,rt49,rt49,rt49,rt68,rt49,rt49,rt49,rt68,rt49,rt324,rt636,rt636,rt70,rt71],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt2,rt2,rt6,rt1,rt0,rt1,rt0,rt28,rt0,rt6,rt85,rt2,rt346,rt1,rt0,rt0,rt121,(157111190,1681830),rt1,rt82,rt523,rt524,rt378,rt385,rt386] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt69,rt69,rt69,rt12,rt12,rt12,rt69,rt12,rt12,rt12,rt69,rt12,rt2,rt44,rt44,rt385,rt386],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt1,rt6,rt0,rt2,rt2,rt42,rt2,rt28,rt1,rt0,rt85,rt6,rt173,rt0,rt0,rt2,rt121,rt125,rt0,rt82,rt110,rt111,rt378,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt0,rt44,rt44,rt44,rt61],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt0,rt2,rt2,rt0,rt0,rt42,rt7,rt28,rt0,rt0,rt85,rt2,rt173,rt0,rt0,rt0,rt2,rt125,rt6,rt82,rt110,rt111,rt378,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt0,rt44,rt44,rt44,rt61],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt0,rt0,rt1,rt1,rt1,rt0,rt0,rt28,rt6,rt0,rt85,rt2,rt173,rt1,rt318,rt1,rt2,rt125,rt2,rt82,rt110,rt111,rt378,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt451,rt44,rt44,rt44,rt61],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt0,rt0,rt0,rt1,rt1,rt42,rt7,rt28,rt2,rt6,rt85,rt2,rt173,rt0,rt318,rt1,rt121,rt125,rt2,rt82,rt110,rt111,rt378,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt451,rt44,rt44,rt44,rt61],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt7,rt0,rt2,rt1,rt0,rt0,rt1,rt28,rt6,rt6,rt85,rt27,rt173,rt15,rt6,rt2,rt6,rt125,rt2,rt82,rt110,rt111,rt378,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt0,rt44,rt44,rt44,rt61],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt1,rt1,rt0,rt0,rt0,rt536,rt0,rt372,rt1,rt1,rt525,rt6,rt526,rt0,rt2,rt1,rt2,rt6,rt2,rt527,rt528,rt529,(153291477,1725450),rt621,rt622] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt163,rt163,rt163,rt112,rt112,rt112,rt163,rt112,rt112,rt112,rt163,rt112,rt6,(107853678,2508706),(107853678,2508706),rt621,rt622],
quote90 0 152699463548 0 250671290 990891 0 0 [rt0,rt1,rt2,rt0,rt2,rt1,rt6,rt7,rt1,rt0,rt0,rt2,rt7,rt0,rt2,rt0,rt2,rt1,rt0,rt530,rt531,rt532,(178031547,1466693),(111199171,2428939),(126208482,2122307)] [rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt1,rt0,rt0,rt1,rt114,rt114,rt114,rt0,rt114,rt114,rt114,rt0,rt114,rt2,(125260437,2140509),(125260437,2140509),(111199171,2428939),(126208482,2122307)],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt1,rt0,rt0,rt0,rt1,rt177,rt1,rt28,rt2,rt2,rt85,rt2,rt346,rt1,rt0,rt7,rt2,rt2,(208452428,1229304),rt82,rt533,rt534,rt378,rt387,rt388] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt69,rt69,rt69,rt12,rt12,rt12,rt69,rt12,rt12,rt12,rt69,rt12,rt0,rt44,rt44,rt387,rt388],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt1,rt0,rt1,rt7,rt42,rt7,rt28,rt0,rt1,rt85,rt1,rt173,rt1,rt6,rt1,rt121,rt125,rt1,rt82,rt110,rt111,rt378,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt2,rt44,rt44,rt44,rt61],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt6,rt15,rt15,rt27,rt0,rt42,rt1,rt28,rt1,rt0,rt27,rt0,rt6,rt1,rt2,rt0,rt2,rt125,rt1,rt82,rt110,rt111,rt378,rt44,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt2,rt44,rt44,rt44,rt61]]
private theorem success : checkAll pk2_28_28_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_28_0 lg mn ≤ 90468151270794004 := by decide +kernel
theorem cert : Cert pk2_28_28_28_0 vx1 90468151270794004 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_28_0 90468151270794004 ≤ 93614724377332175 := by decide +kernel
end pk2_28_28_28_0_v

namespace pk2_28_8_0_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,115410215329,6478757368,0],
vx0,
vx0,
![0,0,0,1475541057],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2390507821400,427950499184,44818311992,0],
![17256144161001,272151105213,77609234173,890432237],
vx0,
![18825814790186,358313050300,221219,0],
![24374938810815,264661888331,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx21
  | some i => match i.val with
    | 1 => ![635935335965,51513242366,12004901820,249721137]
    | 3 => ![585363822991,51513496086,11046669361,249721459]
    | 4 => ![585363822991,51513496086,11046669361,249721459]
    | 5 => ![2458921017599,120120187074,22681078244,428171946]
    | 7 => vx21
    | 9 => vx21
    | 10 => vx21
    | 12 => ![2129574835598,120666177566,24583520194,426121276]
    | 13 => vx21
    | 15 => ![2934299073599,120120187074,22681078244,428171946]
    | 16 => ![3949668857599,171303804778,49919122599,341605854]
    | 17 => ![2215789572600,120120187074,22681078244,428171946]
    | 18 => vx21
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt0,rt2,rt6,rt1,rt2,rt280,rt1,rt0,rt6,rt7,rt1,rt7,rt2,rt0,rt6,rt0,rt1,(72404601,3801665),rt400,rt401,rt482,rt172,rt179] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt164,rt164,rt164,rt294,rt294,rt294,rt164,rt294,rt294,rt294,rt164,rt294,rt435,rt172,rt172,rt172,rt179],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt39,rt7,rt1,rt2,rt1,rt178,rt7,rt141,rt7,rt0,rt623,rt1,rt0,rt1,rt1,rt2,rt0,rt2,rt2,rt624,rt235,rt236,rt314,rt50,rt83] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt145,rt145,rt145,rt10,rt145,rt145,rt145,rt10,rt145,rt245,rt50,rt50,rt50,rt83],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt0,rt0,rt2,rt0,(282771451,878100),rt141,rt7,rt1,rt623,rt39,rt0,rt7,rt1,rt0,rt0,rt1,rt2,rt624,rt235,rt236,rt314,rt50,rt83] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt145,rt145,rt145,rt10,rt145,rt145,rt145,rt10,rt145,rt245,rt50,rt50,rt50,rt83],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt2,rt0,rt6,rt0,rt2,rt1,rt1,rt24,rt0,rt2,rt2,rt2,rt1,rt6,rt6,rt2,rt626,rt0,rt7,rt216,(49994109,5562478),(89135374,3062577),rt460,rt95,rt403] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt165,rt165,rt165,rt26,rt26,rt26,rt165,rt26,rt26,rt26,rt165,rt26,(159552171,1653955),rt95,rt95,rt95,rt403],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt0,rt0,rt2,rt1,rt0,rt1,rt2,rt24,rt0,rt1,rt2,rt6,rt0,rt0,rt1,rt0,rt626,rt1,rt0,rt216,rt320,rt321,rt460,rt95,rt76] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt26,rt3,rt26,rt26,rt26,rt3,rt26,rt455,rt95,rt95,rt95,rt76],
quote90 12055 120119401129 3756965054 202924386 1260521 0 0 [rt2,rt0,rt0,rt0,rt6,rt7,rt0,rt24,rt2,rt7,rt319,rt1,rt0,rt7,rt2,rt0,rt6,rt0,rt0,rt216,rt320,rt321,rt460,rt95,rt76] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt26,rt3,rt26,rt26,rt26,rt3,rt26,rt455,rt95,rt95,rt95,rt76],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt2,rt0,rt0,rt6,rt0,rt7,rt2,rt24,rt0,rt0,rt319,rt1,rt2,rt7,rt0,rt0,rt0,rt0,rt6,rt216,rt320,rt321,rt460,rt95,rt76] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt26,rt3,rt26,rt26,rt26,rt3,rt26,rt2,rt95,rt95,rt95,rt76],
quote90 12055 120665381843 3518463820 225536808 1132827 0 0 [rt2,rt6,rt0,rt6,rt0,(282569124,878811),rt6,(168380220,1553142),rt7,rt0,(158480974,1666188),rt7,rt1,rt7,rt2,rt2,rt6,rt6,rt6,(81742788,3350750),(46598787,5979871),(87807364,3108573),(173827587,1501511),(120871784,2224772),(132336008,2017920)] [rt308,rt308,rt308,rt308,rt308,rt308,rt308,rt308,rt308,rt308,rt308,rt461,rt461,rt461,rt308,rt461,rt461,rt461,rt308,rt461,rt6,(122302556,2197301),(122302556,2197301),(120871784,2224772),(132336008,2017920)],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt6,rt0,rt1,rt1,rt0,rt0,rt1,rt24,rt6,rt6,rt319,rt6,rt1,rt15,rt27,rt0,rt2,rt0,rt0,rt216,rt320,rt321,rt460,rt95,rt76] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt26,rt3,rt26,rt26,rt26,rt3,rt26,rt2,rt95,rt95,rt95,rt76],
quote90 12055 120119401129 3413699054 202924386 1260521 0 0 [rt1,rt2,rt2,rt2,rt0,rt1,rt2,rt24,rt0,rt39,rt319,rt39,rt1,rt2,rt7,rt0,rt0,rt0,rt0,rt216,(54894914,5054690),(91052221,2996187),rt0,rt95,rt404] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt356,rt356,rt356,rt26,rt26,rt26,rt356,rt26,rt26,rt26,rt356,rt26,rt0,rt95,rt95,rt95,rt404],
quote90 0 171303023664 0 250671290 990891 0 0 [rt6,rt1,rt6,rt0,rt0,rt1,rt0,rt1,rt6,rt2,rt0,rt1,rt1,rt0,rt2,rt2,rt1,rt6,rt2,rt2,(65362644,4222106),(95146454,2856914),(202520229,1263868),(126290182,2120738),(136042920,1962098)] [rt218,rt218,rt218,rt218,rt218,rt218,rt1,rt218,rt0,rt2,rt1,rt295,rt295,rt295,rt0,rt295,rt295,rt295,rt6,rt295,rt0,(142490287,1865008),(142490287,1865008),(126290182,2120738),(136042920,1962098)],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt0,rt0,rt2,rt0,rt1,rt119,rt2,rt24,rt7,rt0,rt319,rt1,rt0,rt7,rt2,rt6,rt1,rt0,rt6,rt216,(47487601,5864429),(88155005,3096533),rt460,rt95,rt407] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt174,rt174,rt174,rt26,rt26,rt26,rt174,rt26,rt26,rt26,rt174,rt26,(151552851,1745304),rt95,rt95,rt95,rt407],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt0,rt2,rt2,rt7,rt1,rt1,rt24,rt7,rt2,rt319,rt1,rt0,rt1,rt2,rt1,rt1,rt2,rt6,rt216,rt320,rt321,rt460,rt95,rt76] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt26,rt3,rt26,rt26,rt26,rt3,rt26,rt455,rt95,rt95,rt95,rt76],
quote90 12055 120119401129 4366222676 202924386 1260521 0 0 [rt29,rt6,rt27,rt6,rt0,rt7,rt0,rt24,rt1,rt0,rt2,rt2,rt15,rt0,rt1,rt0,rt0,rt0,rt0,rt216,rt320,rt321,rt0,rt95,rt76] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt26,rt27,rt26,rt26,rt26,rt15,rt26,rt455,rt95,rt95,rt95,rt76]]
private theorem success : checkAll pk2_28_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_8_0_0 lg mn ≤ 112013080677135104 := by decide +kernel
theorem cert : Cert pk2_28_8_0_0 vx1 112013080677135104 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_8_0_0 112013080677135104 ≤ 115159653783673275 := by decide +kernel
end pk2_28_8_0_0_v

namespace pk2_28_8_8_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,10613328139,5258220766,0],
![0,71133794988,0,0],
vx0,
vx67,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2270117629400,478926677293,57502825460,967754102],
![16907999857001,270653930373,57639075976,0],
vx0,
![16975947153635,361068772691,0,0],
![24288764188366,246090254874,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2100982558884,120120187074,22681078007,428171491]
  | some i => match i.val with
    | 1 => ![635935335965,51513242366,12004901819,249721137]
    | 3 => ![585363808968,51513487353,11046669295,249721169]
    | 4 => ![585363808968,51513487353,11046669295,249721169]
    | 5 => ![2458921017599,120120187074,22681078243,428171374]
    | 7 => vx36
    | 9 => vx36
    | 10 => vx36
    | 12 => ![2100982558884,120120187074,25034462852,562503619]
    | 13 => vx36
    | 15 => ![2934299073599,120120187074,22681078243,428171374]
    | 16 => ![3402212241834,246903626832,59542999400,327322101]
    | 17 => ![2215789572600,120120187074,22681078243,428171374]
    | 18 => vx36
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt2,rt0,rt2,rt347,rt0,rt280,rt0,rt1,(134149099,1990617),rt7,rt0,rt1,rt0,rt2,rt6,rt2,rt0,(69192663,3982102),rt228,rt229,rt312,rt169,rt170] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt164,rt164,rt164,rt182,rt182,rt182,rt164,rt182,rt182,rt182,rt164,rt182,rt2,rt276,rt276,rt169,rt170],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt1,rt0,rt7,rt178,rt7,rt141,rt39,rt1,rt503,rt7,rt1,rt39,rt2,rt0,rt2,rt1,rt0,rt504,rt116,rt117,rt171,rt72,rt73] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt96,rt96,rt96,rt10,rt96,rt96,rt96,rt10,rt96,rt0,rt139,rt139,rt72,rt73],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt0,rt0,rt1,rt0,rt178,rt1,rt141,rt1,rt1,rt503,rt7,rt2,rt7,rt2,rt2,(183586900,1420681),rt0,rt2,rt504,rt116,rt117,rt171,rt72,rt73] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt96,rt96,rt96,rt10,rt96,rt96,rt96,rt10,rt96,rt2,rt139,rt139,rt72,rt73],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt1,rt1,rt0,rt0,rt0,rt1,rt1,rt24,rt2,rt6,rt175,rt2,rt0,rt0,rt6,rt1,rt296,rt1,rt7,rt153,(48752973,5709818),(87246122,3128012),rt220,rt322,rt630] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt165,rt165,rt165,rt19,rt19,rt19,rt165,rt19,rt19,rt19,rt165,rt19,rt0,rt223,rt223,rt322,rt630],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt0,rt0,rt1,rt6,rt1,rt7,rt6,rt24,rt1,rt0,rt175,rt2,rt1,rt1,rt2,rt0,rt296,rt1,rt0,rt153,rt183,rt184,rt220,rt146,rt147] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt19,rt19,rt19,rt3,rt19,rt19,rt19,rt3,rt19,rt0,rt223,rt223,rt146,rt147],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt0,rt1,rt0,rt1,rt0,rt7,rt1,rt24,rt7,rt7,rt175,rt7,rt6,rt7,rt1,rt2,rt0,rt2,rt2,rt153,rt183,rt184,rt220,rt146,rt147] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt19,rt19,rt19,rt3,rt19,rt19,rt19,rt3,rt19,rt423,rt223,rt223,rt146,rt147],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt2,rt2,rt1,rt1,rt0,rt1,rt1,rt24,rt39,rt7,rt175,rt7,rt0,rt7,(249457988,997743),rt0,rt296,rt0,rt2,rt153,rt183,rt184,rt220,rt146,rt147] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt19,rt19,rt19,rt3,rt19,rt19,rt19,rt3,rt19,rt0,rt223,rt223,rt146,rt147],
quote90 12055 120119401129 3544132756 229673898 1109465 0 0 [rt27,rt6,rt2,rt27,rt15,rt1,rt0,(171468869,1521047),rt15,rt6,rt29,rt0,rt29,rt0,rt15,rt0,rt15,rt2,rt15,(79717541,3437914),rt183,rt184,(164705007,1595112),rt146,rt147] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt29,rt3,rt27,rt185,rt185,rt185,rt3,rt185,rt185,rt185,rt3,rt185,rt0,(115884039,2320537),(115884039,2320537),rt146,rt147],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt0,rt0,rt6,rt1,rt119,rt629,rt24,rt39,rt0,rt175,rt7,rt2,rt7,rt2,rt0,rt296,rt0,rt0,rt153,rt183,rt184,rt220,rt146,rt147] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt19,rt19,rt19,rt3,rt19,rt19,rt19,rt3,rt19,rt0,rt223,rt223,rt146,rt147],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt0,rt2,rt0,rt2,rt1,rt7,rt1,rt24,rt6,rt7,rt175,rt7,rt0,rt2,(249457988,997743),rt0,rt2,rt0,rt1,rt153,(53653778,5176175),(89162969,3061622),rt220,rt322,rt631] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt247,rt247,rt247,rt19,rt19,rt19,rt247,rt19,rt19,rt19,rt247,rt19,rt6,rt223,rt223,rt322,rt631],
quote90 0 246902846013 0 250671290 990891 0 0 [rt0,rt2,rt15,rt0,rt2,rt0,rt2,rt1,rt0,rt6,rt1,rt0,rt2,rt1,rt0,rt0,rt1,rt2,rt6,rt0,(58477626,4735230),(91049715,2996274),(203786022,1255655),(117758556,2284546),(130030632,2052636)] [rt379,rt379,rt379,rt379,rt379,rt379,rt379,rt379,rt0,rt379,rt0,rt513,rt513,rt513,rt2,rt2,rt513,rt513,rt0,rt513,rt1,(143380881,1851597),(143380881,1851597),(117758556,2284546),(130030632,2052636)],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt6,rt7,rt0,rt0,rt0,rt7,rt7,rt24,rt1,rt6,rt175,rt7,rt1,rt1,rt0,rt2,rt0,rt1,rt6,rt153,(46246465,6025631),(86265753,3166283),rt220,rt322,rt632] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt174,rt174,rt174,rt19,rt19,rt19,rt174,rt19,rt19,rt19,rt174,rt19,(196871200,1310656),rt223,rt223,rt322,rt632],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt6,rt0,rt0,rt0,rt1,rt7,rt1,rt24,rt39,rt1,rt175,rt7,rt2,rt39,rt1,rt0,rt0,rt2,rt0,rt153,rt183,rt184,rt220,rt146,rt147] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt19,rt19,rt19,rt3,rt19,rt19,rt19,rt3,rt19,rt2,rt223,rt223,rt146,rt147],
quote90 12055 120119401129 4366222676 202924386 1260521 0 0 [rt27,rt27,rt15,rt15,rt0,rt1,rt0,rt24,rt0,rt2,rt371,rt2,rt15,rt2,rt2,rt0,rt296,rt0,rt2,rt153,rt183,rt184,rt220,rt146,rt147] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt19,rt19,rt19,rt3,rt19,rt19,rt19,rt3,rt19,rt2,rt223,rt223,rt146,rt147]]
private theorem success : checkAll pk2_28_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_8_8_0 lg mn ≤ 109733658316829100 := by decide +kernel
theorem cert : Cert pk2_28_8_8_0 vx1 109733658316829100 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_8_8_0 109733658316829100 ≤ 112880231423367271 := by decide +kernel
end pk2_28_8_8_0_v

namespace pk2_29_0_0_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx32,
vx0,
![0,145878305565,0,0],
vx14,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,370566608360,32188142220,0],
![17780971077000,272439444732,91073031086,710529995],
vx57,
vx58,
vx59] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx8
  | some i => match i.val with
    | 1 => vx60
    | 3 => vx47
    | 4 => vx47
    | 5 => ![2458921017599,120120196095,22681077969,428172121]
    | 7 => vx8
    | 9 => vx15
    | 10 => vx61
    | 12 => ![2136943523259,120120187074,24467302692,443495634]
    | 13 => vx15
    | 15 => ![2934299073599,120120196095,22681078243,428172121]
    | 16 => ![4127812991036,259583415836,46787480511,352393383]
    | 17 => vx62
    | 18 => vx8
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt1,rt1,rt2,rt0,rt1,rt2,rt280,rt39,rt7,rt364,rt7,rt0,rt7,rt0,rt0,rt0,rt1,rt0,rt365,rt305,rt362,(167880238,1558852),rt392,rt179] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt80,rt80,rt80,rt57,rt57,rt57,rt80,rt57,rt57,rt57,rt80,rt57,rt306,rt487,rt487,rt392,rt179],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt7,rt7,rt0,rt7,rt178,rt7,rt141,rt7,rt0,rt209,rt1,rt2,rt7,rt0,rt0,rt445,rt0,rt0,rt210,rt157,rt207,rt488,rt50,rt83] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt35,rt35,rt35,rt22,rt22,rt22,rt35,rt22,rt22,rt22,rt35,rt22,rt158,rt317,rt317,rt50,rt83],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt2,rt1,rt6,rt0,rt178,rt7,rt141,rt0,rt0,rt209,rt7,rt6,rt1,rt0,rt0,rt2,rt0,rt6,rt210,rt157,rt207,rt488,rt50,rt83] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt35,rt35,rt35,rt22,rt22,rt22,rt35,rt22,rt22,rt22,rt35,rt22,rt158,rt317,rt317,rt50,rt83],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt0,rt0,rt0,rt2,rt1,rt1,rt0,rt24,rt0,rt1,rt45,rt0,rt2,rt0,rt6,rt2,rt120,rt0,rt7,rt41,rt366,rt446,rt152,rt489,rt403] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt40,rt40,rt40,rt9,rt9,rt9,rt6,rt9,rt9,rt9,rt40,rt9,rt367,rt36,rt36,rt489,rt403],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt7,rt0,rt2,rt2,rt0,rt1,rt2,rt24,rt0,rt1,rt45,rt1,rt2,rt1,rt0,rt7,rt120,rt0,rt6,rt41,rt64,rt93,rt152,rt36,rt76] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt6,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt36,rt36,rt36,rt76],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt1,rt6,rt1,rt2,rt0,rt119,rt1,rt24,rt7,rt0,rt45,rt7,rt0,rt1,rt2,rt0,rt0,rt2,rt0,rt41,rt64,rt93,rt152,rt36,rt76] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt36,rt36,rt36,rt76],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt0,rt0,rt1,rt0,rt2,rt1,rt6,rt24,rt7,rt7,rt45,rt39,rt0,rt7,rt326,rt1,rt6,rt0,rt0,rt41,rt64,rt93,rt152,rt36,rt76] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt36,rt36,rt36,rt76],
quote90 12055 120119401129 3544132756 224470595 1138848 0 0 [rt27,rt6,rt2,rt27,rt15,rt2,rt2,rt490,rt2,rt15,rt6,rt0,rt6,rt1,rt15,rt2,rt15,rt15,rt2,rt491,rt492,rt493,(171767321,1518575),rt599,rt600] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt15,rt94,rt94,rt94,rt494,rt94,rt94,rt94,rt15,rt94,rt495,rt601,rt601,rt599,rt600],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt1,rt0,rt0,rt0,rt119,rt1,rt24,rt1,rt6,rt45,rt7,rt6,rt1,rt1,rt0,rt0,rt1,rt2,rt41,rt64,rt93,rt152,rt36,rt76] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt36,rt36,rt36,rt76],
quote90 12055 120119401129 3413699054 202924386 1260521 0 0 [rt1,rt2,rt1,rt2,rt1,rt7,rt0,rt24,rt1,rt1,rt45,rt1,rt0,rt2,rt326,rt0,rt2,rt0,rt1,rt41,rt368,rt447,rt152,rt95,rt404] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt40,rt40,rt40,rt9,rt9,rt9,rt40,rt9,rt9,rt9,rt40,rt9,rt6,rt36,rt36,rt95,rt404],
quote90 0 259582635017 0 250671290 990891 0 0 [rt2,rt2,rt15,rt1,rt2,rt39,rt1,rt1,rt2,rt1,rt2,rt2,rt15,rt2,rt2,rt0,rt0,rt1,rt2,rt405,rt406,rt448,(197044985,1309216),rt496,rt497] [rt67,rt67,rt67,rt67,rt67,rt1,rt67,rt67,rt1,rt1,rt0,rt62,rt62,rt62,rt6,rt62,rt62,rt62,rt0,rt62,rt449,rt498,rt498,rt496,rt497],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt1,rt0,rt2,rt6,rt2,rt119,rt0,rt24,rt7,rt6,rt45,rt7,rt0,rt1,rt0,rt15,rt0,rt1,rt0,rt41,rt369,rt450,rt152,rt499,rt407] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt81,rt9,rt9,rt9,rt81,rt9,rt9,rt9,rt81,rt9,rt370,rt36,rt36,rt499,rt407],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt2,rt0,rt0,rt0,rt7,rt7,rt24,rt1,rt0,rt45,rt7,rt0,rt7,rt1,rt2,rt120,rt1,rt1,rt41,rt64,rt93,rt152,rt36,rt76] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt36,rt36,rt36,rt76],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt15,rt15,rt6,rt2,rt1,rt7,rt0,rt24,rt1,rt2,rt371,rt6,rt15,rt0,rt2,rt6,rt0,rt0,rt0,rt41,rt64,rt93,rt152,rt36,rt76] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt36,rt36,rt36,rt76]]
private theorem success : checkAll pk2_29_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_0_0_0 lg mn ≤ 109536972813358123 := by decide +kernel
theorem cert : Cert pk2_29_0_0_0 vx1 109536972813358123 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_0_0_0 109536972813358123 ≤ 112532170226722750 := by decide +kernel
end pk2_29_0_0_0_v

namespace pk2_29_12_0_0_v
private def lg : Ledger := ⟨vx1,vx23,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![118562779198,6669290916,3337462288,0],
vx0,
![0,133152771329,0,0],
![0,0,0,1874024548],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2726468742593,413834010806,49552988178,0],
![17256144161001,272151105213,77671789013,456462357],
![18880359583690,0,0,0],
![0,612679580093,221218,0],
![24320394017311,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx22
  | some i => match i.val with
    | 1 => ![635935335964,51513242147,12004901819,249721136]
    | 3 => ![585363814151,51513468655,11046669234,249721245]
    | 4 => ![585363814151,51513468655,11046669234,249721245]
    | 5 => ![1909628924209,110083864082,21087696924,462457300]
    | 7 => vx22
    | 9 => vx22
    | 10 => vx22
    | 12 => ![1608657269208,110083855006,22247152440,545284144]
    | 13 => vx22
    | 15 => ![2408055373209,110083864082,21087696924,462457300]
    | 16 => ![3210435244868,166041182420,44197775131,347555775]
    | 17 => ![1800332005208,110083864082,21087696924,462457300]
    | 18 => vx22
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt1,rt0,rt1,rt0,rt1,rt426,rt0,rt7,(115900658,2320217),rt0,rt2,rt6,(202826170,1261335),rt0,(164612536,1596168),(182512431,1429580),rt0,(59780309,4632241),rt400,rt401,rt482,rt172,rt179] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt340,rt340,rt340,rt281,rt281,rt281,rt340,rt281,rt281,rt281,rt340,rt281,rt435,rt172,rt172,rt172,rt179],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt7,rt7,rt0,rt7,rt389,rt7,rt252,rt0,(247253394,1010192),rt603,rt2,rt0,rt2,rt604,rt0,rt2,(176649771,1478137),rt0,rt605,rt235,rt236,rt314,rt50,rt83] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt196,rt196,rt196,rt142,rt142,rt142,rt196,rt142,rt142,rt142,rt196,rt142,rt245,rt50,rt50,rt50,rt83],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt39,rt0,rt0,rt6,rt0,rt1,rt602,rt252,rt0,rt1,rt603,rt2,rt2,rt1,rt604,rt2,rt2,rt2,rt1,rt605,rt235,rt236,rt314,rt50,rt83] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt196,rt196,rt196,rt142,rt142,rt142,rt196,rt142,rt142,rt142,rt196,rt142,rt245,rt50,rt50,rt50,rt83],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt0,rt0,rt2,rt1,rt0,rt1,rt6,rt56,rt2,rt0,rt282,rt6,rt1,rt2,rt1,rt0,rt408,rt0,rt500,rt211,(49017117,5678460),(88753243,3075813),rt212,rt43,rt464] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt124,rt124,rt124,rt25,rt25,rt25,rt124,rt25,rt25,rt25,rt124,rt25,(156434177,1689561),rt43,rt43,rt43,rt464],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt0,rt0,rt2,rt1,rt0,rt1,rt6,rt56,rt0,rt2,rt15,rt1,rt1,rt0,rt1,rt1,rt408,rt606,rt500,rt211,rt283,rt284,rt212,rt43,rt86] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt55,rt55,rt55,rt25,rt25,rt25,rt55,rt25,rt25,rt25,rt55,rt25,rt285,rt43,rt43,rt43,rt86],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt1,rt0,rt2,rt2,rt0,rt84,rt1,rt56,rt0,rt0,rt282,rt1,rt2,rt0,rt2,rt2,rt408,rt0,rt0,rt211,rt283,rt284,rt212,rt43,rt86] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt55,rt55,rt55,rt25,rt25,rt25,rt55,rt25,rt25,rt25,rt55,rt25,rt285,rt43,rt43,rt43,rt86],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt1,rt0,rt1,rt1,rt1,rt84,rt7,rt56,rt1,rt1,rt282,rt0,rt0,rt1,rt409,rt2,rt408,rt6,rt2,rt211,rt283,rt284,rt212,rt43,rt86] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt55,rt55,rt55,rt25,rt25,rt25,rt55,rt25,rt25,rt25,rt55,rt25,rt285,rt43,rt43,rt43,rt86],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt27,rt15,rt6,rt0,rt29,rt15,rt6,rt427,rt0,rt29,rt6,rt0,rt6,rt0,rt2,rt0,rt15,rt15,rt29,(67327887,4098171),rt283,rt284,rt6,rt43,rt86] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt29,rt55,rt27,rt286,rt286,rt286,rt15,rt286,rt286,rt286,rt55,rt286,rt285,rt607,rt607,rt43,rt86],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt6,rt1,rt0,rt1,rt1,rt84,rt7,rt56,rt0,rt1,rt282,rt2,rt0,rt1,rt409,rt0,rt0,rt0,rt500,rt211,rt283,rt284,rt212,rt43,rt86] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt55,rt55,rt55,rt25,rt25,rt25,rt55,rt25,rt25,rt25,rt55,rt25,rt285,rt43,rt43,rt43,rt86],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt2,rt1,rt0,rt1,rt2,rt1,rt0,rt56,rt0,rt7,rt282,rt0,rt0,rt2,rt409,rt1,rt0,rt1,rt2,rt211,(54155534,5127062),(90763027,3006203),rt212,rt43,rt465] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt124,rt124,rt124,rt25,rt25,rt25,rt124,rt25,rt25,rt25,rt124,rt25,rt0,rt43,rt43,rt43,rt465],
quote90 0 166040392635 0 250671290 990891 0 0 [rt0,rt2,rt29,rt2,rt6,rt7,rt6,(302724434,807990),rt0,rt2,rt1,rt0,rt0,rt1,rt2,rt6,rt0,rt1,rt6,(125092683,2143730),(62427490,4428741),(93998430,2894144),(197916139,1302001),rt608,rt609] [rt1,rt287,rt287,rt287,rt287,rt287,rt287,rt287,rt0,rt1,rt0,rt288,rt288,rt288,rt1,rt288,rt288,rt288,rt1,rt288,(199232302,1291100),rt610,rt610,rt608,rt609],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt0,rt0,rt6,rt0,rt0,rt84,rt1,rt56,rt0,rt7,rt282,rt0,rt2,rt0,rt409,rt6,rt2,rt0,rt6,rt211,(47890344,5812224),(88312530,3091077),rt212,rt43,rt466] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt124,rt124,rt124,rt25,rt25,rt25,rt124,rt25,rt25,rt25,rt124,rt25,(152838172,1730626),rt43,rt43,rt43,rt466],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt0,rt6,rt0,rt2,rt7,rt84,(297009767,828070),rt56,rt1,rt1,rt282,rt1,rt0,rt0,rt1,rt0,rt0,rt2,rt0,rt211,rt283,rt284,rt212,rt43,rt86] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt55,rt55,rt55,rt25,rt25,rt25,rt55,rt25,rt25,rt25,rt55,rt25,rt285,rt43,rt43,rt43,rt86],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt15,rt6,rt15,rt15,rt1,rt84,rt2,rt56,rt2,rt0,rt571,rt2,rt15,rt1,rt0,rt2,rt2,rt606,rt0,rt211,rt283,rt284,rt212,rt43,rt86] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt55,rt55,rt55,rt25,rt25,rt25,rt55,rt25,rt25,rt25,rt55,rt25,rt285,rt43,rt43,rt43,rt86]]
private theorem success : checkAll pk2_29_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_0_0 lg mn ≤ 99924898059271247 := by decide +kernel
theorem cert : Cert pk2_29_12_0_0 vx1 99924898059271247 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_0_0 99924898059271247 ≤ 102920095472635874 := by decide +kernel
end pk2_29_12_0_0_v

namespace pk2_29_12_4_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![349215585689,4784883917,1831294668,0],
vx0,
![0,169537941618,0,0],
![0,0,0,2280254948],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2971739045062,393105182939,52584941734,0],
![17256144161001,272151105213,78142082982,0],
vx0,
![18948826880866,358313050300,221219,0],
![24251926720135,240594594371,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx5
  | some i => match i.val with
    | 1 => ![635935335964,51513249063,12004901818,249721207]
    | 3 => vx50
    | 4 => vx50
    | 5 => ![1323144806247,96917869424,19167021090,511240987]
    | 7 => vx5
    | 9 => vx5
    | 10 => vx5
    | 12 => vx5
    | 13 => vx5
    | 15 => ![1836142588247,96917869424,19222675420,511240894]
    | 16 => ![2416754507247,147577679224,37664390478,415670227]
    | 17 => ![1351720515247,96917869424,19167021090,511240987]
    | 18 => vx5
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt1,rt2,rt2,rt310,rt0,rt304,rt0,rt2,(98032048,2773265),rt1,rt15,rt2,rt0,rt1,(139233931,1914045),rt6,(190240415,1365574),(50563868,5499422),rt400,rt401,rt482,rt172,rt179] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt357,rt357,rt357,rt299,rt299,rt299,rt357,rt299,rt299,rt299,rt357,rt299,rt435,rt172,rt172,rt172,rt179],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt39,rt1,rt7,rt2,(252688579,983803),rt155,rt200,rt156,rt1,rt0,rt637,rt0,rt0,rt2,(163000457,1614577),rt0,rt638,rt639,rt0,rt640,rt235,rt236,rt314,rt50,rt83] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt198,rt198,rt198,rt149,rt149,rt149,rt198,rt149,rt149,rt149,rt198,rt149,rt245,rt50,rt50,rt50,rt83],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt1,rt2,rt0,rt155,rt200,rt156,rt0,rt2,rt637,rt6,rt6,rt2,(163000457,1614577),rt0,rt638,rt639,rt6,rt640,rt235,rt236,rt314,rt50,rt83] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt198,rt198,rt198,rt149,rt149,rt149,rt198,rt149,rt149,rt149,rt198,rt149,rt245,rt50,rt50,rt50,rt83],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt1,rt6,rt2,rt0,rt1,rt177,rt0,rt28,rt1,rt1,rt224,rt0,rt539,rt2,rt2,rt2,rt328,(193874351,1335477),rt1,rt225,(47877310,5813813),(88307432,3091253),rt242,rt48,rt467] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt38,rt150,rt150,rt150,rt38,rt150,rt150,rt150,rt38,rt150,(152796577,1731101),rt48,rt48,rt48,rt467],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt2,rt0,rt1,rt0,rt1,rt42,rt7,rt28,rt0,rt2,rt224,rt6,rt539,rt0,rt540,rt0,rt328,rt6,rt0,rt225,rt300,rt301,rt242,rt48,rt87] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt38,rt34,rt34,rt34,rt38,rt34,rt34,rt34,rt38,rt34,rt309,rt48,rt48,rt48,rt87],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt1,rt2,rt1,rt2,rt0,rt42,rt1,rt28,rt0,rt2,rt224,rt0,rt0,rt0,rt6,rt2,rt6,rt2,rt0,rt225,rt300,rt301,rt242,rt48,rt87] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt38,rt34,rt34,rt34,rt38,rt34,rt34,rt34,rt38,rt34,rt309,rt48,rt48,rt48,rt87],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt1,rt0,rt0,rt1,rt0,rt0,rt2,rt28,rt1,rt0,rt224,rt1,rt6,rt1,rt0,rt1,rt328,rt424,rt2,rt225,rt300,rt301,rt242,rt48,rt87] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt38,rt34,rt34,rt34,rt38,rt34,rt34,rt34,rt38,rt34,rt309,rt48,rt48,rt48,rt87],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt15,rt27,rt6,rt15,rt6,rt42,rt2,rt28,rt6,rt15,rt224,rt1,rt2,rt0,rt15,rt7,rt15,rt6,rt2,rt225,rt300,rt301,rt6,rt48,rt87] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt38,rt34,rt34,rt34,rt38,rt34,rt34,rt34,rt38,rt34,rt309,rt48,rt48,rt48,rt87],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt0,rt2,rt0,rt2,rt42,rt1,rt28,rt6,rt0,rt224,rt0,rt0,rt0,rt0,rt0,rt6,rt424,rt1,rt225,rt300,rt301,rt242,rt48,rt87] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt38,rt34,rt34,rt34,rt38,rt34,rt34,rt34,rt38,rt34,rt309,rt48,rt48,rt48,rt87],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt1,rt15,rt1,rt0,rt2,rt1,rt7,rt372,rt0,rt0,(107418183,2519089),rt0,rt0,rt6,(187981839,1384281),rt6,rt6,rt0,rt2,(55405138,5005348),(53165949,5223925),(90375972,3019609),(171892334,1517540),rt425,rt641] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt358,rt358,rt358,rt302,rt302,rt302,rt358,rt302,rt302,rt302,rt358,rt302,(169674841,1538358),rt425,rt425,rt425,rt641],
quote90 0 147576894228 0 250671290 990891 0 0 [rt2,rt2,rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt0,rt6,rt0,rt2,rt6,rt2,rt2,rt7,rt0,rt0,(103935967,2602121),(59151637,4681943),(92717149,2938521),(192777628,1344560),rt642,rt643] [rt243,rt243,rt243,rt243,rt243,rt243,rt243,rt243,rt1,rt2,rt1,rt303,rt303,rt303,rt1,rt303,rt303,rt303,rt1,rt303,(188777683,1377689),rt644,rt644,rt642,rt643],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt2,rt0,rt1,rt2,rt1,rt177,rt2,rt28,rt2,rt6,rt224,rt0,rt539,rt0,rt0,rt2,rt328,rt0,rt2,rt225,(48171907,5778799),(88422657,3087263),rt242,rt48,rt468] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt38,rt150,rt150,rt150,rt38,rt150,rt150,rt150,rt38,rt150,(153736758,1720365),rt48,rt48,rt48,rt468],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt2,rt0,rt1,rt0,rt7,rt42,rt7,rt28,rt1,rt0,rt224,rt0,rt0,rt0,rt0,rt0,rt328,rt424,rt0,rt225,rt300,rt301,rt242,rt48,rt87] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt38,rt34,rt34,rt34,rt38,rt34,rt34,rt34,rt38,rt34,rt309,rt48,rt48,rt48,rt87],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt15,rt6,rt2,rt6,rt2,rt42,rt2,rt28,rt7,rt1,rt224,rt0,rt2,rt6,rt540,rt0,rt328,rt424,rt0,rt225,rt300,rt301,rt0,rt48,rt87] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt38,rt34,rt34,rt34,rt38,rt34,rt34,rt34,rt38,rt34,rt309,rt48,rt48,rt48,rt87]]
private theorem success : checkAll pk2_29_12_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_4_0 lg mn ≤ 90266940761323222 := by decide +kernel
theorem cert : Cert pk2_29_12_4_0 vx1 90266940761323222 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_4_0 90266940761323222 ≤ 93262138174687849 := by decide +kernel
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
private def lg : Ledger := ⟨vx1,vx23,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,12056752479,5598054239,0],
vx0,
![0,81408496397,0,0],
![0,0,0,1641829722],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2724641329790,477503910081,61383455886,0],
![16907999857001,270653930373,55074548023,858471166],
vx56,
![17072092740590,596863669028,0,0],
![24192618601411,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1608657269209,110083855006,21087696749,462457367]
  | some i => match i.val with
    | 1 => ![635935335965,51513242147,12004901818,249721136]
    | 3 => vx72
    | 4 => vx72
    | 5 => ![1909628924210,110083855006,21087696757,462457367]
    | 7 => vx51
    | 9 => vx51
    | 10 => vx51
    | 12 => ![1608657269209,110083855006,22247153029,462457112]
    | 13 => vx51
    | 15 => ![2408055373210,110083864693,21087696757,462457367]
    | 16 => ![2900473757478,153485015390,49646663174,363294542]
    | 17 => ![1800332005209,110083855006,21087696757,462457367]
    | 18 => ![1608657269209,110083855006,21087696749,462457367]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt2,rt1,rt2,rt1,rt1,rt426,rt1,rt7,(127434290,2098771),rt1,rt0,rt0,(223010027,1147096),rt6,rt2,(168767616,1548718),rt2,(65729235,4197677),rt228,rt229,rt312,rt169,rt170] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt248,rt248,rt248,rt186,rt186,rt186,rt248,rt186,rt186,rt186,rt248,rt186,rt438,rt276,rt276,rt169,rt170],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt7,rt1,rt2,rt7,rt1,rt7,rt252,rt0,(272941939,912638),rt511,rt0,rt0,rt0,rt1,rt0,rt6,rt537,(237810783,1063515),rt512,rt116,rt117,rt171,rt72,rt73] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt22,rt22,rt22,rt17,rt22,rt22,rt22,rt17,rt22,rt324,rt139,rt139,rt72,rt73],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt1,rt0,rt0,rt1,rt7,rt252,rt1,(272941939,912638),rt511,rt2,rt6,rt1,rt634,rt2,rt6,rt537,rt2,rt512,rt116,rt117,rt171,rt72,rt73] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt22,rt22,rt22,rt17,rt22,rt22,rt22,rt17,rt22,rt0,rt139,rt139,rt72,rt73],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt6,rt2,rt6,rt0,rt1,rt84,rt0,rt56,rt2,rt7,rt176,rt1,rt0,rt0,rt2,rt1,rt457,rt0,rt7,rt154,(47775981,5826974),(86863991,3141885),rt230,rt98,rt645] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt298,rt298,rt6,rt20,rt20,rt20,rt298,rt20,rt20,rt20,rt298,rt20,rt1,rt106,rt106,rt98,rt645],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt2,rt7,rt2,rt0,rt2,rt84,rt1,rt56,rt2,rt2,rt176,rt0,rt2,rt1,rt2,rt6,rt457,rt2,rt1,rt154,rt187,rt188,rt230,rt98,rt151] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt20,rt8,rt20,rt20,rt20,rt8,rt20,rt0,rt106,rt106,rt98,rt151],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt0,rt2,rt0,rt2,rt1,rt84,rt2,rt56,rt0,rt7,rt176,rt1,rt0,rt0,rt1,rt1,rt2,rt0,rt0,rt154,rt187,rt188,rt230,rt98,rt151] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt20,rt8,rt20,rt20,rt20,rt8,rt20,rt0,rt106,rt106,rt98,rt151],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt0,rt0,rt0,rt0,rt1,rt84,rt6,rt56,rt0,rt7,rt176,rt2,rt6,rt0,rt458,rt0,rt0,rt459,rt0,rt154,rt187,rt188,rt230,rt98,rt151] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt20,rt8,rt20,rt20,rt20,rt8,rt20,rt0,rt106,rt106,rt98,rt151],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt0,rt0,rt1,rt1,rt1,rt566,rt2,rt427,rt0,rt7,(142067350,1871377),rt7,rt0,rt0,(248617882,1002487),rt0,(201776824,1270026),rt459,rt2,(73276813,3754053),rt187,rt188,(163423722,1609744),rt98,rt151] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt189,rt189,rt189,rt8,rt189,rt189,rt189,rt8,rt189,rt0,rt646,rt646,rt98,rt151],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt1,rt0,rt0,rt0,rt2,rt1,rt0,rt56,rt6,rt27,rt176,rt6,rt0,rt2,rt6,rt0,rt15,rt459,rt0,rt154,rt187,rt188,rt230,rt98,rt151] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt20,rt8,rt20,rt20,rt20,rt8,rt20,rt0,rt106,rt106,rt98,rt151],
quote90 12055 110083071808 3896037913 170456489 1529432 0 0 [rt0,rt2,rt0,rt0,rt1,rt84,rt2,rt56,rt0,rt1,rt176,rt2,rt1,rt0,rt1,rt1,rt0,rt0,rt2,rt154,(52914398,5248548),(88873775,3071638),rt230,rt98,rt647] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt249,rt249,rt249,rt20,rt20,rt20,rt249,rt20,rt20,rt20,rt249,rt20,rt1,rt106,rt106,rt98,rt647],
quote90 0 153484231393 0 250671290 990891 0 0 [rt0,rt0,rt15,rt1,rt2,rt1,rt2,(293414498,840703),rt2,rt0,rt0,rt2,rt6,rt6,rt0,rt2,rt1,rt2,rt1,(145380788,1821480),(57990876,4777235),(90859333,3002868),(194453745,1330678),rt648,rt649] [rt148,rt148,rt148,rt148,rt148,rt148,rt148,rt148,rt0,rt2,rt0,rt190,rt190,rt190,rt148,rt190,rt190,rt190,rt0,rt190,(246867158,1012373),rt650,rt650,rt648,rt649],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt0,rt0,rt0,rt0,rt0,rt84,rt1,rt56,rt0,rt1,rt176,rt2,rt0,rt6,rt1,rt0,rt0,rt1,rt0,rt154,(46649208,5973322),(86423278,3159859),rt230,rt98,rt651] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt250,rt250,rt250,rt20,rt20,rt20,rt250,rt20,rt20,rt20,rt250,rt20,rt6,rt106,rt106,rt98,rt651],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt2,rt2,rt1,rt0,rt7,rt84,rt1,rt56,rt6,rt7,rt6,rt0,rt1,rt0,rt458,rt1,rt2,rt0,rt1,rt154,rt187,rt188,rt230,rt98,rt151] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt20,rt8,rt20,rt20,rt20,rt8,rt20,rt538,rt106,rt106,rt98,rt151],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt15,rt6,rt6,rt2,rt0,rt84,rt7,rt56,rt1,rt1,rt571,rt2,rt6,rt6,rt1,rt0,rt0,rt0,rt2,rt154,rt187,rt188,rt2,rt98,rt151] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt20,rt8,rt20,rt20,rt20,rt8,rt20,rt2,rt106,rt106,rt98,rt151]]
private theorem success : checkAll pk2_29_12_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_8_0 lg mn ≤ 97654887820518631 := by decide +kernel
theorem cert : Cert pk2_29_12_8_0 vx1 97654887820518631 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_8_0 97654887820518631 ≤ 100650085233883258 := by decide +kernel
end pk2_29_12_8_0_v

namespace pk2_29_13_12_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![32096558840,123541411704,1886679773,0],
vx0,
vx0,
vx48,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3168467879911,461199682675,60562048642,178681228],
![16907999857001,270653930373,61603409636,0],
vx56,
![17140560037766,583091733605,0,0],
![24124151304235,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx2
  | some i => match i.val with
    | 1 => ![635935335964,51513246026,12004901819,249721207]
    | 3 => vx17
    | 4 => vx17
    | 5 => vx69
    | 7 => vx2
    | 9 => vx2
    | 10 => vx2
    | 12 => vx2
    | 13 => vx2
    | 15 => vx64
    | 16 => vx70
    | 17 => vx71
    | 18 => vx2
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt2,rt2,rt0,rt310,rt0,rt304,rt0,rt1,rt519,rt2,rt520,rt0,rt0,rt0,rt633,rt521,rt0,rt522,rt228,rt229,rt312,rt169,rt170] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt162,rt162,rt162,rt109,rt109,rt109,rt162,rt109,rt109,rt109,rt162,rt109,rt6,rt276,rt276,rt169,rt170],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt0,rt7,rt7,rt0,rt7,rt155,rt200,rt156,rt6,rt2,rt341,rt2,rt342,rt0,rt410,rt1,rt343,rt344,rt6,rt345,rt116,rt117,rt171,rt72,rt73] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt68,rt68,rt68,rt49,rt49,rt49,rt68,rt49,rt49,rt49,rt68,rt49,rt2,rt139,rt139,rt72,rt73],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt2,rt0,rt2,rt0,rt155,rt1,rt156,rt1,rt0,rt341,rt1,rt342,rt0,rt2,rt1,rt343,rt344,(179632213,1453435),rt345,rt116,rt117,rt171,rt72,rt73] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt68,rt68,rt68,rt49,rt49,rt49,rt68,rt49,rt49,rt49,rt68,rt49,rt0,rt139,rt139,rt72,rt73],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt1,rt1,rt0,rt6,rt0,rt177,rt0,rt28,rt0,rt0,rt85,rt0,rt346,rt1,rt0,rt2,rt121,rt2,rt0,rt82,rt523,rt524,rt118,rt46,rt411] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt69,rt69,rt69,rt12,rt12,rt12,rt69,rt12,rt12,rt12,rt69,rt12,rt0,rt66,rt66,rt46,rt411],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt1,rt0,rt2,rt6,rt6,rt42,rt0,rt28,rt2,rt0,rt85,rt1,rt173,rt0,rt0,rt6,rt121,rt125,rt2,rt82,rt110,rt111,rt118,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt0,rt66,rt66,rt46,rt63],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt1,rt2,rt2,rt6,rt6,rt42,rt6,rt28,rt2,rt6,rt85,rt6,rt0,rt2,rt318,rt1,rt121,rt125,rt1,rt82,rt110,rt111,rt118,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt0,rt66,rt66,rt46,rt63],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt0,rt1,rt2,rt0,rt0,rt42,rt1,rt28,rt7,rt1,rt85,rt1,rt173,rt1,rt318,rt2,rt121,rt125,rt0,rt82,rt110,rt111,rt118,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt2,rt66,rt66,rt46,rt63],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt1,rt0,rt0,rt2,rt1,rt42,rt1,rt28,rt0,rt0,rt85,rt1,rt0,rt2,rt0,rt2,rt121,rt125,rt1,rt82,rt110,rt111,rt118,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt0,rt66,rt66,rt46,rt63],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt1,rt1,rt1,rt1,rt6,rt2,rt0,rt28,rt15,rt6,rt85,rt6,rt0,rt6,rt15,rt1,rt2,rt125,rt0,rt82,rt110,rt111,rt118,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt6,rt66,rt66,rt46,rt63],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt0,rt1,rt0,rt0,rt1,rt536,rt1,rt372,rt1,rt1,rt525,rt0,rt526,rt1,rt6,rt0,rt2,rt2,rt1,rt527,rt528,rt529,rt611,rt412,rt413] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt163,rt163,rt163,rt112,rt112,rt112,rt163,rt112,rt112,rt112,rt163,rt112,rt2,rt501,rt501,rt412,rt413],
quote90 0 152699463548 0 250671290 990891 0 0 [rt0,rt0,rt1,rt1,rt0,rt7,rt2,rt7,rt0,rt2,rt1,rt0,rt7,rt2,rt0,rt1,rt2,rt0,rt0,rt530,rt531,rt532,rt612,rt414,rt415] [rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt1,rt1,rt0,rt114,rt114,rt114,rt0,rt114,rt114,rt114,rt6,rt114,rt0,rt502,rt502,rt414,rt415],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt6,rt1,rt6,rt0,rt0,rt1,rt1,rt28,rt1,rt1,rt85,rt2,rt346,rt0,rt2,rt1,rt121,rt613,rt0,rt82,rt533,rt534,rt118,rt46,rt416] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt69,rt69,rt69,rt12,rt12,rt12,rt69,rt12,rt12,rt12,rt69,rt12,rt0,rt66,rt66,rt46,rt416],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt1,rt0,rt1,rt1,rt42,rt7,rt28,rt1,rt6,rt85,rt1,rt173,rt1,rt0,rt2,rt121,rt6,rt2,rt82,rt110,rt111,rt118,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt451,rt66,rt66,rt46,rt63],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt6,rt27,rt15,rt6,rt42,rt0,rt28,rt0,rt0,rt85,rt0,rt15,rt2,rt2,rt1,rt121,rt6,rt0,rt82,rt110,rt111,rt118,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt0,rt66,rt66,rt46,rt63]]
private theorem success : checkAll pk2_29_13_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_12_0 lg mn ≤ 86089664097496213 := by decide +kernel
theorem cert : Cert pk2_29_13_12_0 vx1 86089664097496213 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_12_0 86089664097496213 ≤ 88988539662336456 := by decide +kernel
end pk2_29_13_12_0_v

namespace pk2_29_13_13_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx68,
vx0,
![0,119440618206,0,0],
vx48,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3168467879911,731853613047,122165458278,0],
![16907999857001,0,0,178681228],
![17140560037766,0,0,5275],
vx27,
vx63] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1084449304248,96917869424,19167021099,511242020]
  | some i => match i.val with
    | 1 => ![635935335964,51513246026,12004901819,249721207]
    | 3 => vx17
    | 4 => vx17
    | 5 => vx69
    | 7 => vx2
    | 9 => vx2
    | 10 => vx2
    | 12 => vx2
    | 13 => vx2
    | 15 => ![1836142588247,96917872789,19222675278,511240894]
    | 16 => vx70
    | 17 => vx71
    | 18 => vx2
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt0,rt2,rt2,rt310,rt2,rt304,rt0,rt0,rt519,rt0,rt520,rt0,(172050613,1516229),rt2,rt633,rt521,rt2,rt522,rt228,rt229,rt312,rt169,rt170] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt162,rt162,rt162,rt109,rt109,rt109,rt162,rt109,rt109,rt109,rt162,rt109,rt438,rt276,rt276,rt169,rt170],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt7,rt7,rt1,rt7,rt155,rt1,rt156,rt0,rt0,rt341,rt0,rt342,rt0,rt6,rt0,rt343,rt344,rt0,rt345,rt116,rt117,rt171,rt72,rt73] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt68,rt68,rt68,rt49,rt49,rt49,rt68,rt49,rt49,rt49,rt68,rt49,rt0,rt139,rt139,rt72,rt73],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt0,rt1,rt0,rt6,rt155,rt200,rt156,rt0,rt2,rt341,rt2,rt342,rt0,rt410,rt0,rt343,rt344,rt2,rt345,rt116,rt117,rt171,rt72,rt73] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt68,rt68,rt68,rt49,rt49,rt49,rt68,rt49,rt49,rt49,rt68,rt49,rt0,rt139,rt139,rt72,rt73],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt2,rt2,rt0,rt0,rt6,rt177,rt0,rt28,rt0,rt0,rt85,rt0,rt346,rt0,rt0,rt1,rt121,rt2,rt0,rt82,rt523,rt524,rt118,rt46,rt411] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt69,rt69,rt69,rt12,rt12,rt12,rt69,rt12,rt12,rt12,rt69,rt12,(198530194,1296915),rt66,rt66,rt46,rt411],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt1,rt1,rt0,rt1,rt2,rt42,rt0,rt28,rt2,rt0,rt85,rt2,rt173,rt0,rt318,rt2,rt121,rt125,rt1,rt82,rt110,rt111,rt118,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt2,rt66,rt66,rt46,rt63],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt1,rt1,rt1,rt0,rt0,rt42,rt0,rt28,rt1,rt2,rt85,rt1,rt173,rt2,rt6,rt1,rt121,rt6,rt0,rt82,rt110,rt111,rt118,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt2,rt66,rt66,rt46,rt63],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt1,rt0,rt0,rt0,rt0,rt42,rt7,rt28,rt0,rt0,rt85,rt0,rt173,rt6,rt0,rt2,rt2,rt125,rt2,rt82,rt110,rt111,rt118,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt2,rt66,rt66,rt46,rt63],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt0,rt0,rt2,rt0,rt1,rt42,rt7,rt28,rt0,rt1,rt85,rt1,rt173,rt0,rt0,rt2,rt121,rt125,rt0,rt82,rt110,rt111,rt118,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt0,rt66,rt66,rt46,rt63],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt0,rt0,rt1,rt0,rt42,rt6,rt28,rt15,rt6,rt85,rt15,rt0,rt15,rt29,rt6,rt6,rt125,rt0,rt82,rt110,rt111,rt118,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt5,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt0,rt66,rt66,rt46,rt63],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt0,rt0,rt0,rt2,rt0,rt536,rt2,rt372,rt0,rt0,rt525,rt0,rt526,rt0,rt0,rt1,(152966305,1729163),rt0,rt6,rt527,rt528,rt529,rt611,rt412,rt413] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt163,rt163,rt163,rt112,rt112,rt112,rt163,rt112,rt112,rt112,rt163,rt112,rt1,rt501,rt501,rt412,rt413],
quote90 0 152699463548 0 202924386 1260521 0 0 [rt0,rt2,rt2,rt1,rt0,rt7,rt1,rt7,rt0,rt2,rt0,rt6,rt39,rt0,rt2,rt1,rt0,rt0,rt1,rt530,rt531,rt532,rt612,rt414,rt415] [rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt1,rt2,rt0,rt0,rt114,rt114,rt114,rt2,rt114,rt114,rt114,rt0,rt114,rt1,rt502,rt502,rt414,rt415],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt2,rt7,rt0,rt6,rt1,rt177,rt1,rt28,rt0,rt2,rt85,rt0,rt346,rt1,rt6,rt2,rt6,rt613,rt0,rt82,rt533,rt534,rt118,rt46,rt416] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt69,rt69,rt69,rt12,rt12,rt12,rt69,rt12,rt12,rt12,rt69,rt12,(199784291,1286528),rt66,rt66,rt46,rt416],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt2,rt0,rt0,rt7,rt42,rt462,rt28,rt0,rt1,rt85,rt2,rt173,rt2,rt2,rt0,rt121,rt125,rt1,rt82,rt110,rt111,rt118,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt6,rt66,rt66,rt46,rt63],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt6,rt6,rt15,rt15,rt2,rt42,rt0,rt28,rt1,rt1,rt85,rt0,rt6,rt1,rt2,rt0,rt121,rt125,rt0,rt82,rt110,rt111,rt2,rt46,rt63] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt21,rt21,rt21,rt12,rt12,rt12,rt21,rt12,rt12,rt12,rt21,rt12,rt2,rt66,rt66,rt46,rt63]]
private theorem success : checkAll pk2_29_13_13_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_13_0 lg mn ≤ 83844678228304640 := by decide +kernel
theorem cert : Cert pk2_29_13_13_0 vx1 83844678228304640 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_13_0 83844678228304640 ≤ 86678652919371483 := by decide +kernel
end pk2_29_13_13_0_v

namespace pk2_29_13_5_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![107257195399,4784883917,1831294668,0],
![241958390290,0,0,0],
vx0,
![0,169537941618,0,2280254948],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2971739045062,665256288152,52584941734,0],
![17256144161001,0,78142082982,0],
![18948826880866,0,0,0],
![0,358313050300,221218,0],
![24251926720135,240594594371,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx5
  | some i => match i.val with
    | 1 => ![635935335964,51513249063,12004901818,249721207]
    | 3 => vx50
    | 4 => vx50
    | 5 => ![1323144806247,96917869424,19167021090,511240987]
    | 7 => vx5
    | 9 => vx5
    | 10 => vx5
    | 12 => vx5
    | 13 => vx5
    | 15 => ![1836142588247,96917869424,19222675420,511240894]
    | 16 => ![2416754507247,147577679224,37664390478,415670227]
    | 17 => ![1351720515247,96917869424,19167021090,511240987]
    | 18 => vx5
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt0,rt0,rt0,rt310,rt0,rt304,rt1,rt0,(98032048,2773265),rt2,rt0,rt1,rt2,rt6,(139233931,1914045),(154078591,1716461),rt0,(50563868,5499422),rt400,rt401,rt482,rt172,rt179] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt357,rt357,rt357,rt299,rt299,rt299,rt357,rt299,rt299,rt299,rt357,rt299,rt6,rt172,rt172,rt172,rt179],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,(298631954,822370),rt7,rt0,rt7,rt155,rt200,rt156,rt2,rt0,rt637,rt1,(173867132,1501184),rt1,rt2,rt2,rt638,rt639,rt0,rt640,rt235,rt236,rt314,rt50,rt83] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt198,rt198,rt198,rt149,rt149,rt149,rt198,rt149,rt149,rt149,rt198,rt149,rt6,rt50,rt50,rt50,rt83],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt0,rt0,rt2,rt2,rt155,rt1,rt156,rt6,rt0,rt637,rt2,rt0,rt2,(163000457,1614577),rt1,rt638,rt639,(180752967,1444153),rt640,rt235,rt236,rt314,rt50,rt83] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt198,rt198,rt198,rt149,rt149,rt149,rt198,rt149,rt149,rt149,rt198,rt149,rt245,rt50,rt50,rt50,rt83],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt2,rt1,rt0,rt0,rt2,rt1,rt0,rt28,rt1,rt0,rt224,rt1,rt539,rt1,rt540,rt1,rt328,rt2,rt0,rt225,(47877310,5813813),(88307432,3091253),rt242,rt48,rt467] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt38,rt150,rt150,rt150,rt38,rt150,rt150,rt150,rt38,rt150,rt2,rt48,rt48,rt48,rt467],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt2,rt0,rt1,rt0,rt2,rt42,rt2,rt28,rt1,rt0,rt224,rt6,rt539,rt0,rt540,rt2,rt328,rt2,rt0,rt225,rt300,rt301,rt242,rt48,rt87] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt38,rt34,rt34,rt34,rt38,rt34,rt34,rt34,rt38,rt34,rt309,rt48,rt48,rt48,rt87],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt2,rt1,rt2,rt2,rt1,rt42,rt7,rt28,rt1,rt2,rt224,rt1,rt0,rt2,rt2,rt1,rt328,rt2,rt0,rt225,rt300,rt301,rt242,rt48,rt87] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt38,rt34,rt34,rt34,rt38,rt34,rt34,rt34,rt38,rt34,rt309,rt48,rt48,rt48,rt87],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt0,rt6,rt0,rt0,rt0,rt42,rt2,rt28,rt0,rt0,rt224,rt1,rt0,rt2,rt0,rt1,rt328,rt424,rt1,rt225,rt300,rt301,rt242,rt48,rt87] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt38,rt34,rt34,rt34,rt38,rt34,rt34,rt34,rt38,rt34,rt309,rt48,rt48,rt48,rt87],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt6,rt6,rt15,rt6,rt27,rt0,rt27,rt28,rt2,rt15,rt224,rt2,rt27,rt1,rt15,rt1,rt15,rt6,rt6,rt225,rt300,rt301,rt242,rt48,rt87] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt38,rt34,rt34,rt34,rt38,rt34,rt34,rt34,rt38,rt34,rt6,rt48,rt48,rt48,rt87],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt2,rt2,rt0,rt2,rt6,rt42,rt7,rt28,rt2,rt6,rt224,rt1,rt2,rt7,rt0,rt0,rt2,rt424,rt2,rt225,rt300,rt301,rt242,rt48,rt87] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt38,rt34,rt34,rt34,rt38,rt34,rt34,rt34,rt38,rt34,rt309,rt48,rt48,rt48,rt87],
quote90 12055 96917085979 4528785841 170456489 1529432 0 0 [rt1,rt1,rt0,rt0,rt0,rt1,rt0,rt372,rt2,rt2,(107418183,2519089),rt2,rt2,rt1,(187981839,1384281),rt0,(152564963,1733746),rt0,rt1,(55405138,5005348),(53165949,5223925),(90375972,3019609),(171892334,1517540),rt425,rt641] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt358,rt358,rt358,rt302,rt302,rt302,rt358,rt302,rt302,rt302,rt358,rt302,(169674841,1538358),rt425,rt425,rt425,rt641],
quote90 0 147576894228 0 202924386 1260521 0 0 [rt1,rt6,rt0,rt2,rt0,rt1,rt0,rt7,rt2,rt1,rt0,rt1,rt1,rt1,rt1,rt0,rt0,rt1,rt6,(103935967,2602121),(59151637,4681943),(92717149,2938521),(192777628,1344560),rt642,rt643] [rt243,rt243,rt243,rt243,rt243,rt243,rt243,rt243,rt6,rt0,rt2,rt303,rt303,rt303,(207871968,1232582),rt303,rt303,rt303,rt6,rt303,rt0,rt644,rt644,rt642,rt643],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt2,rt0,rt1,rt1,rt2,rt177,rt0,rt28,rt2,rt2,rt224,rt0,rt0,rt1,rt540,rt2,rt328,rt2,rt0,rt225,(48171907,5778799),(88422657,3087263),rt242,rt48,rt468] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt38,rt150,rt150,rt150,rt38,rt150,rt150,rt150,rt38,rt150,(153736758,1720365),rt48,rt48,rt48,rt468],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt2,rt1,rt2,rt0,(294877202,835564),rt42,rt1,rt28,rt1,rt0,rt224,rt0,rt2,rt1,rt2,rt1,rt2,rt424,rt1,rt225,rt300,rt301,rt242,rt48,rt87] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt38,rt34,rt34,rt34,rt38,rt34,rt34,rt34,rt38,rt34,rt309,rt48,rt48,rt48,rt87],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt2,rt6,rt27,rt15,rt0,rt42,rt0,rt28,rt2,rt0,rt224,rt0,rt27,rt0,rt0,rt0,rt6,rt424,rt0,rt225,rt300,rt301,rt242,rt48,rt87] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt38,rt34,rt34,rt34,rt38,rt34,rt34,rt34,rt38,rt34,rt309,rt48,rt48,rt48,rt87]]
private theorem success : checkAll pk2_29_13_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_5_0 lg mn ≤ 86059645139415795 := by decide +kernel
theorem cert : Cert pk2_29_13_5_0 vx1 86059645139415795 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_5_0 86059645139415795 ≤ 88893619830482638 := by decide +kernel
end pk2_29_13_5_0_v

namespace pk2_29_13_8_0_v
private def lg : Ledger := ⟨vx1,vx23,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,12056752479,5598054239,0],
vx0,
vx0,
![0,81408496397,0,1641829722],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2724641329790,477503910081,116458003908,0],
![16907999857001,270653930373,0,858476440],
![17072092740590,0,0,0],
vx27,
![24192618601411,235794896337,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1608657269209,110083855006,21087696749,462457113]
  | some i => match i.val with
    | 1 => ![635935335965,51513242147,12004901819,249721136]
    | 3 => ![585363808968,51513487353,11046669345,249721297]
    | 4 => vx72
    | 5 => ![1909628924210,110083855006,21087696757,462457113]
    | 7 => vx37
    | 9 => vx37
    | 10 => vx37
    | 12 => ![1608657269209,110083855006,22247153030,462457113]
    | 13 => vx37
    | 15 => ![2408055375522,110083864693,21087696757,462457113]
    | 16 => ![2900473757478,253387884295,49646663175,363294543]
    | 17 => ![1800332005209,110083855006,21087696757,462457113]
    | 18 => vx37
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt6,rt0,rt2,rt0,rt0,rt1,rt0,rt426,rt2,rt0,(127434290,2098771),rt6,rt0,rt6,(223010027,1147096),rt0,rt2,(168767616,1548718),rt0,(65729235,4197677),rt228,rt229,rt312,rt169,rt170] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt248,rt248,rt248,rt186,rt186,rt186,rt248,rt186,rt186,rt186,rt248,rt186,rt438,rt276,rt276,rt169,rt170],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt7,rt7,rt2,rt7,rt389,rt7,rt252,rt6,rt7,rt511,rt2,rt0,rt1,rt634,rt1,rt2,rt6,rt1,rt512,rt116,rt117,rt171,rt72,rt73] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt22,rt22,rt22,rt17,rt22,rt22,rt22,rt17,rt22,rt324,rt139,rt139,rt72,rt73],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt2,rt0,rt2,rt0,rt389,rt7,rt252,rt0,rt1,rt511,rt0,rt2,rt2,rt634,rt7,rt2,rt537,rt0,rt512,rt116,rt117,rt171,rt72,rt73] [rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt17,rt22,rt22,rt22,rt17,rt22,rt22,rt22,rt17,rt22,rt0,rt139,rt139,rt72,rt73],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt0,rt0,rt2,rt1,rt0,rt84,rt0,rt56,rt6,rt1,rt176,rt2,rt1,rt1,rt2,rt0,rt457,rt1,rt1,rt154,(47775981,5826974),(86863991,3141885),rt230,rt98,rt645] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt298,rt298,rt298,rt20,rt20,rt20,rt298,rt20,rt20,rt20,rt298,rt20,rt2,rt106,rt106,rt98,rt645],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt6,rt1,rt2,rt0,rt1,rt1,rt2,rt56,rt1,rt0,rt176,rt0,rt2,rt0,rt1,rt6,rt457,rt0,rt7,rt154,rt187,rt188,rt230,rt98,rt151] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt20,rt8,rt20,rt20,rt20,rt8,rt20,rt0,rt106,rt106,rt98,rt151],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt1,rt0,rt0,rt0,rt0,rt84,rt2,rt56,rt0,rt1,rt176,rt0,rt1,rt2,rt1,rt0,rt0,rt459,rt1,rt154,rt187,rt188,rt230,rt98,rt151] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt20,rt8,rt20,rt20,rt20,rt8,rt20,rt538,rt106,rt106,rt98,rt151],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt0,rt0,rt2,rt0,rt0,rt84,rt1,rt56,rt0,rt7,rt176,rt1,rt2,rt1,rt1,rt0,rt2,rt0,rt6,rt154,rt187,rt188,rt230,rt98,rt151] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt20,rt8,rt20,rt20,rt20,rt8,rt20,rt538,rt106,rt106,rt98,rt151],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt2,rt0,rt0,rt2,rt2,rt566,rt2,rt427,rt0,rt1,rt6,rt1,rt1,rt0,rt1,rt1,rt0,rt2,rt2,(73276813,3754053),rt187,rt188,(163423722,1609744),rt98,rt151] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt189,rt189,rt189,rt8,rt189,rt189,rt189,rt8,rt189,rt6,rt646,rt646,rt98,rt151],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt0,rt1,rt2,rt0,rt2,rt1,rt1,rt56,rt2,rt2,rt176,rt6,rt0,rt2,rt15,rt1,rt27,rt459,rt0,rt154,rt187,rt188,rt230,rt98,rt151] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt20,rt8,rt20,rt20,rt20,rt8,rt20,rt0,rt106,rt106,rt98,rt151],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt0,rt0,rt1,rt2,rt1,rt84,rt1,rt56,rt2,rt7,rt176,rt2,rt0,rt1,rt458,rt1,rt2,rt0,rt1,rt154,(52914398,5248548),(88873775,3071638),rt230,rt98,rt647] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt249,rt249,rt249,rt20,rt20,rt20,rt249,rt20,rt20,rt20,rt249,rt20,(225256591,1134410),rt106,rt106,rt98,rt647],
quote90 0 253387103476 0 250671290 990891 0 0 [rt0,rt2,rt29,rt0,rt0,rt39,rt2,rt7,rt2,rt0,rt0,rt0,rt1,rt2,rt1,rt2,rt1,rt2,rt0,rt6,(57990876,4777235),(90859333,3002868),(194453745,1330678),rt648,rt649] [rt0,rt148,rt148,rt148,rt148,rt148,rt148,rt148,rt148,rt0,rt148,rt190,rt190,rt190,rt0,rt190,rt190,rt190,rt2,rt190,rt1,rt650,rt650,rt648,rt649],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt2,rt0,rt1,rt0,rt2,rt84,rt1,rt56,rt2,rt7,rt176,rt0,rt0,rt0,rt458,rt2,rt0,rt6,rt0,rt154,(46649208,5973322),(86423278,3159859),rt230,rt98,rt651] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt250,rt250,rt250,rt20,rt20,rt20,rt250,rt20,rt20,rt20,rt250,rt20,rt2,rt106,rt106,rt98,rt651],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt0,rt1,rt6,rt1,rt7,rt84,(297009767,828070),rt56,rt2,rt7,rt176,rt2,rt1,rt2,rt1,rt0,rt2,rt0,rt0,rt154,rt187,rt188,rt230,rt98,rt151] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt20,rt8,rt20,rt20,rt20,rt8,rt20,rt0,rt106,rt106,rt98,rt151],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt15,rt6,rt192,rt2,rt0,rt1,rt1,rt56,rt6,rt0,rt6,rt0,rt2,rt0,rt2,rt0,rt0,rt459,rt2,rt154,rt187,rt188,rt230,rt98,rt151] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt20,rt8,rt20,rt20,rt20,rt8,rt20,rt538,rt106,rt106,rt98,rt151]]
private theorem success : checkAll pk2_29_13_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_8_0 lg mn ≤ 95517430364494335 := by decide +kernel
theorem cert : Cert pk2_29_13_8_0 vx1 95517430364494335 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_8_0 95517430364494335 ≤ 98416305929334578 := by decide +kernel
end pk2_29_13_8_0_v

namespace pk2_29_16_0_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx49,
vx0,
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
![2355132335189,643006053091,37786592410,0],
![17780971077000,0,57040654908,1427043617],
vx0,
vx65,
![24732343923640,251714992273,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2100982432599,120120187074,22681078415,428171491]
  | some i => match i.val with
    | 1 => ![635935335966,51513242366,12004901991,249721137]
    | 3 => ![585363824751,51513481148,11046669355,249721622]
    | 4 => ![585363824751,51513481148,11046669355,249721622]
    | 5 => ![2458921017599,120120187074,22681078415,428171374]
    | 7 => vx4
    | 9 => vx4
    | 10 => vx4
    | 12 => ![2136943523259,120120187074,24467302462,562503619]
    | 13 => vx4
    | 15 => ![2934299073599,120120187074,22681078415,428171374]
    | 16 => ![4127812991036,177119938072,46787480568,392568034]
    | 17 => vx73
    | 18 => vx4
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt1,rt0,rt2,rt1,rt347,rt1,rt280,rt7,rt2,rt364,rt39,rt6,rt7,rt0,rt2,rt2,rt0,rt1,rt365,rt305,rt362,rt516,rt203,rt204] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt80,rt80,rt80,rt57,rt57,rt57,rt80,rt57,rt57,rt57,rt80,rt57,rt306,rt332,rt332,rt203,rt204],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt0,rt0,(308873439,786385),rt178,rt0,rt141,rt7,rt0,rt209,rt7,rt6,rt1,rt0,rt2,rt0,rt0,rt0,rt210,rt157,rt207,rt333,rt103,rt104] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt35,rt35,rt35,rt22,rt22,rt22,rt35,rt22,rt22,rt22,rt35,rt22,rt158,rt29,rt29,rt103,rt104],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt39,rt2,rt2,rt1,rt2,rt178,rt1,rt141,rt1,rt6,rt209,rt7,rt2,rt1,rt0,rt0,rt445,rt6,rt6,rt210,rt157,rt207,rt333,rt103,rt104] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt35,rt35,rt35,rt22,rt22,rt22,rt35,rt22,rt22,rt22,rt35,rt22,rt158,rt29,rt29,rt103,rt104],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt0,rt1,rt0,rt1,rt0,rt7,rt0,rt24,rt2,rt1,rt45,rt0,rt0,rt1,rt0,rt1,rt120,rt1,rt7,rt41,rt366,rt446,rt105,rt348,rt349] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt40,rt40,rt40,rt9,rt9,rt9,rt40,rt9,rt9,rt9,rt40,rt9,rt367,rt47,rt47,rt348,rt349],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt2,rt0,rt0,rt0,rt0,rt7,rt0,rt24,rt0,rt0,rt45,rt0,rt0,rt1,rt0,rt0,rt120,rt0,rt0,rt41,rt64,rt93,rt105,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt6,rt9,rt65,rt47,rt47,rt58,rt59],
quote90 12055 120119401129 3756965054 202924386 1260521 0 0 [rt1,rt1,rt6,rt1,rt0,rt7,rt0,rt24,rt1,rt7,rt45,rt7,rt2,rt7,rt0,rt0,rt120,rt2,rt0,rt41,rt64,rt93,rt105,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt47,rt47,rt58,rt59],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt1,rt0,rt0,rt0,rt1,rt119,rt1,rt24,rt7,rt2,rt45,rt0,rt1,rt1,rt1,rt2,rt0,rt1,rt1,rt41,rt64,rt93,rt105,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt47,rt47,rt58,rt59],
quote90 12055 120119401129 3544132756 202924386 1260521 0 0 [rt15,rt6,rt27,rt27,rt192,rt0,rt2,rt490,rt0,rt15,rt29,rt6,rt6,rt0,rt2,rt0,rt27,rt29,rt29,rt491,rt492,rt493,(139565819,1909047),rt417,rt418] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt15,rt6,rt6,rt94,rt94,rt94,rt15,rt94,rt94,rt94,rt6,rt94,rt495,rt419,rt419,rt417,rt418],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt2,rt2,rt0,rt1,rt0,rt119,rt7,rt24,rt1,rt0,rt45,rt1,rt0,rt1,rt6,rt0,rt0,rt2,rt2,rt41,rt64,rt93,rt105,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt47,rt47,rt58,rt59],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt2,rt2,rt1,rt2,rt2,rt0,rt2,rt24,rt0,rt7,rt45,rt1,rt1,rt2,rt326,rt0,rt0,rt0,rt2,rt41,rt368,rt447,rt105,rt350,rt351] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt40,rt40,rt40,rt9,rt9,rt9,rt40,rt9,rt9,rt9,rt40,rt9,rt535,rt47,rt47,rt350,rt351],
quote90 0 177119145742 0 250671290 990891 0 0 [rt1,rt2,rt2,rt1,rt2,rt39,rt0,rt7,rt1,rt6,rt0,rt1,rt0,rt0,rt1,rt1,rt2,rt6,rt0,rt405,rt406,rt448,rt614,rt420,rt421] [rt67,rt67,rt67,rt67,rt67,rt1,rt67,rt67,(244748419,1024338),rt0,rt6,rt62,rt62,rt62,rt1,rt62,rt62,rt62,rt2,rt62,rt449,rt422,rt422,rt420,rt421],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt7,rt6,rt0,rt0,rt0,rt119,rt7,rt24,rt1,rt1,rt45,rt7,rt0,rt7,rt2,rt1,rt0,rt1,rt0,rt41,rt369,rt450,rt105,rt352,rt353] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt81,rt9,rt9,rt9,rt81,rt9,rt9,rt9,rt81,rt9,rt370,rt47,rt47,rt352,rt353],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt2,rt1,rt2,rt2,rt0,rt7,rt7,rt24,rt1,rt0,rt45,rt7,rt2,rt7,rt2,rt2,rt2,rt0,rt0,rt41,rt64,rt93,rt105,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt47,rt47,rt58,rt59],
quote90 12055 120119401129 4366222676 202924386 1260521 0 0 [rt27,rt15,rt15,rt29,rt1,rt119,rt0,rt24,rt1,rt1,rt371,rt0,rt27,rt0,rt0,rt0,rt120,rt6,rt1,rt41,rt64,rt93,rt105,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt47,rt47,rt58,rt59]]
private theorem success : checkAll pk2_29_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_16_0_0 lg mn ≤ 108681042588735506 := by decide +kernel
theorem cert : Cert pk2_29_16_0_0 vx1 108681042588735506 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_16_0_0 108681042588735506 ≤ 111676240002100133 := by decide +kernel
end pk2_29_16_0_0_v

namespace pk2_29_16_16_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx49,
vx0,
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
![2355132335189,606854174377,32188142220,2099019139],
![19090484699017,0,44700054269,0],
vx0,
![12573960804294,448189766995,33814269229,0],
![24615451164691,229790625432,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2100982432597,120120187074,22681078012,428171491]
  | some i => match i.val with
    | 1 => ![635935335964,51513242366,12004901709,249721137]
    | 3 => ![585363842949,51513399082,11046669531,249722045]
    | 4 => ![585363842949,51513399082,11046669531,249722045]
    | 5 => ![2458920984188,120120187074,22681078012,428171374]
    | 7 => vx38
    | 9 => vx38
    | 10 => vx38
    | 12 => ![2112098672597,120332451622,24859143665,425867244]
    | 13 => vx38
    | 15 => ![2934298933599,120120187074,22681078243,428171374]
    | 16 => ![4127812995582,259583415836,46787480511,352393383]
    | 17 => ![2215789662098,120120187074,22681078012,428171374]
    | 18 => vx38
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt6,rt0,rt0,rt0,rt1,rt6,rt280,rt39,rt0,rt364,rt1,rt0,rt1,rt2,rt0,rt6,rt2,rt0,rt365,rt305,rt592,(115362711,2330546),rt166,rt167] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt80,rt80,rt80,rt57,rt57,rt57,rt80,rt57,rt57,rt57,rt80,rt57,rt306,rt483,rt483,rt166,rt167],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt39,rt0,rt7,rt1,rt7,rt141,rt39,rt0,rt209,rt7,rt6,rt1,rt1,rt0,rt0,rt0,rt0,rt210,rt157,rt29,rt484,rt70,rt71] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt35,rt35,rt35,rt22,rt22,rt22,rt35,rt22,rt22,rt22,rt35,rt22,rt158,rt315,rt315,rt70,rt71],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt0,rt0,rt0,rt0,rt178,rt1,rt141,rt7,rt0,rt209,rt7,rt2,rt7,rt0,rt0,rt0,rt1,rt0,rt210,rt157,rt29,rt484,rt70,rt71] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt35,rt35,rt35,rt22,rt22,rt22,rt35,rt22,rt22,rt22,rt35,rt22,rt158,rt315,rt315,rt70,rt71],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt2,rt0,rt0,rt2,rt2,rt7,rt0,rt24,rt0,rt0,rt45,rt2,rt0,rt0,rt2,rt0,rt120,rt1,rt7,rt41,rt366,(97114100,2799875),rt226,rt505,rt506] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt40,rt40,rt40,rt9,rt9,rt9,rt40,rt9,rt9,rt9,rt40,rt9,rt367,rt107,rt107,rt505,rt506],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt0,rt2,rt1,rt6,rt0,rt7,rt0,rt24,rt1,rt0,rt45,rt1,rt1,rt6,rt0,rt0,rt120,rt1,rt2,rt41,rt64,rt323,rt226,rt99,rt100] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt107,rt107,rt99,rt100],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt0,rt6,rt0,rt2,rt1,rt119,rt0,rt24,rt39,rt2,rt45,rt39,rt0,rt1,rt1,rt6,rt120,rt2,rt1,rt41,rt64,rt323,rt226,rt99,rt100] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt107,rt107,rt99,rt100],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt2,rt1,rt2,rt1,rt0,rt1,rt1,rt24,rt39,(302536434,808651),rt45,rt1,rt0,rt7,rt326,rt1,rt0,rt2,rt0,rt41,rt64,rt323,rt226,rt99,rt100] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt107,rt107,rt99,rt100],
quote90 12055 120331669637 3534153087 228065464 1118548 0 0 [rt2,rt2,rt0,rt0,rt1,(285737211,867679),rt0,(170268052,1531584),rt7,rt2,rt2,rt7,rt1,rt1,rt1,rt0,rt0,rt0,rt1,(75792784,3624086),(47907114,5810233),(95715623,2840415),(119693554,2247394),rt652,rt653] [rt244,rt244,rt244,rt244,rt244,rt244,rt244,rt244,rt359,rt359,rt359,rt191,rt191,rt191,rt359,rt191,rt191,rt191,rt359,rt191,(126098722,2124414),rt654,rt654,rt652,rt653],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt2,rt1,rt1,rt2,rt2,rt1,rt24,rt15,rt192,rt45,rt15,rt0,rt15,rt2,rt2,rt6,rt2,rt1,rt41,rt64,rt323,rt226,rt99,rt100] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt3,rt9,rt9,rt9,rt6,rt9,rt9,rt9,rt15,rt9,rt65,rt107,rt107,rt99,rt100],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt0,rt1,rt0,rt0,rt0,rt7,rt1,rt24,rt0,rt1,rt45,rt7,rt7,rt0,rt1,rt2,rt2,rt0,rt1,rt41,rt368,(99030947,2744309),rt226,rt507,rt508] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt40,rt40,rt40,rt9,rt9,rt9,rt40,rt9,rt9,rt9,rt40,rt9,rt6,rt107,rt107,rt507,rt508],
quote90 0 259582635017 0 250671290 990891 0 0 [rt0,rt1,rt6,rt2,rt0,rt39,rt0,(320462143,745665),rt0,rt1,rt2,rt2,rt0,rt1,rt0,rt6,rt0,rt2,rt1,rt405,rt406,(103843504,2604801),(144527458,1834331),(114099460,2359787),(128192669,2084211)] [rt0,rt67,rt67,rt67,rt1,rt67,rt67,rt67,rt0,rt0,rt1,rt62,rt62,rt62,rt1,rt62,rt62,rt62,rt1,rt62,rt449,(101687440,2667302),(101687440,2667302),(114099460,2359787),(128192669,2084211)],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt1,rt1,rt1,rt6,rt0,rt119,rt0,rt24,rt1,rt0,rt45,rt1,rt2,rt1,rt6,rt1,rt120,rt0,rt2,rt41,rt369,(96133732,2828294),rt226,rt509,rt510] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt81,rt9,rt9,rt9,rt81,rt9,rt9,rt9,rt81,rt9,rt370,rt107,rt107,rt509,rt510],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt0,rt1,rt2,rt7,rt1,rt629,rt24,rt1,rt6,rt45,rt39,rt1,rt1,rt0,rt1,rt120,rt6,rt0,rt41,rt64,rt323,rt226,rt99,rt100] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt107,rt107,rt99,rt100],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt6,rt15,rt6,rt2,rt0,rt119,rt6,rt24,rt1,rt0,rt371,rt2,rt15,rt1,rt6,rt0,rt0,rt0,rt0,rt41,rt64,rt323,rt226,rt99,rt100] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt6,rt9,rt9,rt9,rt16,rt9,rt65,rt107,rt107,rt99,rt100]]
private theorem success : checkAll pk2_29_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_16_16_0 lg mn ≤ 107584386525780805 := by decide +kernel
theorem cert : Cert pk2_29_16_16_0 vx1 107584386525780805 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_16_16_0 107584386525780805 ≤ 110579583939145432 := by decide +kernel
end pk2_29_16_16_0_v

namespace pk2_29_17_0_0_v
private def lg : Ledger := ⟨vx1,![1274378048632,64777183808,9030107129,236839137],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx32,
vx0,
vx0,
vx74,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,643006053091,37786592410,1427043617],
![17780971077000,0,57040654908,0],
vx0,
vx65,
![24732343923640,251714992273,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2100982432599,120120187074,22681078415,428171491]
  | some i => match i.val with
    | 1 => ![635935335967,51513242366,12004901991,249721137]
    | 3 => ![585363824752,51513481147,11046669355,249721622]
    | 4 => ![585363824752,51513481147,11046669355,249721622]
    | 5 => ![2458921017599,120120196095,22681078415,428171374]
    | 7 => vx4
    | 9 => vx4
    | 10 => vx4
    | 12 => ![2136943523259,120120187074,24467302462,443495634]
    | 13 => vx4
    | 15 => ![2934299073599,120120196095,22681078415,428171374]
    | 16 => ![4127812991036,177119938072,46787480568,299769539]
    | 17 => vx73
    | 18 => vx4
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt1,rt2,rt0,rt347,rt2,rt280,rt7,rt6,rt364,rt7,rt2,rt1,rt0,rt1,rt2,rt2,rt2,rt365,rt305,rt362,rt516,rt203,rt204] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt80,rt80,rt80,rt57,rt57,rt57,rt80,rt57,rt57,rt57,rt80,rt57,rt306,rt332,rt332,rt203,rt204],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt7,rt7,rt6,rt7,rt178,rt7,rt141,rt1,rt2,rt209,rt7,rt0,rt7,rt1,rt2,rt0,rt0,rt2,rt210,rt157,rt207,rt333,rt103,rt104] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt35,rt35,rt35,rt22,rt22,rt22,rt35,rt22,rt22,rt22,rt35,rt22,rt158,rt29,rt29,rt103,rt104],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt0,rt6,rt0,rt0,rt178,rt7,rt141,rt39,rt2,rt209,rt7,rt0,rt7,rt2,rt2,rt445,rt1,rt0,rt210,rt157,rt207,rt333,rt103,rt104] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt35,rt35,rt35,rt22,rt22,rt22,rt35,rt22,rt22,rt22,rt35,rt22,rt158,rt29,rt29,rt103,rt104],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt2,rt2,rt2,rt6,rt0,rt1,rt0,rt24,rt2,rt0,rt45,rt0,rt2,rt1,rt6,rt1,rt120,rt2,rt7,rt41,rt366,rt446,rt105,rt348,rt349] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt40,rt40,rt6,rt9,rt9,rt9,rt40,rt9,rt9,rt9,rt40,rt9,rt367,rt47,rt47,rt348,rt349],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt6,rt0,rt2,rt1,rt1,rt1,rt0,rt24,rt2,rt0,rt45,rt0,rt2,rt1,rt1,rt2,rt120,rt2,rt1,rt41,rt64,rt93,rt105,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt47,rt47,rt58,rt59],
quote90 12055 120119401129 3756965054 202924386 1260521 0 0 [rt2,rt1,rt0,rt0,rt2,rt7,rt1,rt24,rt0,rt7,rt45,rt7,rt0,rt1,rt1,rt2,rt120,rt1,rt1,rt41,rt64,rt93,rt105,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt47,rt47,rt58,rt59],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt0,rt0,rt0,rt0,rt0,rt119,rt7,rt24,rt7,rt2,rt45,rt7,rt7,rt7,rt326,rt0,rt6,rt2,rt6,rt41,rt64,rt93,rt105,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt47,rt47,rt58,rt59],
quote90 12055 120119401129 3544132756 224470595 1138848 0 0 [rt6,rt6,rt2,rt2,rt29,rt0,rt2,rt490,rt2,rt6,rt6,rt0,rt6,rt2,rt27,rt0,rt2,rt27,rt6,rt491,rt492,rt493,rt6,rt417,rt418] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt494,rt15,rt494,rt94,rt94,rt94,rt494,rt94,rt94,rt94,rt494,rt94,rt495,rt419,rt419,rt417,rt418],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt2,rt0,rt0,rt0,rt119,rt629,rt24,rt39,rt0,rt45,rt1,rt1,rt7,rt0,rt7,rt2,rt0,rt0,rt41,rt64,rt93,rt105,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt47,rt47,rt58,rt59],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt2,rt2,rt1,rt1,rt1,rt7,rt1,rt24,rt1,rt1,rt45,rt1,rt2,rt6,rt1,rt0,rt2,rt1,rt0,rt41,rt368,rt447,rt105,rt350,rt351] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt40,rt40,rt40,rt9,rt9,rt9,rt40,rt9,rt9,rt9,rt40,rt9,rt535,rt47,rt47,rt350,rt351],
quote90 0 177119145742 0 202924386 1260521 0 0 [rt1,rt0,rt29,rt0,rt2,rt7,rt2,rt1,rt0,rt2,rt0,rt2,rt1,rt0,rt2,rt1,rt0,rt2,rt1,rt405,rt406,rt448,rt614,rt420,rt421] [rt67,rt0,rt67,rt67,rt67,rt1,rt67,rt0,rt0,rt1,rt0,rt62,rt62,rt62,rt2,rt62,rt62,rt62,rt2,rt62,rt449,rt422,rt422,rt420,rt421],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt2,rt0,rt0,rt0,rt0,rt7,rt7,rt24,rt7,rt6,rt45,rt39,rt2,rt7,rt2,rt0,rt6,rt2,rt1,rt41,rt369,rt450,rt105,rt352,rt353] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt81,rt9,rt9,rt9,rt81,rt9,rt9,rt9,rt81,rt9,rt370,rt47,rt47,rt352,rt353],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt2,rt2,rt1,rt1,rt39,rt1,rt7,rt24,rt39,rt1,rt45,rt1,rt0,rt7,rt1,rt0,rt2,rt0,rt6,rt41,rt64,rt93,rt105,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt47,rt47,rt58,rt59],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt15,rt6,rt27,rt15,rt2,rt7,rt6,rt24,rt2,rt1,rt371,rt1,rt15,rt0,rt0,rt2,rt120,rt2,rt0,rt41,rt64,rt93,rt105,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt47,rt47,rt58,rt59]]
private theorem success : checkAll pk2_29_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_0_0 lg mn ≤ 106402745649192308 := by decide +kernel
theorem cert : Cert pk2_29_17_0_0 vx1 106402745649192308 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_0_0 106402745649192308 ≤ 109301621214032551 := by decide +kernel
end pk2_29_17_0_0_v

namespace pk2_29_17_16_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx32,
vx0,
vx0,
vx74,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,370566608360,37151066663,2099019139],
![19090484699017,236287566018,39737129826,0],
![12573960804294,0,0,0],
![0,677980392427,33814269229,0],
![24615451164690,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2100982432598,120120187074,22681078012,428171491]
  | some i => match i.val with
    | 1 => ![635935335965,51513242366,12004901709,249721137]
    | 3 => ![585363842949,51513339611,11046669531,249722045]
    | 4 => ![585363842949,51513339611,11046669531,249722045]
    | 5 => ![2458920984188,120120196095,22681078012,428171374]
    | 7 => vx39
    | 9 => vx39
    | 10 => vx39
    | 12 => ![2112098672598,120332451622,24859143665,425867244]
    | 13 => vx39
    | 15 => ![2934298933599,120120196095,22681078243,428171374]
    | 16 => ![4064607799598,175056387836,47898583180,392568034]
    | 17 => ![2215789662098,120120187074,22681078012,428171374]
    | 18 => vx39
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt0,rt2,rt1,rt347,rt1,rt280,rt7,rt0,rt364,rt1,rt2,rt1,rt1,rt0,rt0,rt0,rt1,rt365,rt305,rt592,(115362711,2330546),rt166,rt167] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt80,rt80,rt80,rt57,rt57,rt57,rt80,rt57,rt57,rt57,rt80,rt57,rt306,rt483,rt483,rt166,rt167],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt1,rt0,rt7,rt178,rt7,rt141,rt7,rt0,rt209,(324579782,731197),rt1,rt7,rt2,rt2,rt0,rt1,rt0,rt210,rt157,rt29,rt484,rt70,rt71] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt35,rt35,rt35,rt22,rt22,rt22,rt35,rt22,rt22,rt22,rt35,rt22,rt158,rt315,rt315,rt70,rt71],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt7,rt1,rt2,rt1,rt1,rt141,rt7,rt6,rt209,rt7,rt2,rt7,rt0,rt0,rt2,rt1,rt6,rt210,rt157,rt29,rt484,rt70,rt71] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt35,rt35,rt35,rt22,rt22,rt22,rt35,rt22,rt22,rt22,rt35,rt22,rt158,rt315,rt315,rt70,rt71],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt0,rt2,rt1,rt0,rt6,rt7,rt2,rt24,rt1,rt2,rt45,rt1,rt2,rt0,rt0,rt0,rt120,rt1,(263596086,945477),rt41,rt366,(97114100,2799875),rt226,rt505,rt506] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt40,rt40,rt40,rt9,rt9,rt9,rt40,rt9,rt9,rt9,rt40,rt9,rt367,rt107,rt107,rt505,rt506],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt1,rt0,rt0,rt2,rt2,rt7,rt0,rt24,rt0,rt2,rt45,rt2,rt2,rt0,rt0,rt1,rt120,rt0,rt0,rt41,rt64,rt323,rt226,rt99,rt100] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt107,rt107,rt99,rt100],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt0,rt1,rt0,rt2,rt0,rt119,rt0,rt24,rt7,rt0,rt45,rt39,rt0,rt1,rt0,rt0,rt120,rt0,rt7,rt41,rt64,rt323,rt226,rt99,rt100] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt107,rt107,rt99,rt100],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt2,rt0,rt2,rt0,rt0,rt2,rt2,rt24,rt7,(302536434,808651),rt45,rt7,rt0,rt1,rt0,rt0,rt0,rt1,rt0,rt41,rt64,rt323,rt226,rt99,rt100] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt107,rt107,rt99,rt100],
quote90 12055 120331669637 3534153087 228065464 1118548 0 0 [rt1,rt0,rt0,rt2,rt2,(285737211,867679),rt1,(170268052,1531584),rt7,rt0,rt2,rt1,rt0,rt1,rt6,rt0,rt2,rt6,rt0,(75792784,3624086),(47907114,5810233),(95715623,2840415),(119693554,2247394),rt652,rt653] [rt244,rt244,rt244,rt244,rt244,rt244,rt244,rt244,rt359,rt359,rt359,rt191,rt191,rt191,rt359,rt191,rt191,rt191,rt359,rt191,(126098722,2124414),rt654,rt654,rt652,rt653],
quote90 12055 120119401129 4366222676 202924386 1260521 0 0 [rt0,rt6,rt0,rt2,rt2,rt2,rt1,rt24,rt2,rt6,rt45,rt6,rt1,rt15,rt27,rt2,rt27,rt6,rt2,rt41,rt64,rt323,rt226,rt99,rt100] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt16,rt6,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt6,rt9,rt65,rt107,rt107,rt99,rt100],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt2,rt2,rt6,rt2,rt0,rt0,rt0,rt24,rt0,rt1,rt45,rt0,rt0,rt1,rt326,rt0,rt2,rt2,rt2,rt41,rt368,(99030947,2744309),rt226,rt507,rt508] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt40,rt40,rt40,rt9,rt9,rt9,rt40,rt9,rt9,rt9,rt40,rt9,rt2,rt107,rt107,rt507,rt508],
quote90 0 175055592484 0 327800896 719879 0 0 [rt0,rt1,rt15,rt0,rt0,rt7,rt2,rt7,rt2,rt1,rt2,rt0,rt2,rt2,rt1,rt0,rt2,rt0,rt0,rt6,(68036073,4054092),(103588644,2612189),(145785785,1815382),(113911299,2364273),(128063942,2086682)] [rt1,rt541,rt1,rt1,rt541,rt541,rt541,rt541,rt6,rt0,rt1,rt15,rt15,rt15,rt1,rt15,rt15,rt15,rt0,rt15,(179081166,1457999),(102572781,2641637),(102572781,2641637),(113911299,2364273),(128063942,2086682)],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt2,rt6,rt7,rt0,rt0,rt119,rt0,rt24,rt7,rt0,rt45,rt7,rt0,rt7,rt2,rt2,rt0,rt0,rt7,rt41,rt369,(96133732,2828294),rt226,rt509,rt510] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt81,rt9,rt9,rt9,rt81,rt9,rt9,rt9,rt81,rt9,rt370,rt107,rt107,rt509,rt510],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt0,rt2,rt1,rt7,rt7,rt7,rt24,rt7,rt0,rt6,rt7,rt0,rt7,rt0,rt2,rt0,rt0,rt2,rt41,rt64,rt323,rt226,rt99,rt100] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt107,rt107,rt99,rt100],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt2,rt6,rt27,rt27,rt0,rt7,rt1,rt24,rt6,rt0,rt371,rt1,rt15,rt7,rt1,rt0,rt0,rt0,rt2,rt41,rt64,rt323,rt226,rt99,rt100] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt6,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt107,rt107,rt99,rt100]]
private theorem success : checkAll pk2_29_17_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_16_0 lg mn ≤ 105306085555743605 := by decide +kernel
theorem cert : Cert pk2_29_17_16_0 vx1 105306085555743605 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_16_0 105306085555743605 ≤ 108204961120583848 := by decide +kernel
end pk2_29_17_16_0_v

namespace pk2_29_17_1_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx49,
vx0,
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
![2355132335189,370566608360,37786592410,1427043617],
![17780971077000,272439444732,57040654908,0],
vx0,
![15955587327360,641828513713,23616880425,0],
![24732343923640,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx4
  | some i => match i.val with
    | 1 => ![635935335966,51513242366,12004901991,249721137]
    | 3 => ![585363824751,51513383227,11046669355,249721622]
    | 4 => ![585363824751,51513383227,11046669355,249721622]
    | 5 => ![2458921017599,120120187074,22681078415,428171374]
    | 7 => vx4
    | 9 => vx4
    | 10 => vx4
    | 12 => ![2136943523259,120120187074,24467302462,596156074]
    | 13 => vx4
    | 15 => ![2934299073599,120120187074,22681078415,428171374]
    | 16 => ![4127812991036,177119938072,46787480568,352393383]
    | 17 => vx73
    | 18 => vx4
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt1,rt2,rt2,rt347,rt0,rt280,rt7,rt0,rt364,rt1,rt0,rt7,rt0,rt7,rt0,rt1,rt1,rt365,rt305,rt362,rt516,rt203,rt204] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt80,rt80,rt80,rt57,rt57,rt57,rt80,rt57,rt57,rt57,rt80,rt57,rt306,rt332,rt332,rt203,rt204],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt7,rt2,(308873439,786385),rt178,rt1,rt141,rt7,rt2,rt209,rt7,rt0,rt1,rt1,rt6,rt445,rt2,rt0,rt210,rt157,rt207,rt333,rt103,rt104] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt35,rt35,rt35,rt22,rt22,rt22,rt35,rt22,rt22,rt22,rt35,rt22,rt158,rt29,rt29,rt103,rt104],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt7,rt0,rt2,rt178,rt0,rt141,rt39,rt0,rt209,rt7,rt0,rt7,rt2,rt0,rt0,rt2,rt6,rt210,rt157,rt207,rt333,rt103,rt104] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt35,rt35,rt35,rt22,rt22,rt22,rt35,rt22,rt22,rt22,rt35,rt22,rt158,rt29,rt29,rt103,rt104],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt0,rt0,rt0,rt2,rt1,rt1,rt2,rt24,rt1,rt0,rt45,rt1,rt0,rt1,rt2,rt0,rt120,rt0,rt7,rt41,rt366,rt446,rt105,rt348,rt349] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt40,rt40,rt40,rt9,rt9,rt9,rt40,rt9,rt9,rt9,rt40,rt9,rt367,rt47,rt47,rt348,rt349],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt2,rt0,rt2,rt2,rt1,rt7,rt0,rt24,rt0,rt0,rt45,rt0,rt1,rt2,rt0,rt0,rt120,rt6,rt2,rt41,rt64,rt93,rt105,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt47,rt47,rt58,rt59],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt1,rt0,rt2,rt1,rt0,rt7,rt1,rt24,rt6,rt7,rt45,rt1,rt1,rt1,rt2,rt2,rt6,rt0,rt0,rt41,rt64,rt93,rt105,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt47,rt47,rt58,rt59],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt0,rt2,rt6,rt2,rt0,rt119,rt1,rt24,rt7,rt0,rt45,rt1,rt2,rt1,rt6,rt0,rt0,rt0,rt0,rt41,rt64,rt93,rt105,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt47,rt47,rt58,rt59],
quote90 12055 120119401129 3544132756 224470595 1138848 0 0 [rt27,rt29,rt6,rt6,rt192,rt2,rt6,rt490,rt0,rt6,rt27,rt0,rt6,rt0,rt29,rt2,rt2,rt6,rt27,rt491,rt492,rt493,(139565819,1909047),rt417,rt418] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt29,rt192,rt6,rt94,rt94,rt94,rt27,rt94,rt94,rt94,rt6,rt94,rt495,rt419,rt419,rt417,rt418],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt6,rt2,rt2,rt0,rt7,rt7,rt24,rt1,rt0,rt45,rt0,rt1,rt1,rt6,rt1,rt0,rt1,rt1,rt41,rt64,rt93,rt105,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt47,rt47,rt58,rt59],
quote90 12055 120119401129 3413699054 202924386 1260521 0 0 [rt1,rt1,rt0,rt0,rt0,rt0,rt6,rt24,rt0,rt7,rt45,rt7,rt0,rt0,rt1,rt1,rt0,rt2,rt0,rt41,rt368,rt447,rt105,rt350,rt351] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt40,rt40,rt40,rt9,rt9,rt9,rt40,rt9,rt9,rt9,rt40,rt9,rt535,rt47,rt47,rt350,rt351],
quote90 0 177119145742 0 202924386 1260521 0 0 [rt0,rt1,rt15,rt0,rt2,rt7,rt0,(320462143,745665),rt0,rt2,rt2,rt2,rt0,rt1,rt0,rt2,rt0,rt2,rt0,rt405,rt406,rt448,rt614,rt420,rt421] [rt67,rt67,rt1,rt67,rt67,rt67,rt67,rt1,rt0,rt1,rt0,rt62,rt62,rt62,rt2,rt62,rt62,rt62,rt0,rt62,rt0,rt422,rt422,rt420,rt421],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt7,rt0,rt1,rt0,rt1,rt7,rt1,rt24,rt7,rt0,rt6,rt7,rt2,rt7,rt2,rt7,rt0,rt2,rt0,rt41,rt369,rt450,rt105,rt352,rt353] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt81,rt9,rt9,rt9,rt81,rt9,rt9,rt9,rt81,rt9,rt370,rt47,rt47,rt352,rt353],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt0,rt0,rt6,rt7,rt7,rt1,rt24,rt1,rt6,rt45,rt39,rt0,rt1,rt0,rt0,rt0,rt1,rt0,rt41,rt64,rt93,rt105,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt47,rt47,rt58,rt59],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt29,rt2,rt6,rt15,rt6,rt7,rt1,rt24,rt2,rt0,rt45,rt1,rt29,rt0,rt1,rt6,rt2,rt0,rt2,rt41,rt64,rt93,rt105,rt58,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt47,rt47,rt58,rt59]]
private theorem success : checkAll pk2_29_17_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_1_0 lg mn ≤ 103796248303297313 := by decide +kernel
theorem cert : Cert pk2_29_17_1_0 vx1 103796248303297313 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_1_0 103796248303297313 ≤ 106630222994364156 := by decide +kernel
end pk2_29_17_1_0_v

namespace pk2_29_1_0_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx32,
vx0,
vx0,
vx74,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,370566608360,37786592410,710529995],
![17780971077000,272439444732,85474580897,0],
vx57,
vx58,
vx59] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx61
  | some i => match i.val with
    | 1 => vx60
    | 3 => ![585363824751,51513496084,11046669677,249721296]
    | 4 => ![585363824751,51513496084,11046669677,249721296]
    | 5 => ![2458921017599,120120196095,22681077790,428172121]
    | 7 => vx8
    | 9 => vx15
    | 10 => vx8
    | 12 => ![2112098721599,120120187074,24859143135,596156074]
    | 13 => vx15
    | 15 => ![2934299073599,120120196095,22681078242,428172121]
    | 16 => ![4127812991036,177119938072,46787480511,341605854]
    | 17 => vx62
    | 18 => vx8
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt1,rt2,rt0,rt347,rt0,rt280,rt7,rt0,rt364,rt7,rt2,rt1,rt2,rt0,rt2,rt0,(247298371,1009938),rt365,rt305,rt362,(167880238,1558852),rt392,rt179] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt80,rt80,rt80,rt57,rt57,rt57,rt80,rt57,rt57,rt57,rt80,rt57,rt306,rt487,rt487,rt392,rt179],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt7,rt2,rt7,rt178,rt1,rt141,rt7,rt0,rt209,rt7,rt6,rt7,rt0,rt0,rt2,rt0,rt1,rt210,rt157,rt207,rt488,rt50,rt83] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt35,rt35,rt35,rt22,rt22,rt22,rt35,rt22,rt22,rt22,rt35,rt22,rt158,rt317,rt317,rt50,rt83],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt2,rt0,rt0,rt0,rt1,rt7,rt141,rt7,rt6,rt209,rt7,rt0,rt1,rt2,rt2,rt445,rt0,rt0,rt210,rt157,rt207,rt488,rt50,rt83] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt35,rt35,rt35,rt22,rt22,rt22,rt35,rt22,rt22,rt22,rt35,rt22,rt158,rt317,rt317,rt50,rt83],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt0,rt2,rt1,rt2,rt2,rt7,rt0,rt24,rt0,rt2,rt45,rt0,rt0,rt1,rt1,rt0,rt120,rt2,rt7,rt41,rt366,rt446,rt152,rt489,rt403] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt40,rt40,rt9,rt9,rt9,rt40,rt9,rt9,rt9,rt40,rt9,rt367,rt36,rt36,rt489,rt403],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt1,rt0,rt1,rt0,rt0,rt7,rt0,rt24,rt0,rt1,rt45,rt0,rt0,rt1,rt2,rt1,rt120,rt0,rt0,rt41,rt64,rt93,rt152,rt36,rt76] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt36,rt36,rt36,rt76],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt0,rt2,rt2,rt0,rt2,rt119,rt7,rt24,rt7,rt2,rt45,rt7,rt2,rt7,rt1,rt2,rt0,rt0,rt0,rt41,rt64,rt93,rt152,rt36,rt76] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt36,rt36,rt36,rt76],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt1,rt0,rt1,rt1,rt0,rt0,rt2,rt24,rt7,rt7,rt45,rt7,rt2,rt1,rt1,rt2,rt0,rt0,rt1,rt41,rt64,rt93,rt152,rt36,rt76] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt36,rt36,rt36,rt76],
quote90 12055 120119401129 3544132756 228065464 1118548 0 0 [rt15,rt27,rt15,rt29,rt15,rt2,rt6,(170268052,1531584),rt0,rt6,rt2,rt2,rt15,rt1,rt15,rt2,rt6,rt192,rt6,(75792784,3624086),(47907114,5810233),(90435327,3017553),rt0,(119462788,2251824),(132300415,2018456)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt27,rt192,rt27,rt191,rt191,rt191,rt6,rt191,rt191,rt191,rt29,rt191,(126098722,2124414),(121165205,2219138),(121165205,2219138),(119462788,2251824),(132300415,2018456)],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt0,rt2,rt1,rt2,rt119,rt7,rt24,rt7,rt2,rt45,rt39,rt0,rt1,rt0,rt1,rt0,rt1,rt0,rt41,rt64,rt93,rt152,rt36,rt76] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt36,rt36,rt36,rt76],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt1,rt2,rt2,rt2,rt0,rt7,rt1,rt24,rt0,rt7,rt45,rt1,rt1,rt0,rt326,rt2,rt120,rt0,rt0,rt41,rt368,rt447,rt152,rt95,rt404] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt40,rt40,rt40,rt9,rt9,rt9,rt40,rt9,rt9,rt9,rt40,rt9,rt535,rt36,rt36,rt95,rt404],
quote90 0 177119145742 0 250671290 990891 0 0 [rt0,rt0,rt27,rt0,rt6,rt7,rt2,rt1,rt2,rt1,rt1,rt1,rt0,rt1,rt0,rt1,rt2,rt2,rt2,rt405,rt406,rt448,(197044985,1309216),rt496,rt497] [rt67,rt1,rt1,rt67,rt67,rt1,rt67,rt67,rt2,rt0,rt2,rt62,rt62,rt62,rt0,rt62,rt62,rt62,rt0,rt62,rt449,rt498,rt498,rt496,rt497],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt2,rt0,rt1,rt0,rt0,rt119,rt7,rt24,rt39,rt1,rt45,rt39,rt0,rt7,rt1,rt6,rt0,rt1,rt0,rt41,rt369,rt450,rt152,rt499,rt407] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt81,rt9,rt9,rt9,rt81,rt9,rt9,rt9,rt81,rt9,rt370,rt36,rt36,rt499,rt407],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt1,rt2,rt1,rt1,rt7,rt1,rt24,rt7,rt0,rt45,rt7,rt6,rt7,rt1,rt0,rt6,rt2,rt1,rt41,rt64,rt93,rt152,rt36,rt76] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt36,rt36,rt36,rt76],
quote90 12055 120119401129 4366222676 202924386 1260521 0 0 [rt6,rt2,rt15,rt192,rt0,rt1,rt1,rt24,rt2,rt1,rt45,rt1,rt27,rt0,rt326,rt1,rt120,rt1,rt2,rt41,rt64,rt93,rt152,rt36,rt76] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt16,rt16,rt16,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt16,rt9,rt65,rt36,rt36,rt36,rt76]]
private theorem success : checkAll pk2_29_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_1_0_0 lg mn ≤ 107258675492858844 := by decide +kernel
theorem cert : Cert pk2_29_1_0_0 vx1 107258675492858844 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_1_0_0 107258675492858844 ≤ 110157551057699087 := by decide +kernel
end pk2_29_1_0_0_v
end
end Band78A1.Early80

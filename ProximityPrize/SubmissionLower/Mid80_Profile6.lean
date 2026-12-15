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
def pk2_21_20_20_0 : Profile := ⟨HS267, ML563, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_21_20_20_0_seedTab (i : ℕ) : Mass := ML564.getD i (fun _ => 0)
private theorem pk2_21_20_20_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_20_0.cutWeight 0) i k = pk2_21_20_20_0_seedTab i k := running_eq_table_fast 25 (pk2_21_20_20_0.cutWeight 0) pk2_21_20_20_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_20_20_0_seedLimit_eq : pk2_21_20_20_0.seedLimit = (27976765104991159661 / 26757708075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_20_0.cutWeight 0) pk2_21_20_20_0.history pk2_21_20_20_0_seedTab pk2_21_20_20_0_seedRun]; decide +kernel
private def pk2_21_20_20_0_pointTab (i : ℕ) : Mass := ML565.getD i (fun _ => 0)
private theorem pk2_21_20_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_20_0.cutWeight 2) i k = pk2_21_20_20_0_pointTab i k := running_eq_table_fast 25 (pk2_21_20_20_0.cutWeight 2) pk2_21_20_20_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_20_20_0_pointLimit_eq : pk2_21_20_20_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_20_0.cutWeight 2) (fun _ => pk2_21_20_20_0.initialMass) pk2_21_20_20_0_pointTab pk2_21_20_20_0_pointRun]; decide +kernel
theorem pk2_21_20_20_0_valid : pk2_21_20_20_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_20_20_0 W187 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_20_20_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_20_20_0

section Prof_pk2_21_21_17_0
def pk2_21_21_17_0 : Profile := ⟨HS268, ML566, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_21_21_17_0_seedTab (i : ℕ) : Mass := ML543.getD i (fun _ => 0)
private theorem pk2_21_21_17_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_17_0.cutWeight 0) i k = pk2_21_21_17_0_seedTab i k := running_eq_table_fast 25 (pk2_21_21_17_0.cutWeight 0) pk2_21_21_17_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_21_17_0_seedLimit_eq : pk2_21_21_17_0.seedLimit = (66622134156487888217 / 59640674625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_17_0.cutWeight 0) pk2_21_21_17_0.history pk2_21_21_17_0_seedTab pk2_21_21_17_0_seedRun]; decide +kernel
private def pk2_21_21_17_0_pointTab (i : ℕ) : Mass := ML544.getD i (fun _ => 0)
private theorem pk2_21_21_17_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_17_0.cutWeight 2) i k = pk2_21_21_17_0_pointTab i k := running_eq_table_fast 25 (pk2_21_21_17_0.cutWeight 2) pk2_21_21_17_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_21_17_0_pointLimit_eq : pk2_21_21_17_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_17_0.cutWeight 2) (fun _ => pk2_21_21_17_0.initialMass) pk2_21_21_17_0_pointTab pk2_21_21_17_0_pointRun]; decide +kernel
theorem pk2_21_21_17_0_valid : pk2_21_21_17_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_21_17_0 W180 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_21_17_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_21_17_0

section Prof_pk2_21_21_21_0
def pk2_21_21_21_0 : Profile := ⟨HS269, ML567, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_21_21_21_0_seedTab (i : ℕ) : Mass := ML564.getD i (fun _ => 0)
private theorem pk2_21_21_21_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_21_0.cutWeight 0) i k = pk2_21_21_21_0_seedTab i k := running_eq_table_fast 25 (pk2_21_21_21_0.cutWeight 0) pk2_21_21_21_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_21_21_0_seedLimit_eq : pk2_21_21_21_0.seedLimit = (27585611830730064161 / 26757708075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_21_0.cutWeight 0) pk2_21_21_21_0.history pk2_21_21_21_0_seedTab pk2_21_21_21_0_seedRun]; decide +kernel
private def pk2_21_21_21_0_pointTab (i : ℕ) : Mass := ML565.getD i (fun _ => 0)
private theorem pk2_21_21_21_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_21_0.cutWeight 2) i k = pk2_21_21_21_0_pointTab i k := running_eq_table_fast 25 (pk2_21_21_21_0.cutWeight 2) pk2_21_21_21_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_21_21_0_pointLimit_eq : pk2_21_21_21_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_21_0.cutWeight 2) (fun _ => pk2_21_21_21_0.initialMass) pk2_21_21_21_0_pointTab pk2_21_21_21_0_pointRun]; decide +kernel
theorem pk2_21_21_21_0_valid : pk2_21_21_21_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_21_21_0 W188 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_21_21_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_21_21_0

section Prof_pk2_21_21_4_0
def pk2_21_21_4_0 : Profile := ⟨HS270, ML568, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_21_21_4_0_seedTab (i : ℕ) : Mass := ML546.getD i (fun _ => 0)
private theorem pk2_21_21_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_4_0.cutWeight 0) i k = pk2_21_21_4_0_seedTab i k := running_eq_table_fast 25 (pk2_21_21_4_0.cutWeight 0) pk2_21_21_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_21_4_0_seedLimit_eq : pk2_21_21_4_0.seedLimit = (27744546837030619961 / 26757708075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_4_0.cutWeight 0) pk2_21_21_4_0.history pk2_21_21_4_0_seedTab pk2_21_21_4_0_seedRun]; decide +kernel
private def pk2_21_21_4_0_pointTab (i : ℕ) : Mass := ML547.getD i (fun _ => 0)
private theorem pk2_21_21_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_4_0.cutWeight 2) i k = pk2_21_21_4_0_pointTab i k := running_eq_table_fast 25 (pk2_21_21_4_0.cutWeight 2) pk2_21_21_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_21_4_0_pointLimit_eq : pk2_21_21_4_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_4_0.cutWeight 2) (fun _ => pk2_21_21_4_0.initialMass) pk2_21_21_4_0_pointTab pk2_21_21_4_0_pointRun]; decide +kernel
theorem pk2_21_21_4_0_valid : pk2_21_21_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_21_4_0 W189 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_21_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_21_4_0

section Prof_pk2_21_5_0_0
def pk2_21_5_0_0 : Profile := ⟨HS271, ML569, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_21_5_0_0_seedTab (i : ℕ) : Mass := ML549.getD i (fun _ => 0)
private theorem pk2_21_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_0_0.cutWeight 0) i k = pk2_21_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_5_0_0.cutWeight 0) pk2_21_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_5_0_0_seedLimit_eq : pk2_21_5_0_0.seedLimit = (66976386881374669217 / 59640674625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_0_0.cutWeight 0) pk2_21_5_0_0.history pk2_21_5_0_0_seedTab pk2_21_5_0_0_seedRun]; decide +kernel
private def pk2_21_5_0_0_pointTab (i : ℕ) : Mass := ML550.getD i (fun _ => 0)
private theorem pk2_21_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_0_0.cutWeight 2) i k = pk2_21_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_5_0_0.cutWeight 2) pk2_21_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_5_0_0_pointLimit_eq : pk2_21_5_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_0_0.cutWeight 2) (fun _ => pk2_21_5_0_0.initialMass) pk2_21_5_0_0_pointTab pk2_21_5_0_0_pointRun]; decide +kernel
theorem pk2_21_5_0_0_valid : pk2_21_5_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_5_0_0 W182 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_5_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_5_0_0

section Prof_pk2_21_5_4_0
def pk2_21_5_4_0 : Profile := ⟨HS272, ML570, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_21_5_4_0_seedTab (i : ℕ) : Mass := ML552.getD i (fun _ => 0)
private theorem pk2_21_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_4_0.cutWeight 0) i k = pk2_21_5_4_0_seedTab i k := running_eq_table_fast 25 (pk2_21_5_4_0.cutWeight 0) pk2_21_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_5_4_0_seedLimit_eq : pk2_21_5_4_0.seedLimit = (27744546837030619961 / 26757708075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_4_0.cutWeight 0) pk2_21_5_4_0.history pk2_21_5_4_0_seedTab pk2_21_5_4_0_seedRun]; decide +kernel
private def pk2_21_5_4_0_pointTab (i : ℕ) : Mass := ML553.getD i (fun _ => 0)
private theorem pk2_21_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_4_0.cutWeight 2) i k = pk2_21_5_4_0_pointTab i k := running_eq_table_fast 25 (pk2_21_5_4_0.cutWeight 2) pk2_21_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_5_4_0_pointLimit_eq : pk2_21_5_4_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_4_0.cutWeight 2) (fun _ => pk2_21_5_4_0.initialMass) pk2_21_5_4_0_pointTab pk2_21_5_4_0_pointRun]; decide +kernel
theorem pk2_21_5_4_0_valid : pk2_21_5_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_5_4_0 W190 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_5_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_5_4_0

section Prof_pk2_24_16_0_0
def pk2_24_16_0_0 : Profile := ⟨HS273, ML571, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_24_16_0_0_seedTab (i : ℕ) : Mass := ML572.getD i (fun _ => 0)
private theorem pk2_24_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_16_0_0.cutWeight 0) i k = pk2_24_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_24_16_0_0.cutWeight 0) pk2_24_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_16_0_0_seedLimit_eq : pk2_24_16_0_0.seedLimit = (47521638732857807398 / 36787371075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_16_0_0.cutWeight 0) pk2_24_16_0_0.history pk2_24_16_0_0_seedTab pk2_24_16_0_0_seedRun]; decide +kernel
private def pk2_24_16_0_0_pointTab (i : ℕ) : Mass := ML573.getD i (fun _ => 0)
private theorem pk2_24_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_16_0_0.cutWeight 2) i k = pk2_24_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_24_16_0_0.cutWeight 2) pk2_24_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_16_0_0_pointLimit_eq : pk2_24_16_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_16_0_0.cutWeight 2) (fun _ => pk2_24_16_0_0.initialMass) pk2_24_16_0_0_pointTab pk2_24_16_0_0_pointRun]; decide +kernel
theorem pk2_24_16_0_0_valid : pk2_24_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_24_16_0_0 W191 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_24_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_24_16_0_0

section Prof_pk2_24_24_8_0
def pk2_24_24_8_0 : Profile := ⟨HS274, ML574, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_24_24_8_0_seedTab (i : ℕ) : Mass := ML575.getD i (fun _ => 0)
private theorem pk2_24_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_24_8_0.cutWeight 0) i k = pk2_24_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_24_24_8_0.cutWeight 0) pk2_24_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_24_8_0_seedLimit_eq : pk2_24_24_8_0.seedLimit = (1670290992494488481 / 1340430525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_24_8_0.cutWeight 0) pk2_24_24_8_0.history pk2_24_24_8_0_seedTab pk2_24_24_8_0_seedRun]; decide +kernel
private def pk2_24_24_8_0_pointTab (i : ℕ) : Mass := ML576.getD i (fun _ => 0)
private theorem pk2_24_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_24_8_0.cutWeight 2) i k = pk2_24_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_24_24_8_0.cutWeight 2) pk2_24_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_24_8_0_pointLimit_eq : pk2_24_24_8_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_24_8_0.cutWeight 2) (fun _ => pk2_24_24_8_0.initialMass) pk2_24_24_8_0_pointTab pk2_24_24_8_0_pointRun]; decide +kernel
theorem pk2_24_24_8_0_valid : pk2_24_24_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_24_24_8_0 W192 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_24_24_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_24_24_8_0

section Prof_pk2_24_8_0_0
def pk2_24_8_0_0 : Profile := ⟨HS275, ML577, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_24_8_0_0_seedTab (i : ℕ) : Mass := ML578.getD i (fun _ => 0)
private theorem pk2_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_0_0.cutWeight 0) i k = pk2_24_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_24_8_0_0.cutWeight 0) pk2_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_8_0_0_seedLimit_eq : pk2_24_8_0_0.seedLimit = (75432566921322493916 / 59425753275 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_0_0.cutWeight 0) pk2_24_8_0_0.history pk2_24_8_0_0_seedTab pk2_24_8_0_0_seedRun]; decide +kernel
private def pk2_24_8_0_0_pointTab (i : ℕ) : Mass := ML579.getD i (fun _ => 0)
private theorem pk2_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_0_0.cutWeight 2) i k = pk2_24_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_24_8_0_0.cutWeight 2) pk2_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_8_0_0_pointLimit_eq : pk2_24_8_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_0_0.cutWeight 2) (fun _ => pk2_24_8_0_0.initialMass) pk2_24_8_0_0_pointTab pk2_24_8_0_0_pointRun]; decide +kernel
theorem pk2_24_8_0_0_valid : pk2_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_24_8_0_0 W193 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_24_8_0_0

section Prof_pk2_24_8_8_0
def pk2_24_8_8_0 : Profile := ⟨HS276, ML580, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_24_8_8_0_seedTab (i : ℕ) : Mass := ML581.getD i (fun _ => 0)
private theorem pk2_24_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_8_0.cutWeight 0) i k = pk2_24_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_24_8_8_0.cutWeight 0) pk2_24_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_8_8_0_seedLimit_eq : pk2_24_8_8_0.seedLimit = (1671461074146733481 / 1340430525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_8_0.cutWeight 0) pk2_24_8_8_0.history pk2_24_8_8_0_seedTab pk2_24_8_8_0_seedRun]; decide +kernel
private def pk2_24_8_8_0_pointTab (i : ℕ) : Mass := ML582.getD i (fun _ => 0)
private theorem pk2_24_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_8_0.cutWeight 2) i k = pk2_24_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_24_8_8_0.cutWeight 2) pk2_24_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_8_8_0_pointLimit_eq : pk2_24_8_8_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_8_0.cutWeight 2) (fun _ => pk2_24_8_8_0.initialMass) pk2_24_8_8_0_pointTab pk2_24_8_8_0_pointRun]; decide +kernel
theorem pk2_24_8_8_0_valid : pk2_24_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_24_8_8_0 W194 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_24_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_24_8_8_0

section Prof_pk2_25_16_16_0
def pk2_25_16_16_0 : Profile := ⟨HS277, ML583, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_25_16_16_0_seedTab (i : ℕ) : Mass := ML584.getD i (fun _ => 0)
private theorem pk2_25_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_16_16_0.cutWeight 0) i k = pk2_25_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_25_16_16_0.cutWeight 0) pk2_25_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_16_16_0_seedLimit_eq : pk2_25_16_16_0.seedLimit = (47125006568344668298 / 36787371075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_16_16_0.cutWeight 0) pk2_25_16_16_0.history pk2_25_16_16_0_seedTab pk2_25_16_16_0_seedRun]; decide +kernel
private def pk2_25_16_16_0_pointTab (i : ℕ) : Mass := ML585.getD i (fun _ => 0)
private theorem pk2_25_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_16_16_0.cutWeight 2) i k = pk2_25_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_25_16_16_0.cutWeight 2) pk2_25_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_16_16_0_pointLimit_eq : pk2_25_16_16_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_16_16_0.cutWeight 2) (fun _ => pk2_25_16_16_0.initialMass) pk2_25_16_16_0_pointTab pk2_25_16_16_0_pointRun]; decide +kernel
theorem pk2_25_16_16_0_valid : pk2_25_16_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_16_16_0 W195 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_16_16_0

section Prof_pk2_25_24_0_0
def pk2_25_24_0_0 : Profile := ⟨HS278, ML586, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_25_24_0_0_seedTab (i : ℕ) : Mass := ML587.getD i (fun _ => 0)
private theorem pk2_25_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_0_0.cutWeight 0) i k = pk2_25_24_0_0_seedTab i k := running_eq_table_fast 25 (pk2_25_24_0_0.cutWeight 0) pk2_25_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_24_0_0_seedLimit_eq : pk2_25_24_0_0.seedLimit = (74791853424801269216 / 59425753275 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_0_0.cutWeight 0) pk2_25_24_0_0.history pk2_25_24_0_0_seedTab pk2_25_24_0_0_seedRun]; decide +kernel
private def pk2_25_24_0_0_pointTab (i : ℕ) : Mass := ML588.getD i (fun _ => 0)
private theorem pk2_25_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_0_0.cutWeight 2) i k = pk2_25_24_0_0_pointTab i k := running_eq_table_fast 25 (pk2_25_24_0_0.cutWeight 2) pk2_25_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_24_0_0_pointLimit_eq : pk2_25_24_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_0_0.cutWeight 2) (fun _ => pk2_25_24_0_0.initialMass) pk2_25_24_0_0_pointTab pk2_25_24_0_0_pointRun]; decide +kernel
theorem pk2_25_24_0_0_valid : pk2_25_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_24_0_0 W196 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_24_0_0

section Prof_pk2_25_24_24_0
def pk2_25_24_24_0 : Profile := ⟨HS279, ML589, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_25_24_24_0_seedTab (i : ℕ) : Mass := ML590.getD i (fun _ => 0)
private theorem pk2_25_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_24_0.cutWeight 0) i k = pk2_25_24_24_0_seedTab i k := running_eq_table_fast 25 (pk2_25_24_24_0.cutWeight 0) pk2_25_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_24_24_0_seedLimit_eq : pk2_25_24_24_0.seedLimit = (1655838808362430781 / 1340430525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_24_0.cutWeight 0) pk2_25_24_24_0.history pk2_25_24_24_0_seedTab pk2_25_24_24_0_seedRun]; decide +kernel
private def pk2_25_24_24_0_pointTab (i : ℕ) : Mass := ML591.getD i (fun _ => 0)
private theorem pk2_25_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_24_0.cutWeight 2) i k = pk2_25_24_24_0_pointTab i k := running_eq_table_fast 25 (pk2_25_24_24_0.cutWeight 2) pk2_25_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_24_24_0_pointLimit_eq : pk2_25_24_24_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_24_0.cutWeight 2) (fun _ => pk2_25_24_24_0.initialMass) pk2_25_24_24_0_pointTab pk2_25_24_24_0_pointRun]; decide +kernel
theorem pk2_25_24_24_0_valid : pk2_25_24_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_24_24_0 W197 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_24_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_24_24_0

section Prof_pk2_25_24_8_0
def pk2_25_24_8_0 : Profile := ⟨HS280, ML592, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_25_24_8_0_seedTab (i : ℕ) : Mass := ML575.getD i (fun _ => 0)
private theorem pk2_25_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_8_0.cutWeight 0) i k = pk2_25_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_25_24_8_0.cutWeight 0) pk2_25_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_24_8_0_seedLimit_eq : pk2_25_24_8_0.seedLimit = (1655838808362430781 / 1340430525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_8_0.cutWeight 0) pk2_25_24_8_0.history pk2_25_24_8_0_seedTab pk2_25_24_8_0_seedRun]; decide +kernel
private def pk2_25_24_8_0_pointTab (i : ℕ) : Mass := ML576.getD i (fun _ => 0)
private theorem pk2_25_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_8_0.cutWeight 2) i k = pk2_25_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_25_24_8_0.cutWeight 2) pk2_25_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_24_8_0_pointLimit_eq : pk2_25_24_8_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_8_0.cutWeight 2) (fun _ => pk2_25_24_8_0.initialMass) pk2_25_24_8_0_pointTab pk2_25_24_8_0_pointRun]; decide +kernel
theorem pk2_25_24_8_0_valid : pk2_25_24_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_24_8_0 W192 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_24_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_24_8_0

section Prof_pk2_25_25_24_0
def pk2_25_25_24_0 : Profile := ⟨HS281, ML593, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_25_25_24_0_seedTab (i : ℕ) : Mass := ML590.getD i (fun _ => 0)
private theorem pk2_25_25_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_24_0.cutWeight 0) i k = pk2_25_25_24_0_seedTab i k := running_eq_table_fast 25 (pk2_25_25_24_0.cutWeight 0) pk2_25_25_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_25_24_0_seedLimit_eq : pk2_25_25_24_0.seedLimit = (1644205806987108881 / 1340430525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_24_0.cutWeight 0) pk2_25_25_24_0.history pk2_25_25_24_0_seedTab pk2_25_25_24_0_seedRun]; decide +kernel
private def pk2_25_25_24_0_pointTab (i : ℕ) : Mass := ML591.getD i (fun _ => 0)
private theorem pk2_25_25_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_24_0.cutWeight 2) i k = pk2_25_25_24_0_pointTab i k := running_eq_table_fast 25 (pk2_25_25_24_0.cutWeight 2) pk2_25_25_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_25_24_0_pointLimit_eq : pk2_25_25_24_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_24_0.cutWeight 2) (fun _ => pk2_25_25_24_0.initialMass) pk2_25_25_24_0_pointTab pk2_25_25_24_0_pointRun]; decide +kernel
theorem pk2_25_25_24_0_valid : pk2_25_25_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_25_24_0 W197 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_25_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_25_24_0

section Prof_pk2_25_25_8_0
def pk2_25_25_8_0 : Profile := ⟨HS282, ML594, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_25_25_8_0_seedTab (i : ℕ) : Mass := ML575.getD i (fun _ => 0)
private theorem pk2_25_25_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_8_0.cutWeight 0) i k = pk2_25_25_8_0_seedTab i k := running_eq_table_fast 25 (pk2_25_25_8_0.cutWeight 0) pk2_25_25_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_25_8_0_seedLimit_eq : pk2_25_25_8_0.seedLimit = (1644205806987108881 / 1340430525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_8_0.cutWeight 0) pk2_25_25_8_0.history pk2_25_25_8_0_seedTab pk2_25_25_8_0_seedRun]; decide +kernel
private def pk2_25_25_8_0_pointTab (i : ℕ) : Mass := ML576.getD i (fun _ => 0)
private theorem pk2_25_25_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_8_0.cutWeight 2) i k = pk2_25_25_8_0_pointTab i k := running_eq_table_fast 25 (pk2_25_25_8_0.cutWeight 2) pk2_25_25_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_25_8_0_pointLimit_eq : pk2_25_25_8_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_8_0.cutWeight 2) (fun _ => pk2_25_25_8_0.initialMass) pk2_25_25_8_0_pointTab pk2_25_25_8_0_pointRun]; decide +kernel
theorem pk2_25_25_8_0_valid : pk2_25_25_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_25_8_0 W192 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_25_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_25_8_0

section Prof_pk2_28_0_0_0
def pk2_28_0_0_0 : Profile := ⟨HS283, ML595, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_28_0_0_0_seedTab (i : ℕ) : Mass := ML596.getD i (fun _ => 0)
private theorem pk2_28_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_0_0_0.cutWeight 0) i k = pk2_28_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_0_0_0.cutWeight 0) pk2_28_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_0_0_0_seedLimit_eq : pk2_28_0_0_0.seedLimit = (2756669441643217367 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_0_0_0.cutWeight 0) pk2_28_0_0_0.history pk2_28_0_0_0_seedTab pk2_28_0_0_0_seedRun]; decide +kernel
private def pk2_28_0_0_0_pointTab (i : ℕ) : Mass := ML597.getD i (fun _ => 0)
private theorem pk2_28_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_0_0_0.cutWeight 2) i k = pk2_28_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_0_0_0.cutWeight 2) pk2_28_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_0_0_0_pointLimit_eq : pk2_28_0_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_0_0_0.cutWeight 2) (fun _ => pk2_28_0_0_0.initialMass) pk2_28_0_0_0_pointTab pk2_28_0_0_0_pointRun]; decide +kernel
theorem pk2_28_0_0_0_valid : pk2_28_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_0_0_0 W198 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_0_0_0

section Prof_pk2_28_12_0_0
def pk2_28_12_0_0 : Profile := ⟨HS284, ML598, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_28_12_0_0_seedTab (i : ℕ) : Mass := ML599.getD i (fun _ => 0)
private theorem pk2_28_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_0_0.cutWeight 0) i k = pk2_28_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_12_0_0.cutWeight 0) pk2_28_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_12_0_0_seedLimit_eq : pk2_28_12_0_0.seedLimit = (4090467047813645704 / 3761123625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_0_0.cutWeight 0) pk2_28_12_0_0.history pk2_28_12_0_0_seedTab pk2_28_12_0_0_seedRun]; decide +kernel
private def pk2_28_12_0_0_pointTab (i : ℕ) : Mass := ML600.getD i (fun _ => 0)
private theorem pk2_28_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_0_0.cutWeight 2) i k = pk2_28_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_12_0_0.cutWeight 2) pk2_28_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_12_0_0_pointLimit_eq : pk2_28_12_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_0_0.cutWeight 2) (fun _ => pk2_28_12_0_0.initialMass) pk2_28_12_0_0_pointTab pk2_28_12_0_0_pointRun]; decide +kernel
theorem pk2_28_12_0_0_valid : pk2_28_12_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_12_0_0 W199 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_12_0_0

section Prof_pk2_28_12_12_0
def pk2_28_12_12_0 : Profile := ⟨HS285, ML601, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_28_12_12_0_seedTab (i : ℕ) : Mass := ML602.getD i (fun _ => 0)
private theorem pk2_28_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_12_0.cutWeight 0) i k = pk2_28_12_12_0_seedTab i k := running_eq_table_fast 25 (pk2_28_12_12_0.cutWeight 0) pk2_28_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_12_12_0_seedLimit_eq : pk2_28_12_12_0.seedLimit = (316178995098665267 / 322382025 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_12_0.cutWeight 0) pk2_28_12_12_0.history pk2_28_12_12_0_seedTab pk2_28_12_12_0_seedRun]; decide +kernel
private def pk2_28_12_12_0_pointTab (i : ℕ) : Mass := ML603.getD i (fun _ => 0)
private theorem pk2_28_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_12_0.cutWeight 2) i k = pk2_28_12_12_0_pointTab i k := running_eq_table_fast 25 (pk2_28_12_12_0.cutWeight 2) pk2_28_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_12_12_0_pointLimit_eq : pk2_28_12_12_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_12_0.cutWeight 2) (fun _ => pk2_28_12_12_0.initialMass) pk2_28_12_12_0_pointTab pk2_28_12_12_0_pointRun]; decide +kernel
theorem pk2_28_12_12_0_valid : pk2_28_12_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_12_12_0 W200 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_12_12_0

section Prof_pk2_28_16_0_0
def pk2_28_16_0_0 : Profile := ⟨HS286, ML604, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_28_16_0_0_seedTab (i : ℕ) : Mass := ML605.getD i (fun _ => 0)
private theorem pk2_28_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_16_0_0.cutWeight 0) i k = pk2_28_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_16_0_0.cutWeight 0) pk2_28_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_16_0_0_seedLimit_eq : pk2_28_16_0_0.seedLimit = (2756669441643217367 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_16_0_0.cutWeight 0) pk2_28_16_0_0.history pk2_28_16_0_0_seedTab pk2_28_16_0_0_seedRun]; decide +kernel
private def pk2_28_16_0_0_pointTab (i : ℕ) : Mass := ML606.getD i (fun _ => 0)
private theorem pk2_28_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_16_0_0.cutWeight 2) i k = pk2_28_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_16_0_0.cutWeight 2) pk2_28_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_16_0_0_pointLimit_eq : pk2_28_16_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_16_0_0.cutWeight 2) (fun _ => pk2_28_16_0_0.initialMass) pk2_28_16_0_0_pointTab pk2_28_16_0_0_pointRun]; decide +kernel
theorem pk2_28_16_0_0_valid : pk2_28_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_16_0_0 W201 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_16_0_0

section Prof_pk2_28_20_20_0
def pk2_28_20_20_0 : Profile := ⟨HS287, ML607, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_28_20_20_0_seedTab (i : ℕ) : Mass := ML608.getD i (fun _ => 0)
private theorem pk2_28_20_20_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_20_0.cutWeight 0) i k = pk2_28_20_20_0_seedTab i k := running_eq_table_fast 25 (pk2_28_20_20_0.cutWeight 0) pk2_28_20_20_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_20_20_0_seedLimit_eq : pk2_28_20_20_0.seedLimit = (478106072406304144 / 465662925 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_20_0.cutWeight 0) pk2_28_20_20_0.history pk2_28_20_20_0_seedTab pk2_28_20_20_0_seedRun]; decide +kernel
private def pk2_28_20_20_0_pointTab (i : ℕ) : Mass := ML609.getD i (fun _ => 0)
private theorem pk2_28_20_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_20_0.cutWeight 2) i k = pk2_28_20_20_0_pointTab i k := running_eq_table_fast 25 (pk2_28_20_20_0.cutWeight 2) pk2_28_20_20_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_20_20_0_pointLimit_eq : pk2_28_20_20_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_20_0.cutWeight 2) (fun _ => pk2_28_20_20_0.initialMass) pk2_28_20_20_0_pointTab pk2_28_20_20_0_pointRun]; decide +kernel
theorem pk2_28_20_20_0_valid : pk2_28_20_20_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_20_20_0 W202 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_20_20_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_20_20_0

section Prof_pk2_28_20_4_0
def pk2_28_20_4_0 : Profile := ⟨HS288, ML610, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_28_20_4_0_seedTab (i : ℕ) : Mass := ML611.getD i (fun _ => 0)
private theorem pk2_28_20_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_4_0.cutWeight 0) i k = pk2_28_20_4_0_seedTab i k := running_eq_table_fast 25 (pk2_28_20_4_0.cutWeight 0) pk2_28_20_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_20_4_0_seedLimit_eq : pk2_28_20_4_0.seedLimit = (478106072406304144 / 465662925 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_4_0.cutWeight 0) pk2_28_20_4_0.history pk2_28_20_4_0_seedTab pk2_28_20_4_0_seedRun]; decide +kernel
private def pk2_28_20_4_0_pointTab (i : ℕ) : Mass := ML612.getD i (fun _ => 0)
private theorem pk2_28_20_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_4_0.cutWeight 2) i k = pk2_28_20_4_0_pointTab i k := running_eq_table_fast 25 (pk2_28_20_4_0.cutWeight 2) pk2_28_20_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_20_4_0_pointLimit_eq : pk2_28_20_4_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_4_0.cutWeight 2) (fun _ => pk2_28_20_4_0.initialMass) pk2_28_20_4_0_pointTab pk2_28_20_4_0_pointRun]; decide +kernel
theorem pk2_28_20_4_0_valid : pk2_28_20_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_20_4_0 W203 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_20_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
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
def pk2_28_24_0_0 : Profile := ⟨HS289, ML613, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_28_24_0_0_seedTab (i : ℕ) : Mass := ML614.getD i (fun _ => 0)
private theorem pk2_28_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_0_0.cutWeight 0) i k = pk2_28_24_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_24_0_0.cutWeight 0) pk2_28_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_24_0_0_seedLimit_eq : pk2_28_24_0_0.seedLimit = (56793156792683416957 / 48894607125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_0_0.cutWeight 0) pk2_28_24_0_0.history pk2_28_24_0_0_seedTab pk2_28_24_0_0_seedRun]; decide +kernel
private def pk2_28_24_0_0_pointTab (i : ℕ) : Mass := ML615.getD i (fun _ => 0)
private theorem pk2_28_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_0_0.cutWeight 2) i k = pk2_28_24_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_24_0_0.cutWeight 2) pk2_28_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_24_0_0_pointLimit_eq : pk2_28_24_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_0_0.cutWeight 2) (fun _ => pk2_28_24_0_0.initialMass) pk2_28_24_0_0_pointTab pk2_28_24_0_0_pointRun]; decide +kernel
theorem pk2_28_24_0_0_valid : pk2_28_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_24_0_0 W204 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_24_0_0

section Prof_pk2_28_24_24_0
def pk2_28_24_24_0 : Profile := ⟨HS290, ML616, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_28_24_24_0_seedTab (i : ℕ) : Mass := ML617.getD i (fun _ => 0)
private theorem pk2_28_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_24_0.cutWeight 0) i k = pk2_28_24_24_0_seedTab i k := running_eq_table_fast 25 (pk2_28_24_24_0.cutWeight 0) pk2_28_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_24_24_0_seedLimit_eq : pk2_28_24_24_0.seedLimit = (7940115126583520726 / 6984943875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_24_0.cutWeight 0) pk2_28_24_24_0.history pk2_28_24_24_0_seedTab pk2_28_24_24_0_seedRun]; decide +kernel
private def pk2_28_24_24_0_pointTab (i : ℕ) : Mass := ML618.getD i (fun _ => 0)
private theorem pk2_28_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_24_0.cutWeight 2) i k = pk2_28_24_24_0_pointTab i k := running_eq_table_fast 25 (pk2_28_24_24_0.cutWeight 2) pk2_28_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_24_24_0_pointLimit_eq : pk2_28_24_24_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_24_0.cutWeight 2) (fun _ => pk2_28_24_24_0.initialMass) pk2_28_24_24_0_pointTab pk2_28_24_24_0_pointRun]; decide +kernel
theorem pk2_28_24_24_0_valid : pk2_28_24_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_24_24_0 W205 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_24_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_24_24_0

section Prof_pk2_28_24_8_0
def pk2_28_24_8_0 : Profile := ⟨HS291, ML619, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_28_24_8_0_seedTab (i : ℕ) : Mass := ML620.getD i (fun _ => 0)
private theorem pk2_28_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_8_0.cutWeight 0) i k = pk2_28_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_28_24_8_0.cutWeight 0) pk2_28_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_24_8_0_seedLimit_eq : pk2_28_24_8_0.seedLimit = (23820782012246862178 / 20954831625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_8_0.cutWeight 0) pk2_28_24_8_0.history pk2_28_24_8_0_seedTab pk2_28_24_8_0_seedRun]; decide +kernel
private def pk2_28_24_8_0_pointTab (i : ℕ) : Mass := ML621.getD i (fun _ => 0)
private theorem pk2_28_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_8_0.cutWeight 2) i k = pk2_28_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_28_24_8_0.cutWeight 2) pk2_28_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_24_8_0_pointLimit_eq : pk2_28_24_8_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_8_0.cutWeight 2) (fun _ => pk2_28_24_8_0.initialMass) pk2_28_24_8_0_pointTab pk2_28_24_8_0_pointRun]; decide +kernel
theorem pk2_28_24_8_0_valid : pk2_28_24_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_24_8_0 W206 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_24_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_24_8_0

section Prof_pk2_28_28_12_0
def pk2_28_28_12_0 : Profile := ⟨HS292, ML622, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_28_28_12_0_seedTab (i : ℕ) : Mass := ML623.getD i (fun _ => 0)
private theorem pk2_28_28_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_12_0.cutWeight 0) i k = pk2_28_28_12_0_seedTab i k := running_eq_table_fast 25 (pk2_28_28_12_0.cutWeight 0) pk2_28_28_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_28_12_0_seedLimit_eq : pk2_28_28_12_0.seedLimit = (315777389165255267 / 322382025 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_12_0.cutWeight 0) pk2_28_28_12_0.history pk2_28_28_12_0_seedTab pk2_28_28_12_0_seedRun]; decide +kernel
private def pk2_28_28_12_0_pointTab (i : ℕ) : Mass := ML624.getD i (fun _ => 0)
private theorem pk2_28_28_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_12_0.cutWeight 2) i k = pk2_28_28_12_0_pointTab i k := running_eq_table_fast 25 (pk2_28_28_12_0.cutWeight 2) pk2_28_28_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_28_12_0_pointLimit_eq : pk2_28_28_12_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_12_0.cutWeight 2) (fun _ => pk2_28_28_12_0.initialMass) pk2_28_28_12_0_pointTab pk2_28_28_12_0_pointRun]; decide +kernel
theorem pk2_28_28_12_0_valid : pk2_28_28_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_28_12_0 W207 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_28_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_28_12_0

section Prof_pk2_28_28_24_0
def pk2_28_28_24_0 : Profile := ⟨HS293, ML625, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_28_28_24_0_seedTab (i : ℕ) : Mass := ML626.getD i (fun _ => 0)
private theorem pk2_28_28_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_24_0.cutWeight 0) i k = pk2_28_28_24_0_seedTab i k := running_eq_table_fast 25 (pk2_28_28_24_0.cutWeight 0) pk2_28_28_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_28_24_0_seedLimit_eq : pk2_28_28_24_0.seedLimit = (571029897966798047 / 537303375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_24_0.cutWeight 0) pk2_28_28_24_0.history pk2_28_28_24_0_seedTab pk2_28_28_24_0_seedRun]; decide +kernel
private def pk2_28_28_24_0_pointTab (i : ℕ) : Mass := ML627.getD i (fun _ => 0)
private theorem pk2_28_28_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_24_0.cutWeight 2) i k = pk2_28_28_24_0_pointTab i k := running_eq_table_fast 25 (pk2_28_28_24_0.cutWeight 2) pk2_28_28_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_28_24_0_pointLimit_eq : pk2_28_28_24_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_24_0.cutWeight 2) (fun _ => pk2_28_28_24_0.initialMass) pk2_28_28_24_0_pointTab pk2_28_28_24_0_pointRun]; decide +kernel
theorem pk2_28_28_24_0_valid : pk2_28_28_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_28_24_0 W208 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_28_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_28_24_0

section Prof_pk2_28_28_28_0
def pk2_28_28_28_0 : Profile := ⟨HS294, ML628, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_28_28_28_0_seedTab (i : ℕ) : Mass := ML629.getD i (fun _ => 0)
private theorem pk2_28_28_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_28_0.cutWeight 0) i k = pk2_28_28_28_0_seedTab i k := running_eq_table_fast 25 (pk2_28_28_28_0.cutWeight 0) pk2_28_28_28_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_28_28_0_seedLimit_eq : pk2_28_28_28_0.seedLimit = (105256890580745089 / 107460675 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_28_0.cutWeight 0) pk2_28_28_28_0.history pk2_28_28_28_0_seedTab pk2_28_28_28_0_seedRun]; decide +kernel
private def pk2_28_28_28_0_pointTab (i : ℕ) : Mass := ML630.getD i (fun _ => 0)
private theorem pk2_28_28_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_28_0.cutWeight 2) i k = pk2_28_28_28_0_pointTab i k := running_eq_table_fast 25 (pk2_28_28_28_0.cutWeight 2) pk2_28_28_28_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_28_28_0_pointLimit_eq : pk2_28_28_28_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_28_0.cutWeight 2) (fun _ => pk2_28_28_28_0.initialMass) pk2_28_28_28_0_pointTab pk2_28_28_28_0_pointRun]; decide +kernel
theorem pk2_28_28_28_0_valid : pk2_28_28_28_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_28_28_0 W209 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_28_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_28_28_0

section Prof_pk2_28_8_0_0
def pk2_28_8_0_0 : Profile := ⟨HS295, ML631, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_28_8_0_0_seedTab (i : ℕ) : Mass := ML632.getD i (fun _ => 0)
private theorem pk2_28_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_0_0.cutWeight 0) i k = pk2_28_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_8_0_0.cutWeight 0) pk2_28_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_8_0_0_seedLimit_eq : pk2_28_8_0_0.seedLimit = (56793156792683416957 / 48894607125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_0_0.cutWeight 0) pk2_28_8_0_0.history pk2_28_8_0_0_seedTab pk2_28_8_0_0_seedRun]; decide +kernel
private def pk2_28_8_0_0_pointTab (i : ℕ) : Mass := ML633.getD i (fun _ => 0)
private theorem pk2_28_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_0_0.cutWeight 2) i k = pk2_28_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_8_0_0.cutWeight 2) pk2_28_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_8_0_0_pointLimit_eq : pk2_28_8_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_0_0.cutWeight 2) (fun _ => pk2_28_8_0_0.initialMass) pk2_28_8_0_0_pointTab pk2_28_8_0_0_pointRun]; decide +kernel
theorem pk2_28_8_0_0_valid : pk2_28_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_8_0_0 W210 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_8_0_0

section Prof_pk2_28_8_8_0
def pk2_28_8_8_0 : Profile := ⟨HS296, ML634, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_28_8_8_0_seedTab (i : ℕ) : Mass := ML635.getD i (fun _ => 0)
private theorem pk2_28_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_8_0.cutWeight 0) i k = pk2_28_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_28_8_8_0.cutWeight 0) pk2_28_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_8_8_0_seedLimit_eq : pk2_28_8_8_0.seedLimit = (23846886397918512178 / 20954831625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_8_0.cutWeight 0) pk2_28_8_8_0.history pk2_28_8_8_0_seedTab pk2_28_8_8_0_seedRun]; decide +kernel
private def pk2_28_8_8_0_pointTab (i : ℕ) : Mass := ML636.getD i (fun _ => 0)
private theorem pk2_28_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_8_0.cutWeight 2) i k = pk2_28_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_28_8_8_0.cutWeight 2) pk2_28_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_8_8_0_pointLimit_eq : pk2_28_8_8_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_8_0.cutWeight 2) (fun _ => pk2_28_8_8_0.initialMass) pk2_28_8_8_0_pointTab pk2_28_8_8_0_pointRun]; decide +kernel
theorem pk2_28_8_8_0_valid : pk2_28_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_8_8_0 W211 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_8_8_0

section Prof_pk2_29_0_0_0
def pk2_29_0_0_0 : Profile := ⟨HS297, ML637, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_0_0_0_seedTab (i : ℕ) : Mass := ML596.getD i (fun _ => 0)
private theorem pk2_29_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_0_0_0.cutWeight 0) i k = pk2_29_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_0_0_0.cutWeight 0) pk2_29_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_0_0_0_seedLimit_eq : pk2_29_0_0_0.seedLimit = (2731566140091752867 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_0_0_0.cutWeight 0) pk2_29_0_0_0.history pk2_29_0_0_0_seedTab pk2_29_0_0_0_seedRun]; decide +kernel
private def pk2_29_0_0_0_pointTab (i : ℕ) : Mass := ML597.getD i (fun _ => 0)
private theorem pk2_29_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_0_0_0.cutWeight 2) i k = pk2_29_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_0_0_0.cutWeight 2) pk2_29_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_0_0_0_pointLimit_eq : pk2_29_0_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_0_0_0.cutWeight 2) (fun _ => pk2_29_0_0_0.initialMass) pk2_29_0_0_0_pointTab pk2_29_0_0_0_pointRun]; decide +kernel
theorem pk2_29_0_0_0_valid : pk2_29_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_0_0_0 W212 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_0_0_0

section Prof_pk2_29_12_0_0
def pk2_29_12_0_0 : Profile := ⟨HS298, ML638, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_12_0_0_seedTab (i : ℕ) : Mass := ML599.getD i (fun _ => 0)
private theorem pk2_29_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_0_0.cutWeight 0) i k = pk2_29_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_12_0_0.cutWeight 0) pk2_29_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_12_0_0_seedLimit_eq : pk2_29_12_0_0.seedLimit = (4049915560692049204 / 3761123625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_0_0.cutWeight 0) pk2_29_12_0_0.history pk2_29_12_0_0_seedTab pk2_29_12_0_0_seedRun]; decide +kernel
private def pk2_29_12_0_0_pointTab (i : ℕ) : Mass := ML600.getD i (fun _ => 0)
private theorem pk2_29_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_0_0.cutWeight 2) i k = pk2_29_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_12_0_0.cutWeight 2) pk2_29_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_12_0_0_pointLimit_eq : pk2_29_12_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_0_0.cutWeight 2) (fun _ => pk2_29_12_0_0.initialMass) pk2_29_12_0_0_pointTab pk2_29_12_0_0_pointRun]; decide +kernel
theorem pk2_29_12_0_0_valid : pk2_29_12_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_12_0_0 W199 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_12_0_0

section Prof_pk2_29_12_4_0
def pk2_29_12_4_0 : Profile := ⟨HS299, ML639, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_12_4_0_seedTab (i : ℕ) : Mass := ML640.getD i (fun _ => 0)
private theorem pk2_29_12_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_4_0.cutWeight 0) i k = pk2_29_12_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_12_4_0.cutWeight 0) pk2_29_12_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_12_4_0_seedLimit_eq : pk2_29_12_4_0.seedLimit = (747339489050108198 / 752224725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_4_0.cutWeight 0) pk2_29_12_4_0.history pk2_29_12_4_0_seedTab pk2_29_12_4_0_seedRun]; decide +kernel
private def pk2_29_12_4_0_pointTab (i : ℕ) : Mass := ML641.getD i (fun _ => 0)
private theorem pk2_29_12_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_4_0.cutWeight 2) i k = pk2_29_12_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_12_4_0.cutWeight 2) pk2_29_12_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_12_4_0_pointLimit_eq : pk2_29_12_4_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_4_0.cutWeight 2) (fun _ => pk2_29_12_4_0.initialMass) pk2_29_12_4_0_pointTab pk2_29_12_4_0_pointRun]; decide +kernel
theorem pk2_29_12_4_0_valid : pk2_29_12_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_12_4_0 W213 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_12_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_12_4_0

section Prof_pk2_29_12_8_0
def pk2_29_12_8_0 : Profile := ⟨HS300, ML642, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_12_8_0_seedTab (i : ℕ) : Mass := ML643.getD i (fun _ => 0)
private theorem pk2_29_12_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_8_0.cutWeight 0) i k = pk2_29_12_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_12_8_0.cutWeight 0) pk2_29_12_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_12_8_0_seedLimit_eq : pk2_29_12_8_0.seedLimit = (1697752101916145641 / 1611910125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_8_0.cutWeight 0) pk2_29_12_8_0.history pk2_29_12_8_0_seedTab pk2_29_12_8_0_seedRun]; decide +kernel
private def pk2_29_12_8_0_pointTab (i : ℕ) : Mass := ML644.getD i (fun _ => 0)
private theorem pk2_29_12_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_8_0.cutWeight 2) i k = pk2_29_12_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_12_8_0.cutWeight 2) pk2_29_12_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_12_8_0_pointLimit_eq : pk2_29_12_8_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_8_0.cutWeight 2) (fun _ => pk2_29_12_8_0.initialMass) pk2_29_12_8_0_pointTab pk2_29_12_8_0_pointRun]; decide +kernel
theorem pk2_29_12_8_0_valid : pk2_29_12_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_12_8_0 W214 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_12_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_12_8_0

section Prof_pk2_29_13_12_0
def pk2_29_13_12_0 : Profile := ⟨HS301, ML645, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_13_12_0_seedTab (i : ℕ) : Mass := ML602.getD i (fun _ => 0)
private theorem pk2_29_13_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_12_0.cutWeight 0) i k = pk2_29_13_12_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_12_0.cutWeight 0) pk2_29_13_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_12_0_seedLimit_eq : pk2_29_13_12_0.seedLimit = (309905342888029667 / 322382025 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_12_0.cutWeight 0) pk2_29_13_12_0.history pk2_29_13_12_0_seedTab pk2_29_13_12_0_seedRun]; decide +kernel
private def pk2_29_13_12_0_pointTab (i : ℕ) : Mass := ML603.getD i (fun _ => 0)
private theorem pk2_29_13_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_12_0.cutWeight 2) i k = pk2_29_13_12_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_12_0.cutWeight 2) pk2_29_13_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_12_0_pointLimit_eq : pk2_29_13_12_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_12_0.cutWeight 2) (fun _ => pk2_29_13_12_0.initialMass) pk2_29_13_12_0_pointTab pk2_29_13_12_0_pointRun]; decide +kernel
theorem pk2_29_13_12_0_valid : pk2_29_13_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_13_12_0 W215 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_13_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_13_12_0

section Prof_pk2_29_13_13_0
def pk2_29_13_13_0 : Profile := ⟨HS302, ML646, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_13_13_0_seedTab (i : ℕ) : Mass := ML602.getD i (fun _ => 0)
private theorem pk2_29_13_13_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_13_0.cutWeight 0) i k = pk2_29_13_13_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_13_0.cutWeight 0) pk2_29_13_13_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_13_0_seedLimit_eq : pk2_29_13_13_0.seedLimit = (307990463294047067 / 322382025 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_13_0.cutWeight 0) pk2_29_13_13_0.history pk2_29_13_13_0_seedTab pk2_29_13_13_0_seedRun]; decide +kernel
private def pk2_29_13_13_0_pointTab (i : ℕ) : Mass := ML603.getD i (fun _ => 0)
private theorem pk2_29_13_13_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_13_0.cutWeight 2) i k = pk2_29_13_13_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_13_0.cutWeight 2) pk2_29_13_13_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_13_0_pointLimit_eq : pk2_29_13_13_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_13_0.cutWeight 2) (fun _ => pk2_29_13_13_0.initialMass) pk2_29_13_13_0_pointTab pk2_29_13_13_0_pointRun]; decide +kernel
theorem pk2_29_13_13_0_valid : pk2_29_13_13_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_13_13_0 W215 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_13_13_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_13_13_0

section Prof_pk2_29_13_5_0
def pk2_29_13_5_0 : Profile := ⟨HS303, ML647, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_13_5_0_seedTab (i : ℕ) : Mass := ML640.getD i (fun _ => 0)
private theorem pk2_29_13_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_5_0.cutWeight 0) i k = pk2_29_13_5_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_5_0.cutWeight 0) pk2_29_13_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_5_0_seedLimit_eq : pk2_29_13_5_0.seedLimit = (736343212263651698 / 752224725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_5_0.cutWeight 0) pk2_29_13_5_0.history pk2_29_13_5_0_seedTab pk2_29_13_5_0_seedRun]; decide +kernel
private def pk2_29_13_5_0_pointTab (i : ℕ) : Mass := ML641.getD i (fun _ => 0)
private theorem pk2_29_13_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_5_0.cutWeight 2) i k = pk2_29_13_5_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_5_0.cutWeight 2) pk2_29_13_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_5_0_pointLimit_eq : pk2_29_13_5_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_5_0.cutWeight 2) (fun _ => pk2_29_13_5_0.initialMass) pk2_29_13_5_0_pointTab pk2_29_13_5_0_pointRun]; decide +kernel
theorem pk2_29_13_5_0_valid : pk2_29_13_5_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_13_5_0 W216 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_13_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_13_5_0

section Prof_pk2_29_13_8_0
def pk2_29_13_8_0 : Profile := ⟨HS304, ML648, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_13_8_0_seedTab (i : ℕ) : Mass := ML643.getD i (fun _ => 0)
private theorem pk2_29_13_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_8_0.cutWeight 0) i k = pk2_29_13_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_8_0.cutWeight 0) pk2_29_13_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_8_0_seedLimit_eq : pk2_29_13_8_0.seedLimit = (1683763049629366141 / 1611910125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_8_0.cutWeight 0) pk2_29_13_8_0.history pk2_29_13_8_0_seedTab pk2_29_13_8_0_seedRun]; decide +kernel
private def pk2_29_13_8_0_pointTab (i : ℕ) : Mass := ML644.getD i (fun _ => 0)
private theorem pk2_29_13_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_8_0.cutWeight 2) i k = pk2_29_13_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_8_0.cutWeight 2) pk2_29_13_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_8_0_pointLimit_eq : pk2_29_13_8_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_8_0.cutWeight 2) (fun _ => pk2_29_13_8_0.initialMass) pk2_29_13_8_0_pointTab pk2_29_13_8_0_pointRun]; decide +kernel
theorem pk2_29_13_8_0_valid : pk2_29_13_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_13_8_0 W214 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_13_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_13_8_0

section Prof_pk2_29_16_0_0
def pk2_29_16_0_0 : Profile := ⟨HS305, ML649, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_16_0_0_seedTab (i : ℕ) : Mass := ML605.getD i (fun _ => 0)
private theorem pk2_29_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_0_0.cutWeight 0) i k = pk2_29_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_16_0_0.cutWeight 0) pk2_29_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_16_0_0_seedLimit_eq : pk2_29_16_0_0.seedLimit = (2731566140091752867 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_0_0.cutWeight 0) pk2_29_16_0_0.history pk2_29_16_0_0_seedTab pk2_29_16_0_0_seedRun]; decide +kernel
private def pk2_29_16_0_0_pointTab (i : ℕ) : Mass := ML606.getD i (fun _ => 0)
private theorem pk2_29_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_0_0.cutWeight 2) i k = pk2_29_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_16_0_0.cutWeight 2) pk2_29_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_16_0_0_pointLimit_eq : pk2_29_16_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_0_0.cutWeight 2) (fun _ => pk2_29_16_0_0.initialMass) pk2_29_16_0_0_pointTab pk2_29_16_0_0_pointRun]; decide +kernel
theorem pk2_29_16_0_0_valid : pk2_29_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_16_0_0 W217 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_16_0_0

section Prof_pk2_29_16_16_0
def pk2_29_16_16_0 : Profile := ⟨HS306, ML650, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_16_16_0_seedTab (i : ℕ) : Mass := ML651.getD i (fun _ => 0)
private theorem pk2_29_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_16_0.cutWeight 0) i k = pk2_29_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_16_16_0.cutWeight 0) pk2_29_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_16_16_0_seedLimit_eq : pk2_29_16_16_0.seedLimit = (2731566140091752867 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_16_0.cutWeight 0) pk2_29_16_16_0.history pk2_29_16_16_0_seedTab pk2_29_16_16_0_seedRun]; decide +kernel
private def pk2_29_16_16_0_pointTab (i : ℕ) : Mass := ML652.getD i (fun _ => 0)
private theorem pk2_29_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_16_0.cutWeight 2) i k = pk2_29_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_16_16_0.cutWeight 2) pk2_29_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_16_16_0_pointLimit_eq : pk2_29_16_16_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_16_0.cutWeight 2) (fun _ => pk2_29_16_16_0.initialMass) pk2_29_16_16_0_pointTab pk2_29_16_16_0_pointRun]; decide +kernel
theorem pk2_29_16_16_0_valid : pk2_29_16_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_16_16_0 W218 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_16_16_0

section Prof_pk2_29_17_0_0
def pk2_29_17_0_0 : Profile := ⟨HS307, ML653, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_17_0_0_seedTab (i : ℕ) : Mass := ML605.getD i (fun _ => 0)
private theorem pk2_29_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_0_0.cutWeight 0) i k = pk2_29_17_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_17_0_0.cutWeight 0) pk2_29_17_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_17_0_0_seedLimit_eq : pk2_29_17_0_0.seedLimit = (2711359731233071367 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_0_0.cutWeight 0) pk2_29_17_0_0.history pk2_29_17_0_0_seedTab pk2_29_17_0_0_seedRun]; decide +kernel
private def pk2_29_17_0_0_pointTab (i : ℕ) : Mass := ML606.getD i (fun _ => 0)
private theorem pk2_29_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_0_0.cutWeight 2) i k = pk2_29_17_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_17_0_0.cutWeight 2) pk2_29_17_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_17_0_0_pointLimit_eq : pk2_29_17_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_0_0.cutWeight 2) (fun _ => pk2_29_17_0_0.initialMass) pk2_29_17_0_0_pointTab pk2_29_17_0_0_pointRun]; decide +kernel
theorem pk2_29_17_0_0_valid : pk2_29_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_17_0_0 W217 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_17_0_0

section Prof_pk2_29_17_16_0
def pk2_29_17_16_0 : Profile := ⟨HS308, ML654, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_17_16_0_seedTab (i : ℕ) : Mass := ML651.getD i (fun _ => 0)
private theorem pk2_29_17_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_16_0.cutWeight 0) i k = pk2_29_17_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_17_16_0.cutWeight 0) pk2_29_17_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_17_16_0_seedLimit_eq : pk2_29_17_16_0.seedLimit = (2711359731233071367 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_16_0.cutWeight 0) pk2_29_17_16_0.history pk2_29_17_16_0_seedTab pk2_29_17_16_0_seedRun]; decide +kernel
private def pk2_29_17_16_0_pointTab (i : ℕ) : Mass := ML652.getD i (fun _ => 0)
private theorem pk2_29_17_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_16_0.cutWeight 2) i k = pk2_29_17_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_17_16_0.cutWeight 2) pk2_29_17_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_17_16_0_pointLimit_eq : pk2_29_17_16_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_16_0.cutWeight 2) (fun _ => pk2_29_17_16_0.initialMass) pk2_29_17_16_0_pointTab pk2_29_17_16_0_pointRun]; decide +kernel
theorem pk2_29_17_16_0_valid : pk2_29_17_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_17_16_0 W218 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_17_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_17_16_0

section Prof_pk2_29_17_1_0
def pk2_29_17_1_0 : Profile := ⟨HS309, ML655, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_17_1_0_seedTab (i : ℕ) : Mass := ML605.getD i (fun _ => 0)
private theorem pk2_29_17_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_1_0.cutWeight 0) i k = pk2_29_17_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_17_1_0.cutWeight 0) pk2_29_17_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_17_1_0_seedLimit_eq : pk2_29_17_1_0.seedLimit = (2697530045276530367 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_1_0.cutWeight 0) pk2_29_17_1_0.history pk2_29_17_1_0_seedTab pk2_29_17_1_0_seedRun]; decide +kernel
private def pk2_29_17_1_0_pointTab (i : ℕ) : Mass := ML606.getD i (fun _ => 0)
private theorem pk2_29_17_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_1_0.cutWeight 2) i k = pk2_29_17_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_17_1_0.cutWeight 2) pk2_29_17_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_17_1_0_pointLimit_eq : pk2_29_17_1_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_1_0.cutWeight 2) (fun _ => pk2_29_17_1_0.initialMass) pk2_29_17_1_0_pointTab pk2_29_17_1_0_pointRun]; decide +kernel
theorem pk2_29_17_1_0_valid : pk2_29_17_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_17_1_0 W217 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_17_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_17_1_0

section Prof_pk2_29_1_0_0
def pk2_29_1_0_0 : Profile := ⟨HS310, ML656, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_1_0_0_seedTab (i : ℕ) : Mass := ML596.getD i (fun _ => 0)
private theorem pk2_29_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_0_0.cutWeight 0) i k = pk2_29_1_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_1_0_0.cutWeight 0) pk2_29_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_1_0_0_seedLimit_eq : pk2_29_1_0_0.seedLimit = (2711359731233071367 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_0_0.cutWeight 0) pk2_29_1_0_0.history pk2_29_1_0_0_seedTab pk2_29_1_0_0_seedRun]; decide +kernel
private def pk2_29_1_0_0_pointTab (i : ℕ) : Mass := ML597.getD i (fun _ => 0)
private theorem pk2_29_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_0_0.cutWeight 2) i k = pk2_29_1_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_1_0_0.cutWeight 2) pk2_29_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_1_0_0_pointLimit_eq : pk2_29_1_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_0_0.cutWeight 2) (fun _ => pk2_29_1_0_0.initialMass) pk2_29_1_0_0_pointTab pk2_29_1_0_0_pointRun]; decide +kernel
theorem pk2_29_1_0_0_valid : pk2_29_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_1_0_0 W212 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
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

namespace pk2_21_20_20_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1440547205070,172137048447,4868357629,75705570],
![0,0,0,0],
![0,0,0,0],
![0,0,0,3073361687],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,282919791312,63331685012,0],
![3366518834071,0,0,0],
![39008767789398,0,0,0],
![0,1143804488117,58565066490,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1152244798853,102885652898,22331298674,518290292]
  | some i => match i.val with
    | 1 => ![449053905250,127758364262,17821178817,402136946]
    | 3 => ![414342934615,117992584035,20030935211,437540770]
    | 4 => ![414342934615,127758364262,17821178817,437540770]
    | 5 => ![1000807980497,98113780003,17940799168,600965898]
    | 7 => ![1081310304053,100401237005,18635356474,552725181]
    | 9 => ![983171056192,97612140173,18647298317,611534937]
    | 10 => ![1081437156472,100404837063,18637543444,552648462]
    | 12 => ![948993046508,97612140173,18049974847,635689198]
    | 13 => ![1112967323689,101503427382,20138725687,537243903]
    | 15 => ![2223860380174,98769005490,17821178817,587144088]
    | 16 => ![3209981618830,153935903902,37924509264,361476156]
    | 17 => ![1886357398725,99080827571,17834654484,586574161]
    | 18 => ![1762819354146,105070869658,21003009251,491303348]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127736830467,17817205196,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 140003027, 140003027, 116909744, 63859711, 63859711, 63859711, 140003027, 63859711, 63859711, 63859711, 140003027, 63859711, 52230518, 95541006, 95541011, 132401847, 160586905],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 2775550, 2775550, 3356756, 6314097, 6314097, 6314097, 2775550, 6314097, 6314097, 6314097, 2775550, 6314097, 7760522, 4151335, 4151335, 2942546, 2395757]⟩,
⟨67524,117972636635,20026602628,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 153638069, 153638069, 128295707, 62812913, 62812913, 62812913, 153638069, 62812913, 62812913, 62812913, 153638069, 62812913, 51374348, 95541006, 97995318, 132298554, 160586905],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 2511527, 2511527, 3037820, 6421612, 6421612, 6421612, 2511527, 6421612, 6421612, 6421612, 2511527, 6421612, 7895483, 4151335, 4047538, 2944815, 2395757]⟩,
⟨67524,127736830467,17817205196,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 140003027, 140003027, 116909744, 62812913, 62812913, 62812913, 140003027, 62812913, 62812913, 62812913, 140003027, 62812913, 51374348, 95541006, 95541011, 132298554, 160586905],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 2775550, 2775550, 3356756, 6421612, 6421612, 6421612, 2775550, 6421612, 6421612, 6421612, 2775550, 6421612, 7895483, 4151335, 4151335, 2944815, 2395757]⟩,
⟨52162,98097061799,17936862593,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 140741131, 140741131, 117526099, 73625259, 73625259, 73625259, 140741131, 73625259, 73625259, 73625259, 140741131, 69938771, 60217708, 95673865, 95673869, 133365465, 160719764],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 2759334, 2759334, 3339491, 5449129, 5449129, 5449129, 2759334, 5449129, 5449129, 5449129, 2759334, 5742721, 6707639, 4145716, 4145716, 2921376, 2393543]⟩,
⟨53724,100384147218,18631302894,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 145026814, 145026814, 121104865, 76053011, 76053011, 76053011, 145026814, 76053011, 76053011, 76053011, 145026814, 72068466, 62203353, 96445288, 96445292, 133605024, 161480706],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 2665179, 2665179, 3239245, 5269258, 5269258, 5269258, 2665179, 5269258, 5269258, 5269258, 2665179, 5573112, 6484219, 4113091, 4113091, 2916113, 2380866]⟩,
⟨51492,97595503458,18643249947,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 145100501, 145100501, 121166397, 73093374, 73093374, 73093374, 145100501, 73093374, 73093374, 73093374, 145100501, 72105083, 59782682, 95541006, 96458556, 133312981, 161280909],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 2663560, 2663560, 3237521, 5491488, 5491488, 5491488, 2663560, 5491488, 5491488, 5491488, 2663560, 5570196, 6757816, 4151335, 4112530, 2922529, 2384194]⟩,
⟨54930,100387746691,18633492224,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 145040310, 145040310, 121116135, 76056838, 76056838, 76056838, 145040310, 76056838, 76056838, 76056838, 145040310, 72075173, 62206483, 96447717, 96447721, 133605401, 161480964],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 2664883, 2664883, 3238929, 5268994, 5268994, 5268994, 2664883, 5268994, 5268994, 5268994, 2664883, 5572578, 6483897, 4112989, 4112989, 2916104, 2380861]⟩,
⟨51440,97595503458,18046016158,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 141414787, 141414787, 118088636, 72062649, 72062649, 72062649, 141414787, 72062649, 72062649, 72062649, 141414787, 70273532, 58939657, 95541006, 95795127, 133211274, 160841022],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 2744534, 2744534, 3323734, 5573575, 5573575, 5573575, 2744534, 5573575, 5573575, 5573575, 2744534, 5716061, 6855051, 4151335, 4140588, 2924763, 2391523]⟩,
⟨59598,101486158550,20134392029,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 154303175, 154303175, 128851104, 77007709, 77007709, 77007709, 154303175, 77007709, 77007709, 77007709, 154303175, 76678191, 62984196, 98115033, 98115037, 133699229, 161545155],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 2500446, 2500446, 3022262, 5203189, 5203189, 5203189, 2500446, 5203189, 5203189, 5203189, 2500446, 5225993, 6404020, 4042475, 4042475, 2914043, 2379792]⟩,
⟨49350,98752180849,17817273607,0,0,0,0,[108879325, 108879325, 108879325, 108879325, 108879325, 108879325, 108879325, 108879325, 140003027, 140003027, 116909744, 74362185, 74362185, 74362185, 140003027, 74362185, 74362185, 74362185, 140003027, 69571983, 90385140, 95541006, 95541011, 137005027, 160586905],[3624335, 3624335, 3624335, 3624335, 3624335, 3624335, 3624335, 3624335, 2775550, 2775550, 3356756, 5390440, 5390440, 5390440, 2775550, 5390440, 5390440, 5390440, 2775550, 5775140, 4404918, 4151335, 4151335, 2841415, 2395757]⟩,
⟨29424,153910117717,37917424199,0,0,0,0,[202924353, 234008619, 234008619, 202924353, 234008619, 170456466, 234008619, 202924353, 202924353, 250671240, 170456466, 140248496, 140248496, 140248496, 170456466, 140248496, 140248496, 140248496, 170456466, 131214083, 114708499, 117869144, 117869149, 139939529, 165814359],[1839006, 1582913, 1582913, 1839006, 1582913, 2231326, 1582913, 1839006, 1839006, 1445636, 2231326, 2770157, 2770157, 2770157, 2231326, 2770157, 2770157, 2770157, 2231326, 2968641, 3421565, 3329882, 3329882, 2776945, 2308665]⟩,
⟨50208,99063952276,17830739761,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 140086178, 140086178, 116979180, 74406351, 74406351, 74406351, 140086178, 74406351, 74406351, 74406351, 140086178, 69613304, 82060393, 95555973, 95555978, 136000685, 160601872],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 2773723, 2773723, 3354811, 5386922, 5386922, 5386922, 2773723, 5386922, 5386922, 5386922, 2773723, 5771388, 4869592, 4150702, 4150702, 2863481, 2395507]⟩,
⟨47855,105053021315,20998589391,0,0,0,0,[129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 159636136, 159636136, 133304402, 84790263, 84790263, 84790263, 159636136, 84790263, 84790263, 84790263, 159636136, 79328313, 79013245, 99074965, 99074970, 135633060, 162868155],[3014346, 3014346, 3014346, 3014346, 3014346, 3014346, 3014346, 3014346, 2411597, 2411597, 2922717, 4707162, 4707162, 4707162, 2411597, 4707162, 4707162, 4707162, 2411597, 5042592, 5064397, 4001878, 4001878, 2871557, 2357750]⟩,
⟨60285,102868159532,22326582442,0,0,0,0,[122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 167832187, 167832187, 140148527, 78192221, 78192221, 78192221, 167832187, 78192221, 78192221, 78192221, 167832187, 78192221, 63953002, 100550255, 100550259, 133816111, 161625118],[3199313, 3199313, 3199313, 3199313, 3199313, 3199313, 3199313, 3199313, 2275048, 2275048, 2772354, 5121215, 5121215, 5121215, 2275048, 5121215, 5121215, 5121215, 2275048, 5121215, 6304515, 3939485, 3939485, 2911475, 2378460]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_21_20_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_20_0 lg mn ≤ 101154920554755027 := by decide +kernel
theorem cert : Cert pk2_21_20_20_0 ![5000000000000,1490000000000,0,0] 101154920554755027 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_20_0 101154920554755027 ≤ 103548290919495073 := by decide +kernel
end pk2_21_20_20_0_v

namespace pk2_21_21_17_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1309605520108,149513162836,3052981293,126726017],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1252371717],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10633413013,62818538,0],
![0,0,0,0],
![0,282954887395,63859495906,1805600695],
![3219052319727,0,0,0],
![39008767789398,0,0,0],
![0,1140872214896,58565066490,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394817945221,113781699625,19045925722,551512917]
  | some i => match i.val with
    | 1 => ![449053910274,122345728050,19045925722,402137071]
    | 3 => ![414342921406,122345752527,19045925722,437540770]
    | 4 => ![414342921406,122345752527,19045925722,437540770]
    | 5 => ![1414627056834,110079192759,19698730700,544087888]
    | 7 => ![1542476677475,112774562578,20647940020,496167510]
    | 9 => ![1388452939062,109567516687,22470998026,554435871]
    | 10 => ![1541724209545,112758702804,20637865995,496449664]
    | 12 => ![1327767164111,109567548233,22013998421,582682749]
    | 13 => ![1562591859218,113198645130,20917204854,488628137]
    | 15 => ![1800576479662,110870545548,19554333506,530020458]
    | 16 => ![2698099785940,128295031583,33824806477,424932527]
    | 17 => ![1477689041726,111408674234,19780677735,520451447]
    | 18 => ![1426377501392,111019780296,20505096454,539683622]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122325073506,19041753148,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 136358602, 136358602, 113866461, 68306938, 68306938, 68306938, 136358602, 68306938, 68306938, 68306938, 136746216, 67953576, 55867881, 95541006, 95541011, 132401847, 160586905],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 2855617, 2855617, 3450855, 5890016, 5890016, 5890016, 2855617, 5890016, 5890016, 5890016, 2847101, 5922105, 7242867, 4151335, 4151335, 2942546, 2395757]⟩,
⟨67524,122325097980,19041753148,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 136358602, 136358602, 113866461, 67260140, 67260140, 67260140, 136358602, 67260140, 67260140, 67260140, 136746216, 67260140, 55011711, 95541006, 95541011, 132298554, 160586905],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 2855617, 2855617, 3450855, 5985074, 5985074, 5985074, 2855617, 5985074, 5985074, 5985074, 2847101, 5985074, 7357731, 4151335, 4151335, 2944815, 2395757]⟩,
⟨67524,122325097980,19041753148,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 136358602, 136358602, 113866461, 67260140, 67260140, 67260140, 136358602, 67260140, 67260140, 67260140, 136746216, 67260140, 55011711, 95541006, 95541011, 132298554, 160586905],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 2855617, 2855617, 3450855, 5985074, 5985074, 5985074, 2855617, 5985074, 5985074, 5985074, 2847101, 5985074, 7357731, 4151335, 4151335, 2944815, 2395757]⟩,
⟨52162,110060530843,19694508560,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 140386658, 140386658, 117230095, 74565958, 74565958, 74565958, 140386658, 74565958, 74565958, 74565958, 140774272, 69955248, 67195071, 96111999, 96266061, 133768421, 161311955],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 2767122, 2767122, 3347783, 5374211, 5374211, 5374211, 2767122, 5374211, 5374211, 5374211, 2758606, 5741409, 5990983, 4127187, 4120671, 2912523, 2383677]⟩,
⟨53724,112755462815,20643559508,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 146243642, 146243642, 122120980, 77676882, 77676882, 77676882, 146243642, 77676882, 77676882, 77676882, 146631257, 72865774, 70348574, 97320313, 97320318, 134148876, 161852774],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 2638446, 2638446, 3210782, 5156879, 5156879, 5156879, 2638446, 5156879, 5156879, 5156879, 2629930, 5509614, 5710084, 4076085, 4076085, 2904164, 2374667]⟩,
⟨51492,109548937890,22466328518,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 157492606, 157492606, 131514444, 81366794, 81366794, 81366794, 157492606, 81366794, 81366794, 81366794, 157880220, 78455750, 66549468, 95541006, 99345131, 133690532, 161539205],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 2447309, 2447309, 2962042, 4910862, 4910862, 4910862, 2447309, 4910862, 4910862, 4910862, 2440851, 5102978, 6049609, 4151335, 3990452, 2914234, 2379891]⟩,
⟨54930,112739605617,20633489834,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 146181482, 146181482, 122069073, 77643865, 77643865, 77643865, 146181482, 77643865, 77643865, 77643865, 146569097, 72834885, 70330012, 97309124, 97309129, 134146637, 161851242],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 2639811, 2639811, 3212236, 5159164, 5159164, 5159164, 2639811, 5159164, 5159164, 5159164, 2631296, 5512074, 5711563, 4076558, 4076558, 2904213, 2374692]⟩,
⟨51440,109548969431,22009395800,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 154672744, 154672744, 129159714, 79536659, 79536659, 79536659, 154672744, 79536659, 79536659, 79536659, 155060358, 77054469, 65052611, 95541006, 98837556, 133509942, 161415658],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 2494289, 2494289, 3013775, 5028174, 5028174, 5028174, 2494289, 5028174, 5028174, 5028174, 2487831, 5199953, 6191576, 4151335, 4011918, 2918201, 2381949]⟩,
⟨59598,113179476477,20912744737,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 147905108, 146945235, 123508389, 78559365, 78559365, 78559365, 147905108, 78559365, 78559365, 78559365, 148292723, 73691411, 70844726, 97619377, 97619382, 134208735, 161893725],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 2607040, 2623032, 3171919, 5095807, 5095807, 5095807, 2607040, 5095807, 5095807, 5095807, 2600582, 5443860, 5670571, 4063437, 4063437, 2902849, 2373985]⟩,
⟨49350,110851755082,19550146755,0,0,0,0,[119945608, 119945608, 119945608, 119945608, 119945608, 119945608, 119945608, 119945608, 139495673, 139495673, 116486078, 74092714, 74092714, 74092714, 139495673, 74092714, 74092714, 74092714, 139883288, 69512489, 76714784, 96105679, 96105683, 134916930, 161151578],[3271717, 3271717, 3271717, 3271717, 3271717, 3271717, 3271717, 3271717, 2786697, 2786697, 3368624, 5411900, 5411900, 5411900, 2786697, 5411900, 5411900, 5411900, 2778181, 5780543, 5223461, 4127454, 4127454, 2887290, 2386349]⟩,
⟨29424,128273410610,33818387385,0,0,0,0,[170456466, 170456466, 146945235, 146945235, 170456466, 170456466, 170456466, 170456466, 227549930, 202924353, 190015921, 120862516, 120862516, 120862516, 227549930, 120862516, 120862516, 120862516, 170456466, 113269512, 98852810, 111955445, 111955450, 137587781, 164205448],[2231326, 2231326, 2623032, 2623032, 2231326, 2231326, 2231326, 2231326, 1636124, 1839006, 1994983, 3246033, 3246033, 3246033, 1636124, 3246033, 3246033, 3246033, 2231326, 3471620, 4011273, 3517331, 3517330, 2828612, 2335470]⟩,
⟨50208,111389796352,19776446892,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 140892302, 140892302, 117652335, 74834530, 74834530, 74834530, 140892302, 74834530, 74834530, 74834530, 141279917, 70206519, 68750541, 96357072, 96357077, 133956081, 161402971],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 2756013, 2756013, 3335955, 5353583, 5353583, 5353583, 2756013, 5353583, 5353583, 5353583, 2747497, 5721398, 5849734, 4116822, 4116822, 2908400, 2382161]⟩,
⟨47855,111000965587,20500757477,0,0,0,0,[117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 145362243, 145362243, 121384966, 77208729, 77208729, 77208729, 145362243, 77208729, 77208729, 77208729, 145749857, 72427778, 67484905, 97161661, 97161666, 133803388, 161616413],[3331370, 3331370, 3331370, 3331370, 3331370, 3331370, 3331370, 3331370, 2657810, 2657810, 3231399, 5189277, 5189277, 5189277, 2657810, 5189277, 5189277, 5189277, 2649294, 5544496, 5964664, 4082795, 4082795, 2911755, 2378605]⟩,
⟨47901,113762436258,19041808211,0,0,0,0,[115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 136358602, 136358602, 113866461, 72426467, 72426467, 72426467, 136358602, 72426467, 72426467, 72426467, 136746216, 67953576, 66706466, 95541006, 95541011, 133709473, 160586905],[3404389, 3404389, 3404389, 3404389, 3404389, 3404389, 3404389, 3404389, 2855617, 2855617, 3450855, 5544601, 5544601, 5544601, 2855617, 5544601, 5544601, 5544601, 2847101, 5922105, 6035352, 4151335, 4151335, 2913818, 2395757]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_21_21_17_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_17_0 lg mn ≤ 102676274613873373 := by decide +kernel
theorem cert : Cert pk2_21_21_17_0 ![5000000000000,1490000000000,0,0] 102676274613873373 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_17_0 102676274613873373 ≤ 104956349141077424 := by decide +kernel
end pk2_21_21_17_0_v

namespace pk2_21_21_21_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1440547205070,172381235612,5513393630,57644388],
![0,0,0,0],
![0,0,0,0],
![0,0,0,3067542972],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,283433823880,63393636460,0],
![3366518834071,0,0,0],
![39008767789398,0,0,0],
![0,1142968645798,58565066490,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![984024100345,98879455320,17114191368,611023984]
  | some i => match i.val with
    | 1 => ![449053905250,130882818671,17114191368,402136946]
    | 3 => ![414342934615,120884952695,19376462992,437540770]
    | 4 => ![414342934615,130882818671,17114191368,437540770]
    | 5 => ![1000807980497,98113780015,17247976160,605367932]
    | 7 => ![1081310304053,100401237005,18635356168,552724632]
    | 9 => ![983171056192,97612163856,18647298524,611534937]
    | 10 => ![1081437156472,100404837063,18637543652,552648618]
    | 12 => ![948993046508,96853920440,18049974601,635689198]
    | 13 => ![1112967323689,106035149525,19180934807,537433346]
    | 15 => ![1400099962354,97960889982,17275868368,604189363]
    | 16 => ![2133043140837,122265978945,27624958869,375234415]
    | 17 => ![1096807973344,99080827571,17834654691,580566655]
    | 18 => ![1075999509435,100093837008,18448949144,559206241]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130860777327,17110332593,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 139620763, 139620763, 116590534, 63859711, 63859711, 63859711, 139620763, 63859711, 63859711, 63859711, 139620763, 63859711, 52230518, 95541006, 95541011, 132401847, 160586905],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 2783948, 2783948, 3365698, 6314097, 6314097, 6314097, 2783948, 6314097, 6314097, 6314097, 2783948, 6314097, 7760522, 4151335, 4151335, 2942546, 2395757]⟩,
⟨67524,120864535446,19372236724,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 153579844, 153579844, 128247086, 62812913, 62812913, 62812913, 153579844, 62812913, 62812913, 62812913, 153579844, 62812913, 51374348, 95541006, 98053645, 132298554, 160586905],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 2512497, 2512497, 3039181, 6421612, 6421612, 6421612, 2512497, 6421612, 6421612, 6421612, 2512497, 6421612, 7895483, 4151335, 4045071, 2944815, 2395757]⟩,
⟨67524,130860777327,17110332593,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 139620763, 139620763, 116590534, 62812913, 62812913, 62812913, 139620763, 62812913, 62812913, 62812913, 139620763, 62812913, 51374348, 95541006, 95541011, 132298554, 160586905],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 2783948, 2783948, 3365698, 6421612, 6421612, 6421612, 2783948, 6421612, 6421612, 6421612, 2783948, 6421612, 7895483, 4151335, 4151335, 2944815, 2395757]⟩,
⟨52162,98097061811,17244152130,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 140446268, 140446268, 117279873, 73625259, 73625259, 73625259, 140446268, 73625259, 73625259, 73625259, 140446268, 69792244, 60217708, 95689597, 95689601, 133365465, 160735496],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 2765812, 2765812, 3346388, 5449129, 5449129, 5449129, 2765812, 5449129, 5449129, 5449129, 2765812, 5755139, 6707639, 4145051, 4145051, 2921376, 2393281]⟩,
⟨53724,100384147218,18631302588,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 149006932, 149006932, 124428469, 76053011, 76053011, 76053011, 149006932, 76053011, 76053011, 76053011, 149006932, 74046316, 62203353, 97230516, 97230521, 133605024, 161480706],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 2588683, 2588683, 3146146, 5269258, 5269258, 5269258, 2588683, 5269258, 5269258, 5269258, 2588683, 5415595, 6484219, 4079883, 4079883, 2916113, 2380866]⟩,
⟨51492,97595527137,18643250154,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 149080619, 149080619, 124490001, 73093374, 73093374, 73093374, 149080619, 73093374, 73093374, 73093374, 149080619, 73093374, 59782682, 96387144, 97243785, 133312981, 161280909],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 2587456, 2587456, 3144423, 5491488, 5491488, 5491488, 2587456, 5491488, 5491488, 5491488, 2587456, 5491488, 6757816, 4115550, 4079322, 2922529, 2384194]⟩,
⟨54930,100387746691,18633492431,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 149020428, 149020428, 124439739, 76056838, 76056838, 76056838, 149020428, 76056838, 76056838, 76056838, 149020428, 74053023, 62206483, 97232946, 97232950, 133605401, 161480964],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 2588458, 2588458, 3145831, 5268994, 5268994, 5268994, 2588458, 5268994, 5268994, 5268994, 2588458, 5415061, 6483897, 4079780, 4079780, 2916104, 2380861]⟩,
⟨51440,96837406893,18046015912,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 145394905, 145394905, 121412240, 72062649, 72062649, 72062649, 145394905, 72062649, 72062649, 72062649, 145394905, 72062649, 58939657, 95541006, 96580356, 133211274, 161211328],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 2657092, 2657092, 3230635, 5573575, 5573575, 5573575, 2657092, 5573575, 5573575, 5573575, 2657092, 5573575, 6855051, 4151335, 4107379, 2924763, 2385354]⟩,
⟨59598,106017144541,19176756736,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 152373360, 152373360, 127239610, 77007709, 77007709, 77007709, 152373360, 77007709, 77007709, 77007709, 152373360, 75719204, 62984196, 97836473, 97836478, 133699229, 161545155],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 2532597, 2532597, 3067402, 5203189, 5203189, 5203189, 2532597, 5203189, 5203189, 5203189, 2532597, 5292359, 6404020, 4054256, 4054256, 2914043, 2379792]⟩,
⟨49350,97944196614,17272051740,0,0,0,0,[105854607, 105854607, 105854607, 105854607, 105854607, 105854607, 105854607, 105854607, 140618373, 140618373, 117423589, 74689025, 74689025, 74689025, 140618373, 74689025, 74689025, 74689025, 140618373, 69877768, 70066517, 95720576, 95720580, 134553679, 160766475],[3729550, 3729550, 3729550, 3729550, 3729550, 3729550, 3729550, 3729550, 2762031, 2762031, 3342363, 5364410, 5364410, 5364410, 2762031, 5364410, 5364410, 5364410, 2762031, 5747579, 5732547, 4143741, 4143741, 2895271, 2392765]⟩,
⟨29424,122245337356,27619546906,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 202924353, 170456466, 107770683, 107770683, 107770683, 170456466, 107770683, 107770683, 107770683, 204476206, 101610802, 88145068, 107214986, 107214990, 136734773, 163621875],[2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 1839006, 1839006, 2231326, 3662899, 3662899, 3662899, 2231326, 3662899, 3662899, 3662899, 1826220, 3894633, 4518109, 3682229, 3682229, 2847353, 2345193]⟩,
⟨50208,99063952276,17830739968,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 144066296, 144066296, 120302783, 76520381, 76520381, 76520381, 144066296, 76520381, 76520381, 76520381, 144066296, 71591154, 62585612, 96341202, 96341207, 133651142, 161387101],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 2686281, 2686281, 3261712, 5236914, 5236914, 5236914, 2686281, 5236914, 5236914, 5236914, 2686281, 5611125, 6444958, 4117493, 4117493, 2915099, 2382425]⟩,
⟨47855,100076797156,18444944176,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 147856728, 147856728, 123467989, 75892852, 75892852, 75892852, 147856728, 75892852, 75892852, 75892852, 147856728, 73474743, 62072360, 97023480, 97023484, 133589220, 161469894],[3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 2607846, 2607846, 3173051, 5280342, 5280342, 5280342, 2607846, 5280342, 5280342, 5280342, 2607846, 5461116, 6497673, 4088639, 4088639, 2916460, 2381046]⟩,
⟨47901,98862612737,17110387656,0,0,0,0,[104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 139620763, 139620763, 116590534, 73119100, 73119100, 73119100, 139620763, 73119100, 73119100, 73119100, 139620763, 69382024, 59803723, 95541006, 95541011, 133315519, 160586905],[3771741, 3771741, 3771741, 3771741, 3771741, 3771741, 3771741, 3771741, 2783948, 2783948, 3365698, 5489439, 5489439, 5489439, 2783948, 5489439, 5489439, 5489439, 2783948, 5792390, 6755389, 4151335, 4151335, 2922473, 2395757]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_21_21_21_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_21_0 lg mn ≤ 97319348954283755 := by decide +kernel
theorem cert : Cert pk2_21_21_21_0 ![5000000000000,1490000000000,0,0] 97319348954283755 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_21_0 97319348954283755 ≤ 99599423481487806 := by decide +kernel
end pk2_21_21_21_0_v

namespace pk2_21_21_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1440547205070,172099142795,4876613919,75474392],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2923130330],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,330479006919,67024700385,0],
![4697311097985,0,0,0],
![39377743682600,0,0,0],
![0,1071322103522,59418740338,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070633855572,100739290341,18451358530,559122454]
  | some i => match i.val with
    | 1 => ![449053905250,127926598014,17783111274,402136946]
    | 3 => ![414342934615,118148321316,19995695649,437540770]
    | 4 => ![414342934615,127926598014,17783111274,437540770]
    | 5 => ![1000807980497,98113750514,17940799154,600965898]
    | 7 => ![1081310304053,100401237005,18635356460,552724632]
    | 9 => ![983171056192,97612175176,18647298186,611534937]
    | 10 => ![1081437156472,100404837063,18637543474,552648494]
    | 12 => ![948993046508,97612175176,18049974833,635689198]
    | 13 => ![1112967323689,101503427382,20138725673,537243903]
    | 15 => ![1620505060800,98977524455,17783111337,582745850]
    | 16 => ![2422608906192,131300188192,30671075338,361476156]
    | 17 => ![1333810612533,99080827571,17834654385,580566982]
    | 18 => ![1296517812600,100093837008,18448948923,559206241]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127905036891,17779143837,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 139819083, 139819083, 116756141, 63859711, 63859711, 63859711, 139819083, 63859711, 63859711, 63859711, 139819083, 63859711, 52230518, 99609600, 99609600, 137460021, 165603660],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 2779591, 2779591, 3361059, 6314097, 6314097, 6314097, 2779591, 6314097, 6314097, 6314097, 2779591, 6314097, 7760522, 3979267, 3979267, 2831419, 2312176]⟩,
⟨67524,118128348617,19991368790,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 153471572, 129133695, 128156673, 62812913, 62812913, 62812913, 153471572, 62812913, 62812913, 62812913, 153471572, 62812913, 51374348, 99609600, 102067048, 137356728, 165603660],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 2514301, 3014346, 3041714, 6421612, 6421612, 6421612, 2514301, 6421612, 6421612, 6421612, 2514301, 6421612, 7895483, 3979267, 3875338, 2833689, 2312176]⟩,
⟨67524,127905036891,17779143837,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 139819083, 139819083, 116756141, 62812913, 62812913, 62812913, 139819083, 62812913, 62812913, 62812913, 139819083, 62812913, 51374348, 99609600, 99609600, 137356728, 165603660],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 2779591, 2779591, 3361059, 6421612, 6421612, 6421612, 2779591, 6421612, 6421612, 6421612, 2779591, 6421612, 7895483, 3979267, 3979267, 2833689, 2312176]⟩,
⟨52162,98097032315,17936862579,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 140792075, 140792075, 117568640, 73625259, 73625259, 73625259, 140792075, 73625259, 73625259, 73625259, 140792075, 69964087, 60217708, 99784739, 99784739, 138423639, 165778799],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 2758215, 2758215, 3338299, 5449129, 5449129, 5449129, 2758215, 5449129, 5449129, 5449129, 2758215, 5740705, 6707639, 3971860, 3971860, 2810249, 2309258]⟩,
⟨53724,100384147218,18631302880,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 145077759, 145077759, 121147407, 76053011, 76053011, 76053011, 145077759, 76053011, 76053011, 76053011, 145077759, 72093782, 62203353, 100556162, 100556162, 138663198, 166497461],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 2664060, 2664060, 3238053, 5269258, 5269258, 5269258, 2664060, 5269258, 5269258, 5269258, 2664060, 5571096, 6484219, 3939236, 3939236, 2804986, 2297285]⟩,
⟨51492,97595538455,18643249816,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 145151445, 145151445, 121208939, 73093374, 73093374, 73093374, 145151445, 73093374, 73093374, 73093374, 145151445, 72130399, 59782682, 99609600, 99609600, 138371155, 166297664],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 2662441, 2662441, 3236330, 5491488, 5491488, 5491488, 2662441, 5491488, 5491488, 5491488, 2662441, 5568179, 6757816, 3979267, 3979267, 2811402, 2300613]⟩,
⟨54930,100387746691,18633492253,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 145091255, 145091255, 121158677, 76056838, 76056838, 76056838, 145091255, 76056838, 76056838, 76056838, 145091255, 72100489, 62206483, 100558591, 100558591, 138663575, 166497719],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 2663763, 2663763, 3237738, 5268994, 5268994, 5268994, 2663763, 5268994, 5268994, 5268994, 2663763, 5570562, 6483897, 3939133, 3939133, 2804978, 2297280]⟩,
⟨51440,97595538455,18046016144,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 141465731, 141465731, 118131177, 72062649, 72062649, 72062649, 141465731, 72062649, 72062649, 72062649, 141465731, 70298848, 58939657, 99609600, 99609600, 138269448, 165900057],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 2743415, 2743415, 3322542, 5573575, 5573575, 5573575, 2743415, 5573575, 5573575, 5573575, 2743415, 5714045, 6855051, 3979267, 3979267, 2813636, 2307238]⟩,
⟨59598,101486158550,20134392015,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 154354119, 154354119, 128893646, 77007709, 77007709, 77007709, 154354119, 77007709, 77007709, 77007709, 154354119, 76703507, 62984196, 102225907, 102225907, 138757403, 166561910],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 2499597, 2499597, 3021070, 5203189, 5203189, 5203189, 2499597, 5203189, 5203189, 5203189, 2499597, 5224241, 6404020, 3868619, 3868619, 2802916, 2296211]⟩,
⟨49350,98960665941,17779212311,0,0,0,0,[109659886, 109659886, 109659886, 109659886, 109659886, 109659886, 109659886, 109659886, 139819083, 139819083, 116756141, 74264484, 74264484, 74264484, 139819083, 74264484, 74264484, 74264484, 139819083, 69480575, 75502962, 99609600, 99609600, 140267735, 165603660],[3597182, 3597182, 3597182, 3597182, 3597182, 3597182, 3597182, 3597182, 2779591, 2779591, 3361059, 5398221, 5398221, 5398221, 2779591, 5398221, 5398221, 5398221, 2779591, 5783441, 5307324, 3979267, 3979267, 2769735, 2312176]⟩,
⟨29424,131278079048,30665168551,0,0,0,0,[170456466, 189252167, 189252167, 189252167, 170456466, 189252167, 189252167, 189252167, 202924353, 202924353, 170456466, 116503275, 116503275, 116503275, 170456466, 116503275, 116503275, 116503275, 219342734, 108998463, 95287410, 113923857, 113923857, 142654637, 169228142],[2231326, 2004211, 2004211, 2004211, 2231326, 2004211, 2004211, 2004211, 1839006, 1839006, 2231326, 3368142, 3368142, 3368142, 2231326, 3368142, 3368142, 3368142, 1703740, 3620190, 4162060, 3448859, 3448859, 2717295, 2251791]⟩,
⟨50208,99063952276,17830739662,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 140137123, 140137123, 117021721, 74433410, 74433410, 74433410, 140137123, 74433410, 74433410, 74433410, 140137123, 69638620, 68431447, 99666847, 99666847, 139414589, 165660907],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 2772604, 2772604, 3353619, 5384767, 5384767, 5384767, 2772604, 5384767, 5384767, 5384767, 2772604, 5769089, 5878710, 3976846, 3976846, 2788478, 2311222]⟩,
⟨47855,100076797156,18444943955,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 143927555, 143927555, 120186927, 76446688, 76446688, 76446688, 143927555, 76446688, 76446688, 76446688, 143927555, 71522208, 67511594, 100349125, 100349125, 139303613, 166343185],[3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 2689329, 2689329, 3264958, 5242014, 5242014, 5242014, 2689329, 5242014, 5242014, 5242014, 2689329, 5616616, 5962240, 3947992, 3947992, 2790916, 2299855]⟩,
⟨54277,100722145639,18447304121,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 143942423, 143942423, 120199343, 75731036, 75731036, 75731036, 143942423, 75731036, 75731036, 75731036, 143942423, 71529597, 61940012, 100351801, 100351801, 138631427, 166345861],[3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 2689003, 2689003, 3264610, 5291541, 5291541, 5291541, 2689003, 5291541, 5291541, 5291541, 2689003, 5616027, 6511266, 3947878, 3947878, 2805684, 2299810]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_21_21_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_4_0 lg mn ≤ 100395541819500825 := by decide +kernel
theorem cert : Cert pk2_21_21_4_0 ![5000000000000,1490000000000,0,0] 100395541819500825 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_4_0 100395541819500825 ≤ 102721651177134521 := by decide +kernel
end pk2_21_21_4_0_v

namespace pk2_21_5_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1309605520108,152251055798,2188529201,153526535],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1217465047],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7797722591,624013832,0],
![0,0,0,0],
![0,384433485741,71655707627,1501958977],
![6286916425052,0,0,0],
![39117082418781,0,0,0],
![0,994858828081,58892194550,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1506323336368,112012361399,20163981852,509718537]
  | some i => match i.val with
    | 1 => ![449053910274,119607835088,19665443482,402137071]
    | 3 => ![414342921406,119607859566,19665443482,437540770]
    | 4 => ![414342921406,119607859566,19665443482,437540770]
    | 5 => ![1414627056834,110079605293,20023288656,544087888]
    | 7 => ![1542476677475,112774562578,20647939930,496167510]
    | 9 => ![1388452939062,109567508633,22470998063,554435871]
    | 10 => ![1541724209545,112758702804,20637866032,496449664]
    | 12 => ![1327767164111,108699092477,22013998458,582682749]
    | 13 => ![1562591859218,113198645130,20917204754,488628106]
    | 15 => ![2076719762608,111408853963,19780677594,520451332]
    | 16 => ![3027256360822,142840768437,37718064817,361476156]
    | 17 => ![1736297323811,111408853963,19780677594,520451332]
    | 18 => ![1699345903433,112552715998,20507078955,500111675]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119587625299,19661170271,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 134847266, 134847266, 112604418, 68306938, 68306938, 68306938, 134847266, 68306938, 68306938, 68306938, 138697669, 68306938, 55867881, 104551248, 104551248, 141853527, 169960505],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 2888821, 2888821, 3494756, 5890016, 5890016, 5890016, 2888821, 5890016, 5890016, 5890016, 2804229, 5890016, 7242867, 3774888, 3774888, 2734895, 2239589]⟩,
⟨67524,119587649773,19661170271,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134847266, 134847266, 112604418, 67260140, 67260140, 67260140, 134847266, 67260140, 67260140, 67260140, 138697669, 67260140, 55011711, 104551248, 104551248, 141750234, 169960505],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 2888821, 2888821, 3494756, 5985074, 5985074, 5985074, 2888821, 5985074, 5985074, 5985074, 2804229, 5985074, 7357731, 3774888, 3774888, 2737165, 2239589]⟩,
⟨67524,119587649773,19661170271,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134847266, 134847266, 112604418, 67260140, 67260140, 67260140, 134847266, 67260140, 67260140, 67260140, 138697669, 67260140, 55011711, 104551248, 104551248, 141750234, 169960505],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 2888821, 2888821, 3494756, 5985074, 5985074, 5985074, 2888821, 5985074, 5985074, 5985074, 2804229, 5985074, 7357731, 3774888, 3774888, 2737165, 2239589]⟩,
⟨52162,110060943311,20019013794,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 137055307, 137055307, 114448246, 72796520, 72796520, 72796520, 137055307, 72796520, 72796520, 72796520, 140905710, 70020564, 67195071, 104948695, 104948695, 143220101, 170357952],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 2840311, 2840311, 3430618, 5515129, 5515129, 5515129, 2840311, 5515129, 5515129, 5515129, 2755719, 5736207, 5990983, 3761063, 3761063, 2704872, 2232967]⟩,
⟨53724,112755462815,20643559418,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 140909643, 140909643, 117666815, 74843741, 74843741, 74843741, 140909643, 74843741, 74843741, 74843741, 144760047, 71935909, 70348574, 105642476, 105642476, 143600556, 171051733],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 2755632, 2755632, 3335549, 5352945, 5352945, 5352945, 2755632, 5352945, 5352945, 5352945, 2671040, 5583669, 5710084, 3736930, 3736930, 2696514, 2224133]⟩,
⟨51492,109548929837,22466328555,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 152158607, 152158607, 127060280, 80818600, 80818600, 80818600, 152158607, 80818600, 80818600, 80818600, 156009010, 77525885, 66549468, 106380915, 106380915, 143142212, 170912805],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 2536175, 2536175, 3072426, 4943481, 4943481, 4943481, 2536175, 4943481, 4943481, 4943481, 2472026, 5167329, 6049609, 3711243, 3711243, 2706583, 2225812]⟩,
⟨54930,112739605617,20633489871,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 140847483, 140847483, 117614909, 74810725, 74810725, 74810725, 140847483, 74810725, 74810725, 74810725, 144697887, 71905020, 70330012, 105631287, 105631287, 143598317, 171040544],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 2756998, 2756998, 3337003, 5355230, 5355230, 5355230, 2756998, 5355230, 5355230, 5355230, 2672406, 5586129, 5711563, 3737319, 3737319, 2696563, 2224269]⟩,
⟨51440,108680654751,22009395837,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 149338745, 149338745, 124705550, 79320838, 79320838, 79320838, 149338745, 79320838, 79320838, 79320838, 153189148, 76124604, 65052611, 104551248, 104551248, 142961622, 170789258],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 2583155, 2583155, 3138385, 5043110, 5043110, 5043110, 2583155, 5043110, 5043110, 5043110, 2519006, 5264304, 6191576, 3774888, 3774888, 2710551, 2227305]⟩,
⟨59598,113179476477,20912744637,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 142571109, 142571109, 119054225, 75726225, 75726225, 75726225, 142571109, 75726225, 75726225, 75726225, 146421513, 72761546, 70844726, 105941540, 105941540, 143660415, 171267325],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 2719130, 2719130, 3296686, 5291873, 5291873, 5291873, 2719130, 5291873, 5291873, 5291873, 2634538, 5517915, 5670571, 3726527, 3726527, 2695198, 2221528]⟩,
⟨49350,111389976052,19776454075,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 135558303, 135558303, 113198171, 72001390, 72001390, 72001390, 135558303, 72001390, 72001390, 72001390, 139408707, 69276654, 83526048, 104679235, 104679235, 145190358, 170088492],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 2873200, 2873200, 3474102, 5578454, 5578454, 5578454, 2873200, 5578454, 5578454, 5578454, 2788607, 5801958, 4782384, 3770436, 3770436, 2661586, 2237457]⟩,
⟨29424,142816784593,37711013288,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 246238820, 170456466, 202924353, 130789074, 130789074, 130789074, 202924353, 130789074, 130789074, 130789074, 202924353, 124277401, 106971688, 124601728, 124601728, 148018967, 174249161],[1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 2231326, 1839006, 1482153, 2231326, 1839006, 2977978, 2977978, 2977978, 1839006, 2977978, 2977978, 2977978, 1839006, 3150378, 3690692, 3141293, 3141293, 2605143, 2185498]⟩,
⟨50208,111389976052,19776446751,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 135558303, 135558303, 113198171, 72001390, 72001390, 72001390, 135558303, 72001390, 72001390, 72001390, 139408707, 69276654, 75129294, 104679235, 104679235, 144177328, 170088492],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 2873200, 2873200, 3474102, 5578454, 5578454, 5578454, 2873200, 5578454, 5578454, 5578454, 2788607, 5801958, 5333184, 3770436, 3770436, 2683842, 2237457]⟩,
⟨47855,112533652273,20502739656,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 140040477, 140040477, 116941017, 74382086, 74382086, 74382086, 140040477, 74382086, 74382086, 74382086, 143890881, 71503992, 74217860, 105486026, 105486026, 144067368, 170895283],[3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 2774727, 2774727, 3355880, 5388855, 5388855, 5388855, 2774727, 5388855, 5388855, 5388855, 2690135, 5618067, 5401934, 3742372, 3742372, 2686258, 2226024]⟩,
⟨54277,111993385451,20159649237,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 137923437, 137923437, 115173180, 73257625, 73257625, 73257625, 137923437, 73257625, 73257625, 73257625, 141773841, 70451966, 69456824, 105104959, 105104959, 143492971, 170514216],[3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 2821238, 2821238, 3405400, 5478407, 5478407, 5478407, 2821238, 5478407, 5478407, 5478407, 2736646, 5701850, 5785597, 3755627, 3755627, 2698877, 2230628]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_21_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_5_0_0 lg mn ≤ 107835725723061681 := by decide +kernel
theorem cert : Cert pk2_21_5_0_0 ![5000000000000,1490000000000,0,0] 107835725723061681 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_5_0_0 107835725723061681 ≤ 110161835080695377 := by decide +kernel
end pk2_21_5_0_0_v

namespace pk2_21_5_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1440547205070,172134620291,5034035546,71066544],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2739479900],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,384192751719,71446067626,0],
![6434382939396,0,0,0],
![39117082418781,0,0,0],
![0,996271628707,58892194550,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070633855572,100739290341,18451358450,559122627]
  | some i => match i.val with
    | 1 => ![449053905250,128498999229,17653590915,402136946]
    | 3 => ![414342934615,118678204334,19875796478,437540770]
    | 4 => ![414342934615,128498999229,17653590915,437540770]
    | 5 => ![1000807980497,98113661708,17775649810,600965898]
    | 7 => ![1081310304053,100401237005,18635356275,552724679]
    | 9 => ![983171056192,97612123751,18647298260,611534937]
    | 10 => ![1081437156472,100404837063,18637543389,552649049]
    | 12 => ![948993046508,96853961068,18049974649,635689198]
    | 13 => ![1112967323689,101503427382,20138725489,537243903]
    | 15 => ![1624384014715,98782691232,17653590951,586862674]
    | 16 => ![2429808251573,131029777417,30579900163,361476156]
    | 17 => ![1333810612533,99080827571,17834654347,580566467]
    | 18 => ![1296517812600,100093837008,18448949002,559206360]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,128477345122,17649644517,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 139991244, 139991244, 116899905, 63859711, 63859711, 63859711, 139991244, 63859711, 63859711, 63859711, 139991244, 63859711, 52230518, 104551248, 104551248, 141853527, 169960505],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 2775809, 2775809, 3357032, 6314097, 6314097, 6314097, 2775809, 6314097, 6314097, 6314097, 2775809, 6314097, 7760522, 3774888, 3774888, 2734895, 2239589]⟩,
⟨67524,118658145558,19871489096,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 153703097, 153703097, 128350009, 62812913, 62812913, 62812913, 153703097, 62812913, 62812913, 62812913, 153703097, 62812913, 51374348, 104551248, 107019382, 141750234, 169960505],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 2510443, 2510443, 3036298, 6421612, 6421612, 6421612, 2510443, 6421612, 6421612, 6421612, 2510443, 6421612, 7895483, 3774888, 3689033, 2737165, 2239589]⟩,
⟨67524,128477345122,17649644517,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 139991244, 139991244, 116899905, 62812913, 62812913, 62812913, 139991244, 62812913, 62812913, 62812913, 139991244, 62812913, 51374348, 104551248, 104551248, 141750234, 169960505],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 2775809, 2775809, 3357032, 6421612, 6421612, 6421612, 2775809, 6421612, 6421612, 6421612, 2775809, 6421612, 7895483, 3774888, 3774888, 2737165, 2239589]⟩,
⟨52162,98096943523,17771740064,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 140744394, 140744394, 117528824, 73625259, 73625259, 73625259, 140744394, 73625259, 73625259, 73625259, 140744394, 69940392, 60217708, 104686815, 104686815, 142817145, 170096072],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 2759263, 2759263, 3339415, 5449129, 5449129, 5449129, 2759263, 5449129, 5449129, 5449129, 2759263, 5742592, 6707639, 3770173, 3770173, 2713725, 2237330]⟩,
⟨53724,100384147218,18631302695,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 146049110, 146049110, 121958535, 76053011, 76053011, 76053011, 146049110, 76053011, 76053011, 76053011, 146049110, 72576478, 62203353, 105641664, 105641664, 143056704, 170854306],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 2642720, 2642720, 3215332, 5269258, 5269258, 5269258, 2642720, 5269258, 5269258, 5269258, 2642720, 5532654, 6484219, 3736958, 3736958, 2708462, 2226519]⟩,
⟨51492,97595487039,18643249890,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 146122797, 146122797, 122020067, 73093374, 73093374, 73093374, 146122797, 73093374, 73093374, 73093374, 146122797, 72613096, 59782682, 104551248, 105654927, 142764661, 170654509],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 2641101, 2641101, 3213609, 5491488, 5491488, 5491488, 2641101, 5491488, 5491488, 5491488, 2641101, 5529737, 6757816, 3774888, 3736496, 2714878, 2228933]⟩,
⟨54930,100387746691,18633492169,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 146062606, 146062606, 121969805, 76056838, 76056838, 76056838, 146062606, 76056838, 76056838, 76056838, 146062606, 72583185, 62206483, 105644093, 105644093, 143057081, 170854564],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 2642423, 2642423, 3215017, 5268994, 5268994, 5268994, 2642423, 5268994, 5268994, 5268994, 2642423, 5532120, 6483897, 3736873, 3736873, 2708454, 2226516]⟩,
⟨51440,96837447515,18046015960,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 142437083, 142437083, 118942306, 72062649, 72062649, 72062649, 142437083, 72062649, 72062649, 72062649, 142437083, 70781544, 58939657, 104551248, 104551248, 142662954, 170400756],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 2722075, 2722075, 3299821, 5573575, 5573575, 5573575, 2722075, 5573575, 5573575, 5573575, 2722075, 5675603, 6855051, 3774888, 3774888, 2717112, 2232254]⟩,
⟨59598,101486158550,20134391831,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 155325471, 155325471, 129704774, 77007709, 77007709, 77007709, 155325471, 77007709, 77007709, 77007709, 155325471, 77007709, 62984196, 107311409, 107311409, 143150909, 170918755],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 2483414, 2483414, 3001800, 5203189, 5203189, 5203189, 2483414, 5203189, 5203189, 5203189, 2483414, 5203189, 6404020, 3678875, 3678875, 2706392, 2225740]⟩,
⟨49350,98765864368,17649712965,0,0,0,0,[108929326, 108929326, 108929326, 108929326, 108929326, 108929326, 108929326, 108929326, 139991244, 139991244, 116899905, 74355927, 74355927, 74355927, 139991244, 74355927, 74355927, 74355927, 139991244, 69566128, 75598639, 104551248, 104551248, 144672784, 169960505],[3622595, 3622595, 3622595, 3622595, 3622595, 3622595, 3622595, 3622595, 2775809, 2775809, 3357032, 5390938, 5390938, 5390938, 2775809, 5390938, 5390938, 5390938, 2775809, 5775672, 5300703, 3774888, 3774888, 2672957, 2239589]⟩,
⟨29424,131007712200,30574008187,0,0,0,0,[188689581, 170456466, 188689581, 170456466, 188689581, 170456466, 170456466, 188689581, 219751499, 202924353, 183503829, 116720390, 116720390, 116720390, 170456466, 116720390, 116720390, 116720390, 202924353, 109201592, 95464986, 118908094, 118908094, 147069567, 173599644],[2011009, 2231326, 2011009, 2231326, 2011009, 2231326, 2231326, 2011009, 1700373, 1839006, 2073670, 3362060, 3362060, 3362060, 2231326, 3362060, 3362060, 3362060, 1839006, 3613124, 4154550, 3300780, 3300780, 2620960, 2193346]⟩,
⟨50208,99063952276,17830739624,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 141108474, 141108474, 117832849, 74949341, 74949341, 74949341, 141108474, 74949341, 74949341, 74949341, 141108474, 70121316, 68431447, 104752349, 104752349, 143808095, 170161606],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 2751264, 2751264, 3330899, 5345637, 5345637, 5345637, 2751264, 5345637, 5345637, 5345637, 2751264, 5728183, 5878710, 3767893, 3767893, 2691954, 2236239]⟩,
⟨47855,100076797156,18444944034,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 144898906, 144898906, 120998055, 76962619, 76962619, 76962619, 144898906, 76962619, 76962619, 76962619, 144898906, 72004905, 67511594, 105434627, 105434627, 143697119, 170843884],[3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 2667989, 2667989, 3242237, 5206309, 5206309, 5206309, 2667989, 5206309, 5206309, 5206309, 2667989, 5578174, 5962240, 3744160, 3744160, 2694392, 2226645]⟩,
⟨54277,100722145639,18447304041,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 144913774, 144913774, 121010471, 75731036, 75731036, 75731036, 144913774, 75731036, 75731036, 75731036, 144913774, 72012293, 61940012, 105437303, 105437303, 143024933, 170832570],[3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 2667663, 2667663, 3241889, 5291541, 5291541, 5291541, 2667663, 5291541, 5291541, 5291541, 2667663, 5577585, 6511266, 3744067, 3744067, 2709160, 2226782]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_21_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_5_4_0 lg mn ≤ 102128459518247745 := by decide +kernel
theorem cert : Cert pk2_21_5_4_0 ![5000000000000,1490000000000,0,0] 102128459518247745 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_5_4_0 102128459518247745 ≤ 104454568875881441 := by decide +kernel
end pk2_21_5_4_0_v

namespace pk2_24_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1261277551045,0,0,274654277],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![212602724777,95349401493,4918525150,80366597],
![0,0,0,0],
![0,0,0,0],
![0,0,0,957176561],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8931735961,0,248462662],
![0,0,0,0],
![0,362383604789,60252542184,1967263143],
![4280771940887,0,0,0],
![39988885977660,0,0,0],
![0,1073984563277,67122387352,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3009088856255,140463612262,27063774477,370822234]
  | some i => match i.val with
    | 1 => ![449053904320,131880228654,16888605567,402137124]
    | 3 => ![414342921272,132228472171,16809711290,437540770]
    | 4 => ![414342921272,132228472171,16809711290,437540770]
    | 5 => ![2516096997096,133115047497,22629803603,450952637]
    | 7 => ![2785187157916,136808593580,25050001641,404359082]
    | 9 => ![2703500911346,135475134067,28598669537,416594306]
    | 10 => ![2781085183314,136741632244,25013108924,404973468]
    | 12 => ![2596614442624,134002097569,27370136458,435048920]
    | 13 => ![2747928005544,136200354634,24714893585,409939870]
    | 15 => ![3313250444911,133132807358,22644303878,450634181]
    | 16 => ![4623992064370,164859093812,50672448922,361476156]
    | 17 => ![3980367775724,134970252384,24037153177,421226823]
    | 18 => ![3313250444911,137172371819,25250434063,401021048]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131858025286,16884783437,140361184,2767682,103142248,3829866,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 106715987, 106715987, 106715987, 71470227, 71470227, 71470227, 106715987, 71470227, 71470227, 71470227, 106715987, 66866316, 47430497, 91141026, 91141026, 137460021, 165674326],[4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 3699587, 3699587, 3699587, 5620756, 5620756, 5620756, 3699587, 5620756, 5620756, 5620756, 3699587, 6020837, 8566579, 4366723, 4366723, 2831419, 2310998]⟩,
⟨67524,132206212233,16805901976,129511539,3006045,95169554,4167044,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 104789651, 104789651, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66624406, 46574327, 90631074, 91053401, 137356728, 165603660],[4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 3766595, 3766595, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 6042804, 8728814, 4392491, 4371150, 2833689, 2312176]⟩,
⟨67524,132206212233,16805901976,129511539,3006045,95169554,4167044,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 104789651, 104789651, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66624406, 46574327, 90631074, 91053401, 137356728, 165603660],[4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 3766595, 3766595, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 6042804, 8728814, 4392491, 4371150, 2833689, 2312176]⟩,
⟨52162,133092643540,22625105327,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 151433093, 151433093, 141945047, 90286329, 90286329, 90286329, 151433093, 90286329, 90286329, 90286329, 151433093, 84470339, 67305257, 97517595, 97517595, 139857820, 167314743],[2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2548263, 2548263, 2732885, 4409911, 4409911, 4409911, 2548263, 4409911, 4409911, 4409911, 2548263, 4726198, 5980977, 4067742, 4067742, 2778740, 2283668]⟩,
⟨53724,136785589627,25044906039,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 166366637, 166366637, 154415326, 98218245, 98218245, 98218245, 166366637, 98218245, 98218245, 98218245, 166366637, 91891302, 73942551, 100205633, 100205633, 140658579, 167862570],[2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2299464, 2299464, 2498577, 4038110, 4038110, 4038110, 2299464, 4038110, 4038110, 4038110, 2299464, 4328811, 5423859, 3954060, 3954060, 2761148, 2274541]⟩,
⟨51492,135452346728,28593004624,0,0,0,0,[150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 146945235, 161833343, 161833343, 109848589, 109848589, 109848589, 146945235, 109848589, 109848589, 109848589, 161833343, 102772453, 71927704, 104032336, 104032336, 140415497, 167696269],[2571561, 2571561, 2571561, 2571561, 2571561, 2571561, 2571561, 2571561, 2623032, 2374991, 2374991, 3590618, 3590618, 3590618, 2623032, 3590618, 3590618, 3590618, 2374991, 3845505, 5584322, 3792939, 3792939, 2766488, 2277312]⟩,
⟨54930,136718639170,25008022029,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 166138997, 166138997, 154225235, 98097334, 98097334, 98097334, 166138997, 98097334, 98097334, 98097334, 166138997, 91778181, 73841376, 100164657, 100164657, 140646372, 167854219],[2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2303257, 2303257, 2501744, 4043224, 4043224, 4043224, 2303257, 4043224, 4043224, 4043224, 2303257, 4334527, 5431917, 3955793, 3955793, 2761416, 2274681]⟩,
⟨51440,133979549516,27364663763,0,0,0,0,[144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 155901528, 155901528, 155901528, 105822216, 105822216, 105822216, 155901528, 105822216, 105822216, 105822216, 155901528, 99005447, 69291277, 100718443, 100718443, 140097424, 167478664],[2685479, 2685479, 2685479, 2685479, 2685479, 2685479, 2685479, 2685479, 2473817, 2473817, 2473817, 3730677, 3730677, 3730677, 2473817, 3730677, 3730677, 3730677, 2473817, 4004818, 5800630, 3932373, 3932373, 2773476, 2280937]⟩,
⟨59598,136177449486,24709816555,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 164298893, 164298893, 152688653, 97119968, 97119968, 97119968, 164298893, 97119968, 97119968, 97119968, 164298893, 90863773, 73023531, 99833439, 99833439, 140547703, 167786716],[2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2333914, 2333914, 2527344, 4084558, 4084558, 4084558, 2333914, 4084558, 4084558, 4084558, 2333914, 4380732, 5497050, 3969801, 3969801, 2763584, 2275805]⟩,
⟨49350,133110400516,22639615179,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 170073047, 170073047, 142019761, 90333852, 90333852, 90333852, 170073047, 90333852, 90333852, 90333852, 170073047, 84514800, 86967597, 97533700, 97533700, 142229991, 168937627],[2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2237714, 2237714, 2731243, 4407509, 4407509, 4407509, 2237714, 4407509, 4407509, 4407509, 2237714, 4723552, 4577607, 4067061, 4067061, 2726624, 2256631]⟩,
⟨29424,164831533218,50663293028,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 227932677, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 182192813, 182192813, 182192813, 202924353, 182192813, 182192813, 182192813, 202924353, 170456466, 119297944, 128663681, 128663681, 146130499, 171606098],[1839006, 1839006, 2231326, 2231326, 1632971, 1839006, 2231326, 1839006, 1839006, 2231326, 1839006, 2089512, 2089512, 2089512, 1839006, 2089512, 2089512, 2089512, 1839006, 2231326, 3289859, 3027512, 3027512, 2640931, 2217435]⟩,
⟨50208,134947547060,24032230894,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 178667459, 146945235, 149196538, 94898753, 94898753, 94898753, 178667459, 94898753, 94898753, 94898753, 170456466, 88785643, 103422509, 99080694, 99080694, 144215200, 170295777],[2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2132110, 2623032, 2585524, 4178497, 4178497, 4178497, 2132110, 4178497, 4178497, 4178497, 2231326, 4485741, 3818013, 4001636, 4001636, 2683010, 2234003]⟩,
⟨47855,137149308774,25245324233,0,0,0,0,[155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 170456466, 170456466, 155448072, 98875139, 98875139, 98875139, 186153864, 98875139, 98875139, 98875139, 186153864, 92505881, 86967597, 100428247, 100428247, 142229991, 168937627],[2475430, 2475430, 2475430, 2475430, 2475430, 2475430, 2475430, 2475430, 2231326, 2231326, 2481372, 4010329, 4010329, 4010329, 2041649, 4010329, 4010329, 4010329, 2041649, 4297756, 4577607, 3944645, 3944645, 2726624, 2256631]⟩,
⟨67749,140440014574,27058250286,0,0,0,0,[166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 178792385, 178792385, 164791466, 104818150, 104818150, 104818150, 178792385, 104818150, 104818150, 104818150, 178792385, 98066061, 79465242, 102442267, 102442267, 141324866, 168318400],[2289017, 2289017, 2289017, 2289017, 2289017, 2289017, 2289017, 2289017, 2130600, 2130600, 2325707, 3765604, 3765604, 3765604, 2130600, 3765604, 3765604, 3765604, 2130600, 4044546, 5033116, 3859469, 3859469, 2746510, 2266947]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_16_0_0 lg mn ≤ 124468432238546902 := by decide +kernel
theorem cert : Cert pk2_24_16_0_0 ![5000000000000,1490000000000,0,0] 124468432238546902 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_16_0_0 124468432238546902 ≤ 126945363881090176 := by decide +kernel
end pk2_24_16_0_0_v

namespace pk2_24_24_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1261277551045,0,0,289510655],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,43828756119,3115236411,118830722],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1062056034],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10990757955,0,272074489],
![0,0,0,0],
![0,412420285162,58298247802,1975247929],
![4209301381747,0,0,0],
![40272959261576,0,0,0],
![0,1073409506285,70879970472,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3009088856255,140463612262,27063774794,370822094]
  | some i => match i.val with
    | 1 => ![449053915356,131880228654,16888605656,402137163]
    | 3 => ![414342917180,132228472171,16809711234,437540770]
    | 4 => ![414342917180,132228472171,16809711234,437540770]
    | 5 => ![2516096997096,133115047497,22629803275,450952637]
    | 7 => ![2785187157916,136808593580,25050001335,404359082]
    | 9 => ![2480730400390,139725765488,32026632240,457938105]
    | 10 => ![2781085183314,136741632244,25013109121,404973468]
    | 12 => ![2345641789390,139725765488,32026632240,484620411]
    | 13 => ![2747928005544,136200354634,24714893347,409939924]
    | 15 => ![3525853170460,133132807358,22644303550,450634181]
    | 16 => ![4129993522361,180213827005,48894715823,361476156]
    | 17 => ![3525853170460,134970252384,24037153059,421226759]
    | 18 => ![3967476835073,137172371819,25250433833,401021038]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131858025286,16884783526,140361184,2767682,103142248,3829866,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 65560191, 65560191, 65560191, 94917294, 65560191, 65560191, 65560191, 94917294, 61336986, 42186504, 86967597, 86967597, 137460021, 165674326],[4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 6139443, 6139443, 6139443, 4177713, 6139443, 6139443, 6139443, 4177713, 6578541, 9653255, 4577607, 4577607, 2831419, 2310998]⟩,
⟨67524,132206212233,16805901920,129511539,3006045,95169554,4167044,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 86457644, 86879971, 137356728, 165603660],[4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 6166000, 6166000, 6166000, 4273245, 6166000, 6166000, 6166000, 4273245, 6606443, 9861104, 4607950, 4582821, 2833689, 2312176]⟩,
⟨67524,132206212233,16805901920,129511539,3006045,95169554,4167044,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 86457644, 86879971, 137356728, 165603660],[4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 6166000, 6166000, 6166000, 4273245, 6166000, 6166000, 6166000, 4273245, 6606443, 9861104, 4607950, 4582821, 2833689, 2312176]⟩,
⟨52162,133092643540,22625104999,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 132653446, 84376293, 84376293, 84376293, 139634400, 84376293, 84376293, 84376293, 139634400, 78941008, 62061264, 93344165, 93344165, 139857820, 167314743],[2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2937018, 4731793, 4731793, 4731793, 2783649, 4731793, 4731793, 4731793, 2783649, 5069396, 6498812, 4255397, 4255397, 2778740, 2283668]⟩,
⟨53724,136785589627,25044905733,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 145123725, 92308209, 92308209, 92308209, 154567944, 92308209, 92308209, 92308209, 154567944, 86361972, 68698559, 96032203, 96032203, 140658579, 167862570],[2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2663050, 4307745, 4307745, 4307745, 2496035, 4307745, 4307745, 4307745, 2496035, 4613643, 5854454, 4130562, 4130562, 2761148, 2274541]⟩,
⟨51492,139702287658,32020410475,0,0,0,0,[137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 115173298, 115173298, 115173298, 137671685, 115173298, 115173298, 115173298, 137671685, 107754157, 61188925, 98285823, 103780928, 139752576, 167242742],[2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 3405396, 3405396, 3405396, 2826769, 3405396, 3405396, 3405396, 2826769, 3663474, 6595618, 4035252, 3802855, 2781053, 2284868]⟩,
⟨54930,136718639170,25008022227,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 144933634, 92187298, 92187298, 92187298, 154340304, 92187298, 92187298, 92187298, 154340304, 86248850, 68597383, 95991228, 95991228, 140646372, 167854219],[2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2667226, 4313854, 4313854, 4313854, 2499827, 4313854, 4313854, 4313854, 2499827, 4620374, 5863642, 4132294, 4132294, 2761416, 2274681]⟩,
⟨51440,139702287658,32020403125,0,0,0,0,[130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 115173298, 115173298, 115173298, 130174742, 115173298, 115173298, 115173298, 130174742, 107754157, 57856868, 96301182, 103780928, 139350579, 166967722],[2991475, 2991475, 2991475, 2991475, 2991475, 2991475, 2991475, 2991475, 2991475, 2991475, 2991475, 3405396, 3405396, 3405396, 2991475, 3405396, 3405396, 3405396, 2991475, 3663474, 6986872, 4119186, 3802855, 2789884, 2289450]⟩,
⟨59598,136177449486,24709816317,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 142276038, 91209931, 91209931, 91209931, 152500200, 91209931, 91209931, 91209931, 152500200, 85334443, 67779539, 95660009, 95660009, 140547703, 167786716],[2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2725613, 4363241, 4363241, 4363241, 2530484, 4363241, 4363241, 4363241, 2530484, 4674782, 5937909, 4146302, 4146302, 2763584, 2275805]⟩,
⟨49350,133110400516,22639614851,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 158946068, 158946068, 132728160, 84423816, 84423816, 84423816, 158946068, 84423816, 84423816, 84423816, 158946068, 78985470, 86967597, 93360270, 93360270, 142862654, 169370454],[2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2423094, 2423094, 2935377, 4728966, 4728966, 4728966, 2423094, 4728966, 4728966, 4728966, 2423094, 5066319, 4577607, 4254584, 4254584, 2712725, 2249420]⟩,
⟨29424,180183772124,48885848711,0,0,0,0,[170456466, 202924353, 170456466, 170456466, 170456466, 229199901, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 101869136, 122515779, 122515779, 144660457, 170600392],[2231326, 1839006, 2231326, 2231326, 2231326, 1622531, 1839006, 1839006, 1839006, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 3883708, 3199723, 3199723, 2673228, 2229587]⟩,
⟨50208,134947547060,24032230776,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 167540480, 167540480, 139904937, 88988717, 88988717, 88988717, 167540480, 88988717, 88988717, 88988717, 167540480, 83256313, 86967597, 94907264, 94907264, 142862654, 169370454],[2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2279908, 2279908, 2777705, 4475480, 4475480, 4475480, 2279908, 4475480, 4475480, 4475480, 2279908, 4798434, 4577607, 4178137, 4178137, 2712725, 2249420]⟩,
⟨47855,137149308774,25245324003,0,0,0,0,[155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 175026885, 146945235, 146156471, 92965103, 92965103, 92965103, 175026885, 92965103, 92965103, 92965103, 175026885, 86976551, 97860548, 96254817, 96254817, 144176839, 170269533],[2475430, 2475430, 2475430, 2475430, 2475430, 2475430, 2475430, 2475430, 2176100, 2623032, 2640361, 4274551, 4274551, 4274551, 2176100, 4274551, 4274551, 4274551, 2176100, 4577155, 4053238, 4121147, 4121147, 2683853, 2234441]⟩,
⟨67749,140440014574,27058250603,0,0,0,0,[166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 155499865, 98908114, 98908114, 98908114, 129133695, 98908114, 98908114, 98908114, 166993692, 92536730, 74221250, 98268838, 98268838, 141324866, 168318400],[2289017, 2289017, 2289017, 2289017, 2289017, 2289017, 2289017, 2289017, 2289017, 2289017, 2480509, 4008934, 4008934, 4008934, 3014346, 4008934, 4008934, 4008934, 2289017, 4296197, 5401664, 4035970, 4035970, 2746510, 2266947]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_24_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_24_8_0 lg mn ≤ 122350640619824537 := by decide +kernel
theorem cert : Cert pk2_24_24_8_0 ![5000000000000,1490000000000,0,0] 122350640619824537 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_24_8_0 122350640619824537 ≤ 124827572262367811 := by decide +kernel
end pk2_24_24_8_0_v

namespace pk2_24_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1261277551045,0,0,318317578],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,70847332220,4426967500,90023799],
![0,0,0,0],
![0,0,0,0],
![0,0,0,942987909],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7391155659,0,254730302],
![0,0,0,0],
![0,447991753078,59532894289,1983042663],
![5604830494866,0,0,0],
![40353840726048,0,0,0],
![0,992922567131,72256315612,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3009088856255,140463612262,27063774511,370822094]
  | some i => match i.val with
    | 1 => ![449053936078,131880149148,16888605861,402137460]
    | 3 => ![414342917180,132228883861,16809711324,437540770]
    | 4 => ![414342917180,132228883861,16809711324,437540770]
    | 5 => ![2516096997096,133115047497,22629803480,450952637]
    | 7 => ![2785187157916,136808593580,25050001518,404359082]
    | 9 => ![2647832226729,134566362822,29584376029,424932527]
    | 10 => ![2781085183314,136741632244,25013108972,404973468]
    | 12 => ![2596614442624,134002097569,29025463110,435048920]
    | 13 => ![2747928005544,136200354634,24714893462,409939774]
    | 15 => ![3259750976044,133132807358,22644303755,450634181]
    | 16 => ![4516889448388,164427764221,47582989929,297920115]
    | 17 => ![3525853170460,134970252384,24037153054,421226759]
    | 18 => ![3299685586737,137172371819,25250433940,401021038]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131857945793,16884783731,140361184,2767682,103142248,3829866,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 69859219, 69859219, 69859219, 94917294, 69859219, 69859219, 69859219, 94917294, 65359085, 42186504, 89795764, 89795764, 141853527, 170031171],[4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 5749057, 5749057, 5749057, 4177713, 5749057, 5749057, 5749057, 4177713, 6160099, 9653255, 4434699, 4434699, 2734895, 2238412]⟩,
⟨67524,132206623856,16805902010,129511539,3006045,95169554,4167044,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 69600652, 69600652, 69600652, 92990958, 69600652, 69600652, 69600652, 92990958, 65117175, 41330334, 89369676, 89708138, 141750234, 169960505],[4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 5772537, 5772537, 5772537, 4273245, 5772537, 5772537, 5772537, 4273245, 6184945, 9861104, 4456230, 4439127, 2737165, 2239589]⟩,
⟨67524,132206623856,16805902010,129511539,3006045,95169554,4167044,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 69600652, 69600652, 69600652, 92990958, 69600652, 69600652, 69600652, 92990958, 65117175, 41330334, 89369676, 89708138, 141750234, 169960505],[4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 5772537, 5772537, 5772537, 4273245, 5772537, 5772537, 5772537, 4273245, 6184945, 9861104, 4456230, 4439127, 2737165, 2239589]⟩,
⟨52162,133092643540,22625105204,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139412254, 88675322, 88675322, 88675322, 139634400, 88675322, 88675322, 88675322, 139634400, 82963108, 62061264, 96172332, 96172332, 144251326, 171671588],[2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2788529, 4491316, 4491316, 4491316, 2783649, 4491316, 4491316, 4491316, 2783649, 4815880, 6498812, 4124635, 4124635, 2682216, 2216643]⟩,
⟨53724,136785589627,25044905916,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 151882533, 96607237, 96607237, 96607237, 154567944, 96607237, 96607237, 96607237, 154567944, 90384071, 68698559, 98860370, 98860370, 145052085, 172219415],[2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2540775, 4106242, 4106242, 4106242, 2496035, 4106242, 4106242, 4106242, 2496035, 4404972, 5854454, 4010954, 4010954, 2664624, 2210024]⟩,
⟨51492,134543723108,29578550993,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 111468119, 111468119, 111468119, 146945235, 111468119, 111468119, 111468119, 146945235, 104287657, 65310604, 101303860, 103896557, 144643344, 171939781],[2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 3534282, 3534282, 3534282, 2623032, 3534282, 3534282, 3534282, 2623032, 3784057, 6165078, 3907614, 3797965, 2673604, 2213403]⟩,
⟨54930,136718639170,25008022077,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 151692442, 96486327, 96486327, 96486327, 154340304, 96486327, 96486327, 96486327, 154340304, 90270950, 68597383, 98819394, 98819394, 145039878, 172211064],[2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2543942, 4111356, 4111356, 4111356, 2499827, 4111356, 4111356, 4111356, 2499827, 4410688, 5863642, 4012686, 4012686, 2664892, 2210125]⟩,
⟨51440,133979549516,29019721517,0,0,0,0,[144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 109636347, 109636347, 109636347, 144102835, 109636347, 109636347, 109636347, 144102835, 102573883, 64047284, 100675147, 103275790, 144490930, 171835509],[2685479, 2685479, 2685479, 2685479, 2685479, 2685479, 2685479, 2685479, 2685479, 2685479, 2685479, 3598001, 3598001, 3598001, 2685479, 3598001, 3598001, 3598001, 2685479, 3853903, 6294832, 3934204, 3824218, 2676952, 2214663]⟩,
⟨59598,136177449486,24709816432,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 149700765, 95508960, 95508960, 95508960, 152500200, 95508960, 95508960, 95508960, 152500200, 89356542, 67779539, 98488176, 98488176, 144941209, 172143561],[2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2577124, 4152690, 4152690, 4152690, 2530484, 4152690, 4152690, 4152690, 2530484, 4456893, 5937909, 4026694, 4026694, 2667060, 2210940]⟩,
⟨49350,133110400516,22639615056,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 167039949, 167039949, 139486968, 88722845, 88722845, 88722845, 167039949, 88722845, 88722845, 88722845, 146945235, 83007569, 80404006, 96188437, 96188437, 146464293, 173185555],[2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2288247, 2288247, 2786888, 4488914, 4488914, 4488914, 2288247, 4488914, 4488914, 4488914, 2623032, 4813234, 4968150, 4123954, 4123954, 2633598, 2198350]⟩,
⟨29424,164400273694,47574335900,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 226965281, 202924353, 226965281, 170456466, 250671240, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476141, 111412188, 123887053, 123887053, 150205288, 175744899],[1839006, 1839006, 1839006, 1839006, 1839006, 1640941, 1839006, 1640941, 2231326, 1445636, 1839006, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 1839006, 2414262, 3536228, 3161312, 3161312, 2568718, 2167424]⟩,
⟨50208,134947547060,24032230771,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 175634361, 170456466, 146663745, 93287745, 93287745, 93287745, 175634361, 93287745, 93287745, 93287745, 170456466, 87278412, 86967597, 97735431, 97735431, 147256160, 173727299],[2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2168760, 2231326, 2629216, 4258248, 4258248, 4258248, 2168760, 4258248, 4258248, 4258248, 2231326, 4561902, 4577607, 4058529, 4058529, 2617852, 2191804]⟩,
⟨47855,137149308774,25245324110,0,0,0,0,[155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 183120766, 183120766, 152915279, 97264131, 97264131, 97264131, 170456466, 97264131, 97264131, 97264131, 170456466, 90998650, 81389015, 99082984, 99082984, 146583130, 173266856],[2475430, 2475430, 2475430, 2475430, 2475430, 2475430, 2475430, 2475430, 2078299, 2078299, 2523569, 4078461, 4078461, 4078461, 2231326, 4078461, 4078461, 4078461, 2231326, 4373917, 4909540, 4001539, 4001539, 2630987, 2197367]⟩,
⟨67749,140440014574,27058250320,0,0,0,0,[166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 162258673, 103207142, 103207142, 103207142, 146945235, 103207142, 103207142, 103207142, 166993692, 96558830, 74221250, 101097004, 101097004, 145718372, 172675245],[2289017, 2289017, 2289017, 2289017, 2289017, 2289017, 2289017, 2289017, 2289017, 2289017, 2367904, 3827121, 3827121, 3827121, 2623032, 3827121, 3827121, 3827121, 2289017, 4108290, 5401664, 3916363, 3916363, 2649986, 2204516]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_8_0_0 lg mn ≤ 125025237788827839 := by decide +kernel
theorem cert : Cert pk2_24_8_0_0 ![5000000000000,1490000000000,0,0] 125025237788827839 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_8_0_0 125025237788827839 ≤ 127502169431371113 := by decide +kernel
end pk2_24_8_0_0_v

namespace pk2_24_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1261277551045,0,0,289510655],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,43828756119,3115236411,118830722],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1062056034],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10990757955,0,272074489],
![0,0,0,0],
![0,467452254152,65258439715,1623687336],
![6004192415984,0,0,0],
![39954478804931,0,0,0],
![0,996881039863,67842501275,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3009088856255,140463612262,27063774365,370822094]
  | some i => match i.val with
    | 1 => ![449053932050,131880149148,16888605816,402137289]
    | 3 => ![414342917180,132228883861,16809711234,437540770]
    | 4 => ![414342917180,132228883861,16809711234,437540770]
    | 5 => ![2516096997096,133115047497,22629803435,450952637]
    | 7 => ![2785187157916,136808593580,25050001473,404359082]
    | 9 => ![2565909781953,137674773005,30781704398,441113699]
    | 10 => ![2781085183314,136741632244,25013109281,404973468]
    | 12 => ![2594782169918,134077412112,29047373005,435410810]
    | 13 => ![2747928005544,136200354634,24714893417,409939774]
    | 15 => ![3259750976044,133132807358,22644303710,450634181]
    | 16 => ![3656529870156,180213827005,48894715976,361476156]
    | 17 => ![3980367792827,134970252384,24037153059,421226759]
    | 18 => ![3967476835073,137172371819,25250433895,401021038]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131857945793,16884783686,140361184,2767682,103142248,3829866,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 65560191, 65560191, 65560191, 94917294, 65560191, 65560191, 65560191, 94917294, 61336986, 42186504, 94698049, 94698049, 141853527, 170031171],[4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 6139443, 6139443, 6139443, 4177713, 6139443, 6139443, 6139443, 4177713, 6578541, 9653255, 4186985, 4186985, 2734895, 2238412]⟩,
⟨67524,132206623856,16805901920,129511539,3006045,95169554,4167044,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 94271961, 94610423, 141750234, 169960505],[4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 6166000, 6166000, 6166000, 4273245, 6166000, 6166000, 6166000, 4273245, 6606443, 9861104, 4208516, 4191413, 2737165, 2239589]⟩,
⟨67524,132206623856,16805901920,129511539,3006045,95169554,4167044,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 94271961, 94610423, 141750234, 169960505],[4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 6166000, 6166000, 6166000, 4273245, 6166000, 6166000, 6166000, 4273245, 6606443, 9861104, 4208516, 4191413, 2737165, 2239589]⟩,
⟨52162,133092643540,22625105159,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 132653446, 84376293, 84376293, 84376293, 139634400, 84376293, 84376293, 84376293, 139634400, 78941008, 62061264, 101074617, 101074617, 144251326, 171671588],[2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2937018, 4731793, 4731793, 4731793, 2783649, 4731793, 4731793, 4731793, 2783649, 5069396, 6498812, 3917309, 3917309, 2682216, 2216643]⟩,
⟨53724,136785589627,25044905871,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 145123725, 92308209, 92308209, 92308209, 154567944, 92308209, 92308209, 92308209, 154567944, 86361972, 68698559, 103762655, 103762655, 145052085, 172219415],[2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2663050, 4307745, 4307745, 4307745, 2496035, 4307745, 4307745, 4307745, 2496035, 4613643, 5854454, 3803628, 3803628, 2664624, 2210024]⟩,
⟨51492,137651628346,30775684863,0,0,0,0,[142398830, 142398830, 142398830, 142398830, 142398830, 142398830, 142398830, 142398830, 142398830, 142398830, 142398830, 111093194, 111093194, 111093194, 142398830, 111093194, 111093194, 111093194, 142398830, 103936881, 63289930, 105200522, 110128677, 144399559, 171772999],[2722915, 2722915, 2722915, 2722915, 2722915, 2722915, 2722915, 2722915, 2722915, 2722915, 2722915, 3547324, 3547324, 3547324, 2722915, 3547324, 3547324, 3547324, 2722915, 3796259, 6372618, 3752303, 3580875, 2678960, 2215418]⟩,
⟨54930,136718639170,25008022387,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 144933634, 92187298, 92187298, 92187298, 154340304, 92187298, 92187298, 92187298, 154340304, 86248850, 68597383, 103721680, 103721680, 145039878, 172211064],[2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2667226, 4313854, 4313854, 4313854, 2499827, 4313854, 4313854, 4313854, 2499827, 4620374, 5863642, 3805361, 3805361, 2664892, 2210125]⟩,
⟨51440,134054851824,29041627853,0,0,0,0,[144001154, 144001154, 144001154, 144001154, 144001154, 144001154, 144001154, 144001154, 144001154, 144001154, 144001154, 103936881, 103936881, 103936881, 144001154, 103936881, 103936881, 103936881, 144001154, 98618965, 64002091, 105554941, 108202410, 144485477, 171831779],[2687713, 2687713, 2687713, 2687713, 2687713, 2687713, 2687713, 2687713, 2687713, 2687713, 2687713, 3796259, 3796259, 3796259, 2687713, 3796259, 3796259, 3796259, 2687713, 4021163, 6299473, 3739974, 3647881, 2677072, 2214708]⟩,
⟨59598,136177449486,24709816387,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 143397052, 91209931, 91209931, 91209931, 152500200, 91209931, 91209931, 91209931, 152500200, 85334443, 67779539, 103390461, 103390461, 144941209, 172143561],[2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2700984, 4363241, 4363241, 4363241, 2530484, 4363241, 4363241, 4363241, 2530484, 4674782, 5937909, 3819368, 3819368, 2667060, 2210940]⟩,
⟨49350,133110400516,22639615011,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 158946068, 158946068, 132728160, 84423816, 84423816, 84423816, 158946068, 84423816, 84423816, 84423816, 146945235, 78985470, 80404006, 101090722, 101090722, 146464293, 173185555],[2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2423094, 2423094, 2935377, 4728966, 4728966, 4728966, 2423094, 4728966, 4728966, 4728966, 2623032, 5066319, 4968150, 3916628, 3916628, 2633598, 2198350]⟩,
⟨29424,180183772124,48885848864,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476139, 90190826, 118588204, 130246231, 147645028, 173993337],[1839006, 2231326, 1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 2231326, 2414262, 4414737, 3309740, 2989904, 2611373, 2188589]⟩,
⟨50208,134947547060,24032230776,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 167540480, 167540480, 139904937, 88988717, 88988717, 88988717, 167540480, 88988717, 88988717, 88988717, 167540480, 83256313, 98178517, 102637716, 102637716, 148608706, 174652622],[2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2279908, 2279908, 2777705, 4475480, 4475480, 4475480, 2279908, 4475480, 4475480, 4475480, 2279908, 4798434, 4039790, 3851203, 3851203, 2595318, 2180623]⟩,
⟨47855,137149308774,25245324065,0,0,0,0,[155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 170456466, 170456466, 146156471, 92965103, 92965103, 92965103, 170456466, 92965103, 92965103, 92965103, 175026885, 86976551, 97860548, 103985269, 103985269, 148570345, 174626378],[2475430, 2475430, 2475430, 2475430, 2475430, 2475430, 2475430, 2475430, 2231326, 2231326, 2640361, 4274551, 4274551, 4274551, 2231326, 4274551, 4274551, 4274551, 2176100, 4577155, 4053238, 3794576, 3794576, 2595957, 2180940]⟩,
⟨67749,140440014574,27058250174,0,0,0,0,[166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 155499865, 98908114, 98908114, 98908114, 166993692, 98908114, 98908114, 98908114, 166993692, 92536730, 74221250, 105999289, 105999289, 145718372, 172675245],[2289017, 2289017, 2289017, 2289017, 2289017, 2289017, 2289017, 2289017, 2289017, 2289017, 2480509, 4008934, 4008934, 4008934, 2289017, 4008934, 4008934, 4008934, 2289017, 4296197, 5401664, 3724518, 3724518, 2649986, 2204516]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_24_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_8_8_0 lg mn ≤ 123889885994579828 := by decide +kernel
theorem cert : Cert pk2_24_8_8_0 ![5000000000000,1490000000000,0,0] 123889885994579828 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_8_8_0 123889885994579828 ≤ 126366817637123102 := by decide +kernel
end pk2_24_8_8_0_v

namespace pk2_25_16_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1261277551045,0,0,274654277],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![212602724777,95349401493,4935031566,80091704],
![0,0,0,0],
![0,0,0,0],
![0,0,0,952041808],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8895055659,0,247704068],
![0,0,0,0],
![0,313360611767,56426994994,2163227973],
![3049016345776,0,0,0],
![39520873415654,0,0,0],
![0,1148024066124,66414549790,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2814810674414,137292171615,25316435555,399921916]
  | some i => match i.val with
    | 1 => ![449053904320,131652463610,16940052280,402137247]
    | 3 => ![414342921272,132228447923,16809711360,437540770]
    | 4 => ![414342921272,132228447923,16809711360,437540770]
    | 5 => ![2516096997096,133115064761,22629803286,452529067]
    | 7 => ![2785187157916,136808593580,25050001448,404359082]
    | 9 => ![2703500911346,135475129886,28770756282,416594306]
    | 10 => ![2781085183314,136741632244,25013109256,404973512]
    | 12 => ![2596614442624,134002132358,29025463110,435048920]
    | 13 => ![2747928005544,136200354634,24714893392,409939774]
    | 15 => ![3866318748446,133132835730,22644303577,450634713]
    | 16 => ![5022754623035,181341193136,55239246298,361476156]
    | 17 => ![3299123658951,134970252384,24037153372,421226759]
    | 18 => ![3283282109090,136548138502,24906506376,406748737]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131630297241,16936221793,140361184,2767682,103142248,3829866,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 106715987, 106715987, 106715987, 71692935, 71692935, 71692935, 106715987, 71692935, 71692935, 71692935, 106715987, 67074678, 47430497, 86967597, 86967601, 132401847, 160657571],[4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 3699587, 3699587, 3699587, 5603019, 5603019, 5603019, 3699587, 5603019, 5603019, 5603019, 3699587, 6001916, 8566579, 4577607, 4577607, 2942546, 2394579]⟩,
⟨67524,132206187989,16805902046,129511539,3006045,95169554,4167044,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 104789651, 104789651, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66675019, 46574327, 86562480, 86822836, 132298554, 160586905],[4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 3766595, 3766595, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 6038208, 8728814, 4601712, 4586221, 2944815, 2395757]⟩,
⟨67524,132206187989,16805902046,129511539,3006045,95169554,4167044,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 104789651, 104789651, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66675019, 46574327, 86562480, 86822836, 132298554, 160586905],[4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 3766595, 3766595, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 6038208, 8728814, 4601712, 4586221, 2944815, 2395757]⟩,
⟨52162,133092660801,22625105010,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 151433093, 151433093, 142030098, 90340427, 90340427, 90340427, 151433093, 90340427, 90340427, 90340427, 151433093, 84520952, 67305257, 91898900, 93287029, 134799646, 162297988],[2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2548263, 2548263, 2731016, 4407177, 4407177, 4407177, 2548263, 4407177, 4407177, 4407177, 2548263, 4723186, 5980977, 4328427, 4258284, 2889867, 2367249]⟩,
⟨53724,136785589627,25044905846,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 166366637, 166366637, 154500377, 98272342, 98272342, 98272342, 166366637, 98272342, 98272342, 98272342, 166366637, 91941915, 73942551, 95975063, 95975067, 135600405, 162845815],[2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2299464, 2299464, 2497160, 4035822, 4035822, 4035822, 2299464, 4035822, 4035822, 4035822, 2299464, 4326254, 5423859, 4132978, 4132978, 2872275, 2358122]⟩,
⟨51492,135452342547,28765063415,0,0,0,0,[150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 161833343, 161833343, 161833343, 109848589, 109848589, 109848589, 161833343, 109848589, 109848589, 109848589, 161833343, 103350729, 71927704, 95999907, 100107593, 135357323, 162679514],[2571561, 2571561, 2571561, 2571561, 2571561, 2571561, 2571561, 2571561, 2374991, 2374991, 2374991, 3590618, 3590618, 3590618, 2374991, 3590618, 3590618, 3590618, 2374991, 3821049, 5584322, 4131927, 3958206, 2877615, 2360893]⟩,
⟨54930,136718639170,25008022362,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 166138997, 166138997, 154310286, 98151432, 98151432, 98151432, 146945235, 98151432, 98151432, 98151432, 166138997, 91828794, 73841376, 95934088, 95934092, 135588198, 162837464],[2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2303257, 2303257, 2500327, 4040936, 4040936, 4040936, 2623032, 4040936, 4040936, 4040936, 2303257, 4331970, 5431917, 4134711, 4134711, 2872543, 2358262]⟩,
⟨51440,133979584299,29019721517,0,0,0,0,[144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 155901528, 155901528, 155901528, 105822216, 105822216, 105822216, 155901528, 105822216, 105822216, 105822216, 155901528, 104131727, 69291277, 93979369, 100390488, 135039250, 162461909],[2685479, 2685479, 2685479, 2685479, 2685479, 2685479, 2685479, 2685479, 2473817, 2473817, 2473817, 3730677, 3730677, 3730677, 2473817, 3730677, 3730677, 3730677, 2473817, 3789482, 5800630, 4223300, 3946242, 2884603, 2364518]⟩,
⟨59598,136177449486,24709816362,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 164298893, 164298893, 152773704, 97174065, 97174065, 97174065, 164298893, 97174065, 97174065, 97174065, 164298893, 90914386, 73023531, 95602869, 95602873, 135489529, 162769961],[2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2333914, 2333914, 2525927, 4082270, 4082270, 4082270, 2333914, 4082270, 4082270, 4082270, 2333914, 4378175, 5497050, 4148719, 4148719, 2874710, 2359386]⟩,
⟨49350,133110428884,22639614878,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 170174898, 170174898, 142104812, 90387950, 90387950, 90387950, 170174898, 90387950, 90387950, 90387950, 170174898, 84565413, 100609411, 91940558, 93303134, 138817639, 165046835],[2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2236017, 2236017, 2729375, 4404776, 4404776, 4404776, 2236017, 4404776, 4404776, 4404776, 2236017, 4720540, 3936984, 4326322, 4257471, 2801593, 2321453]⟩,
⟨29424,181310955121,55229348554,0,0,0,0,[250671240, 170456466, 202924353, 170456466, 202924353, 250671240, 170456466, 202924353, 250671240, 170456466, 250671240, 197214054, 197214054, 197214054, 202924353, 197214054, 146945235, 197214054, 202924353, 184510082, 129133695, 129133695, 129505314, 142258963, 167401164],[1445636, 2231326, 1839006, 2231326, 1839006, 1445636, 2231326, 1839006, 1445636, 2231326, 1445636, 1908005, 1908005, 1908005, 1839006, 1908005, 2623032, 1908005, 1839006, 2061512, 3014346, 3014346, 3006182, 2725988, 2282229]⟩,
⟨50208,134947547060,24032231089,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 178769310, 146945235, 149281589, 94952851, 94952851, 94952851, 146945235, 94952851, 94952851, 94952851, 178769310, 88836256, 86619150, 94850124, 94850129, 137129778, 163892112],[2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2130879, 2623032, 2584107, 4176209, 4176209, 4176209, 2623032, 4176209, 4176209, 4176209, 2130879, 4483183, 4598340, 4180554, 4180553, 2838675, 2340691]⟩,
⟨47855,136525176859,24901452415,0,0,0,0,[153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 184133552, 170456466, 153761007, 97802055, 97802055, 97802055, 184133552, 97802055, 97802055, 97802055, 170456466, 91501922, 86228407, 95815687, 95815692, 137082637, 163859861],[2510786, 2510786, 2510786, 2510786, 2510786, 2510786, 2510786, 2510786, 2066061, 2231326, 2509479, 4055711, 4055711, 4055711, 2066061, 4055711, 4055711, 4055711, 2231326, 4348486, 4621590, 4139718, 4139718, 2839710, 2341228]⟩,
⟨60285,137269089109,25311234405,0,0,0,0,[156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 168010637, 168010637, 155873202, 99145549, 99145549, 99145549, 168010637, 99145549, 99145549, 99145549, 168010637, 92758873, 74673236, 96270983, 96270987, 135688558, 162906124],[2468645, 2468645, 2468645, 2468645, 2468645, 2468645, 2468645, 2468645, 2272075, 2272075, 2474289, 3998893, 3998893, 3998893, 2272075, 3998893, 3998893, 3998893, 2272075, 4284972, 5365667, 4120463, 4120463, 2870338, 2357118]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_25_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_16_16_0 lg mn ≤ 119203776206866347 := by decide +kernel
theorem cert : Cert pk2_25_16_16_0 ![5000000000000,1490000000000,0,0] 119203776206866347 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_16_16_0 119203776206866347 ≤ 121597146571606393 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1261277551045,0,0,318317578],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,70847332220,4426967500,90023799],
![0,0,0,0],
![0,0,0,0],
![0,0,0,942987909],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7391155659,0,254730302],
![0,0,0,0],
![0,389001311356,56986516713,2111660241],
![4209301381747,0,0,0],
![40272959261576,0,0,0],
![0,1073409506285,70879970472,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2814810674414,137292171615,25316435456,399921916]
  | some i => match i.val with
    | 1 => ![449053915356,131880228654,16888605656,402137172]
    | 3 => ![414342917180,132228472171,16809711324,437540770]
    | 4 => ![414342917180,132228472171,16809711324,437540770]
    | 5 => ![2516096997096,133115047497,22629803320,450952637]
    | 7 => ![2785187157916,136808593580,25050001313,404359082]
    | 9 => ![2658426269683,134739307219,29429540232,423345753]
    | 10 => ![2781085183314,136741632244,25013109121,404973516]
    | 12 => ![2596614442624,134002097569,29025463432,435048920]
    | 13 => ![2747928005544,136200354634,24714893273,409939774]
    | 15 => ![3259750976044,133132807358,22644303591,450634181]
    | 16 => ![4030826988516,164427764221,47582989770,361476156]
    | 17 => ![3164786594763,134970252384,24037153008,421226759]
    | 18 => ![3261445718824,136548138502,24906506667,406748723]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131858025286,16884783526,140361184,2767682,103142248,3829866,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 69859219, 69859219, 69859219, 94917294, 69859219, 69859219, 69859219, 94917294, 65359085, 42186504, 86967597, 86967597, 137460021, 165674326],[4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 5749057, 5749057, 5749057, 4177713, 5749057, 5749057, 5749057, 4177713, 6160099, 9653255, 4577607, 4577607, 2831419, 2310998]⟩,
⟨67524,132206212233,16805902010,129511539,3006045,95169554,4167044,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 69600652, 69600652, 69600652, 92990958, 69600652, 69600652, 69600652, 92990958, 65117175, 41330334, 86457644, 86879971, 137356728, 165603660],[4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 5772537, 5772537, 5772537, 4273245, 5772537, 5772537, 5772537, 4273245, 6184945, 9861104, 4607950, 4582821, 2833689, 2312176]⟩,
⟨67524,132206212233,16805902010,129511539,3006045,95169554,4167044,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 69600652, 69600652, 69600652, 92990958, 69600652, 69600652, 69600652, 92990958, 65117175, 41330334, 86457644, 86879971, 137356728, 165603660],[4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 5772537, 5772537, 5772537, 4273245, 5772537, 5772537, 5772537, 4273245, 6184945, 9861104, 4607950, 4582821, 2833689, 2312176]⟩,
⟨52162,133092643540,22625105044,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139412254, 88675322, 88675322, 88675322, 139634400, 88675322, 88675322, 88675322, 139634400, 82963108, 62061264, 93344165, 93344165, 139857820, 165603660],[2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2788529, 4491316, 4491316, 4491316, 2783649, 4491316, 4491316, 4491316, 2783649, 4815880, 6498812, 4255397, 4255397, 2778740, 2312176]⟩,
⟨53724,136785589627,25044905711,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 151882533, 96607237, 96607237, 96607237, 154567944, 96607237, 96607237, 96607237, 154567944, 90384071, 68698559, 96032203, 96032203, 140658579, 167862570],[2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2540775, 4106242, 4106242, 4106242, 2496035, 4106242, 4106242, 4106242, 2496035, 4404972, 5854454, 4130562, 4130562, 2761148, 2274541]⟩,
⟨51492,134716639410,29423740348,0,0,0,0,[147533166, 147533166, 147533166, 147533166, 147533166, 147533166, 147533166, 147533166, 147533166, 147533166, 147533166, 110960662, 110960662, 110960662, 147533166, 110960662, 110960662, 110960662, 147533166, 103812890, 65571913, 100896419, 100896419, 140281363, 167604504],[2613237, 2613237, 2613237, 2613237, 2613237, 2613237, 2613237, 2613237, 2613237, 2613237, 2613237, 3551934, 3551934, 3551934, 2613237, 3551934, 3551934, 3551934, 2613237, 3801503, 6138379, 3924846, 3924846, 2769435, 2278841]⟩,
⟨54930,136718639170,25008022227,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 151237347, 96486327, 96486327, 96486327, 154340304, 96486327, 96486327, 96486327, 154340304, 90270950, 68597383, 95991228, 95991228, 140646372, 167854219],[2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2551524, 4111356, 4111356, 4111356, 2499827, 4111356, 4111356, 4111356, 2499827, 4410688, 5863642, 4132294, 4132294, 2761416, 2274681]⟩,
⟨51440,133979549516,29019721839,0,0,0,0,[144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 109636347, 109636347, 109636347, 144102835, 109636347, 109636347, 109636347, 144102835, 102573883, 64047284, 99988319, 100447624, 140097424, 167478664],[2685479, 2685479, 2685479, 2685479, 2685479, 2685479, 2685479, 2685479, 2685479, 2685479, 2685479, 3598001, 3598001, 3598001, 2685479, 3598001, 3598001, 3598001, 2685479, 3853903, 6294832, 3963251, 3943826, 2773476, 2280937]⟩,
⟨59598,136177449486,24709816243,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 149700765, 95508960, 95508960, 95508960, 152500200, 95508960, 95508960, 95508960, 152500200, 89356542, 67779539, 95660009, 95660009, 140547703, 167786716],[2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2577124, 4152690, 4152690, 4152690, 2530484, 4152690, 4152690, 4152690, 2530484, 4456893, 5937909, 4146302, 4146302, 2763584, 2275805]⟩,
⟨49350,133110400516,22639614892,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 146945235, 167039949, 139486968, 88722845, 88722845, 88722845, 167039949, 88722845, 88722845, 88722845, 146945235, 83007569, 80404006, 93360270, 93360270, 142070787, 168828710],[2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2623032, 2288247, 2786888, 4488914, 4488914, 4488914, 2288247, 4488914, 4488914, 4488914, 2623032, 4813234, 4968150, 4254584, 4254584, 2730122, 2258445]⟩,
⟨29424,164400273694,47574335741,0,0,0,0,[170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 223696514, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 99423126, 121058886, 121058886, 144365357, 170398504],[2231326, 2231326, 2231326, 1839006, 1839006, 1839006, 2231326, 1839006, 2231326, 1667871, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 3987154, 3240533, 3240533, 2679711, 2232292]⟩,
⟨50208,134947547060,24032230725,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 175634361, 175634361, 146663745, 93287745, 93287745, 93287745, 175634361, 93287745, 93287745, 93287745, 175634361, 87278412, 78061642, 94907264, 94907264, 141788192, 168635377],[2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2168760, 2168760, 2629216, 4258248, 4258248, 4258248, 2168760, 4258248, 4258248, 4258248, 2168760, 4561902, 5130252, 4178137, 4178137, 2736331, 2261666]⟩,
⟨47855,136525176859,24901452706,0,0,0,0,[153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 170456466, 180998603, 151143163, 96136949, 96136949, 96136949, 180998603, 96136949, 96136949, 96136949, 180998603, 89944078, 80445808, 95872828, 95872828, 142075830, 168832160],[2510786, 2510786, 2510786, 2510786, 2510786, 2510786, 2510786, 2510786, 2231326, 2103942, 2553093, 4126132, 4126132, 4126132, 2103942, 4126132, 4126132, 4126132, 2103942, 4427205, 4965662, 4137302, 4137302, 2730011, 2258388]⟩,
⟨60285,137269089109,25311234306,0,0,0,0,[156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 153255358, 97480444, 97480444, 97480444, 146945235, 97480444, 97480444, 97480444, 156211944, 91201028, 69429243, 96328123, 96328123, 140746732, 167922879],[2468645, 2468645, 2468645, 2468645, 2468645, 2468645, 2468645, 2468645, 2468645, 2468645, 2517903, 4069313, 4069313, 4069313, 2623032, 4069313, 4069313, 4069313, 2468645, 4363691, 5788102, 4118047, 4118047, 2759211, 2273537]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_0_0 lg mn ≤ 120053160742853561 := by decide +kernel
theorem cert : Cert pk2_25_24_0_0 ![5000000000000,1490000000000,0,0] 120053160742853561 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_0_0 120053160742853561 ≤ 122446531107593607 := by decide +kernel
end pk2_25_24_0_0_v

namespace pk2_25_24_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1261277551045,0,0,289510655],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,43828756119,3115236411,118830722],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1062056034],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10990757955,0,272074489],
![0,0,0,0],
![0,362474150925,52416164651,2325099980],
![2879437472174,0,0,0],
![39903055014033,0,0,0],
![0,1148108107267,72245175287,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2814810674414,137292171615,25316435707,399921916]
  | some i => match i.val with
    | 1 => ![449053904320,131879826386,16888605943,402137281]
    | 3 => ![414342933181,132228561099,16809711234,437541180]
    | 4 => ![414342933181,132228561099,16809711234,437541180]
    | 5 => ![2516096997096,133115047497,22629803562,450952637]
    | 7 => ![2785187157916,136808593580,25050001600,404359082]
    | 9 => ![2480730400390,139725765488,32026632047,457938105]
    | 10 => ![2781085183314,136741632244,25013109020,404973468]
    | 12 => ![2345641789390,139725765488,32026632047,484620411]
    | 13 => ![2747928005544,136200354634,24714893544,409939924]
    | 15 => ![3259750976044,133132807358,22644303837,450634181]
    | 16 => ![4213824360041,180213827005,48894716103,361476156]
    | 17 => ![3299123658951,134970252384,24037153136,421226759]
    | 18 => ![3147602321495,134566362822,25194329591,424932527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131857623084,16884783813,140361184,2767682,103142248,3829866,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 65560191, 65560191, 65560191, 94917294, 65560191, 65560191, 65560191, 94917294, 61336986, 42186504, 80434564, 80434569, 132401847, 160657571],[4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 6139443, 6139443, 6139443, 4177713, 6139443, 6139443, 6139443, 4177713, 6578541, 9653255, 4966331, 4966331, 2942546, 2394579]⟩,
⟨67524,132206301147,16805901920,129511539,3006045,95169554,4167044,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 79861856, 80346943, 132298554, 160586905],[4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 6166000, 6166000, 6166000, 4273245, 6166000, 6166000, 6166000, 4273245, 6606443, 9861104, 5005669, 4972099, 2944815, 2395757]⟩,
⟨67524,132206301147,16805901920,129511539,3006045,95169554,4167044,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 79861856, 80346943, 132298554, 160586905],[4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 6166000, 6166000, 6166000, 4273245, 6166000, 6166000, 6166000, 4273245, 6606443, 9861104, 5005669, 4972099, 2944815, 2395757]⟩,
⟨52162,133092643540,22625105286,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 132653446, 84376293, 84376293, 84376293, 139634400, 84376293, 84376293, 84376293, 139634400, 78941008, 62061264, 86811132, 86811137, 134799646, 162297988],[2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2937018, 4731793, 4731793, 4731793, 2783649, 4731793, 4731793, 4731793, 2783649, 5069396, 6498812, 4586917, 4586917, 2889867, 2367249]⟩,
⟨53724,136785589627,25044905998,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 145123725, 92308209, 92308209, 92308209, 154567944, 92308209, 92308209, 92308209, 154567944, 86361972, 68698559, 89499170, 89499175, 135600405, 162845815],[2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2663050, 4307745, 4307745, 4307745, 2496035, 4307745, 4307745, 4307745, 2496035, 4613643, 5854454, 4449686, 4449686, 2872275, 2358122]⟩,
⟨51492,139702287658,32020410282,0,0,0,0,[137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 115173298, 115173298, 115173298, 137671685, 115173298, 115173298, 115173298, 137671685, 107754157, 61188925, 93977498, 97247899, 134694402, 162225987],[2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 3405396, 3405396, 3405396, 2826769, 3405396, 3405396, 3405396, 2826769, 3663474, 6595618, 4223395, 4079148, 2892179, 2368449]⟩,
⟨54930,136718639170,25008022125,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 144933634, 92187298, 92187298, 92187298, 154340304, 92187298, 92187298, 92187298, 154340304, 86248850, 68597383, 89458195, 89458199, 135588198, 162837464],[2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2667226, 4313854, 4313854, 4313854, 2499827, 4313854, 4313854, 4313854, 2499827, 4620374, 5863642, 4451757, 4451756, 2872543, 2358262]⟩,
⟨51440,139702287658,32020402932,0,0,0,0,[130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 115173298, 115173298, 115173298, 130174742, 115173298, 115173298, 115173298, 130174742, 107754157, 57856868, 91609046, 97247899, 134292405, 161950967],[2991475, 2991475, 2991475, 2991475, 2991475, 2991475, 2991475, 2991475, 2991475, 2991475, 2991475, 3405396, 3405396, 3405396, 2991475, 3405396, 3405396, 3405396, 2991475, 3663474, 6986872, 4343073, 4079148, 2901011, 2373031]⟩,
⟨59598,136177449486,24709816514,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 142276038, 91209931, 91209931, 91209931, 152500200, 91209931, 91209931, 91209931, 152500200, 85334443, 67779539, 89126976, 89126981, 135489529, 162769961],[2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2725613, 4363241, 4363241, 4363241, 2530484, 4363241, 4363241, 4363241, 2530484, 4674782, 5937909, 4468493, 4468493, 2874710, 2359386]⟩,
⟨49350,133110400516,22639615138,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 158946068, 158946068, 132728160, 84423816, 84423816, 84423816, 158946068, 84423816, 84423816, 84423816, 158946068, 78985470, 80404006, 86827237, 86827242, 137012613, 163811955],[2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2423094, 2423094, 2935377, 4728966, 4728966, 4728966, 2423094, 4728966, 4728966, 4728966, 2423094, 5066319, 4968150, 4585959, 4585959, 2841249, 2342026]⟩,
⟨29424,180183772124,48885848991,0,0,0,0,[202924353, 233852213, 233852213, 170456466, 233852213, 202924353, 170456466, 233852213, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476139, 103936881, 115982746, 115982751, 139851747, 165754304],[1839006, 1584202, 1584202, 2231326, 1584202, 1839006, 2231326, 1584202, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 1839006, 2414262, 3796259, 3382723, 3382722, 2778874, 2309666]⟩,
⟨50208,134947547060,24032230853,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 167540480, 167540480, 139904937, 88988717, 88988717, 88988717, 167540480, 88988717, 88988717, 88988717, 167540480, 83256313, 81375157, 88374231, 88374236, 137129778, 163892112],[2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2279908, 2279908, 2777705, 4475480, 4475480, 4475480, 2279908, 4475480, 4475480, 4475480, 2279908, 4798434, 4910365, 4506530, 4506530, 2838675, 2340691]⟩,
⟨47855,134543723108,25189228875,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 170456466, 174680700, 145867389, 92781227, 92781227, 92781227, 174680700, 92781227, 92781227, 92781227, 174680700, 86804520, 77637782, 89659471, 89659475, 136678881, 163583637],[2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2231326, 2180283, 2646712, 4283843, 4283843, 4283843, 2180283, 4283843, 4283843, 4283843, 2180283, 4587311, 5159585, 4441586, 4441586, 2848581, 2345830]⟩,
⟨60285,137269089109,25311234557,0,0,0,0,[156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 146496550, 93181415, 93181415, 93181415, 156211944, 93181415, 93181415, 93181415, 156211944, 87178929, 69429243, 89795090, 89795095, 135688558, 162906124],[2468645, 2468645, 2468645, 2468645, 2468645, 2468645, 2468645, 2468645, 2468645, 2468645, 2632889, 4263621, 4263621, 4263621, 2468645, 4263621, 4263621, 4263621, 2468645, 4566929, 5788102, 4434733, 4434733, 2870338, 2357118]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_25_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_24_0 lg mn ≤ 117179915886354283 := by decide +kernel
theorem cert : Cert pk2_25_24_24_0 ![5000000000000,1490000000000,0,0] 117179915886354283 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_24_0 117179915886354283 ≤ 119573286251094329 := by decide +kernel
end pk2_25_24_24_0_v

namespace pk2_25_24_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1261277551045,0,0,289510655],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,43828756119,3115236411,118830722],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1062056034],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10990757955,0,272074489],
![0,0,0,0],
![0,412420285162,58298247802,1975247929],
![4209301381747,0,0,0],
![40272959261576,0,0,0],
![0,1073409506285,70879970472,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2814810674414,137292171615,25316435420,399921916]
  | some i => match i.val with
    | 1 => ![449053915356,131880228654,16888605656,402137163]
    | 3 => ![414342917180,132228472171,16809711234,437540770]
    | 4 => ![414342917180,132228472171,16809711234,437540770]
    | 5 => ![2516096997096,133115047497,22629803275,450952637]
    | 7 => ![2785187157916,136808593580,25050001335,404359082]
    | 9 => ![2480730400390,139725765488,32026632240,457938105]
    | 10 => ![2781085183314,136741632244,25013109121,404973468]
    | 12 => ![2345641789390,139725765488,32026632240,484620411]
    | 13 => ![2747928005544,136200354634,24714893347,409939924]
    | 15 => ![3525853170460,133132807358,22644303550,450634181]
    | 16 => ![3839262179580,180213827005,48894715823,361476156]
    | 17 => ![3299123658951,134970252384,24037153059,421226759]
    | 18 => ![3115600696351,136548138502,24906506667,406748723]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131858025286,16884783526,140361184,2767682,103142248,3829866,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 65560191, 65560191, 65560191, 94917294, 65560191, 65560191, 65560191, 94917294, 61336986, 42186504, 86967597, 86967597, 137460021, 165674326],[4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 6139443, 6139443, 6139443, 4177713, 6139443, 6139443, 6139443, 4177713, 6578541, 9653255, 4577607, 4577607, 2831419, 2310998]⟩,
⟨67524,132206212233,16805901920,129511539,3006045,95169554,4167044,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 86457644, 86879971, 137356728, 165603660],[4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 6166000, 6166000, 6166000, 4273245, 6166000, 6166000, 6166000, 4273245, 6606443, 9861104, 4607950, 4582821, 2833689, 2312176]⟩,
⟨67524,132206212233,16805901920,129511539,3006045,95169554,4167044,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 86457644, 86879971, 137356728, 165603660],[4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 6166000, 6166000, 6166000, 4273245, 6166000, 6166000, 6166000, 4273245, 6606443, 9861104, 4607950, 4582821, 2833689, 2312176]⟩,
⟨52162,133092643540,22625104999,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 132653446, 84376293, 84376293, 84376293, 139634400, 84376293, 84376293, 84376293, 139634400, 78941008, 62061264, 93344165, 93344165, 139857820, 167314743],[2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2937018, 4731793, 4731793, 4731793, 2783649, 4731793, 4731793, 4731793, 2783649, 5069396, 6498812, 4255397, 4255397, 2778740, 2283668]⟩,
⟨53724,136785589627,25044905733,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 145123725, 92308209, 92308209, 92308209, 154567944, 92308209, 92308209, 92308209, 154567944, 86361972, 68698559, 96032203, 96032203, 140658579, 167862570],[2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2663050, 4307745, 4307745, 4307745, 2496035, 4307745, 4307745, 4307745, 2496035, 4613643, 5854454, 4130562, 4130562, 2761148, 2274541]⟩,
⟨51492,139702287658,32020410475,0,0,0,0,[137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 115173298, 115173298, 115173298, 137671685, 115173298, 115173298, 115173298, 137671685, 107754157, 61188925, 98285823, 103780928, 139752576, 167242742],[2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 3405396, 3405396, 3405396, 2826769, 3405396, 3405396, 3405396, 2826769, 3663474, 6595618, 4035252, 3802855, 2781053, 2284868]⟩,
⟨54930,136718639170,25008022227,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 144933634, 92187298, 92187298, 92187298, 154340304, 92187298, 92187298, 92187298, 154340304, 86248850, 68597383, 95991228, 95991228, 140646372, 167854219],[2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2667226, 4313854, 4313854, 4313854, 2499827, 4313854, 4313854, 4313854, 2499827, 4620374, 5863642, 4132294, 4132294, 2761416, 2274681]⟩,
⟨51440,139702287658,32020403125,0,0,0,0,[130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 115173298, 115173298, 115173298, 130174742, 115173298, 115173298, 115173298, 130174742, 107754157, 57856868, 96301182, 103780928, 139350579, 165603660],[2991475, 2991475, 2991475, 2991475, 2991475, 2991475, 2991475, 2991475, 2991475, 2991475, 2991475, 3405396, 3405396, 3405396, 2991475, 3405396, 3405396, 3405396, 2991475, 3663474, 6986872, 4119186, 3802855, 2789884, 2312176]⟩,
⟨59598,136177449486,24709816317,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 142276038, 91209931, 91209931, 91209931, 152500200, 91209931, 91209931, 91209931, 152500200, 85334443, 67779539, 95660009, 95660009, 140547703, 167786716],[2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2725613, 4363241, 4363241, 4363241, 2530484, 4363241, 4363241, 4363241, 2530484, 4674782, 5937909, 4146302, 4146302, 2763584, 2275805]⟩,
⟨49350,133110400516,22639614851,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 158946068, 158946068, 132728160, 84423816, 84423816, 84423816, 158946068, 84423816, 84423816, 84423816, 158946068, 78985470, 86967597, 93360270, 93360270, 142862654, 169370454],[2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2423094, 2423094, 2935377, 4728966, 4728966, 4728966, 2423094, 4728966, 4728966, 4728966, 2423094, 5066319, 4577607, 4254584, 4254584, 2712725, 2249420]⟩,
⟨29424,180183772124,48885848711,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 213065353, 202924353, 202924353, 170456466, 202924353, 202924353, 146945235, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 94698049, 118244535, 122515779, 143795298, 170008507],[2231326, 2231326, 2231326, 2231326, 2231326, 1755457, 1839006, 1839006, 2231326, 1839006, 1839006, 2623032, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 4186985, 3319367, 3199723, 2692235, 2238789]⟩,
⟨50208,134947547060,24032230776,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 167540480, 167540480, 139904937, 88988717, 88988717, 88988717, 167540480, 88988717, 88988717, 88988717, 167540480, 83256313, 81375157, 94907264, 94907264, 142187952, 168908867],[2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2279908, 2279908, 2777705, 4475480, 4475480, 4475480, 2279908, 4475480, 4475480, 4475480, 2279908, 4798434, 4910365, 4178137, 4178137, 2727548, 2257110]⟩,
⟨47855,136525176859,24901452706,0,0,0,0,[153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 172904722, 146945235, 144384355, 91837921, 91837921, 91837921, 172904722, 91837921, 91837921, 91837921, 172904722, 85921979, 76848439, 95872828, 95872828, 141641824, 168535242],[2510786, 2510786, 2510786, 2510786, 2510786, 2510786, 2510786, 2510786, 2201743, 2623032, 2679294, 4331508, 4331508, 4331508, 2201743, 4331508, 4331508, 4331508, 2201743, 4639823, 5214211, 4137302, 4137302, 2739546, 2263334]⟩,
⟨60285,137269089109,25311234270,0,0,0,0,[156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 146496550, 93181415, 93181415, 93181415, 146945235, 93181415, 93181415, 93181415, 156211944, 87178929, 69429243, 96328123, 96328123, 140746732, 167922879],[2468645, 2468645, 2468645, 2468645, 2468645, 2468645, 2468645, 2468645, 2468645, 2468645, 2632889, 4263621, 4263621, 4263621, 2623032, 4263621, 4263621, 4263621, 2468645, 4566929, 5788102, 4118047, 4118047, 2759211, 2273537]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_25_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_8_0 lg mn ≤ 118978272183882983 := by decide +kernel
theorem cert : Cert pk2_25_24_8_0 ![5000000000000,1490000000000,0,0] 118978272183882983 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_8_0 118978272183882983 ≤ 121371642548623029 := by decide +kernel
end pk2_25_24_8_0_v

namespace pk2_25_25_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1261277551045,0,0,289510655],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,43828756119,3115236411,118830722],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1062056034],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10990757955,0,272074489],
![0,0,0,0],
![0,362474150925,52416164651,2325099980],
![2879437472174,0,0,0],
![39903055014033,0,0,0],
![0,1148108107267,72245175287,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2658430199248,134739367063,23909949189,423345105]
  | some i => match i.val with
    | 1 => ![449053904320,131879826386,16888605943,402137281]
    | 3 => ![414342933181,132228561099,16809711234,437541180]
    | 4 => ![414342933181,132228561099,16809711234,437541180]
    | 5 => ![2516096997096,133115047497,22629803562,450952637]
    | 7 => ![2785187157916,136808593580,25050001600,404359082]
    | 9 => ![2480730400390,139725765488,32026632047,457938105]
    | 10 => ![2781085183314,136741632244,25013109020,404973468]
    | 12 => ![2345641789390,139725765488,32026632047,484620411]
    | 13 => ![2747928005544,136200354634,24714893544,409939774]
    | 15 => ![3306897513651,133132807358,22644303837,450634181]
    | 16 => ![3735837396489,180213827005,48894716103,361476156]
    | 17 => ![2787777723603,134970252384,24037153136,421226759]
    | 18 => ![2657950863838,134731544646,25170339537,423416899]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131857623084,16884783813,140361184,2767682,103142248,3829866,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 65560191, 65560191, 65560191, 94917294, 65560191, 65560191, 65560191, 94917294, 61336986, 42186504, 80434564, 80434569, 132401847, 160657571],[4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 6139443, 6139443, 6139443, 4177713, 6139443, 6139443, 6139443, 4177713, 6578541, 9653255, 4966331, 4966331, 2942546, 2394579]⟩,
⟨67524,132206301147,16805901920,129511539,3006045,95169554,4167044,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 79861856, 80346943, 132298554, 160586905],[4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 6166000, 6166000, 6166000, 4273245, 6166000, 6166000, 6166000, 4273245, 6606443, 9861104, 5005669, 4972099, 2944815, 2395757]⟩,
⟨67524,132206301147,16805901920,129511539,3006045,95169554,4167044,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 79861856, 80346943, 132298554, 160586905],[4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 6166000, 6166000, 6166000, 4273245, 6166000, 6166000, 6166000, 4273245, 6606443, 9861104, 5005669, 4972099, 2944815, 2395757]⟩,
⟨52162,133092643540,22625105286,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 132653446, 84376293, 84376293, 84376293, 139634400, 84376293, 84376293, 84376293, 139634400, 78941008, 62061264, 86811132, 86811137, 134799646, 162297988],[2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2937018, 4731793, 4731793, 4731793, 2783649, 4731793, 4731793, 4731793, 2783649, 5069396, 6498812, 4586917, 4586917, 2889867, 2367249]⟩,
⟨53724,136785589627,25044905998,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 145123725, 92308209, 92308209, 92308209, 154567944, 92308209, 92308209, 92308209, 154567944, 86361972, 68698559, 89499170, 89499175, 135600405, 162845815],[2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2663050, 4307745, 4307745, 4307745, 2496035, 4307745, 4307745, 4307745, 2496035, 4613643, 5854454, 4449686, 4449686, 2872275, 2358122]⟩,
⟨51492,139702287658,32020410282,0,0,0,0,[137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 115173298, 115173298, 115173298, 137671685, 115173298, 115173298, 115173298, 137671685, 107754157, 61188925, 93977498, 97247899, 134694402, 162225987],[2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 3405396, 3405396, 3405396, 2826769, 3405396, 3405396, 3405396, 2826769, 3663474, 6595618, 4223395, 4079148, 2892179, 2368449]⟩,
⟨54930,136718639170,25008022125,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 144933634, 92187298, 92187298, 92187298, 154340304, 92187298, 92187298, 92187298, 154340304, 86248850, 68597383, 89458195, 89458199, 135588198, 162837464],[2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2667226, 4313854, 4313854, 4313854, 2499827, 4313854, 4313854, 4313854, 2499827, 4620374, 5863642, 4451757, 4451756, 2872543, 2358262]⟩,
⟨51440,139702287658,32020402932,0,0,0,0,[130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 115173298, 115173298, 115173298, 130174742, 115173298, 115173298, 115173298, 130174742, 107754157, 57856868, 91609046, 97247899, 134292405, 161950967],[2991475, 2991475, 2991475, 2991475, 2991475, 2991475, 2991475, 2991475, 2991475, 2991475, 2991475, 3405396, 3405396, 3405396, 2991475, 3405396, 3405396, 3405396, 2991475, 3663474, 6986872, 4343073, 4079148, 2901011, 2373031]⟩,
⟨59598,136177449486,24709816514,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 143397052, 91209931, 91209931, 91209931, 152500200, 91209931, 91209931, 91209931, 152500200, 85334443, 67779539, 89126976, 89126981, 135489529, 162769961],[2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2700984, 4363241, 4363241, 4363241, 2530484, 4363241, 4363241, 4363241, 2530484, 4674782, 5937909, 4468493, 4468493, 2874710, 2359386]⟩,
⟨49350,133110400516,22639615138,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 158946068, 158946068, 132728160, 84423816, 84423816, 84423816, 158946068, 84423816, 84423816, 84423816, 158946068, 78985470, 81566907, 86827237, 86827242, 137152912, 163907938],[2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2423094, 2423094, 2935377, 4728966, 4728966, 4728966, 2423094, 4728966, 4728966, 4728966, 2423094, 5066319, 4898955, 4585959, 4585959, 2838166, 2340427]⟩,
⟨29424,180183772124,48885848991,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 207325649, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 207325649, 159476139, 92147006, 115982746, 115982751, 138429352, 164781195],[1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 1839006, 2231326, 1839006, 1839006, 1802745, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1802745, 2414262, 4315890, 3382723, 3382722, 2810123, 2325878]⟩,
⟨50208,134947547060,24032230853,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 154711708, 154711708, 139904937, 88988717, 88988717, 88988717, 154711708, 88988717, 88988717, 88988717, 154711708, 83256313, 68762455, 88374231, 88374236, 135608114, 162851089],[2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2493640, 2493640, 2777705, 4475480, 4475480, 4475480, 2493640, 4475480, 4475480, 4475480, 2493640, 4798434, 5848652, 4506530, 4506530, 2872105, 2358035]⟩,
⟨47855,134708878098,25165242718,0,0,0,0,[147506791, 147506791, 147506791, 147506791, 147506791, 147506791, 147506791, 147506791, 146945235, 147506791, 145743777, 92702602, 92702602, 92702602, 147506791, 92702602, 92702602, 92702602, 147506791, 86730960, 65560191, 89632826, 89632830, 135221775, 162586781],[2613676, 2613676, 2613676, 2613676, 2613676, 2613676, 2613676, 2613676, 2623032, 2613676, 2649428, 4287816, 4287816, 4287816, 2613676, 4287816, 4287816, 4287816, 2613676, 4591688, 6139443, 4442933, 4442932, 2880593, 2362438]⟩,
⟨54277,134716699245,23905008064,0,0,0,0,[147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 139249508, 88571821, 88571821, 88571821, 147533388, 88571821, 88571821, 88571821, 147533388, 82866272, 65572012, 88232950, 88232954, 135223201, 162587757],[2613233, 2613233, 2613233, 2613233, 2613233, 2613233, 2613233, 2613233, 2613233, 2613233, 2792105, 4496545, 4496545, 4496545, 2613233, 4496545, 4496545, 4496545, 2613233, 4821642, 6138370, 4513669, 4513669, 2880562, 2362422]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_25_25_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_25_24_0 lg mn ≤ 114643175877877951 := by decide +kernel
theorem cert : Cert pk2_25_25_24_0 ![5000000000000,1490000000000,0,0] 114643175877877951 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_25_24_0 114643175877877951 ≤ 116969285235511647 := by decide +kernel
end pk2_25_25_24_0_v

namespace pk2_25_25_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1261277551045,0,0,289510655],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,43828756119,3115236411,118830722],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1062056034],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10990757955,0,272074489],
![0,0,0,0],
![0,412420285162,58298247802,1975247929],
![4209301381747,0,0,0],
![40272959261576,0,0,0],
![0,1073409506285,70879970472,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2658430199248,134739367063,23909949290,423345105]
  | some i => match i.val with
    | 1 => ![449053915356,131880228654,16888605656,402137163]
    | 3 => ![414342917180,132228472171,16809711234,437540770]
    | 4 => ![414342917180,132228472171,16809711234,437540770]
    | 5 => ![2516096997096,133115047497,22629803275,450952637]
    | 7 => ![2785187157916,136808593580,25050001335,404359082]
    | 9 => ![2480730400390,139725765488,32026632240,457938105]
    | 10 => ![2781085183314,136741632244,25013109121,404973468]
    | 12 => ![2366668843956,139311525303,31775188466,480467183]
    | 13 => ![2747928005544,136200354634,24714893347,409939774]
    | 15 => ![3259750976044,133132807358,22644303550,450634181]
    | 16 => ![4669372777525,180213827005,48894715823,361476156]
    | 17 => ![2787777723603,134970252384,24037153059,421226759]
    | 18 => ![2657950863838,134731544646,25170339638,423416899]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131858025286,16884783526,140361184,2767682,103142248,3829866,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 65560191, 65560191, 65560191, 94917294, 65560191, 65560191, 65560191, 94917294, 61336986, 42186504, 86967597, 86967597, 137460021, 165674326],[4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 6139443, 6139443, 6139443, 4177713, 6139443, 6139443, 6139443, 4177713, 6578541, 9653255, 4577607, 4577607, 2831419, 2310998]⟩,
⟨67524,132206212233,16805901920,129511539,3006045,95169554,4167044,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 86457644, 86879971, 137356728, 165603660],[4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 6166000, 6166000, 6166000, 4273245, 6166000, 6166000, 6166000, 4273245, 6606443, 9861104, 4607950, 4582821, 2833689, 2312176]⟩,
⟨67524,132206212233,16805901920,129511539,3006045,95169554,4167044,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 86457644, 86879971, 137356728, 165603660],[4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 6166000, 6166000, 6166000, 4273245, 6166000, 6166000, 6166000, 4273245, 6606443, 9861104, 4607950, 4582821, 2833689, 2312176]⟩,
⟨52162,133092643540,22625104999,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 132653446, 84376293, 84376293, 84376293, 139634400, 84376293, 84376293, 84376293, 139634400, 78941008, 62061264, 93344165, 93344165, 139857820, 167314743],[2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2937018, 4731793, 4731793, 4731793, 2783649, 4731793, 4731793, 4731793, 2783649, 5069396, 6498812, 4255397, 4255397, 2778740, 2283668]⟩,
⟨53724,136785589627,25044905733,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 145123725, 92308209, 92308209, 92308209, 154567944, 92308209, 92308209, 92308209, 154567944, 86361972, 68698559, 96032203, 96032203, 140658579, 167862570],[2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2663050, 4307745, 4307745, 4307745, 2496035, 4307745, 4307745, 4307745, 2496035, 4613643, 5854454, 4130562, 4130562, 2761148, 2274541]⟩,
⟨51492,139702287658,32020410475,0,0,0,0,[137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 115173298, 115173298, 115173298, 137671685, 115173298, 115173298, 115173298, 137671685, 107754157, 61188925, 98285823, 103780928, 139752576, 167242742],[2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 2826769, 3405396, 3405396, 3405396, 2826769, 3405396, 3405396, 3405396, 2826769, 3663474, 6595618, 4035252, 3802855, 2781053, 2284868]⟩,
⟨54930,136718639170,25008022227,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 144933634, 92187298, 92187298, 92187298, 154340304, 92187298, 92187298, 92187298, 154340304, 86248850, 68597383, 95991228, 95991228, 140646372, 167854219],[2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2667226, 4313854, 4313854, 4313854, 2499827, 4313854, 4313854, 4313854, 2499827, 4620374, 5863642, 4132294, 4132294, 2761416, 2274681]⟩,
⟨51440,139288114764,31769000196,0,0,0,0,[131341665, 131341665, 131341665, 131341665, 131341665, 131341665, 131341665, 131341665, 131341665, 131341665, 131341665, 114349221, 114349221, 114349221, 131341665, 114349221, 114349221, 114349221, 131341665, 106983165, 58375513, 96610098, 103501657, 139413151, 167010530],[2965838, 2965838, 2965838, 2965838, 2965838, 2965838, 2965838, 2965838, 2965838, 2965838, 2965838, 3434062, 3434062, 3434062, 2965838, 3434062, 3434062, 3434062, 2965838, 3690293, 6920120, 4106121, 3814666, 2788510, 2288737]⟩,
⟨59598,136177449486,24709816317,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 143397052, 91209931, 91209931, 91209931, 152500200, 91209931, 91209931, 91209931, 152500200, 85334443, 67779539, 95660009, 95660009, 140547703, 167786716],[2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2700984, 4363241, 4363241, 4363241, 2530484, 4363241, 4363241, 4363241, 2530484, 4674782, 5937909, 4146302, 4146302, 2763584, 2275805]⟩,
⟨49350,133110400516,22639614851,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 158946068, 158946068, 132728160, 84423816, 84423816, 84423816, 158946068, 84423816, 84423816, 84423816, 158946068, 78985470, 80404006, 93360270, 93360270, 142070787, 168828710],[2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2423094, 2423094, 2935377, 4728966, 4728966, 4728966, 2423094, 4728966, 4728966, 4728966, 2423094, 5066319, 4968150, 4254584, 4254584, 2730122, 2258445]⟩,
⟨29424,180183772124,48885848711,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 250671240, 250671240, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 115173298, 122515779, 122515779, 146265543, 171698487],[1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 2231326, 1839006, 1839006, 1445636, 1445636, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 3405396, 3199723, 3199723, 2637965, 2216318]⟩,
⟨50208,134947547060,24032230776,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 154711708, 154711708, 139904937, 88988717, 88988717, 88988717, 154711708, 88988717, 88988717, 88988717, 154711708, 83256313, 68762455, 94907264, 94907264, 140666288, 167867844],[2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2493640, 2493640, 2777705, 4475480, 4475480, 4475480, 2493640, 4475480, 4475480, 4475480, 2493640, 4798434, 5848652, 4178137, 4178137, 2760979, 2274454]⟩,
⟨47855,134708878098,25165242819,0,0,0,0,[147506791, 147506791, 147506791, 147506791, 147506791, 147506791, 147506791, 147506791, 147506791, 147506791, 145743777, 92702602, 92702602, 92702602, 147506791, 92702602, 92702602, 92702602, 147506791, 86730960, 65560191, 96165859, 96165859, 140279949, 167603536],[2613676, 2613676, 2613676, 2613676, 2613676, 2613676, 2613676, 2613676, 2613676, 2613676, 2649428, 4287816, 4287816, 4287816, 2613676, 4287816, 4287816, 4287816, 2613676, 4591688, 6139443, 4124909, 4124909, 2769466, 2278857]⟩,
⟨54277,134716699245,23905008165,0,0,0,0,[147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 139249508, 88571821, 88571821, 88571821, 147533388, 88571821, 88571821, 88571821, 147533388, 82866272, 65572012, 94765983, 94765983, 140281375, 167604512],[2613233, 2613233, 2613233, 2613233, 2613233, 2613233, 2613233, 2613233, 2613233, 2613233, 2792105, 4496545, 4496545, 4496545, 2613233, 4496545, 4496545, 4496545, 2613233, 4821642, 6138370, 4184112, 4184112, 2769435, 2278841]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_25_25_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_25_8_0 lg mn ≤ 116441532201152099 := by decide +kernel
theorem cert : Cert pk2_25_25_8_0 ![5000000000000,1490000000000,0,0] 116441532201152099 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_25_8_0 116441532201152099 ≤ 118767641558785795 := by decide +kernel
end pk2_25_25_8_0_v

namespace pk2_28_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531755483922,110837653600,1276403725,167348040],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1018718362],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8985269681,195832112,232850953],
![0,0,0,0],
![0,413607565052,69678070364,1542520427],
![6050426972463,0,0,0],
![39848513038582,0,0,0],
![0,993941198977,63206140286,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2224390605818,127604005131,24841547511,407830504]
  | some i => match i.val with
    | 1 => ![449053936078,124010004640,18669442241,402137789]
    | 3 => ![414342921612,124010004640,18669442241,437540770]
    | 4 => ![414342921612,124010004640,18669442241,437540770]
    | 5 => ![1830156970865,119894972811,20438827229,539391924]
    | 7 => ![2009219386062,123030398015,22438558465,455152427]
    | 9 => ![1823620763924,121233604835,25795892325,504066698]
    | 10 => ![2007340562825,122994732507,22417575655,455740510]
    | 12 => ![1704552848311,120155246131,25934979179,541299406]
    | 13 => ![2011316850843,123070229782,22461983912,454637985]
    | 15 => ![3307506787067,119776764015,20336846895,543702841]
    | 16 => ![4137617374657,169928460147,52392550836,361476156]
    | 17 => ![2994097555526,121455192657,21512076320,494020155]
    | 18 => ![2994097555526,125369999946,23832278681,424932527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,123989079744,18665330825,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 95998810, 99759884, 141853527, 169960505],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 3214894, 3214894, 3845498, 6158969, 6158969, 6158969, 3214894, 6158969, 6158969, 6158969, 3214894, 6529796, 9322724, 4131974, 3972912, 2734895, 2239589]⟩,
⟨67524,123989079744,18665330825,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 95572722, 99759884, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 3281895, 3281895, 3845498, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6529796, 9514741, 4149994, 3972912, 2737165, 2239589]⟩,
⟨67524,123989079744,18665330825,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 95572722, 99759884, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 3281895, 3281895, 3845498, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6529796, 9514741, 4149994, 3972912, 2737165, 2239589]⟩,
⟨52162,119874716379,20434484864,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 133991162, 133991162, 111889526, 71169036, 71169036, 71169036, 133991162, 71169036, 71169036, 71169036, 135199520, 67185000, 58258197, 101725084, 101725084, 143614755, 171236088],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 2907629, 2907629, 3519624, 5644743, 5644743, 5644743, 2907629, 5644743, 5644743, 5644743, 2881082, 5991897, 6935219, 3889800, 3889800, 2696202, 2221906]⟩,
⟨53724,123009632251,22433887077,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 146330266, 146330266, 122193314, 77722921, 77722921, 77722921, 146330266, 77722921, 77722921, 77722921, 147538624, 73316702, 62674894, 103946123, 103946123, 144147609, 171600632],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2636543, 2636543, 3208756, 5153693, 5153693, 5153693, 2636543, 5153693, 5153693, 5153693, 2613146, 5473702, 6435788, 3795938, 3795938, 2684495, 2217501]⟩,
⟨51492,121213130950,25790682707,0,0,0,0,[125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 162307884, 162307884, 139492267, 88726189, 88726189, 88726189, 162307884, 88726189, 88726189, 88726189, 162307884, 83611171, 58096978, 103183706, 107675008, 143595304, 171222781],[3111513, 3111513, 3111513, 3111513, 3111513, 3111513, 3111513, 3111513, 2367085, 2367085, 2786771, 4488745, 4488745, 4488745, 2367085, 4488745, 4488745, 4488745, 2367085, 4777319, 6955969, 3828112, 3666227, 2696629, 2222067]⟩,
⟨54930,122973972537,22412910390,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 146200794, 146200794, 122085199, 77654152, 77654152, 77654152, 146200794, 77654152, 77654152, 77654152, 147409152, 73252363, 62628550, 103922818, 103922818, 144142018, 171596807],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2639387, 2639387, 3211784, 5158452, 5158452, 5158452, 2639387, 5158452, 5158452, 5158452, 2615303, 5478826, 6440547, 3796854, 3796854, 2684618, 2217547]⟩,
⟨51440,120134947419,25929739617,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 140208924, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84037648, 55160083, 101722110, 105402705, 143240981, 170980377],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 2503782, 2503782, 2771027, 4739847, 4739847, 4739847, 2503782, 4739847, 4739847, 4739847, 2503782, 4751943, 7336543, 3889926, 3745270, 2704413, 2224996]⟩,
⟨59598,123049457547,22457272854,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 146474808, 146474808, 122314014, 77799694, 77799694, 77799694, 146474808, 77799694, 77799694, 77799694, 147683166, 73388530, 62726632, 103972141, 103972141, 144153851, 171604902],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2633367, 2633367, 3205375, 5148380, 5148380, 5148380, 2633367, 5148380, 5148380, 5148380, 2610738, 5467982, 6430474, 3795033, 3795033, 2684358, 2217449]⟩,
⟨49350,119756526786,20332533030,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 133361904, 133361904, 111364064, 70834807, 70834807, 70834807, 133361904, 70834807, 70834807, 70834807, 134570262, 66872302, 94698049, 101611818, 101611818, 148011056, 171812439],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 2921454, 2921454, 3537902, 5671361, 5671361, 5671361, 2921454, 5671361, 5671361, 5671361, 2894907, 6020293, 4186985, 3894590, 3894590, 2605275, 2214941]⟩,
⟨29424,169900076064,52383115521,0,0,0,0,[170456466, 202924353, 170456466, 250671240, 202924353, 202924353, 202924353, 250671240, 202924353, 202924353, 170456466, 175893620, 175893620, 175893620, 202924353, 175893620, 175893620, 175893620, 202924353, 165163522, 115173298, 131588693, 137215082, 150481301, 175933728],[2231326, 1839006, 2231326, 1445636, 1839006, 1839006, 1839006, 1445636, 1839006, 1839006, 2231326, 2165627, 2165627, 2165627, 1839006, 2165627, 2165627, 2165627, 1839006, 2319509, 3405396, 2960411, 2836801, 2564120, 2165143]⟩,
⟨50208,121434682776,21507564221,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 140613518, 140613518, 117419535, 74686484, 74686484, 74686484, 140613518, 74686484, 74686484, 74686484, 141821876, 70475864, 86967597, 102917108, 102917108, 147078412, 173117729],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2762138, 2762138, 3342476, 5364612, 5364612, 5364612, 2762138, 5364612, 5364612, 5364612, 2735591, 5699947, 4577607, 3839387, 3839387, 2620813, 2199169]⟩,
⟨47855,125348854127,23827399222,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 154930051, 154930051, 129374578, 82290675, 82290675, 82290675, 154930051, 82290675, 82290675, 82290675, 156138409, 77590215, 86967597, 105494084, 105494084, 147078412, 173605695],[2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2490002, 2490002, 3009054, 4855890, 4855890, 4855890, 2490002, 4855890, 4855890, 4855890, 2469870, 5162877, 4577607, 3742091, 3742091, 2620813, 2193273]⟩,
⟨67749,127582496411,24836384308,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 146945235, 161157624, 134574923, 85598436, 85598436, 85598436, 161157624, 85598436, 85598436, 85598436, 162365982, 80684899, 67982244, 106615047, 106615047, 144787916, 172038688],[2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2623032, 2386248, 2894804, 4659074, 4659074, 4659074, 2386248, 4659074, 4659074, 4659074, 2366117, 4951436, 5919501, 3703098, 3703098, 2670428, 2212208]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_0_0_0 lg mn ≤ 117068422671763245 := by decide +kernel
theorem cert : Cert pk2_28_0_0_0 ![5000000000000,1490000000000,0,0] 117068422671763245 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_0_0_0 117068422671763245 ≤ 119545354314306519 := by decide +kernel
end pk2_28_0_0_0_v

namespace pk2_28_12_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![342094479942,97108574337,0,223752642],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1138937356],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8227148026,0,275363311],
![0,0,0,0],
![291622393227,440384364258,66690771624,1546368777],
![5726046764724,0,0,0],
![40353840726048,0,0,0],
![0,993621005589,66872556356,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1741925680922,118057625910,24701997771,435843198]
  | some i => match i.val with
    | 1 => ![449053936078,120504453502,19462560977,402137071]
    | 3 => ![414342916038,120504471469,19462560977,437540770]
    | 4 => ![414342916038,120504471469,19462560977,437540770]
    | 5 => ![1414627056834,110501392949,19743392372,555902998]
    | 7 => ![1542476677475,112774562578,20647939938,496167808]
    | 9 => ![1388452939062,109567501105,22470998380,568132568]
    | 10 => ![1541724209545,112758702804,20637866046,496519848]
    | 12 => ![1327767164111,108699092477,22013998421,598943738]
    | 13 => ![1562591859218,113198645130,20917204685,488628106]
    | 15 => ![3292400318356,110501392949,19743392372,536584813]
    | 16 => ![3407395590370,142840768437,52009957270,361476156]
    | 17 => ![2846484607575,111408674234,19780677516,532757480]
    | 18 => ![2708685559760,118992977421,23779460722,425704764]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120484098063,19458320723,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 107170390, 107170390, 100282461, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 89795764, 95687711, 141853527, 169960505],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 3683780, 3683780, 3950811, 6849748, 6849748, 6849748, 3683780, 6849748, 6849748, 6849748, 3683780, 6849748, 10405782, 4434699, 4145131, 2734895, 2239589]⟩,
⟨67524,120484116027,19458320723,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 100282461, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 89369676, 95687711, 141750234, 169960505],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 3783512, 3783512, 3950811, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4456230, 4145131, 2737165, 2239589]⟩,
⟨67524,120484116027,19458320723,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 100282461, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 89369676, 95687711, 141750234, 169960505],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 3783512, 3783512, 3950811, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4456230, 4145131, 2737165, 2239589]⟩,
⟨52162,110482662450,19739162977,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 121824180, 121824180, 101729469, 64706581, 64706581, 64706581, 121824180, 64706581, 64706581, 64706581, 121824180, 60538365, 50523811, 95432930, 95999621, 143220101, 170272416],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3219096, 3219096, 3889615, 6227116, 6227116, 6227116, 3219096, 6227116, 6227116, 6227116, 3219096, 6670654, 8029555, 4155906, 4131939, 2704872, 2234393]⟩,
⟨53724,112755462815,20643559426,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671130, 67671130, 67671130, 127405584, 67671130, 67671130, 67671130, 127405584, 63311946, 53677314, 97002323, 97004274, 143600556, 171226374],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3710919, 5947753, 5947753, 5947753, 3062753, 5947753, 5947753, 5947753, 3062753, 6370357, 7548287, 4089534, 4089451, 2696514, 2222023]⟩,
⟨51492,109548922311,22466328872,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 138654547, 138654547, 115783694, 73645989, 73645989, 73645989, 138654547, 73645989, 73645989, 73645989, 138654547, 68901922, 49878209, 95111635, 99029088, 143142212, 170912805],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 2805176, 2805176, 3388298, 5447478, 5447478, 5447478, 2805176, 5447478, 5447478, 5447478, 2805176, 5835987, 8135308, 4169494, 4003818, 2706583, 2225812]⟩,
⟨54930,112739605617,20633489885,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638114, 67638114, 67638114, 127343424, 67638114, 67638114, 67638114, 127343424, 63281057, 53658752, 96993085, 96993085, 143598317, 171224842],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3712724, 5950751, 5950751, 5950751, 3064494, 5950751, 5950751, 5950751, 3064494, 6373529, 7550938, 4089924, 4089924, 2696563, 2222042]⟩,
⟨51440,108680654751,22009395800,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 135834686, 135834686, 113428964, 72148226, 72148226, 72148226, 135834686, 72148226, 72148226, 72148226, 135834686, 67500641, 48381351, 94366698, 98521512, 142961622, 170789258],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 2867127, 2867127, 3466074, 5566760, 5566760, 5566760, 2867127, 5566760, 5566760, 5566760, 2867127, 5963235, 8394555, 4203728, 4025284, 2710551, 2227305]⟩,
⟨59598,113179476477,20912744568,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553613, 68553613, 68553613, 129067050, 68553613, 68553613, 68553613, 129067050, 64137583, 54173467, 97249242, 97303338, 143660415, 171267325],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3662657, 5867616, 5867616, 5867616, 3016213, 5867616, 5867616, 5867616, 3016213, 6285557, 7477435, 4079091, 4076803, 2695198, 2221528]⟩,
⟨49350,110482662450,19739174910,0,0,0,0,[118498905, 118498905, 118498905, 118498905, 118498905, 118498905, 118498905, 118498905, 121824180, 121824180, 101729469, 64706581, 64706581, 64706581, 121824180, 64706581, 64706581, 64706581, 121824180, 60538365, 96840385, 95999621, 95999621, 148807983, 170272416],[3312241, 3312241, 3312241, 3312241, 3312241, 3312241, 3312241, 3312241, 3219096, 3219096, 3889615, 6227116, 6227116, 6227116, 3219096, 6227116, 6227116, 6227116, 3219096, 6670654, 4096382, 4131939, 4131939, 2591998, 2234393]⟩,
⟨29424,142816784593,52000584105,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 250671240, 170456466, 202924353, 170456466, 170456466, 146945235, 170456466, 170456466, 170456466, 170456466, 250671240, 159476141, 99676825, 119894751, 131837082, 149150186, 175023067],[1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1445636, 2231326, 1839006, 2231326, 2231326, 2623032, 2231326, 2231326, 2231326, 2231326, 1445636, 2414262, 3976424, 3273142, 2954954, 2586297, 2176146]⟩,
⟨50208,111389796352,19776446673,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828779, 64828779, 64828779, 122054244, 64828779, 64828779, 64828779, 122054244, 60652692, 85841569, 96041033, 96041033, 147481026, 170313827],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3881490, 6214565, 6214565, 6214565, 3212652, 6214565, 6214565, 6214565, 3212652, 6657468, 4644608, 4130188, 4130188, 2614105, 2233703]⟩,
⟨47855,118972867513,23774589844,0,0,0,0,[146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 122525661, 77934322, 77934322, 77934322, 146728261, 77934322, 77934322, 77934322, 146728261, 72914013, 82442661, 100482356, 100482356, 147070963, 173600599],[2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 3199446, 5139063, 5139063, 5139063, 2627799, 5139063, 5139063, 5139063, 2627799, 5505772, 4846847, 3942357, 3942357, 2620937, 2193335]⟩,
⟨67749,118037667944,24696857237,0,0,0,0,[143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 152420664, 152420664, 127279111, 80957828, 80957828, 80957828, 152420664, 80957828, 80957828, 80957828, 152420664, 75742753, 58596861, 99450618, 101506989, 144194077, 171632422],[2690381, 2690381, 2690381, 2690381, 2690381, 2690381, 2690381, 2690381, 2531809, 2531809, 3066296, 4935196, 4935196, 4935196, 2531809, 4935196, 4935196, 4935196, 2531809, 5290730, 6894589, 3985991, 3899024, 2683474, 2217117]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_12_0_0 lg mn ≤ 110854537615922555 := by decide +kernel
theorem cert : Cert pk2_28_12_0_0 ![5000000000000,1490000000000,0,0] 110854537615922555 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_12_0_0 110854537615922555 ≤ 113331469258465829 := by decide +kernel
end pk2_28_12_0_0_v

namespace pk2_28_12_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180578296506,83567297838,0,259193425],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339789586],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12914816449,0,303275517],
![0,0,0,0],
![638476401635,462128308454,66874913821,1313389207],
![5814032016736,0,0,0],
![40358925848370,0,0,0],
![0,993124736688,68813267391,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253633579403,107778552127,26705629766,473454002]
  | some i => match i.val with
    | 1 => ![449053924003,129895012077,17337707596,402137042]
    | 3 => ![414342944800,119970520778,19583376528,437541049]
    | 4 => ![414342944800,129895012077,17337707596,437541049]
    | 5 => ![1000807980497,98424630392,17560637981,600965898]
    | 7 => ![1081310304053,100401237005,18635356582,552724632]
    | 9 => ![983171056192,97612123751,18647298214,611534937]
    | 10 => ![1081437184202,100404837063,18637543553,552648790]
    | 12 => ![948993046508,96853981030,18049974955,635689198]
    | 13 => ![1112967323689,101503427382,20138725380,537917123]
    | 15 => ![3020207585705,98424630392,17560637981,594407420]
    | 16 => ![3020207585705,140475285287,52009952338,297920115]
    | 17 => ![2662584702561,99080827571,17834654323,580566284]
    | 18 => ![2367638604653,111976780081,25880774822,424932527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129873131196,17333812512,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89333985, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 46970332, 36900977, 89733342, 93532224, 141853527, 169960505],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 4364028, 4364028, 4458033, 8023547, 8023547, 8023547, 4364028, 8023547, 8023547, 8023547, 4364028, 8653775, 11067780, 4437853, 4245895, 2734895, 2239589]⟩,
⟨67524,119950252073,19579116649,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89307255, 96026418, 141750234, 169960505],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 4550545, 4550545, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4459384, 4130806, 2737165, 2239589]⟩,
⟨67524,129873131196,17333812512,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89307255, 93532224, 141750234, 169960505],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 4550545, 4550545, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4459384, 4245895, 2737165, 2239589]⟩,
⟨52162,98407861693,17556763162,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 44888167, 93708301, 93779825, 142817145, 170208107],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3642547, 3642547, 4399991, 7025998, 7025998, 7025998, 3642547, 7025998, 7025998, 7025998, 3642547, 7524273, 9064216, 4236997, 4233383, 2713725, 2235464]⟩,
⟨53724,100384147218,18631303002,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 94696491, 94973482, 143056704, 170854306],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 4131068, 6608742, 6608742, 6608742, 3411870, 6608742, 6608742, 6608742, 3411870, 7079028, 8672065, 4187064, 4175337, 2708462, 2226519]⟩,
⟨51492,97595487039,18643249844,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 93491803, 94986745, 142764661, 170654509],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3409307, 3409307, 4128465, 6604228, 6604228, 6604228, 3409307, 6604228, 6604228, 6604228, 3409307, 7074315, 9154055, 4247937, 4174776, 2714878, 2228933]⟩,
⟨54930,100387746691,18633492332,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 94698049, 94975911, 143057081, 170854564],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 4130591, 6607916, 6607916, 6607916, 3411401, 6607916, 6607916, 6607916, 3411401, 7078165, 8671472, 4186985, 4175234, 2708454, 2226516]⟩,
⟨51440,96837467473,18046016266,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 93072258, 94323317, 142662954, 170584928],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3537516, 3537516, 4272586, 6830026, 6830026, 6830026, 3537516, 6830026, 6830026, 6830026, 3537516, 7310047, 9333871, 4269137, 4205920, 2717112, 2229774]⟩,
⟨59598,101486158550,20134391722,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 95085090, 96643226, 143150909, 170918755],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3150766, 3150766, 3803466, 6099300, 6099300, 6099300, 3150766, 6099300, 6099300, 6099300, 3150766, 6530837, 8524104, 4170617, 4104720, 2706392, 2225740]⟩,
⟨49350,98407861693,17556775095,0,0,0,0,[107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 94698049, 93779825, 93779825, 148826479, 170208107],[3669168, 3669168, 3669168, 3669168, 3669168, 3669168, 3669168, 3669168, 3642547, 3642547, 4399991, 7025998, 7025998, 7025998, 3642547, 7025998, 7025998, 7025998, 3642547, 7524273, 4186985, 4233383, 4233383, 2591690, 2235464]⟩,
⟨29424,140451685702,52000579174,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 207962177, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 94698049, 118497024, 132041598, 148826479, 174801607],[1839006, 1839006, 1839006, 1839006, 1797501, 1839006, 1839006, 1839006, 2231326, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 4186985, 3312294, 2950461, 2591690, 2178822]⟩,
⟨50208,99063952276,17830739600,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 85877036, 94084167, 94084167, 147762264, 170512448],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 4328647, 6911421, 6911421, 6911421, 3583732, 6911421, 6911421, 6911421, 3583732, 7404289, 4642497, 4218005, 4218005, 2609420, 2230650]⟩,
⟨47855,111957809913,25875562597,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 159694186, 159694186, 133352877, 84821149, 84821149, 84821149, 159694186, 84821149, 84821149, 84821149, 159694186, 79357208, 78601985, 103020740, 103020740, 146884562, 173473076],[2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2410630, 2410630, 2921652, 4705324, 4705324, 4705324, 2410630, 4705324, 4705324, 4705324, 2410630, 5040593, 5092858, 3835004, 3835004, 2624365, 2194875]⟩,
⟨67749,107760263937,26700163754,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 152514967, 152514967, 137603014, 84560616, 84560616, 84560616, 152514967, 84560616, 84560616, 84560616, 152514967, 80868721, 51124285, 96811810, 103936881, 143569504, 171205130],[2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 2530238, 2530238, 2828278, 4720826, 4720826, 4720826, 2530238, 4720826, 4720826, 4720826, 2530238, 4940498, 7934901, 4097591, 3796259, 2697196, 2222280]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_12_12_0 lg mn ≤ 105346421581713778 := by decide +kernel
theorem cert : Cert pk2_28_12_12_0 ![5000000000000,1490000000000,0,0] 105346421581713778 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_12_12_0 105346421581713778 ≤ 107823353224257052 := by decide +kernel
end pk2_28_12_12_0_v

namespace pk2_28_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531755483922,109660257639,1542819572,159888325],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1004969087],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8985269681,195832112,229876818],
![0,0,0,0],
![0,359657094677,63186769812,1829859444],
![4433643455794,0,0,0],
![39988885977660,0,0,0],
![0,1069388166785,65774718123,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2224390605818,127604005131,24841547483,407830504]
  | some i => match i.val with
    | 1 => ![449053907691,125186988910,18403026310,402136997]
    | 3 => ![414342921612,125186988910,18403026310,437540770]
    | 4 => ![414342921612,125186988910,18403026310,437540770]
    | 5 => ![1830156970865,119894972811,20438827226,539391933]
    | 7 => ![2009219386062,123030398015,22438558551,455152394]
    | 9 => ![1833824728541,121416513606,25646758392,500875971]
    | 10 => ![2007340562825,122994732507,22417575695,455740519]
    | 12 => ![1704552848311,120155325702,25734862260,541299406]
    | 13 => ![2011316850843,123070229782,22461983633,454637985]
    | 15 => ![2727995508017,119776760010,20336847049,543702850]
    | 16 => ![3993279493316,152519287625,50467142248,361476156]
    | 17 => ![2994097555526,121455192657,21512076303,494020164]
    | 18 => ![2727995508017,125369999946,23832278664,424932527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125165872820,18398958171,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 91141026, 92550215, 137460021, 165603660],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 3214894, 3214894, 3845498, 6158969, 6158969, 6158969, 3214894, 6158969, 6158969, 6158969, 3214894, 6529796, 9322724, 4366723, 4295516, 2831419, 2312176]⟩,
⟨67524,125165872820,18398958171,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 90631074, 92550215, 137356728, 165603660],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 3281895, 3281895, 3845498, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6529796, 9514741, 4392491, 4295516, 2833689, 2312176]⟩,
⟨67524,125165872820,18398958171,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 90631074, 92550215, 137356728, 165603660],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 3281895, 3281895, 3845498, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6529796, 9514741, 4392491, 4295516, 2833689, 2312176]⟩,
⟨52162,119874716379,20434484861,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 135635049, 135635049, 113262257, 72042183, 72042183, 72042183, 135635049, 72042183, 72042183, 72042183, 136843408, 68001901, 58258197, 94811315, 94811315, 139221249, 166879243],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 2871513, 2871513, 3471873, 5575205, 5575205, 5575205, 2871513, 5575205, 5575205, 5575205, 2844966, 5917716, 6935219, 4182195, 4182195, 2792726, 2290924]⟩,
⟨53724,123009632251,22433887163,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 147974153, 147974153, 123566045, 78596068, 78596068, 78596068, 147974153, 78596068, 78596068, 78596068, 149182512, 74133603, 62674894, 97032354, 97032354, 139754103, 167243787],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2605890, 2605890, 3170304, 5093267, 5093267, 5093267, 2605890, 5093267, 5093267, 5093267, 2585758, 5408644, 6435788, 4088263, 4088263, 2781019, 2284851]⟩,
⟨51492,121396010008,25641573000,0,0,0,0,[126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 163011031, 163011031, 140096572, 89110567, 89110567, 89110567, 163011031, 89110567, 89110567, 89110567, 163011031, 83970788, 58348665, 98513357, 98513357, 139232163, 166886710],[3091817, 3091817, 3091817, 3091817, 3091817, 3091817, 3091817, 3091817, 2355370, 2355370, 2773495, 4469322, 4469322, 4469322, 2355370, 4469322, 4469322, 4469322, 2355370, 4755921, 6923575, 4025629, 4025629, 2792486, 2290800]⟩,
⟨54930,122973972537,22412910430,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 147844681, 147844681, 123457929, 78527299, 78527299, 78527299, 147844681, 78527299, 78527299, 78527299, 149053040, 74069264, 62628550, 97009049, 97009049, 139748512, 167239962],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2608047, 2608047, 3173332, 5098026, 5098026, 5098026, 2608047, 5098026, 5098026, 5098026, 2587915, 5413768, 6440547, 4089249, 4089249, 2781142, 2284914]⟩,
⟨51440,120135026977,25729655207,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 140550535, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84240938, 55160083, 95578054, 95578054, 138847475, 166623532],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 2503782, 2503782, 2763522, 4739847, 4739847, 4739847, 2503782, 4739847, 4739847, 4739847, 2503782, 4739847, 7336543, 4149768, 4149768, 2800937, 2295184]⟩,
⟨59598,123049457547,22457272575,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 148118695, 148118695, 123686745, 78672841, 78672841, 78672841, 148118695, 78672841, 78672841, 78672841, 149327054, 74205431, 62726632, 97058371, 97058371, 139760345, 167248057],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2603482, 2603482, 3166923, 5087954, 5087954, 5087954, 2603482, 5087954, 5087954, 5087954, 2583350, 5402924, 6430474, 4087163, 4087163, 2780882, 2284779]⟩,
⟨49350,119756522781,20332533184,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 135005791, 135005791, 112736794, 71707954, 71707954, 71707954, 135005791, 71707954, 71707954, 71707954, 136214150, 67689203, 80404006, 94698049, 94698049, 141893039, 167751494],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 2885338, 2885338, 3490151, 5601823, 5601823, 5601823, 2885338, 5601823, 5601823, 5601823, 2858791, 5946112, 4968150, 4186985, 4186985, 2734027, 2276392]⟩,
⟨29424,152493731561,50458019705,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 170456466, 213999208, 202924353, 213999208, 170456466, 250671240, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 160076614, 111613107, 128162822, 128162822, 145658274, 171283033],[2231326, 2231326, 1839006, 1839006, 2231326, 1747764, 1839006, 1747764, 2231326, 1445636, 1839006, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 1839006, 2404258, 3529239, 3041542, 3041542, 2651306, 2221338]⟩,
⟨50208,121434682776,21507564204,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 142257405, 142257405, 118792266, 75559631, 75559631, 75559631, 142257405, 75559631, 75559631, 75559631, 143465764, 71292765, 86967597, 96003339, 96003339, 142684906, 169056784],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2726022, 2726022, 3304024, 5303403, 5303403, 5303403, 2726022, 5303403, 5303403, 5303403, 2699475, 5634889, 4577607, 4131782, 4131782, 2716630, 2254645]⟩,
⟨47855,125348854127,23827399205,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 156573938, 156573938, 130747309, 83163822, 83163822, 83163822, 156573938, 83163822, 83163822, 83163822, 157782297, 78407116, 80404006, 98580315, 98580315, 141893039, 168707106],[2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2462614, 2462614, 2978896, 4803937, 4803937, 4803937, 2462614, 4803937, 4803937, 4803937, 2442482, 5106344, 4968150, 4022798, 4022798, 2734027, 2260471]⟩,
⟨67749,127582496411,24836384280,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 162801511, 162801511, 135947653, 86471582, 86471582, 86471582, 146945235, 86471582, 86471582, 86471582, 164009870, 81501800, 67982244, 99701278, 99701278, 140394410, 167681843],[2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2358861, 2358861, 2864646, 4607121, 4607121, 4607121, 2623032, 4607121, 4607121, 4607121, 2338729, 4902829, 5919501, 3975390, 3975390, 2766952, 2277552]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_16_0_0 lg mn ≤ 115420521384804893 := by decide +kernel
theorem cert : Cert pk2_28_16_0_0 ![5000000000000,1490000000000,0,0] 115420521384804893 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_16_0_0 115420521384804893 ≤ 117897453027348167 := by decide +kernel
end pk2_28_16_0_0_v

namespace pk2_28_20_20_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![870245908665,133770752237,2860056088,137727558],
![0,0,0,0],
![0,0,0,0],
![0,0,0,3386473477],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9648061163,0,0],
![0,0,0,0],
![126137378413,308344793480,57656616905,0],
![3298577125807,0,0,0],
![39520873415654,0,0,0],
![0,1145931820850,66648959282,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253633579403,113149596211,25658686762,473454002]
  | some i => match i.val with
    | 1 => ![449053924003,129528432893,17420655673,402136946]
    | 3 => ![414342916038,119631171246,19660163452,437540770]
    | 4 => ![414342916038,129528432893,17420655673,437540770]
    | 5 => ![1000807980497,98219560593,17733694140,600965898]
    | 7 => ![1081310304053,100401237005,18635356425,552724899]
    | 9 => ![983171056192,97612123751,18647298392,611534937]
    | 10 => ![1081437160409,100404837063,18637543499,552648531]
    | 12 => ![948993046508,96854022315,18049974798,635689198]
    | 13 => ![1112967323689,101503427382,20138725638,537243903]
    | 15 => ![2263367688968,98219560593,17733694140,598732321]
    | 16 => ![3802561640626,137871815508,50848377086,297920115]
    | 17 => ![2529469752371,99080827571,17834654559,593169006]
    | 18 => ![2263367688968,111976780081,25993087136,424932527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129506611561,17416747115,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 125139661, 125139661, 104498067, 58283834, 58283834, 58283834, 125139661, 58283834, 58283834, 58283834, 125139661, 58283834, 41274909, 86562480, 86562485, 132401847, 160586905],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 3126225, 3126225, 3776738, 6931919, 6931919, 6931919, 3126225, 6931919, 6931919, 6931919, 3126225, 6931919, 9874559, 4601712, 4601712, 2942546, 2395757]⟩,
⟨67524,119610957666,19655891098,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 138958277, 138958277, 116037324, 56976283, 56976283, 56976283, 138958277, 56976283, 56976283, 56976283, 138958277, 56976283, 40418738, 86562480, 89049836, 132298554, 160586905],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 2798503, 2798503, 3381194, 7100209, 7100209, 7100209, 2798503, 7100209, 7100209, 7100209, 2798503, 7100209, 10085601, 4601712, 4472391, 2944815, 2395757]⟩,
⟨67524,129506611561,17416747115,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 125139661, 125139661, 104498067, 56976283, 56976283, 56976283, 125139661, 56976283, 56976283, 56976283, 125139661, 56976283, 40418738, 86562480, 86562485, 132298554, 160586905],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 3126225, 3126225, 3776738, 7100209, 7100209, 7100209, 3126225, 7100209, 7100209, 7100209, 3126225, 7100209, 10085601, 4601712, 4601712, 2944815, 2395757]⟩,
⟨52162,98202825206,17729791208,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 127071228, 127071228, 106111025, 67493514, 67493514, 67493514, 127071228, 67493514, 67493514, 67493514, 127071228, 63145772, 49262099, 86910162, 86910167, 133365465, 160934587],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3072119, 3072119, 3720631, 5963882, 5963882, 5963882, 3072119, 5963882, 5963882, 5963882, 3072119, 6387424, 8242015, 4581025, 4581025, 2921376, 2389964]⟩,
⟨53724,100384147218,18631302845,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 132634828, 132634828, 110756918, 70448606, 70448606, 70448606, 132634828, 70448606, 70448606, 70448606, 132634828, 65910506, 51247744, 87911610, 87911615, 133605024, 161480706],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 2937427, 2937427, 3559022, 5702118, 5702118, 5702118, 2937427, 5702118, 5702118, 5702118, 2937427, 6107632, 7915440, 4529906, 4529906, 2916113, 2380866]⟩,
⟨51492,97595487039,18643250022,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 132708515, 132708515, 110818450, 69817561, 69817561, 69817561, 132708515, 69817561, 69817561, 69817561, 132708515, 65947123, 48827072, 87924874, 87924878, 133312981, 161280909],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 2935809, 2935809, 3556881, 5752840, 5752840, 5752840, 2935809, 5752840, 5752840, 5752840, 2935809, 6104307, 8317359, 4529236, 4529236, 2922529, 2384194]⟩,
⟨54930,100387746691,18633492278,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 132648324, 132648324, 110768188, 70455775, 70455775, 70455775, 132648324, 70455775, 70455775, 70455775, 132648324, 65917212, 51250874, 87914039, 87914044, 133605401, 161480964],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 2937131, 2937131, 3558630, 5701547, 5701547, 5701547, 2937131, 5701547, 5701547, 5701547, 2937131, 6107023, 7914946, 4529783, 4529783, 2916104, 2380861]⟩,
⟨51440,96837508752,18046016109,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 129022801, 129022801, 107740689, 68530087, 68530087, 68530087, 129022801, 68530087, 68530087, 68530087, 129022801, 64115572, 47984048, 86967597, 87261450, 133211274, 161211328],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3017453, 3017453, 3663942, 5869753, 5869753, 5869753, 3017453, 5869753, 5869753, 5869753, 3017453, 6287818, 8463366, 4577607, 4562759, 2924763, 2385354]⟩,
⟨59598,101486158550,20134391980,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 141911189, 141911189, 118503157, 74706939, 74706939, 74706939, 141911189, 74706939, 74706939, 74706939, 141911189, 70520231, 52028586, 89581355, 89581360, 133699229, 161545155],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 2733628, 2733628, 3312122, 5362983, 5362983, 5362983, 2733628, 5362983, 5362983, 5362983, 2733628, 5696414, 7792353, 4445533, 4445533, 2914043, 2379792]⟩,
⟨49350,98202825206,17729803141,0,0,0,0,[106823042, 106823042, 106823042, 106823042, 106823042, 106823042, 106823042, 106823042, 127071228, 127071228, 106111025, 67493514, 67493514, 67493514, 127071228, 67493514, 67493514, 67493514, 127071228, 63145772, 80404006, 86910162, 86910167, 137122593, 160934587],[3695863, 3695863, 3695863, 3695863, 3695863, 3695863, 3695863, 3695863, 3072119, 3072119, 3720631, 5963882, 5963882, 5963882, 3072119, 5963882, 5963882, 5963882, 3072119, 6387424, 4968150, 4581025, 4581025, 2838833, 2389964]⟩,
⟨29424,137848638842,50839192613,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 250671240, 170456466, 176023006, 176023006, 250671240, 170456466, 176023006, 176023006, 202924353, 164684101, 118369284, 123689601, 123689606, 141702930, 167020762],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1445636, 2231326, 2164064, 2164064, 1445636, 2231326, 2164064, 2164064, 1839006, 2327496, 3315872, 3166843, 3166843, 2738204, 2288566]⟩,
⟨50208,99063952276,17830739836,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 127694192, 127694192, 106631233, 67824400, 67824400, 67824400, 127694192, 67824400, 67824400, 67824400, 127694192, 63455343, 86967597, 87022296, 87022300, 137914460, 161046721],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3054669, 3054669, 3702535, 5933835, 5933835, 5933835, 3054669, 5933835, 5933835, 5933835, 3054669, 6355629, 4577607, 4574843, 4574843, 2821435, 2388096]⟩,
⟨47855,111957809913,25987856666,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 178034831, 178034831, 148668261, 94562706, 94562706, 94562706, 178034831, 94562706, 94562706, 94562706, 178034831, 88471243, 80404006, 96083611, 96083615, 137122593, 163887196],[2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2139754, 2139754, 2594326, 4193824, 4193824, 4193824, 2139754, 4193824, 4193824, 4193824, 2139754, 4501628, 4968150, 4128387, 4128387, 2838833, 2340773]⟩,
⟨67749,113130435526,25653390819,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 170456466, 170456466, 146945235, 80005789, 80005789, 80005789, 170456466, 80005789, 80005789, 80005789, 170456466, 80005789, 55498217, 95712203, 95712207, 134117824, 161831530],[2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 2231326, 2231326, 2623032, 4995708, 4995708, 4995708, 2231326, 4995708, 4995708, 4995708, 2231326, 4995708, 7290445, 4144095, 4144095, 2904846, 2375021]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_20_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_20_20_0 lg mn ≤ 103932264595986295 := by decide +kernel
theorem cert : Cert pk2_28_20_20_0 ![5000000000000,1490000000000,0,0] 103932264595986295 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_20_20_0 103932264595986295 ≤ 106409196238529569 := by decide +kernel
end pk2_28_20_20_0_v

namespace pk2_28_20_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![870245908665,133770752237,2860056088,137727558],
![0,0,0,0],
![0,0,0,0],
![0,0,0,3038466791],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9478278609,0,0],
![0,0,0,0],
![126137378413,357976422157,64698314580,0],
![4530332720918,0,0,0],
![39988885977660,0,0,0],
![0,1071717507982,64096561659,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253633583424,106690950861,26917629352,473454002]
  | some i => match i.val with
    | 1 => ![449053924003,129406553653,17448233859,402136946]
    | 3 => ![414342914477,119518345245,19685692840,437540770]
    | 4 => ![414342916038,129406553653,17448233859,437540770]
    | 5 => ![1000807980497,98533763450,17703897876,600965898]
    | 7 => ![1081310304053,100401237005,18635356229,552724992]
    | 9 => ![983171056192,97612123751,18647298159,611534937]
    | 10 => ![1081437160409,100404837063,18637543599,552648531]
    | 12 => ![948993046508,96853933387,18049974661,635689198]
    | 13 => ![1112967323689,101503427382,20138725305,537243903]
    | 15 => ![2263367688968,98533763450,17703897876,592102174]
    | 16 => ![3981331244742,139401562839,52903121747,297920115]
    | 17 => ![2529469752371,99080827571,17834654375,586574873]
    | 18 => ![2263367688968,111976780081,25858032154,424932527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129384752120,17444320821,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 125309829, 125309829, 104640167, 58283834, 58283834, 58283834, 125309829, 58283834, 58283834, 58283834, 125309829, 58283834, 41274909, 91141026, 94414091, 137460021, 165603660],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 3121458, 3121458, 3771795, 6931919, 6931919, 6931919, 3121458, 6931919, 6931919, 6931919, 3121458, 6931919, 9874559, 4366723, 4201334, 2831419, 2312176]⟩,
⟨67524,119498149993,19681416339,129133695,3014346,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 139115806, 139115806, 116168868, 56976283, 56976283, 56976283, 139115806, 56976283, 56976283, 56976283, 139115806, 56976283, 40418738, 90631074, 96899166, 137356728, 165603660],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 2795042, 2795042, 3377509, 7100209, 7100209, 7100209, 2795042, 7100209, 7100209, 7100209, 2795042, 7100209, 10085601, 4392491, 4093896, 2833689, 2312176]⟩,
⟨67524,129384752120,17444320821,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 125309829, 125309829, 104640167, 56976283, 56976283, 56976283, 125309829, 56976283, 56976283, 56976283, 125309829, 56976283, 40418738, 90631074, 94414091, 137356728, 165603660],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 3121458, 3121458, 3771795, 7100209, 7100209, 7100209, 3121458, 7100209, 7100209, 7100209, 3121458, 7100209, 10085601, 4392491, 4201334, 2833689, 2312176]⟩,
⟨52162,98516977023,17699999785,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 126887374, 126887374, 105957497, 67395860, 67395860, 67395860, 126887374, 67395860, 67395860, 67395860, 126887374, 63054409, 49262099, 94698049, 94698049, 138423639, 165887618],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3077269, 3077269, 3725971, 5972750, 5972750, 5972750, 3077269, 5972750, 5972750, 5972750, 3077269, 6396808, 8242015, 4186985, 4186985, 2810249, 2307445]⟩,
⟨53724,100384147218,18631302649,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 132634828, 132634828, 110756918, 70448606, 70448606, 70448606, 132634828, 70448606, 70448606, 70448606, 132634828, 65910506, 51247744, 95732590, 95732590, 138663198, 166497461],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 2937427, 2937427, 3559022, 5702118, 5702118, 5702118, 2937427, 5702118, 5702118, 5702118, 2937427, 6107632, 7915440, 4143233, 4143233, 2804986, 2297285]⟩,
⟨51492,97595487039,18643249789,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 132708515, 132708515, 110818450, 69817561, 69817561, 69817561, 132708515, 69817561, 69817561, 69817561, 132708515, 65947123, 48827072, 95639248, 95745854, 138371155, 166297664],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 2935809, 2935809, 3556881, 5752840, 5752840, 5752840, 2935809, 5752840, 5752840, 5752840, 2935809, 6104307, 8317359, 4147180, 4142672, 2811402, 2300613]⟩,
⟨54930,100387746691,18633492378,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 132648324, 132648324, 110768188, 70455775, 70455775, 70455775, 132648324, 70455775, 70455775, 70455775, 132648324, 65917212, 51250874, 95735020, 95735020, 138663575, 166497719],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 2937131, 2937131, 3558630, 5701547, 5701547, 5701547, 2937131, 5701547, 5701547, 5701547, 2937131, 6107023, 7914946, 4143130, 4143130, 2804978, 2297280]⟩,
⟨51440,96837419838,18046015972,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 129022801, 129022801, 107740689, 68530087, 68530087, 68530087, 129022801, 68530087, 68530087, 68530087, 129022801, 64115572, 47984048, 94698049, 94698049, 138269448, 166228083],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3017453, 3017453, 3663942, 5869753, 5869753, 5869753, 3017453, 5869753, 5869753, 5869753, 3017453, 6287818, 8463366, 4186985, 4186985, 2813636, 2301773]⟩,
⟨59598,101486158550,20134391647,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 141911189, 141911189, 118503157, 74706939, 74706939, 74706939, 141911189, 74706939, 74706939, 74706939, 141911189, 70520231, 52028586, 97402335, 97402335, 138757403, 166561910],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 2733628, 2733628, 3312122, 5362983, 5362983, 5362983, 2733628, 5362983, 5362983, 5362983, 2733628, 5696414, 7792353, 4072616, 4072616, 2802916, 2296211]⟩,
⟨49350,98516977023,17700011718,0,0,0,0,[107999498, 107999498, 107999498, 107999498, 107999498, 107999498, 107999498, 107999498, 126887374, 126887374, 105957497, 67395860, 67395860, 67395860, 126887374, 67395860, 67395860, 67395860, 126887374, 63054409, 80404006, 94698049, 94698049, 142180767, 165887618],[3654940, 3654940, 3654940, 3654940, 3654940, 3654940, 3654940, 3654940, 3077269, 3077269, 3725971, 5972750, 5972750, 5972750, 3077269, 5972750, 5972750, 5972750, 3077269, 6396808, 4968150, 4186985, 4186985, 2727706, 2307445]⟩,
⟨29424,139378137674,52893603492,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 182757191, 182757191, 182757191, 250671240, 182757191, 182757191, 170456466, 250671240, 170984489, 122778758, 133792722, 133792722, 147293087, 172401465],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 2082692, 2082692, 2082692, 1445636, 2082692, 2082692, 2231326, 1445636, 2224946, 3192357, 2911989, 2911989, 2617237, 2207824]⟩,
⟨50208,99063952276,17830739652,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 127694192, 127694192, 106631233, 67824400, 67824400, 67824400, 127694192, 67824400, 67824400, 67824400, 127694192, 63455343, 86967597, 94843276, 94843276, 142972634, 166032845],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3054669, 3054669, 3702535, 5933835, 5933835, 5933835, 3054669, 5933835, 5933835, 5933835, 3054669, 6355629, 4577607, 4180843, 4180843, 2710309, 2305025]⟩,
⟨47855,111957809913,25852823623,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 177201492, 146945235, 147972380, 94120080, 94120080, 94120080, 177201492, 94120080, 94120080, 94120080, 170456466, 88057130, 80404006, 103754590, 103754590, 142180767, 168903951],[2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2149824, 2623032, 2605919, 4216190, 4216190, 4216190, 2149824, 4216190, 4216190, 4216190, 2231326, 4522553, 4968150, 3803969, 3803969, 2727706, 2257192]⟩,
⟨67749,106672839346,26912128901,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 183739611, 183739611, 153432046, 80005789, 80005789, 80005789, 170456466, 80005789, 80005789, 80005789, 183739611, 80005789, 55498217, 99612717, 104931451, 139175998, 166848285],[2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 2070821, 2070821, 2514959, 4995708, 4995708, 4995708, 2231326, 4995708, 4995708, 4995708, 2070821, 4995708, 7290445, 3979136, 3761663, 2793720, 2291440]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_20_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_20_4_0 lg mn ≤ 105819130613059606 := by decide +kernel
theorem cert : Cert pk2_28_20_4_0 ![5000000000000,1490000000000,0,0] 105819130613059606 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_20_4_0 105819130613059606 ≤ 108296062255602880 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145997452698,86444033165,317482416,194324816],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1058452547],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7286392564,304725621,238216520],
![0,0,0,0],
![204810551498,385330223079,59084229598,1980203296],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1068630139974,70993701985,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2224390590321,127604005131,24841547649,407830504]
  | some i => match i.val with
    | 1 => ![449053924003,124838745393,18481920742,402137153]
    | 3 => ![414342916038,125186988910,18403026278,437540770]
    | 4 => ![414342916038,125186988910,18403026278,437540770]
    | 5 => ![1830156970865,119894972811,20438827576,555560777]
    | 7 => ![2009219386062,123030398015,22438558539,455152378]
    | 9 => ![1837026448299,119983931058,25599963154,499874736]
    | 10 => ![2007340562825,122994732507,22417575714,455613774]
    | 12 => ![1704552848311,120155325702,25934979179,541299406]
    | 13 => ![2011316850843,123070229782,22461983693,454637985]
    | 15 => ![3488454291236,119776760549,20336847017,560711729]
    | 16 => ![3878577283564,169928460147,51692474854,361476156]
    | 17 => ![3211128072824,121455192657,21512076595,501350188]
    | 18 => ![3143073245765,125369999946,23832279010,424932527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,124817685873,18477839788,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61612767, 61612767, 61612767, 95391791, 61612767, 61612767, 61612767, 95391791, 58578215, 39196622, 84937980, 86841279, 137460021, 165674326],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4157646, 4157646, 4157646, 6546732, 6546732, 6546732, 4157646, 6546732, 6546732, 6546732, 4157646, 6896740, 10405782, 4698372, 4585124, 2831419, 2310998]⟩,
⟨67524,125165872820,18398958139,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58336304, 38340451, 84428028, 86753653, 137356728, 165603660],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4272795, 4272795, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6925166, 10645157, 4728715, 4590337, 2833689, 2312176]⟩,
⟨67524,125165872820,18398958139,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58336304, 38340451, 84428028, 86753653, 137356728, 165603660],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4272795, 4272795, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6925166, 10645157, 4728715, 4590337, 2833689, 2312176]⟩,
⟨52162,119874716379,20434485211,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 128074252, 128074252, 106948602, 68026299, 68026299, 68026299, 128074252, 68026299, 68026299, 68026299, 129954525, 64578605, 53795003, 89014754, 89014754, 139221249, 166879243],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3044023, 3044023, 3691495, 5915501, 5915501, 5915501, 3044023, 5915501, 5915501, 5915501, 2996313, 6240260, 7531481, 4474164, 4474164, 2792726, 2290924]⟩,
⟨53724,123009632251,22433887151,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 140413356, 140413356, 117252389, 74580184, 74580184, 74580184, 140413356, 74580184, 74580184, 74580184, 142293629, 70710307, 58211699, 91235792, 91235792, 139754103, 167243787],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2766535, 2766535, 3347158, 5373078, 5373078, 5373078, 2766535, 5373078, 5373078, 5373078, 2725226, 5681276, 6941204, 4361934, 4361934, 2781019, 2284851]⟩,
⟨51492,119963660175,25594785364,0,0,0,0,[126588640, 126588640, 126588640, 126588640, 126588640, 126588640, 126588640, 126588640, 136649257, 136649257, 133541800, 84941317, 84941317, 84941317, 136649257, 84941317, 84941317, 84941317, 136649257, 80404006, 53964445, 93733995, 94747065, 139241691, 166893228],[3085637, 3085637, 3085637, 3085637, 3085637, 3085637, 3085637, 3085637, 2849232, 2849232, 2917502, 4698174, 4698174, 4698174, 2849232, 4698174, 4698174, 4698174, 2849232, 4968150, 7507284, 4235699, 4184912, 2792277, 2290691]⟩,
⟨54930,122973972537,22412910449,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 140283884, 140283884, 117144274, 74511415, 74511415, 74511415, 140283884, 74511415, 74511415, 74511415, 142164157, 70645969, 58165356, 91212487, 91212487, 139748512, 167239962],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2769380, 2769380, 3350187, 5378555, 5378555, 5378555, 2769380, 5378555, 5378555, 5378555, 2728071, 5686400, 6947168, 4363112, 4363112, 2781142, 2284914]⟩,
⟨51440,120135026977,25929739617,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 81431253, 50696888, 91787772, 95119157, 138847475, 166623532],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3059533, 3059533, 3059533, 4746549, 4746549, 4746549, 3059533, 4746549, 4746549, 4746549, 3059533, 4907027, 8002272, 4334042, 4169176, 2800937, 2295184]⟩,
⟨59598,123049457547,22457272635,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 140557898, 140557898, 117373090, 74656957, 74656957, 74656957, 140557898, 74656957, 74656957, 74656957, 142438171, 70782135, 58263437, 91261810, 91261810, 139760345, 167248057],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2763360, 2763360, 3343777, 5366964, 5366964, 5366964, 2763360, 5366964, 5366964, 5366964, 2722051, 5675555, 6934545, 4360619, 4360619, 2780882, 2284779]⟩,
⟨49350,119756523320,20332533152,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 127444994, 127444994, 106423139, 67692070, 67692070, 67692070, 127444994, 67692070, 67692070, 67692070, 129325267, 64265907, 94698049, 88901487, 88901487, 144156014, 167751494],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3061649, 3061649, 3709774, 5945851, 5945851, 5945851, 3061649, 5945851, 5945851, 5945851, 3010138, 6272377, 4186985, 4479887, 4479887, 2684310, 2276392]⟩,
⟨29424,169900076064,51683153262,0,0,0,0,[250671240, 170456466, 250671240, 170456466, 250671240, 250671240, 202924353, 202924353, 170456466, 250671240, 202924353, 170456466, 170456466, 170456466, 250671240, 170456466, 170456466, 146945235, 170456466, 160410510, 104320701, 123727199, 123727199, 145316942, 171049517],[1445636, 2231326, 1445636, 2231326, 1445636, 1445636, 1839006, 1839006, 2231326, 1445636, 1839006, 2231326, 2231326, 2231326, 1445636, 2231326, 2231326, 2623032, 2231326, 2398695, 3782908, 3165790, 3165790, 2658805, 2224160]⟩,
⟨50208,121434682776,21507564496,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 134696608, 134696608, 112478610, 71543747, 71543747, 71543747, 134696608, 71543747, 71543747, 71543747, 136576881, 67869469, 87857606, 90206778, 90206778, 143330746, 169056784],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2892131, 2892131, 3499132, 5614901, 5614901, 5614901, 2892131, 5614901, 5614901, 5614901, 2850822, 5929742, 4532635, 4413931, 4413931, 2702441, 2254645]⟩,
⟨47855,125348854127,23827399551,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 149013141, 149013141, 124433653, 79147938, 79147938, 79147938, 149013141, 79147938, 79147938, 79147938, 150893414, 74983820, 86178989, 92783754, 92783754, 143128228, 169552142],[2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2588580, 2588580, 3146001, 5055075, 5055075, 5055075, 2588580, 5055075, 5055075, 5055075, 2557254, 5343251, 4624531, 4283715, 4283715, 2706890, 2246393]⟩,
⟨67749,127582496411,24836384446,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 146945235, 155240714, 129633998, 82455698, 82455698, 82455698, 155240714, 82455698, 82455698, 82455698, 157120987, 78078504, 63519049, 93904717, 93904717, 140394410, 167681843],[2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2623032, 2484826, 3003355, 4846071, 4846071, 4846071, 2484826, 4846071, 4846071, 4846071, 2453500, 5129085, 6349086, 4227072, 4227072, 2766952, 2277552]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_0_0 lg mn ≤ 114343158928076984 := by decide +kernel
theorem cert : Cert pk2_28_24_0_0 ![5000000000000,1490000000000,0,0] 114343158928076984 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_0_0 114343158928076984 ≤ 116820090570620258 := by decide +kernel
end pk2_28_24_0_0_v

namespace pk2_28_24_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55315927583,0,203214409],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1025137912],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11648237092,0,273960621],
![0,0,0,0],
![257737629861,362307260844,52055646276,2389662230],
![2929242368219,0,0,0],
![40067536762179,0,0,0],
![0,1145851101086,73521361632,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2224390590321,127604005131,24841547658,407830504]
  | some i => match i.val with
    | 1 => ![449053924003,122507806760,19009279671,402137083]
    | 3 => ![414342916038,122507806760,19009279671,437541082]
    | 4 => ![414342916038,122507806760,19009279671,437541082]
    | 5 => ![1830156970865,119895009483,20438827585,604697695]
    | 7 => ![2009219386062,123030398015,22438558685,455152378]
    | 9 => ![1795085603774,119440859917,26212946426,512989647]
    | 10 => ![2007340562825,122994732507,22417575829,455613854]
    | 12 => ![1704552848311,119448786082,25934979239,541299406]
    | 13 => ![2011316850843,123070229782,22461983702,454637985]
    | 15 => ![3740914946544,119904659248,20336847183,613954781]
    | 16 => ![3956086598397,169928464261,52423099548,361476156]
    | 17 => ![3211128072824,121455192657,21512076604,509470602]
    | 18 => ![2773258942066,125369999946,23832279019,424932527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122487125888,19005113050,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62300629, 62300629, 62300629, 85331174, 62300629, 62300629, 62300629, 85331174, 58287396, 36900977, 77586641, 78929523, 132401847, 160586905],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 6474228, 6474228, 6474228, 4674977, 6474228, 6474228, 6474228, 4674977, 6931461, 11067780, 5163124, 5070191, 2942546, 2395757]⟩,
⟨67524,122487125888,19005113050,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62300629, 62300629, 62300629, 82939256, 62300629, 62300629, 62300629, 82939256, 58287396, 36044806, 76978068, 78929523, 132298554, 160586905],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 6474228, 6474228, 6474228, 4817299, 6474228, 6474228, 6474228, 4817299, 6931461, 11334972, 5205240, 5070191, 2944815, 2395757]⟩,
⟨67524,122487125888,19005113050,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62300629, 62300629, 62300629, 82939256, 62300629, 62300629, 62300629, 82939256, 58287396, 36044806, 76978068, 78929523, 132298554, 160586905],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 6474228, 6474228, 6474228, 4817299, 6474228, 6474228, 6474228, 4817299, 6931461, 11334972, 5205240, 5070191, 2944815, 2395757]⟩,
⟨52162,119874753045,20434485220,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 80517272, 80517277, 134163075, 161862488],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3748399, 6009986, 6009986, 6009986, 3098897, 6009986, 6009986, 6009986, 3098897, 6436212, 7875777, 4961410, 4961410, 2903852, 2374505]⟩,
⟨53724,123009632251,22433887297,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 82738311, 82738315, 134695929, 162227032],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 3392981, 5455943, 5455943, 5455943, 2809574, 5455943, 5455943, 5455943, 2809574, 5845018, 7236667, 4829255, 4829255, 2892146, 2368432]⟩,
⟨51492,119420677253,26207669060,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 86930405, 86930409, 134058709, 161791088],[3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 4640548, 4640548, 4640548, 3166593, 4640548, 4640548, 4640548, 3166593, 4970106, 8012139, 4579820, 4579820, 2906145, 2375695]⟩,
⟨54930,122973972537,22412910564,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 82715006, 82715010, 134690338, 162223207],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 3396009, 5461420, 5461420, 5461420, 2812418, 5461420, 5461420, 5461420, 2812418, 5850861, 7242631, 4830642, 4830642, 2892268, 2368495]⟩,
⟨51440,119428602130,25929739677,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 85761121, 86621680, 133789301, 161606777],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 4694754, 4694754, 4694754, 3341344, 4694754, 4694754, 4694754, 3341344, 5029091, 8391110, 4649394, 4598190, 2912064, 2378765]⟩,
⟨59598,123049457547,22457272644,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 82764328, 82764333, 134702171, 162231302],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 3389600, 5449829, 5449829, 5449829, 2806398, 5449829, 5449829, 5449829, 2806398, 5838496, 7230008, 4827707, 4827707, 2892009, 2368360]⟩,
⟨49350,119884401243,20332533318,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62131449, 98629521, 80404006, 80404010, 139849113, 162061392],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3766678, 6040337, 6040337, 6040337, 3116523, 6040337, 6040337, 6040337, 3116523, 6491604, 4020717, 4968150, 4968149, 2778932, 2371191]⟩,
⟨29424,169900080177,52413659270,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 170456466, 250671240, 250671240, 250671240, 170456466, 250671240, 250671240, 171810507, 171810507, 171810507, 170456466, 171810507, 171810507, 171810507, 202924353, 160742957, 103936881, 116041199, 116041204, 140489421, 166190559],[1839006, 2231326, 1839006, 2231326, 2231326, 1445636, 1445636, 1445636, 2231326, 1445636, 1445636, 2214965, 2214965, 2214965, 2231326, 2214965, 2214965, 2214965, 1839006, 2393157, 3796259, 3381085, 3381085, 2764864, 2302398]⟩,
⟨50208,121434682776,21507564505,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 85561961, 81709296, 81709301, 138272572, 163366683],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 3556036, 5697766, 5697766, 5697766, 2935169, 5697766, 5697766, 5697766, 2935169, 6102990, 4661245, 4890483, 4890483, 2813568, 2349445]⟩,
⟨47855,125348854127,23827399560,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 147054153, 147054153, 122797798, 78107443, 78107443, 78107443, 147054153, 78107443, 78107443, 78107443, 147054153, 73075980, 74761620, 84286272, 84286277, 136969560, 163782501],[2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2621217, 2621217, 3191824, 5127082, 5127082, 5127082, 2621217, 5127082, 5127082, 5127082, 2621217, 5492873, 5358629, 4737150, 4737149, 2842195, 2342517]⟩,
⟨67749,127582496411,24836384455,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 127998142, 81415203, 81415203, 81415203, 153281726, 81415203, 81415203, 81415203, 153281726, 76170663, 61223404, 85407235, 85407240, 135336236, 162665088],[2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 3046155, 4907982, 4907982, 4907982, 2517464, 4907982, 4907982, 4907982, 2517464, 5261116, 6591641, 4670451, 4670451, 2878078, 2361133]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_24_0 lg mn ≤ 111446858162796628 := by decide +kernel
theorem cert : Cert pk2_28_24_24_0 ![5000000000000,1490000000000,0,0] 111446858162796628 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_24_0 111446858162796628 ≤ 113923789805339902 := by decide +kernel
end pk2_28_24_24_0_v

namespace pk2_28_24_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55306444127,0,203214409],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1033257891],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11653889668,0,266372795],
![0,0,0,0],
![257737629861,412093424235,58837826336,2012225887],
![4229671460256,0,0,0],
![40466875827259,0,0,0],
![0,1071298021954,71260196196,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2224390590321,127604005131,24841547370,407830504]
  | some i => match i.val with
    | 1 => ![449053924003,122525997708,19005143689,402137772]
    | 3 => ![414342936442,122525997708,19005143689,437540770]
    | 4 => ![414342936442,122525997708,19005143689,437540770]
    | 5 => ![1830156970865,119894990249,20438827196,598921973]
    | 7 => ![2009219386062,123030398015,22438558509,455152378]
    | 9 => ![1795085603774,119440859917,26212946258,512989647]
    | 10 => ![2007340562825,122994732507,22417575608,455613543]
    | 12 => ![1704552848311,119513326164,25934979381,541299406]
    | 13 => ![2011316850843,123070229782,22461983968,454637985]
    | 15 => ![3268115409587,119914092803,20336846937,605834564]
    | 16 => ![3601237922799,168736138997,52009952279,361476156]
    | 17 => ![3211128072824,121455192657,21512076544,501350857]
    | 18 => ![3002013374935,125369999946,23832278685,424932527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122505313880,19000977740,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62287073, 62287073, 62287073, 85331174, 62287073, 62287073, 62287073, 85331174, 58274713, 36900977, 84118694, 86457667, 137460021, 165603660],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 6475620, 6475620, 6475620, 4674977, 6475620, 6475620, 6475620, 4674977, 6933093, 11067780, 4747121, 4607949, 2831419, 2312176]⟩,
⟨67524,122505313880,19000977740,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62287073, 62287073, 62287073, 82939256, 62287073, 62287073, 62287073, 82939256, 58274713, 36044806, 83608742, 86457667, 137356728, 165603660],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 6475620, 6475620, 6475620, 4817299, 6475620, 6475620, 6475620, 4817299, 6933093, 11334972, 4777464, 4607949, 2833689, 2312176]⟩,
⟨67524,122505313880,19000977740,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62287073, 62287073, 62287073, 82939256, 62287073, 62287073, 62287073, 82939256, 58274713, 36044806, 83608742, 86457667, 137356728, 165603660],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 6475620, 6475620, 6475620, 4817299, 6475620, 6475620, 6475620, 4817299, 6933093, 11334972, 4777464, 4607949, 2833689, 2312176]⟩,
⟨52162,119874733814,20434484831,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 88050014, 88050014, 139221249, 166879243],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3748399, 6009986, 6009986, 6009986, 3098897, 6009986, 6009986, 6009986, 3098897, 6436212, 7875777, 4522913, 4522913, 2792726, 2290924]⟩,
⟨53724,123009632251,22433887121,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 90271053, 90271053, 139754103, 167243787],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 3392981, 5455943, 5455943, 5455943, 2809574, 5455943, 5455943, 5455943, 2809574, 5845018, 7236667, 4410683, 4410683, 2781019, 2284851]⟩,
⟨51492,119420677253,26207668892,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 92298538, 94463147, 139116883, 166807843],[3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 4640548, 4640548, 4640548, 3166593, 4640548, 4640548, 4640548, 3166593, 4970106, 8012139, 4308233, 4198855, 2795019, 2292114]⟩,
⟨54930,122973972537,22412910343,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 90247748, 90247748, 139748512, 167239962],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 3396009, 5461420, 5461420, 5461420, 2812418, 5461420, 5461420, 5461420, 2812418, 5850861, 7242631, 4411860, 4411860, 2781142, 2284914]⟩,
⟨51440,119493131728,25929739819,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 90968486, 94154418, 138847475, 166623532],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 4694754, 4694754, 4694754, 3341344, 4694754, 4694754, 4694754, 3341344, 5029091, 8391110, 4375441, 4214455, 2800937, 2295184]⟩,
⟨59598,123049457547,22457272910,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 90297071, 90297071, 139760345, 167248057],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 3389600, 5449829, 5449829, 5449829, 2806398, 5449829, 5449829, 5449829, 2806398, 5838496, 7230008, 4409368, 4409368, 2780882, 2284779]⟩,
⟨49350,119893833265,20332533072,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 86967597, 87936748, 87936748, 143500329, 167082741],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3766678, 6040337, 6040337, 6040337, 3116523, 6040337, 6040337, 6040337, 3116523, 6468328, 4577607, 4528636, 4528636, 2698716, 2287534]⟩,
⟨29424,168707948600,52000579115,0,0,0,0,[202924353, 248159630, 248159630, 170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 146945235, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 95184290, 118833415, 123115072, 144491635, 170484896],[1839006, 1466328, 1466328, 2231326, 2231326, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 2623032, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 4166421, 3302871, 3182936, 2676937, 2230983]⟩,
⟨50208,121434682776,21507564445,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 85561961, 89242038, 89242038, 143330746, 168388032],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 3556036, 5697766, 5697766, 5697766, 2935169, 5697766, 5697766, 5697766, 2935169, 6102990, 4661245, 4462679, 4462679, 2702441, 2265787]⟩,
⟨47855,125348854127,23827399226,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 147054153, 147054153, 122797798, 78107443, 78107443, 78107443, 147054153, 78107443, 78107443, 78107443, 147054153, 73075980, 80404006, 91819014, 91819014, 142708462, 169264965],[2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2621217, 2621217, 3191824, 5127082, 5127082, 5127082, 2621217, 5127082, 5127082, 5127082, 2621217, 5492873, 4968150, 4332464, 4332464, 2716113, 2251177]⟩,
⟨67749,127582496411,24836384167,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 127998142, 81415203, 81415203, 81415203, 153281726, 81415203, 81415203, 81415203, 153281726, 76170663, 61223404, 92939977, 92939977, 140394410, 167681843],[2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 3046155, 4907982, 4907982, 4907982, 2517464, 4907982, 4907982, 4907982, 2517464, 5261116, 6591641, 4275821, 4275821, 2766952, 2277552]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_8_0 lg mn ≤ 113242918511632681 := by decide +kernel
theorem cert : Cert pk2_28_24_8_0 ![5000000000000,1490000000000,0,0] 113242918511632681 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_8_0 113242918511632681 ≤ 115719850154175955 := by decide +kernel
end pk2_28_24_8_0_v

namespace pk2_28_28_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180578296506,83567297838,0,259193425],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339789586],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12914816449,0,303275517],
![0,0,0,0],
![638476401635,406515708161,60741452060,1623191426],
![4081654864173,0,0,0],
![40614892423341,0,0,0],
![0,1069945138538,71076688222,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253633579431,106690950861,26917629510,473454002]
  | some i => match i.val with
    | 1 => ![449053936190,130127833518,17285025688,402136946]
    | 3 => ![414342918667,120186048147,19534608238,437541049]
    | 4 => ![414342918667,130127833520,17285025614,437541049]
    | 5 => ![1000807980497,98424439842,17560637976,608659555]
    | 7 => ![1081310304053,100401237005,18635356316,552724779]
    | 9 => ![983171056192,97612123751,18647298214,622534981]
    | 10 => ![1081437160409,100404837063,18637543377,552648461]
    | 12 => ![948993046508,96853933387,18049974706,649424189]
    | 13 => ![1112967323689,101503427382,20138725427,537243903]
    | 15 => ![3020207585705,98424439842,17560637976,594406906]
    | 16 => ![3394769531921,162547033939,55525245601,297920115]
    | 17 => ![2680203828832,99080827571,17834654323,580566567]
    | 18 => ![2386566702775,111976780081,25858032155,424932527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130105914817,17281139162,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89062538, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 81944126, 86661483, 137460021, 165603660],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 4364028, 4364028, 4471749, 8023547, 8023547, 8023547, 4364028, 8023547, 8023547, 8023547, 4364028, 8399222, 11067780, 4876510, 4595822, 2831419, 2312176]⟩,
⟨67524,120165744431,19530356281,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81434173, 89160024, 137356728, 165603660],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 4550545, 4550545, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4906853, 4466823, 2833689, 2312176]⟩,
⟨67524,130105914819,17281139088,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81434173, 86661483, 137356728, 165603660],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 4550545, 4550545, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4906853, 4595822, 2833689, 2312176]⟩,
⟨52162,98407671174,17556763157,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 44888167, 86701458, 86967597, 138423639, 165909774],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3642547, 3642547, 4399991, 7025998, 7025998, 7025998, 3642547, 7025998, 7025998, 7025998, 3642547, 7524273, 9064216, 4593443, 4577607, 2810249, 2307076]⟩,
⟨53724,100384147218,18631302737,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 87884148, 88161253, 138663198, 166497461],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 4131068, 6608742, 6608742, 6608742, 3411870, 6608742, 6608742, 6608742, 3411870, 7079028, 8672065, 4531294, 4517292, 2804986, 2297285]⟩,
⟨51492,97595487039,18643249844,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 86442347, 88174516, 138371155, 166297664],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3409307, 3409307, 4128465, 6604228, 6604228, 6604228, 3409307, 6604228, 6604228, 6604228, 3409307, 7074315, 9154055, 4608860, 4516621, 2811402, 2300613]⟩,
⟨54930,100387746691,18633492157,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 87886012, 88163682, 138663575, 166497719],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 4130591, 6607916, 6607916, 6607916, 3411401, 6607916, 6607916, 6607916, 3411401, 7078165, 8671472, 4531200, 4517169, 2804978, 2297280]⟩,
⟨51440,96837419838,18046016017,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 85940224, 87511088, 138269448, 166228083],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3537516, 3537516, 4272586, 6830026, 6830026, 6830026, 3537516, 6830026, 6830026, 6830026, 3537516, 7310047, 9333871, 4638737, 4550145, 2813636, 2301773]⟩,
⟨59598,101486158550,20134391769,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 88349233, 89830998, 138757403, 166561910],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3150766, 3150766, 3803466, 6099300, 6099300, 6099300, 3150766, 6099300, 6099300, 6099300, 3150766, 6530837, 8524104, 4507793, 4432919, 2802916, 2296211]⟩,
⟨49350,98407671174,17556775090,0,0,0,0,[107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 94698049, 86967597, 86967597, 144432973, 165909774],[3669168, 3669168, 3669168, 3669168, 3669168, 3669168, 3669168, 3669168, 3642547, 3642547, 4399991, 7025998, 7025998, 7025998, 3642547, 7025998, 7025998, 7025998, 3642547, 7524273, 4186985, 4577607, 4577607, 2678226, 2307076]⟩,
⟨29424,162519848925,55515301398,0,0,0,0,[202924353, 202924353, 250671240, 250671240, 202924353, 250671240, 202924353, 202924353, 202924353, 202924353, 202924353, 181977428, 181977428, 181977428, 202924353, 181977428, 170456466, 181977428, 202924353, 170254953, 103936881, 121872066, 129133695, 145547595, 171207314],[1839006, 1839006, 1445636, 1445636, 1839006, 1445636, 1839006, 1839006, 1839006, 1839006, 1839006, 2092114, 2092114, 2092114, 1839006, 2092114, 2231326, 2092114, 1839006, 2234683, 3796259, 3217755, 3014346, 2653738, 2222253]⟩,
⟨50208,99063952276,17830739600,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 86311625, 87271938, 87271938, 143421189, 166214115],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 4328647, 6911421, 6911421, 6911421, 3583732, 6911421, 6911421, 6911421, 3583732, 7404289, 4616639, 4562229, 4562229, 2700454, 2302005]⟩,
⟨47855,111957809913,25852823624,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 159553856, 159553856, 133235694, 84746613, 84746613, 84746613, 159553856, 84746613, 84746613, 84746613, 159553856, 79287473, 79068859, 96183252, 96183252, 142547383, 169154765],[2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2412968, 2412968, 2924227, 4709759, 4709759, 4709759, 2412968, 4709759, 4709759, 4709759, 2412968, 5045419, 5060548, 4124173, 4124173, 2719651, 2253013]⟩,
⟨67749,106672839346,26912129059,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 152514967, 152514967, 138695360, 84560616, 84560616, 84560616, 152514967, 84560616, 84560616, 84560616, 152514967, 80868721, 51124285, 90415816, 97360114, 139175998, 166848285],[2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 2530238, 2530238, 2804279, 4720826, 4720826, 4720826, 2530238, 4720826, 4720826, 4720826, 2530238, 4940498, 7934901, 4403368, 4074402, 2793720, 2291440]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_28_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_12_0 lg mn ≤ 103807254755367077 := by decide +kernel
theorem cert : Cert pk2_28_28_12_0 ![5000000000000,1490000000000,0,0] 103807254755367077 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_12_0 103807254755367077 ≤ 106284186397910351 := by decide +kernel
end pk2_28_28_12_0_v

namespace pk2_28_28_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![18786142534,64774449022,0,228413085],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1142435217],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11133601533,0,274892514],
![0,0,0,0],
![521860356301,364415712443,52611815618,2301006625],
![2820295243215,0,0,0],
![40176483887183,0,0,0],
![0,1144518403508,72445504942,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1741925680922,118057625910,24701997634,435843198]
  | some i => match i.val with
    | 1 => ![449053924003,120210977757,19528967000,402137071]
    | 3 => ![414342929167,120210991766,19528967000,437541264]
    | 4 => ![414342929167,120210991766,19528967000,437541264]
    | 5 => ![1414627056834,111408716411,19780677842,544087888]
    | 7 => ![1542476677475,112774562578,20647940127,496167510]
    | 9 => ![1388452939062,109567501105,22470998244,554435871]
    | 10 => ![1541724209545,112758702804,20637866015,496449664]
    | 12 => ![1327767164111,108699059866,22013998745,582682749]
    | 13 => ![1562591859218,113198645130,20917204961,488628106]
    | 15 => ![3291283644713,111408716411,19780677842,524598571]
    | 16 => ![3673177729424,166453147063,52009952234,361476156]
    | 17 => ![2846484607575,111408716411,19780677842,524598571]
    | 18 => ![2708685559760,118992977421,23779461048,425704764]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120190669992,19524715959,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 80465747, 80465747, 80465747, 57437565, 57437565, 57437565, 80465747, 57437565, 57437565, 57437565, 80465747, 54929855, 36900977, 75676518, 80124443, 132401847, 160586905],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 4964476, 4964476, 4964476, 7040839, 7040839, 7040839, 4964476, 7040839, 7040839, 7040839, 4964476, 7369421, 11067780, 5295313, 4987497, 2942546, 2395757]⟩,
⟨67524,120190683998,19524715959,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77598687, 77598687, 77598687, 55391017, 55391017, 55391017, 77598687, 55391017, 55391017, 55391017, 77598687, 52972659, 36044806, 75067946, 80124443, 132298554, 160586905],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5162291, 5162291, 5162291, 7304242, 7304242, 7304242, 5162291, 7304242, 7304242, 7304242, 5162291, 7648914, 11334972, 5337429, 4987497, 2944815, 2395757]⟩,
⟨67524,120190683998,19524715959,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77598687, 77598687, 77598687, 55391017, 55391017, 55391017, 77598687, 55391017, 55391017, 55391017, 77598687, 52972659, 36044806, 75067946, 80124443, 132298554, 160586905],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5162291, 5162291, 5162291, 7304242, 7304242, 7304242, 5162291, 7304242, 7304242, 7304242, 5162291, 7648914, 11334972, 5337429, 4987497, 2944815, 2395757]⟩,
⟨52162,111389838522,19776442390,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 118397139, 118397139, 101921585, 64828795, 64828795, 64828795, 118397139, 64828795, 64828795, 64828795, 118397139, 60652705, 48228166, 80404006, 80404010, 133768421, 160866472],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3315092, 3315092, 3881490, 6214564, 6214564, 6214564, 3315092, 6214564, 6214564, 6214564, 3315092, 6657466, 8421086, 4968150, 4968149, 2912523, 2391099]⟩,
⟨53724,112755462815,20643559615,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 81367247, 81367251, 134148876, 161829713],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3710919, 5947751, 5947751, 5947751, 3062753, 5947751, 5947751, 5947751, 3062753, 6370356, 7894329, 4910836, 4910835, 2904164, 2375051]⟩,
⟨51492,109548922311,22466328736,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 116235207, 116235207, 115783694, 73646005, 73646005, 73646005, 116235207, 73646005, 73646005, 73646005, 116235207, 68901935, 47582564, 83269075, 83392065, 133690532, 161539205],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3375651, 3375651, 3388298, 5447476, 5447476, 5447476, 3375651, 5447476, 5447476, 5447476, 3375651, 5835986, 8537764, 4797674, 4790356, 2914234, 2379891]⟩,
⟨54930,112739605617,20633489854,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 81356058, 81356062, 134146637, 161818524],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3712724, 5950750, 5950750, 5950750, 3064494, 5950750, 5950750, 5950750, 3064494, 6373528, 7897255, 4911501, 4911501, 2904213, 2375237]⟩,
⟨51440,108680622145,22009396124,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 111222675, 111222675, 111222675, 72148243, 72148243, 72148243, 111222675, 72148243, 72148243, 72148243, 111222675, 67500654, 46085706, 82205096, 82884490, 133509942, 161415658],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3542820, 3542820, 3542820, 5566758, 5566758, 5566758, 3542820, 5566758, 5566758, 5566758, 3542820, 5963234, 8821402, 4860982, 4820558, 2918201, 2381949]⟩,
⟨59598,113179476477,20912744844,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 81666311, 81666315, 134208735, 161893725],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3662657, 5867615, 5867615, 5867615, 3016213, 5867615, 5867615, 5867615, 3016213, 6285556, 7816119, 4893041, 4893041, 2902849, 2373985]⟩,
⟨49350,111389838522,19776454323,0,0,0,0,[121140423, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828795, 64828795, 64828795, 122054244, 64828795, 64828795, 64828795, 122054244, 60652705, 94517198, 80404006, 80404010, 139352980, 160866472],[3238249, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3881490, 6214564, 6214564, 6214564, 3212652, 6214564, 6214564, 6214564, 3212652, 6657466, 4196124, 4968150, 4968149, 2789832, 2391099]⟩,
⟨29424,166425327525,52000579070,0,0,0,0,[202924353, 250671240, 250671240, 170456466, 250671240, 170456466, 250671240, 250671240, 250671240, 170456466, 250671240, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 146945235, 170456466, 159476139, 103936881, 116200049, 116200054, 140489421, 166190559],[1839006, 1445636, 1445636, 2231326, 1445636, 2231326, 1445636, 1445636, 1445636, 2231326, 1445636, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2623032, 2231326, 2414262, 3796259, 3376636, 3376635, 2764864, 2302398]⟩,
⟨50208,111389838522,19776446999,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828795, 64828795, 64828795, 122054244, 64828795, 64828795, 64828795, 122054244, 60652705, 83545924, 80404006, 80404010, 138029346, 160866472],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3881490, 6214564, 6214564, 6214564, 3212652, 6214564, 6214564, 6214564, 3212652, 6657466, 4781201, 4968150, 4968149, 2818911, 2391099]⟩,
⟨47855,118972867513,23774590170,0,0,0,0,[146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 122525661, 77934339, 77934339, 77934339, 146728261, 77934339, 77934339, 77934339, 146728261, 72914026, 80147016, 84845329, 84845333, 137619283, 164226999],[2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 3199446, 5139062, 5139062, 5139062, 2627799, 5139062, 5139062, 5139062, 2627799, 5505771, 4985934, 4703885, 4703885, 2827920, 2335111]⟩,
⟨67749,118037667944,24696857101,0,0,0,0,[143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 145431381, 145431381, 127279111, 80957845, 80957845, 80957845, 145431381, 80957845, 80957845, 80957845, 145431381, 75742766, 56301216, 85869961, 85869966, 134742397, 162258822],[2690381, 2690381, 2690381, 2690381, 2690381, 2690381, 2690381, 2690381, 2656291, 2656291, 3066296, 4935195, 4935195, 4935195, 2656291, 4935195, 4935195, 4935195, 2656291, 5290729, 7187094, 4642918, 4642918, 2891125, 2367902]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_28_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_24_0 lg mn ≤ 106357838424372633 := by decide +kernel
theorem cert : Cert pk2_28_28_24_0 ![5000000000000,1490000000000,0,0] 106357838424372633 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_24_0 106357838424372633 ≤ 108834770066915907 := by decide +kernel
end pk2_28_28_24_0_v

namespace pk2_28_28_28_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180578296506,83567297838,0,248704655],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1350278356],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12848698542,0,303275517],
![0,0,0,0],
![638476401635,355906137951,55033555045,1949737299],
![2817932679159,0,0,0],
![40178846451239,0,0,0],
![0,1145373293400,72234249349,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253633579403,109481298948,26373724376,473454002]
  | some i => match i.val with
    | 1 => ![449053924003,129979971497,17318483255,402136946]
    | 3 => ![414342918667,120049169378,19565580270,437541049]
    | 4 => ![414342918667,129979971499,17318483166,437541049]
    | 5 => ![1000807980497,98113436439,17650859534,601986770]
    | 7 => ![1081310304053,100401237005,18635356434,552724632]
    | 9 => ![983171056192,97612123751,18647298214,619350185]
    | 10 => ![1081437160409,100404837063,18637543404,552648461]
    | 12 => ![948993046508,96854022315,18049974807,635689198]
    | 13 => ![1112967323689,101503427382,20138725647,537243903]
    | 15 => ![3020207585705,98081415248,17656691494,601640132]
    | 16 => ![3020207585705,140475285287,52009952234,361476156]
    | 17 => ![2635000208840,99080827571,17834654568,591055517]
    | 18 => ![2338004806405,111976780081,25916380585,424932527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129958076814,17314591294,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89234931, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 75635097, 80359078, 132401847, 160586905],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 4364028, 4364028, 4463038, 8023547, 8023547, 8023547, 4364028, 8023547, 8023547, 8023547, 4364028, 8399222, 11067780, 5298180, 4971259, 2942546, 2395757]⟩,
⟨67524,120028887898,19561323281,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 75026524, 82854858, 132298554, 160586905],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 4550545, 4550545, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 5340296, 4822321, 2944815, 2395757]⟩,
⟨67524,129958076816,17314591205,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 75026524, 80359078, 132298554, 160586905],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 4550545, 4550545, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 5340296, 4971259, 2944815, 2395757]⟩,
⟨52162,98096718291,17646970059,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108912471, 108912471, 90947527, 57848566, 57848566, 57848566, 108912471, 57848566, 57848566, 57848566, 108912471, 54122122, 44888167, 80728233, 80728238, 133365465, 160956065],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3623182, 3623182, 4376500, 6987941, 6987941, 6987941, 3623182, 6987941, 6987941, 6987941, 3623182, 7484767, 9064216, 4948858, 4948857, 2921376, 2389606]⟩,
⟨53724,100384147218,18631302854,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 81821683, 81821688, 133605024, 161480706],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 4131068, 6608742, 6608742, 6608742, 3411870, 6608742, 6608742, 6608742, 3411870, 7079028, 8672065, 4883796, 4883796, 2916113, 2380866]⟩,
⟨51492,97595487039,18643249844,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 80404006, 81834951, 133312981, 161280909],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3409307, 3409307, 4128465, 6604228, 6604228, 6604228, 3409307, 6604228, 6604228, 6604228, 3409307, 7074315, 9154055, 4968150, 4883007, 2922529, 2384194]⟩,
⟨54930,100387746691,18633492184,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 81824112, 81824117, 133605401, 161480964],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 4130591, 6607916, 6607916, 6607916, 3411401, 6607916, 6607916, 6607916, 3411401, 7078165, 8671472, 4883651, 4883651, 2916104, 2380861]⟩,
⟨51440,96837508752,18046016118,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 80404006, 81171523, 133211274, 161211328],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3537516, 3537516, 4272586, 6830026, 6830026, 6830026, 3537516, 6830026, 6830026, 6830026, 3537516, 7310047, 9333871, 4968150, 4922481, 2924763, 2385354]⟩,
⟨59598,101486158550,20134391989,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 83278895, 83491433, 133699229, 161545155],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3150766, 3150766, 3803466, 6099300, 6099300, 6099300, 3150766, 6099300, 6099300, 6099300, 3150766, 6530837, 8524104, 4797090, 4784444, 2914043, 2379792]⟩,
⟨49350,98064702302,17652813005,0,0,0,0,[106306945, 106306945, 106306945, 106306945, 106306945, 106306945, 106306945, 106306945, 108948456, 108948456, 90977577, 57867679, 57867679, 57867679, 108948456, 57867679, 57867679, 57867679, 108948456, 54140004, 94698049, 80734711, 80734715, 139374799, 160962542],[3713816, 3713816, 3713816, 3713816, 3713816, 3713816, 3713816, 3713816, 3621930, 3621930, 4374982, 6985481, 6985481, 6985481, 3621930, 6985481, 6985481, 6985481, 3621930, 7482214, 4186985, 4948472, 4948472, 2789352, 2389498]⟩,
⟨29424,140451685702,52000579070,0,0,0,0,[207962177, 207962177, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 94698049, 116717711, 118889804, 139374799, 165428007],[1797501, 1797501, 1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 4186985, 3362135, 3301292, 2789352, 2315102]⟩,
⟨50208,99063952276,17830739845,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 85196646, 80932369, 80932373, 138228498, 161160200],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 4328647, 6911421, 6911421, 6911421, 3583732, 6911421, 6911421, 6911421, 3583732, 7404289, 4682981, 4936711, 4936711, 2814536, 2386205]⟩,
⟨47855,111957809913,25911162576,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 159913886, 159913886, 133536338, 84937842, 84937842, 84937842, 159913886, 84937842, 84937842, 84937842, 159913886, 79466384, 77871050, 89908488, 89908493, 137344698, 164039146],[2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2406969, 2406969, 2917622, 4698380, 4698380, 4698380, 2406969, 4698380, 4698380, 4698380, 2406969, 5033037, 5143442, 4429003, 4429003, 2833953, 2338241]⟩,
⟨67749,109462734157,26368312280,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 152514967, 152514967, 135892842, 84560616, 84560616, 84560616, 152514967, 84560616, 84560616, 84560616, 152514967, 80868721, 51124285, 85745136, 90416450, 134117824, 161831530],[2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 2530238, 2530238, 2865850, 4720826, 4720826, 4720826, 2530238, 4720826, 4720826, 4720826, 2530238, 4940498, 7934901, 4650345, 4403336, 2904846, 2375021]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_28_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_28_0 lg mn ≤ 102013433060719158 := by decide +kernel
theorem cert : Cert pk2_28_28_28_0 ![5000000000000,1490000000000,0,0] 102013433060719158 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_28_0 102013433060719158 ≤ 104490364703262432 := by decide +kernel
end pk2_28_28_28_0_v

namespace pk2_28_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145997452698,87621429126,51066570,201784532],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1063664161],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7220226751,317512712,233167033],
![0,0,0,0],
![204810551498,439727701689,64339925061,1735275390],
![5726046764724,0,0,0],
![40353840726048,0,0,0],
![0,992802329744,69647942145,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2224390590321,127604005131,24841547511,407830504]
  | some i => match i.val with
    | 1 => ![449053936078,124010004640,18669442367,402137459]
    | 3 => ![414342916038,124010004640,18669442367,437540770]
    | 4 => ![414342916038,124010004640,18669442367,437540770]
    | 5 => ![1830156970865,119894972811,20438827208,562966223]
    | 7 => ![2009219386062,123030398015,22438558509,455152378]
    | 9 => ![1795085603774,119660172164,26212946271,512989647]
    | 10 => ![2007340562825,122994732507,22417575653,455613289]
    | 12 => ![1704552848311,120155246131,25934979451,541299406]
    | 13 => ![2011316850843,123070229782,22461983671,454637985]
    | 15 => ![3488454291236,119776777966,20336847007,572223409]
    | 16 => ![3603492574196,147653667315,51958890723,361476156]
    | 17 => ![3211128072824,121455192657,21512076324,493893775]
    | 18 => ![2908943012186,125369999946,23832278698,424932527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,123989079744,18665330951,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61354200, 61354200, 61354200, 95391791, 61354200, 61354200, 61354200, 95391791, 58375513, 39196622, 89795764, 92605177, 141853527, 169960505],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4157646, 4157646, 4157646, 6576555, 6576555, 6576555, 4157646, 6576555, 6576555, 6576555, 4157646, 6920120, 10405782, 4434699, 4292739, 2734895, 2239589]⟩,
⟨67524,123989079744,18665330951,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 89369676, 92605177, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4272795, 4272795, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6920120, 10645157, 4456230, 4292739, 2737165, 2239589]⟩,
⟨67524,123989079744,18665330951,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 89369676, 92605177, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4272795, 4272795, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6920120, 10645157, 4456230, 4292739, 2737165, 2239589]⟩,
⟨52162,119874716379,20434484843,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126430364, 126430364, 105575871, 67153152, 67153152, 67153152, 126430364, 67153152, 67153152, 67153152, 128389539, 63800913, 53795003, 94570377, 94570377, 143614755, 171236088],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3090070, 3090070, 3739246, 5994790, 5994790, 5994790, 3090070, 5994790, 5994790, 5994790, 3035191, 6320136, 7531481, 4193436, 4193436, 2696202, 2221906]⟩,
⟨53724,123009632251,22433887121,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138769468, 138769468, 115879659, 73707037, 73707037, 73707037, 138769468, 73707037, 73707037, 73707037, 140728643, 69932615, 58211699, 96791416, 96791416, 144147609, 171600632],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2802651, 2802651, 3385610, 5442616, 5442616, 5442616, 2802651, 5442616, 5442616, 5442616, 2759609, 5743211, 6941204, 4098453, 4098453, 2684495, 2217501]⟩,
⟨51492,119639953874,26207668905,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 133759125, 133759125, 133759125, 86077150, 86077150, 86077150, 133759125, 86077150, 86077150, 86077150, 133759125, 81505881, 52929942, 96630381, 100983510, 143510389, 171164688],[3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 2912727, 2912727, 2912727, 4630590, 4630590, 4630590, 2912727, 4630590, 4630590, 4630590, 2912727, 4902587, 7655014, 4105264, 3921162, 2698494, 2222768]⟩,
⟨54930,122973972537,22412910388,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138639996, 138639996, 115771543, 73638268, 73638268, 73638268, 138639996, 73638268, 73638268, 73638268, 140599171, 69868276, 58165356, 96768111, 96768111, 144142018, 171596807],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2805496, 2805496, 3388639, 5448093, 5448093, 5448093, 2805496, 5448093, 5448093, 5448093, 2762453, 5748335, 6947168, 4099439, 4099439, 2684618, 2217547]⟩,
⟨51440,120134947419,25929739889,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 80653561, 50696888, 95519064, 100674781, 143240981, 170980377],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3059533, 3059533, 3059533, 4746549, 4746549, 4746549, 3059533, 4746549, 4746549, 4746549, 3059533, 4953301, 8002272, 4152263, 3934219, 2704413, 2224996]⟩,
⟨59598,123049457547,22457272613,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138914010, 138914010, 116000359, 73783810, 73783810, 73783810, 138914010, 73783810, 73783810, 73783810, 140873185, 70004443, 58263437, 96817433, 96817433, 144153851, 171604902],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2799476, 2799476, 3382229, 5436502, 5436502, 5436502, 2799476, 5436502, 5436502, 5436502, 2756433, 5737491, 6934545, 4097353, 4097353, 2684358, 2217449]⟩,
⟨49350,119756540734,20332533142,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125801106, 125801106, 105050408, 66818923, 66818923, 66818923, 125801106, 66818923, 66818923, 66818923, 127760281, 63488214, 94698049, 94457111, 94457111, 148549520, 171812439],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3107697, 3107697, 3757525, 6025140, 6025140, 6025140, 3107697, 6025140, 6025140, 6025140, 3052818, 6352253, 4186985, 4199160, 4199160, 2596304, 2214941]⟩,
⟨29424,147628901644,51949525853,0,0,0,0,[203749920, 170456466, 203749920, 202924353, 170456466, 170456466, 202924353, 202924353, 250671240, 202924353, 250671240, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 160449719, 97535551, 118829110, 129578722, 148891851, 174846331],[1832204, 2231326, 1832204, 1839006, 2231326, 2231326, 1839006, 1839006, 1445636, 1839006, 1445636, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2398042, 4066982, 3302992, 3004569, 2590601, 2178282]⟩,
⟨50208,121434682776,21507564225,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 133052720, 133052720, 111105880, 70670600, 70670600, 70670600, 133052720, 70670600, 70670600, 70670600, 135011895, 67091777, 87857606, 95762401, 95762401, 147724252, 173117729],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2928246, 2928246, 3546883, 5684438, 5684438, 5684438, 2928246, 5684438, 5684438, 5684438, 2885204, 6000363, 4532635, 4141972, 4141972, 2610053, 2199169]⟩,
⟨47855,125348854127,23827399239,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 147369253, 147369253, 123060923, 78274791, 78274791, 78274791, 147369253, 78274791, 78274791, 78274791, 149328428, 74206128, 80404006, 98339377, 98339377, 146825009, 173432333],[2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2615968, 2615968, 3184453, 5115501, 5115501, 5115501, 2615968, 5115501, 5115501, 5115501, 2583327, 5402868, 4968150, 4032987, 4032987, 2625673, 2195368]⟩,
⟨67749,127582496411,24836384308,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153596826, 153596826, 128261267, 81582552, 81582552, 81582552, 153596826, 81582552, 81582552, 81582552, 155556001, 77300811, 63519049, 99460340, 99460340, 144787916, 172038688],[2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2512214, 2512214, 3038784, 4898025, 4898025, 4898025, 2512214, 4898025, 4898025, 4898025, 2479573, 5182905, 6349086, 3985580, 3985580, 2670428, 2212208]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_8_0_0 lg mn ≤ 115938332940458685 := by decide +kernel
theorem cert : Cert pk2_28_8_0_0 ![5000000000000,1490000000000,0,0] 115938332940458685 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_8_0_0 115938332940458685 ≤ 118415264583001959 := by decide +kernel
end pk2_28_8_0_0_v

namespace pk2_28_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55176122826,0,203214409],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1040715014],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11731567167,0,266372796],
![0,0,0,0],
![257737629861,469488526695,63750205392,1764100902],
![5746547240645,0,0,0],
![40426410624461,0,0,0],
![0,992207864476,70327380573,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2224390590321,127604005131,24841547604,407830504]
  | some i => match i.val with
    | 1 => ![449053924003,122777610785,18948302833,402137088]
    | 3 => ![414342916038,122777610785,18948302833,437540770]
    | 4 => ![414342916038,122777610785,18948302833,437540770]
    | 5 => ![1830156970865,119894982210,20438827531,589120593]
    | 7 => ![2009219386062,123030398015,22438558509,455152378]
    | 9 => ![1795085603774,119440859917,26212946258,512989647]
    | 10 => ![2007340562825,122994732507,22417575608,455613759]
    | 12 => ![1704552848311,118922852276,25934979239,541299406]
    | 13 => ![2011316850843,123070229782,22461983658,454637985]
    | 15 => ![3581524653985,120044414105,20336846743,598377440]
    | 16 => ![3605221563203,168866463105,52009952234,361476156]
    | 17 => ![3211128072824,121455192657,21512076550,493893403]
    | 18 => ![3002013374935,125369999946,23832278965,424932527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122756886085,18944146117,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 88904947, 91850546, 141853527, 169960505],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 6494753, 6494753, 6494753, 4674977, 6494753, 6494753, 6494753, 4674977, 6955525, 11067780, 4479712, 4330870, 2734895, 2239589]⟩,
⟨67524,122756886085,18944146117,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 88478859, 91850546, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 6494753, 6494753, 6494753, 4817299, 6494753, 6494753, 6494753, 4817299, 6955525, 11334972, 4501243, 4330870, 2737165, 2239589]⟩,
⟨67524,122756886085,18944146117,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 88478859, 91850546, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 6494753, 6494753, 6494753, 4817299, 6494753, 6494753, 6494753, 4817299, 6955525, 11334972, 4501243, 4330870, 2737165, 2239589]⟩,
⟨52162,119874725776,20434485166,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 93506025, 93506025, 143614755, 171236088],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3748399, 6009986, 6009986, 6009986, 3098897, 6009986, 6009986, 6009986, 3098897, 6436212, 7875777, 4247219, 4247219, 2696202, 2221906]⟩,
⟨53724,123009632251,22433887121,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 95727063, 95727063, 144147609, 171600632],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 3392981, 5455943, 5455943, 5455943, 2809574, 5455943, 5455943, 5455943, 2809574, 5845018, 7236667, 4143466, 4143466, 2684495, 2217501]⟩,
⟨51492,119420677253,26207668892,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 95739564, 99919157, 143510389, 171164688],[3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 4640548, 4640548, 4640548, 3166593, 4640548, 4640548, 4640548, 3166593, 4970106, 8012139, 4142938, 3966176, 2698494, 2222768]⟩,
⟨54930,122973972537,22412910343,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 95703758, 95703758, 144142018, 171596807],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 3396009, 5461420, 5461420, 5461420, 2812418, 5461420, 5461420, 5461420, 2812418, 5850861, 7242631, 4144452, 4144452, 2684618, 2217547]⟩,
⟨51440,118902753759,25929739677,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 94628247, 99610428, 143240981, 170980377],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 4694754, 4694754, 4694754, 3341344, 4694754, 4694754, 4694754, 3341344, 5029091, 8391110, 4190512, 3979232, 2704413, 2224996]⟩,
⟨59598,123049457547,22457272600,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 95753081, 95753081, 144153851, 171604902],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 3389600, 5449829, 5449829, 5449829, 2806398, 5449829, 5449829, 5449829, 2806398, 5838496, 7230008, 4142366, 4142366, 2684358, 2217449]⟩,
⟨49350,120024133396,20332532878,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 94698049, 93392758, 93392758, 148826479, 171502717],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3766678, 6040337, 6040337, 6040337, 3116523, 6040337, 6040337, 6040337, 3116523, 6468328, 4186985, 4252942, 4252942, 2591690, 2218684]⟩,
⟨29424,168838251537,52000579070,0,0,0,0,[248434148, 170456466, 248434148, 202924353, 170456466, 170456466, 202924353, 202924353, 248434148, 202924353, 248434148, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 95282552, 117959517, 128571082, 148896996, 174849851],[1464067, 2231326, 1464067, 1839006, 2231326, 2231326, 1839006, 1839006, 1464067, 1839006, 1464067, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 4162266, 3327350, 3030106, 2590515, 2178239]⟩,
⟨50208,121434682776,21507564451,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 85561961, 94698049, 94698049, 147724252, 172808008],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 3556036, 5697766, 5697766, 5697766, 2935169, 5697766, 5697766, 5697766, 2935169, 6102990, 4661245, 4186985, 4186985, 2610053, 2202912]⟩,
⟨47855,125348854127,23827399506,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 147054153, 147054153, 122797798, 78107443, 78107443, 78107443, 147054153, 78107443, 78107443, 78107443, 147054153, 73075980, 80404006, 97275025, 97275025, 147101968, 173621810],[2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2621217, 2621217, 3191824, 5127082, 5127082, 5127082, 2621217, 5127082, 5127082, 5127082, 2621217, 5492873, 4968150, 4078000, 4078000, 2620421, 2193078]⟩,
⟨67749,127582496411,24836384401,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 127998142, 81415203, 81415203, 81415203, 153281726, 81415203, 81415203, 81415203, 153281726, 76170663, 61223404, 98395988, 98395988, 144787916, 172038688],[2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 3046155, 4907982, 4907982, 4907982, 2517464, 4907982, 4907982, 4907982, 2517464, 5261116, 6591641, 4030593, 4030593, 2670428, 2212208]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_8_8_0 lg mn ≤ 114775304600982124 := by decide +kernel
theorem cert : Cert pk2_28_8_8_0 ![5000000000000,1490000000000,0,0] 114775304600982124 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_8_8_0 114775304600982124 ≤ 117252236243525398 := by decide +kernel
end pk2_28_8_8_0_v

namespace pk2_29_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531755483922,110837653600,1276403725,172943319],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1031644042],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8985269681,195832112,232850953],
![0,0,0,0],
![0,413541103794,70116177912,1523999468],
![6050426972463,0,0,0],
![39848513038582,0,0,0],
![0,994007660235,62768032739,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067928248490,124145148732,23094208442,440753754]
  | some i => match i.val with
    | 1 => ![449053936078,124010004640,18669442124,402137789]
    | 3 => ![414342921612,124010004640,18669442124,437540770]
    | 4 => ![414342921612,124010004640,18669442124,437540770]
    | 5 => ![1830156970865,119894972811,20438827523,520870648]
    | 7 => ![2009219386062,123030398015,22438558465,455152378]
    | 9 => ![1823620763924,121531005082,25795892562,504066698]
    | 10 => ![2007340562825,122994732507,22417575655,455613289]
    | 12 => ![1704552848311,120155246131,25934979179,541299406]
    | 13 => ![2011316850843,123070229782,22461983640,454637985]
    | 15 => ![3066617128912,119776742194,20336846895,525181795]
    | 16 => ![4137617374657,149397663039,50733558095,361476156]
    | 17 => ![2594777653011,121455192657,21512076542,475498933]
    | 18 => ![2571899193007,122782999613,22293043068,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,123989079744,18665330708,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 95998810, 100246476, 141853527, 169960505],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 3214894, 3214894, 3845498, 6158969, 6158969, 6158969, 3214894, 6158969, 6158969, 6158969, 3214894, 6529796, 9322724, 4131974, 3952333, 2734895, 2239589]⟩,
⟨67524,123989079744,18665330708,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 95572722, 100246476, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 3281895, 3281895, 3845498, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6529796, 9514741, 4149994, 3952333, 2737165, 2239589]⟩,
⟨67524,123989079744,18665330708,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 95572722, 100246476, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 3281895, 3281895, 3845498, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6529796, 9514741, 4149994, 3952333, 2737165, 2239589]⟩,
⟨52162,119874716379,20434485158,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 133991162, 133991162, 111889526, 71169036, 71169036, 71169036, 133991162, 71169036, 71169036, 71169036, 135199520, 67185000, 58258197, 102211677, 102211677, 143614755, 171236088],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 2907629, 2907629, 3519624, 5644743, 5644743, 5644743, 2907629, 5644743, 5644743, 5644743, 2881082, 5991897, 6935219, 3869221, 3869221, 2696202, 2221906]⟩,
⟨53724,123009632251,22433887077,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 146330266, 146330266, 122193314, 77722921, 77722921, 77722921, 146330266, 77722921, 77722921, 77722921, 147538624, 73316702, 62674894, 104432715, 104432715, 144147609, 171600632],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2636543, 2636543, 3208756, 5153693, 5153693, 5153693, 2636543, 5153693, 5153693, 5153693, 2613146, 5473702, 6435788, 3779012, 3779012, 2684495, 2217501]⟩,
⟨51492,121510482886,25790682944,0,0,0,0,[125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 162307884, 162307884, 139492267, 88726189, 88726189, 88726189, 162307884, 88726189, 88726189, 88726189, 162307884, 83611171, 58096978, 103183706, 108161601, 143595304, 171222781],[3111513, 3111513, 3111513, 3111513, 3111513, 3111513, 3111513, 3111513, 2367085, 2367085, 2786771, 4488745, 4488745, 4488745, 2367085, 4488745, 4488745, 4488745, 2367085, 4777319, 6955969, 3828112, 3649301, 2696629, 2222067]⟩,
⟨54930,122973972537,22412910390,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 146200794, 146200794, 122085199, 77654152, 77654152, 77654152, 146200794, 77654152, 77654152, 77654152, 147409152, 73252363, 62628550, 104409410, 104409410, 144142018, 171596807],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2639387, 2639387, 3211784, 5158452, 5158452, 5158452, 2639387, 5158452, 5158452, 5158452, 2615303, 5478826, 6440547, 3779822, 3779822, 2684618, 2217547]⟩,
⟨51440,120134947419,25929739617,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 140208924, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84037648, 55160083, 101722110, 105262689, 143240981, 170980377],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 2503782, 2503782, 2771027, 4739847, 4739847, 4739847, 2503782, 4739847, 4739847, 4739847, 2503782, 4751943, 7336543, 3889926, 3750141, 2704413, 2224996]⟩,
⟨59598,123049457547,22457272582,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 146474808, 146474808, 122314014, 77799694, 77799694, 77799694, 146474808, 77799694, 77799694, 77799694, 147683166, 73388530, 62726632, 104458733, 104458733, 144153851, 171604902],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2633367, 2633367, 3205375, 5148380, 5148380, 5148380, 2633367, 5148380, 5148380, 5148380, 2610738, 5467982, 6430474, 3778106, 3778106, 2684358, 2217449]⟩,
⟨49350,119756504967,20332533030,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 133361904, 133361904, 111364064, 70834807, 70834807, 70834807, 133361904, 70834807, 70834807, 70834807, 134570262, 66872302, 88756340, 102098410, 102098410, 147294216, 171812439],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 2921454, 2921454, 3537902, 5671361, 5671361, 5671361, 2921454, 5671361, 5671361, 5671361, 2894907, 6020293, 4487222, 3874011, 3874011, 2617218, 2214941]⟩,
⟨29424,149372614065,50724392274,0,0,0,0,[207423586, 170456466, 207423586, 170456466, 170456466, 207423586, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 250671240, 170456466, 170456466, 170456466, 250671240, 160076614, 115173298, 131588693, 135859083, 150481301, 175933728],[1801938, 2231326, 1801938, 2231326, 2231326, 1801938, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 1445636, 2231326, 2231326, 2231326, 1445636, 2404258, 3405396, 2960411, 2866591, 2564120, 2165143]⟩,
⟨50208,121434682776,21507564443,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 140613518, 140613518, 117419535, 74686484, 74686484, 74686484, 140613518, 74686484, 74686484, 74686484, 141821876, 70475864, 77118094, 103403701, 103403701, 145890115, 172792740],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2762138, 2762138, 3342476, 5364612, 5364612, 5364612, 2762138, 5364612, 5364612, 5364612, 2735591, 5699947, 5195550, 3818808, 3818808, 2646213, 2203096]⟩,
⟨47855,122762274037,22288413649,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 145432380, 145432380, 121443534, 77246011, 77246011, 77246011, 145432380, 77246011, 77246011, 77246011, 146640739, 72870514, 76553780, 104271096, 104271096, 145822033, 172746163],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2656269, 2656269, 3229758, 5186697, 5186697, 5186697, 2656269, 5186697, 5186697, 5186697, 2629722, 5509237, 5234603, 3784634, 3784634, 2647708, 2203659]⟩,
⟨60285,124124201883,23089368280,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 150375876, 150375876, 125571607, 79871737, 79871737, 79871737, 150375876, 79871737, 79871737, 79871737, 151584234, 75327097, 64122992, 105160925, 105160925, 144322315, 171720154],[2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2565876, 2565876, 3114125, 5004985, 5004985, 5004985, 2565876, 5004985, 5004985, 5004985, 2545744, 5319495, 6287056, 3753680, 3753680, 2680657, 2216057]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_0_0_0 lg mn ≤ 113844401760983561 := by decide +kernel
theorem cert : Cert pk2_29_0_0_0 ![5000000000000,1490000000000,0,0] 113844401760983561 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_0_0_0 113844401760983561 ≤ 116237772125723607 := by decide +kernel
end pk2_29_0_0_0_v

namespace pk2_29_12_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![342094479942,96644462260,223169555,223125398],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1128957916],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8177165362,0,273967494],
![0,0,0,0],
![291622393227,440898458999,66757042308,1558440824],
![5726046764724,0,0,0],
![40353840726048,0,0,0],
![0,993621005589,66688133304,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1611392971119,114517345045,21570468105,474216516]
  | some i => match i.val with
    | 1 => ![449053936078,120968565579,19357543884,402137071]
    | 3 => ![414342916038,120968583546,19357543884,437540770]
    | 4 => ![414342916038,120968583546,19357543884,437540770]
    | 5 => ![1414627056834,110543194387,19630759953,555833452]
    | 7 => ![1542476677475,112774562578,20647939920,496167510]
    | 9 => ![1388452939062,109567501105,22470998210,568063022]
    | 10 => ![1541724209545,112758702804,20637866370,496450303]
    | 12 => ![1327767164111,108699092477,22013998711,598874193]
    | 13 => ![1562591859218,113198645130,20917204745,488628106]
    | 15 => ![2544300891112,110543194387,19630759953,535842855]
    | 16 => ![3193071224182,142840768437,48813850525,361476156]
    | 17 => ![2159591606945,111408674234,19780677757,520451257]
    | 18 => ![2132799167713,112552715998,20507078945,500111675]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120948134747,19353320690,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 107170390, 107170390, 100891251, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 89795764, 95892544, 141853527, 169960505],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 3683780, 3683780, 3925064, 6849748, 6849748, 6849748, 3683780, 6849748, 6849748, 6849748, 3683780, 6849748, 10405782, 4434699, 4136468, 2734895, 2239589]⟩,
⟨67524,120948152712,19353320690,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 100891251, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 89369676, 95892544, 141750234, 169960505],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 3783512, 3783512, 3925064, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4456230, 4136468, 2737165, 2239589]⟩,
⟨67524,120948152712,19353320690,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 100891251, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 89369676, 95892544, 141750234, 169960505],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 3783512, 3783512, 3925064, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4456230, 4136468, 2737165, 2239589]⟩,
⟨52162,110524457097,19626548854,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 122506237, 122506237, 102299022, 65068853, 65068853, 65068853, 122506237, 65068853, 65068853, 65068853, 122506237, 60877301, 50523811, 95432930, 96195996, 143220101, 170263958],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3199991, 3199991, 3865527, 6189908, 6189908, 6189908, 3199991, 6189908, 6189908, 6189908, 3199991, 6631561, 8029555, 4155906, 4123634, 2704872, 2234533]⟩,
⟨53724,112755462815,20643559408,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 128782625, 128782625, 107540130, 68402542, 68402542, 68402542, 128782625, 68402542, 68402542, 68402542, 128782625, 63996243, 53677314, 97002323, 97325746, 143600556, 171226374],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3024180, 3024180, 3670919, 5881335, 5881335, 5881335, 3024180, 5881335, 5881335, 5881335, 3024180, 6300074, 7548287, 4089534, 4075855, 2696514, 2222023]⟩,
⟨51492,109548922311,22466328702,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 140031589, 140031589, 116933594, 74377401, 74377401, 74377401, 140031589, 74377401, 74377401, 74377401, 140031589, 69586219, 49878209, 95111635, 99350560, 143142212, 170912805],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 2774923, 2774923, 3356088, 5389228, 5389228, 5389228, 2774923, 5389228, 5389228, 5389228, 2774923, 5773847, 8135308, 4169494, 3990223, 2706583, 2225812]⟩,
⟨54930,112739605617,20633490208,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 128720465, 128720465, 107488223, 68369526, 68369526, 68369526, 128720465, 68369526, 68369526, 68369526, 128720465, 63965354, 53658752, 96993085, 97314558, 143598317, 171224842],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3025921, 3025921, 3672725, 5884333, 5884333, 5884333, 3025921, 5884333, 5884333, 5884333, 3025921, 6303246, 7550938, 4089924, 4076329, 2696563, 2222042]⟩,
⟨51440,108680654751,22009396090,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 137211727, 129133695, 114578865, 72879638, 72879638, 72879638, 137211727, 72879638, 72879638, 72879638, 137211727, 68184938, 48381351, 94366698, 98842985, 142961622, 170789258],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 2836874, 3014346, 3426074, 5508510, 5508510, 5508510, 2836874, 5508510, 5508510, 5508510, 2836874, 5901095, 8394555, 4203728, 4011689, 2710551, 2227305]⟩,
⟨59598,113179476477,20912744628,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 130444091, 130444091, 108927540, 69285025, 69285025, 69285025, 130444091, 69285025, 69285025, 69285025, 130444091, 64821880, 54173467, 97249242, 97624810, 143660415, 171267325],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 2985557, 2985557, 3622657, 5801198, 5801198, 5801198, 2985557, 5801198, 5801198, 5801198, 2985557, 6215274, 7477435, 4079091, 4063207, 2695198, 2221528]⟩,
⟨49350,110524457097,19626560787,0,0,0,0,[118662400, 118662400, 118662400, 118662400, 118662400, 118662400, 118662400, 118662400, 122506237, 122506237, 102299022, 65068853, 65068853, 65068853, 122506237, 65068853, 65068853, 65068853, 122506237, 60877301, 78387996, 96195996, 96195996, 146581787, 170263958],[3307662, 3307662, 3307662, 3307662, 3307662, 3307662, 3307662, 3307662, 3199991, 3199991, 3865527, 6189908, 6189908, 6189908, 3199991, 6189908, 6189908, 6189908, 3199991, 6631561, 5107667, 4123634, 4123634, 2631017, 2234533]⟩,
⟨29424,142816784593,48804996549,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 202924353, 250671240, 170456466, 160713012, 160713012, 160713012, 202924353, 160713012, 160713012, 160713012, 202924353, 150360334, 94390366, 117263856, 128608739, 148512399, 174586735],[1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 2231326, 2231326, 1839006, 1445636, 2231326, 2393656, 2393656, 2393656, 1839006, 2393656, 2393656, 2393656, 1839006, 2566135, 4202532, 3346837, 3029051, 2596922, 2181419]⟩,
⟨50208,111389796352,19776446914,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 123431285, 123431285, 103071485, 65560191, 65560191, 65560191, 123431285, 65560191, 65560191, 65560191, 123431285, 61336988, 68898880, 96362505, 96362505, 145436968, 170430467],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3174079, 3174079, 3832858, 6139443, 6139443, 6139443, 3174079, 6139443, 6139443, 6139443, 3174079, 6578540, 5836263, 4116592, 4116592, 2656168, 2231759]⟩,
⟨47855,112533652273,20502739646,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 127913459, 127913459, 106814332, 67940886, 67940886, 67940886, 127913459, 67940886, 67940886, 67940886, 127913459, 63564326, 68238026, 97169296, 97169296, 145357239, 171237258],[3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3048527, 3048527, 3696166, 5923257, 5923257, 5923257, 3048527, 5923257, 5923257, 5923257, 3048527, 6344435, 5896274, 4082472, 4082472, 2657920, 2221892]⟩,
⟨60285,114497962177,21565875465,0,0,0,0,[133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 134474975, 134474975, 112293536, 71426020, 71426020, 71426020, 134474975, 71426020, 71426020, 71426020, 134474975, 66824957, 55377182, 97848291, 98350369, 143805637, 171366677],[2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 2897000, 2897000, 3505570, 5624276, 5624276, 5624276, 2897000, 5624276, 5624276, 5624276, 2897000, 6024592, 7306023, 4053756, 4032522, 2692008, 2220328]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_0_0 lg mn ≤ 107256027934056222 := by decide +kernel
theorem cert : Cert pk2_29_12_0_0 ![5000000000000,1490000000000,0,0] 107256027934056222 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_0_0 107256027934056222 ≤ 109649398298796268 := by decide +kernel
end pk2_29_12_0_0_v

namespace pk2_29_12_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![522678093554,109760627682,1953872390,169236993],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1209938991],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8109375725,0,218186162],
![0,0,0,0],
![389446978920,440690015634,64885906246,1617184464],
![5726046764724,0,0,0],
![40353840726048,0,0,0],
![0,993175140387,68731714327,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1152244798853,102885652898,22331298448,518291094]
  | some i => match i.val with
    | 1 => ![449053936078,129379321009,17454395736,402136946]
    | 3 => ![414342916038,119493135453,19691397540,437540955]
    | 4 => ![414342916038,129379321009,17454395736,437540955]
    | 5 => ![1000807980497,98524139206,17659150965,600965898]
    | 7 => ![1081310304053,100401237005,18635356244,552724632]
    | 9 => ![983171056192,97612123751,18647298530,611534937]
    | 10 => ![1081437160409,100404837063,18637543484,552648515]
    | 12 => ![948993046508,96853981030,18049974646,635689198]
    | 13 => ![1112967323689,101503427382,20138725388,537243903]
    | 15 => ![2228712911398,98524139206,17659150965,592306977]
    | 16 => ![2761598336464,137871767792,43603011704,297920115]
    | 17 => ![1886357398725,99080827571,17834654360,583442840]
    | 18 => ![1761797929992,105070869658,21029232230,488325531]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129357523899,17450481697,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 119756353, 119756353, 100002728, 54538404, 54538404, 54538404, 119756353, 54538404, 54538404, 54538404, 119756353, 54538404, 39196622, 89795764, 93622802, 141853527, 169960505],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 3277019, 3277019, 3962641, 7425321, 7425321, 7425321, 3277019, 7425321, 7425321, 7425321, 3277019, 7425321, 10405782, 4434699, 4241318, 2734895, 2239589]⟩,
⟨67524,119472944297,19687120113,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 123882262, 123882262, 111529071, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 89369676, 96107370, 141750234, 169960505],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 3161446, 3161446, 3532162, 7650665, 7650665, 7650665, 3161446, 7650665, 7650665, 7650665, 3161446, 7650665, 10645157, 4456230, 4127383, 2737165, 2239589]⟩,
⟨67524,129357523899,17450481697,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 119756353, 119756353, 100002728, 52960399, 52960399, 52960399, 119756353, 52960399, 52960399, 52960399, 119756353, 52960399, 38340451, 89369676, 93622802, 141750234, 169960505],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 3277019, 3277019, 3962641, 7650665, 7650665, 7650665, 3277019, 7650665, 7650665, 7650665, 3277019, 7650665, 10645157, 4456230, 4241318, 2737165, 2239589]⟩,
⟨52162,98507354342,17655260143,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 121019771, 121019771, 101057747, 64279312, 64279312, 64279312, 121019771, 64279312, 64279312, 64279312, 121019771, 60138620, 47183812, 93770723, 93850217, 142817145, 170187920],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3241629, 3241629, 3918023, 6271000, 6271000, 6271000, 3241629, 6271000, 6271000, 6271000, 3241629, 6716761, 8613323, 4233843, 4229826, 2713725, 2235800]⟩,
⟨53724,100384147218,18631302664,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 127043329, 127043329, 106087729, 67478710, 67478710, 67478710, 127043329, 67478710, 67478710, 67478710, 127043329, 63131922, 49169457, 94758912, 94934458, 143056704, 170854306],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3072900, 3072900, 3721441, 5965226, 5965226, 5965226, 3072900, 5965226, 5965226, 5965226, 3072900, 6388847, 8258060, 4184411, 4176987, 2708462, 2226519]⟩,
⟨51492,97595487039,18643250160,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 127117016, 127117016, 106149261, 67517849, 67517849, 67517849, 127117016, 67517849, 67517849, 67517849, 127117016, 63168539, 46748785, 93554224, 94947722, 142764661, 170654509],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3070836, 3070836, 3719301, 5961672, 5961672, 5961672, 3070836, 5961672, 5961672, 5961672, 3070836, 6385086, 8695756, 4244783, 4176426, 2714878, 2228933]⟩,
⟨54930,100387746691,18633492263,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 127056825, 127056825, 106098998, 67485879, 67485879, 67485879, 127056825, 67485879, 67485879, 67485879, 127056825, 63138629, 49172587, 94760470, 94936887, 143057081, 170854564],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3072522, 3072522, 3721049, 5964575, 5964575, 5964575, 3072522, 5964575, 5964575, 5964575, 3072522, 6388158, 8257517, 4184345, 4176884, 2708454, 2226516]⟩,
⟨51440,96837467473,18046015957,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 123431302, 123431302, 103071499, 65560191, 65560191, 65560191, 123431302, 65560191, 65560191, 65560191, 123431302, 61336988, 45905761, 93134679, 94284293, 142662954, 170584928],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3174078, 3174078, 3832858, 6139443, 6139443, 6139443, 3174078, 6139443, 6139443, 6139443, 3174078, 6578540, 8855499, 4265983, 4207892, 2717112, 2229774]⟩,
⟨59598,101486158550,20134391730,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 136319690, 136319690, 113833968, 72405826, 72405826, 72405826, 136319690, 72405826, 72405826, 72405826, 136319690, 67741647, 49950299, 95147511, 96604203, 143150909, 170918755],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 2856472, 2856472, 3451985, 5546244, 5546244, 5546244, 2856472, 5546244, 5546244, 5546244, 2856472, 5941349, 8122822, 4167977, 4106371, 2706392, 2225740]⟩,
⟨49350,98507354342,17655272076,0,0,0,0,[107963142, 107963142, 107963142, 107963142, 107963142, 107963142, 107963142, 107963142, 121019771, 121019771, 101057747, 64279312, 64279312, 64279312, 121019771, 64279312, 64279312, 64279312, 121019771, 60138620, 77470935, 93850217, 93850217, 146471147, 170187920],[3656204, 3656204, 3656204, 3656204, 3656204, 3656204, 3656204, 3656204, 3241629, 3241629, 3918023, 6271000, 6271000, 6271000, 3241629, 6271000, 6271000, 6271000, 3241629, 6716761, 5171132, 4229826, 4229826, 2633447, 2235800]⟩,
⟨29424,137848591134,43595004199,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 149307275, 149307275, 149307275, 202924353, 149307275, 149307275, 149307275, 170456466, 139689321, 90614919, 115384941, 122665249, 148056909, 174275118],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 2583679, 2583679, 2583679, 1839006, 2583679, 2583679, 2583679, 2231326, 2782442, 4393307, 3399468, 3195536, 2604511, 2185184]⟩,
⟨50208,99063952276,17830739637,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 122102693, 122102693, 101962043, 64854504, 64854504, 64854504, 122102693, 64854504, 64854504, 64854504, 122102693, 60676759, 69026496, 94045143, 94045143, 145452365, 170382846],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3211294, 3211294, 3879779, 6211923, 6211923, 6211923, 3211294, 6211923, 6211923, 6211923, 3211294, 6654692, 5824675, 4219977, 4219977, 2655830, 2232553]⟩,
⟨47855,105053021315,21024808110,0,0,0,0,[129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 141814455, 141814455, 118422380, 75324357, 75324357, 75324357, 141814455, 75324357, 75324357, 75324357, 141814455, 70472175, 65954150, 97593261, 97593261, 145081700, 172239676],[3014346, 3014346, 3014346, 3014346, 3014346, 3014346, 3014346, 3014346, 2735754, 2735754, 3314385, 5319685, 5319685, 5319685, 2735754, 5319685, 5319685, 5319685, 2735754, 5700241, 6103669, 4064542, 4064542, 2663973, 2209779]⟩,
⟨60285,102868159532,22326582216,0,0,0,0,[122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 149848702, 149848702, 125131390, 76144069, 76144069, 76144069, 149848702, 76144069, 76144069, 76144069, 149848702, 74464653, 50919105, 95629654, 99039425, 143267791, 170998718],[3199313, 3199313, 3199313, 3199313, 3199313, 3199313, 3199313, 3199313, 2574659, 2574659, 3126456, 5262957, 5262957, 5262957, 2574659, 5262957, 5262957, 5262957, 2574659, 5382279, 7967244, 4147586, 4003381, 2703824, 2224774]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_12_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_4_0 lg mn ≤ 102465903270475034 := by decide +kernel
theorem cert : Cert pk2_29_12_4_0 ![5000000000000,1490000000000,0,0] 102465903270475034 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_4_0 102465903270475034 ≤ 104859273635215080 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![16865125741,64817708383,0,232559871],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1143015204],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11783097076,0,275013783],
![0,0,0,0],
![523781373094,470730874088,65233450479,1609869687],
![5656526945695,0,0,0],
![40516430919412,0,0,0],
![0,992009412662,68140765461,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1611392954939,114517345045,21570467969,474216516]
  | some i => match i.val with
    | 1 => ![449053924003,119668693344,19651673060,402137071]
    | 3 => ![414342950939,119668709109,19651673060,437540770]
    | 4 => ![414342950939,119668709109,19651673060,437540770]
    | 5 => ![1414627056834,111386055744,19771074111,565183617]
    | 7 => ![1542476695641,112774562578,20647940132,496167510]
    | 9 => ![1388452939062,109567501105,22470998250,579794635]
    | 10 => ![1541724209545,112758702804,20637866020,496450244]
    | 12 => ![1327767164111,108699092477,22013998751,613672427]
    | 13 => ![1562591859218,113198645130,20917204685,488628106]
    | 15 => ![2540098663034,111386055744,19771074111,520857224]
    | 16 => ![3017966879060,156627321154,51031440059,361476156]
    | 17 => ![2159591606945,111408674234,19780677847,520451170]
    | 18 => ![2132799167713,112552715998,20507079035,500111675]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119648473669,19647402086,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 80307075, 80307075, 80307075, 57324302, 57324302, 57324302, 80307075, 57324302, 57324302, 57324302, 80307075, 54821538, 36900977, 87799921, 94279151, 141853527, 169960505],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 4974858, 4974858, 4974858, 7055417, 7055417, 7055417, 4974858, 7055417, 7055417, 7055417, 4974858, 7384889, 11067780, 4535550, 4208152, 2734895, 2239589]⟩,
⟨67524,119648489432,19647402086,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77440015, 77440015, 77440015, 55277755, 55277755, 55277755, 77440015, 55277755, 55277755, 55277755, 77440015, 52864342, 36044806, 87373834, 94279151, 141750234, 169960505],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5173271, 5173271, 5173271, 7319739, 7319739, 7319739, 5173271, 7319739, 7319739, 7319739, 5173271, 7664382, 11334972, 4557080, 4208152, 2737165, 2239589]⟩,
⟨67524,119648489432,19647402086,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77440015, 77440015, 77440015, 55277755, 55277755, 55277755, 77440015, 55277755, 55277755, 55277755, 77440015, 52864342, 36044806, 87373834, 94279151, 141750234, 169960505],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5173271, 5173271, 5173271, 7319739, 7319739, 7319739, 5173271, 7319739, 7319739, 7319739, 5173271, 7664382, 11334972, 4557080, 4208152, 2737165, 2239589]⟩,
⟨52162,111367181536,19766840220,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 118238467, 118238467, 101872102, 64797321, 64797321, 64797321, 118238467, 64797321, 64797321, 64797321, 118238467, 60623258, 48228166, 93437087, 94411766, 143220101, 170093120],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3319537, 3319537, 3883582, 6217796, 6217796, 6217796, 3319537, 6217796, 6217796, 6217796, 3319537, 6660863, 8421086, 4250702, 4201451, 2704872, 2237380]⟩,
⟨53724,112755462815,20643559620,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 95006481, 95385673, 143600556, 171067028],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3710919, 5947751, 5947751, 5947751, 3062753, 5947751, 5947751, 5947751, 3062753, 6370356, 7894329, 4173941, 4157904, 2696514, 2223949]⟩,
⟨51492,109548922311,22466328742,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 116076535, 116076535, 115783694, 73646005, 73646005, 73646005, 116076535, 73646005, 73646005, 73646005, 116076535, 68901935, 47582564, 93115792, 97410487, 143142212, 170912805],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3380095, 3380095, 3388298, 5447476, 5447476, 5447476, 3380095, 5447476, 5447476, 5447476, 3380095, 5835986, 8537764, 4266937, 4072272, 2706583, 2225812]⟩,
⟨54930,112739605617,20633489859,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 94997243, 95374484, 143598317, 171055839],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3712724, 5950750, 5950750, 5950750, 3064494, 5950750, 5950750, 5950750, 3064494, 6373528, 7897255, 4174332, 4158378, 2696563, 2224084]⟩,
⟨51440,108680654751,22009396130,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 111064003, 111064003, 111064003, 72148243, 72148243, 72148243, 111064003, 72148243, 72148243, 72148243, 111064003, 67500654, 46085706, 92370856, 96902912, 142961622, 170789258],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3548340, 3548340, 3548340, 5566758, 5566758, 5566758, 3548340, 5566758, 5566758, 5566758, 3548340, 5963234, 8821402, 4304579, 4093738, 2710551, 2227305]⟩,
⟨59598,113179476477,20912744568,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 95253399, 95684737, 143660415, 171267325],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3662657, 5867615, 5867615, 5867615, 3016213, 5867615, 5867615, 5867615, 3016213, 6285556, 7816119, 4163498, 4145256, 2695198, 2221528]⟩,
⟨49350,111367181536,19766852153,0,0,0,0,[121964776, 121964776, 121964776, 121964776, 121964776, 121964776, 121964776, 121964776, 121994986, 121994986, 101872102, 64797321, 64797321, 64797321, 121994986, 64797321, 64797321, 64797321, 121994986, 60623258, 75988700, 94411766, 94411766, 146569282, 170093120],[3215158, 3215158, 3215158, 3215158, 3215158, 3215158, 3215158, 3215158, 3214311, 3214311, 3883582, 6217796, 6217796, 6217796, 3214311, 6217796, 6217796, 6217796, 3214311, 6660863, 5273709, 4201451, 4201451, 2631291, 2237380]⟩,
⟨29424,156601097765,51022225848,0,0,0,0,[202924353, 230802299, 202924353, 230802299, 202924353, 170456466, 170456466, 202924353, 202924353, 250671240, 202924353, 167249507, 167249507, 167249507, 202924353, 167249507, 167249507, 146945235, 250671240, 156475763, 87775652, 113118557, 129131673, 147991323, 174230249],[1839006, 1609329, 1839006, 1609329, 1839006, 2231326, 2231326, 1839006, 1839006, 1445636, 1839006, 2284755, 2284755, 2284755, 1839006, 2284755, 2284755, 2623032, 1445636, 2464250, 4536776, 3476871, 3014403, 2605604, 2185726]⟩,
⟨50208,111389796352,19776447004,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828795, 64810281, 64828795, 122054244, 64828795, 64828795, 64828795, 122054244, 60652705, 66603235, 94422432, 94422432, 145436968, 170103787],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3881490, 6214564, 6216465, 6214564, 3212652, 6214564, 6214564, 6214564, 3212652, 6657466, 6044726, 4200912, 4200912, 2656168, 2237202]⟩,
⟨47855,112533652273,20502739736,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 105664431, 67209491, 67209491, 67209491, 126536418, 67209491, 67209491, 67209491, 126536418, 62880043, 65942381, 95229223, 95229223, 145357239, 170910578],[3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3736166, 5989674, 5989674, 5989674, 3087100, 5989674, 5989674, 5989674, 3087100, 6414717, 6104737, 4164521, 4164521, 2657920, 2225839]⟩,
⟨60285,114497962177,21565875329,0,0,0,0,[133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 111143635, 70694624, 70694624, 70694624, 133097934, 70694624, 70694624, 70694624, 133097934, 66140673, 53081537, 95852448, 96410296, 143805637, 171366677],[2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 3545570, 5682525, 5682525, 5682525, 2927253, 5682525, 5682525, 5682525, 2927253, 6086731, 7633366, 4138164, 4114571, 2692008, 2220328]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_12_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_8_0 lg mn ≤ 106069001442303139 := by decide +kernel
theorem cert : Cert pk2_29_12_8_0 ![5000000000000,1490000000000,0,0] 106069001442303139 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_8_0 106069001442303139 ≤ 108462371807043185 := by decide +kernel
end pk2_29_12_8_0_v

namespace pk2_29_13_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180578296506,83567297838,0,259193425],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339789586],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12914816449,0,303275517],
![0,0,0,0],
![638476401635,462128308454,66874913821,1313389207],
![5814032016736,0,0,0],
![40358925848370,0,0,0],
![0,993124736688,68813267391,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070633858554,100739290341,18451358446,559122454]
  | some i => match i.val with
    | 1 => ![449053924003,129895012077,17337707596,402136946]
    | 3 => ![414342944800,119970520778,19583376528,437541049]
    | 4 => ![414342944800,129895012077,17337707596,437541049]
    | 5 => ![1000807980497,98424630392,17560637981,600965898]
    | 7 => ![1081310304053,100401237005,18635356582,552724632]
    | 9 => ![983171056192,97612123751,18647298214,611534937]
    | 10 => ![1081437184202,100404837063,18637543553,552648790]
    | 12 => ![948993046508,96853981030,18049974955,635689198]
    | 13 => ![1112967323689,101503427382,20138725380,537917123]
    | 15 => ![1627167801791,98424630392,17560637981,594407420]
    | 16 => ![1895442120865,137217180384,37347323179,300586076]
    | 17 => ![1333810612533,99080827571,17834654323,580566284]
    | 18 => ![1296517812600,100093837008,18448949045,559206241]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129873131196,17333812512,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89333985, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 89733342, 93532224, 141853527, 169960505],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 4364028, 4364028, 4458033, 8023547, 8023547, 8023547, 4364028, 8023547, 8023547, 8023547, 4364028, 8399222, 11067780, 4437853, 4245895, 2734895, 2239589]⟩,
⟨67524,119950252073,19579116649,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89307255, 96026418, 141750234, 169960505],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 4550545, 4550545, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4459384, 4130806, 2737165, 2239589]⟩,
⟨67524,129873131196,17333812512,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89307255, 93532224, 141750234, 169960505],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 4550545, 4550545, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4459384, 4245895, 2737165, 2239589]⟩,
⟨52162,98407861693,17556763162,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 44888167, 93708301, 93779825, 142817145, 170208107],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3642547, 3642547, 4399991, 7025998, 7025998, 7025998, 3642547, 7025998, 7025998, 7025998, 3642547, 7524273, 9064216, 4236997, 4233383, 2713725, 2235464]⟩,
⟨53724,100384147218,18631303002,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 94696491, 94973482, 143056704, 170854306],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 4131068, 6608742, 6608742, 6608742, 3411870, 6608742, 6608742, 6608742, 3411870, 7079028, 8672065, 4187064, 4175337, 2708462, 2226519]⟩,
⟨51492,97595487039,18643249844,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 93491803, 94986745, 142764661, 170654509],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3409307, 3409307, 4128465, 6604228, 6604228, 6604228, 3409307, 6604228, 6604228, 6604228, 3409307, 7074315, 9154055, 4247937, 4174776, 2714878, 2228933]⟩,
⟨54930,100387746691,18633492332,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 94698049, 94975911, 143057081, 170854564],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 4130591, 6607916, 6607916, 6607916, 3411401, 6607916, 6607916, 6607916, 3411401, 7078165, 8671472, 4186985, 4175234, 2708454, 2226516]⟩,
⟨51440,96837467473,18046016266,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 93072258, 94323317, 142662954, 170584928],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3537516, 3537516, 4272586, 6830026, 6830026, 6830026, 3537516, 6830026, 6830026, 6830026, 3537516, 7310047, 9333871, 4269137, 4205920, 2717112, 2229774]⟩,
⟨59598,101486158550,20134391722,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 95085090, 96643226, 143150909, 170918755],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3150766, 3150766, 3803466, 6099300, 6099300, 6099300, 3150766, 6099300, 6099300, 6099300, 3150766, 6530837, 8524104, 4170617, 4104720, 2706392, 2225740]⟩,
⟨49350,98407861693,17556775095,0,0,0,0,[107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 60337763, 93779825, 93779825, 144681068, 170208107],[3669168, 3669168, 3669168, 3669168, 3669168, 3669168, 3669168, 3669168, 3642547, 3642547, 4399991, 7025998, 7025998, 7025998, 3642547, 7025998, 7025998, 7025998, 3642547, 7524273, 6693792, 4233383, 4233383, 2672775, 2235464]⟩,
⟨29424,137194110060,37340331875,0,0,0,0,[201562473, 201562473, 201562473, 201562473, 201562473, 201562473, 201562473, 201562473, 202924353, 220765280, 192435257, 122401417, 122401417, 122401417, 202924353, 122401417, 122401417, 122401417, 202924353, 114516661, 66954936, 104690199, 115756276, 145479399, 172511755],[1855462, 1855462, 1855462, 1855462, 1855462, 1855462, 1855462, 1855462, 1839006, 1692020, 1965749, 3202927, 3202927, 3202927, 1839006, 3202927, 3202927, 3202927, 1839006, 3428238, 6012789, 3770055, 3389066, 2655236, 2206491]⟩,
⟨50208,99063952276,17830739600,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 53101906, 94084167, 94084167, 143808095, 170512448],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 4328647, 6911421, 6911421, 6911421, 3583732, 6911421, 6911421, 6911421, 3583732, 7404289, 7630457, 4218005, 4218005, 2691954, 2230650]⟩,
⟨47855,100076797156,18444944077,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 95059753, 60464211, 60464211, 60464211, 113836988, 60464211, 60464211, 60464211, 113836988, 56569275, 52182053, 94766445, 94766445, 143697119, 171194726],[3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 4171688, 6679207, 6679207, 6679207, 3451880, 6679207, 6679207, 6679207, 3451880, 7152593, 7768162, 4184093, 4184093, 2694392, 2222406]⟩,
⟨54277,100722145639,18447304037,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 95072168, 60472108, 60472108, 60472108, 113851856, 60472108, 60472108, 60472108, 113851856, 56576663, 46610470, 94565435, 94769121, 143024933, 170832570],[3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 4171163, 6678296, 6678296, 6678296, 3451363, 6678296, 6678296, 6678296, 3451363, 7151642, 8721965, 4193686, 4183979, 2709160, 2226782]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_13_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_12_0 lg mn ≤ 98627433577929274 := by decide +kernel
theorem cert : Cert pk2_29_13_12_0 ![5000000000000,1490000000000,0,0] 98627433577929274 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_12_0 98627433577929274 ≤ 100953542935562970 := by decide +kernel
end pk2_29_13_12_0_v

namespace pk2_29_13_13_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180578296506,83567297838,0,259193425],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339789586],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12914816449,0,303275517],
![0,0,0,0],
![638476401635,462128308454,66874913821,1313389207],
![5814032016736,0,0,0],
![40358925848370,0,0,0],
![0,993124736688,68813267391,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![992962861481,99646532522,17337707596,605667304]
  | some i => match i.val with
    | 1 => ![449053924003,129895012077,17337707596,402136946]
    | 3 => ![414342944800,119970520778,19583376528,437541049]
    | 4 => ![414342944800,129895012077,17337707596,437541049]
    | 5 => ![1000807980497,98424630392,17560637981,600965898]
    | 7 => ![1081310304053,100401237005,18635356582,552724632]
    | 9 => ![983171056192,97612123751,18647298214,611534937]
    | 10 => ![1081437184202,100404837063,18637543553,552648790]
    | 12 => ![948993046508,96853981030,18049974955,635689198]
    | 13 => ![1112967323689,106035149525,19180935157,537917123]
    | 15 => ![1391571318626,98424630392,17560637981,594407420]
    | 16 => ![1676441885142,126023417510,33407537769,346173535]
    | 17 => ![1118460734475,99080827571,17834654323,580566284]
    | 18 => ![1075999514094,100093837008,18448949045,559206241]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129873131196,17333812512,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89333985, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 89733342, 93532224, 141853527, 169960505],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 4364028, 4364028, 4458033, 8023547, 8023547, 8023547, 4364028, 8023547, 8023547, 8023547, 4364028, 8399222, 11067780, 4437853, 4245895, 2734895, 2239589]⟩,
⟨67524,119950252073,19579116649,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89307255, 96026418, 141750234, 169960505],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 4550545, 4550545, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4459384, 4130806, 2737165, 2239589]⟩,
⟨67524,129873131196,17333812512,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89307255, 93532224, 141750234, 169960505],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 4550545, 4550545, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4459384, 4245895, 2737165, 2239589]⟩,
⟨52162,98407861693,17556763162,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 44888167, 93708301, 93779825, 142817145, 170208107],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3642547, 3642547, 4399991, 7025998, 7025998, 7025998, 3642547, 7025998, 7025998, 7025998, 3642547, 7524273, 9064216, 4236997, 4233383, 2713725, 2235464]⟩,
⟨53724,100384147218,18631303002,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 94696491, 94973482, 143056704, 170854306],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 4131068, 6608742, 6608742, 6608742, 3411870, 6608742, 6608742, 6608742, 3411870, 7079028, 8672065, 4187064, 4175337, 2708462, 2226519]⟩,
⟨51492,97595487039,18643249844,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 93491803, 94986745, 142764661, 170654509],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3409307, 3409307, 4128465, 6604228, 6604228, 6604228, 3409307, 6604228, 6604228, 6604228, 3409307, 7074315, 9154055, 4247937, 4174776, 2714878, 2228933]⟩,
⟨54930,100387746691,18633492332,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 94698049, 94975911, 143057081, 170854564],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 4130591, 6607916, 6607916, 6607916, 3411401, 6607916, 6607916, 6607916, 3411401, 7078165, 8671472, 4186985, 4175234, 2708454, 2226516]⟩,
⟨51440,96837467473,18046016266,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 93072258, 94323317, 142662954, 170584928],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3537516, 3537516, 4272586, 6830026, 6830026, 6830026, 3537516, 6830026, 6830026, 6830026, 3537516, 7310047, 9333871, 4269137, 4205920, 2717112, 2229774]⟩,
⟨59598,106017144541,19176757086,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 98831373, 62863209, 62863209, 62863209, 118353620, 62863209, 62863209, 62863209, 118353620, 58813736, 47654654, 95085090, 95579439, 143150909, 170918755],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 4012180, 6416446, 6416446, 6416446, 3316311, 6416446, 6416446, 6416446, 3316311, 6869575, 8524104, 4170617, 4149710, 2706392, 2225740]⟩,
⟨49350,98407861693,17556775095,0,0,0,0,[107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 54526615, 93779825, 93779825, 143979979, 170208107],[3669168, 3669168, 3669168, 3669168, 3669168, 3669168, 3669168, 3669168, 3642547, 3642547, 4399991, 7025998, 7025998, 7025998, 3642547, 7025998, 7025998, 7025998, 3642547, 7524273, 7427005, 4233383, 4233383, 2688178, 2235464]⟩,
⟨29424,126002165547,33401186459,0,0,0,0,[178273837, 178273837, 178273837, 178273837, 178273837, 178273837, 178273837, 178273837, 197476644, 197476644, 172135173, 109489232, 109489232, 109489232, 197476644, 109489232, 109489232, 109489232, 197476644, 102436242, 61553140, 102001905, 111380480, 144827697, 172065904],[2136866, 2136866, 2136866, 2136866, 2136866, 2136866, 2136866, 2136866, 1904832, 1904832, 2211042, 3603119, 3603119, 3603119, 1904832, 3603119, 3603119, 3603119, 1904832, 3859724, 6553609, 3878093, 3537331, 2669554, 2211879]⟩,
⟨50208,99063952276,17830739600,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 47790154, 94084167, 94084167, 143167256, 170512448],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 4328647, 6911421, 6911421, 6911421, 3583732, 6911421, 6911421, 6911421, 3583732, 7404289, 8498428, 4218005, 4218005, 2706033, 2230650]⟩,
⟨47855,100076797156,18444944077,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 95059753, 60464211, 60464211, 60464211, 113836988, 60464211, 60464211, 60464211, 113836988, 56569275, 46742818, 94631300, 94766445, 143040900, 170843494],[3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 4171688, 6679207, 6679207, 6679207, 3451880, 6679207, 6679207, 6679207, 3451880, 7152593, 8696887, 4190358, 4184093, 2708809, 2226650]⟩,
⟨47901,99629565332,17333867575,0,0,0,0,[105592277, 105592277, 105592277, 105592277, 105592277, 105592277, 105592277, 105592277, 106980205, 106980205, 89333985, 56822247, 56822247, 56822247, 106980205, 56822247, 56822247, 56822247, 106980205, 53161916, 44694662, 93532224, 93532224, 142793799, 169960505],[3738676, 3738676, 3738676, 3738676, 3738676, 3738676, 3738676, 3738676, 3690396, 3690396, 4458033, 7120034, 7120034, 7120034, 3690396, 7120034, 7120034, 7120034, 3690396, 7621888, 9104178, 4245895, 4245895, 2714238, 2239589]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_13_13_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_13_0 lg mn ≤ 97507183562501561 := by decide +kernel
theorem cert : Cert pk2_29_13_13_0 ![5000000000000,1490000000000,0,0] 97507183562501561 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_13_0 97507183562501561 ≤ 99787258089705612 := by decide +kernel
end pk2_29_13_13_0_v

namespace pk2_29_13_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![522678093554,108624766393,2337143649,155910047],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1223265936],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8159472710,0,193123545],
![0,0,0,0],
![389446978920,441775779938,64584808484,1640972287],
![5726046764724,0,0,0],
![40353840726048,0,0,0],
![0,993175140387,68773018702,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![984024114127,99646532522,17330918014,611023785]
  | some i => match i.val with
    | 1 => ![449053936078,129925018075,17330918014,402137096]
    | 3 => ![414342916038,119998297919,19577091234,437540955]
    | 4 => ![414342916038,129925018075,17330918014,437540955]
    | 5 => ![1000807980497,98413408708,17555913333,600965898]
    | 7 => ![1081310304053,100401237005,18635356604,552724639]
    | 9 => ![983171056192,97612123751,17955770627,611534937]
    | 10 => ![1081437160409,100404837063,18637543575,552648663]
    | 12 => ![948993046508,96853981030,18049974977,635689198]
    | 13 => ![1112967323689,106035149525,19180935179,537916996]
    | 15 => ![1391712810714,98413408708,17555913333,594645888]
    | 16 => ![1848192901101,130940241930,30549708290,326149489]
    | 17 => ![1118460734475,99080827571,17834654259,580566981]
    | 18 => ![1053165733570,99492131014,18084070655,571893653]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129903132320,17327024033,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 121359377, 121359377, 101341335, 54538404, 54538404, 53773252, 121359377, 54538404, 54538404, 54538404, 121359377, 54538404, 39196622, 89795764, 93576927, 141853527, 169960505],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 3232116, 3232116, 3906029, 7425321, 7425321, 7534587, 3232116, 7425321, 7425321, 7425321, 3232116, 7425321, 10405782, 4434699, 4243636, 2734895, 2239589]⟩,
⟨67524,119978024702,19572832376,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 123882262, 123882262, 112914938, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 89369676, 96071681, 141750234, 169960505],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 3161446, 3161446, 3483954, 7650665, 7650665, 7650665, 3161446, 7650665, 7650665, 7650665, 3161446, 7650665, 10645157, 4456230, 4128892, 2737165, 2239589]⟩,
⟨67524,129903132320,17327024033,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 121359377, 121359377, 101341335, 52960399, 52960399, 52960399, 121359377, 52960399, 52960399, 52960399, 121359377, 52960399, 38340451, 89369676, 93576927, 141750234, 169960505],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 3232116, 3232116, 3906029, 7650665, 7650665, 7650665, 3232116, 7650665, 7650665, 7650665, 3232116, 7650665, 10645157, 4456230, 4243636, 2737165, 2239589]⟩,
⟨52162,98396641832,17552039281,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 122747685, 122747685, 102500644, 65197089, 65197089, 65197089, 122747685, 65197089, 65197089, 65197089, 122747685, 60997277, 47183812, 93770723, 93826822, 142817145, 170210400],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3193227, 3193227, 3857000, 6176737, 6176737, 6176737, 3193227, 6176737, 6176737, 6176737, 3193227, 6617723, 8613323, 4233843, 4231009, 2713725, 2235426]⟩,
⟨53724,100384147218,18631303024,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 129408259, 129408259, 108062567, 68734837, 68734837, 68734837, 129408259, 68734837, 68734837, 68734837, 129408259, 64307133, 49169457, 94758912, 95025726, 143056704, 170854306],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3008314, 3008314, 3652746, 5851160, 5851160, 5851160, 3008314, 5851160, 5851160, 5851160, 3008314, 6268143, 8258060, 4184411, 4173127, 2708462, 2226519]⟩,
⟨51492,97595487039,17951834592,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 125214957, 125214957, 104560943, 66507575, 66507575, 66507575, 125214957, 66507575, 66507575, 66507575, 125214957, 62223344, 46748785, 93554224, 94270931, 142764661, 170654509],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3124116, 3124116, 3774551, 6053413, 6053413, 6053413, 3124116, 6053413, 6053413, 6053413, 3124116, 6482165, 8695756, 4244783, 4208568, 2714878, 2228933]⟩,
⟨54930,100387746691,18633492354,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 129421755, 129421755, 108073837, 68742005, 68742005, 68742005, 129421755, 68742005, 68742005, 68742005, 129421755, 64313839, 49172587, 94760470, 95028155, 143057081, 170854564],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3008018, 3008018, 3652354, 5850509, 5850509, 5850509, 3008018, 5850509, 5850509, 5850509, 3008018, 6267454, 8257517, 4184345, 4173024, 2708454, 2226516]⟩,
⟨51440,96837467473,18046016288,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 125796232, 125796232, 105046338, 66816317, 66816317, 66816317, 125796232, 66816317, 66816317, 66816317, 125796232, 62512199, 45905761, 93134679, 94375561, 142662954, 170584928],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3107833, 3107833, 3757666, 6025377, 6025377, 6025377, 3107833, 6025377, 6025377, 6025377, 3107833, 6452498, 8855499, 4265983, 4203281, 2717112, 2229774]⟩,
⟨59598,106017144541,19176757108,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 132774687, 132774687, 110873708, 70522907, 70522907, 70522907, 132774687, 70522907, 70522907, 70522907, 132774687, 65980020, 49950299, 95147511, 95631683, 143150909, 170918755],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 2934355, 2934355, 3554959, 5696200, 5696200, 5696200, 2934355, 5696200, 5696200, 5696200, 2934355, 6101319, 8122822, 4167977, 4147500, 2706392, 2225740]⟩,
⟨49350,98396641832,17552051214,0,0,0,0,[107548119, 107548119, 107548119, 107548119, 107548119, 107548119, 107548119, 107548119, 122747685, 122747685, 102500644, 65197089, 65197089, 65197089, 122747685, 65197089, 65197089, 65197089, 122747685, 60997277, 56825750, 93826822, 93826822, 143980400, 170210400],[3670641, 3670641, 3670641, 3670641, 3670641, 3670641, 3670641, 3670641, 3193227, 3193227, 3857000, 6176737, 6176737, 6176737, 3193227, 6176737, 6176737, 6176737, 3193227, 6617723, 7119583, 4231009, 4231009, 2688168, 2235426]⟩,
⟨29424,130918191258,30543821218,0,0,0,0,[188503286, 188503286, 188503286, 188503286, 188503286, 188503286, 188503286, 188503286, 202924353, 202924353, 169452295, 107782729, 107782729, 107782729, 202924353, 107782729, 107782729, 107782729, 202924353, 100839670, 68085143, 104172621, 108258622, 145338795, 172415563],[2013260, 2013260, 2013260, 2013260, 2013260, 2013260, 2013260, 2013260, 1839006, 1839006, 2248056, 3662480, 3662480, 3662480, 1839006, 3662480, 3662480, 3662480, 1839006, 3927246, 5910157, 3788059, 3645926, 2658325, 2207654]⟩,
⟨50208,99063952276,17830739536,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 124467623, 124467623, 103936881, 66110630, 66110630, 66110630, 124467623, 66110630, 66110630, 66110630, 124467623, 61851970, 50085799, 94136411, 94136411, 143167256, 170519989],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3145049, 3145049, 3796259, 6089459, 6089459, 6089459, 3145049, 6089459, 6089459, 6089459, 3145049, 6520309, 8099354, 4215365, 4215365, 2706033, 2230559]⟩,
⟨47855,99475188905,18080124960,0,0,0,0,[111585549, 111585549, 111585549, 111585549, 111585549, 111585549, 111585549, 111585549, 126006616, 126006616, 105222019, 66928062, 66928062, 66928062, 126006616, 66928062, 66928062, 66928062, 126006616, 62616745, 48475252, 94413430, 94413430, 142972951, 170797008],[3530198, 3530198, 3530198, 3530198, 3530198, 3530198, 3530198, 3530198, 3101940, 3101940, 3751555, 6015230, 6015230, 6015230, 3101940, 6015230, 6015230, 6015230, 3101940, 6441760, 8378292, 4201367, 4201367, 2710302, 2227211]⟩,
⟨47901,99629565332,17327079096,0,0,0,0,[104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 121359377, 121359377, 101341335, 64139578, 64459693, 64459693, 121359377, 64459693, 64459693, 64139578, 121359377, 60307381, 46769827, 93564696, 93576927, 142767199, 169960505],[3771741, 3771741, 3771741, 3771741, 3771741, 3771741, 3771741, 3771741, 3232116, 3232116, 3906029, 6285352, 6252474, 6252474, 3232116, 6252474, 6252474, 6285352, 3232116, 6697296, 8691769, 4244254, 4243636, 2714822, 2239589]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_13_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_5_0 lg mn ≤ 98628024229765111 := by decide +kernel
theorem cert : Cert pk2_29_13_5_0 ![5000000000000,1490000000000,0,0] 98628024229765111 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_5_0 98628024229765111 ≤ 100908098756969162 := by decide +kernel
end pk2_29_13_5_0_v

namespace pk2_29_13_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![16865125741,64817708383,0,232559871],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1143015204],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11783097076,0,275013783],
![0,0,0,0],
![523781373094,470730874088,65233450479,1609869687],
![5656526945695,0,0,0],
![40516430919412,0,0,0],
![0,992009412662,68140765461,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1506323336368,112012361399,20163982097,513993730]
  | some i => match i.val with
    | 1 => ![449053924003,119668693344,19651673060,402137071]
    | 3 => ![414342950939,119668709109,19651673060,437540770]
    | 4 => ![414342950939,119668709109,19651673060,437540770]
    | 5 => ![1414627056834,111386055744,19771074111,565183617]
    | 7 => ![1542476695641,112774562578,20647940132,496167510]
    | 9 => ![1388452939062,109567501105,22470998250,579794635]
    | 10 => ![1541724209545,112758702804,20637866020,496450244]
    | 12 => ![1327767164111,108699092477,22013998751,613672427]
    | 13 => ![1562591859218,113198645130,20917204685,488628106]
    | 15 => ![2077007416126,111386055744,19771074111,520857224]
    | 16 => ![2471207688682,142840768437,44760084318,361476156]
    | 17 => ![1736297323811,111408674234,19780677847,520451170]
    | 18 => ![1699345903433,112552715998,20507079035,500111675]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119648473669,19647402086,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 80307075, 80307075, 80307075, 57324302, 57324302, 57324302, 80307075, 57324302, 57324302, 57324302, 80307075, 54821538, 36900977, 87799921, 94279151, 141853527, 169960505],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 4974858, 4974858, 4974858, 7055417, 7055417, 7055417, 4974858, 7055417, 7055417, 7055417, 4974858, 7384889, 11067780, 4535550, 4208152, 2734895, 2239589]⟩,
⟨67524,119648489432,19647402086,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77440015, 77440015, 77440015, 55277755, 55277755, 55277755, 77440015, 55277755, 55277755, 55277755, 77440015, 52864342, 36044806, 87373834, 94279151, 141750234, 169960505],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5173271, 5173271, 5173271, 7319739, 7319739, 7319739, 5173271, 7319739, 7319739, 7319739, 5173271, 7664382, 11334972, 4557080, 4208152, 2737165, 2239589]⟩,
⟨67524,119648489432,19647402086,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77440015, 77440015, 77440015, 55277755, 55277755, 55277755, 77440015, 55277755, 55277755, 55277755, 77440015, 52864342, 36044806, 87373834, 94279151, 141750234, 169960505],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5173271, 5173271, 5173271, 7319739, 7319739, 7319739, 5173271, 7319739, 7319739, 7319739, 5173271, 7664382, 11334972, 4557080, 4208152, 2737165, 2239589]⟩,
⟨52162,111367181536,19766840220,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 118238467, 118238467, 101872102, 64797321, 64797321, 64797321, 118238467, 64797321, 64797321, 64797321, 118238467, 60623258, 48228166, 93437087, 94411766, 143220101, 170093120],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3319537, 3319537, 3883582, 6217796, 6217796, 6217796, 3319537, 6217796, 6217796, 6217796, 3319537, 6660863, 8421086, 4250702, 4201451, 2704872, 2237380]⟩,
⟨53724,112755462815,20643559620,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 95006481, 95385673, 143600556, 171067028],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3710919, 5947751, 5947751, 5947751, 3062753, 5947751, 5947751, 5947751, 3062753, 6370356, 7894329, 4173941, 4157904, 2696514, 2223949]⟩,
⟨51492,109548922311,22466328742,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 116076535, 116076535, 115783694, 73646005, 73646005, 73646005, 116076535, 73646005, 73646005, 73646005, 116076535, 68901935, 47582564, 93115792, 97410487, 143142212, 170912805],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3380095, 3380095, 3388298, 5447476, 5447476, 5447476, 3380095, 5447476, 5447476, 5447476, 3380095, 5835986, 8537764, 4266937, 4072272, 2706583, 2225812]⟩,
⟨54930,112739605617,20633489859,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 94997243, 95374484, 143598317, 171055839],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3712724, 5950750, 5950750, 5950750, 3064494, 5950750, 5950750, 5950750, 3064494, 6373528, 7897255, 4174332, 4158378, 2696563, 2224084]⟩,
⟨51440,108680654751,22009396130,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 111064003, 111064003, 111064003, 72148243, 72148243, 72148243, 111064003, 72148243, 72148243, 72148243, 111064003, 67500654, 46085706, 92370856, 96902912, 142961622, 170789258],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3548340, 3548340, 3548340, 5566758, 5566758, 5566758, 3548340, 5566758, 5566758, 5566758, 3548340, 5963234, 8821402, 4304579, 4093738, 2710551, 2227305]⟩,
⟨59598,113179476477,20912744568,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 95253399, 95684737, 143660415, 171267325],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3662657, 5867615, 5867615, 5867615, 3016213, 5867615, 5867615, 5867615, 3016213, 6285556, 7816119, 4163498, 4145256, 2695198, 2221528]⟩,
⟨49350,111367181536,19766852153,0,0,0,0,[121964776, 121964776, 121964776, 121964776, 121964776, 121964776, 121964776, 121964776, 121994986, 121994986, 101872102, 64797321, 64797321, 64797321, 121994986, 64797321, 64797321, 64797321, 121994986, 60623258, 64566237, 94411766, 94411766, 145191214, 170093120],[3215158, 3215158, 3215158, 3215158, 3215158, 3215158, 3215158, 3215158, 3214311, 3214311, 3883582, 6217796, 6217796, 6217796, 3214311, 6217796, 6217796, 6217796, 3214311, 6660863, 6241531, 4201451, 4201451, 2661567, 2237380]⟩,
⟨29424,142816784593,44751888853,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 170456466, 202924353, 146695873, 146695873, 146695873, 202924353, 146695873, 146695873, 146695873, 205509985, 137246137, 74289458, 106406926, 122166275, 146364276, 173117130],[1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 1839006, 1839006, 2231326, 1839006, 2628510, 2628510, 2628510, 1839006, 2628510, 2628510, 2628510, 1817703, 2836118, 5396232, 3710338, 3209513, 2635795, 2199176]⟩,
⟨50208,111389796352,19776447004,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64810281, 64828795, 64828795, 122054244, 64828795, 64828795, 64828795, 122054244, 60652705, 56162389, 94422432, 94422432, 144177328, 170103787],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3881490, 6216465, 6214564, 6214564, 3212652, 6214564, 6214564, 6214564, 3212652, 6657466, 7204962, 4200912, 4200912, 2683842, 2237202]⟩,
⟨47855,112533652273,20502739736,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 105664431, 67209491, 67209491, 67209491, 126536418, 67209491, 67209491, 67209491, 126536418, 62880043, 55250955, 95229223, 95229223, 144067368, 170910578],[3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3736166, 5989674, 5989674, 5989674, 3087100, 5989674, 5989674, 5989674, 3087100, 6414717, 7323567, 4164521, 4164521, 2686258, 2225839]⟩,
⟨54277,111993385451,20159649483,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 103896594, 66085030, 66085030, 66085030, 124419378, 66085030, 66085030, 66085030, 124419378, 61828017, 50489919, 94562686, 94848156, 143492971, 170529511],[3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3797963, 6091784, 6091784, 6091784, 3146401, 6091784, 6091784, 6091784, 3146401, 6522769, 8034897, 4193825, 4180637, 2698877, 2230444]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_13_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_8_0 lg mn ≤ 103990169733555227 := by decide +kernel
theorem cert : Cert pk2_29_13_8_0 ![5000000000000,1490000000000,0,0] 103990169733555227 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_8_0 103990169733555227 ≤ 106316279091188923 := by decide +kernel
end pk2_29_13_8_0_v

namespace pk2_29_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531755483922,109660257639,1542819572,165483603],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1017894767],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8985269681,195832112,229876818],
![0,0,0,0],
![0,359657094677,63186769812,1829859445],
![4433643455794,0,0,0],
![39988885977660,0,0,0],
![0,1069388166785,65774718123,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067928248490,124145148732,23094208662,440753754]
  | some i => match i.val with
    | 1 => ![449053907691,125186988910,18403026310,402136997]
    | 3 => ![414342921612,125186988910,18403026310,437540770]
    | 4 => ![414342921612,125186988910,18403026310,437540770]
    | 5 => ![1830156970865,119894972811,20438827226,520870974]
    | 7 => ![2009219386062,123030398015,22438558551,455152378]
    | 9 => ![1833824728541,121416513606,25646758392,500875971]
    | 10 => ![2007340562825,122994732507,22417575695,455613289]
    | 12 => ![1704552848311,120155325702,25734862260,541299406]
    | 13 => ![2011316850843,123070229782,22461983633,454637985]
    | 15 => ![3066617128912,119776760010,20336847049,525181891]
    | 16 => ![3682068744336,147261744585,46890143130,361476156]
    | 17 => ![2594777653011,121455192657,21512076303,475499205]
    | 18 => ![2571899193007,122782999613,22293043117,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125165872820,18398958171,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 91141026, 92550215, 137460021, 165603660],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 3214894, 3214894, 3845498, 6158969, 6158969, 6158969, 3214894, 6158969, 6158969, 6158969, 3214894, 6529796, 9322724, 4366723, 4295516, 2831419, 2312176]⟩,
⟨67524,125165872820,18398958171,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 90631074, 92550215, 137356728, 165603660],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 3281895, 3281895, 3845498, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6529796, 9514741, 4392491, 4295516, 2833689, 2312176]⟩,
⟨67524,125165872820,18398958171,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 90631074, 92550215, 137356728, 165603660],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 3281895, 3281895, 3845498, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6529796, 9514741, 4392491, 4295516, 2833689, 2312176]⟩,
⟨52162,119874716379,20434484861,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 135635049, 135635049, 113262257, 72042183, 72042183, 72042183, 135635049, 72042183, 72042183, 72042183, 136843408, 68001901, 58258197, 94811315, 94811315, 139221249, 166879243],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 2871513, 2871513, 3471873, 5575205, 5575205, 5575205, 2871513, 5575205, 5575205, 5575205, 2844966, 5917716, 6935219, 4182195, 4182195, 2792726, 2290924]⟩,
⟨53724,123009632251,22433887163,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 147974153, 147974153, 123566045, 78596068, 78596068, 78596068, 147974153, 78596068, 78596068, 78596068, 149182512, 74133603, 62674894, 97032354, 97032354, 139754103, 167243787],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2605890, 2605890, 3170304, 5093267, 5093267, 5093267, 2605890, 5093267, 5093267, 5093267, 2585758, 5408644, 6435788, 4088263, 4088263, 2781019, 2284851]⟩,
⟨51492,121396010008,25641573000,0,0,0,0,[126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 163011031, 163011031, 140096572, 89110567, 89110567, 89110567, 163011031, 89110567, 89110567, 89110567, 163011031, 83970788, 58348665, 98513357, 98513357, 139232163, 166886710],[3091817, 3091817, 3091817, 3091817, 3091817, 3091817, 3091817, 3091817, 2355370, 2355370, 2773495, 4469322, 4469322, 4469322, 2355370, 4469322, 4469322, 4469322, 2355370, 4755921, 6923575, 4025629, 4025629, 2792486, 2290800]⟩,
⟨54930,122973972537,22412910430,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 147844681, 147844681, 123457929, 78527299, 78527299, 78527299, 147844681, 78527299, 78527299, 78527299, 149053040, 74069264, 62628550, 97009049, 97009049, 139748512, 167239962],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2608047, 2608047, 3173332, 5098026, 5098026, 5098026, 2608047, 5098026, 5098026, 5098026, 2587915, 5413768, 6440547, 4089249, 4089249, 2781142, 2284914]⟩,
⟨51440,120135026977,25729655207,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 140550535, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84240938, 55160083, 95578054, 95578054, 138847475, 166623532],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 2503782, 2503782, 2763522, 4739847, 4739847, 4739847, 2503782, 4739847, 4739847, 4739847, 2503782, 4739847, 7336543, 4149768, 4149768, 2800937, 2295184]⟩,
⟨59598,123049457547,22457272575,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 148118695, 148118695, 123686745, 78672841, 78672841, 78672841, 148118695, 78672841, 78672841, 78672841, 149327054, 74205431, 62726632, 97058371, 97058371, 139760345, 167248057],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2603482, 2603482, 3166923, 5087954, 5087954, 5087954, 2603482, 5087954, 5087954, 5087954, 2583350, 5402924, 6430474, 4087163, 4087163, 2780882, 2284779]⟩,
⟨49350,119756522781,20332533184,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 135005791, 135005791, 112736794, 71707954, 71707954, 71707954, 135005791, 71707954, 71707954, 71707954, 136214150, 67689203, 88756340, 94698049, 94698049, 142900710, 167751494],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 2885338, 2885338, 3490151, 5601823, 5601823, 5601823, 2885338, 5601823, 5601823, 5601823, 2858791, 5946112, 4487222, 4186985, 4186985, 2711889, 2276392]⟩,
⟨29424,147237042579,46881601649,0,0,0,0,[170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 250671240, 146945235, 158733270, 158733270, 158733270, 250671240, 158733270, 158733270, 158733270, 170456466, 149108594, 103936881, 124189961, 124189961, 144732172, 170649455],[2231326, 1839006, 1839006, 2231326, 1839006, 1839006, 2231326, 1839006, 1839006, 1445636, 2623032, 2426639, 2426639, 2426639, 1445636, 2426639, 2426639, 2426639, 2231326, 2586990, 3796259, 3152827, 3152827, 2671652, 2228994]⟩,
⟨50208,121434682776,21507564204,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 142257405, 142257405, 118792266, 75559631, 75559631, 75559631, 142257405, 75559631, 75559631, 75559631, 143465764, 71292765, 77118094, 96003339, 96003339, 141496609, 168435895],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2726022, 2726022, 3304024, 5303403, 5303403, 5303403, 2726022, 5303403, 5303403, 5303403, 2699475, 5634889, 5195550, 4131782, 4131782, 2742737, 2264990]⟩,
⟨47855,122762274037,22288413698,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 147076268, 147076268, 122816265, 78119158, 78119158, 78119158, 147076268, 78119158, 78119158, 78119158, 148284626, 73687415, 76553780, 96870734, 96870734, 141428527, 168389318],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2620849, 2620849, 3191306, 5126272, 5126272, 5126272, 2620849, 5126272, 5126272, 5126272, 2600717, 5444178, 5234603, 4095099, 4095099, 2744232, 2265766]⟩,
⟨60285,124124201883,23089368500,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 152019763, 152019763, 126944338, 80744883, 80744883, 80744883, 152019763, 80744883, 80744883, 80744883, 153228122, 76143998, 64122992, 97760564, 97760564, 139928809, 167363309],[2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2538488, 2538488, 3075673, 4947867, 4947867, 4947867, 2538488, 4947867, 4947867, 4947867, 2518357, 5262962, 6287056, 4057466, 4057466, 2777181, 2282859]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_16_0_0 lg mn ≤ 112197833462993416 := by decide +kernel
theorem cert : Cert pk2_29_16_0_0 ![5000000000000,1490000000000,0,0] 112197833462993416 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_16_0_0 112197833462993416 ≤ 114591203827733462 := by decide +kernel
end pk2_29_16_0_0_v

namespace pk2_29_16_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531755483922,109660257639,1542819572,165483603],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1008216315],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8985269681,195832112,229876819],
![0,0,0,0],
![0,310938302017,57795650317,2102165863],
![3201887860683,0,0,0],
![39520873415654,0,0,0],
![0,1142859426190,66648959282,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067928248490,124145148732,23094208630,440753754]
  | some i => match i.val with
    | 1 => ![449053907691,125187077839,18403026666,402136997]
    | 3 => ![414342921612,125187077839,18403026666,437540770]
    | 4 => ![414342921612,125187077839,18403026666,437540770]
    | 5 => ![1830156970865,119894972811,20438827419,529709217]
    | 7 => ![2009219386062,123030398015,22438558539,455152378]
    | 9 => ![1818262177791,122206622027,25467884629,505742283]
    | 10 => ![2007340562825,122994732507,22417575663,455613289]
    | 12 => ![1704552848311,120155414630,25734862553,541299406]
    | 13 => ![2011316850843,123070229782,22461983633,454637985]
    | 15 => ![3066617128912,119776744370,20336847017,534860215]
    | 16 => ![4137617374657,157461317668,50467142426,424932527]
    | 17 => ![2594777653011,121455192657,21512076438,475499528]
    | 18 => ![2571899193007,122782999613,22293043468,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125165961734,18398958527,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 86562480, 86562485, 132401847, 160586905],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 3214894, 3214894, 3845498, 6158969, 6158969, 6158969, 3214894, 6158969, 6158969, 6158969, 3214894, 6529796, 9322724, 4601712, 4601712, 2942546, 2395757]⟩,
⟨67524,125165961734,18398958527,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 86562480, 86562485, 132298554, 160586905],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 3281895, 3281895, 3845498, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6529796, 9514741, 4601712, 4601712, 2944815, 2395757]⟩,
⟨67524,125165961734,18398958527,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 86562480, 86562485, 132298554, 160586905],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 3281895, 3281895, 3845498, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6529796, 9514741, 4601712, 4601712, 2944815, 2395757]⟩,
⟨52162,119874716379,20434485054,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 135635049, 135635049, 113262257, 72042183, 72042183, 72042183, 135635049, 72042183, 72042183, 72042183, 136843408, 68001901, 58258197, 88823580, 88823585, 134163075, 161862488],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 2871513, 2871513, 3471873, 5575205, 5575205, 5575205, 2871513, 5575205, 5575205, 5575205, 2844966, 5917716, 6935219, 4483824, 4483824, 2903852, 2374505]⟩,
⟨53724,123009632251,22433887151,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 147974153, 147974153, 123566045, 78596068, 78596068, 78596068, 147974153, 78596068, 78596068, 78596068, 149182512, 74133603, 62674894, 91044619, 91044623, 134695929, 162227032],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2605890, 2605890, 3170304, 5093267, 5093267, 5093267, 2605890, 5093267, 5093267, 5093267, 2585758, 5408644, 6435788, 4371594, 4371594, 2892146, 2368432]⟩,
⟨51492,122185990081,25462728294,0,0,0,0,[125295593, 125295593, 125295593, 125295593, 125295593, 125295593, 125295593, 125295593, 161938617, 146945235, 139174908, 88524328, 88524328, 88524328, 161938617, 88524328, 88524328, 88524328, 161938617, 83422313, 57964802, 94409196, 94409201, 134127678, 161838272],[3121857, 3121857, 3121857, 3121857, 3121857, 3121857, 3121857, 3121857, 2373237, 2623032, 2793744, 4498945, 4498945, 4498945, 2373237, 4498945, 4498945, 4498945, 2373237, 4788556, 6972981, 4201581, 4201581, 2904630, 2374908]⟩,
⟨54930,122973972537,22412910398,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 147844681, 129133695, 123457929, 78527299, 78527299, 78527299, 146945235, 78527299, 78527299, 78527299, 149053040, 74069264, 62628550, 91021314, 91021318, 134690338, 162223207],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2608047, 3014346, 3173332, 5098026, 5098026, 5098026, 2623032, 5098026, 5098026, 5098026, 2587915, 5413768, 6440547, 4372772, 4372772, 2892268, 2368495]⟩,
⟨51440,120135115891,25729655499,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 140550535, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84240938, 55160083, 89597356, 94705725, 133789301, 161606777],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 2503782, 2503782, 2763522, 4739847, 4739847, 4739847, 2503782, 4739847, 4739847, 4739847, 2503782, 4739847, 7336543, 4444725, 4186661, 2912064, 2378765]⟩,
⟨59598,123049457547,22457272575,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 148118695, 148118695, 123686745, 78672841, 78672841, 78672841, 148118695, 78672841, 78672841, 78672841, 149327054, 74205431, 62726632, 91070636, 91070641, 134702171, 162231302],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2603482, 2603482, 3166923, 5087954, 5087954, 5087954, 2603482, 5087954, 5087954, 5087954, 2583350, 5402924, 6430474, 4370280, 4370279, 2892009, 2368360]⟩,
⟨49350,119756507143,20332533152,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 135005791, 135005791, 112736794, 71707954, 71707954, 71707954, 135005791, 71707954, 71707954, 71707954, 136214150, 67689203, 88756340, 88710314, 88710318, 137842536, 162734739],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 2885338, 2885338, 3490151, 5601823, 5601823, 5601823, 2885338, 5601823, 5601823, 5601823, 2858791, 5946112, 4487222, 4489547, 4489547, 2823016, 2359973]⟩,
⟨29424,157434958800,50458019883,0,0,0,0,[170456466, 224409494, 202924353, 224409494, 202924353, 202924353, 202924353, 146945235, 170456466, 202924353, 250671240, 170456466, 170456466, 170456466, 250671240, 170456466, 170456466, 170456466, 202924353, 160076614, 115173298, 122175087, 122175092, 141029621, 166560128],[2231326, 1661997, 1839006, 1661997, 1839006, 1839006, 1839006, 2623032, 2231326, 1839006, 1445636, 2231326, 2231326, 2231326, 1445636, 2231326, 2231326, 2231326, 1839006, 2404258, 3405396, 3209267, 3209266, 2752996, 2296241]⟩,
⟨50208,121434682776,21507564339,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 142257405, 142257405, 118792266, 75559631, 75559631, 75559631, 142257405, 75559631, 75559631, 75559631, 143465764, 71292765, 77118094, 90015604, 90015609, 136438435, 163419140],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2726022, 2726022, 3304024, 5303403, 5303403, 5303403, 2726022, 5303403, 5303403, 5303403, 2699475, 5634889, 5195550, 4423591, 4423590, 2853863, 2348571]⟩,
⟨47855,122762274037,22288414049,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 147076268, 147076268, 122816265, 78119158, 78119158, 78119158, 147076268, 78119158, 78119158, 78119158, 148284626, 73687415, 76553780, 90883000, 90883004, 136370353, 163372563],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2620849, 2620849, 3191306, 5126272, 5126272, 5126272, 2620849, 5126272, 5126272, 5126272, 2600717, 5444178, 5234603, 4379761, 4379761, 2855359, 2349347]⟩,
⟨60285,124124201883,23089368468,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 152019763, 152019763, 126944338, 80744883, 80744883, 80744883, 152019763, 80744883, 80744883, 80744883, 153228122, 76143998, 64122992, 91772829, 91772833, 134870635, 162346554],[2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2538488, 2538488, 3075673, 4947867, 4947867, 4947867, 2538488, 4947867, 4947867, 4947867, 2518357, 5262962, 6287056, 4334797, 4334797, 2888307, 2366440]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_16_16_0 lg mn ≤ 110310996788339518 := by decide +kernel
theorem cert : Cert pk2_29_16_16_0 ![5000000000000,1490000000000,0,0] 110310996788339518 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_16_16_0 110310996788339518 ≤ 112704367153079564 := by decide +kernel
end pk2_29_16_16_0_v

namespace pk2_29_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531755483922,109660257639,1542819572,165483603],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1017894767],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8985269681,195832112,229876818],
![0,0,0,0],
![0,359657094677,63186769812,1829859445],
![4433643455794,0,0,0],
![39988885977660,0,0,0],
![0,1069388166785,65774718123,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941986985913,121753818160,21687722532,471641473]
  | some i => match i.val with
    | 1 => ![449053907691,125186988910,18403026310,402136997]
    | 3 => ![414342921612,125186988910,18403026310,437540770]
    | 4 => ![414342921612,125186988910,18403026310,437540770]
    | 5 => ![1830156970865,119894972811,20438827226,520870974]
    | 7 => ![2009219386062,123030398015,22438558551,455152378]
    | 9 => ![1833824728541,121416513606,25646758392,500875971]
    | 10 => ![2007340562825,122994732507,22417575695,455613289]
    | 12 => ![1704552848311,120155325702,25734862260,541299406]
    | 13 => ![2011316850843,123070229782,22461983633,454637985]
    | 15 => ![2564341827403,119776760010,20336847049,525181891]
    | 16 => ![3553933534542,147261744585,45417380214,361476156]
    | 17 => ![2135666891492,121455192657,21512076303,475499205]
    | 18 => ![2101769481926,122782999613,22293043117,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125165872820,18398958171,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 91141026, 92550215, 137460021, 165603660],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 3214894, 3214894, 3845498, 6158969, 6158969, 6158969, 3214894, 6158969, 6158969, 6158969, 3214894, 6529796, 9322724, 4366723, 4295516, 2831419, 2312176]⟩,
⟨67524,125165872820,18398958171,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 90631074, 92550215, 137356728, 165603660],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 3281895, 3281895, 3845498, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6529796, 9514741, 4392491, 4295516, 2833689, 2312176]⟩,
⟨67524,125165872820,18398958171,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 90631074, 92550215, 137356728, 165603660],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 3281895, 3281895, 3845498, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6529796, 9514741, 4392491, 4295516, 2833689, 2312176]⟩,
⟨52162,119874716379,20434484861,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 135635049, 135635049, 113262257, 72042183, 72042183, 72042183, 135635049, 72042183, 72042183, 72042183, 136843408, 68001901, 58258197, 94811315, 94811315, 139221249, 166879243],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 2871513, 2871513, 3471873, 5575205, 5575205, 5575205, 2871513, 5575205, 5575205, 5575205, 2844966, 5917716, 6935219, 4182195, 4182195, 2792726, 2290924]⟩,
⟨53724,123009632251,22433887163,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 147974153, 147974153, 123566045, 78596068, 78596068, 78596068, 147974153, 78596068, 78596068, 78596068, 149182512, 74133603, 62674894, 97032354, 97032354, 139754103, 167243787],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2605890, 2605890, 3170304, 5093267, 5093267, 5093267, 2605890, 5093267, 5093267, 5093267, 2585758, 5408644, 6435788, 4088263, 4088263, 2781019, 2284851]⟩,
⟨51492,121396010008,25641573000,0,0,0,0,[126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 163011031, 163011031, 140096572, 89110567, 89110567, 89110567, 163011031, 89110567, 89110567, 89110567, 163011031, 83970788, 58348665, 98513357, 98513357, 139232163, 166886710],[3091817, 3091817, 3091817, 3091817, 3091817, 3091817, 3091817, 3091817, 2355370, 2355370, 2773495, 4469322, 4469322, 4469322, 2355370, 4469322, 4469322, 4469322, 2355370, 4755921, 6923575, 4025629, 4025629, 2792486, 2290800]⟩,
⟨54930,122973972537,22412910430,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 147844681, 147844681, 123457929, 78527299, 78527299, 78527299, 146945235, 78527299, 78527299, 78527299, 149053040, 74069264, 62628550, 97009049, 97009049, 139748512, 167239962],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2608047, 2608047, 3173332, 5098026, 5098026, 5098026, 2623032, 5098026, 5098026, 5098026, 2587915, 5413768, 6440547, 4089249, 4089249, 2781142, 2284914]⟩,
⟨51440,120135026977,25729655207,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 129133695, 154102961, 140550535, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84240938, 55160083, 95578054, 95578054, 138847475, 166623532],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3014346, 2503782, 2763522, 4739847, 4739847, 4739847, 2503782, 4739847, 4739847, 4739847, 2503782, 4739847, 7336543, 4149768, 4149768, 2800937, 2295184]⟩,
⟨59598,123049457547,22457272575,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 148118695, 148118695, 123686745, 78672841, 78672841, 78672841, 148118695, 78672841, 78672841, 78672841, 149327054, 74205431, 62726632, 97058371, 97058371, 139760345, 167248057],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2603482, 2603482, 3166923, 5087954, 5087954, 5087954, 2603482, 5087954, 5087954, 5087954, 2583350, 5402924, 6430474, 4087163, 4087163, 2780882, 2284779]⟩,
⟨49350,119756522781,20332533184,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 135005791, 135005791, 112736794, 71707954, 71707954, 71707954, 135005791, 71707954, 71707954, 71707954, 136214150, 67689203, 76367375, 94698049, 94698049, 141406038, 167751494],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 2885338, 2885338, 3490151, 5601823, 5601823, 5601823, 2885338, 5601823, 5601823, 5601823, 2858791, 5946112, 5247503, 4186985, 4186985, 2744726, 2276392]⟩,
⟨29424,147237042579,45409077975,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 250671240, 146945235, 241966407, 153906462, 153906462, 153906462, 202924353, 153906462, 146945235, 153906462, 202924353, 144592714, 100776337, 122554210, 122554210, 144350867, 170388591],[1839006, 2231326, 1839006, 2231326, 1839006, 1839006, 2231326, 1839006, 1445636, 2623032, 1517352, 2507055, 2507055, 2507055, 1839006, 2507055, 2623032, 2507055, 1839006, 2674716, 3929924, 3198647, 3198647, 2680029, 2232457]⟩,
⟨50208,121434682776,21507564204,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 142257405, 142257405, 118792266, 75559631, 75559631, 75559631, 142257405, 75559631, 75559631, 75559631, 143465764, 71292765, 65793807, 96003339, 96003339, 140130385, 167501215],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2726022, 2726022, 3304024, 5303403, 5303403, 5303403, 2726022, 5303403, 5303403, 5303403, 2699475, 5634889, 6118229, 4131782, 4131782, 2772752, 2280562]⟩,
⟨47855,122762274037,22288413698,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 147076268, 147076268, 122816265, 78119158, 78119158, 78119158, 147076268, 78119158, 78119158, 78119158, 148284626, 73687415, 64957709, 96870734, 96870734, 140029514, 167432205],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2620849, 2620849, 3191306, 5126272, 5126272, 5126272, 2620849, 5126272, 5126272, 5126272, 2600717, 5444178, 6201323, 4095099, 4095099, 2774968, 2281711]⟩,
⟨54277,121733259769,21683142395,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 143341207, 143341207, 119697296, 76135290, 76135290, 76135290, 143341207, 76135290, 76135290, 76135290, 144549566, 71831342, 61016563, 96198424, 96198424, 139554033, 167106912],[2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2702211, 2702211, 3278673, 5263564, 5263564, 5263564, 2702211, 5263564, 5263564, 5263564, 2675664, 5591996, 6615498, 4123532, 4123532, 2785414, 2287131]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_0_0 lg mn ≤ 109934339758126963 := by decide +kernel
theorem cert : Cert pk2_29_17_0_0 ![5000000000000,1490000000000,0,0] 109934339758126963 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_0_0 109934339758126963 ≤ 112260449115760659 := by decide +kernel
end pk2_29_17_0_0_v

namespace pk2_29_17_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531755483922,109660257639,1542819572,165483603],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1008216315],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8985269681,195832112,229876819],
![0,0,0,0],
![0,310938302017,57795650317,2102165863],
![3201887860683,0,0,0],
![39520873415654,0,0,0],
![0,1142859426190,66648959282,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941986985913,121753818160,21687722500,471641473]
  | some i => match i.val with
    | 1 => ![449053907691,125187077839,18403026666,402136997]
    | 3 => ![414342921612,125187077839,18403026666,437540770]
    | 4 => ![414342921612,125187077839,18403026666,437540770]
    | 5 => ![1830156970865,119894972811,20438827419,529709217]
    | 7 => ![2009219386062,123030398015,22438558539,455152378]
    | 9 => ![1818262177791,122206622027,25467884629,505742283]
    | 10 => ![2007340562825,122994732507,22417575663,455613289]
    | 12 => ![1704552848311,120155414630,25934979179,541299406]
    | 13 => ![2011316850843,123070229782,22461983633,454637985]
    | 15 => ![2564341827403,119776744370,20336847017,534860215]
    | 16 => ![3553933534542,167188657651,45417380182,361476156]
    | 17 => ![2135666891492,121455192657,21512076438,475499528]
    | 18 => ![2101769481926,122782999613,22293043468,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125165961734,18398958527,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 86562480, 86562485, 132401847, 160586905],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 3214894, 3214894, 3845498, 6158969, 6158969, 6158969, 3214894, 6158969, 6158969, 6158969, 3214894, 6529796, 9322724, 4601712, 4601712, 2942546, 2395757]⟩,
⟨67524,125165961734,18398958527,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 86562480, 86562485, 132298554, 160586905],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 3281895, 3281895, 3845498, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6529796, 9514741, 4601712, 4601712, 2944815, 2395757]⟩,
⟨67524,125165961734,18398958527,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 86562480, 86562485, 132298554, 160586905],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 3281895, 3281895, 3845498, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6529796, 9514741, 4601712, 4601712, 2944815, 2395757]⟩,
⟨52162,119874716379,20434485054,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 135635049, 135635049, 113262257, 72042183, 72042183, 72042183, 135635049, 72042183, 72042183, 72042183, 136843408, 68001901, 58258197, 88823580, 88823585, 134163075, 161862488],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 2871513, 2871513, 3471873, 5575205, 5575205, 5575205, 2871513, 5575205, 5575205, 5575205, 2844966, 5917716, 6935219, 4483824, 4483824, 2903852, 2374505]⟩,
⟨53724,123009632251,22433887151,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 147974153, 146945235, 123566045, 78596068, 78596068, 78596068, 147974153, 78596068, 78596068, 78596068, 149182512, 74133603, 62674894, 91044619, 91044623, 134695929, 162227032],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2605890, 2623032, 3170304, 5093267, 5093267, 5093267, 2605890, 5093267, 5093267, 5093267, 2585758, 5408644, 6435788, 4371594, 4371594, 2892146, 2368432]⟩,
⟨51492,122185990081,25462728294,0,0,0,0,[125295593, 125295593, 125295593, 125295593, 125295593, 125295593, 125295593, 125295593, 161938617, 161938617, 139174908, 88524328, 88524328, 88524328, 161938617, 88524328, 88524328, 88524328, 161938617, 83422313, 57964802, 94409196, 94409201, 134127678, 161838272],[3121857, 3121857, 3121857, 3121857, 3121857, 3121857, 3121857, 3121857, 2373237, 2373237, 2793744, 4498945, 4498945, 4498945, 2373237, 4498945, 4498945, 4498945, 2373237, 4788556, 6972981, 4201581, 4201581, 2904630, 2374908]⟩,
⟨54930,122973972537,22412910398,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 147844681, 147844681, 123457929, 78527299, 78527299, 78527299, 147844681, 78527299, 78527299, 78527299, 149053040, 74069264, 62628550, 91021314, 91021318, 134690338, 162223207],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2608047, 2608047, 3173332, 5098026, 5098026, 5098026, 2608047, 5098026, 5098026, 5098026, 2587915, 5413768, 6440547, 4372772, 4372772, 2892268, 2368495]⟩,
⟨51440,120135115891,25929739617,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 141581655, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84240938, 55160083, 89597356, 94927988, 133789301, 161606777],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 2503782, 2503782, 2740868, 4739847, 4739847, 4739847, 2503782, 4739847, 4739847, 4739847, 2503782, 4739847, 7336543, 4444725, 4177261, 2912064, 2378765]⟩,
⟨59598,123049457547,22457272575,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 148118695, 148118695, 123686745, 78672841, 78672841, 78672841, 129133695, 78672841, 78672841, 78672841, 146945235, 74205431, 62726632, 91070636, 91070641, 134702171, 162231302],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2603482, 2603482, 3166923, 5087954, 5087954, 5087954, 3014346, 5087954, 5087954, 5087954, 2623032, 5402924, 6430474, 4370280, 4370279, 2892009, 2368360]⟩,
⟨49350,119756507143,20332533152,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 135005791, 135005791, 112736794, 71707954, 71707954, 71707954, 135005791, 71707954, 71707954, 71707954, 136214150, 67689203, 76367375, 88710314, 88710318, 136347864, 162734739],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 2885338, 2885338, 3490151, 5601823, 5601823, 5601823, 2885338, 5601823, 5601823, 5601823, 2858791, 5946112, 5247503, 4489547, 4489547, 2855853, 2359973]⟩,
⟨29424,167160718633,45409077943,0,0,0,0,[202924353, 202924353, 244899915, 170456466, 244899915, 244899915, 170456466, 202924353, 202924353, 146945235, 202924353, 153906462, 153906462, 153906462, 202924353, 153906462, 153906462, 153906462, 170456466, 144592714, 100776337, 116566475, 116566479, 139292693, 165371836],[1839006, 1839006, 1493184, 2231326, 1493184, 1493184, 2231326, 1839006, 1839006, 2623032, 1839006, 2507055, 2507055, 2507055, 1839006, 2507055, 2507055, 2507055, 2231326, 2674716, 3929924, 3366372, 3366371, 2791156, 2316038]⟩,
⟨50208,121434682776,21507564339,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 142257405, 142257405, 118792266, 75559631, 75559631, 75559631, 142257405, 75559631, 75559631, 75559631, 143465764, 71292765, 65793807, 90015604, 90015609, 135072211, 162484460],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2726022, 2726022, 3304024, 5303403, 5303403, 5303403, 2726022, 5303403, 5303403, 5303403, 2699475, 5634889, 6118229, 4423591, 4423590, 2883879, 2364143]⟩,
⟨47855,122762274037,22288414049,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 147076268, 147076268, 122816265, 78119158, 78119158, 78119158, 147076268, 78119158, 78119158, 78119158, 148284626, 73687415, 64957709, 90883000, 90883004, 134971340, 162415450],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2620849, 2620849, 3191306, 5126272, 5126272, 5126272, 2620849, 5126272, 5126272, 5126272, 2600717, 5444178, 6201323, 4379761, 4379761, 2886095, 2365292]⟩,
⟨54277,121733259769,21683142363,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 143341207, 143341207, 119697296, 76135290, 76135290, 76135290, 143341207, 76135290, 76135290, 76135290, 144549566, 71831342, 61016563, 90210689, 90210693, 134495859, 162090157],[2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2702211, 2702211, 3278673, 5263564, 5263564, 5263564, 2702211, 5263564, 5263564, 5263564, 2675664, 5591996, 6615498, 4413733, 4413733, 2896541, 2370712]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_17_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_16_0 lg mn ≤ 108047503060471980 := by decide +kernel
theorem cert : Cert pk2_29_17_16_0 ![5000000000000,1490000000000,0,0] 108047503060471980 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_16_0 108047503060471980 ≤ 110373612418105676 := by decide +kernel
end pk2_29_17_16_0_v

namespace pk2_29_17_1_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531755483922,109660257639,1542819572,165483603],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1017894767],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8985269681,195832112,231459362],
![0,0,0,0],
![0,359657094677,63186769812,1828276902],
![4433643455794,0,0,0],
![39988885977660,0,0,0],
![0,1069388166785,65774718123,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1808331675992,119797363941,20195086493,536466988]
  | some i => match i.val with
    | 1 => ![449053907691,125186988910,18403026310,402136997]
    | 3 => ![414342921612,125186988910,18403026310,437540770]
    | 4 => ![414342921612,125186988910,18403026310,437540770]
    | 5 => ![1830156970865,119894972811,20438827226,520870974]
    | 7 => ![2009219386062,123030398015,22438558551,455152378]
    | 9 => ![1823459757889,121942739994,25527626268,504116938]
    | 10 => ![2007340562825,122994732507,22417575695,455613289]
    | 12 => ![1704552848311,120155325702,25734862260,541299406]
    | 13 => ![2011316850843,123070229782,22461983633,454637985]
    | 15 => ![2335246333015,119776760010,20336847049,525181891]
    | 16 => ![3283712867733,147261744585,42311511486,361476156]
    | 17 => ![1926259117145,121455192657,21512076303,475499205]
    | 18 => ![1877474962447,120528922923,22546154149,487463510]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125165872820,18398958171,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 91141026, 92550215, 137460021, 165603660],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 3214894, 3214894, 3845498, 6158969, 6158969, 6158969, 3214894, 6158969, 6158969, 6158969, 3214894, 6529796, 9322724, 4366723, 4295516, 2831419, 2312176]⟩,
⟨67524,125165872820,18398958171,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 90631074, 92550215, 137356728, 165603660],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 3281895, 3281895, 3845498, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6529796, 9514741, 4392491, 4295516, 2833689, 2312176]⟩,
⟨67524,125165872820,18398958171,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 90631074, 92550215, 137356728, 165603660],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 3281895, 3281895, 3845498, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6529796, 9514741, 4392491, 4295516, 2833689, 2312176]⟩,
⟨52162,119874716379,20434484861,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 135635049, 135635049, 113262257, 72042183, 72042183, 72042183, 135635049, 72042183, 72042183, 72042183, 136843408, 68001901, 58258197, 94811315, 94811315, 139221249, 166879243],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 2871513, 2871513, 3471873, 5575205, 5575205, 5575205, 2871513, 5575205, 5575205, 5575205, 2844966, 5917716, 6935219, 4182195, 4182195, 2792726, 2290924]⟩,
⟨53724,123009632251,22433887163,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 147974153, 147974153, 123566045, 78596068, 78596068, 78596068, 147974153, 78596068, 78596068, 78596068, 149182512, 74133603, 62674894, 97032354, 97032354, 139754103, 167243787],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2605890, 2605890, 3170304, 5093267, 5093267, 5093267, 2605890, 5093267, 5093267, 5093267, 2585758, 5408644, 6435788, 4088263, 4088263, 2781019, 2284851]⟩,
⟨51492,121922150914,25522460228,0,0,0,0,[125653767, 125653767, 125653767, 125653767, 125653767, 125653767, 125653767, 125653767, 162296791, 162296791, 139482734, 88720125, 88720125, 88720125, 162296791, 88720125, 88720125, 88720125, 162296791, 83605498, 58093008, 99737727, 99737727, 139201319, 166865608],[3111824, 3111824, 3111824, 3111824, 3111824, 3111824, 3111824, 3111824, 2367269, 2367269, 2786981, 4489052, 4489052, 4489052, 2367269, 4489052, 4489052, 4489052, 2367269, 4777657, 6956480, 3973849, 3973849, 2793164, 2291151]⟩,
⟨54930,122973972537,22412910430,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 147844681, 146945235, 123457929, 78527299, 78527299, 78527299, 147844681, 78527299, 78527299, 78527299, 149053040, 74069264, 62628550, 97009049, 97009049, 139748512, 167239962],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2608047, 2623032, 3173332, 5098026, 5098026, 5098026, 2608047, 5098026, 5098026, 5098026, 2587915, 5413768, 6440547, 4089249, 4089249, 2781142, 2284914]⟩,
⟨51440,120135026977,25729655207,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 140550535, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84240938, 55160083, 95578054, 95578054, 138847475, 166623532],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 2503782, 2503782, 2763522, 4739847, 4739847, 4739847, 2503782, 4739847, 4739847, 4739847, 2503782, 4739847, 7336543, 4149768, 4149768, 2800937, 2295184]⟩,
⟨59598,123049457547,22457272575,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 148118695, 148118695, 123686745, 78672841, 78672841, 78672841, 148118695, 78672841, 78672841, 78672841, 149327054, 74205431, 62726632, 97058371, 97058371, 139760345, 167248057],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2603482, 2603482, 3166923, 5087954, 5087954, 5087954, 2603482, 5087954, 5087954, 5087954, 2583350, 5402924, 6430474, 4087163, 4087163, 2780882, 2284779]⟩,
⟨49350,119756522781,20332533184,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 135005791, 135005791, 112736794, 71707954, 71707954, 71707954, 135005791, 71707954, 71707954, 71707954, 136214150, 67689203, 70716577, 94698049, 94698049, 140724295, 167751494],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 2885338, 2885338, 3490151, 5601823, 5601823, 5601823, 2885338, 5601823, 5601823, 5601823, 2858791, 5946112, 5680777, 4186985, 4186985, 2759704, 2276392]⟩,
⟨29424,147237042579,42303713778,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 250671240, 170456466, 170456466, 143727342, 143727342, 143727342, 202924353, 143727342, 143727342, 143727342, 202924353, 135069305, 94111156, 119104619, 119104619, 143546744, 169838463],[2231326, 1839006, 1839006, 1839006, 2231326, 1839006, 2231326, 2231326, 1445636, 2231326, 2231326, 2693728, 2693728, 2693728, 1839006, 2693728, 2693728, 2693728, 1839006, 2883943, 4216641, 3295275, 3295275, 2697696, 2241622]⟩,
⟨50208,121434682776,21507564204,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 142257405, 142257405, 118792266, 75559631, 75559631, 75559631, 142257405, 75559631, 75559631, 75559631, 143465764, 71292765, 60628624, 96003339, 96003339, 139507230, 167074892],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2726022, 2726022, 3304024, 5303403, 5303403, 5303403, 2726022, 5303403, 5303403, 5303403, 2699475, 5634889, 6660244, 4131782, 4131782, 2786443, 2287664]⟩,
⟨47855,120508563509,22541483614,0,0,0,0,[129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 148638059, 148638059, 124120441, 78948700, 78948700, 78948700, 148638059, 78948700, 78948700, 78948700, 149846418, 74463520, 59425328, 96448120, 96448120, 139362058, 166975575],[3009025, 3009025, 3009025, 3009025, 3009025, 3009025, 3009025, 3009025, 2594829, 2594829, 3154774, 5068863, 5068863, 5068863, 2594829, 5068863, 5068863, 5068863, 2574697, 5382369, 6799033, 4112972, 4112972, 2789632, 2289319]⟩,
⟨47901,119777123365,20190782308,0,0,0,0,[124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 134131075, 134131075, 112006361, 71243351, 71243351, 71243351, 134131075, 71243351, 71243351, 71243351, 135339434, 67254528, 57719860, 94540600, 94540600, 139156301, 166834810],[3141025, 3141025, 3141025, 3141025, 3141025, 3141025, 3141025, 3141025, 2904555, 2904555, 3515559, 5638824, 5638824, 5638824, 2904555, 5638824, 5638824, 5638824, 2878008, 5985584, 7004506, 4194941, 4194941, 2794153, 2291664]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_17_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_1_0 lg mn ≤ 108419860293945217 := by decide +kernel
theorem cert : Cert pk2_29_17_1_0 ![5000000000000,1490000000000,0,0] 108419860293945217 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_1_0 108419860293945217 ≤ 110699934821149268 := by decide +kernel
end pk2_29_17_1_0_v

namespace pk2_29_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531755483922,110837653600,1276403725,172943319],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1031644042],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8985269681,195832112,232850953],
![0,0,0,0],
![0,413541103794,70116177912,1523999468],
![6050426972463,0,0,0],
![39848513038582,0,0,0],
![0,994007660235,62768032739,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941986985913,121753818160,21687722194,471641473]
  | some i => match i.val with
    | 1 => ![449053936078,124010004640,18669442124,402137789]
    | 3 => ![414342921612,124010004640,18669442124,437540770]
    | 4 => ![414342921612,124010004640,18669442124,437540770]
    | 5 => ![1830156970865,119894972811,20438827523,520870648]
    | 7 => ![2009219386062,123030398015,22438558465,455152378]
    | 9 => ![1853404818339,120196032980,25360586470,494753173]
    | 10 => ![2007340562825,122994732507,22417575655,455613289]
    | 12 => ![1704552848311,120155246131,25934979179,541299406]
    | 13 => ![2011316850843,123070229782,22461983640,454637985]
    | 15 => ![2564341827403,119776742194,20336846895,525181795]
    | 16 => ![3542905594234,166827907429,45557042494,297920115]
    | 17 => ![2135666891492,121455192657,21512076542,475498933]
    | 18 => ![2101769481926,122782999613,22293043068,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,123989079744,18665330708,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 95998810, 100246476, 141853527, 169960505],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 3214894, 3214894, 3845498, 6158969, 6158969, 6158969, 3214894, 6158969, 6158969, 6158969, 3214894, 6529796, 9322724, 4131974, 3952333, 2734895, 2239589]⟩,
⟨67524,123989079744,18665330708,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 95572722, 100246476, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 3281895, 3281895, 3845498, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6529796, 9514741, 4149994, 3952333, 2737165, 2239589]⟩,
⟨67524,123989079744,18665330708,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 95572722, 100246476, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 3281895, 3281895, 3845498, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6529796, 9514741, 4149994, 3952333, 2737165, 2239589]⟩,
⟨52162,119874716379,20434485158,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 133991162, 133991162, 111889526, 71169036, 71169036, 71169036, 133991162, 71169036, 71169036, 71169036, 135199520, 67185000, 58258197, 102211677, 102211677, 143614755, 171236088],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 2907629, 2907629, 3519624, 5644743, 5644743, 5644743, 2907629, 5644743, 5644743, 5644743, 2881082, 5991897, 6935219, 3869221, 3869221, 2696202, 2221906]⟩,
⟨53724,123009632251,22433887077,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 146330266, 146330266, 122193314, 77722921, 77722921, 77722921, 146330266, 77722921, 77722921, 77722921, 147538624, 73316702, 62674894, 104432715, 104432715, 144147609, 171600632],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2636543, 2636543, 3208756, 5153693, 5153693, 5153693, 2636543, 5153693, 5153693, 5153693, 2613146, 5473702, 6435788, 3779012, 3779012, 2684495, 2217501]⟩,
⟨51492,120175727643,25355447565,0,0,0,0,[127717268, 127717268, 127717268, 127717268, 127717268, 127717268, 127717268, 127717268, 164360292, 164360292, 137249316, 87299525, 87299525, 87299525, 146945235, 87299525, 87299525, 87299525, 164360292, 82276409, 58831623, 103549314, 105349163, 143683936, 171283417],[3054022, 3054022, 3054022, 3054022, 3054022, 3054022, 3054022, 3054022, 2332891, 2332891, 2836048, 4560835, 4560835, 4560835, 2623032, 4560835, 4560835, 4560835, 2332891, 4856739, 6867512, 3812650, 3747133, 2694682, 2221334]⟩,
⟨54930,122973972537,22412910390,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 146200794, 146200794, 122085199, 77654152, 77654152, 77654152, 146200794, 77654152, 77654152, 77654152, 147409152, 73252363, 62628550, 104409410, 104409410, 144142018, 171596807],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2639387, 2639387, 3211784, 5158452, 5158452, 5158452, 2639387, 5158452, 5158452, 5158452, 2615303, 5478826, 6440547, 3779822, 3779822, 2684618, 2217547]⟩,
⟨51440,120134947419,25929739617,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 140208924, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84037648, 55160083, 101722110, 105262689, 143240981, 170980377],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 2503782, 2503782, 2771027, 4739847, 4739847, 4739847, 2503782, 4739847, 4739847, 4739847, 2503782, 4751943, 7336543, 3889926, 3750141, 2704413, 2224996]⟩,
⟨59598,123049457547,22457272582,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 146474808, 146474808, 122314014, 77799694, 77799694, 77799694, 146474808, 77799694, 77799694, 77799694, 147683166, 73388530, 62726632, 104458733, 104458733, 144153851, 171604902],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2633367, 2633367, 3205375, 5148380, 5148380, 5148380, 2633367, 5148380, 5148380, 5148380, 2610738, 5467982, 6430474, 3778106, 3778106, 2684358, 2217449]⟩,
⟨49350,119756504967,20332533030,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 133361904, 133361904, 111364064, 70834807, 70834807, 70834807, 133361904, 70834807, 70834807, 70834807, 134570262, 66872302, 76367375, 102098410, 102098410, 145799544, 171812439],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 2921454, 2921454, 3537902, 5671361, 5671361, 5671361, 2921454, 5671361, 5671361, 5671361, 2894907, 6020293, 5247503, 3874011, 3874011, 2648202, 2214941]⟩,
⟨29424,166800027012,45548717568,0,0,0,0,[202924353, 244139983, 244139983, 202924353, 202924353, 244139983, 244139983, 244139983, 250671240, 202924353, 202924353, 153491042, 153491042, 153491042, 170456466, 153491042, 153491042, 153491042, 146945235, 144204055, 100504325, 124288433, 130109690, 148711556, 174722985],[1839006, 1499445, 1499445, 1839006, 1839006, 1499445, 1499445, 1499445, 1445636, 1839006, 1839006, 2513976, 2513976, 2513976, 2231326, 2513976, 2513976, 2513976, 2623032, 2683255, 3941428, 3150069, 2992904, 2593604, 2179772]⟩,
⟨50208,121434682776,21507564443,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 140613518, 140613518, 117419535, 74686484, 74686484, 74686484, 140613518, 74686484, 74686484, 74686484, 141821876, 70475864, 65793807, 103403701, 103403701, 144523891, 171858060],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2762138, 2762138, 3342476, 5364612, 5364612, 5364612, 2762138, 5364612, 5364612, 5364612, 2735591, 5699947, 6118229, 3818808, 3818808, 2676228, 2214390]⟩,
⟨47855,122762274037,22288413649,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 145432380, 145432380, 121443534, 77246011, 77246011, 77246011, 145432380, 77246011, 77246011, 77246011, 146640739, 72870514, 64957709, 104271096, 104271096, 144423020, 171789050],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2656269, 2656269, 3229758, 5186697, 5186697, 5186697, 2656269, 5186697, 5186697, 5186697, 2629722, 5509237, 6201323, 3784634, 3784634, 2678444, 2215224]⟩,
⟨54277,121733259769,21683142057,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 141697320, 141697320, 118324566, 75262143, 75262143, 75262143, 141697320, 75262143, 75262143, 75262143, 142905678, 71014441, 61016563, 103598785, 103598785, 143947539, 171463757],[2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2738327, 2738327, 3317125, 5323990, 5323990, 5323990, 2738327, 5323990, 5323990, 5323990, 2711780, 5657055, 6615498, 3810558, 3810558, 2688890, 2219155]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_1_0_0 lg mn ≤ 111580908082860550 := by decide +kernel
theorem cert : Cert pk2_29_1_0_0 ![5000000000000,1490000000000,0,0] 111580908082860550 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_1_0_0 111580908082860550 ≤ 113907017440494246 := by decide +kernel
end pk2_29_1_0_0_v
end
end Band78A1.Early80

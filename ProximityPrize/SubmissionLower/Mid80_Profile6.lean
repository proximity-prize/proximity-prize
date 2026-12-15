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
theorem pk2_21_20_20_0_seedLimit_eq : pk2_21_20_20_0.seedLimit = (28058658371853030686 / 26757708075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_20_0.cutWeight 0) pk2_21_20_20_0.history pk2_21_20_20_0_seedTab pk2_21_20_20_0_seedRun]; decide +kernel
private def pk2_21_20_20_0_pointTab (i : ℕ) : Mass := ML565.getD i (fun _ => 0)
private theorem pk2_21_20_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_20_0.cutWeight 2) i k = pk2_21_20_20_0_pointTab i k := running_eq_table_fast 25 (pk2_21_20_20_0.cutWeight 2) pk2_21_20_20_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_20_20_0_pointLimit_eq : pk2_21_20_20_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_20_0.cutWeight 2) (fun _ => pk2_21_20_20_0.initialMass) pk2_21_20_20_0_pointTab pk2_21_20_20_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_21_20_20_0

section Prof_pk2_21_21_17_0
def pk2_21_21_17_0 : Profile := ⟨HS268, ML566, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_21_21_17_0_seedTab (i : ℕ) : Mass := ML543.getD i (fun _ => 0)
private theorem pk2_21_21_17_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_17_0.cutWeight 0) i k = pk2_21_21_17_0_seedTab i k := running_eq_table_fast 25 (pk2_21_21_17_0.cutWeight 0) pk2_21_21_17_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_21_17_0_seedLimit_eq : pk2_21_21_17_0.seedLimit = (66804667341661938092 / 59640674625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_17_0.cutWeight 0) pk2_21_21_17_0.history pk2_21_21_17_0_seedTab pk2_21_21_17_0_seedRun]; decide +kernel
private def pk2_21_21_17_0_pointTab (i : ℕ) : Mass := ML544.getD i (fun _ => 0)
private theorem pk2_21_21_17_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_17_0.cutWeight 2) i k = pk2_21_21_17_0_pointTab i k := running_eq_table_fast 25 (pk2_21_21_17_0.cutWeight 2) pk2_21_21_17_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_21_17_0_pointLimit_eq : pk2_21_21_17_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_17_0.cutWeight 2) (fun _ => pk2_21_21_17_0.initialMass) pk2_21_21_17_0_pointTab pk2_21_21_17_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_21_21_17_0

section Prof_pk2_21_21_21_0
def pk2_21_21_21_0 : Profile := ⟨HS269, ML567, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_21_21_21_0_seedTab (i : ℕ) : Mass := ML564.getD i (fun _ => 0)
private theorem pk2_21_21_21_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_21_0.cutWeight 0) i k = pk2_21_21_21_0_seedTab i k := running_eq_table_fast 25 (pk2_21_21_21_0.cutWeight 0) pk2_21_21_21_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_21_21_0_seedLimit_eq : pk2_21_21_21_0.seedLimit = (27667505097591935186 / 26757708075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_21_0.cutWeight 0) pk2_21_21_21_0.history pk2_21_21_21_0_seedTab pk2_21_21_21_0_seedRun]; decide +kernel
private def pk2_21_21_21_0_pointTab (i : ℕ) : Mass := ML565.getD i (fun _ => 0)
private theorem pk2_21_21_21_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_21_0.cutWeight 2) i k = pk2_21_21_21_0_pointTab i k := running_eq_table_fast 25 (pk2_21_21_21_0.cutWeight 2) pk2_21_21_21_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_21_21_0_pointLimit_eq : pk2_21_21_21_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_21_0.cutWeight 2) (fun _ => pk2_21_21_21_0.initialMass) pk2_21_21_21_0_pointTab pk2_21_21_21_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_21_21_21_0

section Prof_pk2_21_21_4_0
def pk2_21_21_4_0 : Profile := ⟨HS270, ML568, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_21_21_4_0_seedTab (i : ℕ) : Mass := ML546.getD i (fun _ => 0)
private theorem pk2_21_21_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_4_0.cutWeight 0) i k = pk2_21_21_4_0_seedTab i k := running_eq_table_fast 25 (pk2_21_21_4_0.cutWeight 0) pk2_21_21_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_21_4_0_seedLimit_eq : pk2_21_21_4_0.seedLimit = (27826440103892490986 / 26757708075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_4_0.cutWeight 0) pk2_21_21_4_0.history pk2_21_21_4_0_seedTab pk2_21_21_4_0_seedRun]; decide +kernel
private def pk2_21_21_4_0_pointTab (i : ℕ) : Mass := ML547.getD i (fun _ => 0)
private theorem pk2_21_21_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_4_0.cutWeight 2) i k = pk2_21_21_4_0_pointTab i k := running_eq_table_fast 25 (pk2_21_21_4_0.cutWeight 2) pk2_21_21_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_21_4_0_pointLimit_eq : pk2_21_21_4_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_4_0.cutWeight 2) (fun _ => pk2_21_21_4_0.initialMass) pk2_21_21_4_0_pointTab pk2_21_21_4_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_21_21_4_0

section Prof_pk2_21_5_0_0
def pk2_21_5_0_0 : Profile := ⟨HS271, ML569, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_21_5_0_0_seedTab (i : ℕ) : Mass := ML549.getD i (fun _ => 0)
private theorem pk2_21_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_0_0.cutWeight 0) i k = pk2_21_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_5_0_0.cutWeight 0) pk2_21_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_5_0_0_seedLimit_eq : pk2_21_5_0_0.seedLimit = (67158920066548719092 / 59640674625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_0_0.cutWeight 0) pk2_21_5_0_0.history pk2_21_5_0_0_seedTab pk2_21_5_0_0_seedRun]; decide +kernel
private def pk2_21_5_0_0_pointTab (i : ℕ) : Mass := ML550.getD i (fun _ => 0)
private theorem pk2_21_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_0_0.cutWeight 2) i k = pk2_21_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_5_0_0.cutWeight 2) pk2_21_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_5_0_0_pointLimit_eq : pk2_21_5_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_0_0.cutWeight 2) (fun _ => pk2_21_5_0_0.initialMass) pk2_21_5_0_0_pointTab pk2_21_5_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_21_5_0_0

section Prof_pk2_21_5_4_0
def pk2_21_5_4_0 : Profile := ⟨HS272, ML570, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_21_5_4_0_seedTab (i : ℕ) : Mass := ML552.getD i (fun _ => 0)
private theorem pk2_21_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_4_0.cutWeight 0) i k = pk2_21_5_4_0_seedTab i k := running_eq_table_fast 25 (pk2_21_5_4_0.cutWeight 0) pk2_21_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_5_4_0_seedLimit_eq : pk2_21_5_4_0.seedLimit = (27826440103892490986 / 26757708075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_4_0.cutWeight 0) pk2_21_5_4_0.history pk2_21_5_4_0_seedTab pk2_21_5_4_0_seedRun]; decide +kernel
private def pk2_21_5_4_0_pointTab (i : ℕ) : Mass := ML553.getD i (fun _ => 0)
private theorem pk2_21_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_4_0.cutWeight 2) i k = pk2_21_5_4_0_pointTab i k := running_eq_table_fast 25 (pk2_21_5_4_0.cutWeight 2) pk2_21_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_5_4_0_pointLimit_eq : pk2_21_5_4_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_4_0.cutWeight 2) (fun _ => pk2_21_5_4_0.initialMass) pk2_21_5_4_0_pointTab pk2_21_5_4_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_21_5_4_0

section Prof_pk2_24_16_0_0
def pk2_24_16_0_0 : Profile := ⟨HS273, ML571, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_24_16_0_0_seedTab (i : ℕ) : Mass := ML572.getD i (fun _ => 0)
private theorem pk2_24_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_16_0_0.cutWeight 0) i k = pk2_24_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_24_16_0_0.cutWeight 0) pk2_24_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_16_0_0_seedLimit_eq : pk2_24_16_0_0.seedLimit = (47619263727865182298 / 36787371075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_16_0_0.cutWeight 0) pk2_24_16_0_0.history pk2_24_16_0_0_seedTab pk2_24_16_0_0_seedRun]; decide +kernel
private def pk2_24_16_0_0_pointTab (i : ℕ) : Mass := ML573.getD i (fun _ => 0)
private theorem pk2_24_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_16_0_0.cutWeight 2) i k = pk2_24_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_24_16_0_0.cutWeight 2) pk2_24_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_16_0_0_pointLimit_eq : pk2_24_16_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_16_0_0.cutWeight 2) (fun _ => pk2_24_16_0_0.initialMass) pk2_24_16_0_0_pointTab pk2_24_16_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_24_16_0_0

section Prof_pk2_24_24_8_0
def pk2_24_24_8_0 : Profile := ⟨HS274, ML574, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_24_24_8_0_seedTab (i : ℕ) : Mass := ML575.getD i (fun _ => 0)
private theorem pk2_24_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_24_8_0.cutWeight 0) i k = pk2_24_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_24_24_8_0.cutWeight 0) pk2_24_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_24_8_0_seedLimit_eq : pk2_24_24_8_0.seedLimit = (1673057747976906056 / 1340430525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_24_8_0.cutWeight 0) pk2_24_24_8_0.history pk2_24_24_8_0_seedTab pk2_24_24_8_0_seedRun]; decide +kernel
private def pk2_24_24_8_0_pointTab (i : ℕ) : Mass := ML576.getD i (fun _ => 0)
private theorem pk2_24_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_24_8_0.cutWeight 2) i k = pk2_24_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_24_24_8_0.cutWeight 2) pk2_24_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_24_8_0_pointLimit_eq : pk2_24_24_8_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_24_8_0.cutWeight 2) (fun _ => pk2_24_24_8_0.initialMass) pk2_24_24_8_0_pointTab pk2_24_24_8_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_24_24_8_0

section Prof_pk2_24_8_0_0
def pk2_24_8_0_0 : Profile := ⟨HS275, ML577, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_24_8_0_0_seedTab (i : ℕ) : Mass := ML578.getD i (fun _ => 0)
private theorem pk2_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_0_0.cutWeight 0) i k = pk2_24_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_24_8_0_0.cutWeight 0) pk2_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_8_0_0_seedLimit_eq : pk2_24_8_0_0.seedLimit = (75573636302931642566 / 59425753275 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_0_0.cutWeight 0) pk2_24_8_0_0.history pk2_24_8_0_0_seedTab pk2_24_8_0_0_seedRun]; decide +kernel
private def pk2_24_8_0_0_pointTab (i : ℕ) : Mass := ML579.getD i (fun _ => 0)
private theorem pk2_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_0_0.cutWeight 2) i k = pk2_24_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_24_8_0_0.cutWeight 2) pk2_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_8_0_0_pointLimit_eq : pk2_24_8_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_0_0.cutWeight 2) (fun _ => pk2_24_8_0_0.initialMass) pk2_24_8_0_0_pointTab pk2_24_8_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_24_8_0_0

section Prof_pk2_24_8_8_0
def pk2_24_8_8_0 : Profile := ⟨HS276, ML580, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_24_8_8_0_seedTab (i : ℕ) : Mass := ML581.getD i (fun _ => 0)
private theorem pk2_24_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_8_0.cutWeight 0) i k = pk2_24_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_24_8_8_0.cutWeight 0) pk2_24_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_8_8_0_seedLimit_eq : pk2_24_8_8_0.seedLimit = (1674227829629151056 / 1340430525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_8_0.cutWeight 0) pk2_24_8_8_0.history pk2_24_8_8_0_seedTab pk2_24_8_8_0_seedRun]; decide +kernel
private def pk2_24_8_8_0_pointTab (i : ℕ) : Mass := ML582.getD i (fun _ => 0)
private theorem pk2_24_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_8_0.cutWeight 2) i k = pk2_24_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_24_8_8_0.cutWeight 2) pk2_24_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_8_8_0_pointLimit_eq : pk2_24_8_8_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_8_0.cutWeight 2) (fun _ => pk2_24_8_8_0.initialMass) pk2_24_8_8_0_pointTab pk2_24_8_8_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_24_8_8_0

section Prof_pk2_25_16_16_0
def pk2_25_16_16_0 : Profile := ⟨HS277, ML583, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_25_16_16_0_seedTab (i : ℕ) : Mass := ML584.getD i (fun _ => 0)
private theorem pk2_25_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_16_16_0.cutWeight 0) i k = pk2_25_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_25_16_16_0.cutWeight 0) pk2_25_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_16_16_0_seedLimit_eq : pk2_25_16_16_0.seedLimit = (47222631563352043198 / 36787371075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_16_16_0.cutWeight 0) pk2_25_16_16_0.history pk2_25_16_16_0_seedTab pk2_25_16_16_0_seedRun]; decide +kernel
private def pk2_25_16_16_0_pointTab (i : ℕ) : Mass := ML585.getD i (fun _ => 0)
private theorem pk2_25_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_16_16_0.cutWeight 2) i k = pk2_25_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_25_16_16_0.cutWeight 2) pk2_25_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_16_16_0_pointLimit_eq : pk2_25_16_16_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_16_16_0.cutWeight 2) (fun _ => pk2_25_16_16_0.initialMass) pk2_25_16_16_0_pointTab pk2_25_16_16_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_25_16_16_0

section Prof_pk2_25_24_0_0
def pk2_25_24_0_0 : Profile := ⟨HS278, ML586, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_25_24_0_0_seedTab (i : ℕ) : Mass := ML587.getD i (fun _ => 0)
private theorem pk2_25_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_0_0.cutWeight 0) i k = pk2_25_24_0_0_seedTab i k := running_eq_table_fast 25 (pk2_25_24_0_0.cutWeight 0) pk2_25_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_24_0_0_seedLimit_eq : pk2_25_24_0_0.seedLimit = (74932922806410417866 / 59425753275 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_0_0.cutWeight 0) pk2_25_24_0_0.history pk2_25_24_0_0_seedTab pk2_25_24_0_0_seedRun]; decide +kernel
private def pk2_25_24_0_0_pointTab (i : ℕ) : Mass := ML588.getD i (fun _ => 0)
private theorem pk2_25_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_0_0.cutWeight 2) i k = pk2_25_24_0_0_pointTab i k := running_eq_table_fast 25 (pk2_25_24_0_0.cutWeight 2) pk2_25_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_24_0_0_pointLimit_eq : pk2_25_24_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_0_0.cutWeight 2) (fun _ => pk2_25_24_0_0.initialMass) pk2_25_24_0_0_pointTab pk2_25_24_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_25_24_0_0

section Prof_pk2_25_24_24_0
def pk2_25_24_24_0 : Profile := ⟨HS279, ML589, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_25_24_24_0_seedTab (i : ℕ) : Mass := ML590.getD i (fun _ => 0)
private theorem pk2_25_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_24_0.cutWeight 0) i k = pk2_25_24_24_0_seedTab i k := running_eq_table_fast 25 (pk2_25_24_24_0.cutWeight 0) pk2_25_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_24_24_0_seedLimit_eq : pk2_25_24_24_0.seedLimit = (1658605563844848356 / 1340430525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_24_0.cutWeight 0) pk2_25_24_24_0.history pk2_25_24_24_0_seedTab pk2_25_24_24_0_seedRun]; decide +kernel
private def pk2_25_24_24_0_pointTab (i : ℕ) : Mass := ML591.getD i (fun _ => 0)
private theorem pk2_25_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_24_0.cutWeight 2) i k = pk2_25_24_24_0_pointTab i k := running_eq_table_fast 25 (pk2_25_24_24_0.cutWeight 2) pk2_25_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_24_24_0_pointLimit_eq : pk2_25_24_24_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_24_0.cutWeight 2) (fun _ => pk2_25_24_24_0.initialMass) pk2_25_24_24_0_pointTab pk2_25_24_24_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_25_24_24_0

section Prof_pk2_25_24_8_0
def pk2_25_24_8_0 : Profile := ⟨HS280, ML592, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_25_24_8_0_seedTab (i : ℕ) : Mass := ML575.getD i (fun _ => 0)
private theorem pk2_25_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_8_0.cutWeight 0) i k = pk2_25_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_25_24_8_0.cutWeight 0) pk2_25_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_24_8_0_seedLimit_eq : pk2_25_24_8_0.seedLimit = (1658605563844848356 / 1340430525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_8_0.cutWeight 0) pk2_25_24_8_0.history pk2_25_24_8_0_seedTab pk2_25_24_8_0_seedRun]; decide +kernel
private def pk2_25_24_8_0_pointTab (i : ℕ) : Mass := ML576.getD i (fun _ => 0)
private theorem pk2_25_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_8_0.cutWeight 2) i k = pk2_25_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_25_24_8_0.cutWeight 2) pk2_25_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_24_8_0_pointLimit_eq : pk2_25_24_8_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_8_0.cutWeight 2) (fun _ => pk2_25_24_8_0.initialMass) pk2_25_24_8_0_pointTab pk2_25_24_8_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_25_24_8_0

section Prof_pk2_25_25_24_0
def pk2_25_25_24_0 : Profile := ⟨HS281, ML593, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_25_25_24_0_seedTab (i : ℕ) : Mass := ML590.getD i (fun _ => 0)
private theorem pk2_25_25_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_24_0.cutWeight 0) i k = pk2_25_25_24_0_seedTab i k := running_eq_table_fast 25 (pk2_25_25_24_0.cutWeight 0) pk2_25_25_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_25_24_0_seedLimit_eq : pk2_25_25_24_0.seedLimit = (1646972562469526456 / 1340430525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_24_0.cutWeight 0) pk2_25_25_24_0.history pk2_25_25_24_0_seedTab pk2_25_25_24_0_seedRun]; decide +kernel
private def pk2_25_25_24_0_pointTab (i : ℕ) : Mass := ML591.getD i (fun _ => 0)
private theorem pk2_25_25_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_24_0.cutWeight 2) i k = pk2_25_25_24_0_pointTab i k := running_eq_table_fast 25 (pk2_25_25_24_0.cutWeight 2) pk2_25_25_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_25_24_0_pointLimit_eq : pk2_25_25_24_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_24_0.cutWeight 2) (fun _ => pk2_25_25_24_0.initialMass) pk2_25_25_24_0_pointTab pk2_25_25_24_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_25_25_24_0

section Prof_pk2_25_25_8_0
def pk2_25_25_8_0 : Profile := ⟨HS282, ML594, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_25_25_8_0_seedTab (i : ℕ) : Mass := ML575.getD i (fun _ => 0)
private theorem pk2_25_25_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_8_0.cutWeight 0) i k = pk2_25_25_8_0_seedTab i k := running_eq_table_fast 25 (pk2_25_25_8_0.cutWeight 0) pk2_25_25_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_25_8_0_seedLimit_eq : pk2_25_25_8_0.seedLimit = (1646972562469526456 / 1340430525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_8_0.cutWeight 0) pk2_25_25_8_0.history pk2_25_25_8_0_seedTab pk2_25_25_8_0_seedRun]; decide +kernel
private def pk2_25_25_8_0_pointTab (i : ℕ) : Mass := ML576.getD i (fun _ => 0)
private theorem pk2_25_25_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_8_0.cutWeight 2) i k = pk2_25_25_8_0_pointTab i k := running_eq_table_fast 25 (pk2_25_25_8_0.cutWeight 2) pk2_25_25_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_25_8_0_pointLimit_eq : pk2_25_25_8_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_8_0.cutWeight 2) (fun _ => pk2_25_25_8_0.initialMass) pk2_25_25_8_0_pointTab pk2_25_25_8_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_25_25_8_0

section Prof_pk2_28_0_0_0
def pk2_28_0_0_0 : Profile := ⟨HS283, ML595, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_28_0_0_0_seedTab (i : ℕ) : Mass := ML596.getD i (fun _ => 0)
private theorem pk2_28_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_0_0_0.cutWeight 0) i k = pk2_28_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_0_0_0.cutWeight 0) pk2_28_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_0_0_0_seedLimit_eq : pk2_28_0_0_0.seedLimit = (2762848238795582867 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_0_0_0.cutWeight 0) pk2_28_0_0_0.history pk2_28_0_0_0_seedTab pk2_28_0_0_0_seedRun]; decide +kernel
private def pk2_28_0_0_0_pointTab (i : ℕ) : Mass := ML597.getD i (fun _ => 0)
private theorem pk2_28_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_0_0_0.cutWeight 2) i k = pk2_28_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_0_0_0.cutWeight 2) pk2_28_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_0_0_0_pointLimit_eq : pk2_28_0_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_0_0_0.cutWeight 2) (fun _ => pk2_28_0_0_0.initialMass) pk2_28_0_0_0_pointTab pk2_28_0_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_28_0_0_0

section Prof_pk2_28_12_0_0
def pk2_28_12_0_0 : Profile := ⟨HS284, ML598, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_28_12_0_0_seedTab (i : ℕ) : Mass := ML599.getD i (fun _ => 0)
private theorem pk2_28_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_0_0.cutWeight 0) i k = pk2_28_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_12_0_0.cutWeight 0) pk2_28_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_12_0_0_seedLimit_eq : pk2_28_12_0_0.seedLimit = (4099395489687642454 / 3761123625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_0_0.cutWeight 0) pk2_28_12_0_0.history pk2_28_12_0_0_seedTab pk2_28_12_0_0_seedRun]; decide +kernel
private def pk2_28_12_0_0_pointTab (i : ℕ) : Mass := ML600.getD i (fun _ => 0)
private theorem pk2_28_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_0_0.cutWeight 2) i k = pk2_28_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_12_0_0.cutWeight 2) pk2_28_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_12_0_0_pointLimit_eq : pk2_28_12_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_0_0.cutWeight 2) (fun _ => pk2_28_12_0_0.initialMass) pk2_28_12_0_0_pointTab pk2_28_12_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_28_12_0_0

section Prof_pk2_28_12_12_0
def pk2_28_12_12_0 : Profile := ⟨HS285, ML601, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_28_12_12_0_seedTab (i : ℕ) : Mass := ML602.getD i (fun _ => 0)
private theorem pk2_28_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_12_0.cutWeight 0) i k = pk2_28_12_12_0_seedTab i k := running_eq_table_fast 25 (pk2_28_12_12_0.cutWeight 0) pk2_28_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_12_12_0_seedLimit_eq : pk2_28_12_12_0.seedLimit = (316844417303297342 / 322382025 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_12_0.cutWeight 0) pk2_28_12_12_0.history pk2_28_12_12_0_seedTab pk2_28_12_12_0_seedRun]; decide +kernel
private def pk2_28_12_12_0_pointTab (i : ℕ) : Mass := ML603.getD i (fun _ => 0)
private theorem pk2_28_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_12_0.cutWeight 2) i k = pk2_28_12_12_0_pointTab i k := running_eq_table_fast 25 (pk2_28_12_12_0.cutWeight 2) pk2_28_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_12_12_0_pointLimit_eq : pk2_28_12_12_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_12_0.cutWeight 2) (fun _ => pk2_28_12_12_0.initialMass) pk2_28_12_12_0_pointTab pk2_28_12_12_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_28_12_12_0

section Prof_pk2_28_16_0_0
def pk2_28_16_0_0 : Profile := ⟨HS286, ML604, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_28_16_0_0_seedTab (i : ℕ) : Mass := ML605.getD i (fun _ => 0)
private theorem pk2_28_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_16_0_0.cutWeight 0) i k = pk2_28_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_16_0_0.cutWeight 0) pk2_28_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_16_0_0_seedLimit_eq : pk2_28_16_0_0.seedLimit = (2762848238795582867 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_16_0_0.cutWeight 0) pk2_28_16_0_0.history pk2_28_16_0_0_seedTab pk2_28_16_0_0_seedRun]; decide +kernel
private def pk2_28_16_0_0_pointTab (i : ℕ) : Mass := ML606.getD i (fun _ => 0)
private theorem pk2_28_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_16_0_0.cutWeight 2) i k = pk2_28_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_16_0_0.cutWeight 2) pk2_28_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_16_0_0_pointLimit_eq : pk2_28_16_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_16_0_0.cutWeight 2) (fun _ => pk2_28_16_0_0.initialMass) pk2_28_16_0_0_pointTab pk2_28_16_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_28_16_0_0

section Prof_pk2_28_20_20_0
def pk2_28_20_20_0 : Profile := ⟨HS287, ML607, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_28_20_20_0_seedTab (i : ℕ) : Mass := ML608.getD i (fun _ => 0)
private theorem pk2_28_20_20_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_20_0.cutWeight 0) i k = pk2_28_20_20_0_seedTab i k := running_eq_table_fast 25 (pk2_28_20_20_0.cutWeight 0) pk2_28_20_20_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_20_20_0_seedLimit_eq : pk2_28_20_20_0.seedLimit = (479341831836777244 / 465662925 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_20_0.cutWeight 0) pk2_28_20_20_0.history pk2_28_20_20_0_seedTab pk2_28_20_20_0_seedRun]; decide +kernel
private def pk2_28_20_20_0_pointTab (i : ℕ) : Mass := ML609.getD i (fun _ => 0)
private theorem pk2_28_20_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_20_0.cutWeight 2) i k = pk2_28_20_20_0_pointTab i k := running_eq_table_fast 25 (pk2_28_20_20_0.cutWeight 2) pk2_28_20_20_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_20_20_0_pointLimit_eq : pk2_28_20_20_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_20_0.cutWeight 2) (fun _ => pk2_28_20_20_0.initialMass) pk2_28_20_20_0_pointTab pk2_28_20_20_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_28_20_20_0

section Prof_pk2_28_20_4_0
def pk2_28_20_4_0 : Profile := ⟨HS288, ML610, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_28_20_4_0_seedTab (i : ℕ) : Mass := ML611.getD i (fun _ => 0)
private theorem pk2_28_20_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_4_0.cutWeight 0) i k = pk2_28_20_4_0_seedTab i k := running_eq_table_fast 25 (pk2_28_20_4_0.cutWeight 0) pk2_28_20_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_20_4_0_seedLimit_eq : pk2_28_20_4_0.seedLimit = (479341831836777244 / 465662925 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_4_0.cutWeight 0) pk2_28_20_4_0.history pk2_28_20_4_0_seedTab pk2_28_20_4_0_seedRun]; decide +kernel
private def pk2_28_20_4_0_pointTab (i : ℕ) : Mass := ML612.getD i (fun _ => 0)
private theorem pk2_28_20_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_4_0.cutWeight 2) i k = pk2_28_20_4_0_pointTab i k := running_eq_table_fast 25 (pk2_28_20_4_0.cutWeight 2) pk2_28_20_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_20_4_0_pointLimit_eq : pk2_28_20_4_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_4_0.cutWeight 2) (fun _ => pk2_28_20_4_0.initialMass) pk2_28_20_4_0_pointTab pk2_28_20_4_0_pointRun]; decide +kernel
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
theorem pk2_28_24_0_0_seedLimit_eq : pk2_28_24_0_0.seedLimit = (56909226537045374707 / 48894607125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_0_0.cutWeight 0) pk2_28_24_0_0.history pk2_28_24_0_0_seedTab pk2_28_24_0_0_seedRun]; decide +kernel
private def pk2_28_24_0_0_pointTab (i : ℕ) : Mass := ML615.getD i (fun _ => 0)
private theorem pk2_28_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_0_0.cutWeight 2) i k = pk2_28_24_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_24_0_0.cutWeight 2) pk2_28_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_24_0_0_pointLimit_eq : pk2_28_24_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_0_0.cutWeight 2) (fun _ => pk2_28_24_0_0.initialMass) pk2_28_24_0_0_pointTab pk2_28_24_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_28_24_0_0

section Prof_pk2_28_24_24_0
def pk2_28_24_24_0 : Profile := ⟨HS290, ML616, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_28_24_24_0_seedTab (i : ℕ) : Mass := ML617.getD i (fun _ => 0)
private theorem pk2_28_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_24_0.cutWeight 0) i k = pk2_28_24_24_0_seedTab i k := running_eq_table_fast 25 (pk2_28_24_24_0.cutWeight 0) pk2_28_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_24_24_0_seedLimit_eq : pk2_28_24_24_0.seedLimit = (7954532607683882351 / 6984943875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_24_0.cutWeight 0) pk2_28_24_24_0.history pk2_28_24_24_0_seedTab pk2_28_24_24_0_seedRun]; decide +kernel
private def pk2_28_24_24_0_pointTab (i : ℕ) : Mass := ML618.getD i (fun _ => 0)
private theorem pk2_28_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_24_0.cutWeight 2) i k = pk2_28_24_24_0_pointTab i k := running_eq_table_fast 25 (pk2_28_24_24_0.cutWeight 2) pk2_28_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_24_24_0_pointLimit_eq : pk2_28_24_24_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_24_0.cutWeight 2) (fun _ => pk2_28_24_24_0.initialMass) pk2_28_24_24_0_pointTab pk2_28_24_24_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_28_24_24_0

section Prof_pk2_28_24_8_0
def pk2_28_24_8_0 : Profile := ⟨HS291, ML619, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_28_24_8_0_seedTab (i : ℕ) : Mass := ML620.getD i (fun _ => 0)
private theorem pk2_28_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_8_0.cutWeight 0) i k = pk2_28_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_28_24_8_0.cutWeight 0) pk2_28_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_24_8_0_seedLimit_eq : pk2_28_24_8_0.seedLimit = (23864034455547947053 / 20954831625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_8_0.cutWeight 0) pk2_28_24_8_0.history pk2_28_24_8_0_seedTab pk2_28_24_8_0_seedRun]; decide +kernel
private def pk2_28_24_8_0_pointTab (i : ℕ) : Mass := ML621.getD i (fun _ => 0)
private theorem pk2_28_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_8_0.cutWeight 2) i k = pk2_28_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_28_24_8_0.cutWeight 2) pk2_28_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_24_8_0_pointLimit_eq : pk2_28_24_8_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_8_0.cutWeight 2) (fun _ => pk2_28_24_8_0.initialMass) pk2_28_24_8_0_pointTab pk2_28_24_8_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_28_24_8_0

section Prof_pk2_28_28_12_0
def pk2_28_28_12_0 : Profile := ⟨HS292, ML622, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_28_28_12_0_seedTab (i : ℕ) : Mass := ML623.getD i (fun _ => 0)
private theorem pk2_28_28_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_12_0.cutWeight 0) i k = pk2_28_28_12_0_seedTab i k := running_eq_table_fast 25 (pk2_28_28_12_0.cutWeight 0) pk2_28_28_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_28_12_0_seedLimit_eq : pk2_28_28_12_0.seedLimit = (45206115909983906 / 46054575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_12_0.cutWeight 0) pk2_28_28_12_0.history pk2_28_28_12_0_seedTab pk2_28_28_12_0_seedRun]; decide +kernel
private def pk2_28_28_12_0_pointTab (i : ℕ) : Mass := ML624.getD i (fun _ => 0)
private theorem pk2_28_28_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_12_0.cutWeight 2) i k = pk2_28_28_12_0_pointTab i k := running_eq_table_fast 25 (pk2_28_28_12_0.cutWeight 2) pk2_28_28_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_28_12_0_pointLimit_eq : pk2_28_28_12_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_12_0.cutWeight 2) (fun _ => pk2_28_28_12_0.initialMass) pk2_28_28_12_0_pointTab pk2_28_28_12_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_28_28_12_0

section Prof_pk2_28_28_24_0
def pk2_28_28_24_0 : Profile := ⟨HS293, ML625, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_28_28_24_0_seedTab (i : ℕ) : Mass := ML626.getD i (fun _ => 0)
private theorem pk2_28_28_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_24_0.cutWeight 0) i k = pk2_28_28_24_0_seedTab i k := running_eq_table_fast 25 (pk2_28_28_24_0.cutWeight 0) pk2_28_28_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_28_24_0_seedLimit_eq : pk2_28_28_24_0.seedLimit = (572138934974518172 / 537303375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_24_0.cutWeight 0) pk2_28_28_24_0.history pk2_28_28_24_0_seedTab pk2_28_28_24_0_seedRun]; decide +kernel
private def pk2_28_28_24_0_pointTab (i : ℕ) : Mass := ML627.getD i (fun _ => 0)
private theorem pk2_28_28_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_24_0.cutWeight 2) i k = pk2_28_28_24_0_pointTab i k := running_eq_table_fast 25 (pk2_28_28_24_0.cutWeight 2) pk2_28_28_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_28_24_0_pointLimit_eq : pk2_28_28_24_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_24_0.cutWeight 2) (fun _ => pk2_28_28_24_0.initialMass) pk2_28_28_24_0_pointTab pk2_28_28_24_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_28_28_24_0

section Prof_pk2_28_28_28_0
def pk2_28_28_28_0 : Profile := ⟨HS294, ML628, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_28_28_28_0_seedTab (i : ℕ) : Mass := ML629.getD i (fun _ => 0)
private theorem pk2_28_28_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_28_0.cutWeight 0) i k = pk2_28_28_28_0_seedTab i k := running_eq_table_fast 25 (pk2_28_28_28_0.cutWeight 0) pk2_28_28_28_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_28_28_0_seedLimit_eq : pk2_28_28_28_0.seedLimit = (15068385426041302 / 15351525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_28_0.cutWeight 0) pk2_28_28_28_0.history pk2_28_28_28_0_seedTab pk2_28_28_28_0_seedRun]; decide +kernel
private def pk2_28_28_28_0_pointTab (i : ℕ) : Mass := ML630.getD i (fun _ => 0)
private theorem pk2_28_28_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_28_0.cutWeight 2) i k = pk2_28_28_28_0_pointTab i k := running_eq_table_fast 25 (pk2_28_28_28_0.cutWeight 2) pk2_28_28_28_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_28_28_0_pointLimit_eq : pk2_28_28_28_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_28_0.cutWeight 2) (fun _ => pk2_28_28_28_0.initialMass) pk2_28_28_28_0_pointTab pk2_28_28_28_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_28_28_28_0

section Prof_pk2_28_8_0_0
def pk2_28_8_0_0 : Profile := ⟨HS295, ML631, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_28_8_0_0_seedTab (i : ℕ) : Mass := ML632.getD i (fun _ => 0)
private theorem pk2_28_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_0_0.cutWeight 0) i k = pk2_28_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_8_0_0.cutWeight 0) pk2_28_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_8_0_0_seedLimit_eq : pk2_28_8_0_0.seedLimit = (56909226537045374707 / 48894607125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_0_0.cutWeight 0) pk2_28_8_0_0.history pk2_28_8_0_0_seedTab pk2_28_8_0_0_seedRun]; decide +kernel
private def pk2_28_8_0_0_pointTab (i : ℕ) : Mass := ML633.getD i (fun _ => 0)
private theorem pk2_28_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_0_0.cutWeight 2) i k = pk2_28_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_8_0_0.cutWeight 2) pk2_28_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_8_0_0_pointLimit_eq : pk2_28_8_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_0_0.cutWeight 2) (fun _ => pk2_28_8_0_0.initialMass) pk2_28_8_0_0_pointTab pk2_28_8_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_28_8_0_0

section Prof_pk2_28_8_8_0
def pk2_28_8_8_0 : Profile := ⟨HS296, ML634, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_28_8_8_0_seedTab (i : ℕ) : Mass := ML635.getD i (fun _ => 0)
private theorem pk2_28_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_8_0.cutWeight 0) i k = pk2_28_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_28_8_8_0.cutWeight 0) pk2_28_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_8_8_0_seedLimit_eq : pk2_28_8_8_0.seedLimit = (23890138841219597053 / 20954831625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_8_0.cutWeight 0) pk2_28_8_8_0.history pk2_28_8_8_0_seedTab pk2_28_8_8_0_seedRun]; decide +kernel
private def pk2_28_8_8_0_pointTab (i : ℕ) : Mass := ML636.getD i (fun _ => 0)
private theorem pk2_28_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_8_0.cutWeight 2) i k = pk2_28_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_28_8_8_0.cutWeight 2) pk2_28_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_8_8_0_pointLimit_eq : pk2_28_8_8_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_8_0.cutWeight 2) (fun _ => pk2_28_8_8_0.initialMass) pk2_28_8_8_0_pointTab pk2_28_8_8_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_28_8_8_0

section Prof_pk2_29_0_0_0
def pk2_29_0_0_0 : Profile := ⟨HS297, ML637, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_0_0_0_seedTab (i : ℕ) : Mass := ML596.getD i (fun _ => 0)
private theorem pk2_29_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_0_0_0.cutWeight 0) i k = pk2_29_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_0_0_0.cutWeight 0) pk2_29_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_0_0_0_seedLimit_eq : pk2_29_0_0_0.seedLimit = (2737744937244118367 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_0_0_0.cutWeight 0) pk2_29_0_0_0.history pk2_29_0_0_0_seedTab pk2_29_0_0_0_seedRun]; decide +kernel
private def pk2_29_0_0_0_pointTab (i : ℕ) : Mass := ML597.getD i (fun _ => 0)
private theorem pk2_29_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_0_0_0.cutWeight 2) i k = pk2_29_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_0_0_0.cutWeight 2) pk2_29_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_0_0_0_pointLimit_eq : pk2_29_0_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_0_0_0.cutWeight 2) (fun _ => pk2_29_0_0_0.initialMass) pk2_29_0_0_0_pointTab pk2_29_0_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_0_0_0

section Prof_pk2_29_12_0_0
def pk2_29_12_0_0 : Profile := ⟨HS298, ML638, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_12_0_0_seedTab (i : ℕ) : Mass := ML599.getD i (fun _ => 0)
private theorem pk2_29_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_0_0.cutWeight 0) i k = pk2_29_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_12_0_0.cutWeight 0) pk2_29_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_12_0_0_seedLimit_eq : pk2_29_12_0_0.seedLimit = (4058844002566045954 / 3761123625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_0_0.cutWeight 0) pk2_29_12_0_0.history pk2_29_12_0_0_seedTab pk2_29_12_0_0_seedRun]; decide +kernel
private def pk2_29_12_0_0_pointTab (i : ℕ) : Mass := ML600.getD i (fun _ => 0)
private theorem pk2_29_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_0_0.cutWeight 2) i k = pk2_29_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_12_0_0.cutWeight 2) pk2_29_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_12_0_0_pointLimit_eq : pk2_29_12_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_0_0.cutWeight 2) (fun _ => pk2_29_12_0_0.initialMass) pk2_29_12_0_0_pointTab pk2_29_12_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_12_0_0

section Prof_pk2_29_12_4_0
def pk2_29_12_4_0 : Profile := ⟨HS299, ML639, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_12_4_0_seedTab (i : ℕ) : Mass := ML640.getD i (fun _ => 0)
private theorem pk2_29_12_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_4_0.cutWeight 0) i k = pk2_29_12_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_12_4_0.cutWeight 0) pk2_29_12_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_12_4_0_seedLimit_eq : pk2_29_12_4_0.seedLimit = (749125177424907548 / 752224725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_4_0.cutWeight 0) pk2_29_12_4_0.history pk2_29_12_4_0_seedTab pk2_29_12_4_0_seedRun]; decide +kernel
private def pk2_29_12_4_0_pointTab (i : ℕ) : Mass := ML641.getD i (fun _ => 0)
private theorem pk2_29_12_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_4_0.cutWeight 2) i k = pk2_29_12_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_12_4_0.cutWeight 2) pk2_29_12_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_12_4_0_pointLimit_eq : pk2_29_12_4_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_4_0.cutWeight 2) (fun _ => pk2_29_12_4_0.initialMass) pk2_29_12_4_0_pointTab pk2_29_12_4_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_12_4_0

section Prof_pk2_29_12_8_0
def pk2_29_12_8_0 : Profile := ⟨HS300, ML642, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_12_8_0_seedTab (i : ℕ) : Mass := ML643.getD i (fun _ => 0)
private theorem pk2_29_12_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_8_0.cutWeight 0) i k = pk2_29_12_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_12_8_0.cutWeight 0) pk2_29_12_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_12_8_0_seedLimit_eq : pk2_29_12_8_0.seedLimit = (1701079212939306016 / 1611910125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_8_0.cutWeight 0) pk2_29_12_8_0.history pk2_29_12_8_0_seedTab pk2_29_12_8_0_seedRun]; decide +kernel
private def pk2_29_12_8_0_pointTab (i : ℕ) : Mass := ML644.getD i (fun _ => 0)
private theorem pk2_29_12_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_8_0.cutWeight 2) i k = pk2_29_12_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_12_8_0.cutWeight 2) pk2_29_12_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_12_8_0_pointLimit_eq : pk2_29_12_8_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_8_0.cutWeight 2) (fun _ => pk2_29_12_8_0.initialMass) pk2_29_12_8_0_pointTab pk2_29_12_8_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_12_8_0

section Prof_pk2_29_13_12_0
def pk2_29_13_12_0 : Profile := ⟨HS301, ML645, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_13_12_0_seedTab (i : ℕ) : Mass := ML602.getD i (fun _ => 0)
private theorem pk2_29_13_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_12_0.cutWeight 0) i k = pk2_29_13_12_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_12_0.cutWeight 0) pk2_29_13_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_12_0_seedLimit_eq : pk2_29_13_12_0.seedLimit = (310570765092661742 / 322382025 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_12_0.cutWeight 0) pk2_29_13_12_0.history pk2_29_13_12_0_seedTab pk2_29_13_12_0_seedRun]; decide +kernel
private def pk2_29_13_12_0_pointTab (i : ℕ) : Mass := ML603.getD i (fun _ => 0)
private theorem pk2_29_13_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_12_0.cutWeight 2) i k = pk2_29_13_12_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_12_0.cutWeight 2) pk2_29_13_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_12_0_pointLimit_eq : pk2_29_13_12_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_12_0.cutWeight 2) (fun _ => pk2_29_13_12_0.initialMass) pk2_29_13_12_0_pointTab pk2_29_13_12_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_13_12_0

section Prof_pk2_29_13_13_0
def pk2_29_13_13_0 : Profile := ⟨HS302, ML646, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_13_13_0_seedTab (i : ℕ) : Mass := ML602.getD i (fun _ => 0)
private theorem pk2_29_13_13_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_13_0.cutWeight 0) i k = pk2_29_13_13_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_13_0.cutWeight 0) pk2_29_13_13_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_13_0_seedLimit_eq : pk2_29_13_13_0.seedLimit = (308655885498679142 / 322382025 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_13_0.cutWeight 0) pk2_29_13_13_0.history pk2_29_13_13_0_seedTab pk2_29_13_13_0_seedRun]; decide +kernel
private def pk2_29_13_13_0_pointTab (i : ℕ) : Mass := ML603.getD i (fun _ => 0)
private theorem pk2_29_13_13_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_13_0.cutWeight 2) i k = pk2_29_13_13_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_13_0.cutWeight 2) pk2_29_13_13_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_13_0_pointLimit_eq : pk2_29_13_13_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_13_0.cutWeight 2) (fun _ => pk2_29_13_13_0.initialMass) pk2_29_13_13_0_pointTab pk2_29_13_13_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_13_13_0

section Prof_pk2_29_13_5_0
def pk2_29_13_5_0 : Profile := ⟨HS303, ML647, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_13_5_0_seedTab (i : ℕ) : Mass := ML640.getD i (fun _ => 0)
private theorem pk2_29_13_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_5_0.cutWeight 0) i k = pk2_29_13_5_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_5_0.cutWeight 0) pk2_29_13_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_5_0_seedLimit_eq : pk2_29_13_5_0.seedLimit = (738128900638451048 / 752224725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_5_0.cutWeight 0) pk2_29_13_5_0.history pk2_29_13_5_0_seedTab pk2_29_13_5_0_seedRun]; decide +kernel
private def pk2_29_13_5_0_pointTab (i : ℕ) : Mass := ML641.getD i (fun _ => 0)
private theorem pk2_29_13_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_5_0.cutWeight 2) i k = pk2_29_13_5_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_5_0.cutWeight 2) pk2_29_13_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_5_0_pointLimit_eq : pk2_29_13_5_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_5_0.cutWeight 2) (fun _ => pk2_29_13_5_0.initialMass) pk2_29_13_5_0_pointTab pk2_29_13_5_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_13_5_0

section Prof_pk2_29_13_8_0
def pk2_29_13_8_0 : Profile := ⟨HS304, ML648, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_13_8_0_seedTab (i : ℕ) : Mass := ML643.getD i (fun _ => 0)
private theorem pk2_29_13_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_8_0.cutWeight 0) i k = pk2_29_13_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_13_8_0.cutWeight 0) pk2_29_13_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_13_8_0_seedLimit_eq : pk2_29_13_8_0.seedLimit = (1687090160652526516 / 1611910125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_8_0.cutWeight 0) pk2_29_13_8_0.history pk2_29_13_8_0_seedTab pk2_29_13_8_0_seedRun]; decide +kernel
private def pk2_29_13_8_0_pointTab (i : ℕ) : Mass := ML644.getD i (fun _ => 0)
private theorem pk2_29_13_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_13_8_0.cutWeight 2) i k = pk2_29_13_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_13_8_0.cutWeight 2) pk2_29_13_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_13_8_0_pointLimit_eq : pk2_29_13_8_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_13_8_0.cutWeight 2) (fun _ => pk2_29_13_8_0.initialMass) pk2_29_13_8_0_pointTab pk2_29_13_8_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_13_8_0

section Prof_pk2_29_16_0_0
def pk2_29_16_0_0 : Profile := ⟨HS305, ML649, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_16_0_0_seedTab (i : ℕ) : Mass := ML605.getD i (fun _ => 0)
private theorem pk2_29_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_0_0.cutWeight 0) i k = pk2_29_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_16_0_0.cutWeight 0) pk2_29_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_16_0_0_seedLimit_eq : pk2_29_16_0_0.seedLimit = (2737744937244118367 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_0_0.cutWeight 0) pk2_29_16_0_0.history pk2_29_16_0_0_seedTab pk2_29_16_0_0_seedRun]; decide +kernel
private def pk2_29_16_0_0_pointTab (i : ℕ) : Mass := ML606.getD i (fun _ => 0)
private theorem pk2_29_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_0_0.cutWeight 2) i k = pk2_29_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_16_0_0.cutWeight 2) pk2_29_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_16_0_0_pointLimit_eq : pk2_29_16_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_0_0.cutWeight 2) (fun _ => pk2_29_16_0_0.initialMass) pk2_29_16_0_0_pointTab pk2_29_16_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_16_0_0

section Prof_pk2_29_16_16_0
def pk2_29_16_16_0 : Profile := ⟨HS306, ML650, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_16_16_0_seedTab (i : ℕ) : Mass := ML651.getD i (fun _ => 0)
private theorem pk2_29_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_16_0.cutWeight 0) i k = pk2_29_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_16_16_0.cutWeight 0) pk2_29_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_16_16_0_seedLimit_eq : pk2_29_16_16_0.seedLimit = (2737744937244118367 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_16_0.cutWeight 0) pk2_29_16_16_0.history pk2_29_16_16_0_seedTab pk2_29_16_16_0_seedRun]; decide +kernel
private def pk2_29_16_16_0_pointTab (i : ℕ) : Mass := ML652.getD i (fun _ => 0)
private theorem pk2_29_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_16_16_0.cutWeight 2) i k = pk2_29_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_16_16_0.cutWeight 2) pk2_29_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_16_16_0_pointLimit_eq : pk2_29_16_16_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_16_16_0.cutWeight 2) (fun _ => pk2_29_16_16_0.initialMass) pk2_29_16_16_0_pointTab pk2_29_16_16_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_16_16_0

section Prof_pk2_29_17_0_0
def pk2_29_17_0_0 : Profile := ⟨HS307, ML653, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_17_0_0_seedTab (i : ℕ) : Mass := ML605.getD i (fun _ => 0)
private theorem pk2_29_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_0_0.cutWeight 0) i k = pk2_29_17_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_17_0_0.cutWeight 0) pk2_29_17_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_17_0_0_seedLimit_eq : pk2_29_17_0_0.seedLimit = (2717538528385436867 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_0_0.cutWeight 0) pk2_29_17_0_0.history pk2_29_17_0_0_seedTab pk2_29_17_0_0_seedRun]; decide +kernel
private def pk2_29_17_0_0_pointTab (i : ℕ) : Mass := ML606.getD i (fun _ => 0)
private theorem pk2_29_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_0_0.cutWeight 2) i k = pk2_29_17_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_17_0_0.cutWeight 2) pk2_29_17_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_17_0_0_pointLimit_eq : pk2_29_17_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_0_0.cutWeight 2) (fun _ => pk2_29_17_0_0.initialMass) pk2_29_17_0_0_pointTab pk2_29_17_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_17_0_0

section Prof_pk2_29_17_16_0
def pk2_29_17_16_0 : Profile := ⟨HS308, ML654, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_17_16_0_seedTab (i : ℕ) : Mass := ML651.getD i (fun _ => 0)
private theorem pk2_29_17_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_16_0.cutWeight 0) i k = pk2_29_17_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_17_16_0.cutWeight 0) pk2_29_17_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_17_16_0_seedLimit_eq : pk2_29_17_16_0.seedLimit = (2717538528385436867 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_16_0.cutWeight 0) pk2_29_17_16_0.history pk2_29_17_16_0_seedTab pk2_29_17_16_0_seedRun]; decide +kernel
private def pk2_29_17_16_0_pointTab (i : ℕ) : Mass := ML652.getD i (fun _ => 0)
private theorem pk2_29_17_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_16_0.cutWeight 2) i k = pk2_29_17_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_17_16_0.cutWeight 2) pk2_29_17_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_17_16_0_pointLimit_eq : pk2_29_17_16_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_16_0.cutWeight 2) (fun _ => pk2_29_17_16_0.initialMass) pk2_29_17_16_0_pointTab pk2_29_17_16_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_17_16_0

section Prof_pk2_29_17_1_0
def pk2_29_17_1_0 : Profile := ⟨HS309, ML655, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_17_1_0_seedTab (i : ℕ) : Mass := ML605.getD i (fun _ => 0)
private theorem pk2_29_17_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_1_0.cutWeight 0) i k = pk2_29_17_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_17_1_0.cutWeight 0) pk2_29_17_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_17_1_0_seedLimit_eq : pk2_29_17_1_0.seedLimit = (2703708842428895867 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_1_0.cutWeight 0) pk2_29_17_1_0.history pk2_29_17_1_0_seedTab pk2_29_17_1_0_seedRun]; decide +kernel
private def pk2_29_17_1_0_pointTab (i : ℕ) : Mass := ML606.getD i (fun _ => 0)
private theorem pk2_29_17_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_17_1_0.cutWeight 2) i k = pk2_29_17_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_17_1_0.cutWeight 2) pk2_29_17_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_17_1_0_pointLimit_eq : pk2_29_17_1_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_17_1_0.cutWeight 2) (fun _ => pk2_29_17_1_0.initialMass) pk2_29_17_1_0_pointTab pk2_29_17_1_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_17_1_0

section Prof_pk2_29_1_0_0
def pk2_29_1_0_0 : Profile := ⟨HS310, ML656, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_1_0_0_seedTab (i : ℕ) : Mass := ML596.getD i (fun _ => 0)
private theorem pk2_29_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_0_0.cutWeight 0) i k = pk2_29_1_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_1_0_0.cutWeight 0) pk2_29_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_1_0_0_seedLimit_eq : pk2_29_1_0_0.seedLimit = (2717538528385436867 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_0_0.cutWeight 0) pk2_29_1_0_0.history pk2_29_1_0_0_seedTab pk2_29_1_0_0_seedRun]; decide +kernel
private def pk2_29_1_0_0_pointTab (i : ℕ) : Mass := ML597.getD i (fun _ => 0)
private theorem pk2_29_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_0_0.cutWeight 2) i k = pk2_29_1_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_1_0_0.cutWeight 2) pk2_29_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_1_0_0_pointLimit_eq : pk2_29_1_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_0_0.cutWeight 2) (fun _ => pk2_29_1_0_0.initialMass) pk2_29_1_0_0_pointTab pk2_29_1_0_0_pointRun]; decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1440250428427,172101585357,4867354666,75689973],
![0,0,0,0],
![0,0,0,0],
![0,0,0,3072728523],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,282861505137,63318637633,0],
![3365825275294,0,0,0],
![39000731335537,0,0,0],
![0,1143568845401,58553001114,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1152007417293,102864456745,22326698056,518183516]
  | some i => match i.val with
    | 1 => ![448961392689,127732043917,17817507358,402054099]
    | 3 => ![414257573091,117968275603,20026808505,437450629]
    | 4 => ![414257573091,127732043917,17817507358,437450629]
    | 5 => ![1000601797436,98093566935,17937103065,600842089]
    | 7 => ![1081087536176,100380552683,18631517281,552611310]
    | 9 => ![982968506630,97592030451,18643456664,611408951]
    | 10 => ![1081214362461,100384151999,18633703801,552534608]
    | 12 => ![948797538184,97592030451,18046256252,635558236]
    | 13 => ![1112738033940,101482515991,20134576775,537133221]
    | 15 => ![2223402228011,98748657435,17817507358,587023127]
    | 16 => ![3209320309318,153904190550,37916696186,361401685]
    | 17 => ![1885968777780,99060415276,17830980249,586453317]
    | 18 => ![1762456184089,105049223314,20998682282,491202131]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127710634220,17813551247,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 140003027, 140003027, 116909744, 63859711, 63859711, 63859711, 140003027, 63859711, 63859711, 63859711, 140003027, 63859711, 52230518, 95541006, 95541011, 132401847, 160586905],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 2774980, 2774980, 3356067, 6312800, 6312800, 6312800, 2774980, 6312800, 6312800, 6312800, 2774980, 6312800, 7758929, 4150483, 4150482, 2941942, 2395265]⟩,
⟨67524,117948442827,20022495575,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 153638069, 153638069, 128295707, 62812913, 62812913, 62812913, 153638069, 62812913, 62812913, 62812913, 153638069, 62812913, 51374348, 95541006, 97995318, 132298554, 160586905],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 2511011, 2511011, 3037196, 6420293, 6420293, 6420293, 2511011, 6420293, 6420293, 6420293, 2511011, 6420293, 7893861, 4150483, 4046707, 2944211, 2395265]⟩,
⟨67524,127710634220,17813551247,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 140003027, 140003027, 116909744, 62812913, 62812913, 62812913, 140003027, 62812913, 62812913, 62812913, 140003027, 62812913, 51374348, 95541006, 95541011, 132298554, 160586905],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 2774980, 2774980, 3356067, 6420293, 6420293, 6420293, 2774980, 6420293, 6420293, 6420293, 2774980, 6420293, 7893861, 4150483, 4150482, 2944211, 2395265]⟩,
⟨52162,98076944071,17933184105,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 140741131, 140741131, 117526099, 73625259, 73625259, 73625259, 140741131, 73625259, 73625259, 73625259, 140741131, 69938771, 60217708, 95673865, 95673869, 133365465, 160719764],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 2758768, 2758768, 3338805, 5448009, 5448009, 5448009, 2758768, 5448009, 5448009, 5448009, 2758768, 5741542, 6706262, 4144865, 4144865, 2920776, 2393052]⟩,
⟨53724,100363560454,18627481989,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 145026814, 145026814, 121104865, 76053011, 76053011, 76053011, 145026814, 76053011, 76053011, 76053011, 145026814, 72068466, 62203353, 96445288, 96445292, 133605024, 161480706],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 2664632, 2664632, 3238580, 5268176, 5268176, 5268176, 2664632, 5268176, 5268176, 5268176, 2664632, 5571967, 6482887, 4112247, 4112247, 2915514, 2380377]⟩,
⟨51492,97575488589,18639426593,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 145100501, 145100501, 121166397, 73093374, 73093374, 73093374, 145100501, 73093374, 73093374, 73093374, 145100501, 72105083, 59782682, 95541006, 96458556, 133312981, 161280909],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 2663013, 2663013, 3236856, 5490360, 5490360, 5490360, 2663013, 5490360, 5490360, 5490360, 2663013, 5569052, 6756428, 4150483, 4111686, 2921928, 2383705]⟩,
⟨54930,100367159189,18629670871,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 145040310, 145040310, 121116135, 76056838, 76056838, 76056838, 145040310, 76056838, 76056838, 76056838, 145040310, 72075173, 62206483, 96447717, 96447721, 133605401, 161480964],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 2664335, 2664335, 3238264, 5267911, 5267911, 5267911, 2664335, 5267911, 5267911, 5267911, 2664335, 5571433, 6482566, 4112144, 4112144, 2915505, 2380372]⟩,
⟨51440,97575488589,18042315285,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 141414787, 141414787, 118088636, 72062649, 72062649, 72062649, 141414787, 72062649, 72062649, 72062649, 141414787, 70273532, 58939657, 95541006, 95795127, 133211274, 160841022],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 2743971, 2743971, 3323051, 5572430, 5572430, 5572430, 2743971, 5572430, 5572430, 5572430, 2743971, 5714887, 6853643, 4150483, 4139738, 2924162, 2391032]⟩,
⟨59598,101465345786,20130262871,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 154303175, 154303175, 128851104, 77007709, 77007709, 77007709, 154303175, 77007709, 77007709, 77007709, 154303175, 76678191, 62984196, 98115033, 98115037, 133699229, 161545155],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 2499932, 2499932, 3021641, 5202120, 5202120, 5202120, 2499932, 5202120, 5202120, 5202120, 2499932, 5224920, 6402704, 4041645, 4041645, 2913444, 2379303]⟩,
⟨49350,98731928769,17813619644,0,0,0,0,[108879325, 108879325, 108879325, 108879325, 108879325, 108879325, 108879325, 108879325, 140003027, 140003027, 116909744, 74362185, 74362185, 74362185, 140003027, 74362185, 74362185, 74362185, 140003027, 69571983, 90385140, 95541006, 95541011, 137005027, 160586905],[3623590, 3623590, 3623590, 3623590, 3623590, 3623590, 3623590, 3623590, 2774980, 2774980, 3356067, 5389333, 5389333, 5389333, 2774980, 5389333, 5389333, 5389333, 2774980, 5773954, 4404013, 4150483, 4150482, 2840832, 2395265]⟩,
⟨29424,153878553857,37909648100,0,0,0,0,[202924353, 234008619, 234008619, 202924353, 234008619, 170456466, 234008619, 202924353, 202924353, 250671240, 170456466, 140248496, 140248496, 140248496, 170456466, 140248496, 140248496, 140248496, 170456466, 131214083, 114708499, 117869144, 117869149, 139939529, 165814359],[1838628, 1582588, 1582588, 1838628, 1582588, 2230868, 1582588, 1838628, 1838628, 1445339, 2230868, 2769588, 2769588, 2769588, 2230868, 2769588, 2769588, 2769588, 2230868, 2968031, 3420862, 3329198, 3329198, 2776375, 2308191]⟩,
⟨50208,99043636258,17827083036,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 140086178, 140086178, 116979180, 74406351, 74406351, 74406351, 140086178, 74406351, 74406351, 74406351, 140086178, 69613304, 82060393, 95555973, 95555978, 136000685, 160601872],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 2773154, 2773154, 3354122, 5385816, 5385816, 5385816, 2773154, 5385816, 5385816, 5385816, 2773154, 5770203, 4868592, 4149850, 4149849, 2862892, 2395015]⟩,
⟨47855,105031477060,20994283004,0,0,0,0,[129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 159636136, 159636136, 133304402, 84790263, 84790263, 84790263, 159636136, 84790263, 84790263, 84790263, 159636136, 79328313, 79013245, 99074965, 99074970, 135633060, 162868155],[3013727, 3013727, 3013727, 3013727, 3013727, 3013727, 3013727, 3013727, 2411102, 2411102, 2922117, 4706195, 4706195, 4706195, 2411102, 4706195, 4706195, 4706195, 2411102, 5041557, 5063357, 4001056, 4001056, 2870967, 2357266]⟩,
⟨60285,102847063347,22322003710,0,0,0,0,[122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 167832187, 167832187, 140148527, 78192221, 78192221, 78192221, 167832187, 78192221, 78192221, 78192221, 167832187, 78192221, 63953002, 100550255, 100550259, 133816111, 161625118],[3198656, 3198656, 3198656, 3198656, 3198656, 3198656, 3198656, 3198656, 2274580, 2274580, 2771784, 5120164, 5120164, 5120164, 2274580, 5120164, 5120164, 5120164, 2274580, 5120164, 6303220, 3938676, 3938676, 2910877, 2377971]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_21_20_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_20_0 lg mn ≤ 101133832534694214 := by decide +kernel
theorem cert : Cert pk2_21_20_20_0 ![5000000000000,1490000000000,0,0] 101133832534694214 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_20_0 101133832534694214 ≤ 103526574195020149 := by decide +kernel
end pk2_21_20_20_0_v

namespace pk2_21_21_17_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1309335719626,149482360642,3052352328,126699909],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1252113707],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10631222353,62805596,0],
![0,0,0,0],
![0,282896593991,63846339789,1805228711],
![3218389141501,0,0,0],
![39000731335537,0,0,0],
![0,1140637176276,58553001114,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394530589565,113758258705,19042001945,551399296]
  | some i => match i.val with
    | 1 => ![448961397712,122320522798,19042001945,402054224]
    | 3 => ![414257559885,122320547271,19042001945,437450629]
    | 4 => ![414257559885,122320547271,19042001945,437450629]
    | 5 => ![1414335620173,110056514617,19694672434,543975797]
    | 7 => ![1542158901669,112751329145,20643686202,496065291]
    | 9 => ![1388166894703,109544943959,22466368627,554321648]
    | 10 => ![1541406588759,112735472639,20633614252,496347388]
    | 12 => ![1327493622029,109544975499,22009463172,582562706]
    | 13 => ![1562269939350,113175324329,20912895563,488527471]
    | 15 => ![1800205531011,110847704375,19550304989,529911265]
    | 16 => ![2697543932585,128268600676,33817838005,424844984]
    | 17 => ![1477384613248,111385722197,19776602587,520344225]
    | 18 => ![1426083643943,110996908378,20500872064,539572438]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122299987101,19037848068,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 136358602, 136358602, 113866461, 68306938, 68306938, 68306938, 136358602, 68306938, 68306938, 68306938, 136746216, 67953576, 55867881, 95541006, 95541011, 132401847, 160586905],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 2855031, 2855031, 3450146, 5888807, 5888807, 5888807, 2855031, 5888807, 5888807, 5888807, 2846517, 5920888, 7241379, 4150483, 4150482, 2941942, 2395265]⟩,
⟨67524,122300011570,19037848068,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 136358602, 136358602, 113866461, 67260140, 67260140, 67260140, 136358602, 67260140, 67260140, 67260140, 136746216, 67260140, 55011711, 95541006, 95541011, 132298554, 160586905],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 2855031, 2855031, 3450146, 5983845, 5983845, 5983845, 2855031, 5983845, 5983845, 5983845, 2846517, 5983845, 7356220, 4150483, 4150482, 2944211, 2395265]⟩,
⟨67524,122300011570,19037848068,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 136358602, 136358602, 113866461, 67260140, 67260140, 67260140, 136358602, 67260140, 67260140, 67260140, 136746216, 67260140, 55011711, 95541006, 95541011, 132298554, 160586905],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 2855031, 2855031, 3450146, 5983845, 5983845, 5983845, 2855031, 5983845, 5983845, 5983845, 2846517, 5983845, 7356220, 4150483, 4150482, 2944211, 2395265]⟩,
⟨52162,110037959649,19690469613,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 140386658, 140386658, 117230095, 74565958, 74565958, 74565958, 140386658, 74565958, 74565958, 74565958, 140774272, 69955248, 67195071, 96111999, 96266061, 133768421, 161311955],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 2766554, 2766554, 3347095, 5373107, 5373107, 5373107, 2766554, 5373107, 5373107, 5373107, 2758040, 5740230, 5989753, 4126339, 4119825, 2911925, 2383188]⟩,
⟨53724,112732338944,20639325930,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 146243642, 146243642, 122120980, 77676882, 77676882, 77676882, 146243642, 77676882, 77676882, 77676882, 146631257, 72865774, 70348574, 97320313, 97320318, 134148876, 161852774],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 2637904, 2637904, 3210123, 5155820, 5155820, 5155820, 2637904, 5155820, 5155820, 5155820, 2629390, 5508483, 5708912, 4075248, 4075248, 2903568, 2374179]⟩,
⟨51492,109526471613,22461721127,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 157492606, 157492606, 131514444, 81366794, 81366794, 81366794, 157492606, 81366794, 81366794, 81366794, 157880220, 78455750, 66549468, 95541006, 99345131, 133690532, 161539205],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 2446806, 2446806, 2961434, 4909854, 4909854, 4909854, 2446806, 4909854, 4909854, 4909854, 2440350, 5101930, 6048367, 4150483, 3989633, 2913635, 2379402]⟩,
⟨54930,112716484998,20629258321,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 146181482, 146181482, 122069073, 77643865, 77643865, 77643865, 146181482, 77643865, 77643865, 77643865, 146569097, 72834885, 70330012, 97309124, 97309129, 134146637, 161851242],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 2639269, 2639269, 3211576, 5158104, 5158104, 5158104, 2639269, 5158104, 5158104, 5158104, 2630755, 5510942, 5710390, 4075721, 4075721, 2903617, 2374205]⟩,
⟨51440,109526503147,22004882117,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 154672744, 154672744, 129159714, 79536659, 79536659, 79536659, 154672744, 79536659, 79536659, 79536659, 155060358, 77054469, 65052611, 95541006, 98837556, 133509942, 161415658],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 2493777, 2493777, 3013156, 5027141, 5027141, 5027141, 2493777, 5027141, 5027141, 5027141, 2487320, 5198885, 6190305, 4150483, 4011094, 2917602, 2381460]⟩,
⟨59598,113156265650,20908455955,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 147905108, 146945235, 123508389, 78559365, 78559365, 78559365, 147905108, 78559365, 78559365, 78559365, 148292723, 73691411, 70844726, 97619377, 97619382, 134208735, 161893725],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 2606505, 2622493, 3171268, 5094761, 5094761, 5094761, 2606505, 5094761, 5094761, 5094761, 2600048, 5442742, 5669406, 4062603, 4062603, 2902253, 2373497]⟩,
⟨49350,110829021623,19546137415,0,0,0,0,[119945608, 119945608, 119945608, 119945608, 119945608, 119945608, 119945608, 119945608, 139495673, 139495673, 116486078, 74092714, 74092714, 74092714, 139495673, 74092714, 74092714, 74092714, 139883288, 69512489, 76714784, 96105679, 96105683, 134916930, 161151578],[3271045, 3271045, 3271045, 3271045, 3271045, 3271045, 3271045, 3271045, 2786124, 2786124, 3367932, 5410789, 5410789, 5410789, 2786124, 5410789, 5410789, 5410789, 2777610, 5779355, 5222388, 4126606, 4126606, 2886697, 2385859]⟩,
⟨29424,128247104321,33811451916,0,0,0,0,[170456466, 170456466, 146945235, 146945235, 170456466, 170456466, 170456466, 170456466, 227549930, 202924353, 190015921, 120862516, 120862516, 120862516, 227549930, 120862516, 120862516, 120862516, 170456466, 113269512, 98852810, 111955445, 111955450, 137587781, 164205448],[2230868, 2230868, 2622493, 2622493, 2230868, 2230868, 2230868, 2230868, 1635788, 1838628, 1994573, 3245367, 3245367, 3245367, 1635788, 3245367, 3245367, 3245367, 2230868, 3470907, 4010450, 3516608, 3516608, 2828032, 2334991]⟩,
⟨50208,111366952552,19772391142,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 140892302, 140892302, 117652335, 74834530, 74834530, 74834530, 140892302, 74834530, 74834530, 74834530, 141279917, 70206519, 68750541, 96357072, 96357077, 133956081, 161402971],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 2755447, 2755447, 3335270, 5352483, 5352483, 5352483, 2755447, 5352483, 5352483, 5352483, 2746933, 5720223, 5848532, 4115977, 4115977, 2907803, 2381672]⟩,
⟨47855,110978201528,20496553185,0,0,0,0,[117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 145362243, 145362243, 121384966, 77208729, 77208729, 77208729, 145362243, 77208729, 77208729, 77208729, 145749857, 72427778, 67484905, 97161661, 97161666, 133803388, 161616413],[3330686, 3330686, 3330686, 3330686, 3330686, 3330686, 3330686, 3330686, 2657264, 2657264, 3230735, 5188212, 5188212, 5188212, 2657264, 5188212, 5188212, 5188212, 2648750, 5543358, 5963439, 4081956, 4081956, 2911157, 2378116]⟩,
⟨47901,113739105878,19037903120,0,0,0,0,[115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 136358602, 136358602, 113866461, 72426467, 72426467, 72426467, 136358602, 72426467, 72426467, 72426467, 136746216, 67953576, 66706466, 95541006, 95541011, 133709473, 160586905],[3403690, 3403690, 3403690, 3403690, 3403690, 3403690, 3403690, 3403690, 2855031, 2855031, 3450146, 5543462, 5543462, 5543462, 2855031, 5543462, 5543462, 5543462, 2846517, 5920888, 6034113, 4150483, 4150482, 2913219, 2395265]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_21_21_17_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_17_0 lg mn ≤ 102654869433315154 := by decide +kernel
theorem cert : Cert pk2_21_21_17_0 ![5000000000000,1490000000000,0,0] 102654869433315154 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_17_0 102654869433315154 ≤ 104934345017313058 := by decide +kernel
end pk2_21_21_17_0_v

namespace pk2_21_21_21_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1440250428427,172345722215,5512257779,57632513],
![0,0,0,0],
![0,0,0,0],
![0,0,0,3066911008],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,283375431806,63380576318,0],
![3365825275294,0,0,0],
![39000731335537,0,0,0],
![0,1142733175280,58553001114,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![983821375042,98859084511,17110665560,610898103]
  | some i => match i.val with
    | 1 => ![448961392689,130855854638,17110665560,402054099]
    | 3 => ![414257573091,120860048388,19372471118,437450629]
    | 4 => ![414257573091,130855854638,17110665560,437450629]
    | 5 => ![1000601797436,98093566947,17244422790,605243216]
    | 7 => ![1081087536176,100380552683,18631516976,552610761]
    | 9 => ![982968506630,97592054130,18643456871,611408951]
    | 10 => ![1081214362461,100384151999,18633704008,552534763]
    | 12 => ![948797538184,96833966924,18046256006,635558236]
    | 13 => ![1112738033940,106013304524,19176983216,537322626]
    | 15 => ![1399811518515,97940708412,17272309252,604064889]
    | 16 => ![2132603698533,122240790123,27619267669,375157110]
    | 17 => ![1096582012691,99060415276,17830980456,580447048]
    | 18 => ![1075777835670,100073216016,18445148354,559091035]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130833940421,17106823609,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 139620763, 139620763, 116590534, 63859711, 63859711, 63859711, 139620763, 63859711, 63859711, 63859711, 139620763, 63859711, 52230518, 95541006, 95541011, 132401847, 160586905],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 2783377, 2783377, 3365006, 6312800, 6312800, 6312800, 2783377, 6312800, 6312800, 6312800, 2783377, 6312800, 7758929, 4150483, 4150482, 2941942, 2395265]⟩,
⟨67524,120839748568,19368263869,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 153579844, 153579844, 128247086, 62812913, 62812913, 62812913, 153579844, 62812913, 62812913, 62812913, 153579844, 62812913, 51374348, 95541006, 98053645, 132298554, 160586905],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 2511981, 2511981, 3038557, 6420293, 6420293, 6420293, 2511981, 6420293, 6420293, 6420293, 2511981, 6420293, 7893861, 4150483, 4044241, 2944211, 2395265]⟩,
⟨67524,130833940421,17106823609,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 139620763, 139620763, 116590534, 62812913, 62812913, 62812913, 139620763, 62812913, 62812913, 62812913, 139620763, 62812913, 51374348, 95541006, 95541011, 132298554, 160586905],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 2783377, 2783377, 3365006, 6420293, 6420293, 6420293, 2783377, 6420293, 6420293, 6420293, 2783377, 6420293, 7893861, 4150483, 4150482, 2944211, 2395265]⟩,
⟨52162,98076944083,17240615703,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 140446268, 140446268, 117279873, 73625259, 73625259, 73625259, 140446268, 73625259, 73625259, 73625259, 140446268, 69792244, 60217708, 95689597, 95689601, 133365465, 160735496],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 2765244, 2765244, 3345701, 5448009, 5448009, 5448009, 2765244, 5448009, 5448009, 5448009, 2765244, 5753957, 6706262, 4144200, 4144199, 2920776, 2392790]⟩,
⟨53724,100363560454,18627481684,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 149006932, 149006932, 124428469, 76053011, 76053011, 76053011, 149006932, 76053011, 76053011, 76053011, 149006932, 74046316, 62203353, 97230516, 97230521, 133605024, 161480706],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 2588152, 2588152, 3145500, 5268176, 5268176, 5268176, 2588152, 5268176, 5268176, 5268176, 2588152, 5414483, 6482887, 4079045, 4079045, 2915514, 2380377]⟩,
⟨51492,97575512264,18639426800,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 149080619, 149080619, 124490001, 73093374, 73093374, 73093374, 149080619, 73093374, 73093374, 73093374, 149080619, 73093374, 59782682, 96387144, 97243785, 133312981, 161280909],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 2586924, 2586924, 3143777, 5490360, 5490360, 5490360, 2586924, 5490360, 5490360, 5490360, 2586924, 5490360, 6756428, 4114705, 4078484, 2921928, 2383705]⟩,
⟨54930,100367159189,18629671078,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 149020428, 149020428, 124439739, 76056838, 76056838, 76056838, 149020428, 76056838, 76056838, 76056838, 149020428, 74053023, 62206483, 97232946, 97232950, 133605401, 161480964],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 2587927, 2587927, 3145184, 5267911, 5267911, 5267911, 2587927, 5267911, 5267911, 5267911, 2587927, 5413949, 6482566, 4078942, 4078942, 2915505, 2380372]⟩,
⟨51440,96817547494,18042315039,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 145394905, 145394905, 121412240, 72062649, 72062649, 72062649, 145394905, 72062649, 72062649, 72062649, 145394905, 72062649, 58939657, 95541006, 96580356, 133211274, 161211328],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 2656547, 2656547, 3229971, 5572430, 5572430, 5572430, 2656547, 5572430, 5572430, 5572430, 2656547, 5572430, 6853643, 4150483, 4106536, 2924162, 2384864]⟩,
⟨59598,105995402563,19172823970,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 152373360, 152373360, 127239610, 77007709, 77007709, 77007709, 152373360, 77007709, 77007709, 77007709, 152373360, 75719204, 62984196, 97836473, 97836478, 133699229, 161545155],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 2532077, 2532077, 3066772, 5202120, 5202120, 5202120, 2532077, 5202120, 5202120, 5202120, 2532077, 5291272, 6402704, 4053423, 4053423, 2913444, 2379303]⟩,
⟨49350,97924110235,17268509591,0,0,0,0,[105854607, 105854607, 105854607, 105854607, 105854607, 105854607, 105854607, 105854607, 140618373, 140618373, 117423589, 74689025, 74689025, 74689025, 140618373, 74689025, 74689025, 74689025, 140618373, 69877768, 70066517, 95720576, 95720580, 134553679, 160766475],[3728785, 3728785, 3728785, 3728785, 3728785, 3728785, 3728785, 3728785, 2761464, 2761464, 3341676, 5363308, 5363308, 5363308, 2761464, 5363308, 5363308, 5363308, 2761464, 5746399, 5731370, 4142890, 4142890, 2894676, 2392274]⟩,
⟨29424,122220267303,27613882694,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 202924353, 170456466, 107770683, 107770683, 107770683, 170456466, 107770683, 107770683, 107770683, 204476206, 101610802, 88145068, 107214986, 107214990, 136734773, 163621875],[2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 1838628, 1838628, 2230868, 3662147, 3662147, 3662147, 2230868, 3662147, 3662147, 3662147, 1825845, 3893833, 4517182, 3681473, 3681473, 2846768, 2344711]⟩,
⟨50208,99043636258,17827083243,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 144066296, 144066296, 120302783, 76520381, 76520381, 76520381, 144066296, 76520381, 76520381, 76520381, 144066296, 71591154, 62585612, 96341202, 96341207, 133651142, 161387101],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 2685730, 2685730, 3261043, 5235839, 5235839, 5235839, 2685730, 5235839, 5235839, 5235839, 2685730, 5609973, 6443634, 4116648, 4116648, 2914501, 2381936]⟩,
⟨47855,100056273423,18441161490,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 147856728, 147856728, 123467989, 75892852, 75892852, 75892852, 147856728, 75892852, 75892852, 75892852, 147856728, 73474743, 62072360, 97023480, 97023484, 133589220, 161469894],[3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 2607311, 2607311, 3172399, 5279258, 5279258, 5279258, 2607311, 5279258, 5279258, 5279258, 2607311, 5459994, 6496338, 4087799, 4087799, 2915861, 2380557]⟩,
⟨47901,98842338010,17106878661,0,0,0,0,[104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 139620763, 139620763, 116590534, 73119100, 73119100, 73119100, 139620763, 73119100, 73119100, 73119100, 139620763, 69382024, 59803723, 95541006, 95541011, 133315519, 160586905],[3770967, 3770967, 3770967, 3770967, 3770967, 3770967, 3770967, 3770967, 2783377, 2783377, 3365006, 5488312, 5488312, 5488312, 2783377, 5488312, 5488312, 5488312, 2783377, 5791200, 6754001, 4150483, 4150482, 2921873, 2395265]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_21_21_21_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_21_0 lg mn ≤ 97299060545456996 := by decide +kernel
theorem cert : Cert pk2_21_21_21_0 ![5000000000000,1490000000000,0,0] 97299060545456996 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_21_0 97299060545456996 ≤ 99578536129454900 := by decide +kernel
end pk2_21_21_21_0_v

namespace pk2_21_21_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1440250428427,172063687514,4875609255,75458843],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2922528117],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,330410922757,67010892184,0],
![4696343373905,0,0,0],
![39369631213579,0,0,0],
![0,1071101393381,59406499091,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070413287221,100718536375,18447557244,559007265]
  | some i => match i.val with
    | 1 => ![448961392689,127900243011,17779447658,402054099]
    | 3 => ![414257573091,118123980800,19991576203,437450629]
    | 4 => ![414257573091,127900243011,17779447658,437450629]
    | 5 => ![1000601797436,98093537452,17937103051,600842089]
    | 7 => ![1081087536176,100380552683,18631517267,552610761]
    | 9 => ![982968506630,97592065447,18643456533,611408951]
    | 10 => ![1081214362461,100384151999,18633703830,552534640]
    | 12 => ![948797538184,97592065447,18046256238,635558236]
    | 13 => ![1112738033940,101482515991,20134576761,537133221]
    | 15 => ![1620171209851,98957133442,17779447721,582625794]
    | 16 => ![2422109808532,131273138173,30664756587,361401685]
    | 17 => ![1333535825400,99060415276,17830980150,580447376]
    | 18 => ![1296250708404,100073216016,18445148133,559091035]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127878806148,17775497693,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 139819083, 139819083, 116756141, 63859711, 63859711, 63859711, 139819083, 63859711, 63859711, 63859711, 139819083, 63859711, 52230518, 99609600, 99609600, 137460021, 165603660],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 2779021, 2779021, 3360368, 6312800, 6312800, 6312800, 2779021, 6312800, 6312800, 6312800, 2779021, 6312800, 7758929, 3978450, 3978450, 2830838, 2311701]⟩,
⟨67524,118104122876,19987268963,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 153471572, 129133695, 128156673, 62812913, 62812913, 62812913, 153471572, 62812913, 62812913, 62812913, 153471572, 62812913, 51374348, 99609600, 102067048, 137356728, 165603660],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 2513784, 3013727, 3041089, 6420293, 6420293, 6420293, 2513784, 6420293, 6420293, 6420293, 2513784, 6420293, 7893861, 3978450, 3874542, 2833107, 2311701]⟩,
⟨67524,127878806148,17775497693,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 139819083, 139819083, 116756141, 62812913, 62812913, 62812913, 139819083, 62812913, 62812913, 62812913, 139819083, 62812913, 51374348, 99609600, 99609600, 137356728, 165603660],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 2779021, 2779021, 3360368, 6420293, 6420293, 6420293, 2779021, 6420293, 6420293, 6420293, 2779021, 6420293, 7893861, 3978450, 3978450, 2833107, 2311701]⟩,
⟨52162,98076914593,17933184091,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 140792075, 140792075, 117568640, 73625259, 73625259, 73625259, 140792075, 73625259, 73625259, 73625259, 140792075, 69964087, 60217708, 99784739, 99784739, 138423639, 165778799],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 2757649, 2757649, 3337614, 5448009, 5448009, 5448009, 2757649, 5448009, 5448009, 5448009, 2757649, 5739526, 6706262, 3971045, 3971045, 2809672, 2308784]⟩,
⟨53724,100363560454,18627481975,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 145077759, 145077759, 121147407, 76053011, 76053011, 76053011, 145077759, 76053011, 76053011, 76053011, 145077759, 72093782, 62203353, 100556162, 100556162, 138663198, 166497461],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 2663513, 2663513, 3237388, 5268176, 5268176, 5268176, 2663513, 5268176, 5268176, 5268176, 2663513, 5569952, 6482887, 3938427, 3938427, 2804410, 2296813]⟩,
⟨51492,97575523579,18639426462,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 145151445, 145151445, 121208939, 73093374, 73093374, 73093374, 145151445, 73093374, 73093374, 73093374, 145151445, 72130399, 59782682, 99609600, 99609600, 138371155, 166297664],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 2661894, 2661894, 3235665, 5490360, 5490360, 5490360, 2661894, 5490360, 5490360, 5490360, 2661894, 5567036, 6756428, 3978450, 3978450, 2810825, 2300141]⟩,
⟨54930,100367159189,18629670900,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 145091255, 145091255, 121158677, 76056838, 76056838, 76056838, 145091255, 76056838, 76056838, 76056838, 145091255, 72100489, 62206483, 100558591, 100558591, 138663575, 166497719],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 2663216, 2663216, 3237073, 5267911, 5267911, 5267911, 2663216, 5267911, 5267911, 5267911, 2663216, 5569418, 6482566, 3938324, 3938324, 2804402, 2296809]⟩,
⟨51440,97575523579,18042315271,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 141465731, 141465731, 118131177, 72062649, 72062649, 72062649, 141465731, 72062649, 72062649, 72062649, 141465731, 70298848, 58939657, 99609600, 99609600, 138269448, 165900057],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 2742852, 2742852, 3321860, 5572430, 5572430, 5572430, 2742852, 5572430, 5572430, 5572430, 2742852, 5712871, 6853643, 3978450, 3978450, 2813059, 2306764]⟩,
⟨59598,101465345786,20130262857,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 154354119, 154354119, 128893646, 77007709, 77007709, 77007709, 154354119, 77007709, 77007709, 77007709, 154354119, 76703507, 62984196, 102225907, 102225907, 138757403, 166561910],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 2499084, 2499084, 3020450, 5202120, 5202120, 5202120, 2499084, 5202120, 5202120, 5202120, 2499084, 5223168, 6402704, 3867825, 3867825, 2802341, 2295739]⟩,
⟨49350,98940371105,17775566153,0,0,0,0,[109659886, 109659886, 109659886, 109659886, 109659886, 109659886, 109659886, 109659886, 139819083, 139819083, 116756141, 74264484, 74264484, 74264484, 139819083, 74264484, 74264484, 74264484, 139819083, 69480575, 75502962, 99609600, 99609600, 140267735, 165603660],[3596444, 3596444, 3596444, 3596444, 3596444, 3596444, 3596444, 3596444, 2779021, 2779021, 3360368, 5397112, 5397112, 5397112, 2779021, 5397112, 5397112, 5397112, 2779021, 5782253, 5306234, 3978450, 3978450, 2769166, 2311701]⟩,
⟨29424,131251156562,30658879744,0,0,0,0,[170456466, 189252167, 189252167, 189252167, 170456466, 189252167, 189252167, 189252167, 202924353, 202924353, 170456466, 116503275, 116503275, 116503275, 170456466, 116503275, 116503275, 116503275, 219342734, 108998463, 95287410, 113923857, 113923857, 142654637, 169228142],[2230868, 2003800, 2003800, 2003800, 2230868, 2003800, 2003800, 2003800, 1838628, 1838628, 2230868, 3367450, 3367450, 3367450, 2230868, 3367450, 3367450, 3367450, 1703390, 3619447, 4161205, 3448150, 3448150, 2716737, 2251328]⟩,
⟨50208,99043636258,17827082937,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 140137123, 140137123, 117021721, 74433410, 74433410, 74433410, 140137123, 74433410, 74433410, 74433410, 140137123, 69638620, 68431447, 99666847, 99666847, 139414589, 165660907],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 2772035, 2772035, 3352931, 5383661, 5383661, 5383661, 2772035, 5383661, 5383661, 5383661, 2772035, 5767904, 5877503, 3976030, 3976030, 2787905, 2310747]⟩,
⟨47855,100056273423,18441161269,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 143927555, 143927555, 120186927, 76446688, 76446688, 76446688, 143927555, 76446688, 76446688, 76446688, 143927555, 71522208, 67511594, 100349125, 100349125, 139303613, 166343185],[3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 2688777, 2688777, 3264287, 5240938, 5240938, 5240938, 2688777, 5240938, 5240938, 5240938, 2688777, 5615462, 5961016, 3947181, 3947181, 2790343, 2299383]⟩,
⟨54277,100701489559,18443520951,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 143942423, 143942423, 120199343, 75731036, 75731036, 75731036, 143942423, 75731036, 75731036, 75731036, 143942423, 71529597, 61940012, 100351801, 100351801, 138631427, 166345861],[3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 2688451, 2688451, 3263939, 5290454, 5290454, 5290454, 2688451, 5290454, 5290454, 5290454, 2688451, 5614874, 6509929, 3947068, 3947068, 2805108, 2299338]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_21_21_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_4_0 lg mn ≤ 100374612109030045 := by decide +kernel
theorem cert : Cert pk2_21_21_4_0 ![5000000000000,1490000000000,0,0] 100374612109030045 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_4_0 100374612109030045 ≤ 102700110430761236 := by decide +kernel
end pk2_21_21_4_0_v

namespace pk2_21_5_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1309335719626,152219689552,2188078328,153494906],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1217214229],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7796116130,623885274,0],
![0,0,0,0],
![0,384354286060,71640945361,1501649549],
![6285621215882,0,0,0],
![39109023650308,0,0,0],
![0,994653870644,58880061780,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1506013008750,111989284993,20159827737,509613526]
  | some i => match i.val with
    | 1 => ![448961397712,119583193888,19661392074,402054224]
    | 3 => ![414257559885,119583218361,19661392074,437450629]
    | 4 => ![414257559885,119583218361,19661392074,437450629]
    | 5 => ![1414335620173,110056927067,20019163526,543975797]
    | 7 => ![1542158901669,112751329145,20643686112,496065291]
    | 9 => ![1388166894703,109544935907,22466368664,554321648]
    | 10 => ![1541406588759,112735472639,20633614289,496347388]
    | 12 => ![1327493622029,108676698659,22009463209,582562706]
    | 13 => ![1562269939350,113175324329,20912895463,488527440]
    | 15 => ![2076291923856,111385901890,19776602446,520344110]
    | 16 => ![3026632695748,142811340867,37710294270,361401685]
    | 17 => ![1735939617733,111385901890,19776602446,520344110]
    | 18 => ![1698995809961,112529528270,20502854156,500008644]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119563100290,19657138162,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 134847266, 134847266, 112604418, 68306938, 68306938, 68306938, 134847266, 68306938, 68306938, 68306938, 138697669, 68306938, 55867881, 104551248, 104551248, 141853527, 169960505],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 2888228, 2888228, 3494038, 5888807, 5888807, 5888807, 2888228, 5888807, 5888807, 5888807, 2803653, 5888807, 7241379, 3774113, 3774113, 2734334, 2239129]⟩,
⟨67524,119563124759,19657138162,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134847266, 134847266, 112604418, 67260140, 67260140, 67260140, 134847266, 67260140, 67260140, 67260140, 138697669, 67260140, 55011711, 104551248, 104551248, 141750234, 169960505],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 2888228, 2888228, 3494038, 5983845, 5983845, 5983845, 2888228, 5983845, 5983845, 5983845, 2803653, 5983845, 7356220, 3774113, 3774113, 2736602, 2239129]⟩,
⟨67524,119563124759,19657138162,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134847266, 134847266, 112604418, 67260140, 67260140, 67260140, 134847266, 67260140, 67260140, 67260140, 138697669, 67260140, 55011711, 104551248, 104551248, 141750234, 169960505],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 2888228, 2888228, 3494038, 5983845, 5983845, 5983845, 2888228, 5983845, 5983845, 5983845, 2803653, 5983845, 7356220, 3774113, 3774113, 2736602, 2239129]⟩,
⟨52162,110038372031,20014908298,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 137055307, 137055307, 114448246, 72796520, 72796520, 72796520, 137055307, 72796520, 72796520, 72796520, 140905710, 70020564, 67195071, 104948695, 104948695, 143220101, 170357952],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 2839727, 2839727, 3429913, 5513997, 5513997, 5513997, 2839727, 5513997, 5513997, 5513997, 2755153, 5735029, 5989753, 3760291, 3760291, 2704317, 2232509]⟩,
⟨53724,112732338944,20639325840,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 140909643, 140909643, 117666815, 74843741, 74843741, 74843741, 140909643, 74843741, 74843741, 74843741, 144760047, 71935909, 70348574, 105642476, 105642476, 143600556, 171051733],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 2755066, 2755066, 3334864, 5351846, 5351846, 5351846, 2755066, 5351846, 5351846, 5351846, 2670491, 5582522, 5708912, 3736162, 3736162, 2695960, 2223677]⟩,
⟨51492,109526463562,22461721164,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 152158607, 152158607, 127060280, 80818600, 80818600, 80818600, 152158607, 80818600, 80818600, 80818600, 156009010, 77525885, 66549468, 106380915, 106380915, 143142212, 170912805],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 2535654, 2535654, 3071795, 4942465, 4942465, 4942465, 2535654, 4942465, 4942465, 4942465, 2471518, 5166268, 6048367, 3710481, 3710481, 2706027, 2225355]⟩,
⟨54930,112716484998,20629258358,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 140847483, 140847483, 117614909, 74810725, 74810725, 74810725, 140847483, 74810725, 74810725, 74810725, 144697887, 71905020, 70330012, 105631287, 105631287, 143598317, 171040544],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 2756432, 2756432, 3336318, 5354130, 5354130, 5354130, 2756432, 5354130, 5354130, 5354130, 2671857, 5584982, 5710390, 3736551, 3736551, 2696009, 2223812]⟩,
⟨51440,108658366541,22004882154,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 149338745, 149338745, 124705550, 79320838, 79320838, 79320838, 149338745, 79320838, 79320838, 79320838, 153189148, 76124604, 65052611, 104551248, 104551248, 142961622, 170789258],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 2582625, 2582625, 3137740, 5042074, 5042074, 5042074, 2582625, 5042074, 5042074, 5042074, 2518489, 5263223, 6190305, 3774113, 3774113, 2709994, 2226848]⟩,
⟨59598,113156265650,20908455855,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 142571109, 142571109, 119054225, 75726225, 75726225, 75726225, 142571109, 75726225, 75726225, 75726225, 146421513, 72761546, 70844726, 105941540, 105941540, 143660415, 171267325],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 2718572, 2718572, 3296009, 5290787, 5290787, 5290787, 2718572, 5290787, 5290787, 5290787, 2633997, 5516782, 5669406, 3725761, 3725761, 2694645, 2221072]⟩,
⟨49350,111367132215,19772398323,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 135558303, 135558303, 113198171, 72001390, 72001390, 72001390, 135558303, 72001390, 72001390, 72001390, 139408707, 69276654, 83526048, 104679235, 104679235, 145190358, 170088492],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 2872609, 2872609, 3473388, 5577308, 5577308, 5577308, 2872609, 5577308, 5577308, 5577308, 2788035, 5800767, 4781402, 3769662, 3769662, 2661039, 2236997]⟩,
⟨29424,142787495752,37703279520,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 246238820, 170456466, 202924353, 130789074, 130789074, 130789074, 202924353, 130789074, 130789074, 130789074, 202924353, 124277401, 106971688, 124601728, 124601728, 148018967, 174249161],[1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 2230868, 1838628, 1481849, 2230868, 1838628, 2977367, 2977367, 2977367, 1838628, 2977367, 2977367, 2977367, 1838628, 3149731, 3689934, 3140648, 3140648, 2604608, 2185049]⟩,
⟨50208,111367132215,19772391001,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 135558303, 135558303, 113198171, 72001390, 72001390, 72001390, 135558303, 72001390, 72001390, 72001390, 139408707, 69276654, 75129294, 104679235, 104679235, 144177328, 170088492],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 2872609, 2872609, 3473388, 5577308, 5577308, 5577308, 2872609, 5577308, 5577308, 5577308, 2788035, 5800767, 5332089, 3769662, 3769662, 2683291, 2236997]⟩,
⟨47855,112510573891,20498534957,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 140040477, 140040477, 116941017, 74382086, 74382086, 74382086, 140040477, 74382086, 74382086, 74382086, 143890881, 71503992, 74217860, 105486026, 105486026, 144067368, 170895283],[3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 2774158, 2774158, 3355191, 5387748, 5387748, 5387748, 2774158, 5387748, 5387748, 5387748, 2689583, 5616913, 5400824, 3741603, 3741603, 2685706, 2225567]⟩,
⟨54277,111970417867,20155514900,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 137923437, 137923437, 115173180, 73257625, 73257625, 73257625, 137923437, 73257625, 73257625, 73257625, 141773841, 70451966, 69456824, 105104959, 105104959, 143492971, 170514216],[3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 2820659, 2820659, 3404701, 5477282, 5477282, 5477282, 2820659, 5477282, 5477282, 5477282, 2736084, 5700679, 5784409, 3754856, 3754856, 2698323, 2230170]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_21_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_5_0_0 lg mn ≤ 107813244938786938 := by decide +kernel
theorem cert : Cert pk2_21_5_0_0 ![5000000000000,1490000000000,0,0] 107813244938786938 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_5_0_0 107813244938786938 ≤ 110138743260518129 := by decide +kernel
end pk2_21_5_0_0_v

namespace pk2_21_5_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1440250428427,172099157701,5032998451,71051903],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2738915522],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,384113601633,71431348550,0],
![6433057349675,0,0,0],
![39109023650308,0,0,0],
![0,996066380210,58880061780,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070413287221,100718536375,18447557164,559007438]
  | some i => match i.val with
    | 1 => ![448961392689,128472526301,17649953982,402054099]
    | 3 => ![414257573091,118653754653,19871701734,437450629]
    | 4 => ![414257573091,128472526301,17649953982,437450629]
    | 5 => ![1000601797436,98093448664,17771987731,600842089]
    | 7 => ![1081087536176,100380552683,18631517083,552610808]
    | 9 => ![982968506630,97592014033,18643456607,611408951]
    | 10 => ![1081214362461,100384151999,18633703746,552535194]
    | 12 => ![948797538184,96834007544,18046256054,635558236]
    | 13 => ![1112738033940,101482515991,20134576577,537133221]
    | 15 => ![1624049364637,98762340358,17649954018,586741771]
    | 16 => ![2429307670729,131002783108,30573600196,361401685]
    | 17 => ![1333535825400,99060415276,17830980112,580446860]
    | 18 => ![1296250708404,100073216016,18445148212,559091154]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,128450997010,17646024931,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 139991244, 139991244, 116899905, 63859711, 63859711, 63859711, 139991244, 63859711, 63859711, 63859711, 139991244, 63859711, 52230518, 104551248, 104551248, 141853527, 169960505],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 2775239, 2775239, 3356342, 6312800, 6312800, 6312800, 2775239, 6312800, 6312800, 6312800, 2775239, 6312800, 7758929, 3774113, 3774113, 2734334, 2239129]⟩,
⟨67524,118633811166,19867413855,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 153703097, 153703097, 128350009, 62812913, 62812913, 62812913, 153703097, 62812913, 62812913, 62812913, 153703097, 62812913, 51374348, 104551248, 107019382, 141750234, 169960505],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 2509928, 2509928, 3035675, 6420293, 6420293, 6420293, 2509928, 6420293, 6420293, 6420293, 2509928, 6420293, 7893861, 3774113, 3688276, 2736602, 2239129]⟩,
⟨67524,128450997010,17646024931,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 139991244, 139991244, 116899905, 62812913, 62812913, 62812913, 139991244, 62812913, 62812913, 62812913, 139991244, 62812913, 51374348, 104551248, 104551248, 141750234, 169960505],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 2775239, 2775239, 3356342, 6420293, 6420293, 6420293, 2775239, 6420293, 6420293, 6420293, 2775239, 6420293, 7893861, 3774113, 3774113, 2736602, 2239129]⟩,
⟨52162,98076825819,17768095438,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 140744394, 140744394, 117528824, 73625259, 73625259, 73625259, 140744394, 73625259, 73625259, 73625259, 140744394, 69940392, 60217708, 104686815, 104686815, 142817145, 170096072],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 2758696, 2758696, 3338729, 5448009, 5448009, 5448009, 2758696, 5448009, 5448009, 5448009, 2758696, 5741413, 6706262, 3769398, 3769398, 2713168, 2236871]⟩,
⟨53724,100363560454,18627481791,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 146049110, 146049110, 121958535, 76053011, 76053011, 76053011, 146049110, 76053011, 76053011, 76053011, 146049110, 72576478, 62203353, 105641664, 105641664, 143056704, 170854306],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 2642177, 2642177, 3214672, 5268176, 5268176, 5268176, 2642177, 5268176, 5268176, 5268176, 2642177, 5531517, 6482887, 3736190, 3736190, 2707906, 2226062]⟩,
⟨51492,97575472173,18639426536,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 146122797, 146122797, 122020067, 73093374, 73093374, 73093374, 146122797, 73093374, 73093374, 73093374, 146122797, 72613096, 59782682, 104551248, 105654927, 142764661, 170654509],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 2640558, 2640558, 3212949, 5490360, 5490360, 5490360, 2640558, 5490360, 5490360, 5490360, 2640558, 5528602, 6756428, 3774113, 3735729, 2714320, 2228475]⟩,
⟨54930,100367159189,18629670816,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 146062606, 146062606, 121969805, 76056838, 76056838, 76056838, 146062606, 76056838, 76056838, 76056838, 146062606, 72583185, 62206483, 105644093, 105644093, 143057081, 170854564],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 2641880, 2641880, 3214357, 5267911, 5267911, 5267911, 2641880, 5267911, 5267911, 5267911, 2641880, 5530983, 6482566, 3736106, 3736106, 2707897, 2226059]⟩,
⟨51440,96817588108,18042315087,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 142437083, 142437083, 118942306, 72062649, 72062649, 72062649, 142437083, 72062649, 72062649, 72062649, 142437083, 70781544, 58939657, 104551248, 104551248, 142662954, 170400756],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 2721516, 2721516, 3299144, 5572430, 5572430, 5572430, 2721516, 5572430, 5572430, 5572430, 2721516, 5674437, 6853643, 3774113, 3774113, 2716554, 2231796]⟩,
⟨59598,101465345786,20130262673,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 155325471, 155325471, 129704774, 77007709, 77007709, 77007709, 155325471, 77007709, 77007709, 77007709, 155325471, 77007709, 62984196, 107311409, 107311409, 143150909, 170918755],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 2482904, 2482904, 3001183, 5202120, 5202120, 5202120, 2482904, 5202120, 5202120, 5202120, 2482904, 5202120, 6402704, 3678120, 3678120, 2705836, 2225283]⟩,
⟨49350,98745609481,17646093365,0,0,0,0,[108929326, 108929326, 108929326, 108929326, 108929326, 108929326, 108929326, 108929326, 139991244, 139991244, 116899905, 74355927, 74355927, 74355927, 139991244, 74355927, 74355927, 74355927, 139991244, 69566128, 75598639, 104551248, 104551248, 144672784, 169960505],[3621851, 3621851, 3621851, 3621851, 3621851, 3621851, 3621851, 3621851, 2775239, 2775239, 3356342, 5389831, 5389831, 5389831, 2775239, 5389831, 5389831, 5389831, 2775239, 5774486, 5299614, 3774113, 3774113, 2672408, 2239129]⟩,
⟨29424,130980845161,30567738074,0,0,0,0,[188689581, 170456466, 188689581, 170456466, 188689581, 170456466, 170456466, 188689581, 219751499, 202924353, 183503829, 116720390, 116720390, 116720390, 170456466, 116720390, 116720390, 116720390, 202924353, 109201592, 95464986, 118908094, 118908094, 147069567, 173599644],[2010596, 2230868, 2010596, 2230868, 2010596, 2230868, 2230868, 2010596, 1700023, 1838628, 2073245, 3361370, 3361370, 3361370, 2230868, 3361370, 3361370, 3361370, 1838628, 3612382, 4153697, 3300102, 3300102, 2620422, 2192896]⟩,
⟨50208,99043636258,17827082899,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 141108474, 141108474, 117832849, 74949341, 74949341, 74949341, 141108474, 74949341, 74949341, 74949341, 141108474, 70121316, 68431447, 104752349, 104752349, 143808095, 170161606],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 2750699, 2750699, 3330215, 5344540, 5344540, 5344540, 2750699, 5344540, 5344540, 5344540, 2750699, 5727007, 5877503, 3767119, 3767119, 2691401, 2235779]⟩,
⟨47855,100056273423,18441161348,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 144898906, 144898906, 120998055, 76962619, 76962619, 76962619, 144898906, 76962619, 76962619, 76962619, 144898906, 72004905, 67511594, 105434627, 105434627, 143697119, 170843884],[3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 2667441, 2667441, 3241571, 5205240, 5205240, 5205240, 2667441, 5205240, 5205240, 5205240, 2667441, 5577028, 5961016, 3743391, 3743391, 2693839, 2226188]⟩,
⟨54277,100701489559,18443520871,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 144913774, 144913774, 121010471, 75731036, 75731036, 75731036, 144913774, 75731036, 75731036, 75731036, 144913774, 72012293, 61940012, 105437303, 105437303, 143024933, 170832570],[3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 2667115, 2667115, 3241223, 5290454, 5290454, 5290454, 2667115, 5290454, 5290454, 5290454, 2667115, 5576440, 6509929, 3743298, 3743298, 2708603, 2226324]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_21_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_5_4_0 lg mn ≤ 102107168542076844 := by decide +kernel
theorem cert : Cert pk2_21_5_4_0 ![5000000000000,1490000000000,0,0] 102107168542076844 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_5_4_0 102107168542076844 ≤ 104432666863808035 := by decide +kernel
end pk2_21_5_4_0_v

namespace pk2_24_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1261017706927,0,0,274597694],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![212558925085,95329757933,4917511852,80350040],
![0,0,0,0],
![0,0,0,0],
![0,0,0,956979367],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8929895875,0,248411475],
![0,0,0,0],
![0,362308947750,60240129160,1966857854],
![4279890030790,0,0,0],
![39980647603178,0,0,0],
![0,1073763304625,67108559025,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3008468933988,140434674426,27058198890,370745838]
  | some i => match i.val with
    | 1 => ![448961391759,131853059137,16885126234,402054277]
    | 3 => ![414257559751,132201230910,16806248210,437450629]
    | 4 => ![414257559751,132201230910,16806248210,437450629]
    | 5 => ![2515578639338,133087623587,22625141488,450859734]
    | 7 => ![2784613363117,136780408738,25044840925,404275777]
    | 9 => ![2702943945269,135447223940,28592777736,416508481]
    | 10 => ![2780512233590,136713461198,25007955808,404890037]
    | 12 => ![2596079496935,133974490912,27364497755,434959292]
    | 13 => ![2747361886749,136172295099,24709801907,409855416]
    | 15 => ![3312567860307,133105379789,22639638775,450541342]
    | 16 => ![4623039445228,164825130101,50662009556,361401685]
    | 17 => ![3979547753873,134942446271,24032201124,421140043]
    | 18 => ![3312567860307,137144112033,25245232054,400938431]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131830983865,16881320709,140361184,2767113,103142248,3829079,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 106715987, 106715987, 106715987, 71470227, 71470227, 71470227, 106715987, 71470227, 71470227, 71470227, 106715987, 66866316, 47430497, 91141026, 91141026, 137460021, 165674326],[4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 3698827, 3698827, 3698827, 5619601, 5619601, 5619601, 3698827, 5619601, 5619601, 5619601, 3698827, 6019600, 8564820, 4365826, 4365826, 2830838, 2310524]⟩,
⟨67524,132179099406,16802455424,129511539,3005428,95169554,4166189,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 104789651, 104789651, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66624406, 46574327, 90631074, 91053401, 137356728, 165603660],[4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 3765822, 3765822, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 6041563, 8727021, 4391589, 4370253, 2833107, 2311701]⟩,
⟨67524,132179099406,16802455424,129511539,3005428,95169554,4166189,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 104789651, 104789651, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66624406, 46574327, 90631074, 91053401, 137356728, 165603660],[4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 3765822, 3765822, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 6041563, 8727021, 4391589, 4370253, 2833107, 2311701]⟩,
⟨52162,133065348924,22620465374,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 151433093, 151433093, 141945047, 90286329, 90286329, 90286329, 151433093, 90286329, 90286329, 90286329, 151433093, 84470339, 67305257, 97517595, 97517595, 139857820, 167314743],[2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2547739, 2547739, 2732323, 4409005, 4409005, 4409005, 2547739, 4409005, 4409005, 4409005, 2547739, 4725227, 5979749, 4066906, 4066906, 2778170, 2283199]⟩,
⟨53724,136757537662,25039769834,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 166366637, 166366637, 154415326, 98218245, 98218245, 98218245, 166366637, 98218245, 98218245, 98218245, 166366637, 91891302, 73942551, 100205633, 100205633, 140658579, 167862570],[2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2298992, 2298992, 2498064, 4037281, 4037281, 4037281, 2298992, 4037281, 4037281, 4037281, 2298992, 4327922, 5422745, 3953248, 3953248, 2760581, 2274074]⟩,
⟨51492,135424568184,28587140776,0,0,0,0,[150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 146945235, 161833343, 161833343, 109848589, 109848589, 109848589, 146945235, 109848589, 109848589, 109848589, 161833343, 102772453, 71927704, 104032336, 104032336, 140415497, 167696269],[2571033, 2571033, 2571033, 2571033, 2571033, 2571033, 2571033, 2571033, 2622493, 2374503, 2374503, 3589881, 3589881, 3589881, 2622493, 3589881, 3589881, 3589881, 2374503, 3844715, 5583175, 3792160, 3792160, 2765920, 2276844]⟩,
⟨54930,136690600935,25002893389,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 166138997, 166138997, 154225235, 98097334, 98097334, 98097334, 166138997, 98097334, 98097334, 98097334, 166138997, 91778181, 73841376, 100164657, 100164657, 140646372, 167854219],[2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2302784, 2302784, 2501231, 4042393, 4042393, 4042393, 2302784, 4042393, 4042393, 4042393, 2302784, 4333637, 5430801, 3954981, 3954981, 2760849, 2274213]⟩,
⟨51440,133952073013,27359051823,0,0,0,0,[144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 155901528, 155901528, 155901528, 105822216, 105822216, 105822216, 155901528, 105822216, 105822216, 105822216, 155901528, 99005447, 69291277, 100718443, 100718443, 140097424, 167478664],[2684927, 2684927, 2684927, 2684927, 2684927, 2684927, 2684927, 2684927, 2473309, 2473309, 2473309, 3729911, 3729911, 3729911, 2473309, 3729911, 3729911, 3729911, 2473309, 4003996, 5799439, 3931565, 3931565, 2772907, 2280469]⟩,
⟨59598,136149522239,24704749070,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 164298893, 164298893, 152688653, 97119968, 97119968, 97119968, 164298893, 97119968, 97119968, 97119968, 164298893, 90863773, 73023531, 99833439, 99833439, 140547703, 167786716],[2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2333434, 2333434, 2526825, 4083719, 4083719, 4083719, 2333434, 4083719, 4083719, 4083719, 2333434, 4379833, 5495921, 3968986, 3968986, 2763016, 2275338]⟩,
⟨49350,133083102258,22634972251,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 170073047, 170073047, 142019761, 90333852, 90333852, 90333852, 170073047, 90333852, 90333852, 90333852, 170073047, 84514800, 86967597, 97533700, 97533700, 142229991, 168937627],[2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2237255, 2237255, 2730682, 4406604, 4406604, 4406604, 2237255, 4406604, 4406604, 4406604, 2237255, 4722582, 4576667, 4066225, 4066225, 2726065, 2256167]⟩,
⟨29424,164797729596,50652903008,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 227932677, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 182192813, 182192813, 182192813, 202924353, 182192813, 182192813, 182192813, 202924353, 170456466, 119297944, 128663681, 128663681, 146130499, 171606098],[1838628, 1838628, 2230868, 2230868, 1632635, 1838628, 2230868, 1838628, 1838628, 2230868, 1838628, 2089083, 2089083, 2089083, 1838628, 2089083, 2089083, 2089083, 1838628, 2230868, 3289184, 3026890, 3026890, 2640389, 2216979]⟩,
⟨50208,134919872040,24027302368,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 178667459, 146945235, 149196538, 94898753, 94898753, 94898753, 178667459, 94898753, 94898753, 94898753, 170456466, 88785643, 103422509, 99080694, 99080694, 144215200, 170295777],[2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2131672, 2622493, 2584993, 4177639, 4177639, 4177639, 2131672, 4177639, 4177639, 4177639, 2230868, 4484820, 3817229, 4000814, 4000814, 2682459, 2233545]⟩,
⟨47855,137121182217,25240146927,0,0,0,0,[155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 170456466, 170456466, 155448072, 98875139, 98875139, 98875139, 186153864, 98875139, 98875139, 98875139, 186153864, 92505881, 86967597, 100428247, 100428247, 142229991, 168937627],[2474922, 2474922, 2474922, 2474922, 2474922, 2474922, 2474922, 2474922, 2230868, 2230868, 2480862, 4009505, 4009505, 4009505, 2041230, 4009505, 4009505, 4009505, 2041230, 4296874, 4576667, 3943835, 3943835, 2726065, 2256167]⟩,
⟨67749,140411213160,27052701185,0,0,0,0,[166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 178792385, 178792385, 164791466, 104818150, 104818150, 104818150, 178792385, 104818150, 104818150, 104818150, 178792385, 98066061, 79465242, 102442267, 102442267, 141324866, 168318400],[2288547, 2288547, 2288547, 2288547, 2288547, 2288547, 2288547, 2288547, 2130163, 2130163, 2325230, 3764831, 3764831, 3764831, 2130163, 3764831, 3764831, 3764831, 2130163, 4043716, 5032083, 3858676, 3858676, 2745946, 2266482]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_16_0_0 lg mn ≤ 124442483992217514 := by decide +kernel
theorem cert : Cert pk2_24_16_0_0 ![5000000000000,1490000000000,0,0] 124442483992217514 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_16_0_0 124442483992217514 ≤ 126918764979985389 := by decide +kernel
end pk2_24_16_0_0_v

namespace pk2_24_24_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1261017706927,0,0,289451011],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,43819726668,3114594621,118806240],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1061837233],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10988493676,0,272018437],
![0,0,0,0],
![0,412335319735,58286237395,1974840996],
![4208434195771,0,0,0],
![40264662363282,0,0,0],
![0,1073188366104,70865368022,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3008468933988,140434674426,27058199207,370745698]
  | some i => match i.val with
    | 1 => ![448961402793,131853059137,16885126323,402054316]
    | 3 => ![414257555660,132201230910,16806248154,437450629]
    | 4 => ![414257555660,132201230910,16806248154,437450629]
    | 5 => ![2515578639338,133087623587,22625141160,450859734]
    | 7 => ![2784613363117,136780408738,25044840619,404275777]
    | 9 => ![2480219328738,139696979660,32020034222,457843762]
    | 10 => ![2780512233590,136713461198,25007956005,404890037]
    | 12 => ![2345158548234,139696979660,32020034222,484520572]
    | 13 => ![2747361886749,136172295099,24709801669,409855470]
    | 15 => ![3525126786164,133105379789,22639638447,450541342]
    | 16 => ![4129142675122,180176699965,48884642700,361401685]
    | 17 => ![3525126786164,134942446271,24032201006,421139979]
    | 18 => ![3966659468969,137144112033,25245231824,400938421]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131830983865,16881320798,140361184,2767113,103142248,3829079,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 65560191, 65560191, 65560191, 94917294, 65560191, 65560191, 65560191, 94917294, 61336986, 42186504, 86967597, 86967597, 137460021, 165674326],[4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 6138183, 6138183, 6138183, 4176855, 6138183, 6138183, 6138183, 4176855, 6577190, 9651273, 4576667, 4576667, 2830838, 2310524]⟩,
⟨67524,132179099406,16802455368,129511539,3005428,95169554,4166189,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 86457644, 86879971, 137356728, 165603660],[4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 6164734, 6164734, 6164734, 4272367, 6164734, 6164734, 6164734, 4272367, 6605086, 9859078, 4607004, 4581880, 2833107, 2311701]⟩,
⟨67524,132179099406,16802455368,129511539,3005428,95169554,4166189,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 86457644, 86879971, 137356728, 165603660],[4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 6164734, 6164734, 6164734, 4272367, 6164734, 6164734, 6164734, 4272367, 6605086, 9859078, 4607004, 4581880, 2833107, 2311701]⟩,
⟨52162,133065348924,22620465046,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 132653446, 84376293, 84376293, 84376293, 139634400, 84376293, 84376293, 84376293, 139634400, 78941008, 62061264, 93344165, 93344165, 139857820, 167314743],[2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2936415, 4730822, 4730822, 4730822, 2783077, 4730822, 4730822, 4730822, 2783077, 5068355, 6497478, 4254523, 4254523, 2778170, 2283199]⟩,
⟨53724,136757537662,25039769528,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 145123725, 92308209, 92308209, 92308209, 154567944, 92308209, 92308209, 92308209, 154567944, 86361972, 68698559, 96032203, 96032203, 140658579, 167862570],[2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2662503, 4306860, 4306860, 4306860, 2495522, 4306860, 4306860, 4306860, 2495522, 4612695, 5853252, 4129713, 4129713, 2760581, 2274074]⟩,
⟨51492,139673637537,32013843735,0,0,0,0,[137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 115173298, 115173298, 115173298, 137671685, 115173298, 115173298, 115173298, 137671685, 107754157, 61188925, 98285823, 103780928, 139752576, 167242742],[2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 3404697, 3404697, 3404697, 2826189, 3404697, 3404697, 3404697, 2826189, 3662722, 6594264, 4034423, 3802074, 2780481, 2284399]⟩,
⟨54930,136690600935,25002893586,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 144933634, 92187298, 92187298, 92187298, 154340304, 92187298, 92187298, 92187298, 154340304, 86248850, 68597383, 95991228, 95991228, 140646372, 167854219],[2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2666678, 4312968, 4312968, 4312968, 2499314, 4312968, 4312968, 4312968, 2499314, 4619425, 5862437, 4131446, 4131446, 2760849, 2274213]⟩,
⟨51440,139673637537,32013836386,0,0,0,0,[130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 115173298, 115173298, 115173298, 130174742, 115173298, 115173298, 115173298, 130174742, 107754157, 57856868, 96301182, 103780928, 139350579, 166967722],[2990860, 2990860, 2990860, 2990860, 2990860, 2990860, 2990860, 2990860, 2990860, 2990860, 2990860, 3404697, 3404697, 3404697, 2990860, 3404697, 3404697, 3404697, 2990860, 3662722, 6985438, 4118340, 3802074, 2789311, 2288980]⟩,
⟨59598,136149522239,24704748832,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 142276038, 91209931, 91209931, 91209931, 152500200, 91209931, 91209931, 91209931, 152500200, 85334443, 67779539, 95660009, 95660009, 140547703, 167786716],[2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2725053, 4362345, 4362345, 4362345, 2529964, 4362345, 4362345, 4362345, 2529964, 4673822, 5936689, 4145451, 4145451, 2763016, 2275338]⟩,
⟨49350,133083102258,22634971923,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 158946068, 158946068, 132728160, 84423816, 84423816, 84423816, 158946068, 84423816, 84423816, 84423816, 158946068, 78985470, 86967597, 93360270, 93360270, 142862654, 169370454],[2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2422596, 2422596, 2934774, 4727995, 4727995, 4727995, 2422596, 4727995, 4727995, 4727995, 2422596, 5065278, 4576667, 4253710, 4253710, 2712168, 2248958]⟩,
⟨29424,180146820067,48875823210,0,0,0,0,[170456466, 202924353, 170456466, 170456466, 170456466, 229199901, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 101869136, 122515779, 122515779, 144660457, 170600392],[2230868, 1838628, 2230868, 2230868, 2230868, 1622197, 1838628, 1838628, 1838628, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 3882910, 3199066, 3199066, 2672679, 2229129]⟩,
⟨50208,134919872040,24027302250,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 167540480, 167540480, 139904937, 88988717, 88988717, 88988717, 167540480, 88988717, 88988717, 88988717, 167540480, 83256313, 86967597, 94907264, 94907264, 142862654, 169370454],[2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2279439, 2279439, 2777135, 4474560, 4474560, 4474560, 2279439, 4474560, 4474560, 4474560, 2279439, 4797448, 4576667, 4177279, 4177279, 2712168, 2248958]⟩,
⟨47855,137121182217,25240146697,0,0,0,0,[155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 175026885, 146945235, 146156471, 92965103, 92965103, 92965103, 175026885, 92965103, 92965103, 92965103, 175026885, 86976551, 97860548, 96254817, 96254817, 144176839, 170269533],[2474922, 2474922, 2474922, 2474922, 2474922, 2474922, 2474922, 2474922, 2175653, 2622493, 2639819, 4273674, 4273674, 4273674, 2175653, 4273674, 4273674, 4273674, 2175653, 4576215, 4052405, 4120300, 4120300, 2683302, 2233982]⟩,
⟨67749,140411213160,27052701502,0,0,0,0,[166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 155499865, 98908114, 98908114, 98908114, 129133695, 98908114, 98908114, 98908114, 166993692, 92536730, 74221250, 98268838, 98268838, 141324866, 168318400],[2288547, 2288547, 2288547, 2288547, 2288547, 2288547, 2288547, 2288547, 2288547, 2288547, 2479999, 4008111, 4008111, 4008111, 3013727, 4008111, 4008111, 4008111, 2288547, 4295315, 5400554, 4035142, 4035142, 2745946, 2266482]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_24_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_24_8_0 lg mn ≤ 122325133874826922 := by decide +kernel
theorem cert : Cert pk2_24_24_8_0 ![5000000000000,1490000000000,0,0] 122325133874826922 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_24_8_0 122325133874826922 ≤ 124801414862594797 := by decide +kernel
end pk2_24_24_8_0_v

namespace pk2_24_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1261017706927,0,0,318251999],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,70832736494,4426055471,90005253],
![0,0,0,0],
![0,0,0,0],
![0,0,0,942793638],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7389632959,0,254677824],
![0,0,0,0],
![0,447899459339,59520629525,1982634123],
![5603675806723,0,0,0],
![40345527164829,0,0,0],
![0,992718008596,72241429611,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3008468933988,140434674426,27058198924,370745698]
  | some i => match i.val with
    | 1 => ![448961423511,131852979647,16885126528,402054613]
    | 3 => ![414257555660,132201642515,16806248244,437450629]
    | 4 => ![414257555660,132201642515,16806248244,437450629]
    | 5 => ![2515578639338,133087623587,22625141365,450859734]
    | 7 => ![2784613363117,136780408738,25044840802,404275777]
    | 9 => ![2647286729327,134538639917,29578281156,424844984]
    | 10 => ![2780512233590,136713461198,25007955856,404890037]
    | 12 => ![2596079496935,133974490912,29019483382,434959292]
    | 13 => ![2747361886749,136172295099,24709801784,409855320]
    | 15 => ![3259079413219,133105379789,22639638652,450541342]
    | 16 => ![4515958894164,164393889372,47573187043,297858738]
    | 17 => ![3525126786164,134942446271,24032201001,421139979]
    | 18 => ![3299005796719,137144112033,25245231931,400938421]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131830904388,16881321003,140361184,2767113,103142248,3829079,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 69859219, 69859219, 69859219, 94917294, 69859219, 69859219, 69859219, 94917294, 65359085, 42186504, 89795764, 89795764, 141853527, 170031171],[4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 5747876, 5747876, 5747876, 4176855, 5747876, 5747876, 5747876, 4176855, 6158834, 9651273, 4433788, 4433788, 2734334, 2237952]⟩,
⟨67524,132179510944,16802455458,129511539,3005428,95169554,4166189,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 69600652, 69600652, 69600652, 92990958, 69600652, 69600652, 69600652, 92990958, 65117175, 41330334, 89369676, 89708138, 141750234, 169960505],[4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 5771351, 5771351, 5771351, 4272367, 5771351, 5771351, 5771351, 4272367, 6183675, 9859078, 4455314, 4438215, 2736602, 2239129]⟩,
⟨67524,132179510944,16802455458,129511539,3005428,95169554,4166189,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 69600652, 69600652, 69600652, 92990958, 69600652, 69600652, 69600652, 92990958, 65117175, 41330334, 89369676, 89708138, 141750234, 169960505],[4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 5771351, 5771351, 5771351, 4272367, 5771351, 5771351, 5771351, 4272367, 6183675, 9859078, 4455314, 4438215, 2736602, 2239129]⟩,
⟨52162,133065348924,22620465251,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139412254, 88675322, 88675322, 88675322, 139634400, 88675322, 88675322, 88675322, 139634400, 82963108, 62061264, 96172332, 96172332, 144251326, 171671588],[2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2787957, 4490393, 4490393, 4490393, 2783077, 4490393, 4490393, 4490393, 2783077, 4814891, 6497478, 4123788, 4123788, 2681665, 2216188]⟩,
⟨53724,136757537662,25039769711,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 151882533, 96607237, 96607237, 96607237, 154567944, 96607237, 96607237, 96607237, 154567944, 90384071, 68698559, 98860370, 98860370, 145052085, 172219415],[2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2540253, 4105399, 4105399, 4105399, 2495522, 4105399, 4105399, 4105399, 2495522, 4404067, 5853252, 4010130, 4010130, 2664077, 2209570]⟩,
⟨51492,134516130904,29572485029,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 111468119, 111468119, 111468119, 146945235, 111468119, 111468119, 111468119, 146945235, 104287657, 65310604, 101303860, 103896557, 144643344, 171939781],[2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 3533557, 3533557, 3533557, 2622493, 3533557, 3533557, 3533557, 2622493, 3783280, 6163812, 3906812, 3797185, 2673055, 2212948]⟩,
⟨54930,136690600935,25002893437,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 151692442, 96486327, 96486327, 96486327, 154340304, 96486327, 96486327, 96486327, 154340304, 90270950, 68597383, 98819394, 98819394, 145039878, 172211064],[2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2543419, 4110512, 4110512, 4110512, 2499314, 4110512, 4110512, 4110512, 2499314, 4409782, 5862437, 4011862, 4011862, 2664345, 2209671]⟩,
⟨51440,133952073013,29013770157,0,0,0,0,[144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 109636347, 109636347, 109636347, 144102835, 109636347, 109636347, 109636347, 144102835, 102573883, 64047284, 100675147, 103275790, 144490930, 171835509],[2684927, 2684927, 2684927, 2684927, 2684927, 2684927, 2684927, 2684927, 2684927, 2684927, 2684927, 3597262, 3597262, 3597262, 2684927, 3597262, 3597262, 3597262, 2684927, 3853111, 6293539, 3933396, 3823433, 2676403, 2214208]⟩,
⟨59598,136149522239,24704748947,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 149700765, 95508960, 95508960, 95508960, 152500200, 95508960, 95508960, 95508960, 152500200, 89356542, 67779539, 98488176, 98488176, 144941209, 172143561],[2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2576595, 4151838, 4151838, 4151838, 2529964, 4151838, 4151838, 4151838, 2529964, 4455978, 5936689, 4025867, 4025867, 2666512, 2210486]⟩,
⟨49350,133083102258,22634972128,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 167039949, 167039949, 139486968, 88722845, 88722845, 88722845, 167039949, 88722845, 88722845, 88722845, 146945235, 83007569, 80404006, 96188437, 96188437, 146464293, 173185555],[2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2287777, 2287777, 2786316, 4487992, 4487992, 4487992, 2287777, 4487992, 4487992, 4487992, 2622493, 4812246, 4967129, 4123107, 4123107, 2633057, 2197898]⟩,
⟨29424,164366558514,47564579363,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 226965281, 202924353, 226965281, 170456466, 250671240, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476141, 111412188, 123887053, 123887053, 150205288, 175744899],[1838628, 1838628, 1838628, 1838628, 1838628, 1640604, 1838628, 1640604, 2230868, 1445339, 1838628, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 1838628, 2413767, 3535502, 3160663, 3160663, 2568191, 2166979]⟩,
⟨50208,134919872040,24027302245,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 175634361, 170456466, 146663745, 93287745, 93287745, 93287745, 175634361, 93287745, 93287745, 93287745, 170456466, 87278412, 86967597, 97735431, 97735431, 147256160, 173727299],[2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2168315, 2230868, 2628676, 4257374, 4257374, 4257374, 2168315, 4257374, 4257374, 4257374, 2230868, 4560965, 4576667, 4057696, 4057696, 2617314, 2191353]⟩,
⟨47855,137121182217,25240146804,0,0,0,0,[155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 183120766, 183120766, 152915279, 97264131, 97264131, 97264131, 170456466, 97264131, 97264131, 97264131, 170456466, 90998650, 81389015, 99082984, 99082984, 146583130, 173266856],[2474922, 2474922, 2474922, 2474922, 2474922, 2474922, 2474922, 2474922, 2077872, 2077872, 2523051, 4077624, 4077624, 4077624, 2230868, 4077624, 4077624, 4077624, 2230868, 4373019, 4908532, 4000717, 4000717, 2630447, 2196916]⟩,
⟨67749,140411213160,27052701219,0,0,0,0,[166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 162258673, 103207142, 103207142, 103207142, 146945235, 103207142, 103207142, 103207142, 166993692, 96558830, 74221250, 101097004, 101097004, 145718372, 172675245],[2288547, 2288547, 2288547, 2288547, 2288547, 2288547, 2288547, 2288547, 2288547, 2288547, 2367418, 3826335, 3826335, 3826335, 2622493, 3826335, 3826335, 3826335, 2288547, 4107446, 5400554, 3915558, 3915558, 2649442, 2204063]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_8_0_0 lg mn ≤ 124999173463848497 := by decide +kernel
theorem cert : Cert pk2_24_8_0_0 ![5000000000000,1490000000000,0,0] 124999173463848497 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_8_0_0 124999173463848497 ≤ 127475454451616372 := by decide +kernel
end pk2_24_8_0_0_v

namespace pk2_24_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1261017706927,0,0,289451011],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,43819726668,3114594621,118806240],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1061837233],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10988493676,0,272018437],
![0,0,0,0],
![0,467355951226,65244995393,1623352830],
![6002955452654,0,0,0],
![39946247518898,0,0,0],
![0,996675665817,67828524594,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3008468933988,140434674426,27058198778,370745698]
  | some i => match i.val with
    | 1 => ![448961419484,131852979647,16885126483,402054442]
    | 3 => ![414257555660,132201642515,16806248154,437450629]
    | 4 => ![414257555660,132201642515,16806248154,437450629]
    | 5 => ![2515578639338,133087623587,22625141320,450859734]
    | 7 => ![2784613363117,136780408738,25044840757,404275777]
    | 9 => ![2565381161934,137646409715,30775362856,441022822]
    | 10 => ![2780512233590,136713461198,25007956165,404890037]
    | 12 => ![2594247601707,134049789939,29041388764,435321108]
    | 13 => ![2747361886749,136172295099,24709801739,409855320]
    | 15 => ![3259079413219,133105379789,22639638607,450541342]
    | 16 => ![3655776564290,180176699965,48884642853,361401685]
    | 17 => ![3979547770972,134942446271,24032201006,421139979]
    | 18 => ![3966659468969,137144112033,25245231886,400938421]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131830904388,16881320958,140361184,2767113,103142248,3829079,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 65560191, 65560191, 65560191, 94917294, 65560191, 65560191, 65560191, 94917294, 61336986, 42186504, 94698049, 94698049, 141853527, 170031171],[4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 6138183, 6138183, 6138183, 4176855, 6138183, 6138183, 6138183, 4176855, 6577190, 9651273, 4186125, 4186125, 2734334, 2237952]⟩,
⟨67524,132179510944,16802455368,129511539,3005428,95169554,4166189,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 94271961, 94610423, 141750234, 169960505],[4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 6164734, 6164734, 6164734, 4272367, 6164734, 6164734, 6164734, 4272367, 6605086, 9859078, 4207651, 4190552, 2736602, 2239129]⟩,
⟨67524,132179510944,16802455368,129511539,3005428,95169554,4166189,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 94271961, 94610423, 141750234, 169960505],[4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 6164734, 6164734, 6164734, 4272367, 6164734, 6164734, 6164734, 4272367, 6605086, 9859078, 4207651, 4190552, 2736602, 2239129]⟩,
⟨52162,133065348924,22620465206,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 132653446, 84376293, 84376293, 84376293, 139634400, 84376293, 84376293, 84376293, 139634400, 78941008, 62061264, 101074617, 101074617, 144251326, 171671588],[2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2936415, 4730822, 4730822, 4730822, 2783077, 4730822, 4730822, 4730822, 2783077, 5068355, 6497478, 3916505, 3916505, 2681665, 2216188]⟩,
⟨53724,136757537662,25039769666,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 145123725, 92308209, 92308209, 92308209, 154567944, 92308209, 92308209, 92308209, 154567944, 86361972, 68698559, 103762655, 103762655, 145052085, 172219415],[2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2662503, 4306860, 4306860, 4306860, 2495522, 4306860, 4306860, 4306860, 2495522, 4612695, 5853252, 3802846, 3802846, 2664077, 2209570]⟩,
⟨51492,137623398774,30769373391,0,0,0,0,[142398830, 142398830, 142398830, 142398830, 142398830, 142398830, 142398830, 142398830, 142398830, 142398830, 142398830, 111093194, 111093194, 111093194, 142398830, 111093194, 111093194, 111093194, 142398830, 103936881, 63289930, 105200522, 110128677, 144399559, 171772999],[2722356, 2722356, 2722356, 2722356, 2722356, 2722356, 2722356, 2722356, 2722356, 2722356, 2722356, 3546596, 3546596, 3546596, 2722356, 3546596, 3546596, 3546596, 2722356, 3795480, 6371309, 3751533, 3580140, 2678410, 2214963]⟩,
⟨54930,136690600935,25002893746,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 144933634, 92187298, 92187298, 92187298, 154340304, 92187298, 92187298, 92187298, 154340304, 86248850, 68597383, 103721680, 103721680, 145039878, 172211064],[2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2666678, 4312968, 4312968, 4312968, 2499314, 4312968, 4312968, 4312968, 2499314, 4619425, 5862437, 3804579, 3804579, 2664345, 2209671]⟩,
⟨51440,134027359878,29035672001,0,0,0,0,[144001154, 144001154, 144001154, 144001154, 144001154, 144001154, 144001154, 144001154, 144001154, 144001154, 144001154, 103936881, 103936881, 103936881, 144001154, 103936881, 103936881, 103936881, 144001154, 98618965, 64002091, 105554941, 108202410, 144485477, 171831779],[2687161, 2687161, 2687161, 2687161, 2687161, 2687161, 2687161, 2687161, 2687161, 2687161, 2687161, 3795480, 3795480, 3795480, 2687161, 3795480, 3795480, 3795480, 2687161, 4020337, 6298180, 3739206, 3647132, 2676522, 2214253]⟩,
⟨59598,136149522239,24704748902,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 143397052, 91209931, 91209931, 91209931, 152500200, 91209931, 91209931, 91209931, 152500200, 85334443, 67779539, 103390461, 103390461, 144941209, 172143561],[2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2700430, 4362345, 4362345, 4362345, 2529964, 4362345, 4362345, 4362345, 2529964, 4673822, 5936689, 3818584, 3818584, 2666512, 2210486]⟩,
⟨49350,133083102258,22634972083,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 158946068, 158946068, 132728160, 84423816, 84423816, 84423816, 158946068, 84423816, 84423816, 84423816, 146945235, 78985470, 80404006, 101090722, 101090722, 146464293, 173185555],[2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2422596, 2422596, 2934774, 4727995, 4727995, 4727995, 2422596, 4727995, 4727995, 4727995, 2622493, 5065278, 4967129, 3915824, 3915824, 2633057, 2197898]⟩,
⟨29424,180146820067,48875823363,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476139, 90190826, 118588204, 130246231, 147645028, 173993337],[1838628, 2230868, 1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 2230868, 2413767, 4413830, 3309060, 2989290, 2610837, 2188139]⟩,
⟨50208,134919872040,24027302250,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 167540480, 167540480, 139904937, 88988717, 88988717, 88988717, 167540480, 88988717, 88988717, 88988717, 167540480, 83256313, 98178517, 102637716, 102637716, 148608706, 174652622],[2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2279439, 2279439, 2777135, 4474560, 4474560, 4474560, 2279439, 4474560, 4474560, 4474560, 2279439, 4797448, 4038961, 3850412, 3850412, 2594785, 2180175]⟩,
⟨47855,137121182217,25240146759,0,0,0,0,[155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 170456466, 170456466, 146156471, 92965103, 92965103, 92965103, 170456466, 92965103, 92965103, 92965103, 175026885, 86976551, 97860548, 103985269, 103985269, 148570345, 174626378],[2474922, 2474922, 2474922, 2474922, 2474922, 2474922, 2474922, 2474922, 2230868, 2230868, 2639819, 4273674, 4273674, 4273674, 2230868, 4273674, 4273674, 4273674, 2175653, 4576215, 4052405, 3793797, 3793797, 2595424, 2180492]⟩,
⟨67749,140411213160,27052701073,0,0,0,0,[166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 155499865, 98908114, 98908114, 98908114, 166993692, 98908114, 98908114, 98908114, 166993692, 92536730, 74221250, 105999289, 105999289, 145718372, 172675245],[2288547, 2288547, 2288547, 2288547, 2288547, 2288547, 2288547, 2288547, 2288547, 2288547, 2479999, 4008111, 4008111, 4008111, 2288547, 4008111, 4008111, 4008111, 2288547, 4295315, 5400554, 3723753, 3723753, 2649442, 2204063]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_24_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_8_8_0 lg mn ≤ 123864058359237350 := by decide +kernel
theorem cert : Cert pk2_24_8_8_0 ![5000000000000,1490000000000,0,0] 123864058359237350 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_8_8_0 123864058359237350 ≤ 126340339347005225 := by decide +kernel
end pk2_24_8_8_0_v

namespace pk2_25_16_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1261017706927,0,0,274597694],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![212558925085,95329757933,4934014867,80075204],
![0,0,0,0],
![0,0,0,0],
![0,0,0,951845672],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8893223130,0,247653037],
![0,0,0,0],
![0,313296054278,56415370096,2162782312],
![3048388197783,0,0,0],
![39512731459532,0,0,0],
![0,1147787554105,66400867290,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2814230776678,137263887149,25311219949,399839526]
  | some i => match i.val with
    | 1 => ![448961391759,131625341016,16936562347,402054400]
    | 3 => ![414257559751,132201206667,16806248280,437450629]
    | 4 => ![414257559751,132201206667,16806248280,437450629]
    | 5 => ![2515578639338,133087640848,22625141171,452435839]
    | 7 => ![2784613363117,136780408738,25044840732,404275777]
    | 9 => ![2702943945269,135447219760,28764829029,416508481]
    | 10 => ![2780512233590,136713461198,25007956140,404890081]
    | 12 => ![2596079496935,133974525694,29019483382,434959292]
    | 13 => ![2747361886749,136172295099,24709801714,409855320]
    | 15 => ![3865522222588,133105408156,22639638474,450541875]
    | 16 => ![5021719852186,181303833840,55227866096,361401685]
    | 17 => ![3298443984699,134942446271,24032201319,421139979]
    | 18 => ![3282605698460,136520007318,24901375222,406664940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131603302522,16932748515,140361184,2767113,103142248,3829079,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 106715987, 106715987, 106715987, 71692935, 71692935, 71692935, 106715987, 71692935, 71692935, 71692935, 106715987, 67074678, 47430497, 86967597, 86967601, 132401847, 160657571],[4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 3698827, 3698827, 3698827, 5601869, 5601869, 5601869, 3698827, 5601869, 5601869, 5601869, 3698827, 6000683, 8564820, 4576667, 4576667, 2941942, 2394088]⟩,
⟨67524,132179075167,16802455494,129511539,3005428,95169554,4166189,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 104789651, 104789651, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66675019, 46574327, 86562480, 86822836, 132298554, 160586905],[4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 3765822, 3765822, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 6036968, 8727021, 4600767, 4585279, 2944211, 2395265]⟩,
⟨67524,132179075167,16802455494,129511539,3005428,95169554,4166189,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 104789651, 104789651, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66675019, 46574327, 86562480, 86822836, 132298554, 160586905],[4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 3765822, 3765822, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 6036968, 8727021, 4600767, 4585279, 2944211, 2395265]⟩,
⟨52162,133065366181,22620465057,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 151433093, 151433093, 142030098, 90340427, 90340427, 90340427, 151433093, 90340427, 90340427, 90340427, 151433093, 84520952, 67305257, 91898900, 93287029, 134799646, 162297988],[2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2547739, 2547739, 2730455, 4406272, 4406272, 4406272, 2547739, 4406272, 4406272, 4406272, 2547739, 4722216, 5979749, 4327538, 4257410, 2889274, 2366763]⟩,
⟨53724,136757537662,25039769641,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 166366637, 166366637, 154500377, 98272342, 98272342, 98272342, 166366637, 98272342, 98272342, 98272342, 166366637, 91941915, 73942551, 95975063, 95975067, 135600405, 162845815],[2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2298992, 2298992, 2496648, 4034993, 4034993, 4034993, 2298992, 4034993, 4034993, 4034993, 2298992, 4325365, 5422745, 4132129, 4132129, 2871685, 2357638]⟩,
⟨51492,135424564004,28759164281,0,0,0,0,[150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 161833343, 161833343, 161833343, 109848589, 109848589, 109848589, 161833343, 109848589, 109848589, 109848589, 161833343, 103350729, 71927704, 95999907, 100107593, 135357323, 162679514],[2571033, 2571033, 2571033, 2571033, 2571033, 2571033, 2571033, 2571033, 2374503, 2374503, 2374503, 3589881, 3589881, 3589881, 2374503, 3589881, 3589881, 3589881, 2374503, 3820264, 5583175, 4131079, 3957394, 2877024, 2360408]⟩,
⟨54930,136690600935,25002893721,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 166138997, 166138997, 154310286, 98151432, 98151432, 98151432, 146945235, 98151432, 98151432, 98151432, 166138997, 91828794, 73841376, 95934088, 95934092, 135588198, 162837464],[2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2302784, 2302784, 2499814, 4040106, 4040106, 4040106, 2622493, 4040106, 4040106, 4040106, 2302784, 4331080, 5430801, 4133862, 4133862, 2871953, 2357777]⟩,
⟨51440,133952107789,29013770157,0,0,0,0,[144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 155901528, 155901528, 155901528, 105822216, 105822216, 105822216, 155901528, 105822216, 105822216, 105822216, 155901528, 104131727, 69291277, 93979369, 100390488, 135039250, 162461909],[2684927, 2684927, 2684927, 2684927, 2684927, 2684927, 2684927, 2684927, 2473309, 2473309, 2473309, 3729911, 3729911, 3729911, 2473309, 3729911, 3729911, 3729911, 2473309, 3788703, 5799439, 4222433, 3945432, 2884011, 2364033]⟩,
⟨59598,136149522239,24704748877,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 164298893, 164298893, 152773704, 97174065, 97174065, 97174065, 164298893, 97174065, 97174065, 97174065, 164298893, 90914386, 73023531, 95602869, 95602873, 135489529, 162769961],[2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2333434, 2333434, 2525409, 4081432, 4081432, 4081432, 2333434, 4081432, 4081432, 4081432, 2333434, 4377276, 5495921, 4147867, 4147867, 2874120, 2358902]⟩,
⟨49350,133083130620,22634971950,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 170174898, 170174898, 142104812, 90387950, 90387950, 90387950, 170174898, 90387950, 90387950, 90387950, 170174898, 84565413, 100609411, 91940558, 93303134, 138817639, 165046835],[2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2235558, 2235558, 2728814, 4403871, 4403871, 4403871, 2235558, 4403871, 4403871, 4403871, 2235558, 4719571, 3936175, 4325434, 4256596, 2801018, 2320976]⟩,
⟨29424,181273771901,55218022128,0,0,0,0,[250671240, 170456466, 202924353, 170456466, 202924353, 250671240, 170456466, 202924353, 250671240, 170456466, 250671240, 197214054, 197214054, 197214054, 202924353, 197214054, 146945235, 197214054, 202924353, 184510082, 129133695, 129133695, 129505314, 142258963, 167401164],[1445339, 2230868, 1838628, 2230868, 1838628, 1445339, 2230868, 1838628, 1445339, 2230868, 1445339, 1907613, 1907613, 1907613, 1838628, 1907613, 2622493, 1907613, 1838628, 2061088, 3013727, 3013727, 3005565, 2725428, 2281760]⟩,
⟨50208,134919872040,24027302563,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 178769310, 146945235, 149281589, 94952851, 94952851, 94952851, 146945235, 94952851, 94952851, 94952851, 178769310, 88836256, 86619150, 94850124, 94850129, 137129778, 163892112],[2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2130442, 2622493, 2583577, 4175351, 4175351, 4175351, 2622493, 4175351, 4175351, 4175351, 2130442, 4482263, 4597396, 4179695, 4179695, 2838092, 2340210]⟩,
⟨47855,136497178299,24896345629,0,0,0,0,[153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 184133552, 170456466, 153761007, 97802055, 97802055, 97802055, 184133552, 97802055, 97802055, 97802055, 170456466, 91501922, 86228407, 95815687, 95815692, 137082637, 163859861],[2510271, 2510271, 2510271, 2510271, 2510271, 2510271, 2510271, 2510271, 2065637, 2230868, 2508963, 4054879, 4054879, 4054879, 2065637, 4054879, 4054879, 4054879, 2230868, 4347593, 4620641, 4138868, 4138868, 2839127, 2340747]⟩,
⟨60285,137240937988,25306043581,0,0,0,0,[156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 168010637, 168010637, 155873202, 99145549, 99145549, 99145549, 168010637, 99145549, 99145549, 99145549, 168010637, 92758873, 74673236, 96270983, 96270987, 135688558, 162906124],[2468138, 2468138, 2468138, 2468138, 2468138, 2468138, 2468138, 2468138, 2271608, 2271608, 2473781, 3998072, 3998072, 3998072, 2271608, 3998072, 3998072, 3998072, 2271608, 4284092, 5364566, 4119617, 4119617, 2869748, 2356634]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_25_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_16_16_0 lg mn ≤ 119178925496587608 := by decide +kernel
theorem cert : Cert pk2_25_16_16_0 ![5000000000000,1490000000000,0,0] 119178925496587608 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_16_16_0 119178925496587608 ≤ 121571667156913543 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1261017706927,0,0,318251999],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,70832736494,4426055471,90005253],
![0,0,0,0],
![0,0,0,0],
![0,0,0,942793638],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7389632959,0,254677824],
![0,0,0,0],
![0,388921170627,56974776545,2111225204],
![4208434195771,0,0,0],
![40264662363282,0,0,0],
![0,1073188366104,70865368022,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2814230776678,137263887149,25311219850,399839526]
  | some i => match i.val with
    | 1 => ![448961402793,131853059137,16885126323,402054325]
    | 3 => ![414257555660,132201230910,16806248244,437450629]
    | 4 => ![414257555660,132201230910,16806248244,437450629]
    | 5 => ![2515578639338,133087623587,22625141205,450859734]
    | 7 => ![2784613363117,136780408738,25044840597,404275777]
    | 9 => ![2657878589731,134711548685,29423477258,423258537]
    | 10 => ![2780512233590,136713461198,25007956005,404890085]
    | 12 => ![2596079496935,133974490912,29019483704,434959292]
    | 13 => ![2747361886749,136172295099,24709801595,409855320]
    | 15 => ![3259079413219,133105379789,22639638488,450541342]
    | 16 => ![4029996571229,164393889372,47573186884,361401685]
    | 17 => ![3164134596177,134942446271,24032200955,421139979]
    | 18 => ![3260773806853,136520007318,24901375513,406664926]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131830983865,16881320798,140361184,2767113,103142248,3829079,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 69859219, 69859219, 69859219, 94917294, 69859219, 69859219, 69859219, 94917294, 65359085, 42186504, 86967597, 86967597, 137460021, 165674326],[4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 5747876, 5747876, 5747876, 4176855, 5747876, 5747876, 5747876, 4176855, 6158834, 9651273, 4576667, 4576667, 2830838, 2310524]⟩,
⟨67524,132179099406,16802455458,129511539,3005428,95169554,4166189,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 69600652, 69600652, 69600652, 92990958, 69600652, 69600652, 69600652, 92990958, 65117175, 41330334, 86457644, 86879971, 137356728, 165603660],[4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 5771351, 5771351, 5771351, 4272367, 5771351, 5771351, 5771351, 4272367, 6183675, 9859078, 4607004, 4581880, 2833107, 2311701]⟩,
⟨67524,132179099406,16802455458,129511539,3005428,95169554,4166189,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 69600652, 69600652, 69600652, 92990958, 69600652, 69600652, 69600652, 92990958, 65117175, 41330334, 86457644, 86879971, 137356728, 165603660],[4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 5771351, 5771351, 5771351, 4272367, 5771351, 5771351, 5771351, 4272367, 6183675, 9859078, 4607004, 4581880, 2833107, 2311701]⟩,
⟨52162,133065348924,22620465091,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139412254, 88675322, 88675322, 88675322, 139634400, 88675322, 88675322, 88675322, 139634400, 82963108, 62061264, 93344165, 93344165, 139857820, 165603660],[2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2787957, 4490393, 4490393, 4490393, 2783077, 4490393, 4490393, 4490393, 2783077, 4814891, 6497478, 4254523, 4254523, 2778170, 2311701]⟩,
⟨53724,136757537662,25039769506,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 151882533, 96607237, 96607237, 96607237, 154567944, 96607237, 96607237, 96607237, 154567944, 90384071, 68698559, 96032203, 96032203, 140658579, 167862570],[2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2540253, 4105399, 4105399, 4105399, 2495522, 4105399, 4105399, 4105399, 2495522, 4404067, 5853252, 4129713, 4129713, 2760581, 2274074]⟩,
⟨51492,134689011745,29417706133,0,0,0,0,[147533166, 147533166, 147533166, 147533166, 147533166, 147533166, 147533166, 147533166, 147533166, 147533166, 147533166, 110960662, 110960662, 110960662, 147533166, 110960662, 110960662, 110960662, 147533166, 103812890, 65571913, 100896419, 100896419, 140281363, 167604504],[2612700, 2612700, 2612700, 2612700, 2612700, 2612700, 2612700, 2612700, 2612700, 2612700, 2612700, 3551205, 3551205, 3551205, 2612700, 3551205, 3551205, 3551205, 2612700, 3800722, 6137118, 3924040, 3924040, 2768867, 2278373]⟩,
⟨54930,136690600935,25002893586,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 151237347, 96486327, 96486327, 96486327, 154340304, 96486327, 96486327, 96486327, 154340304, 90270950, 68597383, 95991228, 95991228, 140646372, 167854219],[2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2551000, 4110512, 4110512, 4110512, 2499314, 4110512, 4110512, 4110512, 2499314, 4409782, 5862437, 4131446, 4131446, 2760849, 2274213]⟩,
⟨51440,133952073013,29013770479,0,0,0,0,[144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 109636347, 109636347, 109636347, 144102835, 109636347, 109636347, 109636347, 144102835, 102573883, 64047284, 99988319, 100447624, 140097424, 167478664],[2684927, 2684927, 2684927, 2684927, 2684927, 2684927, 2684927, 2684927, 2684927, 2684927, 2684927, 3597262, 3597262, 3597262, 2684927, 3597262, 3597262, 3597262, 2684927, 3853111, 6293539, 3962437, 3943016, 2772907, 2280469]⟩,
⟨59598,136149522239,24704748758,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 149700765, 95508960, 95508960, 95508960, 152500200, 95508960, 95508960, 95508960, 152500200, 89356542, 67779539, 95660009, 95660009, 140547703, 167786716],[2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2576595, 4151838, 4151838, 4151838, 2529964, 4151838, 4151838, 4151838, 2529964, 4455978, 5936689, 4145451, 4145451, 2763016, 2275338]⟩,
⟨49350,133083102258,22634971964,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 146945235, 167039949, 139486968, 88722845, 88722845, 88722845, 167039949, 88722845, 88722845, 88722845, 146945235, 83007569, 80404006, 93360270, 93360270, 142070787, 168828710],[2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2622493, 2287777, 2786316, 4487992, 4487992, 4487992, 2287777, 4487992, 4487992, 4487992, 2622493, 4812246, 4967129, 4253710, 4253710, 2729561, 2257981]⟩,
⟨29424,164366558514,47564579204,0,0,0,0,[170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 223696514, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 99423126, 121058886, 121058886, 144365357, 170398504],[2230868, 2230868, 2230868, 1838628, 1838628, 1838628, 2230868, 1838628, 2230868, 1667529, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 3986335, 3239867, 3239867, 2679161, 2231833]⟩,
⟨50208,134919872040,24027302199,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 175634361, 175634361, 146663745, 93287745, 93287745, 93287745, 175634361, 93287745, 93287745, 93287745, 175634361, 87278412, 78061642, 94907264, 94907264, 141788192, 168635377],[2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2168315, 2168315, 2628676, 4257374, 4257374, 4257374, 2168315, 4257374, 4257374, 4257374, 2168315, 4560965, 5129198, 4177279, 4177279, 2735769, 2261202]⟩,
⟨47855,136497178299,24896345920,0,0,0,0,[153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 170456466, 180998603, 151143163, 96136949, 96136949, 96136949, 180998603, 96136949, 96136949, 96136949, 180998603, 89944078, 80445808, 95872828, 95872828, 142075830, 168832160],[2510271, 2510271, 2510271, 2510271, 2510271, 2510271, 2510271, 2510271, 2230868, 2103510, 2552569, 4125284, 4125284, 4125284, 2103510, 4125284, 4125284, 4125284, 2103510, 4426296, 4964643, 4136452, 4136452, 2729451, 2257924]⟩,
⟨60285,137240937988,25306043482,0,0,0,0,[156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 153255358, 97480444, 97480444, 97480444, 146945235, 97480444, 97480444, 97480444, 156211944, 91201028, 69429243, 96328123, 96328123, 140746732, 167922879],[2468138, 2468138, 2468138, 2468138, 2468138, 2468138, 2468138, 2468138, 2468138, 2468138, 2517386, 4068477, 4068477, 4068477, 2622493, 4068477, 4068477, 4068477, 2468138, 4362795, 5786913, 4117201, 4117201, 2758645, 2273070]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_0_0 lg mn ≤ 120028132959249709 := by decide +kernel
theorem cert : Cert pk2_25_24_0_0 ![5000000000000,1490000000000,0,0] 120028132959249709 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_0_0 120028132959249709 ≤ 122420874619575644 := by decide +kernel
end pk2_25_24_0_0_v

namespace pk2_25_24_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1261017706927,0,0,289451011],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,43819726668,3114594621,118806240],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1061837233],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10988493676,0,272018437],
![0,0,0,0],
![0,362399475232,52405366051,2324620971],
![2878844260245,0,0,0],
![39894834322155,0,0,0],
![0,1147871577934,72230291581,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2814230776678,137263887149,25311220101,399839526]
  | some i => match i.val with
    | 1 => ![448961391759,131852656952,16885126610,402054434]
    | 3 => ![414257571657,132201319820,16806248154,437451040]
    | 4 => ![414257571657,132201319820,16806248154,437451040]
    | 5 => ![2515578639338,133087623587,22625141447,450859734]
    | 7 => ![2784613363117,136780408738,25044840884,404275777]
    | 9 => ![2480219328738,139696979660,32020034029,457843762]
    | 10 => ![2780512233590,136713461198,25007955904,404890037]
    | 12 => ![2345158548234,139696979660,32020034029,484520572]
    | 13 => ![2747361886749,136172295099,24709801866,409855470]
    | 15 => ![3259079413219,133105379789,22639638734,450541342]
    | 16 => ![4212956242257,180176699965,48884642980,361401685]
    | 17 => ![3298443984699,134942446271,24032201083,421139979]
    | 18 => ![3146953863155,134538639917,25189139140,424844984]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131830581745,16881321085,140361184,2767113,103142248,3829079,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 65560191, 65560191, 65560191, 94917294, 65560191, 65560191, 65560191, 94917294, 61336986, 42186504, 80434564, 80434569, 132401847, 160657571],[4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 6138183, 6138183, 6138183, 4176855, 6138183, 6138183, 6138183, 4176855, 6577190, 9651273, 4965311, 4965311, 2941942, 2394088]⟩,
⟨67524,132179188301,16802455368,129511539,3005428,95169554,4166189,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 79861856, 80346943, 132298554, 160586905],[4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 6164734, 6164734, 6164734, 4272367, 6164734, 6164734, 6164734, 4272367, 6605086, 9859078, 5004641, 4971078, 2944211, 2395265]⟩,
⟨67524,132179188301,16802455368,129511539,3005428,95169554,4166189,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 79861856, 80346943, 132298554, 160586905],[4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 6164734, 6164734, 6164734, 4272367, 6164734, 6164734, 6164734, 4272367, 6605086, 9859078, 5004641, 4971078, 2944211, 2395265]⟩,
⟨52162,133065348924,22620465333,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 132653446, 84376293, 84376293, 84376293, 139634400, 84376293, 84376293, 84376293, 139634400, 78941008, 62061264, 86811132, 86811137, 134799646, 162297988],[2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2936415, 4730822, 4730822, 4730822, 2783077, 4730822, 4730822, 4730822, 2783077, 5068355, 6497478, 4585975, 4585975, 2889274, 2366763]⟩,
⟨53724,136757537662,25039769793,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 145123725, 92308209, 92308209, 92308209, 154567944, 92308209, 92308209, 92308209, 154567944, 86361972, 68698559, 89499170, 89499175, 135600405, 162845815],[2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2662503, 4306860, 4306860, 4306860, 2495522, 4306860, 4306860, 4306860, 2495522, 4612695, 5853252, 4448772, 4448772, 2871685, 2357638]⟩,
⟨51492,139673637537,32013843542,0,0,0,0,[137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 115173298, 115173298, 115173298, 137671685, 115173298, 115173298, 115173298, 137671685, 107754157, 61188925, 93977498, 97247899, 134694402, 162225987],[2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 3404697, 3404697, 3404697, 2826189, 3404697, 3404697, 3404697, 2826189, 3662722, 6594264, 4222527, 4078310, 2891585, 2367963]⟩,
⟨54930,136690600935,25002893485,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 144933634, 92187298, 92187298, 92187298, 154340304, 92187298, 92187298, 92187298, 154340304, 86248850, 68597383, 89458195, 89458199, 135588198, 162837464],[2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2666678, 4312968, 4312968, 4312968, 2499314, 4312968, 4312968, 4312968, 2499314, 4619425, 5862437, 4450842, 4450842, 2871953, 2357777]⟩,
⟨51440,139673637537,32013836193,0,0,0,0,[130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 115173298, 115173298, 115173298, 130174742, 115173298, 115173298, 115173298, 130174742, 107754157, 57856868, 91609046, 97247899, 134292405, 161950967],[2990860, 2990860, 2990860, 2990860, 2990860, 2990860, 2990860, 2990860, 2990860, 2990860, 2990860, 3404697, 3404697, 3404697, 2990860, 3404697, 3404697, 3404697, 2990860, 3662722, 6985438, 4342182, 4078310, 2900415, 2372544]⟩,
⟨59598,136149522239,24704749029,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 142276038, 91209931, 91209931, 91209931, 152500200, 91209931, 91209931, 91209931, 152500200, 85334443, 67779539, 89126976, 89126981, 135489529, 162769961],[2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2725053, 4362345, 4362345, 4362345, 2529964, 4362345, 4362345, 4362345, 2529964, 4673822, 5936689, 4467576, 4467575, 2874120, 2358902]⟩,
⟨49350,133083102258,22634972210,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 158946068, 158946068, 132728160, 84423816, 84423816, 84423816, 158946068, 84423816, 84423816, 84423816, 158946068, 78985470, 80404006, 86827237, 86827242, 137012613, 163811955],[2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2422596, 2422596, 2934774, 4727995, 4727995, 4727995, 2422596, 4727995, 4727995, 4727995, 2422596, 5065278, 4967129, 4585017, 4585017, 2840665, 2341545]⟩,
⟨29424,180146820067,48875823490,0,0,0,0,[202924353, 233852213, 233852213, 170456466, 233852213, 202924353, 170456466, 233852213, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476139, 103936881, 115982746, 115982751, 139851747, 165754304],[1838628, 1583877, 1583877, 2230868, 1583877, 1838628, 2230868, 1583877, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 1838628, 2413767, 3795480, 3382028, 3382028, 2778303, 2309192]⟩,
⟨50208,134919872040,24027302327,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 167540480, 167540480, 139904937, 88988717, 88988717, 88988717, 167540480, 88988717, 88988717, 88988717, 167540480, 83256313, 81375157, 88374231, 88374236, 137129778, 163892112],[2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2279439, 2279439, 2777135, 4474560, 4474560, 4474560, 2279439, 4474560, 4474560, 4474560, 2279439, 4797448, 4909356, 4505604, 4505604, 2838092, 2340210]⟩,
⟨47855,134516130904,25184063072,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 170456466, 174680700, 145867389, 92781227, 92781227, 92781227, 174680700, 92781227, 92781227, 92781227, 174680700, 86804520, 77637782, 89659471, 89659475, 136678881, 163583637],[2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2230868, 2179836, 2646168, 4282963, 4282963, 4282963, 2179836, 4282963, 4282963, 4282963, 2179836, 4586369, 5158525, 4440674, 4440674, 2847996, 2345348]⟩,
⟨60285,137240937988,25306043733,0,0,0,0,[156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 146496550, 93181415, 93181415, 93181415, 156211944, 93181415, 93181415, 93181415, 156211944, 87178929, 69429243, 89795090, 89795095, 135688558, 162906124],[2468138, 2468138, 2468138, 2468138, 2468138, 2468138, 2468138, 2468138, 2468138, 2468138, 2632349, 4262746, 4262746, 4262746, 2468138, 4262746, 4262746, 4262746, 2468138, 4565991, 5786913, 4433823, 4433822, 2869748, 2356634]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_25_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_24_0 lg mn ≤ 117155487095313928 := by decide +kernel
theorem cert : Cert pk2_25_24_24_0 ![5000000000000,1490000000000,0,0] 117155487095313928 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_24_0 117155487095313928 ≤ 119548228755639863 := by decide +kernel
end pk2_25_24_24_0_v

namespace pk2_25_24_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1261017706927,0,0,289451011],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,43819726668,3114594621,118806240],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1061837233],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10988493676,0,272018437],
![0,0,0,0],
![0,412335319735,58286237395,1974840996],
![4208434195771,0,0,0],
![40264662363282,0,0,0],
![0,1073188366104,70865368022,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2814230776678,137263887149,25311219814,399839526]
  | some i => match i.val with
    | 1 => ![448961402793,131853059137,16885126323,402054316]
    | 3 => ![414257555660,132201230910,16806248154,437450629]
    | 4 => ![414257555660,132201230910,16806248154,437450629]
    | 5 => ![2515578639338,133087623587,22625141160,450859734]
    | 7 => ![2784613363117,136780408738,25044840619,404275777]
    | 9 => ![2480219328738,139696979660,32020034222,457843762]
    | 10 => ![2780512233590,136713461198,25007956005,404890037]
    | 12 => ![2345158548234,139696979660,32020034222,484520572]
    | 13 => ![2747361886749,136172295099,24709801669,409855470]
    | 15 => ![3525126786164,133105379789,22639638447,450541342]
    | 16 => ![3838471227824,180176699965,48884642700,361401685]
    | 17 => ![3298443984699,134942446271,24032201006,421139979]
    | 18 => ![3114958830877,136520007318,24901375513,406664926]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131830983865,16881320798,140361184,2767113,103142248,3829079,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 65560191, 65560191, 65560191, 94917294, 65560191, 65560191, 65560191, 94917294, 61336986, 42186504, 86967597, 86967597, 137460021, 165674326],[4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 6138183, 6138183, 6138183, 4176855, 6138183, 6138183, 6138183, 4176855, 6577190, 9651273, 4576667, 4576667, 2830838, 2310524]⟩,
⟨67524,132179099406,16802455368,129511539,3005428,95169554,4166189,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 86457644, 86879971, 137356728, 165603660],[4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 6164734, 6164734, 6164734, 4272367, 6164734, 6164734, 6164734, 4272367, 6605086, 9859078, 4607004, 4581880, 2833107, 2311701]⟩,
⟨67524,132179099406,16802455368,129511539,3005428,95169554,4166189,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 86457644, 86879971, 137356728, 165603660],[4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 6164734, 6164734, 6164734, 4272367, 6164734, 6164734, 6164734, 4272367, 6605086, 9859078, 4607004, 4581880, 2833107, 2311701]⟩,
⟨52162,133065348924,22620465046,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 132653446, 84376293, 84376293, 84376293, 139634400, 84376293, 84376293, 84376293, 139634400, 78941008, 62061264, 93344165, 93344165, 139857820, 167314743],[2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2936415, 4730822, 4730822, 4730822, 2783077, 4730822, 4730822, 4730822, 2783077, 5068355, 6497478, 4254523, 4254523, 2778170, 2283199]⟩,
⟨53724,136757537662,25039769528,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 145123725, 92308209, 92308209, 92308209, 154567944, 92308209, 92308209, 92308209, 154567944, 86361972, 68698559, 96032203, 96032203, 140658579, 167862570],[2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2662503, 4306860, 4306860, 4306860, 2495522, 4306860, 4306860, 4306860, 2495522, 4612695, 5853252, 4129713, 4129713, 2760581, 2274074]⟩,
⟨51492,139673637537,32013843735,0,0,0,0,[137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 115173298, 115173298, 115173298, 137671685, 115173298, 115173298, 115173298, 137671685, 107754157, 61188925, 98285823, 103780928, 139752576, 167242742],[2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 3404697, 3404697, 3404697, 2826189, 3404697, 3404697, 3404697, 2826189, 3662722, 6594264, 4034423, 3802074, 2780481, 2284399]⟩,
⟨54930,136690600935,25002893586,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 144933634, 92187298, 92187298, 92187298, 154340304, 92187298, 92187298, 92187298, 154340304, 86248850, 68597383, 95991228, 95991228, 140646372, 167854219],[2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2666678, 4312968, 4312968, 4312968, 2499314, 4312968, 4312968, 4312968, 2499314, 4619425, 5862437, 4131446, 4131446, 2760849, 2274213]⟩,
⟨51440,139673637537,32013836386,0,0,0,0,[130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 115173298, 115173298, 115173298, 130174742, 115173298, 115173298, 115173298, 130174742, 107754157, 57856868, 96301182, 103780928, 139350579, 165603660],[2990860, 2990860, 2990860, 2990860, 2990860, 2990860, 2990860, 2990860, 2990860, 2990860, 2990860, 3404697, 3404697, 3404697, 2990860, 3404697, 3404697, 3404697, 2990860, 3662722, 6985438, 4118340, 3802074, 2789311, 2311701]⟩,
⟨59598,136149522239,24704748832,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 142276038, 91209931, 91209931, 91209931, 152500200, 91209931, 91209931, 91209931, 152500200, 85334443, 67779539, 95660009, 95660009, 140547703, 167786716],[2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2725053, 4362345, 4362345, 4362345, 2529964, 4362345, 4362345, 4362345, 2529964, 4673822, 5936689, 4145451, 4145451, 2763016, 2275338]⟩,
⟨49350,133083102258,22634971923,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 158946068, 158946068, 132728160, 84423816, 84423816, 84423816, 158946068, 84423816, 84423816, 84423816, 158946068, 78985470, 86967597, 93360270, 93360270, 142862654, 169370454],[2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2422596, 2422596, 2934774, 4727995, 4727995, 4727995, 2422596, 4727995, 4727995, 4727995, 2422596, 5065278, 4576667, 4253710, 4253710, 2712168, 2248958]⟩,
⟨29424,180146820067,48875823210,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 213065353, 202924353, 202924353, 170456466, 202924353, 202924353, 146945235, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 94698049, 118244535, 122515779, 143795298, 170008507],[2230868, 2230868, 2230868, 2230868, 2230868, 1755097, 1838628, 1838628, 2230868, 1838628, 1838628, 2622493, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 4186125, 3318685, 3199066, 2691682, 2238330]⟩,
⟨50208,134919872040,24027302250,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 167540480, 167540480, 139904937, 88988717, 88988717, 88988717, 167540480, 88988717, 88988717, 88988717, 167540480, 83256313, 81375157, 94907264, 94907264, 142187952, 168908867],[2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2279439, 2279439, 2777135, 4474560, 4474560, 4474560, 2279439, 4474560, 4474560, 4474560, 2279439, 4797448, 4909356, 4177279, 4177279, 2726988, 2256646]⟩,
⟨47855,136497178299,24896345920,0,0,0,0,[153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 172904722, 146945235, 144384355, 91837921, 91837921, 91837921, 172904722, 91837921, 91837921, 91837921, 172904722, 85921979, 76848439, 95872828, 95872828, 141641824, 168535242],[2510271, 2510271, 2510271, 2510271, 2510271, 2510271, 2510271, 2510271, 2201291, 2622493, 2678743, 4330619, 4330619, 4330619, 2201291, 4330619, 4330619, 4330619, 2201291, 4638870, 5213140, 4136452, 4136452, 2738984, 2262870]⟩,
⟨60285,137240937988,25306043446,0,0,0,0,[156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 146496550, 93181415, 93181415, 93181415, 146945235, 93181415, 93181415, 93181415, 156211944, 87178929, 69429243, 96328123, 96328123, 140746732, 167922879],[2468138, 2468138, 2468138, 2468138, 2468138, 2468138, 2468138, 2468138, 2468138, 2468138, 2632349, 4262746, 4262746, 4262746, 2622493, 4262746, 4262746, 4262746, 2468138, 4565991, 5786913, 4117201, 4117201, 2758645, 2273070]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_25_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_8_0 lg mn ≤ 118953468484993650 := by decide +kernel
theorem cert : Cert pk2_25_24_8_0 ![5000000000000,1490000000000,0,0] 118953468484993650 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_8_0 118953468484993650 ≤ 121346210145319585 := by decide +kernel
end pk2_25_24_8_0_v

namespace pk2_25_25_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1261017706927,0,0,289451011],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,43819726668,3114594621,118806240],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1061837233],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10988493676,0,272018437],
![0,0,0,0],
![0,362399475232,52405366051,2324620971],
![2878844260245,0,0,0],
![39894834322155,0,0,0],
![0,1147871577934,72230291581,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2657882518486,134711608516,23905023342,423257889]
  | some i => match i.val with
    | 1 => ![448961391759,131852656952,16885126610,402054434]
    | 3 => ![414257571657,132201319820,16806248154,437451040]
    | 4 => ![414257571657,132201319820,16806248154,437451040]
    | 5 => ![2515578639338,133087623587,22625141447,450859734]
    | 7 => ![2784613363117,136780408738,25044840884,404275777]
    | 9 => ![2480219328738,139696979660,32020034029,457843762]
    | 10 => ![2780512233590,136713461198,25007955904,404890037]
    | 12 => ![2345158548234,139696979660,32020034029,484520572]
    | 13 => ![2747361886749,136172295099,24709801866,409855320]
    | 15 => ![3306216237856,133105379789,22639638734,450541342]
    | 16 => ![3735067751956,180176699965,48884642980,361401685]
    | 17 => ![2787203395104,134942446271,24032201083,421139979]
    | 18 => ![2657403281827,134703787710,25165154029,423329668]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131830581745,16881321085,140361184,2767113,103142248,3829079,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 65560191, 65560191, 65560191, 94917294, 65560191, 65560191, 65560191, 94917294, 61336986, 42186504, 80434564, 80434569, 132401847, 160657571],[4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 6138183, 6138183, 6138183, 4176855, 6138183, 6138183, 6138183, 4176855, 6577190, 9651273, 4965311, 4965311, 2941942, 2394088]⟩,
⟨67524,132179188301,16802455368,129511539,3005428,95169554,4166189,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 79861856, 80346943, 132298554, 160586905],[4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 6164734, 6164734, 6164734, 4272367, 6164734, 6164734, 6164734, 4272367, 6605086, 9859078, 5004641, 4971078, 2944211, 2395265]⟩,
⟨67524,132179188301,16802455368,129511539,3005428,95169554,4166189,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 79861856, 80346943, 132298554, 160586905],[4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 6164734, 6164734, 6164734, 4272367, 6164734, 6164734, 6164734, 4272367, 6605086, 9859078, 5004641, 4971078, 2944211, 2395265]⟩,
⟨52162,133065348924,22620465333,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 132653446, 84376293, 84376293, 84376293, 139634400, 84376293, 84376293, 84376293, 139634400, 78941008, 62061264, 86811132, 86811137, 134799646, 162297988],[2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2936415, 4730822, 4730822, 4730822, 2783077, 4730822, 4730822, 4730822, 2783077, 5068355, 6497478, 4585975, 4585975, 2889274, 2366763]⟩,
⟨53724,136757537662,25039769793,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 145123725, 92308209, 92308209, 92308209, 154567944, 92308209, 92308209, 92308209, 154567944, 86361972, 68698559, 89499170, 89499175, 135600405, 162845815],[2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2662503, 4306860, 4306860, 4306860, 2495522, 4306860, 4306860, 4306860, 2495522, 4612695, 5853252, 4448772, 4448772, 2871685, 2357638]⟩,
⟨51492,139673637537,32013843542,0,0,0,0,[137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 115173298, 115173298, 115173298, 137671685, 115173298, 115173298, 115173298, 137671685, 107754157, 61188925, 93977498, 97247899, 134694402, 162225987],[2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 3404697, 3404697, 3404697, 2826189, 3404697, 3404697, 3404697, 2826189, 3662722, 6594264, 4222527, 4078310, 2891585, 2367963]⟩,
⟨54930,136690600935,25002893485,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 144933634, 92187298, 92187298, 92187298, 154340304, 92187298, 92187298, 92187298, 154340304, 86248850, 68597383, 89458195, 89458199, 135588198, 162837464],[2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2666678, 4312968, 4312968, 4312968, 2499314, 4312968, 4312968, 4312968, 2499314, 4619425, 5862437, 4450842, 4450842, 2871953, 2357777]⟩,
⟨51440,139673637537,32013836193,0,0,0,0,[130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 115173298, 115173298, 115173298, 130174742, 115173298, 115173298, 115173298, 130174742, 107754157, 57856868, 91609046, 97247899, 134292405, 161950967],[2990860, 2990860, 2990860, 2990860, 2990860, 2990860, 2990860, 2990860, 2990860, 2990860, 2990860, 3404697, 3404697, 3404697, 2990860, 3404697, 3404697, 3404697, 2990860, 3662722, 6985438, 4342182, 4078310, 2900415, 2372544]⟩,
⟨59598,136149522239,24704749029,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 143397052, 91209931, 91209931, 91209931, 152500200, 91209931, 91209931, 91209931, 152500200, 85334443, 67779539, 89126976, 89126981, 135489529, 162769961],[2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2700430, 4362345, 4362345, 4362345, 2529964, 4362345, 4362345, 4362345, 2529964, 4673822, 5936689, 4467576, 4467575, 2874120, 2358902]⟩,
⟨49350,133083102258,22634972210,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 158946068, 158946068, 132728160, 84423816, 84423816, 84423816, 158946068, 84423816, 84423816, 84423816, 158946068, 78985470, 81566907, 86827237, 86827242, 137152912, 163907938],[2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2422596, 2422596, 2934774, 4727995, 4727995, 4727995, 2422596, 4727995, 4727995, 4727995, 2422596, 5065278, 4897949, 4585017, 4585017, 2837584, 2339946]⟩,
⟨29424,180146820067,48875823490,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 207325649, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 207325649, 159476139, 92147006, 115982746, 115982751, 138429352, 164781195],[1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 1838628, 2230868, 1838628, 1838628, 1802375, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1802375, 2413767, 4315004, 3382028, 3382028, 2809546, 2325401]⟩,
⟨50208,134919872040,24027302327,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 154711708, 154711708, 139904937, 88988717, 88988717, 88988717, 154711708, 88988717, 88988717, 88988717, 154711708, 83256313, 68762455, 88374231, 88374236, 135608114, 162851089],[2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2493128, 2493128, 2777135, 4474560, 4474560, 4474560, 2493128, 4474560, 4474560, 4474560, 2493128, 4797448, 5847451, 4505604, 4505604, 2871515, 2357550]⟩,
⟨47855,134681252025,25160081834,0,0,0,0,[147506791, 147506791, 147506791, 147506791, 147506791, 147506791, 147506791, 147506791, 146945235, 147506791, 145743777, 92702602, 92702602, 92702602, 147506791, 92702602, 92702602, 92702602, 147506791, 86730960, 65560191, 89632826, 89632830, 135221775, 162586781],[2613139, 2613139, 2613139, 2613139, 2613139, 2613139, 2613139, 2613139, 2622493, 2613139, 2648883, 4286935, 4286935, 4286935, 2613139, 4286935, 4286935, 4286935, 2613139, 4590745, 6138183, 4442020, 4442020, 2880001, 2361953]⟩,
⟨54277,134689071567,23900105629,0,0,0,0,[147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 139249508, 88571821, 88571821, 88571821, 147533388, 88571821, 88571821, 88571821, 147533388, 82866272, 65572012, 88232950, 88232954, 135223201, 162587757],[2612696, 2612696, 2612696, 2612696, 2612696, 2612696, 2612696, 2612696, 2612696, 2612696, 2791531, 4495622, 4495622, 4495622, 2612696, 4495622, 4495622, 4495622, 2612696, 4820651, 6137109, 4512742, 4512742, 2879970, 2361937]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_25_25_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_25_24_0 lg mn ≤ 114619275927391219 := by decide +kernel
theorem cert : Cert pk2_25_25_24_0 ![5000000000000,1490000000000,0,0] 114619275927391219 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_25_24_0 114619275927391219 ≤ 116944774249122410 := by decide +kernel
end pk2_25_25_24_0_v

namespace pk2_25_25_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1261017706927,0,0,289451011],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,43819726668,3114594621,118806240],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1061837233],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10988493676,0,272018437],
![0,0,0,0],
![0,412335319735,58286237395,1974840996],
![4208434195771,0,0,0],
![40264662363282,0,0,0],
![0,1073188366104,70865368022,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2657882518486,134711608516,23905023444,423257889]
  | some i => match i.val with
    | 1 => ![448961402793,131853059137,16885126323,402054316]
    | 3 => ![414257555660,132201230910,16806248154,437450629]
    | 4 => ![414257555660,132201230910,16806248154,437450629]
    | 5 => ![2515578639338,133087623587,22625141160,450859734]
    | 7 => ![2784613363117,136780408738,25044840619,404275777]
    | 9 => ![2480219328738,139696979660,32020034222,457843762]
    | 10 => ![2780512233590,136713461198,25007956005,404890037]
    | 12 => ![2366181270878,139282824816,31768642249,480368199]
    | 13 => ![2747361886749,136172295099,24709801669,409855320]
    | 15 => ![3259079413219,133105379789,22639638447,450541342]
    | 16 => ![4668410809203,180176699965,48884642700,361401685]
    | 17 => ![2787203395104,134942446271,24032201006,421139979]
    | 18 => ![2657403281827,134703787710,25165154130,423329668]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131830983865,16881320798,140361184,2767113,103142248,3829079,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 65560191, 65560191, 65560191, 94917294, 65560191, 65560191, 65560191, 94917294, 61336986, 42186504, 86967597, 86967597, 137460021, 165674326],[4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 6138183, 6138183, 6138183, 4176855, 6138183, 6138183, 6138183, 4176855, 6577190, 9651273, 4576667, 4576667, 2830838, 2310524]⟩,
⟨67524,132179099406,16802455368,129511539,3005428,95169554,4166189,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 86457644, 86879971, 137356728, 165603660],[4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 6164734, 6164734, 6164734, 4272367, 6164734, 6164734, 6164734, 4272367, 6605086, 9859078, 4607004, 4581880, 2833107, 2311701]⟩,
⟨67524,132179099406,16802455368,129511539,3005428,95169554,4166189,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 86457644, 86879971, 137356728, 165603660],[4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 6164734, 6164734, 6164734, 4272367, 6164734, 6164734, 6164734, 4272367, 6605086, 9859078, 4607004, 4581880, 2833107, 2311701]⟩,
⟨52162,133065348924,22620465046,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 132653446, 84376293, 84376293, 84376293, 139634400, 84376293, 84376293, 84376293, 139634400, 78941008, 62061264, 93344165, 93344165, 139857820, 167314743],[2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2936415, 4730822, 4730822, 4730822, 2783077, 4730822, 4730822, 4730822, 2783077, 5068355, 6497478, 4254523, 4254523, 2778170, 2283199]⟩,
⟨53724,136757537662,25039769528,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 145123725, 92308209, 92308209, 92308209, 154567944, 92308209, 92308209, 92308209, 154567944, 86361972, 68698559, 96032203, 96032203, 140658579, 167862570],[2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2662503, 4306860, 4306860, 4306860, 2495522, 4306860, 4306860, 4306860, 2495522, 4612695, 5853252, 4129713, 4129713, 2760581, 2274074]⟩,
⟨51492,139673637537,32013843735,0,0,0,0,[137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 115173298, 115173298, 115173298, 137671685, 115173298, 115173298, 115173298, 137671685, 107754157, 61188925, 98285823, 103780928, 139752576, 167242742],[2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 2826189, 3404697, 3404697, 3404697, 2826189, 3404697, 3404697, 3404697, 2826189, 3662722, 6594264, 4034423, 3802074, 2780481, 2284399]⟩,
⟨54930,136690600935,25002893586,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 144933634, 92187298, 92187298, 92187298, 154340304, 92187298, 92187298, 92187298, 154340304, 86248850, 68597383, 95991228, 95991228, 140646372, 167854219],[2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2666678, 4312968, 4312968, 4312968, 2499314, 4312968, 4312968, 4312968, 2499314, 4619425, 5862437, 4131446, 4131446, 2760849, 2274213]⟩,
⟨51440,139259549582,31762485015,0,0,0,0,[131341665, 131341665, 131341665, 131341665, 131341665, 131341665, 131341665, 131341665, 131341665, 131341665, 131341665, 114349221, 114349221, 114349221, 131341665, 114349221, 114349221, 114349221, 131341665, 106983165, 58375513, 96610098, 103501657, 139413151, 167010530],[2965229, 2965229, 2965229, 2965229, 2965229, 2965229, 2965229, 2965229, 2965229, 2965229, 2965229, 3433357, 3433357, 3433357, 2965229, 3433357, 3433357, 3433357, 2965229, 3689535, 6918699, 4105278, 3813882, 2787937, 2288267]⟩,
⟨59598,136149522239,24704748832,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 143397052, 91209931, 91209931, 91209931, 152500200, 91209931, 91209931, 91209931, 152500200, 85334443, 67779539, 95660009, 95660009, 140547703, 167786716],[2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2700430, 4362345, 4362345, 4362345, 2529964, 4362345, 4362345, 4362345, 2529964, 4673822, 5936689, 4145451, 4145451, 2763016, 2275338]⟩,
⟨49350,133083102258,22634971923,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 158946068, 158946068, 132728160, 84423816, 84423816, 84423816, 158946068, 84423816, 84423816, 84423816, 158946068, 78985470, 80404006, 93360270, 93360270, 142070787, 168828710],[2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2422596, 2422596, 2934774, 4727995, 4727995, 4727995, 2422596, 4727995, 4727995, 4727995, 2422596, 5065278, 4967129, 4253710, 4253710, 2729561, 2257981]⟩,
⟨29424,180146820067,48875823210,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 250671240, 250671240, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 115173298, 122515779, 122515779, 146265543, 171698487],[1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 2230868, 1838628, 1838628, 1445339, 1445339, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 3404697, 3199066, 3199066, 2637423, 2215863]⟩,
⟨50208,134919872040,24027302250,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 154711708, 154711708, 139904937, 88988717, 88988717, 88988717, 154711708, 88988717, 88988717, 88988717, 154711708, 83256313, 68762455, 94907264, 94907264, 140666288, 167867844],[2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2493128, 2493128, 2777135, 4474560, 4474560, 4474560, 2493128, 4474560, 4474560, 4474560, 2493128, 4797448, 5847451, 4177279, 4177279, 2760412, 2273986]⟩,
⟨47855,134681252025,25160081935,0,0,0,0,[147506791, 147506791, 147506791, 147506791, 147506791, 147506791, 147506791, 147506791, 147506791, 147506791, 145743777, 92702602, 92702602, 92702602, 147506791, 92702602, 92702602, 92702602, 147506791, 86730960, 65560191, 96165859, 96165859, 140279949, 167603536],[2613139, 2613139, 2613139, 2613139, 2613139, 2613139, 2613139, 2613139, 2613139, 2613139, 2648883, 4286935, 4286935, 4286935, 2613139, 4286935, 4286935, 4286935, 2613139, 4590745, 6138183, 4124062, 4124062, 2768898, 2278389]⟩,
⟨54277,134689071567,23900105730,0,0,0,0,[147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 139249508, 88571821, 88571821, 88571821, 147533388, 88571821, 88571821, 88571821, 147533388, 82866272, 65572012, 94765983, 94765983, 140281375, 167604512],[2612696, 2612696, 2612696, 2612696, 2612696, 2612696, 2612696, 2612696, 2612696, 2612696, 2791531, 4495622, 4495622, 4495622, 2612696, 4495622, 4495622, 4495622, 2612696, 4820651, 6137109, 4183253, 4183253, 2768866, 2278373]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_25_25_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_25_8_0 lg mn ≤ 116417257342811021 := by decide +kernel
theorem cert : Cert pk2_25_25_8_0 ![5000000000000,1490000000000,0,0] 116417257342811021 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_25_8_0 116417257342811021 ≤ 118742755664542212 := by decide +kernel
end pk2_25_25_8_0_v

namespace pk2_28_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531645933463,110814819203,1276140765,167313564],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1018508489],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8983418566,195791768,232802982],
![0,0,0,0],
![0,413522355026,69663715525,1542202642],
![6049180484046,0,0,0],
![39840303583257,0,0,0],
![0,993736430587,63193118772,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223932344419,127577716588,24836429740,407746484]
  | some i => match i.val with
    | 1 => ![448961423511,123984456520,18665596026,402054942]
    | 3 => ![414257560091,123984456520,18665596026,437450629]
    | 4 => ![414257560091,123984456520,18665596026,437450629]
    | 5 => ![1829779928142,119870272456,20434616491,539280800]
    | 7 => ![2008805453508,123005051710,22433935749,455058658]
    | 9 => ![1823245067767,121208628699,25790577942,503962852]
    | 10 => ![2006927017339,122969393550,22412957262,455646620]
    | 12 => ![1704201682122,120130492155,25929636142,541187889]
    | 13 => ![2010902486176,123044875271,22457356371,454544322]
    | 15 => ![3306825385751,119752088013,20332657167,543590829]
    | 16 => ![4136764956778,169893452062,52381757101,361401685]
    | 17 => ![2993480721716,121430170871,21507644475,493918379]
    | 18 => ![2993480721716,125344171644,23827368836,424844984]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,123963652085,18661502942,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 95998810, 99759884, 141853527, 169960505],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 3214233, 3214233, 3844708, 6157704, 6157704, 6157704, 3214233, 6157704, 6157704, 6157704, 3214233, 6528455, 9320810, 4131125, 3972096, 2734334, 2239129]⟩,
⟨67524,123963652085,18661502942,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 95572722, 99759884, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 3281221, 3281221, 3844708, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6528455, 9512787, 4149141, 3972096, 2736602, 2239129]⟩,
⟨67524,123963652085,18661502942,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 95572722, 99759884, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 3281221, 3281221, 3844708, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6528455, 9512787, 4149141, 3972096, 2736602, 2239129]⟩,
⟨52162,119850132492,20430294164,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 133991162, 133991162, 111889526, 71169036, 71169036, 71169036, 133991162, 71169036, 71169036, 71169036, 135199520, 67185000, 58258197, 101725084, 101725084, 143614755, 171236088],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 2907032, 2907032, 3518901, 5643583, 5643583, 5643583, 2907032, 5643583, 5643583, 5643583, 2880490, 5990667, 6933795, 3889001, 3889001, 2695648, 2221449]⟩,
⟨53724,122984405457,22429286339,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 146330266, 146330266, 122193314, 77722921, 77722921, 77722921, 146330266, 77722921, 77722921, 77722921, 147538624, 73316702, 62674894, 103946123, 103946123, 144147609, 171600632],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2636001, 2636001, 3208097, 5152635, 5152635, 5152635, 2636001, 5152635, 5152635, 5152635, 2612609, 5472578, 6434466, 3795158, 3795158, 2683944, 2217045]⟩,
⟨51492,121188272582,25785393558,0,0,0,0,[125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 162307884, 162307884, 139492267, 88726189, 88726189, 88726189, 162307884, 88726189, 88726189, 88726189, 162307884, 83611171, 58096978, 103183706, 107675008, 143595304, 171222781],[3110874, 3110874, 3110874, 3110874, 3110874, 3110874, 3110874, 3110874, 2366598, 2366598, 2786199, 4487823, 4487823, 4487823, 2366598, 4487823, 4487823, 4487823, 2366598, 4776338, 6954540, 3827326, 3665474, 2696075, 2221610]⟩,
⟨54930,122948753056,22408313954,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 146200794, 146200794, 122085199, 77654152, 77654152, 77654152, 146200794, 77654152, 77654152, 77654152, 147409152, 73252363, 62628550, 103922818, 103922818, 144142018, 171596807],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2638845, 2638845, 3211125, 5157393, 5157393, 5157393, 2638845, 5157393, 5157393, 5157393, 2614766, 5477701, 6439225, 3796074, 3796074, 2684066, 2217092]⟩,
⟨51440,120110310165,25924421950,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 140208924, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84037648, 55160083, 101722110, 105402705, 143240981, 170980377],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 2503267, 2503267, 2770458, 4738874, 4738874, 4738874, 2503267, 4738874, 4738874, 4738874, 2503267, 4750967, 7335037, 3889127, 3744501, 2703858, 2224539]⟩,
⟨59598,123024222586,22452667321,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 146474808, 146474808, 122314014, 77799694, 77799694, 77799694, 146474808, 77799694, 77799694, 77799694, 147683166, 73388530, 62726632, 103972141, 103972141, 144153851, 171604902],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2632826, 2632826, 3204717, 5147323, 5147323, 5147323, 2632826, 5147323, 5147323, 5147323, 2610202, 5466859, 6429153, 3794253, 3794253, 2683807, 2216994]⟩,
⟨49350,119731967138,20328363237,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 133361904, 133361904, 111364064, 70834807, 70834807, 70834807, 133361904, 70834807, 70834807, 70834807, 134570262, 66872302, 94698049, 101611818, 101611818, 148011056, 171812439],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 2920854, 2920854, 3537175, 5670196, 5670196, 5670196, 2920854, 5670196, 5670196, 5670196, 2894312, 6019057, 4186125, 3893790, 3893790, 2604740, 2214487]⟩,
⟨29424,169865232985,52372372801,0,0,0,0,[170456466, 202924353, 170456466, 250671240, 202924353, 202924353, 202924353, 250671240, 202924353, 202924353, 170456466, 175893620, 175893620, 175893620, 202924353, 175893620, 175893620, 175893620, 202924353, 165163522, 115173298, 131588693, 137215082, 150481301, 175933728],[2230868, 1838628, 2230868, 1445339, 1838628, 1838628, 1838628, 1445339, 1838628, 1838628, 2230868, 2165182, 2165182, 2165182, 1838628, 2165182, 2165182, 2165182, 1838628, 2319032, 3404697, 2959803, 2836218, 2563593, 2164698]⟩,
⟨50208,121409778972,21503153454,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 140613518, 140613518, 117419535, 74686484, 74686484, 74686484, 140613518, 74686484, 74686484, 74686484, 141821876, 70475864, 86967597, 102917108, 102917108, 147078412, 173117729],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2761571, 2761571, 3341790, 5363511, 5363511, 5363511, 2761571, 5363511, 5363511, 5363511, 2735029, 5698776, 4576667, 3838599, 3838599, 2620275, 2198718]⟩,
⟨47855,125323147606,23822512703,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 154930051, 154930051, 129374578, 82290675, 82290675, 82290675, 154930051, 82290675, 82290675, 82290675, 156138409, 77590215, 86967597, 105494084, 105494084, 147078412, 173605695],[2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2489491, 2489491, 3008436, 4854893, 4854893, 4854893, 2489491, 4854893, 4854893, 4854893, 2469363, 5161817, 4576667, 3741323, 3741323, 2620275, 2192823]⟩,
⟨67749,127556331815,24831290867,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 146945235, 161157624, 134574923, 85598436, 85598436, 85598436, 161157624, 85598436, 85598436, 85598436, 162365982, 80684899, 67982244, 106615047, 106615047, 144787916, 172038688],[2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2622493, 2385758, 2894210, 4658117, 4658117, 4658117, 2385758, 4658117, 4658117, 4658117, 2365631, 4950419, 5918286, 3702338, 3702338, 2669879, 2211753]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_0_0_0 lg mn ≤ 117044017123993045 := by decide +kernel
theorem cert : Cert pk2_28_0_0_0 ![5000000000000,1490000000000,0,0] 117044017123993045 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_0_0_0 117044017123993045 ≤ 119520298111760920 := by decide +kernel
end pk2_28_0_0_0_v

namespace pk2_28_12_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![342024002799,97088568358,0,223706546],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1138702716],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8225453097,0,275306582],
![0,0,0,0],
![291562314172,440293637767,66677032217,1546050200],
![5724867104016,0,0,0],
![40345527164829,0,0,0],
![0,993416303164,66858779499,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1741566815309,118033304079,24696908749,435753407]
  | some i => match i.val with
    | 1 => ![448961423511,120479627584,19458551366,402054224]
    | 3 => ![414257554518,120479645547,19458551366,437450629]
    | 4 => ![414257554518,120479645547,19458551366,437450629]
    | 5 => ![1414335620173,110478627828,19739324906,555788472]
    | 7 => ![1542158901669,112751329145,20643686120,496065589]
    | 9 => ![1388166894703,109544928380,22466368981,568015523]
    | 10 => ![1541406588759,112735472639,20633614303,496417557]
    | 12 => ![1327493622029,108676698659,22009463172,598820346]
    | 13 => ![1562269939350,113175324329,20912895394,488527440]
    | 15 => ![3291722029224,110478627828,19739324906,536474268]
    | 16 => ![3406693610302,142811340867,51999242355,361401685]
    | 17 => ![2845898184483,111385722197,19776602368,532647723]
    | 18 => ![2708127525560,118968462892,23774561759,425617062]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120459389205,19454330214,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 107170390, 107170390, 100282461, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 89795764, 95687711, 141853527, 169960505],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 3683024, 3683024, 3950000, 6848341, 6848341, 6848341, 3683024, 6848341, 6848341, 6848341, 3683024, 6848341, 10403645, 4433788, 4144279, 2734334, 2239129]⟩,
⟨67524,120459407166,19454330214,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 100282461, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 89369676, 95687711, 141750234, 169960505],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 3782735, 3782735, 3950000, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4455314, 4144279, 2736602, 2239129]⟩,
⟨67524,120459407166,19454330214,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 100282461, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 89369676, 95687711, 141750234, 169960505],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 3782735, 3782735, 3950000, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4455314, 4144279, 2736602, 2239129]⟩,
⟨52162,110460004684,19735114873,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 121824180, 121824180, 101729469, 64706581, 64706581, 64706581, 121824180, 64706581, 64706581, 64706581, 121824180, 60538365, 50523811, 95432930, 95999621, 143220101, 170272416],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3218435, 3218435, 3888816, 6225837, 6225837, 6225837, 3218435, 6225837, 6225837, 6225837, 3218435, 6669284, 8027906, 4155052, 4131091, 2704317, 2233934]⟩,
⟨53724,112732338944,20639325848,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671130, 67671130, 67671130, 127405584, 67671130, 67671130, 67671130, 127405584, 63311946, 53677314, 97002323, 97004274, 143600556, 171226374],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3710157, 5946531, 5946531, 5946531, 3062124, 5946531, 5946531, 5946531, 3062124, 6369049, 7546737, 4088694, 4088611, 2695960, 2221567]⟩,
⟨51492,109526456037,22461721481,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 138654547, 138654547, 115783694, 73645989, 73645989, 73645989, 138654547, 73645989, 73645989, 73645989, 138654547, 68901922, 49878209, 95111635, 99029088, 143142212, 170912805],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 2804600, 2804600, 3387602, 5446359, 5446359, 5446359, 2804600, 5446359, 5446359, 5446359, 2804600, 5834789, 8133637, 4168638, 4002996, 2706027, 2225355]⟩,
⟨54930,112716484998,20629258372,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638114, 67638114, 67638114, 127343424, 67638114, 67638114, 67638114, 127343424, 63281057, 53658752, 96993085, 96993085, 143598317, 171224842],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3711962, 5949529, 5949529, 5949529, 3063865, 5949529, 5949529, 5949529, 3063865, 6372221, 7549387, 4089084, 4089084, 2696009, 2221585]⟩,
⟨51440,108658366541,22004882117,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 135834686, 135834686, 113428964, 72148226, 72148226, 72148226, 135834686, 72148226, 72148226, 72148226, 135834686, 67500641, 48381351, 94366698, 98521512, 142961622, 170789258],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 2866539, 2866539, 3465362, 5565617, 5565617, 5565617, 2866539, 5565617, 5565617, 5565617, 2866539, 5962010, 8392831, 4202865, 4024458, 2709994, 2226848]⟩,
⟨59598,113156265650,20908455786,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553613, 68553613, 68553613, 129067050, 68553613, 68553613, 68553613, 129067050, 64137583, 54173467, 97249242, 97303338, 143660415, 171267325],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3661905, 5866411, 5866411, 5866411, 3015594, 5866411, 5866411, 5866411, 3015594, 6284266, 7475900, 4078253, 4075966, 2694645, 2221072]⟩,
⟨49350,110460004684,19735126803,0,0,0,0,[118498905, 118498905, 118498905, 118498905, 118498905, 118498905, 118498905, 118498905, 121824180, 121824180, 101729469, 64706581, 64706581, 64706581, 121824180, 64706581, 64706581, 64706581, 121824180, 60538365, 96840385, 95999621, 95999621, 148807983, 170272416],[3311561, 3311561, 3311561, 3311561, 3311561, 3311561, 3311561, 3311561, 3218435, 3218435, 3888816, 6225837, 6225837, 6225837, 3218435, 6225837, 6225837, 6225837, 3218435, 6669284, 4095541, 4131091, 4131091, 2591466, 2233934]⟩,
⟨29424,142787495752,51989919834,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 250671240, 170456466, 202924353, 170456466, 170456466, 146945235, 170456466, 170456466, 170456466, 170456466, 250671240, 159476141, 99676825, 119894751, 131837082, 149150186, 175023067],[1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1445339, 2230868, 1838628, 2230868, 2230868, 2622493, 2230868, 2230868, 2230868, 2230868, 1445339, 2413767, 3975608, 3272470, 2954347, 2585765, 2175699]⟩,
⟨50208,111366952552,19772390923,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828779, 64828779, 64828779, 122054244, 64828779, 64828779, 64828779, 122054244, 60652692, 85841569, 96041033, 96041033, 147481026, 170313827],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3880692, 6213289, 6213289, 6213289, 3211992, 6213289, 6213289, 6213289, 3211992, 6656101, 4643654, 4129340, 4129340, 2613569, 2233244]⟩,
⟨47855,118948468578,23769714155,0,0,0,0,[146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 122525661, 77934322, 77934322, 77934322, 146728261, 77934322, 77934322, 77934322, 146728261, 72914013, 82442661, 100482356, 100482356, 147070963, 173600599],[2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 3198789, 5138008, 5138008, 5138008, 2627259, 5138008, 5138008, 5138008, 2627259, 5504642, 4845852, 3941547, 3941547, 2620399, 2192884]⟩,
⟨67749,118013460799,24691792410,0,0,0,0,[143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 152420664, 152420664, 127279111, 80957828, 80957828, 80957828, 152420664, 80957828, 80957828, 80957828, 152420664, 75742753, 58596861, 99450618, 101506989, 144194077, 171632422],[2689829, 2689829, 2689829, 2689829, 2689829, 2689829, 2689829, 2689829, 2531289, 2531289, 3065666, 4934183, 4934183, 4934183, 2531289, 4934183, 4934183, 4934183, 2531289, 5289643, 6893173, 3985172, 3898223, 2682923, 2216661]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_12_0_0 lg mn ≤ 110831427492359052 := by decide +kernel
theorem cert : Cert pk2_28_12_0_0 ![5000000000000,1490000000000,0,0] 110831427492359052 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_12_0_0 110831427492359052 ≤ 113307708480126927 := by decide +kernel
end pk2_28_12_0_0_v

namespace pk2_28_12_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180541094378,83550081587,0,259140027],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339513567],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12912155782,0,303213037],
![0,0,0,0],
![638344864895,462033102349,66861136478,1313118627],
![5812834229606,0,0,0],
![40350611239531,0,0,0],
![0,992920136502,68799090715,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253375310070,107756347956,26700127963,473356463]
  | some i => match i.val with
    | 1 => ![448961411439,129868251547,17334135740,402054195]
    | 3 => ![414257583274,119945804858,19579342028,437450908]
    | 4 => ![414257583274,129868251547,17334135740,437450908]
    | 5 => ![1000601797436,98404353284,17557020198,600842089]
    | 7 => ![1081087536176,100380552683,18631517389,552610761]
    | 9 => ![982968506630,97592014033,18643456561,611408951]
    | 10 => ![1081214390186,100384151999,18633703909,552534935]
    | 12 => ![948797538184,96834027501,18046256360,635558236]
    | 13 => ![1112738033940,101482515991,20134576468,537806303]
    | 15 => ![3019585372796,98404353284,17557020198,594284962]
    | 16 => ![3019585372796,140446345046,51999237424,297858738]
    | 17 => ![2662036165903,99060415276,17830980088,580446677]
    | 18 => ![2367150831789,111953711005,25875442952,424844984]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129846496836,17330257697,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89333985, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 46970332, 36900977, 89733342, 93532224, 141853527, 169960505],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 4363132, 4363132, 4457118, 8021899, 8021899, 8021899, 4363132, 8021899, 8021899, 8021899, 4363132, 8651998, 11065507, 4436942, 4245023, 2734334, 2239129]⟩,
⟨67524,119925652696,19575101367,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89307255, 96026418, 141750234, 169960505],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 4549611, 4549611, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4458468, 4129958, 2736602, 2239129]⟩,
⟨67524,129846496836,17330257697,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89307255, 93532224, 141750234, 169960505],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 4549611, 4549611, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4458468, 4245023, 2736602, 2239129]⟩,
⟨52162,98387680226,17553162624,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 44888167, 93708301, 93779825, 142817145, 170208107],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3641799, 3641799, 4399087, 7024555, 7024555, 7024555, 3641799, 7024555, 7024555, 7024555, 3641799, 7522728, 9062354, 4236127, 4232514, 2713168, 2235005]⟩,
⟨53724,100363560454,18627482097,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 94696491, 94973482, 143056704, 170854306],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 4130219, 6607385, 6607385, 6607385, 3411169, 6607385, 6607385, 6607385, 3411169, 7077574, 8670284, 4186204, 4174479, 2707906, 2226062]⟩,
⟨51492,97575472173,18639426490,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 93491803, 94986745, 142764661, 170654509],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3408607, 3408607, 4127618, 6602872, 6602872, 6602872, 3408607, 6602872, 6602872, 6602872, 3408607, 7072863, 9152176, 4247065, 4173918, 2714320, 2228475]⟩,
⟨54930,100367159189,18629670979,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 94698049, 94975911, 143057081, 170854564],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 4129743, 6606558, 6606558, 6606558, 3410700, 6606558, 6606558, 6606558, 3410700, 7076712, 8669691, 4186125, 4174376, 2707897, 2226059]⟩,
⟨51440,96817608062,18042315393,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 93072258, 94323317, 142662954, 170584928],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3536789, 3536789, 4271708, 6828624, 6828624, 6828624, 3536789, 6828624, 6828624, 6828624, 3536789, 7308546, 9331954, 4268260, 4205057, 2716554, 2229316]⟩,
⟨59598,101465345786,20130262564,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 95085090, 96643226, 143150909, 170918755],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3150119, 3150119, 3802685, 6098048, 6098048, 6098048, 3150119, 6098048, 6098048, 6098048, 3150119, 6529496, 8522353, 4169760, 4103877, 2705836, 2225283]⟩,
⟨49350,98387680226,17553174555,0,0,0,0,[107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 94698049, 93779825, 93779825, 148826479, 170208107],[3668414, 3668414, 3668414, 3668414, 3668414, 3668414, 3668414, 3668414, 3641799, 3641799, 4399087, 7024555, 7024555, 7024555, 3641799, 7024555, 7024555, 7024555, 3641799, 7522728, 4186125, 4232514, 4232514, 2591157, 2235005]⟩,
⟨29424,140422881895,51989914904,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 207962177, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 94698049, 118497024, 132041598, 148826479, 174801607],[1838628, 1838628, 1838628, 1838628, 1797132, 1838628, 1838628, 1838628, 2230868, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 4186125, 3311614, 2949855, 2591157, 2178375]⟩,
⟨50208,99043636258,17827082875,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 85877036, 94084167, 94084167, 147762264, 170512448],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 4327758, 6910001, 6910001, 6910001, 3582996, 6910001, 6910001, 6910001, 3582996, 7402768, 4641544, 4217139, 4217139, 2608884, 2230192]⟩,
⟨47855,111934849625,25870256041,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 159694186, 159694186, 133352877, 84821149, 84821149, 84821149, 159694186, 84821149, 84821149, 84821149, 159694186, 79357208, 78601985, 103020740, 103020740, 146884562, 173473076],[2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2410135, 2410135, 2921052, 4704358, 4704358, 4704358, 2410135, 4704358, 4704358, 4704358, 2410135, 5039558, 5091812, 3834217, 3834217, 2623826, 2194425]⟩,
⟨67749,107738164481,26694688089,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 152514967, 152514967, 137603014, 84560616, 84560616, 84560616, 152514967, 84560616, 84560616, 84560616, 152514967, 80868721, 51124285, 96811810, 103936881, 143569504, 171205130],[2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 2529719, 2529719, 2827697, 4719856, 4719856, 4719856, 2529719, 4719856, 4719856, 4719856, 2529719, 4939484, 7933271, 4096749, 3795480, 2696642, 2221823]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_12_12_0 lg mn ≤ 105324459748918433 := by decide +kernel
theorem cert : Cert pk2_28_12_12_0 ![5000000000000,1490000000000,0,0] 105324459748918433 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_12_12_0 105324459748918433 ≤ 107800740736686308 := by decide +kernel
end pk2_28_12_12_0_v

namespace pk2_28_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531645933463,109637665805,1542501725,159855385],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1004762047],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8983418566,195791768,229829460],
![0,0,0,0],
![0,359582999344,63173752288,1829482462],
![4432730051627,0,0,0],
![39980647603178,0,0,0],
![0,1069167855067,65761167439,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223932344419,127577716588,24836429712,407746484]
  | some i => match i.val with
    | 1 => ![448961395130,125161198312,18399234981,402054150]
    | 3 => ![414257560091,125161198312,18399234981,437450629]
    | 4 => ![414257560091,125161198312,18399234981,437450629]
    | 5 => ![1829779928142,119870272456,20434616488,539280809]
    | 7 => ![2008805453508,123005051710,22433935835,455058625]
    | 9 => ![1833446930199,121391499788,25641474734,500772782]
    | 10 => ![2006927017339,122969393550,22412957302,455646629]
    | 12 => ![1704201682122,120130571710,25729560452,541187889]
    | 13 => ![2010902486176,123044875271,22457356091,454544322]
    | 15 => ![2727433495647,119752084009,20332657321,543590838]
    | 16 => ![3992456811437,152487866119,50456745179,361401685]
    | 17 => ![2993480721716,121430170871,21507644458,493918388]
    | 18 => ![2727433495647,125344171644,23827368819,424844984]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125140203825,18395184916,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 91141026, 92550215, 137460021, 165603660],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 3214233, 3214233, 3844708, 6157704, 6157704, 6157704, 3214233, 6157704, 6157704, 6157704, 3214233, 6528455, 9320810, 4365826, 4294634, 2830838, 2311701]⟩,
⟨67524,125140203825,18395184916,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 90631074, 92550215, 137356728, 165603660],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 3281221, 3281221, 3844708, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6528455, 9512787, 4391589, 4294634, 2833107, 2311701]⟩,
⟨67524,125140203825,18395184916,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 90631074, 92550215, 137356728, 165603660],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 3281221, 3281221, 3844708, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6528455, 9512787, 4391589, 4294634, 2833107, 2311701]⟩,
⟨52162,119850132492,20430294161,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 135635049, 135635049, 113262257, 72042183, 72042183, 72042183, 135635049, 72042183, 72042183, 72042183, 136843408, 68001901, 58258197, 94811315, 94811315, 139221249, 166879243],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 2870924, 2870924, 3471160, 5574060, 5574060, 5574060, 2870924, 5574060, 5574060, 5574060, 2844382, 5916501, 6933795, 4181336, 4181336, 2792152, 2290454]⟩,
⟨53724,122984405457,22429286425,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 147974153, 147974153, 123566045, 78596068, 78596068, 78596068, 147974153, 78596068, 78596068, 78596068, 149182512, 74133603, 62674894, 97032354, 97032354, 139754103, 167243787],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2605355, 2605355, 3169653, 5092221, 5092221, 5092221, 2605355, 5092221, 5092221, 5092221, 2585227, 5407533, 6434466, 4087424, 4087424, 2780448, 2284381]⟩,
⟨51492,121371114135,25636314431,0,0,0,0,[126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 163011031, 163011031, 140096572, 89110567, 89110567, 89110567, 163011031, 89110567, 89110567, 89110567, 163011031, 83970788, 58348665, 98513357, 98513357, 139232163, 166886710],[3091182, 3091182, 3091182, 3091182, 3091182, 3091182, 3091182, 3091182, 2354886, 2354886, 2772925, 4468405, 4468405, 4468405, 2354886, 4468405, 4468405, 4468405, 2354886, 4754945, 6922153, 4024803, 4024803, 2791912, 2290329]⟩,
⟨54930,122948753056,22408313994,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 147844681, 147844681, 123457929, 78527299, 78527299, 78527299, 147844681, 78527299, 78527299, 78527299, 149053040, 74069264, 62628550, 97009049, 97009049, 139748512, 167239962],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2607511, 2607511, 3172681, 5096979, 5096979, 5096979, 2607511, 5096979, 5096979, 5096979, 2587384, 5412656, 6439225, 4088409, 4088409, 2780571, 2284445]⟩,
⟨51440,120110389706,25724378573,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 140550535, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84240938, 55160083, 95578054, 95578054, 138847475, 166623532],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 2503267, 2503267, 2762954, 4738874, 4738874, 4738874, 2503267, 4738874, 4738874, 4738874, 2503267, 4738874, 7335037, 4148916, 4148916, 2800362, 2294713]⟩,
⟨59598,123024222586,22452667042,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 148118695, 148118695, 123686745, 78672841, 78672841, 78672841, 148118695, 78672841, 78672841, 78672841, 149327054, 74205431, 62726632, 97058371, 97058371, 139760345, 167248057],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2602947, 2602947, 3166273, 5086909, 5086909, 5086909, 2602947, 5086909, 5086909, 5086909, 2582819, 5401814, 6429153, 4086324, 4086324, 2780311, 2284310]⟩,
⟨49350,119731963134,20328363391,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 135005791, 135005791, 112736794, 71707954, 71707954, 71707954, 135005791, 71707954, 71707954, 71707954, 136214150, 67689203, 80404006, 94698049, 94698049, 141893039, 167751494],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 2884746, 2884746, 3489434, 5600673, 5600673, 5600673, 2884746, 5600673, 5600673, 5600673, 2858204, 5944891, 4967129, 4186125, 4186125, 2733466, 2275925]⟩,
⟨29424,152462458173,50447671783,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 170456466, 213999208, 202924353, 213999208, 170456466, 250671240, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 160076614, 111613107, 128162822, 128162822, 145658274, 171283033],[2230868, 2230868, 1838628, 1838628, 2230868, 1747405, 1838628, 1747405, 2230868, 1445339, 1838628, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 1838628, 2403765, 3528514, 3040917, 3040917, 2650762, 2220882]⟩,
⟨50208,121409778972,21503153437,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 142257405, 142257405, 118792266, 75559631, 75559631, 75559631, 142257405, 75559631, 75559631, 75559631, 143465764, 71292765, 86967597, 96003339, 96003339, 142684906, 169056784],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2725462, 2725462, 3303346, 5302313, 5302313, 5302313, 2725462, 5302313, 5302313, 5302313, 2698921, 5633732, 4576667, 4130934, 4130934, 2716072, 2254182]⟩,
⟨47855,125323147606,23822512686,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 156573938, 156573938, 130747309, 83163822, 83163822, 83163822, 156573938, 83163822, 83163822, 83163822, 157782297, 78407116, 80404006, 98580315, 98580315, 141893039, 168707106],[2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2462108, 2462108, 2978284, 4802950, 4802950, 4802950, 2462108, 4802950, 4802950, 4802950, 2441981, 5105295, 4967129, 4021971, 4021971, 2733466, 2260007]⟩,
⟨67749,127556331815,24831290839,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 162801511, 162801511, 135947653, 86471582, 86471582, 86471582, 146945235, 86471582, 86471582, 86471582, 164009870, 81501800, 67982244, 99701278, 99701278, 140394410, 167681843],[2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2358376, 2358376, 2864057, 4606175, 4606175, 4606175, 2622493, 4606175, 4606175, 4606175, 2338249, 4901823, 5918286, 3974574, 3974574, 2766383, 2277085]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_16_0_0 lg mn ≤ 115396459379150163 := by decide +kernel
theorem cert : Cert pk2_28_16_0_0 ![5000000000000,1490000000000,0,0] 115396459379150163 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_16_0_0 115396459379150163 ≤ 117872740366918038 := by decide +kernel
end pk2_28_16_0_0_v

namespace pk2_28_20_20_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![870066623558,133743193241,2859466869,137699184],
![0,0,0,0],
![0,0,0,0],
![0,0,0,3385775807],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9646073502,0,0],
![0,0,0,0],
![126111392018,308281269333,57644738685,0],
![3297897564150,0,0,0],
![39512731459532,0,0,0],
![0,1145695739868,66635228490,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253375310070,113126285516,25653400646,473356463]
  | some i => match i.val with
    | 1 => ![448961411439,129501747885,17417066728,402054099]
    | 3 => ![414257554518,119606525238,19656113131,437450629]
    | 4 => ![414257554518,129501747885,17417066728,437450629]
    | 5 => ![1000601797436,98199325732,17730040704,600842089]
    | 7 => ![1081087536176,100380552683,18631517232,552611028]
    | 9 => ![982968506630,97592014033,18643456739,611408951]
    | 10 => ![1081214366398,100384151999,18633703855,552534676]
    | 12 => ![948797538184,96834068778,18046256203,635558236]
    | 13 => ![1112738033940,101482515991,20134576726,537133221]
    | 15 => ![2262901397643,98199325732,17730040704,598608972]
    | 16 => ![3801778249791,137843411625,50837901476,297858738]
    | 17 => ![2528948639603,99060415276,17830980324,593046803]
    | 18 => ![2262901397643,111953711005,25987732128,424844984]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129480052368,17413175291,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 125139661, 125139661, 104498067, 58283834, 58283834, 58283834, 125139661, 58283834, 58283834, 58283834, 125139661, 58283834, 41274909, 86562480, 86562485, 132401847, 160586905],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 3125583, 3125583, 3775963, 6930496, 6930496, 6930496, 3125583, 6930496, 6930496, 6930496, 3125583, 6930496, 9872531, 4600767, 4600767, 2941942, 2395265]⟩,
⟨67524,119586427872,19651860072,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 138958277, 138958277, 116037324, 56976283, 56976283, 56976283, 138958277, 56976283, 56976283, 56976283, 138958277, 56976283, 40418738, 86562480, 89049836, 132298554, 160586905],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 2797928, 2797928, 3380499, 7098751, 7098751, 7098751, 2797928, 7098751, 7098751, 7098751, 2797928, 7098751, 10083530, 4600767, 4471473, 2944211, 2395265]⟩,
⟨67524,129480052368,17413175291,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 125139661, 125139661, 104498067, 56976283, 56976283, 56976283, 125139661, 56976283, 56976283, 56976283, 125139661, 56976283, 40418738, 86562480, 86562485, 132298554, 160586905],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 3125583, 3125583, 3775963, 7098751, 7098751, 7098751, 3125583, 7098751, 7098751, 7098751, 3125583, 7098751, 10083530, 4600767, 4600767, 2944211, 2395265]⟩,
⟨52162,98182685787,17726155186,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 127071228, 127071228, 106111025, 67493514, 67493514, 67493514, 127071228, 67493514, 67493514, 67493514, 127071228, 63145772, 49262099, 86910162, 86910167, 133365465, 160934587],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3071488, 3071488, 3719867, 5962657, 5962657, 5962657, 3071488, 5962657, 5962657, 5962657, 3071488, 6386113, 8240322, 4580084, 4580084, 2920776, 2389473]⟩,
⟨53724,100363560454,18627481940,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 132634828, 132634828, 110756918, 70448606, 70448606, 70448606, 132634828, 70448606, 70448606, 70448606, 132634828, 65910506, 51247744, 87911610, 87911615, 133605024, 161480706],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 2936824, 2936824, 3558291, 5700947, 5700947, 5700947, 2936824, 5700947, 5700947, 5700947, 2936824, 6106378, 7913814, 4528976, 4528976, 2915514, 2380377]⟩,
⟨51492,97575472173,18639426668,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 132708515, 132708515, 110818450, 69817561, 69817561, 69817561, 132708515, 69817561, 69817561, 69817561, 132708515, 65947123, 48827072, 87924874, 87924878, 133312981, 161280909],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 2935206, 2935206, 3556151, 5751658, 5751658, 5751658, 2935206, 5751658, 5751658, 5751658, 2935206, 6103053, 8315651, 4528306, 4528306, 2921928, 2383705]⟩,
⟨54930,100367159189,18629670925,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 132648324, 132648324, 110768188, 70455775, 70455775, 70455775, 132648324, 70455775, 70455775, 70455775, 132648324, 65917212, 51250874, 87914039, 87914044, 133605401, 161480964],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 2936528, 2936528, 3557899, 5700376, 5700376, 5700376, 2936528, 5700376, 5700376, 5700376, 2936528, 6105769, 7913321, 4528853, 4528853, 2915505, 2380372]⟩,
⟨51440,96817649332,18042315236,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 129022801, 129022801, 107740689, 68530087, 68530087, 68530087, 129022801, 68530087, 68530087, 68530087, 129022801, 64115572, 47984048, 86967597, 87261450, 133211274, 161211328],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3016833, 3016833, 3663190, 5868547, 5868547, 5868547, 3016833, 5868547, 5868547, 5868547, 3016833, 6286527, 8461628, 4576667, 4561822, 2924162, 2384864]⟩,
⟨59598,101465345786,20130262822,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 141911189, 141911189, 118503157, 74706939, 74706939, 74706939, 141911189, 74706939, 74706939, 74706939, 141911189, 70520231, 52028586, 89581355, 89581360, 133699229, 161545155],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 2733067, 2733067, 3311442, 5361882, 5361882, 5361882, 2733067, 5361882, 5361882, 5361882, 2733067, 5695244, 7790753, 4444620, 4444620, 2913444, 2379303]⟩,
⟨49350,98182685787,17726167116,0,0,0,0,[106823042, 106823042, 106823042, 106823042, 106823042, 106823042, 106823042, 106823042, 127071228, 127071228, 106111025, 67493514, 67493514, 67493514, 127071228, 67493514, 67493514, 67493514, 127071228, 63145772, 80404006, 86910162, 86910167, 137122593, 160934587],[3695104, 3695104, 3695104, 3695104, 3695104, 3695104, 3695104, 3695104, 3071488, 3071488, 3719867, 5962657, 5962657, 5962657, 3071488, 5962657, 5962657, 5962657, 3071488, 6386113, 4967129, 4580084, 4580084, 2838250, 2389473]⟩,
⟨29424,137820368867,50828766520,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 250671240, 170456466, 176023006, 176023006, 250671240, 170456466, 176023006, 176023006, 202924353, 164684101, 118369284, 123689601, 123689606, 141702930, 167020762],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1445339, 2230868, 2163619, 2163619, 1445339, 2230868, 2163619, 2163619, 1838628, 2327018, 3315191, 3166193, 3166192, 2737642, 2288096]⟩,
⟨50208,99043636258,17827083111,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 127694192, 127694192, 106631233, 67824400, 67824400, 67824400, 127694192, 67824400, 67824400, 67824400, 127694192, 63455343, 86967597, 87022296, 87022300, 137914460, 161046721],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3054041, 3054041, 3701775, 5932616, 5932616, 5932616, 3054041, 5932616, 5932616, 5932616, 3054041, 6354324, 4576667, 4573904, 4573904, 2820856, 2387606]⟩,
⟨47855,111934849625,25982527081,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 178034831, 178034831, 148668261, 94562706, 94562706, 94562706, 178034831, 94562706, 94562706, 94562706, 178034831, 88471243, 80404006, 96083611, 96083615, 137122593, 163887196],[2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2139315, 2139315, 2593793, 4192963, 4192963, 4192963, 2139315, 4192963, 4192963, 4192963, 2139315, 4500703, 4967129, 4127540, 4127539, 2838250, 2340292]⟩,
⟨67749,113107234756,25648129826,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 170456466, 170456466, 146945235, 80005789, 80005789, 80005789, 170456466, 80005789, 80005789, 80005789, 170456466, 80005789, 55498217, 95712203, 95712207, 134117824, 161831530],[2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 2230868, 2230868, 2622493, 4994682, 4994682, 4994682, 2230868, 4994682, 4994682, 4994682, 2230868, 4994682, 7288947, 4143244, 4143244, 2904250, 2374533]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_20_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_20_20_0 lg mn ≤ 103910597576045535 := by decide +kernel
theorem cert : Cert pk2_28_20_20_0 ![5000000000000,1490000000000,0,0] 103910597576045535 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_20_20_0 103910597576045535 ≤ 106386878563813410 := by decide +kernel
end pk2_28_20_20_0_v

namespace pk2_28_20_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![870066623558,133743193241,2859466869,137699184],
![0,0,0,0],
![0,0,0,0],
![0,0,0,3037840816],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9476325926,0,0],
![0,0,0,0],
![126111392018,357902673070,64684985653,0],
![4529399397157,0,0,0],
![39980647603178,0,0,0],
![0,1071496716381,64083356703,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253375314091,106668970754,26912083873,473356463]
  | some i => match i.val with
    | 1 => ![448961411439,129379893754,17444639233,402054099]
    | 3 => ![414257552957,119493722481,19681637260,437450629]
    | 4 => ![414257554518,129379893754,17444639233,437450629]
    | 5 => ![1000601797436,98513463859,17700250579,600842089]
    | 7 => ![1081087536176,100380552683,18631517037,552611121]
    | 9 => ![982968506630,97592014033,18643456506,611408951]
    | 10 => ![1081214366398,100384151999,18633703955,552534676]
    | 12 => ![948797538184,96833979868,18046256066,635558236]
    | 13 => ![1112738033940,101482515991,20134576393,537133221]
    | 15 => ![2262901397643,98513463859,17700250579,591980191]
    | 16 => ![3980511024400,139372843802,52892222825,297858738]
    | 17 => ![2528948639603,99060415276,17830980140,586454028]
    | 18 => ![2262901397643,111953711005,25852704970,424844984]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129358217917,17440743342,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 125309829, 125309829, 104640167, 58283834, 58283834, 58283834, 125309829, 58283834, 58283834, 58283834, 125309829, 58283834, 41274909, 91141026, 94414091, 137460021, 165603660],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 3120817, 3120817, 3771021, 6930496, 6930496, 6930496, 3120817, 6930496, 6930496, 6930496, 3120817, 6930496, 9872531, 4365826, 4200471, 2830838, 2311701]⟩,
⟨67524,119473643333,19677380078,129133695,3013727,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 139115806, 139115806, 116168868, 56976283, 56976283, 56976283, 139115806, 56976283, 56976283, 56976283, 139115806, 56976283, 40418738, 90631074, 96899166, 137356728, 165603660],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 2794468, 2794468, 3376815, 7098751, 7098751, 7098751, 2794468, 7098751, 7098751, 7098751, 2794468, 7098751, 10083530, 4391589, 4093055, 2833107, 2311701]⟩,
⟨67524,129358217917,17440743342,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 125309829, 125309829, 104640167, 56976283, 56976283, 56976283, 125309829, 56976283, 56976283, 56976283, 125309829, 56976283, 40418738, 90631074, 94414091, 137356728, 165603660],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 3120817, 3120817, 3771021, 7098751, 7098751, 7098751, 3120817, 7098751, 7098751, 7098751, 3120817, 7098751, 10083530, 4391589, 4200471, 2833107, 2311701]⟩,
⟨52162,98496773178,17696369872,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 126887374, 126887374, 105957497, 67395860, 67395860, 67395860, 126887374, 67395860, 67395860, 67395860, 126887374, 63054409, 49262099, 94698049, 94698049, 138423639, 165887618],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3076637, 3076637, 3725206, 5971523, 5971523, 5971523, 3076637, 5971523, 5971523, 5971523, 3076637, 6395494, 8240322, 4186125, 4186125, 2809672, 2306971]⟩,
⟨53724,100363560454,18627481745,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 132634828, 132634828, 110756918, 70448606, 70448606, 70448606, 132634828, 70448606, 70448606, 70448606, 132634828, 65910506, 51247744, 95732590, 95732590, 138663198, 166497461],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 2936824, 2936824, 3558291, 5700947, 5700947, 5700947, 2936824, 5700947, 5700947, 5700947, 2936824, 6106378, 7913814, 4142382, 4142382, 2804410, 2296813]⟩,
⟨51492,97575472173,18639426435,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 132708515, 132708515, 110818450, 69817561, 69817561, 69817561, 132708515, 69817561, 69817561, 69817561, 132708515, 65947123, 48827072, 95639248, 95745854, 138371155, 166297664],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 2935206, 2935206, 3556151, 5751658, 5751658, 5751658, 2935206, 5751658, 5751658, 5751658, 2935206, 6103053, 8315651, 4146329, 4141821, 2810825, 2300141]⟩,
⟨54930,100367159189,18629671025,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 132648324, 132648324, 110768188, 70455775, 70455775, 70455775, 132648324, 70455775, 70455775, 70455775, 132648324, 65917212, 51250874, 95735020, 95735020, 138663575, 166497719],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 2936528, 2936528, 3557899, 5700376, 5700376, 5700376, 2936528, 5700376, 5700376, 5700376, 2936528, 6105769, 7913321, 4142279, 4142279, 2804402, 2296809]⟩,
⟨51440,96817560437,18042315099,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 129022801, 129022801, 107740689, 68530087, 68530087, 68530087, 129022801, 68530087, 68530087, 68530087, 129022801, 64115572, 47984048, 94698049, 94698049, 138269448, 166228083],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3016833, 3016833, 3663190, 5868547, 5868547, 5868547, 3016833, 5868547, 5868547, 5868547, 3016833, 6286527, 8461628, 4186125, 4186125, 2813059, 2301300]⟩,
⟨59598,101465345786,20130262489,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 141911189, 141911189, 118503157, 74706939, 74706939, 74706939, 141911189, 74706939, 74706939, 74706939, 141911189, 70520231, 52028586, 97402335, 97402335, 138757403, 166561910],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 2733067, 2733067, 3311442, 5361882, 5361882, 5361882, 2733067, 5361882, 5361882, 5361882, 2733067, 5695244, 7790753, 4071780, 4071780, 2802341, 2295739]⟩,
⟨49350,98496773178,17696381803,0,0,0,0,[107999498, 107999498, 107999498, 107999498, 107999498, 107999498, 107999498, 107999498, 126887374, 126887374, 105957497, 67395860, 67395860, 67395860, 126887374, 67395860, 67395860, 67395860, 126887374, 63054409, 80404006, 94698049, 94698049, 142180767, 165887618],[3654189, 3654189, 3654189, 3654189, 3654189, 3654189, 3654189, 3654189, 3076637, 3076637, 3725206, 5971523, 5971523, 5971523, 3076637, 5971523, 5971523, 5971523, 3076637, 6395494, 4967129, 4186125, 4186125, 2727146, 2306971]⟩,
⟨29424,139349554029,52882756081,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 182757191, 182757191, 182757191, 250671240, 182757191, 182757191, 170456466, 250671240, 170984489, 122778758, 133792722, 133792722, 147293087, 172401465],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 2082265, 2082265, 2082265, 1445339, 2082265, 2082265, 2230868, 1445339, 2224489, 3191701, 2911391, 2911391, 2616699, 2207371]⟩,
⟨50208,99043636258,17827082927,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 127694192, 127694192, 106631233, 67824400, 67824400, 67824400, 127694192, 67824400, 67824400, 67824400, 127694192, 63455343, 86967597, 94843276, 94843276, 142972634, 166032845],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3054041, 3054041, 3701775, 5932616, 5932616, 5932616, 3054041, 5932616, 5932616, 5932616, 3054041, 6354324, 4576667, 4179985, 4179985, 2709752, 2304552]⟩,
⟨47855,111934849625,25847521730,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 177201492, 146945235, 147972380, 94120080, 94120080, 94120080, 177201492, 94120080, 94120080, 94120080, 170456466, 88057130, 80404006, 103754590, 103754590, 142180767, 168903951],[2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2149382, 2622493, 2605384, 4215324, 4215324, 4215324, 2149382, 4215324, 4215324, 4215324, 2230868, 4521624, 4967129, 3803188, 3803188, 2727146, 2256728]⟩,
⟨67749,106650962899,26906609767,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 183739611, 183739611, 153432046, 80005789, 80005789, 80005789, 170456466, 80005789, 80005789, 80005789, 183739611, 80005789, 55498217, 99612717, 104931451, 139175998, 166848285],[2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 2070396, 2070396, 2514443, 4994682, 4994682, 4994682, 2230868, 4994682, 4994682, 4994682, 2070396, 4994682, 7288947, 3978318, 3760890, 2793146, 2290969]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_20_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_20_4_0 lg mn ≤ 105797070233426585 := by decide +kernel
theorem cert : Cert pk2_28_20_4_0 ![5000000000000,1490000000000,0,0] 105797070233426585 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_20_4_0 105797070233426585 ≤ 108273351221194460 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145967374798,86426224259,317417009,194284782],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1058234488],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7284891446,304662842,238167443],
![0,0,0,0],
![204768357123,385250838656,59072057265,1979795341],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1068409984421,70979076103,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223932328926,127577716588,24836429878,407746484]
  | some i => match i.val with
    | 1 => ![448961411439,124813026539,18478113160,402054306]
    | 3 => ![414257554518,125161198312,18399234949,437450629]
    | 4 => ![414257554518,125161198312,18399234949,437450629]
    | 5 => ![1829779928142,119870272456,20434616838,555446323]
    | 7 => ![2008805453508,123005051710,22433935823,455058609]
    | 9 => ![1836647990349,119959212376,25594689137,499771754]
    | 10 => ![2006927017339,122969393550,22412957321,455519910]
    | 12 => ![1704201682122,120130571710,25929636142,541187889]
    | 13 => ![2010902486176,123044875271,22457356151,454544322]
    | 15 => ![3487735611730,119752084548,20332657289,560596213]
    | 16 => ![3877778232244,169893452062,51681825346,361401685]
    | 17 => ![3210466527124,121430170871,21507644750,501246902]
    | 18 => ![3142425720489,125344171644,23827369165,424844984]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,124792088284,18474050355,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61612767, 61612767, 61612767, 95391791, 61612767, 61612767, 61612767, 95391791, 58578215, 39196622, 84937980, 86841279, 137460021, 165674326],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4156792, 4156792, 4156792, 6545387, 6545387, 6545387, 4156792, 6545387, 6545387, 6545387, 4156792, 6895324, 10403645, 4697407, 4584182, 2830838, 2310524]⟩,
⟨67524,125140203825,18395184884,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58336304, 38340451, 84428028, 86753653, 137356728, 165603660],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4271917, 4271917, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6923744, 10642971, 4727744, 4589395, 2833107, 2311701]⟩,
⟨67524,125140203825,18395184884,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58336304, 38340451, 84428028, 86753653, 137356728, 165603660],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4271917, 4271917, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6923744, 10642971, 4727744, 4589395, 2833107, 2311701]⟩,
⟨52162,119850132492,20430294511,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 128074252, 128074252, 106948602, 68026299, 68026299, 68026299, 128074252, 68026299, 68026299, 68026299, 129954525, 64578605, 53795003, 89014754, 89014754, 139221249, 166879243],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3043398, 3043398, 3690737, 5914286, 5914286, 5914286, 3043398, 5914286, 5914286, 5914286, 2995698, 6238979, 7529934, 4473245, 4473245, 2792152, 2290454]⟩,
⟨53724,122984405457,22429286413,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 140413356, 140413356, 117252389, 74580184, 74580184, 74580184, 140413356, 74580184, 74580184, 74580184, 142293629, 70710307, 58211699, 91235792, 91235792, 139754103, 167243787],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2765967, 2765967, 3346471, 5371975, 5371975, 5371975, 2765967, 5371975, 5371975, 5371975, 2724667, 5680109, 6939778, 4361038, 4361038, 2780448, 2284381]⟩,
⟨51492,119939058049,25589536390,0,0,0,0,[126588640, 126588640, 126588640, 126588640, 126588640, 126588640, 126588640, 126588640, 136649257, 136649257, 133541800, 84941317, 84941317, 84941317, 136649257, 84941317, 84941317, 84941317, 136649257, 80404006, 53964445, 93733995, 94747065, 139241691, 166893228],[3085003, 3085003, 3085003, 3085003, 3085003, 3085003, 3085003, 3085003, 2848646, 2848646, 2916902, 4697209, 4697209, 4697209, 2848646, 4697209, 4697209, 4697209, 2848646, 4967129, 7505742, 4234829, 4184053, 2791703, 2290221]⟩,
⟨54930,122948753056,22408314013,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 140283884, 140283884, 117144274, 74511415, 74511415, 74511415, 140283884, 74511415, 74511415, 74511415, 142164157, 70645969, 58165356, 91212487, 91212487, 139748512, 167239962],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2768811, 2768811, 3349499, 5377450, 5377450, 5377450, 2768811, 5377450, 5377450, 5377450, 2727511, 5685232, 6945741, 4362216, 4362216, 2780571, 2284445]⟩,
⟨51440,120110389706,25924421950,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 81431253, 50696888, 91787772, 95119157, 138847475, 166623532],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3058904, 3058904, 3058904, 4745574, 4745574, 4745574, 3058904, 4745574, 4745574, 4745574, 3058904, 4906019, 8000629, 4333152, 4168320, 2800362, 2294713]⟩,
⟨59598,123024222586,22452667102,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 140557898, 140557898, 117373090, 74656957, 74656957, 74656957, 140557898, 74656957, 74656957, 74656957, 142438171, 70782135, 58263437, 91261810, 91261810, 139760345, 167248057],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2762792, 2762792, 3343090, 5365862, 5365862, 5365862, 2762792, 5365862, 5365862, 5365862, 2721492, 5674390, 6933120, 4359724, 4359724, 2780311, 2284310]⟩,
⟨49350,119731963673,20328363359,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 127444994, 127444994, 106423139, 67692070, 67692070, 67692070, 127444994, 67692070, 67692070, 67692070, 129325267, 64265907, 94698049, 88901487, 88901487, 144156014, 167751494],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3061020, 3061020, 3709012, 5944630, 5944630, 5944630, 3061020, 5944630, 5944630, 5944630, 3009519, 6271089, 4186125, 4478967, 4478967, 2683759, 2275925]⟩,
⟨29424,169865232985,51672554090,0,0,0,0,[250671240, 170456466, 250671240, 170456466, 250671240, 250671240, 202924353, 202924353, 170456466, 250671240, 202924353, 170456466, 170456466, 170456466, 250671240, 170456466, 170456466, 146945235, 170456466, 160410510, 104320701, 123727199, 123727199, 145316942, 171049517],[1445339, 2230868, 1445339, 2230868, 1445339, 1445339, 1838628, 1838628, 2230868, 1445339, 1838628, 2230868, 2230868, 2230868, 1445339, 2230868, 2230868, 2622493, 2230868, 2398203, 3782131, 3165140, 3165140, 2658259, 2223703]⟩,
⟨50208,121409778972,21503153729,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 134696608, 134696608, 112478610, 71543747, 71543747, 71543747, 134696608, 71543747, 71543747, 71543747, 136576881, 67869469, 87857606, 90206778, 90206778, 143330746, 169056784],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2891537, 2891537, 3498413, 5613747, 5613747, 5613747, 2891537, 5613747, 5613747, 5613747, 2850236, 5928524, 4531704, 4413024, 4413024, 2701886, 2254182]⟩,
⟨47855,125323147606,23822513032,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 149013141, 149013141, 124433653, 79147938, 79147938, 79147938, 149013141, 79147938, 79147938, 79147938, 150893414, 74983820, 86178989, 92783754, 92783754, 143128228, 169552142],[2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2588048, 2588048, 3145355, 5054037, 5054037, 5054037, 2588048, 5054037, 5054037, 5054037, 2556729, 5342154, 4623581, 4282835, 4282835, 2706335, 2245931]⟩,
⟨67749,127556331815,24831291005,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 146945235, 155240714, 129633998, 82455698, 82455698, 82455698, 155240714, 82455698, 82455698, 82455698, 157120987, 78078504, 63519049, 93904717, 93904717, 140394410, 167681843],[2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2622493, 2484316, 3002738, 4845076, 4845076, 4845076, 2484316, 4845076, 4845076, 4845076, 2452996, 5128032, 6347782, 4226204, 4226204, 2766383, 2277085]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_0_0 lg mn ≤ 114319321522876446 := by decide +kernel
theorem cert : Cert pk2_28_24_0_0 ![5000000000000,1490000000000,0,0] 114319321522876446 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_0_0 114319321522876446 ≤ 116795602510644321 := by decide +kernel
end pk2_28_24_0_0_v

namespace pk2_28_24_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55304531583,0,203172544],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1024926717],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11645837362,0,273904180],
![0,0,0,0],
![257684531630,362232619533,52044921949,2389169920],
![2928638895654,0,0,0],
![40059282184330,0,0,0],
![0,1145615036733,73506215011,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223932328926,127577716588,24836429887,407746484]
  | some i => match i.val with
    | 1 => ![448961411439,122482568118,19005363443,402054236]
    | 3 => ![414257554518,122482568118,19005363443,437450942]
    | 4 => ![414257554518,122482568118,19005363443,437450942]
    | 5 => ![1829779928142,119870309121,20434616847,604573117]
    | 7 => ![2008805453508,123005051710,22433935969,455058609]
    | 9 => ![1794715786334,119416253117,26207546124,512883963]
    | 10 => ![2006927017339,122969393550,22412957436,455519990]
    | 12 => ![1704201682122,119424177649,25929636202,541187889]
    | 13 => ![2010902486176,123044875271,22457356160,454544322]
    | 15 => ![3740144255951,119879956898,20332657455,613828296]
    | 16 => ![3955271578872,169893456176,52412299519,361401685]
    | 17 => ![3210466527124,121430170871,21507644759,509365643]
    | 18 => ![2772687604677,125344171644,23827369174,424844984]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122462006249,19001215484,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62300629, 62300629, 62300629, 85331174, 62300629, 62300629, 62300629, 85331174, 58287396, 36900977, 77586641, 78929523, 132401847, 160586905],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 6472898, 6472898, 6472898, 4674017, 6472898, 6472898, 6472898, 4674017, 6930037, 11065507, 5162064, 5069149, 2941942, 2395265]⟩,
⟨67524,122462006249,19001215484,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62300629, 62300629, 62300629, 82939256, 62300629, 62300629, 62300629, 82939256, 58287396, 36044806, 76978068, 78929523, 132298554, 160586905],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 6472898, 6472898, 6472898, 4816310, 6472898, 6472898, 6472898, 4816310, 6930037, 11332644, 5204171, 5069149, 2944211, 2395265]⟩,
⟨67524,122462006249,19001215484,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62300629, 62300629, 62300629, 82939256, 62300629, 62300629, 62300629, 82939256, 58287396, 36044806, 76978068, 78929523, 132298554, 160586905],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 6472898, 6472898, 6472898, 4816310, 6472898, 6472898, 6472898, 4816310, 6930037, 11332644, 5204171, 5069149, 2944211, 2395265]⟩,
⟨52162,119850169152,20430294520,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 80517272, 80517277, 134163075, 161862488],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3747630, 6008752, 6008752, 6008752, 3098260, 6008752, 6008752, 6008752, 3098260, 6434890, 7874160, 4960391, 4960391, 2903256, 2374017]⟩,
⟨53724,122984405457,22429286559,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 82738311, 82738315, 134695929, 162227032],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 3392284, 5454823, 5454823, 5454823, 2808997, 5454823, 5454823, 5454823, 2808997, 5843818, 7235180, 4828264, 4828263, 2891552, 2367945]⟩,
⟨51492,119396186481,26202294396,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 86930405, 86930409, 134058709, 161791088],[3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 4639595, 4639595, 4639595, 3165943, 4639595, 4639595, 4639595, 3165943, 4969086, 8010493, 4578880, 4578880, 2905548, 2375207]⟩,
⟨54930,122948753056,22408314128,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 82715006, 82715010, 134690338, 162223207],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 3395312, 5460299, 5460299, 5460299, 2811841, 5460299, 5460299, 5460299, 2811841, 5849659, 7241144, 4829650, 4829650, 2891675, 2368009]⟩,
⟨51440,119404109733,25924422010,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 85761121, 86621680, 133789301, 161606777],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 4693789, 4693789, 4693789, 3340658, 4693789, 4693789, 4693789, 3340658, 5028058, 8389387, 4648439, 4597246, 2911466, 2378277]⟩,
⟨59598,123024222586,22452667111,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 82764328, 82764333, 134702171, 162231302],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 3388904, 5448710, 5448710, 5448710, 2805822, 5448710, 5448710, 5448710, 2805822, 5837297, 7228523, 4826716, 4826716, 2891415, 2367874]⟩,
⟨49350,119859815370,20328363525,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62131449, 98629521, 80404006, 80404010, 139849113, 162061392],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3765904, 6039096, 6039096, 6039096, 3115883, 6039096, 6039096, 6039096, 3115883, 6490271, 4019891, 4967129, 4967129, 2778361, 2370704]⟩,
⟨29424,169865237098,52402910286,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 170456466, 250671240, 250671240, 250671240, 170456466, 250671240, 250671240, 171810507, 171810507, 171810507, 170456466, 171810507, 171810507, 171810507, 202924353, 160742957, 103936881, 116041199, 116041204, 140489421, 166190559],[1838628, 2230868, 1838628, 2230868, 2230868, 1445339, 1445339, 1445339, 2230868, 1445339, 1445339, 2214510, 2214510, 2214510, 2230868, 2214510, 2214510, 2214510, 1838628, 2392665, 3795480, 3380391, 3380391, 2764296, 2301925]⟩,
⟨50208,121409778972,21503153738,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 85561961, 81709296, 81709301, 138272572, 163366683],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 3555306, 5696596, 5696596, 5696596, 2934566, 5696596, 5696596, 5696596, 2934566, 6101736, 4660287, 4889479, 4889479, 2812990, 2348962]⟩,
⟨47855,125323147606,23822513041,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 147054153, 147054153, 122797798, 78107443, 78107443, 78107443, 147054153, 78107443, 78107443, 78107443, 147054153, 73075980, 74761620, 84286272, 84286277, 136969560, 163782501],[2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2620679, 2620679, 3191168, 5126029, 5126029, 5126029, 2620679, 5126029, 5126029, 5126029, 2620679, 5491745, 5357528, 4736177, 4736177, 2841611, 2342036]⟩,
⟨67749,127556331815,24831291014,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 127998142, 81415203, 81415203, 81415203, 153281726, 81415203, 81415203, 81415203, 153281726, 76170663, 61223404, 85407235, 85407240, 135336236, 162665088],[2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 3045529, 4906974, 4906974, 4906974, 2516947, 4906974, 4906974, 4906974, 2516947, 5260036, 6590288, 4669492, 4669492, 2877487, 2360649]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_24_0 lg mn ≤ 111423624556682732 := by decide +kernel
theorem cert : Cert pk2_28_24_24_0 ![5000000000000,1490000000000,0,0] 111423624556682732 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_24_0 111423624556682732 ≤ 113899905544450607 := by decide +kernel
end pk2_28_24_24_0_v

namespace pk2_28_24_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55295050081,0,203172544],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1033045023],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11651488774,0,266317918],
![0,0,0,0],
![257684531630,412008526147,58825704767,2011811335],
![4228800077706,0,0,0],
![40458538978932,0,0,0],
![0,1071077316773,71245515413,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223932328926,127577716588,24836429599,407746484]
  | some i => match i.val with
    | 1 => ![448961411439,122500755318,19001228314,402054925]
    | 3 => ![414257574918,122500755318,19001228314,437450629]
    | 4 => ![414257574918,122500755318,19001228314,437450629]
    | 5 => ![1829779928142,119870289890,20434616458,598798585]
    | 7 => ![2008805453508,123005051710,22433935793,455058609]
    | 9 => ![1794715786334,119416253117,26207545956,512883963]
    | 10 => ![2006927017339,122969393550,22412957215,455519679]
    | 12 => ![1704201682122,119488704434,25929636344,541187889]
    | 13 => ![2010902486176,123044875271,22457356427,454544322]
    | 15 => ![3267442123549,119889388509,20332657209,605709752]
    | 16 => ![3600496007992,168701376551,51999237365,361401685]
    | 17 => ![3210466527124,121430170871,21507644699,501247571]
    | 18 => ![3001394910334,125344171644,23827368840,424844984]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122480190512,18997081023,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62287073, 62287073, 62287073, 85331174, 62287073, 62287073, 62287073, 85331174, 58274713, 36900977, 84118694, 86457667, 137460021, 165603660],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 6474290, 6474290, 6474290, 4674017, 6474290, 6474290, 6474290, 4674017, 6931669, 11065507, 4746146, 4607003, 2830838, 2311701]⟩,
⟨67524,122480190512,18997081023,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62287073, 62287073, 62287073, 82939256, 62287073, 62287073, 62287073, 82939256, 58274713, 36044806, 83608742, 86457667, 137356728, 165603660],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 6474290, 6474290, 6474290, 4816310, 6474290, 6474290, 6474290, 4816310, 6931669, 11332644, 4776483, 4607003, 2833107, 2311701]⟩,
⟨67524,122480190512,18997081023,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62287073, 62287073, 62287073, 82939256, 62287073, 62287073, 62287073, 82939256, 58274713, 36044806, 83608742, 86457667, 137356728, 165603660],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 6474290, 6474290, 6474290, 4816310, 6474290, 6474290, 6474290, 4816310, 6931669, 11332644, 4776483, 4607003, 2833107, 2311701]⟩,
⟨52162,119850149924,20430294131,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 88050014, 88050014, 139221249, 166879243],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3747630, 6008752, 6008752, 6008752, 3098260, 6008752, 6008752, 6008752, 3098260, 6434890, 7874160, 4521984, 4521984, 2792152, 2290454]⟩,
⟨53724,122984405457,22429286383,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 90271053, 90271053, 139754103, 167243787],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 3392284, 5454823, 5454823, 5454823, 2808997, 5454823, 5454823, 5454823, 2808997, 5843818, 7235180, 4409777, 4409777, 2780448, 2284381]⟩,
⟨51492,119396186481,26202294228,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 92298538, 94463147, 139116883, 166807843],[3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 4639595, 4639595, 4639595, 3165943, 4639595, 4639595, 4639595, 3165943, 4969086, 8010493, 4307348, 4197993, 2794445, 2291643]⟩,
⟨54930,122948753056,22408313907,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 90247748, 90247748, 139748512, 167239962],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 3395312, 5460299, 5460299, 5460299, 2811841, 5460299, 5460299, 5460299, 2811841, 5849659, 7241144, 4410954, 4410954, 2780571, 2284445]⟩,
⟨51440,119468626097,25924422152,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 90968486, 94154418, 138847475, 166623532],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 4693789, 4693789, 4693789, 3340658, 4693789, 4693789, 4693789, 3340658, 5028058, 8389387, 4374543, 4213589, 2800362, 2294713]⟩,
⟨59598,123024222586,22452667377,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 90297071, 90297071, 139760345, 167248057],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 3388904, 5448710, 5448710, 5448710, 2805822, 5448710, 5448710, 5448710, 2805822, 5837297, 7228523, 4408462, 4408462, 2780311, 2284310]⟩,
⟨49350,119869245458,20328363279,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 86967597, 87936748, 87936748, 143500329, 167082741],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3765904, 6039096, 6039096, 6039096, 3115883, 6039096, 6039096, 6039096, 3115883, 6467000, 4576667, 4527706, 4527706, 2698161, 2287064]⟩,
⟨29424,168673350003,51989914845,0,0,0,0,[202924353, 248159630, 248159630, 170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 146945235, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 95184290, 118833415, 123115072, 144491635, 170484896],[1838628, 1466027, 1466027, 2230868, 2230868, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 2622493, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 4165566, 3302193, 3182283, 2676387, 2230524]⟩,
⟨50208,121409778972,21503153678,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 85561961, 89242038, 89242038, 143330746, 168388032],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 3555306, 5696596, 5696596, 5696596, 2934566, 5696596, 5696596, 5696596, 2934566, 6101736, 4660287, 4461763, 4461763, 2701886, 2265322]⟩,
⟨47855,125323147606,23822512707,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 147054153, 147054153, 122797798, 78107443, 78107443, 78107443, 147054153, 78107443, 78107443, 78107443, 147054153, 73075980, 80404006, 91819014, 91819014, 142708462, 169264965],[2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2620679, 2620679, 3191168, 5126029, 5126029, 5126029, 2620679, 5126029, 5126029, 5126029, 2620679, 5491745, 4967129, 4331574, 4331574, 2715555, 2250715]⟩,
⟨67749,127556331815,24831290726,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 127998142, 81415203, 81415203, 81415203, 153281726, 81415203, 81415203, 81415203, 153281726, 76170663, 61223404, 92939977, 92939977, 140394410, 167681843],[2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 3045529, 4906974, 4906974, 4906974, 2516947, 4906974, 4906974, 4906974, 2516947, 5260036, 6590288, 4274943, 4274943, 2766383, 2277085]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_8_0 lg mn ≤ 113219310476311991 := by decide +kernel
theorem cert : Cert pk2_28_24_8_0 ![5000000000000,1490000000000,0,0] 113219310476311991 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_8_0 113219310476311991 ≤ 115695591464079866 := by decide +kernel
end pk2_28_24_8_0_v

namespace pk2_28_28_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180541094378,83550081587,0,259140027],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339513567],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12912155782,0,303213037],
![0,0,0,0],
![638344864895,406431959176,60728938312,1622857021],
![4080813975500,0,0,0],
![40606525081138,0,0,0],
![0,1069724712074,71062045244,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253375310098,106668970754,26912084031,473356463]
  | some i => match i.val with
    | 1 => ![448961423623,130101025024,17281464686,402054099]
    | 3 => ![414257557146,120161287825,19530583785,437450908]
    | 4 => ![414257557146,130101025026,17281464612,437450908]
    | 5 => ![1000601797436,98404162773,17557020193,608534161]
    | 7 => ![1081087536176,100380552683,18631517124,552610908]
    | 9 => ![982968506630,97592014033,18643456561,622406728]
    | 10 => ![1081214366398,100384151999,18633703734,552534607]
    | 12 => ![948797538184,96833979868,18046256111,649290397]
    | 13 => ![1112738033940,101482515991,20134576515,537133221]
    | 15 => ![3019585372796,98404162773,17557020193,594284448]
    | 16 => ![3394070153031,162513546551,55513806479,297858738]
    | 17 => ![2679651662341,99060415276,17830980088,580446960]
    | 18 => ![2386075030408,111953711005,25852704971,424844984]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130079232718,17277595149,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89062538, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 81944126, 86661483, 137460021, 165603660],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 4363132, 4363132, 4470831, 8021899, 8021899, 8021899, 4363132, 8021899, 8021899, 8021899, 4363132, 8397497, 11065507, 4875509, 4594878, 2830838, 2311701]⟩,
⟨67524,120141100861,19526350999,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81434173, 89160024, 137356728, 165603660],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 4549611, 4549611, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4905846, 4465906, 2833107, 2311701]⟩,
⟨67524,130079232720,17277595075,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81434173, 86661483, 137356728, 165603660],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 4549611, 4549611, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4905846, 4594878, 2833107, 2311701]⟩,
⟨52162,98387489746,17553162619,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 44888167, 86701458, 86967597, 138423639, 165909774],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3641799, 3641799, 4399087, 7024555, 7024555, 7024555, 3641799, 7024555, 7024555, 7024555, 3641799, 7522728, 9062354, 4592500, 4576667, 2809672, 2306602]⟩,
⟨53724,100363560454,18627481832,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 87884148, 88161253, 138663198, 166497461],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 4130219, 6607385, 6607385, 6607385, 3411169, 6607385, 6607385, 6607385, 3411169, 7077574, 8670284, 4530363, 4516364, 2804410, 2296813]⟩,
⟨51492,97575472173,18639426490,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 86442347, 88174516, 138371155, 166297664],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3408607, 3408607, 4127618, 6602872, 6602872, 6602872, 3408607, 6602872, 6602872, 6602872, 3408607, 7072863, 9152176, 4607914, 4515694, 2810825, 2300141]⟩,
⟨54930,100367159189,18629670804,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 87886012, 88163682, 138663575, 166497719],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 4129743, 6606558, 6606558, 6606558, 3410700, 6606558, 6606558, 6606558, 3410700, 7076712, 8669691, 4530269, 4516241, 2804402, 2296809]⟩,
⟨51440,96817560437,18042315144,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 85940224, 87511088, 138269448, 166228083],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3536789, 3536789, 4271708, 6828624, 6828624, 6828624, 3536789, 6828624, 6828624, 6828624, 3536789, 7308546, 9331954, 4637785, 4549210, 2813059, 2301300]⟩,
⟨59598,101465345786,20130262611,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 88349233, 89830998, 138757403, 166561910],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3150119, 3150119, 3802685, 6098048, 6098048, 6098048, 3150119, 6098048, 6098048, 6098048, 3150119, 6529496, 8522353, 4506867, 4432008, 2802341, 2295739]⟩,
⟨49350,98387489746,17553174550,0,0,0,0,[107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 94698049, 86967597, 86967597, 144432973, 165909774],[3668414, 3668414, 3668414, 3668414, 3668414, 3668414, 3668414, 3668414, 3641799, 3641799, 4399087, 7024555, 7024555, 7024555, 3641799, 7024555, 7024555, 7024555, 3641799, 7522728, 4186125, 4576667, 4576667, 2677676, 2306602]⟩,
⟨29424,162486519383,55503916330,0,0,0,0,[202924353, 202924353, 250671240, 250671240, 202924353, 250671240, 202924353, 202924353, 202924353, 202924353, 202924353, 181977428, 181977428, 181977428, 202924353, 181977428, 170456466, 181977428, 202924353, 170254953, 103936881, 121872066, 129133695, 145547595, 171207314],[1838628, 1838628, 1445339, 1445339, 1838628, 1445339, 1838628, 1838628, 1838628, 1838628, 1838628, 2091685, 2091685, 2091685, 1838628, 2091685, 2230868, 2091685, 1838628, 2234225, 3795480, 3217094, 3013727, 2653193, 2221797]⟩,
⟨50208,99043636258,17827082875,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 86311625, 87271938, 87271938, 143421189, 166214115],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 4327758, 6910001, 6910001, 6910001, 3582996, 6910001, 6910001, 6910001, 3582996, 7402768, 4615691, 4561292, 4561292, 2699900, 2301533]⟩,
⟨47855,111934849625,25847521731,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 159553856, 159553856, 133235694, 84746613, 84746613, 84746613, 159553856, 84746613, 84746613, 84746613, 159553856, 79287473, 79068859, 96183252, 96183252, 142547383, 169154765],[2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2412472, 2412472, 2923626, 4708792, 4708792, 4708792, 2412472, 4708792, 4708792, 4708792, 2412472, 5044383, 5059509, 4123326, 4123326, 2719093, 2252550]⟩,
⟨67749,106650962899,26906609925,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 152514967, 152514967, 138695360, 84560616, 84560616, 84560616, 152514967, 84560616, 84560616, 84560616, 152514967, 80868721, 51124285, 90415816, 97360114, 139175998, 166848285],[2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 2529719, 2529719, 2803703, 4719856, 4719856, 4719856, 2529719, 4719856, 4719856, 4719856, 2529719, 4939484, 7933271, 4402463, 4073565, 2793146, 2290969]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_28_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_12_0 lg mn ≤ 103785613796541409 := by decide +kernel
theorem cert : Cert pk2_28_28_12_0 ![5000000000000,1490000000000,0,0] 103785613796541409 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_12_0 103785613796541409 ≤ 106261894784309284 := by decide +kernel
end pk2_28_28_12_0_v

namespace pk2_28_28_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![18782272276,64761104410,0,228366029],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1142199856],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11131307826,0,274835881],
![0,0,0,0],
![521752844403,364340636756,52600976710,2300532580],
![2819714215567,0,0,0],
![40168206864418,0,0,0],
![0,1144282613713,72430579965,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1741566815309,118033304079,24696908613,435753407]
  | some i => match i.val with
    | 1 => ![448961411439,120186212300,19524943708,402054224]
    | 3 => ![414257567644,120186226305,19524943708,437451124]
    | 4 => ![414257567644,120186226305,19524943708,437451124]
    | 5 => ![1414335620173,111385764365,19776602694,543975797]
    | 7 => ![1542158901669,112751329145,20643686309,496065291]
    | 9 => ![1388166894703,109544928380,22466368845,554321648]
    | 10 => ![1541406588759,112735472639,20633614272,496347388]
    | 12 => ![1327493622029,108676666055,22009463496,582562706]
    | 13 => ![1562269939350,113175324329,20912895670,488527440]
    | 15 => ![3290605585634,111385764365,19776602694,524490495]
    | 16 => ![3672420993823,166418854951,51999237320,361401685]
    | 17 => ![2845898184483,111385764365,19776602694,524490495]
    | 18 => ![2708127525560,118968462892,23774562085,425617062]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120166021310,19520711833,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 80465747, 80465747, 80465747, 57437565, 57437565, 57437565, 80465747, 57437565, 57437565, 57437565, 80465747, 54929855, 36900977, 75676518, 80124443, 132401847, 160586905],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 4963456, 4963456, 4963456, 7039393, 7039393, 7039393, 4963456, 7039393, 7039393, 7039393, 4963456, 7367907, 11065507, 5294226, 4986472, 2941942, 2395265]⟩,
⟨67524,120166035313,19520711833,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77598687, 77598687, 77598687, 55391017, 55391017, 55391017, 77598687, 55391017, 55391017, 55391017, 77598687, 52972659, 36044806, 75067946, 80124443, 132298554, 160586905],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5161230, 5161230, 5161230, 7302742, 7302742, 7302742, 5161230, 7302742, 7302742, 7302742, 5161230, 7647343, 11332644, 5336333, 4986472, 2944211, 2395265]⟩,
⟨67524,120166035313,19520711833,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77598687, 77598687, 77598687, 55391017, 55391017, 55391017, 77598687, 55391017, 55391017, 55391017, 77598687, 52972659, 36044806, 75067946, 80124443, 132298554, 160586905],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5161230, 5161230, 5161230, 7302742, 7302742, 7302742, 5161230, 7302742, 7302742, 7302742, 5161230, 7647343, 11332644, 5336333, 4986472, 2944211, 2395265]⟩,
⟨52162,111366994713,19772386641,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 118397139, 118397139, 101921585, 64828795, 64828795, 64828795, 118397139, 64828795, 64828795, 64828795, 118397139, 60652705, 48228166, 80404006, 80404010, 133768421, 160866472],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3314411, 3314411, 3880692, 6213288, 6213288, 6213288, 3314411, 6213288, 6213288, 6213288, 3314411, 6656099, 8419357, 4967129, 4967129, 2911925, 2390608]⟩,
⟨53724,112732338944,20639326037,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 81367247, 81367251, 134148876, 161829713],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3710157, 5946530, 5946530, 5946530, 3062124, 5946530, 5946530, 5946530, 3062124, 6369047, 7892707, 4909827, 4909827, 2903568, 2374563]⟩,
⟨51492,109526456037,22461721345,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 116235207, 116235207, 115783694, 73646005, 73646005, 73646005, 116235207, 73646005, 73646005, 73646005, 116235207, 68901935, 47582564, 83269075, 83392065, 133690532, 161539205],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3374958, 3374958, 3387602, 5446358, 5446358, 5446358, 3374958, 5446358, 5446358, 5446358, 3374958, 5834787, 8536011, 4796689, 4789372, 2913635, 2379402]⟩,
⟨54930,112716484998,20629258341,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 81356058, 81356062, 134146637, 161818524],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3711962, 5949528, 5949528, 5949528, 3063865, 5949528, 5949528, 5949528, 3063865, 6372219, 7895633, 4910493, 4910492, 2903617, 2374750]⟩,
⟨51440,108658333942,22004882441,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 111222675, 111222675, 111222675, 72148243, 72148243, 72148243, 111222675, 72148243, 72148243, 72148243, 111222675, 67500654, 46085706, 82205096, 82884490, 133509942, 161415658],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3542093, 3542093, 3542093, 5565615, 5565615, 5565615, 3542093, 5565615, 5565615, 5565615, 3542093, 5962009, 8819590, 4859984, 4819568, 2917602, 2381460]⟩,
⟨59598,113156265650,20908456062,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 81666311, 81666315, 134208735, 161893725],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3661905, 5866410, 5866410, 5866410, 3015594, 5866410, 5866410, 5866410, 3015594, 6284265, 7814513, 4892036, 4892036, 2902253, 2373497]⟩,
⟨49350,111366994713,19772398571,0,0,0,0,[121140423, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828795, 64828795, 64828795, 122054244, 64828795, 64828795, 64828795, 122054244, 60652705, 94517198, 80404006, 80404010, 139352980, 160866472],[3237584, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3880692, 6213288, 6213288, 6213288, 3211992, 6213288, 6213288, 6213288, 3211992, 6656099, 4195262, 4967129, 4967129, 2789259, 2390608]⟩,
⟨29424,166391197047,51989914800,0,0,0,0,[202924353, 250671240, 250671240, 170456466, 250671240, 170456466, 250671240, 250671240, 250671240, 170456466, 250671240, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 146945235, 170456466, 159476139, 103936881, 116200049, 116200054, 140489421, 166190559],[1838628, 1445339, 1445339, 2230868, 1445339, 2230868, 1445339, 1445339, 1445339, 2230868, 1445339, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2622493, 2230868, 2413767, 3795480, 3375942, 3375942, 2764296, 2301925]⟩,
⟨50208,111366994713,19772391249,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828795, 64828795, 64828795, 122054244, 64828795, 64828795, 64828795, 122054244, 60652705, 83545924, 80404006, 80404010, 138029346, 160866472],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3880692, 6213288, 6213288, 6213288, 3211992, 6213288, 6213288, 6213288, 3211992, 6656099, 4780220, 4967129, 4967129, 2818333, 2390608]⟩,
⟨47855,118948468578,23769714481,0,0,0,0,[146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 122525661, 77934339, 77934339, 77934339, 146728261, 77934339, 77934339, 77934339, 146728261, 72914026, 80147016, 84845329, 84845333, 137619283, 164226999],[2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 3198789, 5138006, 5138006, 5138006, 2627259, 5138006, 5138006, 5138006, 2627259, 5504641, 4984911, 4702919, 4702919, 2827340, 2334632]⟩,
⟨67749,118013460799,24691792274,0,0,0,0,[143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 145431381, 145431381, 127279111, 80957845, 80957845, 80957845, 145431381, 80957845, 80957845, 80957845, 145431381, 75742766, 56301216, 85869961, 85869966, 134742397, 162258822],[2689829, 2689829, 2689829, 2689829, 2689829, 2689829, 2689829, 2689829, 2655745, 2655745, 3065666, 4934182, 4934182, 4934182, 2655745, 4934182, 4934182, 4934182, 2655745, 5289642, 7185618, 4641965, 4641964, 2890531, 2367416]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_28_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_24_0 lg mn ≤ 106335665738970702 := by decide +kernel
theorem cert : Cert pk2_28_28_24_0 ![5000000000000,1490000000000,0,0] 106335665738970702 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_24_0 106335665738970702 ≤ 108811946726738577 := by decide +kernel
end pk2_28_28_24_0_v

namespace pk2_28_28_28_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180541094378,83550081587,0,248653417],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1350000176],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12846051497,0,303213037],
![0,0,0,0],
![638344864895,355832815377,55022217219,1949335621],
![2817352138239,0,0,0],
![40170568941746,0,0,0],
![0,1145137327484,72219367894,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253375310070,109458743983,26368290951,473356463]
  | some i => match i.val with
    | 1 => ![448961411439,129953193464,17314915360,402054099]
    | 3 => ![414257557146,120024437256,19561549436,437450908]
    | 4 => ![414257557146,129953193466,17314915271,437450908]
    | 5 => ![1000601797436,98093223442,17647223164,601862751]
    | 7 => ![1081087536176,100380552683,18631517241,552610761]
    | 9 => ![982968506630,97592014033,18643456561,619222589]
    | 10 => ![1081214366398,100384151999,18633703761,552534607]
    | 12 => ![948797538184,96834068778,18046256212,635558236]
    | 13 => ![1112738033940,101482515991,20134576735,537133221]
    | 15 => ![3019585372796,98061208847,17653053923,601516184]
    | 16 => ![3019585372796,140446345046,51999237320,361401685]
    | 17 => ![2634457355046,99060415276,17830980333,590933750]
    | 18 => ![2337523138595,111953711005,25911041380,424844984]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129931425034,17311040421,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89234931, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 75635097, 80359078, 132401847, 160586905],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 4363132, 4363132, 4462122, 8021899, 8021899, 8021899, 4363132, 8021899, 8021899, 8021899, 4363132, 8397497, 11065507, 5297092, 4970238, 2941942, 2395265]⟩,
⟨67524,120004272394,19557311648,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 75026524, 82854858, 132298554, 160586905],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 4549611, 4549611, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 5339199, 4821330, 2944211, 2395265]⟩,
⟨67524,129931425036,17311040332,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 75026524, 80359078, 132298554, 160586905],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 4549611, 4549611, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 5339199, 4970238, 2944211, 2395265]⟩,
⟨52162,98076600633,17643351021,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108912471, 108912471, 90947527, 57848566, 57848566, 57848566, 108912471, 57848566, 57848566, 57848566, 108912471, 54122122, 44888167, 80728233, 80728238, 133365465, 160956065],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3622437, 3622437, 4375601, 6986506, 6986506, 6986506, 3622437, 6986506, 6986506, 6986506, 3622437, 7483230, 9062354, 4947841, 4947841, 2920776, 2389116]⟩,
⟨53724,100363560454,18627481949,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 81821683, 81821688, 133605024, 161480706],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 4130219, 6607385, 6607385, 6607385, 3411169, 6607385, 6607385, 6607385, 3411169, 7077574, 8670284, 4882793, 4882793, 2915514, 2380377]⟩,
⟨51492,97575472173,18639426490,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 80404006, 81834951, 133312981, 161280909],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3408607, 3408607, 4127618, 6602872, 6602872, 6602872, 3408607, 6602872, 6602872, 6602872, 3408607, 7072863, 9152176, 4967129, 4882004, 2921928, 2383705]⟩,
⟨54930,100367159189,18629670831,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 81824112, 81824117, 133605401, 161480964],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 4129743, 6606558, 6606558, 6606558, 3410700, 6606558, 6606558, 6606558, 3410700, 7076712, 8669691, 4882649, 4882648, 2915505, 2380372]⟩,
⟨51440,96817649332,18042315245,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 80404006, 81171523, 133211274, 161211328],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3536789, 3536789, 4271708, 6828624, 6828624, 6828624, 3536789, 6828624, 6828624, 6828624, 3536789, 7308546, 9331954, 4967129, 4921470, 2924162, 2384864]⟩,
⟨59598,101465345786,20130262831,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 83278895, 83491433, 133699229, 161545155],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3150119, 3150119, 3802685, 6098048, 6098048, 6098048, 3150119, 6098048, 6098048, 6098048, 3150119, 6529496, 8522353, 4796105, 4783461, 2913444, 2379303]⟩,
⟨49350,98044591209,17649192769,0,0,0,0,[106306945, 106306945, 106306945, 106306945, 106306945, 106306945, 106306945, 106306945, 108948456, 108948456, 90977577, 57867679, 57867679, 57867679, 108948456, 57867679, 57867679, 57867679, 108948456, 54140004, 94698049, 80734711, 80734715, 139374799, 160962542],[3713053, 3713053, 3713053, 3713053, 3713053, 3713053, 3713053, 3713053, 3621186, 3621186, 4374083, 6984046, 6984046, 6984046, 3621186, 6984046, 6984046, 6984046, 3621186, 7480677, 4186125, 4947456, 4947456, 2788779, 2389008]⟩,
⟨29424,140422881895,51989914800,0,0,0,0,[207962177, 207962177, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 94698049, 116717711, 118889804, 139374799, 165428007],[1797132, 1797132, 1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 4186125, 3361445, 3300614, 2788779, 2314627]⟩,
⟨50208,99043636258,17827083120,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 85196646, 80932369, 80932373, 138228498, 161160200],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 4327758, 6910001, 6910001, 6910001, 3582996, 6910001, 6910001, 6910001, 3582996, 7402768, 4682020, 4935697, 4935697, 2813958, 2385715]⟩,
⟨47855,111934849625,25905848719,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 159913886, 159913886, 133536338, 84937842, 84937842, 84937842, 159913886, 84937842, 84937842, 84937842, 159913886, 79466384, 77871050, 89908488, 89908493, 137344698, 164039146],[2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2406475, 2406475, 2917022, 4697416, 4697416, 4697416, 2406475, 4697416, 4697416, 4697416, 2406475, 5032004, 5142385, 4428094, 4428093, 2833371, 2337761]⟩,
⟨67749,109440285558,26362904671,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 152514967, 152514967, 135892842, 84560616, 84560616, 84560616, 152514967, 84560616, 84560616, 84560616, 152514967, 80868721, 51124285, 85745136, 90416450, 134117824, 161831530],[2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 2529719, 2529719, 2865261, 4719856, 4719856, 4719856, 2529719, 4719856, 4719856, 4719856, 2529719, 4939484, 7933271, 4649390, 4402431, 2904250, 2374533]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_28_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_28_0 lg mn ≤ 101992166064402430 := by decide +kernel
theorem cert : Cert pk2_28_28_28_0 ![5000000000000,1490000000000,0,0] 101992166064402430 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_28_0 101992166064402430 ≤ 104468447052170305 := by decide +kernel
end pk2_28_28_28_0_v

namespace pk2_28_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145967374798,87603377657,51056049,201742961],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1063445029],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7218739265,317447299,233118996],
![0,0,0,0],
![204768357123,439637110481,64326669968,1734917894],
![5724867104016,0,0,0],
![40345527164829,0,0,0],
![0,992597795980,69633593512,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223932328926,127577716588,24836429740,407746484]
  | some i => match i.val with
    | 1 => ![448961423511,123984456520,18665596152,402054612]
    | 3 => ![414257554518,123984456520,18665596152,437450629]
    | 4 => ![414257554518,123984456520,18665596152,437450629]
    | 5 => ![1829779928142,119870272456,20434616470,562850242]
    | 7 => ![2008805453508,123005051710,22433935793,455058609]
    | 9 => ![1794715786334,119635520182,26207545969,512883963]
    | 10 => ![2006927017339,122969393550,22412957260,455519426]
    | 12 => ![1704201682122,120130492155,25929636414,541187889]
    | 13 => ![2010902486176,123044875271,22457356129,454544322]
    | 15 => ![3487735611730,119752101961,20332657279,572105522]
    | 16 => ![3602750194894,147623248208,51948186329,361401685]
    | 17 => ![3210466527124,121430170871,21507644479,493792024]
    | 18 => ![2908343721626,125344171644,23827368853,424844984]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,123963652085,18661503068,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61354200, 61354200, 61354200, 95391791, 61354200, 61354200, 61354200, 95391791, 58375513, 39196622, 89795764, 92605177, 141853527, 169960505],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4156792, 4156792, 4156792, 6575205, 6575205, 6575205, 4156792, 6575205, 6575205, 6575205, 4156792, 6918699, 10403645, 4433788, 4291857, 2734334, 2239129]⟩,
⟨67524,123963652085,18661503068,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 89369676, 92605177, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4271917, 4271917, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6918699, 10642971, 4455314, 4291857, 2736602, 2239129]⟩,
⟨67524,123963652085,18661503068,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 89369676, 92605177, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4271917, 4271917, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6918699, 10642971, 4455314, 4291857, 2736602, 2239129]⟩,
⟨52162,119850132492,20430294143,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126430364, 126430364, 105575871, 67153152, 67153152, 67153152, 126430364, 67153152, 67153152, 67153152, 128389539, 63800913, 53795003, 94570377, 94570377, 143614755, 171236088],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3089436, 3089436, 3738479, 5993558, 5993558, 5993558, 3089436, 5993558, 5993558, 5993558, 3034568, 6318838, 7529934, 4192575, 4192575, 2695648, 2221449]⟩,
⟨53724,122984405457,22429286383,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138769468, 138769468, 115879659, 73707037, 73707037, 73707037, 138769468, 73707037, 73707037, 73707037, 140728643, 69932615, 58211699, 96791416, 96791416, 144147609, 171600632],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2802076, 2802076, 3384915, 5441498, 5441498, 5441498, 2802076, 5441498, 5441498, 5441498, 2759042, 5742032, 6939778, 4097611, 4097611, 2683944, 2217045]⟩,
⟨51492,119615418133,26202294241,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 133759125, 133759125, 133759125, 86077150, 86077150, 86077150, 133759125, 86077150, 86077150, 86077150, 133759125, 81505881, 52929942, 96630381, 100983510, 143510389, 171164688],[3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 2912129, 2912129, 2912129, 4629639, 4629639, 4629639, 2912129, 4629639, 4629639, 4629639, 2912129, 4901580, 7653442, 4104420, 3920357, 2697940, 2222312]⟩,
⟨54930,122948753056,22408313952,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138639996, 138639996, 115771543, 73638268, 73638268, 73638268, 138639996, 73638268, 73638268, 73638268, 140599171, 69868276, 58165356, 96768111, 96768111, 144142018, 171596807],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2804919, 2804919, 3387943, 5446974, 5446974, 5446974, 2804919, 5446974, 5446974, 5446974, 2761886, 5747155, 6945741, 4098597, 4098597, 2684066, 2217092]⟩,
⟨51440,120110310165,25924422222,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 80653561, 50696888, 95519064, 100674781, 143240981, 170980377],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3058904, 3058904, 3058904, 4745574, 4745574, 4745574, 3058904, 4745574, 4745574, 4745574, 3058904, 4952284, 8000629, 4151410, 3933411, 2703858, 2224539]⟩,
⟨59598,123024222586,22452667080,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138914010, 138914010, 116000359, 73783810, 73783810, 73783810, 138914010, 73783810, 73783810, 73783810, 140873185, 70004443, 58263437, 96817433, 96817433, 144153851, 171604902],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2798901, 2798901, 3381535, 5435385, 5435385, 5435385, 2798901, 5435385, 5435385, 5435385, 2755867, 5736313, 6933120, 4096511, 4096511, 2683807, 2216994]⟩,
⟨49350,119731981083,20328363349,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125801106, 125801106, 105050408, 66818923, 66818923, 66818923, 125801106, 66818923, 66818923, 66818923, 127760281, 63488214, 94698049, 94457111, 94457111, 148549520, 171812439],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3107059, 3107059, 3756753, 6023903, 6023903, 6023903, 3107059, 6023903, 6023903, 6023903, 3052191, 6350948, 4186125, 4198297, 4198297, 2595771, 2214487]⟩,
⟨29424,147598625934,51938872053,0,0,0,0,[203749920, 170456466, 203749920, 202924353, 170456466, 170456466, 202924353, 202924353, 250671240, 202924353, 250671240, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 160449719, 97535551, 118829110, 129578722, 148891851, 174846331],[1831828, 2230868, 1831828, 1838628, 2230868, 2230868, 1838628, 1838628, 1445339, 1838628, 1445339, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2397550, 4066147, 3302314, 3003952, 2590069, 2177835]⟩,
⟨50208,121409778972,21503153458,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 133052720, 133052720, 111105880, 70670600, 70670600, 70670600, 133052720, 70670600, 70670600, 70670600, 135011895, 67091777, 87857606, 95762401, 95762401, 147724252, 173117729],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2927645, 2927645, 3546155, 5683271, 5683271, 5683271, 2927645, 5683271, 5683271, 5683271, 2884611, 5999131, 4531704, 4141121, 4141121, 2609517, 2198718]⟩,
⟨47855,125323147606,23822512720,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 147369253, 147369253, 123060923, 78274791, 78274791, 78274791, 147369253, 78274791, 78274791, 78274791, 149328428, 74206128, 80404006, 98339377, 98339377, 146825009, 173432333],[2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2615430, 2615430, 3183799, 5114450, 5114450, 5114450, 2615430, 5114450, 5114450, 5114450, 2582797, 5401758, 4967129, 4032159, 4032159, 2625134, 2194917]⟩,
⟨67749,127556331815,24831290867,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153596826, 153596826, 128261267, 81582552, 81582552, 81582552, 153596826, 81582552, 81582552, 81582552, 155556001, 77300811, 63519049, 99460340, 99460340, 144787916, 172038688],[2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2511698, 2511698, 3038160, 4897019, 4897019, 4897019, 2511698, 4897019, 4897019, 4897019, 2479064, 5181841, 6347782, 3984761, 3984761, 2669879, 2211753]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_8_0_0 lg mn ≤ 115914162985329887 := by decide +kernel
theorem cert : Cert pk2_28_8_0_0 ![5000000000000,1490000000000,0,0] 115914162985329887 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_8_0_0 115914162985329887 ≤ 118390443973097762 := by decide +kernel
end pk2_28_8_0_0_v

namespace pk2_28_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55164755629,0,203172544],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1040500609],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11729150270,0,266317919],
![0,0,0,0],
![257684531630,469391804263,63737071791,1763737468],
![5745363356498,0,0,0],
![40418082112638,0,0,0],
![0,992003453182,70312891965,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223932328926,127577716588,24836429833,407746484]
  | some i => match i.val with
    | 1 => ![448961411439,122752316558,18944399168,402054241]
    | 3 => ![414257554518,122752316558,18944399168,437450629]
    | 4 => ![414257554518,122752316558,18944399168,437450629]
    | 5 => ![1829779928142,119870281853,20434616793,588999225]
    | 7 => ![2008805453508,123005051710,22433935793,455058609]
    | 9 => ![1794715786334,119416253117,26207545956,512883963]
    | 10 => ![2006927017339,122969393550,22412957215,455519895]
    | 12 => ![1704201682122,118898352194,25929636202,541187889]
    | 13 => ![2010902486176,123044875271,22457356116,454544322]
    | 15 => ![3580786800439,120019682962,20332657015,598254164]
    | 16 => ![3604478827701,168831673810,51999237320,361401685]
    | 17 => ![3210466527124,121430170871,21507644705,493791653]
    | 18 => ![3001394910334,125344171644,23827369120,424844984]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122731711124,18940261055,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 88904947, 91850546, 141853527, 169960505],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 6493420, 6493420, 6493420, 4674017, 6493420, 6493420, 6493420, 4674017, 6954097, 11065507, 4478793, 4329981, 2734334, 2239129]⟩,
⟨67524,122731711124,18940261055,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 88478859, 91850546, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 6493420, 6493420, 6493420, 4816310, 6493420, 6493420, 6493420, 4816310, 6954097, 11332644, 4500318, 4329981, 2736602, 2239129]⟩,
⟨67524,122731711124,18940261055,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 88478859, 91850546, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 6493420, 6493420, 6493420, 4816310, 6493420, 6493420, 6493420, 4816310, 6954097, 11332644, 4500318, 4329981, 2736602, 2239129]⟩,
⟨52162,119850141888,20430294466,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 93506025, 93506025, 143614755, 171236088],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3747630, 6008752, 6008752, 6008752, 3098260, 6008752, 6008752, 6008752, 3098260, 6434890, 7874160, 4246346, 4246346, 2695648, 2221449]⟩,
⟨53724,122984405457,22429286383,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 95727063, 95727063, 144147609, 171600632],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 3392284, 5454823, 5454823, 5454823, 2808997, 5454823, 5454823, 5454823, 2808997, 5843818, 7235180, 4142615, 4142615, 2683944, 2217045]⟩,
⟨51492,119396186481,26202294228,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 95739564, 99919157, 143510389, 171164688],[3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 4639595, 4639595, 4639595, 3165943, 4639595, 4639595, 4639595, 3165943, 4969086, 8010493, 4142087, 3965361, 2697940, 2222312]⟩,
⟨54930,122948753056,22408313907,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 95703758, 95703758, 144142018, 171596807],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 3395312, 5460299, 5460299, 5460299, 2811841, 5460299, 5460299, 5460299, 2811841, 5849659, 7241144, 4143601, 4143601, 2684066, 2217092]⟩,
⟨51440,118878369203,25924422010,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 94628247, 99610428, 143240981, 170980377],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 4693789, 4693789, 4693789, 3340658, 4693789, 4693789, 4693789, 3340658, 5028058, 8389387, 4189652, 3978415, 2703858, 2224539]⟩,
⟨59598,123024222586,22452667067,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 95753081, 95753081, 144153851, 171604902],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 3388904, 5448710, 5448710, 5448710, 2805822, 5448710, 5448710, 5448710, 2805822, 5837297, 7228523, 4141515, 4141515, 2683807, 2216994]⟩,
⟨49350,119999518868,20328363085,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 94698049, 93392758, 93392758, 148826479, 171502717],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3765904, 6039096, 6039096, 6039096, 3115883, 6039096, 6039096, 6039096, 3115883, 6467000, 4186125, 4252069, 4252069, 2591157, 2218228]⟩,
⟨29424,168803626217,51989914800,0,0,0,0,[248434148, 170456466, 248434148, 202924353, 170456466, 170456466, 202924353, 202924353, 248434148, 202924353, 248434148, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 95282552, 117959517, 128571082, 148896996, 174849851],[1463766, 2230868, 1463766, 1838628, 2230868, 2230868, 1838628, 1838628, 1463766, 1838628, 1463766, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 4161411, 3326667, 3029484, 2589983, 2177792]⟩,
⟨50208,121409778972,21503153684,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 85561961, 94698049, 94698049, 147724252, 172808008],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 3555306, 5696596, 5696596, 5696596, 2934566, 5696596, 5696596, 5696596, 2934566, 6101736, 4660287, 4186125, 4186125, 2609517, 2202459]⟩,
⟨47855,125323147606,23822512987,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 147054153, 147054153, 122797798, 78107443, 78107443, 78107443, 147054153, 78107443, 78107443, 78107443, 147054153, 73075980, 80404006, 97275025, 97275025, 147101968, 173621810],[2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2620679, 2620679, 3191168, 5126029, 5126029, 5126029, 2620679, 5126029, 5126029, 5126029, 2620679, 5491745, 4967129, 4077163, 4077163, 2619883, 2192628]⟩,
⟨67749,127556331815,24831290960,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 127998142, 81415203, 81415203, 81415203, 153281726, 81415203, 81415203, 81415203, 153281726, 76170663, 61223404, 98395988, 98395988, 144787916, 172038688],[2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 3045529, 4906974, 4906974, 4906974, 2516947, 4906974, 4906974, 4906974, 2516947, 5260036, 6590288, 4029765, 4029765, 2669879, 2211753]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_28_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_8_8_0 lg mn ≤ 114751377105289008 := by decide +kernel
theorem cert : Cert pk2_28_8_8_0 ![5000000000000,1490000000000,0,0] 114751377105289008 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_8_8_0 114751377105289008 ≤ 117227658093056883 := by decide +kernel
end pk2_28_8_8_0_v

namespace pk2_29_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531645933463,110814819203,1276140765,172907690],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1031431507],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8983418566,195791768,232802982],
![0,0,0,0],
![0,413455907460,70101732815,1523685499],
![6049180484046,0,0,0],
![39840303583257,0,0,0],
![0,993802878153,62755101482,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067502220935,124119572770,23089450652,440662951]
  | some i => match i.val with
    | 1 => ![448961423511,123984456520,18665595909,402054942]
    | 3 => ![414257560091,123984456520,18665595909,437450629]
    | 4 => ![414257560091,123984456520,18665595909,437450629]
    | 5 => ![1829779928142,119870272456,20434616785,520763340]
    | 7 => ![2008805453508,123005051710,22433935749,455058609]
    | 9 => ![1823245067767,121505967677,25790578179,503962852]
    | 10 => ![2006927017339,122969393550,22412957262,455519426]
    | 12 => ![1704201682122,120130492155,25929636142,541187889]
    | 13 => ![2010902486176,123044875271,22457356098,454544322]
    | 15 => ![3065985354866,119752066196,20332657167,525073599]
    | 16 => ![4136764956778,149366884640,50723106139,361401685]
    | 17 => ![2594243085731,121430170871,21507644697,475400972]
    | 18 => ![2571369339069,122757704276,22288450331,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,123963652085,18661502825,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 95998810, 100246476, 141853527, 169960505],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 3214233, 3214233, 3844708, 6157704, 6157704, 6157704, 3214233, 6157704, 6157704, 6157704, 3214233, 6528455, 9320810, 4131125, 3951521, 2734334, 2239129]⟩,
⟨67524,123963652085,18661502825,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 95572722, 100246476, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 3281221, 3281221, 3844708, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6528455, 9512787, 4149141, 3951521, 2736602, 2239129]⟩,
⟨67524,123963652085,18661502825,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 95572722, 100246476, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 3281221, 3281221, 3844708, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6528455, 9512787, 4149141, 3951521, 2736602, 2239129]⟩,
⟨52162,119850132492,20430294458,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 133991162, 133991162, 111889526, 71169036, 71169036, 71169036, 133991162, 71169036, 71169036, 71169036, 135199520, 67185000, 58258197, 102211677, 102211677, 143614755, 171236088],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 2907032, 2907032, 3518901, 5643583, 5643583, 5643583, 2907032, 5643583, 5643583, 5643583, 2880490, 5990667, 6933795, 3868427, 3868427, 2695648, 2221449]⟩,
⟨53724,122984405457,22429286339,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 146330266, 146330266, 122193314, 77722921, 77722921, 77722921, 146330266, 77722921, 77722921, 77722921, 147538624, 73316702, 62674894, 104432715, 104432715, 144147609, 171600632],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2636001, 2636001, 3208097, 5152635, 5152635, 5152635, 2636001, 5152635, 5152635, 5152635, 2612609, 5472578, 6434466, 3778235, 3778235, 2683944, 2217045]⟩,
⟨51492,121485563537,25785393795,0,0,0,0,[125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 162307884, 162307884, 139492267, 88726189, 88726189, 88726189, 162307884, 88726189, 88726189, 88726189, 162307884, 83611171, 58096978, 103183706, 108161601, 143595304, 171222781],[3110874, 3110874, 3110874, 3110874, 3110874, 3110874, 3110874, 3110874, 2366598, 2366598, 2786199, 4487823, 4487823, 4487823, 2366598, 4487823, 4487823, 4487823, 2366598, 4776338, 6954540, 3827326, 3648551, 2696075, 2221610]⟩,
⟨54930,122948753056,22408313954,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 146200794, 146200794, 122085199, 77654152, 77654152, 77654152, 146200794, 77654152, 77654152, 77654152, 147409152, 73252363, 62628550, 104409410, 104409410, 144142018, 171596807],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2638845, 2638845, 3211125, 5157393, 5157393, 5157393, 2638845, 5157393, 5157393, 5157393, 2614766, 5477701, 6439225, 3779046, 3779046, 2684066, 2217092]⟩,
⟨51440,120110310165,25924421950,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 140208924, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84037648, 55160083, 101722110, 105262689, 143240981, 170980377],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 2503267, 2503267, 2770458, 4738874, 4738874, 4738874, 2503267, 4738874, 4738874, 4738874, 2503267, 4750967, 7335037, 3889127, 3749370, 2703858, 2224539]⟩,
⟨59598,123024222586,22452667049,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 146474808, 146474808, 122314014, 77799694, 77799694, 77799694, 146474808, 77799694, 77799694, 77799694, 147683166, 73388530, 62726632, 104458733, 104458733, 144153851, 171604902],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2632826, 2632826, 3204717, 5147323, 5147323, 5147323, 2632826, 5147323, 5147323, 5147323, 2610202, 5466859, 6429153, 3777331, 3777331, 2683807, 2216994]⟩,
⟨49350,119731945324,20328363237,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 133361904, 133361904, 111364064, 70834807, 70834807, 70834807, 133361904, 70834807, 70834807, 70834807, 134570262, 66872302, 88756340, 102098410, 102098410, 147294216, 171812439],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 2920854, 2920854, 3537175, 5670196, 5670196, 5670196, 2920854, 5670196, 5670196, 5670196, 2894312, 6019057, 4486300, 3873216, 3873216, 2616680, 2214487]⟩,
⟨29424,149341980755,50713989724,0,0,0,0,[207423586, 170456466, 207423586, 170456466, 170456466, 207423586, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 250671240, 170456466, 170456466, 170456466, 250671240, 160076614, 115173298, 131588693, 135859083, 150481301, 175933728],[1801568, 2230868, 1801568, 2230868, 2230868, 1801568, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 1445339, 2230868, 2230868, 2230868, 1445339, 2403765, 3404697, 2959803, 2866003, 2563593, 2164698]⟩,
⟨50208,121409778972,21503153676,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 140613518, 140613518, 117419535, 74686484, 74686484, 74686484, 140613518, 74686484, 74686484, 74686484, 141821876, 70475864, 77118094, 103403701, 103403701, 145890115, 172792740],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2761571, 2761571, 3341790, 5363511, 5363511, 5363511, 2761571, 5363511, 5363511, 5363511, 2735029, 5698776, 5194483, 3818024, 3818024, 2645669, 2202644]⟩,
⟨47855,122737097971,22283842745,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 145432380, 145432380, 121443534, 77246011, 77246011, 77246011, 145432380, 77246011, 77246011, 77246011, 146640739, 72870514, 76553780, 104271096, 104271096, 145822033, 172746163],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2655723, 2655723, 3229095, 5185632, 5185632, 5185632, 2655723, 5185632, 5185632, 5185632, 2629182, 5508105, 5233528, 3783856, 3783856, 2647165, 2203206]⟩,
⟨60285,124098746513,23084633116,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 150375876, 150375876, 125571607, 79871737, 79871737, 79871737, 150375876, 79871737, 79871737, 79871737, 151584234, 75327097, 64122992, 105160925, 105160925, 144322315, 171720154],[2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2565349, 2565349, 3113486, 5003957, 5003957, 5003957, 2565349, 5003957, 5003957, 5003957, 2545222, 5318403, 6285765, 3752910, 3752910, 2680106, 2215602]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_0_0_0 lg mn ≤ 113820668332940906 := by decide +kernel
theorem cert : Cert pk2_29_0_0_0 ![5000000000000,1490000000000,0,0] 113820668332940906 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_0_0_0 113820668332940906 ≤ 116213409993266841 := by decide +kernel
end pk2_29_0_0_0_v

namespace pk2_29_12_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![342024002799,96624551896,223123579,223079430],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1128725332],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8175480730,0,273911053],
![0,0,0,0],
![291562314172,440807626596,66743289249,1558119759],
![5724867104016,0,0,0],
![40345527164829,0,0,0],
![0,993416303164,66674394441,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1611060997412,114493752570,21566024230,474118820]
  | some i => match i.val with
    | 1 => ![448961423511,120943644046,19353555909,402054224]
    | 3 => ![414257554518,120943662009,19353555909,437450629]
    | 4 => ![414257554518,120943662009,19353555909,437450629]
    | 5 => ![1414335620173,110520420653,19626715690,555718941]
    | 7 => ![1542158901669,112751329145,20643686102,496065291]
    | 9 => ![1388166894703,109544928380,22466368811,567945992]
    | 10 => ![1541406588759,112735472639,20633614626,496348026]
    | 12 => ![1327493622029,108676698659,22009463462,598750815]
    | 13 => ![1562269939350,113175324329,20912895454,488527440]
    | 15 => ![2543776722883,110520420653,19626715690,535732462]
    | 16 => ![3192413398492,142811340867,48803794061,361401685]
    | 17 => ![2159146695216,111385722197,19776602609,520344035]
    | 18 => ![2132359775672,112529528270,20502854146,500008644]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120923330725,19349351714,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 107170390, 107170390, 100891251, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 89795764, 95892544, 141853527, 169960505],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 3683024, 3683024, 3924258, 6848341, 6848341, 6848341, 3683024, 6848341, 6848341, 6848341, 3683024, 6848341, 10403645, 4433788, 4135618, 2734334, 2239129]⟩,
⟨67524,120923348685,19349351714,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 100891251, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 89369676, 95892544, 141750234, 169960505],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 3782735, 3782735, 3924258, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4455314, 4135618, 2736602, 2239129]⟩,
⟨67524,120923348685,19349351714,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 100891251, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 89369676, 95892544, 141750234, 169960505],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 3782735, 3782735, 3924258, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4455314, 4135618, 2736602, 2239129]⟩,
⟨52162,110501790760,19622523845,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 122506237, 122506237, 102299022, 65068853, 65068853, 65068853, 122506237, 65068853, 65068853, 65068853, 122506237, 60877301, 50523811, 95432930, 96195996, 143220101, 170263958],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3199333, 3199333, 3864733, 6188637, 6188637, 6188637, 3199333, 6188637, 6188637, 6188637, 3199333, 6630199, 8027906, 4155052, 4122788, 2704317, 2234075]⟩,
⟨53724,112732338944,20639325830,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 128782625, 128782625, 107540130, 68402542, 68402542, 68402542, 128782625, 68402542, 68402542, 68402542, 128782625, 63996243, 53677314, 97002323, 97325746, 143600556, 171226374],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3023559, 3023559, 3670165, 5880127, 5880127, 5880127, 3023559, 5880127, 5880127, 5880127, 3023559, 6298780, 7546737, 4088694, 4075018, 2695960, 2221567]⟩,
⟨51492,109526456037,22461721311,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 140031589, 140031589, 116933594, 74377401, 74377401, 74377401, 140031589, 74377401, 74377401, 74377401, 140031589, 69586219, 49878209, 95111635, 99350560, 143142212, 170912805],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 2774353, 2774353, 3355399, 5388121, 5388121, 5388121, 2774353, 5388121, 5388121, 5388121, 2774353, 5772662, 8133637, 4168638, 3989403, 2706027, 2225355]⟩,
⟨54930,112716484998,20629258695,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 128720465, 128720465, 107488223, 68369526, 68369526, 68369526, 128720465, 68369526, 68369526, 68369526, 128720465, 63965354, 53658752, 96993085, 97314558, 143598317, 171224842],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3025300, 3025300, 3671970, 5883124, 5883124, 5883124, 3025300, 5883124, 5883124, 5883124, 3025300, 6301952, 7549387, 4089084, 4075491, 2696009, 2221585]⟩,
⟨51440,108658366541,22004882407,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 137211727, 129133695, 114578865, 72879638, 72879638, 72879638, 137211727, 72879638, 72879638, 72879638, 137211727, 68184938, 48381351, 94366698, 98842985, 142961622, 170789258],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 2836292, 3013727, 3425370, 5507379, 5507379, 5507379, 2836292, 5507379, 5507379, 5507379, 2836292, 5899883, 8392831, 4202865, 4010865, 2709994, 2226848]⟩,
⟨59598,113156265650,20908455846,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 130444091, 130444091, 108927540, 69285025, 69285025, 69285025, 130444091, 69285025, 69285025, 69285025, 130444091, 64821880, 54173467, 97249242, 97624810, 143660415, 171267325],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 2984944, 2984944, 3621913, 5800007, 5800007, 5800007, 2984944, 5800007, 5800007, 5800007, 2984944, 6213998, 7475900, 4078253, 4062373, 2694645, 2221072]⟩,
⟨49350,110501790760,19622535775,0,0,0,0,[118662400, 118662400, 118662400, 118662400, 118662400, 118662400, 118662400, 118662400, 122506237, 122506237, 102299022, 65068853, 65068853, 65068853, 122506237, 65068853, 65068853, 65068853, 122506237, 60877301, 78387996, 96195996, 96195996, 146581787, 170263958],[3306982, 3306982, 3306982, 3306982, 3306982, 3306982, 3306982, 3306982, 3199333, 3199333, 3864733, 6188637, 6188637, 6188637, 3199333, 6188637, 6188637, 6188637, 3199333, 6630199, 5106618, 4122788, 4122788, 2630476, 2234075]⟩,
⟨29424,142787495752,48794987629,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 202924353, 250671240, 170456466, 160713012, 160713012, 160713012, 202924353, 160713012, 160713012, 160713012, 202924353, 150360334, 94390366, 117263856, 128608739, 148512399, 174586735],[1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 2230868, 2230868, 1838628, 1445339, 2230868, 2393164, 2393164, 2393164, 1838628, 2393164, 2393164, 2393164, 1838628, 2565608, 4201669, 3346150, 3028429, 2596389, 2180971]⟩,
⟨50208,111366952552,19772391164,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 123431285, 123431285, 103071485, 65560191, 65560191, 65560191, 123431285, 65560191, 65560191, 65560191, 123431285, 61336988, 68898880, 96362505, 96362505, 145436968, 170430467],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3173427, 3173427, 3832071, 6138183, 6138183, 6138183, 3173427, 6138183, 6138183, 6138183, 3173427, 6577189, 5835065, 4115747, 4115747, 2655623, 2231301]⟩,
⟨47855,112510573891,20498534947,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 127913459, 127913459, 106814332, 67940886, 67940886, 67940886, 127913459, 67940886, 67940886, 67940886, 127913459, 63564326, 68238026, 97169296, 97169296, 145357239, 171237258],[3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3047901, 3047901, 3695407, 5922040, 5922040, 5922040, 3047901, 5922040, 5922040, 5922040, 3047901, 6343132, 5895063, 4081634, 4081634, 2657374, 2221435]⟩,
⟨60285,114474480955,21561452739,0,0,0,0,[133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 134474975, 134474975, 112293536, 71426020, 71426020, 71426020, 134474975, 71426020, 71426020, 71426020, 134474975, 66824957, 55377182, 97848291, 98350369, 143805637, 171366677],[2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 2896405, 2896405, 3504850, 5623121, 5623121, 5623121, 2896405, 5623121, 5623121, 5623121, 2896405, 6023355, 7304522, 4052924, 4031694, 2691455, 2219872]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_0_0 lg mn ≤ 107233668000833871 := by decide +kernel
theorem cert : Cert pk2_29_12_0_0 ![5000000000000,1490000000000,0,0] 107233668000833871 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_0_0 107233668000833871 ≤ 109626409661159806 := by decide +kernel
end pk2_29_12_0_0_v

namespace pk2_29_12_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![522570413189,109738015170,1953469860,169202127],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1209689723],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8107705059,0,218141212],
![0,0,0,0],
![389366746376,440599226174,64872538672,1616851297],
![5724867104016,0,0,0],
![40345527164829,0,0,0],
![0,992970529817,68717554453,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1152007417293,102864456745,22326697830,518184317]
  | some i => match i.val with
    | 1 => ![448961423511,129352666720,17450799840,402054099]
    | 3 => ![414257554518,119468517883,19687340786,437450814]
    | 4 => ![414257554518,129352666720,17450799840,437450814]
    | 5 => ![1000601797436,98503841598,17655512887,600842089]
    | 7 => ![1081087536176,100380552683,18631517052,552610761]
    | 9 => ![982968506630,97592014033,18643456877,611408951]
    | 10 => ![1081214366398,100384151999,18633703840,552534660]
    | 12 => ![948797538184,96834027501,18046256051,635558236]
    | 13 => ![1112738033940,101482515991,20134576476,537133221]
    | 15 => ![2228253759533,98503841598,17655512887,592184952]
    | 16 => ![2761029401354,137843363919,43594028760,297858738]
    | 17 => ![1885968777780,99060415276,17830980125,583322641]
    | 18 => ![1761434970365,105049223314,21024899859,488224928]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129330995280,17446902955,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 119756353, 119756353, 100002728, 54538404, 54538404, 54538404, 119756353, 54538404, 54538404, 54538404, 119756353, 54538404, 39196622, 89795764, 93622802, 141853527, 169960505],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 3276346, 3276346, 3961828, 7423796, 7423796, 7423796, 3276346, 7423796, 7423796, 7423796, 3276346, 7423796, 10403645, 4433788, 4240447, 2734334, 2239129]⟩,
⟨67524,119448442806,19683082682,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 123882262, 123882262, 111529071, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 89369676, 96107370, 141750234, 169960505],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 3160797, 3160797, 3531437, 7649094, 7649094, 7649094, 3160797, 7649094, 7649094, 7649094, 3160797, 7649094, 10642971, 4455314, 4126535, 2736602, 2239129]⟩,
⟨67524,129330995280,17446902955,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 119756353, 119756353, 100002728, 52960399, 52960399, 52960399, 119756353, 52960399, 52960399, 52960399, 119756353, 52960399, 38340451, 89369676, 93622802, 141750234, 169960505],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 3276346, 3276346, 3961828, 7649094, 7649094, 7649094, 3276346, 7649094, 7649094, 7649094, 3276346, 7649094, 10642971, 4455314, 4240447, 2736602, 2239129]⟩,
⟨52162,98487152471,17651639405,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 121019771, 121019771, 101057747, 64279312, 64279312, 64279312, 121019771, 64279312, 64279312, 64279312, 121019771, 60138620, 47183812, 93770723, 93850217, 142817145, 170187920],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3240963, 3240963, 3917218, 6269713, 6269713, 6269713, 3240963, 6269713, 6269713, 6269713, 3240963, 6715382, 8611554, 4232974, 4228958, 2713168, 2235341]⟩,
⟨53724,100363560454,18627481760,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 127043329, 127043329, 106087729, 67478710, 67478710, 67478710, 127043329, 67478710, 67478710, 67478710, 127043329, 63131922, 49169457, 94758912, 94934458, 143056704, 170854306],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3072269, 3072269, 3720677, 5964001, 5964001, 5964001, 3072269, 5964001, 5964001, 5964001, 3072269, 6387535, 8256364, 4183552, 4176129, 2707906, 2226062]⟩,
⟨51492,97575472173,18639426806,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 127117016, 127117016, 106149261, 67517849, 67517849, 67517849, 127117016, 67517849, 67517849, 67517849, 127117016, 63168539, 46748785, 93554224, 94947722, 142764661, 170654509],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3070206, 3070206, 3718537, 5960448, 5960448, 5960448, 3070206, 5960448, 5960448, 5960448, 3070206, 6383775, 8693970, 4243911, 4175568, 2714320, 2228475]⟩,
⟨54930,100367159189,18629670910,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 127056825, 127056825, 106098998, 67485879, 67485879, 67485879, 127056825, 67485879, 67485879, 67485879, 127056825, 63138629, 49172587, 94760470, 94936887, 143057081, 170854564],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3071891, 3071891, 3720285, 5963350, 5963350, 5963350, 3071891, 5963350, 5963350, 5963350, 3071891, 6386846, 8255822, 4183486, 4176026, 2707897, 2226059]⟩,
⟨51440,96817608062,18042315084,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 123431302, 123431302, 103071499, 65560191, 65560191, 65560191, 123431302, 65560191, 65560191, 65560191, 123431302, 61336988, 45905761, 93134679, 94284293, 142662954, 170584928],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3173426, 3173426, 3832071, 6138183, 6138183, 6138183, 3173426, 6138183, 6138183, 6138183, 3173426, 6577189, 8853681, 4265107, 4207028, 2716554, 2229316]⟩,
⟨59598,101465345786,20130262572,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 136319690, 136319690, 113833968, 72405826, 72405826, 72405826, 136319690, 72405826, 72405826, 72405826, 136319690, 67741647, 49950299, 95147511, 96604203, 143150909, 170918755],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 2855885, 2855885, 3451277, 5545105, 5545105, 5545105, 2855885, 5545105, 5545105, 5545105, 2855885, 5940129, 8121154, 4167121, 4105527, 2705836, 2225283]⟩,
⟨49350,98487152471,17651651336,0,0,0,0,[107963142, 107963142, 107963142, 107963142, 107963142, 107963142, 107963142, 107963142, 121019771, 121019771, 101057747, 64279312, 64279312, 64279312, 121019771, 64279312, 64279312, 64279312, 121019771, 60138620, 77470935, 93850217, 93850217, 146471147, 170187920],[3655453, 3655453, 3655453, 3655453, 3655453, 3655453, 3655453, 3655453, 3240963, 3240963, 3917218, 6269713, 6269713, 6269713, 3240963, 6269713, 6269713, 6269713, 3240963, 6715382, 5170070, 4228958, 4228958, 2632907, 2235341]⟩,
⟨29424,137820321168,43586063743,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 149307275, 149307275, 149307275, 202924353, 149307275, 149307275, 149307275, 170456466, 139689321, 90614919, 115384941, 122665249, 148056909, 174275118],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 2583149, 2583149, 2583149, 1838628, 2583149, 2583149, 2583149, 2230868, 2781871, 4392405, 3398770, 3194880, 2603976, 2184735]⟩,
⟨50208,99043636258,17827082912,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 122102693, 122102693, 101962043, 64854504, 64854504, 64854504, 122102693, 64854504, 64854504, 64854504, 122102693, 60676759, 69026496, 94045143, 94045143, 145452365, 170382846],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3210635, 3210635, 3878982, 6210648, 6210648, 6210648, 3210635, 6210648, 6210648, 6210648, 3210635, 6653325, 5823479, 4219110, 4219110, 2655284, 2232094]⟩,
⟨47855,105031477060,21020496346,0,0,0,0,[129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 141814455, 141814455, 118422380, 75324357, 75324357, 75324357, 141814455, 75324357, 75324357, 75324357, 141814455, 70472175, 65954150, 97593261, 97593261, 145081700, 172239676],[3013727, 3013727, 3013727, 3013727, 3013727, 3013727, 3013727, 3013727, 2735192, 2735192, 3313704, 5318592, 5318592, 5318592, 2735192, 5318592, 5318592, 5318592, 2735192, 5699070, 6102415, 4063707, 4063707, 2663426, 2209325]⟩,
⟨60285,102847063347,22322003484,0,0,0,0,[122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 149848702, 149848702, 125131390, 76144069, 76144069, 76144069, 149848702, 76144069, 76144069, 76144069, 149848702, 74464653, 50919105, 95629654, 99039425, 143267791, 170998718],[3198656, 3198656, 3198656, 3198656, 3198656, 3198656, 3198656, 3198656, 2574130, 2574130, 3125814, 5261876, 5261876, 5261876, 2574130, 5261876, 5261876, 5261876, 2574130, 5381174, 7965608, 4146734, 4002559, 2703269, 2224317]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_12_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_4_0 lg mn ≤ 102444541946558543 := by decide +kernel
theorem cert : Cert pk2_29_12_4_0 ![5000000000000,1490000000000,0,0] 102444541946558543 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_4_0 102444541946558543 ≤ 104837283606884478 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![16861651245,64804354859,0,232511960],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1142779724],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11780669562,0,274957126],
![0,0,0,0],
![523673465434,470633895712,65220011305,1609538028],
![5655361607224,0,0,0],
![40508083861913,0,0,0],
![0,991805042252,68126727332,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1611060981235,114493752570,21566024094,474118820]
  | some i => match i.val with
    | 1 => ![448961411439,119644039606,19647624489,402054224]
    | 3 => ![414257589411,119644055368,19647624489,437450629]
    | 4 => ![414257589411,119644055368,19647624489,437450629]
    | 5 => ![1414335620173,111363108367,19767000942,565067179]
    | 7 => ![1542158919831,112751329145,20643686314,496065291]
    | 9 => ![1388166894703,109544928380,22466368851,579675188]
    | 10 => ![1541406588759,112735472639,20633614277,496347967]
    | 12 => ![1327493622029,108676698659,22009463502,613546000]
    | 13 => ![1562269939350,113175324329,20912895394,488527440]
    | 15 => ![2539575360534,111363108367,19767000942,520749918]
    | 16 => ![3017345127773,156595053326,51020926735,361401685]
    | 17 => ![2159146695216,111385722197,19776602699,520343948]
    | 18 => ![2132359775672,112529528270,20502854236,500008644]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119623936181,19643372800,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 80307075, 80307075, 80307075, 57324302, 57324302, 57324302, 80307075, 57324302, 57324302, 57324302, 80307075, 54821538, 36900977, 87799921, 94279151, 141853527, 169960505],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 4973836, 4973836, 4973836, 7053968, 7053968, 7053968, 4973836, 7053968, 7053968, 7053968, 4973836, 7383372, 11065507, 4534618, 4207288, 2734334, 2239129]⟩,
⟨67524,119623951940,19643372800,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77440015, 77440015, 77440015, 55277755, 55277755, 55277755, 77440015, 55277755, 55277755, 55277755, 77440015, 52864342, 36044806, 87373834, 94279151, 141750234, 169960505],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5172209, 5172209, 5172209, 7318236, 7318236, 7318236, 5172209, 7318236, 7318236, 7318236, 5172209, 7662808, 11332644, 4556144, 4207288, 2736602, 2239129]⟩,
⟨67524,119623951940,19643372800,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77440015, 77440015, 77440015, 55277755, 55277755, 55277755, 77440015, 55277755, 55277755, 55277755, 77440015, 52864342, 36044806, 87373834, 94279151, 141750234, 169960505],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5172209, 5172209, 5172209, 7318236, 7318236, 7318236, 5172209, 7318236, 7318236, 7318236, 5172209, 7662808, 11332644, 4556144, 4207288, 2736602, 2239129]⟩,
⟨52162,111344342374,19762786440,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 118238467, 118238467, 101872102, 64797321, 64797321, 64797321, 118238467, 64797321, 64797321, 64797321, 118238467, 60623258, 48228166, 93437087, 94411766, 143220101, 170093120],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3318855, 3318855, 3882785, 6216520, 6216520, 6216520, 3318855, 6216520, 6216520, 6216520, 3318855, 6659495, 8419357, 4249829, 4200588, 2704317, 2236920]⟩,
⟨53724,112732338944,20639326042,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 95006481, 95385673, 143600556, 171067028],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3710157, 5946530, 5946530, 5946530, 3062124, 5946530, 5946530, 5946530, 3062124, 6369047, 7892707, 4173084, 4157050, 2695960, 2223492]⟩,
⟨51492,109526456037,22461721351,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 116076535, 116076535, 115783694, 73646005, 73646005, 73646005, 116076535, 73646005, 73646005, 73646005, 116076535, 68901935, 47582564, 93115792, 97410487, 143142212, 170912805],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3379401, 3379401, 3387602, 5446358, 5446358, 5446358, 3379401, 5446358, 5446358, 5446358, 3379401, 5834787, 8536011, 4266061, 4071435, 2706027, 2225355]⟩,
⟨54930,112716484998,20629258346,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 94997243, 95374484, 143598317, 171055839],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3711962, 5949528, 5949528, 5949528, 3063865, 5949528, 5949528, 5949528, 3063865, 6372219, 7895633, 4173474, 4157524, 2696009, 2223627]⟩,
⟨51440,108658366541,22004882447,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 111064003, 111064003, 111064003, 72148243, 72148243, 72148243, 111064003, 72148243, 72148243, 72148243, 111064003, 67500654, 46085706, 92370856, 96902912, 142961622, 170789258],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3547611, 3547611, 3547611, 5565615, 5565615, 5565615, 3547611, 5565615, 5565615, 5565615, 3547611, 5962009, 8819590, 4303695, 4092897, 2709994, 2226848]⟩,
⟨59598,113156265650,20908455786,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 95253399, 95684737, 143660415, 171267325],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3661905, 5866410, 5866410, 5866410, 3015594, 5866410, 5866410, 5866410, 3015594, 6284265, 7814513, 4162643, 4144405, 2694645, 2221072]⟩,
⟨49350,111344342374,19762798370,0,0,0,0,[121964776, 121964776, 121964776, 121964776, 121964776, 121964776, 121964776, 121964776, 121994986, 121994986, 101872102, 64797321, 64797321, 64797321, 121994986, 64797321, 64797321, 64797321, 121994986, 60623258, 75988700, 94411766, 94411766, 146569282, 170093120],[3214497, 3214497, 3214497, 3214497, 3214497, 3214497, 3214497, 3214497, 3213651, 3213651, 3882785, 6216520, 6216520, 6216520, 3213651, 6216520, 6216520, 6216520, 3213651, 6659495, 5272626, 4200588, 4200588, 2630751, 2236920]⟩,
⟨29424,156568982038,51011762219,0,0,0,0,[202924353, 230802299, 202924353, 230802299, 202924353, 170456466, 170456466, 202924353, 202924353, 250671240, 202924353, 167249507, 167249507, 167249507, 202924353, 167249507, 167249507, 146945235, 250671240, 156475763, 87775652, 113118557, 129131673, 147991323, 174230249],[1838628, 1608999, 1838628, 1608999, 1838628, 2230868, 2230868, 1838628, 1838628, 1445339, 1838628, 2284286, 2284286, 2284286, 1838628, 2284286, 2284286, 2622493, 1445339, 2463744, 4535844, 3476157, 3013784, 2605069, 2185277]⟩,
⟨50208,111366952552,19772391254,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828795, 64810281, 64828795, 122054244, 64828795, 64828795, 64828795, 122054244, 60652705, 66603235, 94422432, 94422432, 145436968, 170103787],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3880692, 6213288, 6215189, 6213288, 3211992, 6213288, 6213288, 6213288, 3211992, 6656099, 6043485, 4200049, 4200049, 2655623, 2236743]⟩,
⟨47855,112510573891,20498535037,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 105664431, 67209491, 67209491, 67209491, 126536418, 67209491, 67209491, 67209491, 126536418, 62880043, 65942381, 95229223, 95229223, 145357239, 170910578],[3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3735399, 5988443, 5988443, 5988443, 3086466, 5988443, 5988443, 5988443, 3086466, 6413400, 6103484, 4163666, 4163666, 2657374, 2225382]⟩,
⟨60285,114474480955,21561452603,0,0,0,0,[133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 111143635, 70694624, 70694624, 70694624, 133097934, 70694624, 70694624, 70694624, 133097934, 66140673, 53081537, 95852448, 96410296, 143805637, 171366677],[2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 3544842, 5681358, 5681358, 5681358, 2926652, 5681358, 5681358, 5681358, 2926652, 6085481, 7631798, 4137314, 4113726, 2691455, 2219872]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_12_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_8_0 lg mn ≤ 106046888971471482 := by decide +kernel
theorem cert : Cert pk2_29_12_8_0 ![5000000000000,1490000000000,0,0] 106046888971471482 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_8_0 106046888971471482 ≤ 108439630631797417 := by decide +kernel
end pk2_29_12_8_0_v

namespace pk2_29_13_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180541094378,83550081587,0,259140027],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339513567],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12912155782,0,303213037],
![0,0,0,0],
![638344864895,462033102349,66861136478,1313118627],
![5812834229606,0,0,0],
![40350611239531,0,0,0],
![0,992920136502,68799090715,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070413290202,100718536375,18447557160,559007265]
  | some i => match i.val with
    | 1 => ![448961411439,129868251547,17334135740,402054099]
    | 3 => ![414257583274,119945804858,19579342028,437450908]
    | 4 => ![414257583274,129868251547,17334135740,437450908]
    | 5 => ![1000601797436,98404353284,17557020198,600842089]
    | 7 => ![1081087536176,100380552683,18631517389,552610761]
    | 9 => ![982968506630,97592014033,18643456561,611408951]
    | 10 => ![1081214390186,100384151999,18633703909,552534935]
    | 12 => ![948797538184,96834027501,18046256360,635558236]
    | 13 => ![1112738033940,101482515991,20134576468,537806303]
    | 15 => ![1626832578207,98404353284,17557020198,594284962]
    | 16 => ![1895051628316,137188911367,37339629011,300524150]
    | 17 => ![1333535825400,99060415276,17830980088,580446677]
    | 18 => ![1296250708404,100073216016,18445148255,559091035]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129846496836,17330257697,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89333985, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 89733342, 93532224, 141853527, 169960505],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 4363132, 4363132, 4457118, 8021899, 8021899, 8021899, 4363132, 8021899, 8021899, 8021899, 4363132, 8397497, 11065507, 4436942, 4245023, 2734334, 2239129]⟩,
⟨67524,119925652696,19575101367,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89307255, 96026418, 141750234, 169960505],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 4549611, 4549611, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4458468, 4129958, 2736602, 2239129]⟩,
⟨67524,129846496836,17330257697,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89307255, 93532224, 141750234, 169960505],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 4549611, 4549611, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4458468, 4245023, 2736602, 2239129]⟩,
⟨52162,98387680226,17553162624,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 44888167, 93708301, 93779825, 142817145, 170208107],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3641799, 3641799, 4399087, 7024555, 7024555, 7024555, 3641799, 7024555, 7024555, 7024555, 3641799, 7522728, 9062354, 4236127, 4232514, 2713168, 2235005]⟩,
⟨53724,100363560454,18627482097,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 94696491, 94973482, 143056704, 170854306],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 4130219, 6607385, 6607385, 6607385, 3411169, 6607385, 6607385, 6607385, 3411169, 7077574, 8670284, 4186204, 4174479, 2707906, 2226062]⟩,
⟨51492,97575472173,18639426490,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 93491803, 94986745, 142764661, 170654509],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3408607, 3408607, 4127618, 6602872, 6602872, 6602872, 3408607, 6602872, 6602872, 6602872, 3408607, 7072863, 9152176, 4247065, 4173918, 2714320, 2228475]⟩,
⟨54930,100367159189,18629670979,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 94698049, 94975911, 143057081, 170854564],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 4129743, 6606558, 6606558, 6606558, 3410700, 6606558, 6606558, 6606558, 3410700, 7076712, 8669691, 4186125, 4174376, 2707897, 2226059]⟩,
⟨51440,96817608062,18042315393,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 93072258, 94323317, 142662954, 170584928],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3536789, 3536789, 4271708, 6828624, 6828624, 6828624, 3536789, 6828624, 6828624, 6828624, 3536789, 7308546, 9331954, 4268260, 4205057, 2716554, 2229316]⟩,
⟨59598,101465345786,20130262564,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 95085090, 96643226, 143150909, 170918755],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3150119, 3150119, 3802685, 6098048, 6098048, 6098048, 3150119, 6098048, 6098048, 6098048, 3150119, 6529496, 8522353, 4169760, 4103877, 2705836, 2225283]⟩,
⟨49350,98387680226,17553174555,0,0,0,0,[107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 60337763, 93779825, 93779825, 144681068, 170208107],[3668414, 3668414, 3668414, 3668414, 3668414, 3668414, 3668414, 3668414, 3641799, 3641799, 4399087, 7024555, 7024555, 7024555, 3641799, 7024555, 7024555, 7024555, 3641799, 7522728, 6692417, 4232514, 4232514, 2672226, 2235005]⟩,
⟨29424,137165974315,37332674126,0,0,0,0,[201562473, 201562473, 201562473, 201562473, 201562473, 201562473, 201562473, 201562473, 202924353, 220765280, 192435257, 122401417, 122401417, 122401417, 202924353, 122401417, 122401417, 122401417, 202924353, 114516661, 66954936, 104690199, 115756276, 145479399, 172511755],[1855081, 1855081, 1855081, 1855081, 1855081, 1855081, 1855081, 1855081, 1838628, 1691673, 1965345, 3202269, 3202269, 3202269, 1838628, 3202269, 3202269, 3202269, 1838628, 3427534, 6011554, 3769281, 3388370, 2654691, 2206038]⟩,
⟨50208,99043636258,17827082875,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 53101906, 94084167, 94084167, 143808095, 170512448],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 4327758, 6910001, 6910001, 6910001, 3582996, 6910001, 6910001, 6910001, 3582996, 7402768, 7628890, 4217139, 4217139, 2691401, 2230192]⟩,
⟨47855,100056273423,18441161391,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 95059753, 60464211, 60464211, 60464211, 113836988, 60464211, 60464211, 60464211, 113836988, 56569275, 52182053, 94766445, 94766445, 143697119, 171194726],[3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 4170831, 6677836, 6677836, 6677836, 3451171, 6677836, 6677836, 6677836, 3451171, 7151124, 7766567, 4183233, 4183233, 2693839, 2221949]⟩,
⟨54277,100701489559,18443520867,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 95072168, 60472108, 60472108, 60472108, 113851856, 60472108, 60472108, 60472108, 113851856, 56576663, 46610470, 94565435, 94769121, 143024933, 170832570],[3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 4170306, 6676925, 6676925, 6676925, 3450654, 6676925, 6676925, 6676925, 3450654, 7150174, 8720174, 4192825, 4183120, 2708603, 2226324]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_13_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_12_0 lg mn ≤ 98606872469419362 := by decide +kernel
theorem cert : Cert pk2_29_13_12_0 ![5000000000000,1490000000000,0,0] 98606872469419362 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_12_0 98606872469419362 ≤ 100932370791150553 := by decide +kernel
end pk2_29_13_12_0_v

namespace pk2_29_13_13_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180541094378,83550081587,0,259140027],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339513567],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12912155782,0,303213037],
![0,0,0,0],
![638344864895,462033102349,66861136478,1313118627],
![5812834229606,0,0,0],
![40350611239531,0,0,0],
![0,992920136502,68799090715,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![992758294645,99626003682,17334135740,605542527]
  | some i => match i.val with
    | 1 => ![448961411439,129868251547,17334135740,402054099]
    | 3 => ![414257583274,119945804858,19579342028,437450908]
    | 4 => ![414257583274,129868251547,17334135740,437450908]
    | 5 => ![1000601797436,98404353284,17557020198,600842089]
    | 7 => ![1081087536176,100380552683,18631517389,552610761]
    | 9 => ![982968506630,97592014033,18643456561,611408951]
    | 10 => ![1081214390186,100384151999,18633703909,552534935]
    | 12 => ![948797538184,96834027501,18046256360,635558236]
    | 13 => ![1112738033940,106013304524,19176983566,537806303]
    | 15 => ![1391284631828,98404353284,17557020198,594284962]
    | 16 => ![1676096510279,125997454593,33400655261,346102218]
    | 17 => ![1118230312993,99060415276,17830980088,580446677]
    | 18 => ![1075777840328,100073216016,18445148255,559091035]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129846496836,17330257697,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89333985, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 89733342, 93532224, 141853527, 169960505],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 4363132, 4363132, 4457118, 8021899, 8021899, 8021899, 4363132, 8021899, 8021899, 8021899, 4363132, 8397497, 11065507, 4436942, 4245023, 2734334, 2239129]⟩,
⟨67524,119925652696,19575101367,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89307255, 96026418, 141750234, 169960505],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 4549611, 4549611, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4458468, 4129958, 2736602, 2239129]⟩,
⟨67524,129846496836,17330257697,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89307255, 93532224, 141750234, 169960505],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 4549611, 4549611, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4458468, 4245023, 2736602, 2239129]⟩,
⟨52162,98387680226,17553162624,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 44888167, 93708301, 93779825, 142817145, 170208107],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3641799, 3641799, 4399087, 7024555, 7024555, 7024555, 3641799, 7024555, 7024555, 7024555, 3641799, 7522728, 9062354, 4236127, 4232514, 2713168, 2235005]⟩,
⟨53724,100363560454,18627482097,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 94696491, 94973482, 143056704, 170854306],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 4130219, 6607385, 6607385, 6607385, 3411169, 6607385, 6607385, 6607385, 3411169, 7077574, 8670284, 4186204, 4174479, 2707906, 2226062]⟩,
⟨51492,97575472173,18639426490,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 93491803, 94986745, 142764661, 170654509],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3408607, 3408607, 4127618, 6602872, 6602872, 6602872, 3408607, 6602872, 6602872, 6602872, 3408607, 7072863, 9152176, 4247065, 4173918, 2714320, 2228475]⟩,
⟨54930,100367159189,18629670979,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 94698049, 94975911, 143057081, 170854564],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 4129743, 6606558, 6606558, 6606558, 3410700, 6606558, 6606558, 6606558, 3410700, 7076712, 8669691, 4186125, 4174376, 2707897, 2226059]⟩,
⟨51440,96817608062,18042315393,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 93072258, 94323317, 142662954, 170584928],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3536789, 3536789, 4271708, 6828624, 6828624, 6828624, 3536789, 6828624, 6828624, 6828624, 3536789, 7308546, 9331954, 4268260, 4205057, 2716554, 2229316]⟩,
⟨59598,105995402563,19172824320,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 98831373, 62863209, 62863209, 62863209, 118353620, 62863209, 62863209, 62863209, 118353620, 58813736, 47654654, 95085090, 95579439, 143150909, 170918755],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 4011356, 6415128, 6415128, 6415128, 3315630, 6415128, 6415128, 6415128, 3315630, 6868164, 8522353, 4169760, 4148857, 2705836, 2225283]⟩,
⟨49350,98387680226,17553174555,0,0,0,0,[107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 54526615, 93779825, 93779825, 143979979, 170208107],[3668414, 3668414, 3668414, 3668414, 3668414, 3668414, 3668414, 3668414, 3641799, 3641799, 4399087, 7024555, 7024555, 7024555, 3641799, 7024555, 7024555, 7024555, 3641799, 7522728, 7425479, 4232514, 4232514, 2687626, 2235005]⟩,
⟨29424,125976325045,33394336550,0,0,0,0,[178273837, 178273837, 178273837, 178273837, 178273837, 178273837, 178273837, 178273837, 197476644, 197476644, 172135173, 109489232, 109489232, 109489232, 197476644, 109489232, 109489232, 109489232, 197476644, 102436242, 61553140, 102001905, 111380480, 144827697, 172065904],[2136427, 2136427, 2136427, 2136427, 2136427, 2136427, 2136427, 2136427, 1904441, 1904441, 2210588, 3602379, 3602379, 3602379, 1904441, 3602379, 3602379, 3602379, 1904441, 3858931, 6552263, 3877296, 3536604, 2669005, 2211425]⟩,
⟨50208,99043636258,17827082875,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 47790154, 94084167, 94084167, 143167256, 170512448],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 4327758, 6910001, 6910001, 6910001, 3582996, 6910001, 6910001, 6910001, 3582996, 7402768, 8496683, 4217139, 4217139, 2705477, 2230192]⟩,
⟨47855,100056273423,18441161391,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 95059753, 60464211, 60464211, 60464211, 113836988, 60464211, 60464211, 60464211, 113836988, 56569275, 46742818, 94631300, 94766445, 143040900, 170843494],[3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 4170831, 6677836, 6677836, 6677836, 3451171, 6677836, 6677836, 6677836, 3451171, 7151124, 8695101, 4189497, 4183233, 2708253, 2226192]⟩,
⟨47901,99609133318,17330312748,0,0,0,0,[105592277, 105592277, 105592277, 105592277, 105592277, 105592277, 105592277, 105592277, 106980205, 106980205, 89333985, 56822247, 56822247, 56822247, 106980205, 56822247, 56822247, 56822247, 106980205, 53161916, 44694662, 93532224, 93532224, 142793799, 169960505],[3737908, 3737908, 3737908, 3737908, 3737908, 3737908, 3737908, 3737908, 3689638, 3689638, 4457118, 7118572, 7118572, 7118572, 3689638, 7118572, 7118572, 7118572, 3689638, 7620322, 9102308, 4245023, 4245023, 2713680, 2239129]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_13_13_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_13_0 lg mn ≤ 97486855995322797 := by decide +kernel
theorem cert : Cert pk2_29_13_13_0 ![5000000000000,1490000000000,0,0] 97486855995322797 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_13_0 97486855995322797 ≤ 99766331579320701 := by decide +kernel
end pk2_29_13_13_0_v

namespace pk2_29_13_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![522570413189,108602387888,2336662158,155877927],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1223013923],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8157791723,0,193083758],
![0,0,0,0],
![389366746376,441684766792,64571502941,1640634219],
![5724867104016,0,0,0],
![40345527164829,0,0,0],
![0,992970529817,68758850318,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![983821388820,99626003682,17327347557,610897904]
  | some i => match i.val with
    | 1 => ![448961423511,129898251364,17327347557,402054249]
    | 3 => ![414257554518,119973576277,19573058028,437450814]
    | 4 => ![414257554518,129898251364,17327347557,437450814]
    | 5 => ![1000601797436,98393133912,17552296523,600842089]
    | 7 => ![1081087536176,100380552683,18631517411,552610768]
    | 9 => ![982968506630,97592014033,17952071440,611408951]
    | 10 => ![1081214366398,100384151999,18633703931,552534808]
    | 12 => ![948797538184,96834027501,18046256382,635558236]
    | 13 => ![1112738033940,106013304524,19176983588,537806176]
    | 15 => ![1391426094768,98393133912,17552296523,594523381]
    | 16 => ![1847812142676,130913266066,30543414543,326082297]
    | 17 => ![1118230312993,99060415276,17830980024,580447375]
    | 18 => ![1052948763942,99471633983,18080345036,571775833]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129876491808,17323470610,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 121359377, 121359377, 101341335, 54538404, 54538404, 53773252, 121359377, 54538404, 54538404, 54538404, 121359377, 54538404, 39196622, 89795764, 93576927, 141853527, 169960505],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 3231452, 3231452, 3905227, 7423796, 7423796, 7533040, 3231452, 7423796, 7423796, 7423796, 3231452, 7423796, 10403645, 4433788, 4242764, 2734334, 2239129]⟩,
⟨67524,119953419629,19568818382,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 123882262, 123882262, 112914938, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 89369676, 96071681, 141750234, 169960505],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 3160797, 3160797, 3483239, 7649094, 7649094, 7649094, 3160797, 7649094, 7649094, 7649094, 3160797, 7649094, 10642971, 4455314, 4128044, 2736602, 2239129]⟩,
⟨67524,129876491808,17323470610,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 121359377, 121359377, 101341335, 52960399, 52960399, 52960399, 121359377, 52960399, 52960399, 52960399, 121359377, 52960399, 38340451, 89369676, 93576927, 141750234, 169960505],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 3231452, 3231452, 3905227, 7649094, 7649094, 7649094, 3231452, 7649094, 7649094, 7649094, 3231452, 7649094, 10642971, 4455314, 4242764, 2736602, 2239129]⟩,
⟨52162,98376462665,17548439712,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 122747685, 122747685, 102500644, 65197089, 65197089, 65197089, 122747685, 65197089, 65197089, 65197089, 122747685, 60997277, 47183812, 93770723, 93826822, 142817145, 170210400],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3192572, 3192572, 3856208, 6175468, 6175468, 6175468, 3192572, 6175468, 6175468, 6175468, 3192572, 6616364, 8611554, 4232974, 4230140, 2713168, 2234967]⟩,
⟨53724,100363560454,18627482119,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 129408259, 129408259, 108062567, 68734837, 68734837, 68734837, 129408259, 68734837, 68734837, 68734837, 129408259, 64307133, 49169457, 94758912, 95025726, 143056704, 170854306],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3007696, 3007696, 3651996, 5849958, 5849958, 5849958, 3007696, 5849958, 5849958, 5849958, 3007696, 6266856, 8256364, 4183552, 4172270, 2707906, 2226062]⟩,
⟨51492,97575472173,17948153032,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 125214957, 125214957, 104560943, 66507575, 66507575, 66507575, 125214957, 66507575, 66507575, 66507575, 125214957, 62223344, 46748785, 93554224, 94270931, 142764661, 170654509],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3123474, 3123474, 3773776, 6052170, 6052170, 6052170, 3123474, 6052170, 6052170, 6052170, 3123474, 6480834, 8693970, 4243911, 4207703, 2714320, 2228475]⟩,
⟨54930,100367159189,18629671001,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 129421755, 129421755, 108073837, 68742005, 68742005, 68742005, 129421755, 68742005, 68742005, 68742005, 129421755, 64313839, 49172587, 94760470, 95028155, 143057081, 170854564],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3007400, 3007400, 3651604, 5849307, 5849307, 5849307, 3007400, 5849307, 5849307, 5849307, 3007400, 6266167, 8255822, 4183486, 4172167, 2707897, 2226059]⟩,
⟨51440,96817608062,18042315415,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 125796232, 125796232, 105046338, 66816317, 66816317, 66816317, 125796232, 66816317, 66816317, 66816317, 125796232, 62512199, 45905761, 93134679, 94375561, 142662954, 170584928],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3107195, 3107195, 3756895, 6024139, 6024139, 6024139, 3107195, 6024139, 6024139, 6024139, 3107195, 6451173, 8853681, 4265107, 4202417, 2716554, 2229316]⟩,
⟨59598,105995402563,19172824342,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 132774687, 132774687, 110873708, 70522907, 70522907, 70522907, 132774687, 70522907, 70522907, 70522907, 132774687, 65980020, 49950299, 95147511, 95631683, 143150909, 170918755],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 2933752, 2933752, 3554229, 5695031, 5695031, 5695031, 2933752, 5695031, 5695031, 5695031, 2933752, 6100066, 8121154, 4167121, 4146648, 2705836, 2225283]⟩,
⟨49350,98376462665,17548451642,0,0,0,0,[107548119, 107548119, 107548119, 107548119, 107548119, 107548119, 107548119, 107548119, 122747685, 122747685, 102500644, 65197089, 65197089, 65197089, 122747685, 65197089, 65197089, 65197089, 122747685, 60997277, 56825750, 93826822, 93826822, 143980400, 170210400],[3669887, 3669887, 3669887, 3669887, 3669887, 3669887, 3669887, 3669887, 3192572, 3192572, 3856208, 6175468, 6175468, 6175468, 3192572, 6175468, 6175468, 6175468, 3192572, 6616364, 7118121, 4230140, 4230140, 2687616, 2234967]⟩,
⟨29424,130891342578,30537557297,0,0,0,0,[188503286, 188503286, 188503286, 188503286, 188503286, 188503286, 188503286, 188503286, 202924353, 202924353, 169452295, 107782729, 107782729, 107782729, 202924353, 107782729, 107782729, 107782729, 202924353, 100839670, 68085143, 104172621, 108258622, 145338795, 172415563],[2012847, 2012847, 2012847, 2012847, 2012847, 2012847, 2012847, 2012847, 1838628, 1838628, 2247594, 3661728, 3661728, 3661728, 1838628, 3661728, 3661728, 3661728, 1838628, 3926439, 5908943, 3787281, 3645177, 2657779, 2207200]⟩,
⟨50208,99043636258,17827082811,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 124467623, 124467623, 103936881, 66110630, 66110630, 66110630, 124467623, 66110630, 66110630, 66110630, 124467623, 61851970, 50085799, 94136411, 94136411, 143167256, 170519989],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3144404, 3144404, 3795480, 6088208, 6088208, 6088208, 3144404, 6088208, 6088208, 6088208, 3144404, 6518970, 8097691, 4214499, 4214499, 2705477, 2230101]⟩,
⟨47855,99454788551,18076417091,0,0,0,0,[111585549, 111585549, 111585549, 111585549, 111585549, 111585549, 111585549, 111585549, 126006616, 126006616, 105222019, 66928062, 66928062, 66928062, 126006616, 66928062, 66928062, 66928062, 126006616, 62616745, 48475252, 94413430, 94413430, 142972951, 170797008],[3529473, 3529473, 3529473, 3529473, 3529473, 3529473, 3529473, 3529473, 3101303, 3101303, 3750785, 6013994, 6013994, 6013994, 3101303, 6013994, 6013994, 6013994, 3101303, 6440437, 8376571, 4200504, 4200504, 2709745, 2226754]⟩,
⟨47901,99609133318,17323525662,0,0,0,0,[104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 121359377, 121359377, 101341335, 64139578, 64459693, 64459693, 121359377, 64459693, 64459693, 64139578, 121359377, 60307381, 46769827, 93564696, 93576927, 142767199, 169960505],[3770967, 3770967, 3770967, 3770967, 3770967, 3770967, 3770967, 3770967, 3231452, 3231452, 3905227, 6284061, 6251190, 6251190, 3231452, 6251190, 6251190, 6284061, 3231452, 6695921, 8689984, 4243382, 4242764, 2714265, 2239129]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_13_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_5_0 lg mn ≤ 98607462998120529 := by decide +kernel
theorem cert : Cert pk2_29_13_5_0 ![5000000000000,1490000000000,0,0] 98607462998120529 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_5_0 98607462998120529 ≤ 100886938582118433 := by decide +kernel
end pk2_29_13_5_0_v

namespace pk2_29_13_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![16861651245,64804354859,0,232511960],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1142779724],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11780669562,0,274957126],
![0,0,0,0],
![523673465434,470633895712,65220011305,1609538028],
![5655361607224,0,0,0],
![40508083861913,0,0,0],
![0,991805042252,68126727332,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1506013008750,111989284993,20159827982,513887839]
  | some i => match i.val with
    | 1 => ![448961411439,119644039606,19647624489,402054224]
    | 3 => ![414257589411,119644055368,19647624489,437450629]
    | 4 => ![414257589411,119644055368,19647624489,437450629]
    | 5 => ![1414335620173,111363108367,19767000942,565067179]
    | 7 => ![1542158919831,112751329145,20643686314,496065291]
    | 9 => ![1388166894703,109544928380,22466368851,579675188]
    | 10 => ![1541406588759,112735472639,20633614277,496347967]
    | 12 => ![1327493622029,108676698659,22009463502,613546000]
    | 13 => ![1562269939350,113175324329,20912895394,488527440]
    | 15 => ![2076579518112,111363108367,19767000942,520749918]
    | 16 => ![2470698578866,142811340867,44750862997,361401685]
    | 17 => ![1735939617733,111385722197,19776602699,520343948]
    | 18 => ![1698995809961,112529528270,20502854236,500008644]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119623936181,19643372800,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 80307075, 80307075, 80307075, 57324302, 57324302, 57324302, 80307075, 57324302, 57324302, 57324302, 80307075, 54821538, 36900977, 87799921, 94279151, 141853527, 169960505],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 4973836, 4973836, 4973836, 7053968, 7053968, 7053968, 4973836, 7053968, 7053968, 7053968, 4973836, 7383372, 11065507, 4534618, 4207288, 2734334, 2239129]⟩,
⟨67524,119623951940,19643372800,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77440015, 77440015, 77440015, 55277755, 55277755, 55277755, 77440015, 55277755, 55277755, 55277755, 77440015, 52864342, 36044806, 87373834, 94279151, 141750234, 169960505],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5172209, 5172209, 5172209, 7318236, 7318236, 7318236, 5172209, 7318236, 7318236, 7318236, 5172209, 7662808, 11332644, 4556144, 4207288, 2736602, 2239129]⟩,
⟨67524,119623951940,19643372800,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77440015, 77440015, 77440015, 55277755, 55277755, 55277755, 77440015, 55277755, 55277755, 55277755, 77440015, 52864342, 36044806, 87373834, 94279151, 141750234, 169960505],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5172209, 5172209, 5172209, 7318236, 7318236, 7318236, 5172209, 7318236, 7318236, 7318236, 5172209, 7662808, 11332644, 4556144, 4207288, 2736602, 2239129]⟩,
⟨52162,111344342374,19762786440,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 118238467, 118238467, 101872102, 64797321, 64797321, 64797321, 118238467, 64797321, 64797321, 64797321, 118238467, 60623258, 48228166, 93437087, 94411766, 143220101, 170093120],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3318855, 3318855, 3882785, 6216520, 6216520, 6216520, 3318855, 6216520, 6216520, 6216520, 3318855, 6659495, 8419357, 4249829, 4200588, 2704317, 2236920]⟩,
⟨53724,112732338944,20639326042,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 95006481, 95385673, 143600556, 171067028],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3710157, 5946530, 5946530, 5946530, 3062124, 5946530, 5946530, 5946530, 3062124, 6369047, 7892707, 4173084, 4157050, 2695960, 2223492]⟩,
⟨51492,109526456037,22461721351,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 116076535, 116076535, 115783694, 73646005, 73646005, 73646005, 116076535, 73646005, 73646005, 73646005, 116076535, 68901935, 47582564, 93115792, 97410487, 143142212, 170912805],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3379401, 3379401, 3387602, 5446358, 5446358, 5446358, 3379401, 5446358, 5446358, 5446358, 3379401, 5834787, 8536011, 4266061, 4071435, 2706027, 2225355]⟩,
⟨54930,112716484998,20629258346,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 94997243, 95374484, 143598317, 171055839],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3711962, 5949528, 5949528, 5949528, 3063865, 5949528, 5949528, 5949528, 3063865, 6372219, 7895633, 4173474, 4157524, 2696009, 2223627]⟩,
⟨51440,108658366541,22004882447,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 111064003, 111064003, 111064003, 72148243, 72148243, 72148243, 111064003, 72148243, 72148243, 72148243, 111064003, 67500654, 46085706, 92370856, 96902912, 142961622, 170789258],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3547611, 3547611, 3547611, 5565615, 5565615, 5565615, 3547611, 5565615, 5565615, 5565615, 3547611, 5962009, 8819590, 4303695, 4092897, 2709994, 2226848]⟩,
⟨59598,113156265650,20908455786,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 95253399, 95684737, 143660415, 171267325],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3661905, 5866410, 5866410, 5866410, 3015594, 5866410, 5866410, 5866410, 3015594, 6284265, 7814513, 4162643, 4144405, 2694645, 2221072]⟩,
⟨49350,111344342374,19762798370,0,0,0,0,[121964776, 121964776, 121964776, 121964776, 121964776, 121964776, 121964776, 121964776, 121994986, 121994986, 101872102, 64797321, 64797321, 64797321, 121994986, 64797321, 64797321, 64797321, 121994986, 60623258, 64566237, 94411766, 94411766, 145191214, 170093120],[3214497, 3214497, 3214497, 3214497, 3214497, 3214497, 3214497, 3214497, 3213651, 3213651, 3882785, 6216520, 6216520, 6216520, 3213651, 6216520, 6216520, 6216520, 3213651, 6659495, 6240249, 4200588, 4200588, 2661021, 2236920]⟩,
⟨29424,142787495752,44742711143,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 170456466, 202924353, 146695873, 146695873, 146695873, 202924353, 146695873, 146695873, 146695873, 205509985, 137246137, 74289458, 106406926, 122166275, 146364276, 173117130],[1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 1838628, 1838628, 2230868, 1838628, 2627971, 2627971, 2627971, 1838628, 2627971, 2627971, 2627971, 1817330, 2835536, 5395123, 3709576, 3208854, 2635254, 2198725]⟩,
⟨50208,111366952552,19772391254,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64810281, 64828795, 64828795, 122054244, 64828795, 64828795, 64828795, 122054244, 60652705, 56162389, 94422432, 94422432, 144177328, 170103787],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3880692, 6215189, 6213288, 6213288, 3211992, 6213288, 6213288, 6213288, 3211992, 6656099, 7203482, 4200049, 4200049, 2683291, 2236743]⟩,
⟨47855,112510573891,20498535037,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 105664431, 67209491, 67209491, 67209491, 126536418, 67209491, 67209491, 67209491, 126536418, 62880043, 55250955, 95229223, 95229223, 144067368, 170910578],[3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3735399, 5988443, 5988443, 5988443, 3086466, 5988443, 5988443, 5988443, 3086466, 6413400, 7322063, 4163666, 4163666, 2685706, 2225382]⟩,
⟨54277,111970417867,20155515145,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 103896594, 66085030, 66085030, 66085030, 124419378, 66085030, 66085030, 66085030, 124419378, 61828017, 50489919, 94562686, 94848156, 143492971, 170529511],[3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3797183, 6090533, 6090533, 6090533, 3145755, 6090533, 6090533, 6090533, 3145755, 6521429, 8033247, 4192964, 4179778, 2698323, 2229986]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_13_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_8_0 lg mn ≤ 103968490641985168 := by decide +kernel
theorem cert : Cert pk2_29_13_8_0 ![5000000000000,1490000000000,0,0] 103968490641985168 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_8_0 103968490641985168 ≤ 106293988963716359 := by decide +kernel
end pk2_29_13_8_0_v

namespace pk2_29_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531645933463,109637665805,1542501725,165449511],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1017685064],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8983418566,195791768,229829460],
![0,0,0,0],
![0,359582999344,63173752288,1829482463],
![4432730051627,0,0,0],
![39980647603178,0,0,0],
![0,1069167855067,65761167439,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067502220935,124119572770,23089450872,440662951]
  | some i => match i.val with
    | 1 => ![448961395130,125161198312,18399234981,402054150]
    | 3 => ![414257560091,125161198312,18399234981,437450629]
    | 4 => ![414257560091,125161198312,18399234981,437450629]
    | 5 => ![1829779928142,119870272456,20434616488,520763666]
    | 7 => ![2008805453508,123005051710,22433935835,455058609]
    | 9 => ![1833446930199,121391499788,25641474734,500772782]
    | 10 => ![2006927017339,122969393550,22412957302,455519426]
    | 12 => ![1704201682122,120130571710,25729560452,541187889]
    | 13 => ![2010902486176,123044875271,22457356091,454544322]
    | 15 => ![3065985354866,119752084009,20332657321,525073695]
    | 16 => ![3681310177038,147231406221,46880482982,361401685]
    | 17 => ![2594243085731,121430170871,21507644458,475401244]
    | 18 => ![2571369339069,122757704276,22288450380,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125140203825,18395184916,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 91141026, 92550215, 137460021, 165603660],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 3214233, 3214233, 3844708, 6157704, 6157704, 6157704, 3214233, 6157704, 6157704, 6157704, 3214233, 6528455, 9320810, 4365826, 4294634, 2830838, 2311701]⟩,
⟨67524,125140203825,18395184916,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 90631074, 92550215, 137356728, 165603660],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 3281221, 3281221, 3844708, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6528455, 9512787, 4391589, 4294634, 2833107, 2311701]⟩,
⟨67524,125140203825,18395184916,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 90631074, 92550215, 137356728, 165603660],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 3281221, 3281221, 3844708, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6528455, 9512787, 4391589, 4294634, 2833107, 2311701]⟩,
⟨52162,119850132492,20430294161,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 135635049, 135635049, 113262257, 72042183, 72042183, 72042183, 135635049, 72042183, 72042183, 72042183, 136843408, 68001901, 58258197, 94811315, 94811315, 139221249, 166879243],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 2870924, 2870924, 3471160, 5574060, 5574060, 5574060, 2870924, 5574060, 5574060, 5574060, 2844382, 5916501, 6933795, 4181336, 4181336, 2792152, 2290454]⟩,
⟨53724,122984405457,22429286425,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 147974153, 147974153, 123566045, 78596068, 78596068, 78596068, 147974153, 78596068, 78596068, 78596068, 149182512, 74133603, 62674894, 97032354, 97032354, 139754103, 167243787],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2605355, 2605355, 3169653, 5092221, 5092221, 5092221, 2605355, 5092221, 5092221, 5092221, 2585227, 5407533, 6434466, 4087424, 4087424, 2780448, 2284381]⟩,
⟨51492,121371114135,25636314431,0,0,0,0,[126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 163011031, 163011031, 140096572, 89110567, 89110567, 89110567, 163011031, 89110567, 89110567, 89110567, 163011031, 83970788, 58348665, 98513357, 98513357, 139232163, 166886710],[3091182, 3091182, 3091182, 3091182, 3091182, 3091182, 3091182, 3091182, 2354886, 2354886, 2772925, 4468405, 4468405, 4468405, 2354886, 4468405, 4468405, 4468405, 2354886, 4754945, 6922153, 4024803, 4024803, 2791912, 2290329]⟩,
⟨54930,122948753056,22408313994,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 147844681, 147844681, 123457929, 78527299, 78527299, 78527299, 147844681, 78527299, 78527299, 78527299, 149053040, 74069264, 62628550, 97009049, 97009049, 139748512, 167239962],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2607511, 2607511, 3172681, 5096979, 5096979, 5096979, 2607511, 5096979, 5096979, 5096979, 2587384, 5412656, 6439225, 4088409, 4088409, 2780571, 2284445]⟩,
⟨51440,120110389706,25724378573,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 140550535, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84240938, 55160083, 95578054, 95578054, 138847475, 166623532],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 2503267, 2503267, 2762954, 4738874, 4738874, 4738874, 2503267, 4738874, 4738874, 4738874, 2503267, 4738874, 7335037, 4148916, 4148916, 2800362, 2294713]⟩,
⟨59598,123024222586,22452667042,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 148118695, 148118695, 123686745, 78672841, 78672841, 78672841, 148118695, 78672841, 78672841, 78672841, 149327054, 74205431, 62726632, 97058371, 97058371, 139760345, 167248057],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2602947, 2602947, 3166273, 5086909, 5086909, 5086909, 2602947, 5086909, 5086909, 5086909, 2582819, 5401814, 6429153, 4086324, 4086324, 2780311, 2284310]⟩,
⟨49350,119731963134,20328363391,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 135005791, 135005791, 112736794, 71707954, 71707954, 71707954, 135005791, 71707954, 71707954, 71707954, 136214150, 67689203, 88756340, 94698049, 94698049, 142900710, 167751494],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 2884746, 2884746, 3489434, 5600673, 5600673, 5600673, 2884746, 5600673, 5600673, 5600673, 2858204, 5944891, 4486300, 4186125, 4186125, 2711332, 2275925]⟩,
⟨29424,147206847232,46871987178,0,0,0,0,[170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 250671240, 146945235, 158733270, 158733270, 158733270, 250671240, 158733270, 158733270, 158733270, 170456466, 149108594, 103936881, 124189961, 124189961, 144732172, 170649455],[2230868, 1838628, 1838628, 2230868, 1838628, 1838628, 2230868, 1838628, 1838628, 1445339, 2622493, 2426141, 2426141, 2426141, 1445339, 2426141, 2426141, 2426141, 2230868, 2586458, 3795480, 3152180, 3152180, 2671104, 2228536]⟩,
⟨50208,121409778972,21503153437,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 142257405, 142257405, 118792266, 75559631, 75559631, 75559631, 142257405, 75559631, 75559631, 75559631, 143465764, 71292765, 77118094, 96003339, 96003339, 141496609, 168435895],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2725462, 2725462, 3303346, 5302313, 5302313, 5302313, 2725462, 5302313, 5302313, 5302313, 2698921, 5633732, 5194483, 4130934, 4130934, 2742173, 2264524]⟩,
⟨47855,122737097971,22283842794,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 147076268, 147076268, 122816265, 78119158, 78119158, 78119158, 147076268, 78119158, 78119158, 78119158, 148284626, 73687415, 76553780, 96870734, 96870734, 141428527, 168389318],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2620311, 2620311, 3190651, 5125219, 5125219, 5125219, 2620311, 5125219, 5125219, 5125219, 2600183, 5443060, 5233528, 4094258, 4094258, 2743669, 2265300]⟩,
⟨60285,124098746513,23084633336,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 152019763, 152019763, 126944338, 80744883, 80744883, 80744883, 152019763, 80744883, 80744883, 80744883, 153228122, 76143998, 64122992, 97760564, 97760564, 139928809, 167363309],[2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2537967, 2537967, 3075042, 4946851, 4946851, 4946851, 2537967, 4946851, 4946851, 4946851, 2517840, 5261881, 6285765, 4056633, 4056633, 2776610, 2282390]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_16_0_0 lg mn ≤ 112174443299174676 := by decide +kernel
theorem cert : Cert pk2_29_16_0_0 ![5000000000000,1490000000000,0,0] 112174443299174676 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_16_0_0 112174443299174676 ≤ 114567184959500611 := by decide +kernel
end pk2_29_16_0_0_v

namespace pk2_29_16_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531645933463,109637665805,1542501725,165449511],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1008008606],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8983418566,195791768,229829461],
![0,0,0,0],
![0,310874243564,57783743453,2101732782],
![3201228218620,0,0,0],
![39512731459532,0,0,0],
![0,1142623978172,66635228490,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067502220935,124119572770,23089450840,440662951]
  | some i => match i.val with
    | 1 => ![448961395130,125161287222,18399235337,402054150]
    | 3 => ![414257560091,125161287222,18399235337,437450629]
    | 4 => ![414257560091,125161287222,18399235337,437450629]
    | 5 => ![1829779928142,119870272456,20434616681,529600088]
    | 7 => ![2008805453508,123005051710,22433935823,455058609]
    | 9 => ![1817887585592,122181445434,25462637822,505638092]
    | 10 => ![2006927017339,122969393550,22412957270,455519426]
    | 12 => ![1704201682122,120130660620,25729560744,541187889]
    | 13 => ![2010902486176,123044875271,22457356091,454544322]
    | 15 => ![3065985354866,119752068372,20332657289,534750025]
    | 16 => ![4136764956778,157428878022,50456745357,424844984]
    | 17 => ![2594243085731,121430170871,21507644593,475401567]
    | 18 => ![2571369339069,122757704276,22288450731,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125140292721,18395185272,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 86562480, 86562485, 132401847, 160586905],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 3214233, 3214233, 3844708, 6157704, 6157704, 6157704, 3214233, 6157704, 6157704, 6157704, 3214233, 6528455, 9320810, 4600767, 4600767, 2941942, 2395265]⟩,
⟨67524,125140292721,18395185272,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 86562480, 86562485, 132298554, 160586905],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 3281221, 3281221, 3844708, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6528455, 9512787, 4600767, 4600767, 2944211, 2395265]⟩,
⟨67524,125140292721,18395185272,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 86562480, 86562485, 132298554, 160586905],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 3281221, 3281221, 3844708, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6528455, 9512787, 4600767, 4600767, 2944211, 2395265]⟩,
⟨52162,119850132492,20430294354,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 135635049, 135635049, 113262257, 72042183, 72042183, 72042183, 135635049, 72042183, 72042183, 72042183, 136843408, 68001901, 58258197, 88823580, 88823585, 134163075, 161862488],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 2870924, 2870924, 3471160, 5574060, 5574060, 5574060, 2870924, 5574060, 5574060, 5574060, 2844382, 5916501, 6933795, 4482903, 4482903, 2903256, 2374017]⟩,
⟨53724,122984405457,22429286413,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 147974153, 147974153, 123566045, 78596068, 78596068, 78596068, 147974153, 78596068, 78596068, 78596068, 149182512, 74133603, 62674894, 91044619, 91044623, 134695929, 162227032],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2605355, 2605355, 3169653, 5092221, 5092221, 5092221, 2605355, 5092221, 5092221, 5092221, 2585227, 5407533, 6434466, 4370696, 4370696, 2891552, 2367945]⟩,
⟨51492,122160932199,25457506402,0,0,0,0,[125295593, 125295593, 125295593, 125295593, 125295593, 125295593, 125295593, 125295593, 161938617, 146945235, 139174908, 88524328, 88524328, 88524328, 161938617, 88524328, 88524328, 88524328, 161938617, 83422313, 57964802, 94409196, 94409201, 134127678, 161838272],[3121216, 3121216, 3121216, 3121216, 3121216, 3121216, 3121216, 3121216, 2372749, 2622493, 2793170, 4498021, 4498021, 4498021, 2372749, 4498021, 4498021, 4498021, 2372749, 4787573, 6971549, 4200718, 4200718, 2904033, 2374421]⟩,
⟨54930,122948753056,22408313962,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 147844681, 129133695, 123457929, 78527299, 78527299, 78527299, 146945235, 78527299, 78527299, 78527299, 149053040, 74069264, 62628550, 91021314, 91021318, 134690338, 162223207],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2607511, 3013727, 3172681, 5096979, 5096979, 5096979, 2622493, 5096979, 5096979, 5096979, 2587384, 5412656, 6439225, 4371874, 4371874, 2891675, 2368009]⟩,
⟨51440,120110478602,25724378865,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 140550535, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84240938, 55160083, 89597356, 94705725, 133789301, 161606777],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 2503267, 2503267, 2762954, 4738874, 4738874, 4738874, 2503267, 4738874, 4738874, 4738874, 2503267, 4738874, 7335037, 4443812, 4185801, 2911466, 2378277]⟩,
⟨59598,123024222586,22452667042,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 148118695, 148118695, 123686745, 78672841, 78672841, 78672841, 148118695, 78672841, 78672841, 78672841, 149327054, 74205431, 62726632, 91070636, 91070641, 134702171, 162231302],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2602947, 2602947, 3166273, 5086909, 5086909, 5086909, 2602947, 5086909, 5086909, 5086909, 2582819, 5401814, 6429153, 4369382, 4369382, 2891415, 2367874]⟩,
⟨49350,119731947499,20328363359,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 135005791, 135005791, 112736794, 71707954, 71707954, 71707954, 135005791, 71707954, 71707954, 71707954, 136214150, 67689203, 88756340, 88710314, 88710318, 137842536, 162734739],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 2884746, 2884746, 3489434, 5600673, 5600673, 5600673, 2884746, 5600673, 5600673, 5600673, 2858204, 5944891, 4486300, 4488625, 4488625, 2822436, 2359488]⟩,
⟨29424,157402672066,50447671961,0,0,0,0,[170456466, 224409494, 202924353, 224409494, 202924353, 202924353, 202924353, 146945235, 170456466, 202924353, 250671240, 170456466, 170456466, 170456466, 250671240, 170456466, 170456466, 170456466, 202924353, 160076614, 115173298, 122175087, 122175092, 141029621, 166560128],[2230868, 1661656, 1838628, 1661656, 1838628, 1838628, 1838628, 2622493, 2230868, 1838628, 1445339, 2230868, 2230868, 2230868, 1445339, 2230868, 2230868, 2230868, 1838628, 2403765, 3404697, 3208607, 3208607, 2752431, 2295769]⟩,
⟨50208,121409778972,21503153572,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 142257405, 142257405, 118792266, 75559631, 75559631, 75559631, 142257405, 75559631, 75559631, 75559631, 143465764, 71292765, 77118094, 90015604, 90015609, 136438435, 163419140],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2725462, 2725462, 3303346, 5302313, 5302313, 5302313, 2725462, 5302313, 5302313, 5302313, 2698921, 5633732, 5194483, 4422682, 4422682, 2853277, 2348088]⟩,
⟨47855,122737097971,22283843145,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 147076268, 147076268, 122816265, 78119158, 78119158, 78119158, 147076268, 78119158, 78119158, 78119158, 148284626, 73687415, 76553780, 90883000, 90883004, 136370353, 163372563],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2620311, 2620311, 3190651, 5125219, 5125219, 5125219, 2620311, 5125219, 5125219, 5125219, 2600183, 5443060, 5233528, 4378861, 4378861, 2854773, 2348864]⟩,
⟨60285,124098746513,23084633304,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 152019763, 152019763, 126944338, 80744883, 80744883, 80744883, 152019763, 80744883, 80744883, 80744883, 153228122, 76143998, 64122992, 91772829, 91772833, 134870635, 162346554],[2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2537967, 2537967, 3075042, 4946851, 4946851, 4946851, 2537967, 4946851, 4946851, 4946851, 2517840, 5261881, 6285765, 4333907, 4333907, 2887714, 2365954]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_16_16_0 lg mn ≤ 110287999978095951 := by decide +kernel
theorem cert : Cert pk2_29_16_16_0 ![5000000000000,1490000000000,0,0] 110287999978095951 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_16_16_0 110287999978095951 ≤ 112680741638421886 := by decide +kernel
end pk2_29_16_16_0_v

namespace pk2_29_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531645933463,109637665805,1542501725,165449511],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1017685064],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8983418566,195791768,229829460],
![0,0,0,0],
![0,359582999344,63173752288,1829482463],
![4432730051627,0,0,0],
![39980647603178,0,0,0],
![0,1069167855067,65761167439,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941586904349,121728734852,21683254501,471544307]
  | some i => match i.val with
    | 1 => ![448961395130,125161198312,18399234981,402054150]
    | 3 => ![414257560091,125161198312,18399234981,437450629]
    | 4 => ![414257560091,125161198312,18399234981,437450629]
    | 5 => ![1829779928142,119870272456,20434616488,520763666]
    | 7 => ![2008805453508,123005051710,22433935835,455058609]
    | 9 => ![1833446930199,121391499788,25641474734,500772782]
    | 10 => ![2006927017339,122969393550,22412957302,455519426]
    | 12 => ![1704201682122,120130571710,25729560452,541187889]
    | 13 => ![2010902486176,123044875271,22457356091,454544322]
    | 15 => ![2563813530409,119752084009,20332657321,525073695]
    | 16 => ![3553201365225,147231406221,45408023480,361401685]
    | 17 => ![2135226908652,121430170871,21507644458,475401244]
    | 18 => ![2101336482515,122757704276,22288450380,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125140203825,18395184916,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 91141026, 92550215, 137460021, 165603660],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 3214233, 3214233, 3844708, 6157704, 6157704, 6157704, 3214233, 6157704, 6157704, 6157704, 3214233, 6528455, 9320810, 4365826, 4294634, 2830838, 2311701]⟩,
⟨67524,125140203825,18395184916,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 90631074, 92550215, 137356728, 165603660],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 3281221, 3281221, 3844708, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6528455, 9512787, 4391589, 4294634, 2833107, 2311701]⟩,
⟨67524,125140203825,18395184916,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 90631074, 92550215, 137356728, 165603660],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 3281221, 3281221, 3844708, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6528455, 9512787, 4391589, 4294634, 2833107, 2311701]⟩,
⟨52162,119850132492,20430294161,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 135635049, 135635049, 113262257, 72042183, 72042183, 72042183, 135635049, 72042183, 72042183, 72042183, 136843408, 68001901, 58258197, 94811315, 94811315, 139221249, 166879243],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 2870924, 2870924, 3471160, 5574060, 5574060, 5574060, 2870924, 5574060, 5574060, 5574060, 2844382, 5916501, 6933795, 4181336, 4181336, 2792152, 2290454]⟩,
⟨53724,122984405457,22429286425,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 147974153, 147974153, 123566045, 78596068, 78596068, 78596068, 147974153, 78596068, 78596068, 78596068, 149182512, 74133603, 62674894, 97032354, 97032354, 139754103, 167243787],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2605355, 2605355, 3169653, 5092221, 5092221, 5092221, 2605355, 5092221, 5092221, 5092221, 2585227, 5407533, 6434466, 4087424, 4087424, 2780448, 2284381]⟩,
⟨51492,121371114135,25636314431,0,0,0,0,[126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 163011031, 163011031, 140096572, 89110567, 89110567, 89110567, 163011031, 89110567, 89110567, 89110567, 163011031, 83970788, 58348665, 98513357, 98513357, 139232163, 166886710],[3091182, 3091182, 3091182, 3091182, 3091182, 3091182, 3091182, 3091182, 2354886, 2354886, 2772925, 4468405, 4468405, 4468405, 2354886, 4468405, 4468405, 4468405, 2354886, 4754945, 6922153, 4024803, 4024803, 2791912, 2290329]⟩,
⟨54930,122948753056,22408313994,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 147844681, 147844681, 123457929, 78527299, 78527299, 78527299, 146945235, 78527299, 78527299, 78527299, 149053040, 74069264, 62628550, 97009049, 97009049, 139748512, 167239962],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2607511, 2607511, 3172681, 5096979, 5096979, 5096979, 2622493, 5096979, 5096979, 5096979, 2587384, 5412656, 6439225, 4088409, 4088409, 2780571, 2284445]⟩,
⟨51440,120110389706,25724378573,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 129133695, 154102961, 140550535, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84240938, 55160083, 95578054, 95578054, 138847475, 166623532],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3013727, 2503267, 2762954, 4738874, 4738874, 4738874, 2503267, 4738874, 4738874, 4738874, 2503267, 4738874, 7335037, 4148916, 4148916, 2800362, 2294713]⟩,
⟨59598,123024222586,22452667042,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 148118695, 148118695, 123686745, 78672841, 78672841, 78672841, 148118695, 78672841, 78672841, 78672841, 149327054, 74205431, 62726632, 97058371, 97058371, 139760345, 167248057],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2602947, 2602947, 3166273, 5086909, 5086909, 5086909, 2602947, 5086909, 5086909, 5086909, 2582819, 5401814, 6429153, 4086324, 4086324, 2780311, 2284310]⟩,
⟨49350,119731963134,20328363391,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 135005791, 135005791, 112736794, 71707954, 71707954, 71707954, 135005791, 71707954, 71707954, 71707954, 136214150, 67689203, 76367375, 94698049, 94698049, 141406038, 167751494],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 2884746, 2884746, 3489434, 5600673, 5600673, 5600673, 2884746, 5600673, 5600673, 5600673, 2858204, 5944891, 5246425, 4186125, 4186125, 2744163, 2275925]⟩,
⟨29424,147206847232,45399765489,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 250671240, 146945235, 241966407, 153906462, 153906462, 153906462, 202924353, 153906462, 146945235, 153906462, 202924353, 144592714, 100776337, 122554210, 122554210, 144350867, 170388591],[1838628, 2230868, 1838628, 2230868, 1838628, 1838628, 2230868, 1838628, 1445339, 2622493, 1517040, 2506540, 2506540, 2506540, 1838628, 2506540, 2622493, 2506540, 1838628, 2674167, 3929117, 3197990, 3197990, 2679479, 2231999]⟩,
⟨50208,121409778972,21503153437,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 142257405, 142257405, 118792266, 75559631, 75559631, 75559631, 142257405, 75559631, 75559631, 75559631, 143465764, 71292765, 65793807, 96003339, 96003339, 140130385, 167501215],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2725462, 2725462, 3303346, 5302313, 5302313, 5302313, 2725462, 5302313, 5302313, 5302313, 2698921, 5633732, 6116973, 4130934, 4130934, 2772183, 2280093]⟩,
⟨47855,122737097971,22283842794,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 147076268, 147076268, 122816265, 78119158, 78119158, 78119158, 147076268, 78119158, 78119158, 78119158, 148284626, 73687415, 64957709, 96870734, 96870734, 140029514, 167432205],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2620311, 2620311, 3190651, 5125219, 5125219, 5125219, 2620311, 5125219, 5125219, 5125219, 2600183, 5443060, 6200050, 4094258, 4094258, 2774398, 2281243]⟩,
⟨54277,121708294733,21678695620,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 143341207, 143341207, 119697296, 76135290, 76135290, 76135290, 143341207, 76135290, 76135290, 76135290, 144549566, 71831342, 61016563, 96198424, 96198424, 139554033, 167106912],[2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2701656, 2701656, 3278000, 5262483, 5262483, 5262483, 2701656, 5262483, 5262483, 5262483, 2675115, 5590848, 6614140, 4122685, 4122685, 2784842, 2286661]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_0_0 lg mn ≤ 109911421470519424 := by decide +kernel
theorem cert : Cert pk2_29_17_0_0 ![5000000000000,1490000000000,0,0] 109911421470519424 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_0_0 109911421470519424 ≤ 112236919792250615 := by decide +kernel
end pk2_29_17_0_0_v

namespace pk2_29_17_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531645933463,109637665805,1542501725,165449511],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1008008606],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8983418566,195791768,229829461],
![0,0,0,0],
![0,310874243564,57783743453,2101732782],
![3201228218620,0,0,0],
![39512731459532,0,0,0],
![0,1142623978172,66635228490,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941586904349,121728734852,21683254469,471544307]
  | some i => match i.val with
    | 1 => ![448961395130,125161287222,18399235337,402054150]
    | 3 => ![414257560091,125161287222,18399235337,437450629]
    | 4 => ![414257560091,125161287222,18399235337,437450629]
    | 5 => ![1829779928142,119870272456,20434616681,529600088]
    | 7 => ![2008805453508,123005051710,22433935823,455058609]
    | 9 => ![1817887585592,122181445434,25462637822,505638092]
    | 10 => ![2006927017339,122969393550,22412957270,455519426]
    | 12 => ![1704201682122,120130660620,25929636142,541187889]
    | 13 => ![2010902486176,123044875271,22457356091,454544322]
    | 15 => ![2563813530409,119752068372,20332657289,534750025]
    | 16 => ![3553201365225,167154214011,45408023448,361401685]
    | 17 => ![2135226908652,121430170871,21507644593,475401567]
    | 18 => ![2101336482515,122757704276,22288450731,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125140292721,18395185272,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 86562480, 86562485, 132401847, 160586905],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 3214233, 3214233, 3844708, 6157704, 6157704, 6157704, 3214233, 6157704, 6157704, 6157704, 3214233, 6528455, 9320810, 4600767, 4600767, 2941942, 2395265]⟩,
⟨67524,125140292721,18395185272,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 86562480, 86562485, 132298554, 160586905],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 3281221, 3281221, 3844708, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6528455, 9512787, 4600767, 4600767, 2944211, 2395265]⟩,
⟨67524,125140292721,18395185272,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 86562480, 86562485, 132298554, 160586905],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 3281221, 3281221, 3844708, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6528455, 9512787, 4600767, 4600767, 2944211, 2395265]⟩,
⟨52162,119850132492,20430294354,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 135635049, 135635049, 113262257, 72042183, 72042183, 72042183, 135635049, 72042183, 72042183, 72042183, 136843408, 68001901, 58258197, 88823580, 88823585, 134163075, 161862488],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 2870924, 2870924, 3471160, 5574060, 5574060, 5574060, 2870924, 5574060, 5574060, 5574060, 2844382, 5916501, 6933795, 4482903, 4482903, 2903256, 2374017]⟩,
⟨53724,122984405457,22429286413,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 147974153, 146945235, 123566045, 78596068, 78596068, 78596068, 147974153, 78596068, 78596068, 78596068, 149182512, 74133603, 62674894, 91044619, 91044623, 134695929, 162227032],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2605355, 2622493, 3169653, 5092221, 5092221, 5092221, 2605355, 5092221, 5092221, 5092221, 2585227, 5407533, 6434466, 4370696, 4370696, 2891552, 2367945]⟩,
⟨51492,122160932199,25457506402,0,0,0,0,[125295593, 125295593, 125295593, 125295593, 125295593, 125295593, 125295593, 125295593, 161938617, 161938617, 139174908, 88524328, 88524328, 88524328, 161938617, 88524328, 88524328, 88524328, 161938617, 83422313, 57964802, 94409196, 94409201, 134127678, 161838272],[3121216, 3121216, 3121216, 3121216, 3121216, 3121216, 3121216, 3121216, 2372749, 2372749, 2793170, 4498021, 4498021, 4498021, 2372749, 4498021, 4498021, 4498021, 2372749, 4787573, 6971549, 4200718, 4200718, 2904033, 2374421]⟩,
⟨54930,122948753056,22408313962,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 147844681, 147844681, 123457929, 78527299, 78527299, 78527299, 147844681, 78527299, 78527299, 78527299, 149053040, 74069264, 62628550, 91021314, 91021318, 134690338, 162223207],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2607511, 2607511, 3172681, 5096979, 5096979, 5096979, 2607511, 5096979, 5096979, 5096979, 2587384, 5412656, 6439225, 4371874, 4371874, 2891675, 2368009]⟩,
⟨51440,120110478602,25924421950,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 141581655, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84240938, 55160083, 89597356, 94927988, 133789301, 161606777],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 2503267, 2503267, 2740305, 4738874, 4738874, 4738874, 2503267, 4738874, 4738874, 4738874, 2503267, 4738874, 7335037, 4443812, 4176403, 2911466, 2378277]⟩,
⟨59598,123024222586,22452667042,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 148118695, 148118695, 123686745, 78672841, 78672841, 78672841, 129133695, 78672841, 78672841, 78672841, 146945235, 74205431, 62726632, 91070636, 91070641, 134702171, 162231302],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2602947, 2602947, 3166273, 5086909, 5086909, 5086909, 3013727, 5086909, 5086909, 5086909, 2622493, 5401814, 6429153, 4369382, 4369382, 2891415, 2367874]⟩,
⟨49350,119731947499,20328363359,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 135005791, 135005791, 112736794, 71707954, 71707954, 71707954, 135005791, 71707954, 71707954, 71707954, 136214150, 67689203, 76367375, 88710314, 88710318, 136347864, 162734739],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 2884746, 2884746, 3489434, 5600673, 5600673, 5600673, 2884746, 5600673, 5600673, 5600673, 2858204, 5944891, 5246425, 4488625, 4488625, 2855267, 2359488]⟩,
⟨29424,167126437341,45399765457,0,0,0,0,[202924353, 202924353, 244899915, 170456466, 244899915, 244899915, 170456466, 202924353, 202924353, 146945235, 202924353, 153906462, 153906462, 153906462, 202924353, 153906462, 153906462, 153906462, 170456466, 144592714, 100776337, 116566475, 116566479, 139292693, 165371836],[1838628, 1838628, 1492877, 2230868, 1492877, 1492877, 2230868, 1838628, 1838628, 2622493, 1838628, 2506540, 2506540, 2506540, 1838628, 2506540, 2506540, 2506540, 2230868, 2674167, 3929117, 3365680, 3365680, 2790583, 2315562]⟩,
⟨50208,121409778972,21503153572,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 142257405, 142257405, 118792266, 75559631, 75559631, 75559631, 142257405, 75559631, 75559631, 75559631, 143465764, 71292765, 65793807, 90015604, 90015609, 135072211, 162484460],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2725462, 2725462, 3303346, 5302313, 5302313, 5302313, 2725462, 5302313, 5302313, 5302313, 2698921, 5633732, 6116973, 4422682, 4422682, 2883287, 2363657]⟩,
⟨47855,122737097971,22283843145,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 147076268, 147076268, 122816265, 78119158, 78119158, 78119158, 147076268, 78119158, 78119158, 78119158, 148284626, 73687415, 64957709, 90883000, 90883004, 134971340, 162415450],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2620311, 2620311, 3190651, 5125219, 5125219, 5125219, 2620311, 5125219, 5125219, 5125219, 2600183, 5443060, 6200050, 4378861, 4378861, 2885502, 2364807]⟩,
⟨54277,121708294733,21678695588,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 143341207, 143341207, 119697296, 76135290, 76135290, 76135290, 143341207, 76135290, 76135290, 76135290, 144549566, 71831342, 61016563, 90210689, 90210693, 134495859, 162090157],[2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2701656, 2701656, 3278000, 5262483, 5262483, 5262483, 2701656, 5262483, 5262483, 5262483, 2675115, 5590848, 6614140, 4412826, 4412826, 2895946, 2370225]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_17_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_16_0 lg mn ≤ 108024978126444410 := by decide +kernel
theorem cert : Cert pk2_29_17_16_0 ![5000000000000,1490000000000,0,0] 108024978126444410 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_16_0 108024978126444410 ≤ 110350476448175601 := by decide +kernel
end pk2_29_17_16_0_v

namespace pk2_29_17_1_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531645933463,109637665805,1542501725,165449511],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1017685064],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8983418566,195791768,231411677],
![0,0,0,0],
![0,359582999344,63173752288,1827900246],
![4432730051627,0,0,0],
![39980647603178,0,0,0],
![0,1069167855067,65761167439,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1807959129641,119772683695,20190925970,536356467]
  | some i => match i.val with
    | 1 => ![448961395130,125161198312,18399234981,402054150]
    | 3 => ![414257560091,125161198312,18399234981,437450629]
    | 4 => ![414257560091,125161198312,18399234981,437450629]
    | 5 => ![1829779928142,119870272456,20434616488,520763666]
    | 7 => ![2008805453508,123005051710,22433935835,455058609]
    | 9 => ![1823084094903,121917617765,25522367153,504013081]
    | 10 => ![2006927017339,122969393550,22412957302,455519426]
    | 12 => ![1704201682122,120130571710,25729560452,541187889]
    | 13 => ![2010902486176,123044875271,22457356091,454544322]
    | 15 => ![2334765233496,119752084009,20332657321,525073695]
    | 16 => ![3283036368360,147231406221,42302794612,361401685]
    | 17 => ![1925862275783,121430170871,21507644458,475401244]
    | 18 => ![1877088171431,120504091964,22541509267,487363084]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125140203825,18395184916,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 91141026, 92550215, 137460021, 165603660],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 3214233, 3214233, 3844708, 6157704, 6157704, 6157704, 3214233, 6157704, 6157704, 6157704, 3214233, 6528455, 9320810, 4365826, 4294634, 2830838, 2311701]⟩,
⟨67524,125140203825,18395184916,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 90631074, 92550215, 137356728, 165603660],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 3281221, 3281221, 3844708, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6528455, 9512787, 4391589, 4294634, 2833107, 2311701]⟩,
⟨67524,125140203825,18395184916,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 90631074, 92550215, 137356728, 165603660],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 3281221, 3281221, 3844708, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6528455, 9512787, 4391589, 4294634, 2833107, 2311701]⟩,
⟨52162,119850132492,20430294161,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 135635049, 135635049, 113262257, 72042183, 72042183, 72042183, 135635049, 72042183, 72042183, 72042183, 136843408, 68001901, 58258197, 94811315, 94811315, 139221249, 166879243],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 2870924, 2870924, 3471160, 5574060, 5574060, 5574060, 2870924, 5574060, 5574060, 5574060, 2844382, 5916501, 6933795, 4181336, 4181336, 2792152, 2290454]⟩,
⟨53724,122984405457,22429286425,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 147974153, 147974153, 123566045, 78596068, 78596068, 78596068, 147974153, 78596068, 78596068, 78596068, 149182512, 74133603, 62674894, 97032354, 97032354, 139754103, 167243787],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2605355, 2605355, 3169653, 5092221, 5092221, 5092221, 2605355, 5092221, 5092221, 5092221, 2585227, 5407533, 6434466, 4087424, 4087424, 2780448, 2284381]⟩,
⟨51492,121897147141,25517226087,0,0,0,0,[125653767, 125653767, 125653767, 125653767, 125653767, 125653767, 125653767, 125653767, 162296791, 162296791, 139482734, 88720125, 88720125, 88720125, 162296791, 88720125, 88720125, 88720125, 162296791, 83605498, 58093008, 99737727, 99737727, 139201319, 166865608],[3111185, 3111185, 3111185, 3111185, 3111185, 3111185, 3111185, 3111185, 2366783, 2366783, 2786409, 4488130, 4488130, 4488130, 2366783, 4488130, 4488130, 4488130, 2366783, 4776676, 6955051, 3973033, 3973033, 2792590, 2290681]⟩,
⟨54930,122948753056,22408313994,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 147844681, 146945235, 123457929, 78527299, 78527299, 78527299, 147844681, 78527299, 78527299, 78527299, 149053040, 74069264, 62628550, 97009049, 97009049, 139748512, 167239962],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2607511, 2622493, 3172681, 5096979, 5096979, 5096979, 2607511, 5096979, 5096979, 5096979, 2587384, 5412656, 6439225, 4088409, 4088409, 2780571, 2284445]⟩,
⟨51440,120110389706,25724378573,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 140550535, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84240938, 55160083, 95578054, 95578054, 138847475, 166623532],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 2503267, 2503267, 2762954, 4738874, 4738874, 4738874, 2503267, 4738874, 4738874, 4738874, 2503267, 4738874, 7335037, 4148916, 4148916, 2800362, 2294713]⟩,
⟨59598,123024222586,22452667042,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 148118695, 148118695, 123686745, 78672841, 78672841, 78672841, 148118695, 78672841, 78672841, 78672841, 149327054, 74205431, 62726632, 97058371, 97058371, 139760345, 167248057],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2602947, 2602947, 3166273, 5086909, 5086909, 5086909, 2602947, 5086909, 5086909, 5086909, 2582819, 5401814, 6429153, 4086324, 4086324, 2780311, 2284310]⟩,
⟨49350,119731963134,20328363391,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 135005791, 135005791, 112736794, 71707954, 71707954, 71707954, 135005791, 71707954, 71707954, 71707954, 136214150, 67689203, 70716577, 94698049, 94698049, 140724295, 167751494],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 2884746, 2884746, 3489434, 5600673, 5600673, 5600673, 2884746, 5600673, 5600673, 5600673, 2858204, 5944891, 5679610, 4186125, 4186125, 2759137, 2275925]⟩,
⟨29424,147206847232,42295038139,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 250671240, 170456466, 170456466, 143727342, 143727342, 143727342, 202924353, 143727342, 143727342, 143727342, 202924353, 135069305, 94111156, 119104619, 119104619, 143546744, 169838463],[2230868, 1838628, 1838628, 1838628, 2230868, 1838628, 2230868, 2230868, 1445339, 2230868, 2230868, 2693175, 2693175, 2693175, 1838628, 2693175, 2693175, 2693175, 1838628, 2883350, 4215775, 3294598, 3294598, 2697142, 2241162]⟩,
⟨50208,121409778972,21503153437,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 142257405, 142257405, 118792266, 75559631, 75559631, 75559631, 142257405, 75559631, 75559631, 75559631, 143465764, 71292765, 60628624, 96003339, 96003339, 139507230, 167074892],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2725462, 2725462, 3303346, 5302313, 5302313, 5302313, 2725462, 5302313, 5302313, 5302313, 2698921, 5633732, 6658876, 4130934, 4130934, 2785871, 2287195]⟩,
⟨47855,120483849634,22536860810,0,0,0,0,[129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 148638059, 148638059, 124120441, 78948700, 78948700, 78948700, 148638059, 78948700, 78948700, 78948700, 149846418, 74463520, 59425328, 96448120, 96448120, 139362058, 166975575],[3008407, 3008407, 3008407, 3008407, 3008407, 3008407, 3008407, 3008407, 2594296, 2594296, 3154127, 5067822, 5067822, 5067822, 2594296, 5067822, 5067822, 5067822, 2574168, 5381264, 6797637, 4112127, 4112127, 2789059, 2288849]⟩,
⟨47901,119752559493,20186641586,0,0,0,0,[124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 134131075, 134131075, 112006361, 71243351, 71243351, 71243351, 134131075, 71243351, 71243351, 71243351, 135339434, 67254528, 57719860, 94540600, 94540600, 139156301, 166834810],[3140380, 3140380, 3140380, 3140380, 3140380, 3140380, 3140380, 3140380, 2903959, 2903959, 3514837, 5637666, 5637666, 5637666, 2903959, 5637666, 5637666, 5637666, 2877417, 5984355, 7003068, 4194080, 4194080, 2793579, 2291194]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_17_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_1_0 lg mn ≤ 108397257733671032 := by decide +kernel
theorem cert : Cert pk2_29_17_1_0 ![5000000000000,1490000000000,0,0] 108397257733671032 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_1_0 108397257733671032 ≤ 110676733317668936 := by decide +kernel
end pk2_29_17_1_0_v

namespace pk2_29_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531645933463,110814819203,1276140765,172907690],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1031431507],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8983418566,195791768,232802982],
![0,0,0,0],
![0,413455907460,70101732815,1523685499],
![6049180484046,0,0,0],
![39840303583257,0,0,0],
![0,993802878153,62755101482,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941586904349,121728734852,21683254163,471544307]
  | some i => match i.val with
    | 1 => ![448961423511,123984456520,18665595909,402054942]
    | 3 => ![414257560091,123984456520,18665595909,437450629]
    | 4 => ![414257560091,123984456520,18665595909,437450629]
    | 5 => ![1829779928142,119870272456,20434616785,520763340]
    | 7 => ![2008805453508,123005051710,22433935749,455058609]
    | 9 => ![1853022986173,120171270602,25355361768,494651245]
    | 10 => ![2006927017339,122969393550,22412957262,455519426]
    | 12 => ![1704201682122,120130492155,25929636142,541187889]
    | 13 => ![2010902486176,123044875271,22457356098,454544322]
    | 15 => ![2563813530409,119752066196,20332657167,525073599]
    | 16 => ![3542175696856,166793538110,45547656987,297858738]
    | 17 => ![2135226908652,121430170871,21507644697,475400972]
    | 18 => ![2101336482515,122757704276,22288450331,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,123963652085,18661502825,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 95998810, 100246476, 141853527, 169960505],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 3214233, 3214233, 3844708, 6157704, 6157704, 6157704, 3214233, 6157704, 6157704, 6157704, 3214233, 6528455, 9320810, 4131125, 3951521, 2734334, 2239129]⟩,
⟨67524,123963652085,18661502825,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 95572722, 100246476, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 3281221, 3281221, 3844708, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6528455, 9512787, 4149141, 3951521, 2736602, 2239129]⟩,
⟨67524,123963652085,18661502825,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 95572722, 100246476, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 3281221, 3281221, 3844708, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6528455, 9512787, 4149141, 3951521, 2736602, 2239129]⟩,
⟨52162,119850132492,20430294458,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 133991162, 133991162, 111889526, 71169036, 71169036, 71169036, 133991162, 71169036, 71169036, 71169036, 135199520, 67185000, 58258197, 102211677, 102211677, 143614755, 171236088],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 2907032, 2907032, 3518901, 5643583, 5643583, 5643583, 2907032, 5643583, 5643583, 5643583, 2880490, 5990667, 6933795, 3868427, 3868427, 2695648, 2221449]⟩,
⟨53724,122984405457,22429286339,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 146330266, 146330266, 122193314, 77722921, 77722921, 77722921, 146330266, 77722921, 77722921, 77722921, 147538624, 73316702, 62674894, 104432715, 104432715, 144147609, 171600632],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2636001, 2636001, 3208097, 5152635, 5152635, 5152635, 2636001, 5152635, 5152635, 5152635, 2612609, 5472578, 6434466, 3778235, 3778235, 2683944, 2217045]⟩,
⟨51492,120151082025,25350247674,0,0,0,0,[127717268, 127717268, 127717268, 127717268, 127717268, 127717268, 127717268, 127717268, 164360292, 164360292, 137249316, 87299525, 87299525, 87299525, 146945235, 87299525, 87299525, 87299525, 164360292, 82276409, 58831623, 103549314, 105349163, 143683936, 171283417],[3053395, 3053395, 3053395, 3053395, 3053395, 3053395, 3053395, 3053395, 2332412, 2332412, 2835466, 4559898, 4559898, 4559898, 2622493, 4559898, 4559898, 4559898, 2332412, 4855742, 6866101, 3811867, 3746363, 2694128, 2220878]⟩,
⟨54930,122948753056,22408313954,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 146200794, 146200794, 122085199, 77654152, 77654152, 77654152, 146200794, 77654152, 77654152, 77654152, 147409152, 73252363, 62628550, 104409410, 104409410, 144142018, 171596807],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2638845, 2638845, 3211125, 5157393, 5157393, 5157393, 2638845, 5157393, 5157393, 5157393, 2614766, 5477701, 6439225, 3779046, 3779046, 2684066, 2217092]⟩,
⟨51440,120110310165,25924421950,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 140208924, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84037648, 55160083, 101722110, 105262689, 143240981, 170980377],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 2503267, 2503267, 2770458, 4738874, 4738874, 4738874, 2503267, 4738874, 4738874, 4738874, 2503267, 4750967, 7335037, 3889127, 3749370, 2703858, 2224539]⟩,
⟨59598,123024222586,22452667049,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 146474808, 146474808, 122314014, 77799694, 77799694, 77799694, 146474808, 77799694, 77799694, 77799694, 147683166, 73388530, 62726632, 104458733, 104458733, 144153851, 171604902],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2632826, 2632826, 3204717, 5147323, 5147323, 5147323, 2632826, 5147323, 5147323, 5147323, 2610202, 5466859, 6429153, 3777331, 3777331, 2683807, 2216994]⟩,
⟨49350,119731945324,20328363237,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 133361904, 133361904, 111364064, 70834807, 70834807, 70834807, 133361904, 70834807, 70834807, 70834807, 134570262, 66872302, 76367375, 102098410, 102098410, 145799544, 171812439],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 2920854, 2920854, 3537175, 5670196, 5670196, 5670196, 2920854, 5670196, 5670196, 5670196, 2894312, 6019057, 5246425, 3873216, 3873216, 2647659, 2214487]⟩,
⟨29424,166765819692,45539376445,0,0,0,0,[202924353, 244139983, 244139983, 202924353, 202924353, 244139983, 244139983, 244139983, 250671240, 202924353, 202924353, 153491042, 153491042, 153491042, 170456466, 153491042, 153491042, 153491042, 146945235, 144204055, 100504325, 124288433, 130109690, 148711556, 174722985],[1838628, 1499137, 1499137, 1838628, 1838628, 1499137, 1499137, 1499137, 1445339, 1838628, 1838628, 2513460, 2513460, 2513460, 2230868, 2513460, 2513460, 2513460, 2622493, 2682704, 3940618, 3149422, 2992289, 2593072, 2179325]⟩,
⟨50208,121409778972,21503153676,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 140613518, 140613518, 117419535, 74686484, 74686484, 74686484, 140613518, 74686484, 74686484, 74686484, 141821876, 70475864, 65793807, 103403701, 103403701, 144523891, 171858060],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2761571, 2761571, 3341790, 5363511, 5363511, 5363511, 2761571, 5363511, 5363511, 5363511, 2735029, 5698776, 6116973, 3818024, 3818024, 2675679, 2213935]⟩,
⟨47855,122737097971,22283842745,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 145432380, 145432380, 121443534, 77246011, 77246011, 77246011, 145432380, 77246011, 77246011, 77246011, 146640739, 72870514, 64957709, 104271096, 104271096, 144423020, 171789050],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2655723, 2655723, 3229095, 5185632, 5185632, 5185632, 2655723, 5185632, 5185632, 5185632, 2629182, 5508105, 6200050, 3783856, 3783856, 2677894, 2214769]⟩,
⟨54277,121708294733,21678695282,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 141697320, 141697320, 118324566, 75262143, 75262143, 75262143, 141697320, 75262143, 75262143, 75262143, 142905678, 71014441, 61016563, 103598785, 103598785, 143947539, 171463757],[2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2737765, 2737765, 3316444, 5322897, 5322897, 5322897, 2737765, 5322897, 5322897, 5322897, 2711223, 5655893, 6614140, 3809775, 3809775, 2688338, 2218699]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_1_0_0 lg mn ≤ 111557646531023520 := by decide +kernel
theorem cert : Cert pk2_29_1_0_0 ![5000000000000,1490000000000,0,0] 111557646531023520 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_1_0_0 111557646531023520 ≤ 113883144852754711 := by decide +kernel
end pk2_29_1_0_0_v
end
end Band78A1.Early80
